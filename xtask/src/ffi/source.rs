use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
};

const MODULE_DEPTH_MAX: usize = 16;

const PRIMITIVES: &[(&str, &str)] = &[
    ("bool", "bool"),
    ("i8", "int8_t"),
    ("i16", "int16_t"),
    ("i32", "int32_t"),
    ("i64", "int64_t"),
    ("isize", "intptr_t"),
    ("u8", "uint8_t"),
    ("u16", "uint16_t"),
    ("u32", "uint32_t"),
    ("u64", "uint64_t"),
    ("usize", "size_t"),
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CType {
    base: String,
    pointer: bool,
}

impl CType {
    pub fn void() -> Self {
        Self {
            base: "void".to_owned(),
            pointer: false,
        }
    }

    pub fn declare(&self, name: &str) -> String {
        if self.pointer {
            format!("{} *{name}", self.base)
        } else {
            format!("{} {name}", self.base)
        }
    }

    pub fn text(&self) -> String {
        if self.pointer {
            format!("{} *", self.base)
        } else {
            self.base.clone()
        }
    }
}

pub struct Constant {
    pub name: String,
    pub value: String,
    pub aliased: bool,
}

pub enum Declaration {
    Alias {
        name: String,
        target: String,
    },
    Struct {
        name: String,
        fields: Vec<(String, CType)>,
    },
}

pub struct Function {
    pub name: String,
    pub docs: Vec<String>,
    pub params: Vec<(String, CType)>,
    pub returns: Option<CType>,
}

pub struct Api {
    pub constants: Vec<Constant>,
    pub declarations: Vec<Declaration>,
    pub functions: Vec<Function>,
}

#[derive(Default)]
struct Names {
    aliases: BTreeSet<String>,
    structs: BTreeSet<String>,
}

pub type Load<'a> = &'a dyn Fn(&Path) -> Result<String, String>;

pub fn read(lib: &Path) -> Result<Api, String> {
    read_with(lib, &|path| {
        fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))
    })
}

pub fn read_with(lib: &Path, load: Load<'_>) -> Result<Api, String> {
    let items = items(lib, load)?;
    let mut names = Names::default();
    for item in &items {
        match item {
            syn::Item::Type(alias) if public(&alias.vis) => {
                names.aliases.insert(alias.ident.to_string());
            }
            syn::Item::Struct(item) if public(&item.vis) && repr_c(&item.attrs) => {
                names.structs.insert(item.ident.to_string());
            }
            _ => {}
        }
    }
    let mut api = Api {
        constants: Vec::new(),
        declarations: Vec::new(),
        functions: Vec::new(),
    };
    for item in &items {
        if attribute(item_attrs(item), "cfg") && declared(item)? {
            return Err("a declaration under a cfg leaves the header target-dependent".into());
        }
        match item {
            syn::Item::Const(item) if public(&item.vis) => {
                api.constants.push(constant(item, &names)?);
            }
            syn::Item::Type(item) if public(&item.vis) => {
                api.declarations.push(alias(item)?);
            }
            syn::Item::Struct(item) if public(&item.vis) && repr_c(&item.attrs) => {
                api.declarations.push(structure(item, &names)?);
            }
            syn::Item::Fn(item) if exported(&item.attrs)? => {
                api.functions.push(function(item, &names)?);
            }
            _ => {}
        }
    }
    Ok(api)
}

struct Module {
    items: std::vec::IntoIter<syn::Item>,
    dir: PathBuf,
    gated: bool,
}

fn parse(path: &Path, text: &str) -> Result<Vec<syn::Item>, String> {
    let file = syn::parse_file(text).map_err(|e| format!("parse {}: {e}", path.display()))?;
    Ok(file.items)
}

fn items(lib: &Path, load: Load<'_>) -> Result<Vec<syn::Item>, String> {
    let dir = lib.parent().ok_or("the crate root has no directory")?;
    let mut stack = vec![Module {
        items: parse(lib, &load(lib)?)?.into_iter(),
        dir: dir.to_path_buf(),
        gated: false,
    }];
    let mut out = Vec::new();
    // Bound: each pass takes an item of a parsed file, and MODULE_DEPTH_MAX bounds the stack.
    while let Some(module) = stack.last_mut() {
        let Some(item) = module.items.next() else {
            stack.pop();
            continue;
        };
        let (dir, gated) = (module.dir.clone(), module.gated);
        let syn::Item::Mod(child) = item else {
            if !gated {
                out.push(item);
            } else if exported(item_attrs(&item))? {
                return Err("an export under a cfg leaves the header target-dependent".into());
            }
            continue;
        };
        if stack.len() == MODULE_DEPTH_MAX {
            return Err(format!("modules nested deeper than {MODULE_DEPTH_MAX}"));
        }
        stack.push(submodule(&child, &dir, gated, load)?);
    }
    Ok(out)
}

fn submodule(
    child: &syn::ItemMod,
    dir: &Path,
    gated: bool,
    load: Load<'_>,
) -> Result<Module, String> {
    let name = child.ident.to_string();
    if attribute(&child.attrs, "path") {
        return Err(format!("module {name} sets a #[path]"));
    }
    let gated = gated || attribute(&child.attrs, "cfg");
    let items = if let Some((_, items)) = &child.content {
        items.clone()
    } else {
        let file = dir.join(format!("{name}.rs"));
        let nested = dir.join(&name).join("mod.rs");
        match load(&file) {
            Ok(text) => parse(&file, &text)?,
            Err(_) => parse(&nested, &load(&nested)?)?,
        }
    };
    Ok(Module {
        items: items.into_iter(),
        dir: dir.join(name),
        gated,
    })
}

fn item_attrs(item: &syn::Item) -> &[syn::Attribute] {
    match item {
        syn::Item::Fn(item) => &item.attrs,
        syn::Item::Static(item) => &item.attrs,
        syn::Item::Const(item) => &item.attrs,
        syn::Item::Type(item) => &item.attrs,
        syn::Item::Struct(item) => &item.attrs,
        _ => &[],
    }
}

fn declared(item: &syn::Item) -> Result<bool, String> {
    Ok(match item {
        syn::Item::Const(item) => public(&item.vis),
        syn::Item::Type(item) => public(&item.vis),
        syn::Item::Struct(item) => public(&item.vis) && repr_c(&item.attrs),
        _ => exported(item_attrs(item))?,
    })
}

fn attribute(attrs: &[syn::Attribute], name: &str) -> bool {
    attrs.iter().any(|attr| attr.path().is_ident(name))
}

fn public(vis: &syn::Visibility) -> bool {
    matches!(vis, syn::Visibility::Public(_))
}

fn repr_c(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attr| {
        attr.path().is_ident("repr")
            && matches!(&attr.meta, syn::Meta::List(list) if list.tokens.to_string() == "C")
    })
}

fn exported(attrs: &[syn::Attribute]) -> Result<bool, String> {
    let mut found = false;
    for attr in attrs {
        match &attr.meta {
            syn::Meta::Path(path) if path.is_ident("no_mangle") => found = true,
            syn::Meta::List(list)
                if list.path.is_ident("unsafe") && list.tokens.to_string() == "no_mangle" =>
            {
                found = true;
            }
            meta if meta.path().is_ident("export_name") => {
                return Err("an export renamed by export_name".into());
            }
            syn::Meta::List(list) if list.path.is_ident("unsafe") => {
                let tokens = list.tokens.to_string();
                if tokens.starts_with("export_name") {
                    return Err("an export renamed by export_name".into());
                }
                return Err(format!("an unknown unsafe attribute: {tokens}"));
            }
            _ => {}
        }
    }
    Ok(found)
}

fn scalar(ty: &syn::Type, names: &Names) -> Result<String, String> {
    let syn::Type::Path(path) = ty else {
        return Err("no C type for a type that is not a plain name".into());
    };
    let ident = match (
        &path.qself,
        path.path.segments.len(),
        path.path.segments.first(),
    ) {
        (None, 1, Some(segment)) if segment.arguments.is_none() => segment.ident.to_string(),
        _ => return Err("no C type for a type that is not a plain name".into()),
    };
    if let Some((_, c)) = PRIMITIVES.iter().find(|(rust, _)| *rust == ident) {
        return Ok((*c).to_owned());
    }
    if names.structs.contains(&ident) {
        return Ok(format!("struct {ident}"));
    }
    if names.aliases.contains(&ident) {
        return Ok(ident);
    }
    Err(format!("no C type for {ident}"))
}

fn c_type(ty: &syn::Type, names: &Names) -> Result<CType, String> {
    let syn::Type::Ptr(pointer) = ty else {
        return Ok(CType {
            base: scalar(ty, names)?,
            pointer: false,
        });
    };
    let target = scalar(&pointer.elem, names)?;
    Ok(CType {
        base: if matches!(pointer.mutability, syn::PointerMutability::Const(_)) {
            format!("const {target}")
        } else {
            target
        },
        pointer: true,
    })
}

fn constant(item: &syn::ItemConst, names: &Names) -> Result<Constant, String> {
    let name = item.ident.to_string();
    let value = match &*item.expr {
        syn::Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Int(int),
            ..
        }) => int.base10_digits().to_owned(),
        syn::Expr::Unary(syn::ExprUnary {
            op: syn::UnOp::Neg(_),
            expr,
            ..
        }) => match &**expr {
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Int(int),
                ..
            }) => format!("-{}", int.base10_digits()),
            _ => return Err(format!("{name} is not an integer literal")),
        },
        _ => return Err(format!("{name} is not an integer literal")),
    };
    let ty = scalar(&item.ty, names).map_err(|e| format!("{name}: {e}"))?;
    Ok(Constant {
        aliased: names.aliases.contains(&ty),
        name,
        value,
    })
}

fn alias(item: &syn::ItemType) -> Result<Declaration, String> {
    let name = item.ident.to_string();
    if !item.generics.params.is_empty() {
        return Err(format!("{name} is generic"));
    }
    let target = scalar(&item.ty, &Names::default()).map_err(|e| format!("{name}: {e}"))?;
    Ok(Declaration::Alias { name, target })
}

fn structure(item: &syn::ItemStruct, names: &Names) -> Result<Declaration, String> {
    let name = item.ident.to_string();
    let syn::Fields::Named(declared_fields) = &item.fields else {
        return Err(format!("{name} has no named fields"));
    };
    if !item.generics.params.is_empty() {
        return Err(format!("{name} is generic"));
    }
    let mut fields = Vec::new();
    for field in &declared_fields.named {
        let field_name = field.ident.as_ref().ok_or("a named field without a name")?;
        let ty = c_type(&field.ty, names).map_err(|e| format!("{name}.{field_name}: {e}"))?;
        fields.push((field_name.to_string(), ty));
    }
    Ok(Declaration::Struct { name, fields })
}

fn function(item: &syn::ItemFn, names: &Names) -> Result<Function, String> {
    let name = item.sig.ident.to_string();
    let abi = item.sig.abi.as_ref().and_then(|abi| abi.name.as_ref());
    let c_abi = abi.is_some_and(|abi| abi.value() == "C");
    let generic = !item.sig.generics.params.is_empty();
    if !public(&item.vis) || !c_abi || generic || item.sig.variadic.is_some() {
        return Err(format!(
            "{name} is not a public, non-generic extern \"C\" function"
        ));
    }
    let mut params = Vec::new();
    for input in &item.sig.inputs {
        let syn::FnArg::Typed(typed) = input else {
            return Err(format!("{name} takes self"));
        };
        let syn::Pat::Ident(param) = &*typed.pat else {
            return Err(format!("{name} takes a pattern"));
        };
        let ty = c_type(&typed.ty, names).map_err(|e| format!("{name}: {e}"))?;
        params.push((param.ident.to_string(), ty));
    }
    let returns = match &item.sig.output {
        syn::ReturnType::Default => None,
        syn::ReturnType::Type(_, ty) => {
            Some(c_type(ty, names).map_err(|e| format!("{name}: {e}"))?)
        }
    };
    Ok(Function {
        docs: docs(&item.attrs),
        name,
        params,
        returns,
    })
}

fn docs(attrs: &[syn::Attribute]) -> Vec<String> {
    attrs
        .iter()
        .filter_map(|attr| match &attr.meta {
            syn::Meta::NameValue(pair) if pair.path.is_ident("doc") => match &pair.value {
                syn::Expr::Lit(syn::ExprLit {
                    lit: syn::Lit::Str(text),
                    ..
                }) => Some(text.value()),
                _ => None,
            },
            _ => None,
        })
        .collect()
}
