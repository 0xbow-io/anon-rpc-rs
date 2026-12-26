use std::{
    collections::BTreeSet,
    fs,
    ops::Range,
    path::{Path, PathBuf},
};

use crate::rust::{
    self, Delim, Fields, Item, ItemKind, Kind, LitKind, Meta, Parsed, Syntax, int_digits, str_value,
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
    fn_params: Option<Vec<String>>,
}

impl CType {
    pub fn void() -> Self {
        Self {
            base: "void".to_owned(),
            pointer: false,
            fn_params: None,
        }
    }

    fn param_list(params: &[String]) -> String {
        if params.is_empty() {
            "void".to_owned()
        } else {
            params.join(", ")
        }
    }

    pub fn declare(&self, name: &str) -> String {
        match &self.fn_params {
            Some(params) => format!("{} (*{name})({})", self.base, Self::param_list(params)),
            None if self.pointer => format!("{} *{name}", self.base),
            None => format!("{} {name}", self.base),
        }
    }

    pub fn text(&self) -> String {
        match &self.fn_params {
            Some(params) => format!("{} (*)({})", self.base, Self::param_list(params)),
            None if self.pointer => format!("{} *", self.base),
            None => self.base.clone(),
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

struct Loaded {
    text: String,
    parsed: Parsed,
}

impl Loaded {
    fn syntax(&self) -> Syntax<'_> {
        self.parsed.view(&self.text)
    }
}

pub fn read_with(lib: &Path, load: Load<'_>) -> Result<Api, String> {
    let mut files = Vec::new();
    let found = items(lib, load, &mut files)?;
    let items = found
        .iter()
        .filter_map(|&(file, node)| {
            let syntax = files.get(file)?.syntax();
            Some((syntax, syntax.node_item(node)?))
        })
        .collect::<Vec<_>>();
    let mut names = Names::default();
    for &(syntax, item) in &items {
        let name = || item.ident.map_or("", |ident| syntax.text(ident)).to_owned();
        match item.kind {
            ItemKind::Type if item.public => {
                names.aliases.insert(name());
            }
            ItemKind::Struct if item.public && repr_c(syntax, &item.attrs) => {
                names.structs.insert(name());
            }
            _ => {}
        }
    }
    let mut api = Api {
        constants: Vec::new(),
        declarations: Vec::new(),
        functions: Vec::new(),
    };
    for &(syntax, item) in &items {
        if attribute(syntax, item_attrs(item), "cfg") && declared(syntax, item)? {
            return Err("a declaration under a cfg leaves the header target-dependent".into());
        }
        match item.kind {
            ItemKind::Const if item.public => api.constants.push(constant(syntax, item, &names)?),
            ItemKind::Type if item.public => api.declarations.push(alias(syntax, item)?),
            ItemKind::Struct if item.public && repr_c(syntax, &item.attrs) => {
                api.declarations.push(structure(syntax, item, &names)?);
            }
            ItemKind::Fn if exported(syntax, &item.attrs)? => {
                api.functions.push(function(syntax, item, &names)?);
            }
            _ => {}
        }
    }
    Ok(api)
}

struct Module {
    file: usize,
    nodes: std::vec::IntoIter<usize>,
    dir: PathBuf,
    gated: bool,
}

fn parse(path: &Path, text: String, files: &mut Vec<Loaded>) -> Result<usize, String> {
    let parsed = rust::parse(&text).map_err(|e| format!("parse {}: {e}", path.display()))?;
    files.push(Loaded { text, parsed });
    Ok(files.len() - 1)
}

fn top_items(files: &[Loaded], file: usize, parent: Option<usize>) -> Vec<usize> {
    let Some(loaded) = files.get(file) else {
        return Vec::new();
    };
    let syntax = loaded.syntax();
    syntax
        .children(parent)
        .into_iter()
        .filter(|&node| syntax.node_item(node).is_some())
        .collect()
}

fn items(
    lib: &Path,
    load: Load<'_>,
    files: &mut Vec<Loaded>,
) -> Result<Vec<(usize, usize)>, String> {
    let dir = lib.parent().ok_or("the crate root has no directory")?;
    let file = parse(lib, load(lib)?, files)?;
    let mut stack = vec![Module {
        file,
        nodes: top_items(files, file, None).into_iter(),
        dir: dir.to_path_buf(),
        gated: false,
    }];
    let mut out = Vec::new();
    // Bound: each pass takes an item of a parsed file, and MODULE_DEPTH_MAX bounds the stack.
    while let Some(module) = stack.last_mut() {
        let Some(node) = module.nodes.next() else {
            stack.pop();
            continue;
        };
        let (file, dir, gated) = (module.file, module.dir.clone(), module.gated);
        let syntax = files
            .get(file)
            .ok_or("a module file went missing")?
            .syntax();
        let item = syntax.node_item(node).ok_or("a module item went missing")?;
        if item.kind != ItemKind::Mod {
            if !gated {
                out.push((file, node));
            } else if exported(syntax, item_attrs(item))? {
                return Err("an export under a cfg leaves the header target-dependent".into());
            }
            continue;
        }
        if stack.len() == MODULE_DEPTH_MAX {
            return Err(format!("modules nested deeper than {MODULE_DEPTH_MAX}"));
        }
        let child = submodule(files, file, node, &dir, gated, load)?;
        stack.push(child);
    }
    Ok(out)
}

fn submodule(
    files: &mut Vec<Loaded>,
    file: usize,
    node: usize,
    dir: &Path,
    gated: bool,
    load: Load<'_>,
) -> Result<Module, String> {
    let syntax = files
        .get(file)
        .ok_or("a module file went missing")?
        .syntax();
    let item = syntax.node_item(node).ok_or("a module item went missing")?;
    let name = item.ident.map_or("", |ident| syntax.text(ident)).to_owned();
    if attribute(syntax, &item.attrs, "path") {
        return Err(format!("module {name} sets a #[path]"));
    }
    let gated = gated || attribute(syntax, &item.attrs, "cfg");
    let (file, parent) = if item.body.is_some() {
        (file, Some(node))
    } else {
        let path = dir.join(format!("{name}.rs"));
        let nested = dir.join(&name).join("mod.rs");
        let child = match load(&path) {
            Ok(text) => parse(&path, text, files)?,
            Err(_) => parse(&nested, load(&nested)?, files)?,
        };
        (child, None)
    };
    Ok(Module {
        file,
        nodes: top_items(files, file, parent).into_iter(),
        dir: dir.join(name),
        gated,
    })
}

fn item_attrs(item: &Item) -> &[usize] {
    match item.kind {
        ItemKind::Fn | ItemKind::Static | ItemKind::Const | ItemKind::Type | ItemKind::Struct => {
            &item.attrs
        }
        _ => &[],
    }
}

fn declared(syntax: Syntax<'_>, item: &Item) -> Result<bool, String> {
    Ok(match item.kind {
        ItemKind::Const | ItemKind::Type => item.public,
        ItemKind::Struct => item.public && repr_c(syntax, &item.attrs),
        _ => exported(syntax, item_attrs(item))?,
    })
}

fn attribute(syntax: Syntax<'_>, attrs: &[usize], name: &str) -> bool {
    attrs.iter().any(|&attr| syntax.attr_is(attr, name))
}

fn list_is(syntax: Syntax<'_>, attr: usize, word: &str) -> bool {
    syntax.attr_list(attr).is_some_and(|tokens| {
        tokens.len() == 1
            && syntax.kind(tokens.start) == Some(Kind::Ident)
            && syntax.text(tokens.start) == word
    })
}

fn repr_c(syntax: Syntax<'_>, attrs: &[usize]) -> bool {
    attrs
        .iter()
        .any(|&attr| syntax.attr_is(attr, "repr") && list_is(syntax, attr, "C"))
}

fn exported(syntax: Syntax<'_>, attrs: &[usize]) -> Result<bool, String> {
    let mut found = false;
    for &attr in attrs {
        let meta = syntax.attrs.get(attr).map(|attr| &attr.meta);
        let list = matches!(meta, Some(Meta::List { .. }));
        let no_mangle = matches!(meta, Some(Meta::Path)) && syntax.attr_is(attr, "no_mangle");
        if no_mangle || list && syntax.attr_is(attr, "unsafe") && list_is(syntax, attr, "no_mangle")
        {
            found = true;
        } else if syntax.attr_is(attr, "export_name") {
            return Err("an export renamed by export_name".into());
        } else if list && syntax.attr_is(attr, "unsafe") {
            let tokens = syntax
                .attr_list(attr)
                .unwrap_or_default()
                .map(|token| syntax.text(token))
                .collect::<Vec<_>>()
                .join(" ");
            if tokens.starts_with("export_name") {
                return Err("an export renamed by export_name".into());
            }
            return Err(format!("an unknown unsafe attribute: {tokens}"));
        }
    }
    Ok(found)
}

fn scalar(syntax: Syntax<'_>, ty: Range<usize>, names: &Names) -> Result<String, String> {
    let plain =
        ty.len() == 1 && syntax.kind(ty.start) == Some(Kind::Ident) && syntax.text(ty.start) != "_";
    if !plain {
        return Err("no C type for a type that is not a plain name".into());
    }
    let ident = syntax.text(ty.start).to_owned();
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

fn c_type(syntax: Syntax<'_>, ty: Range<usize>, names: &Names) -> Result<CType, String> {
    let word = |at: usize| {
        syntax.kind(at) == Some(Kind::Ident)
            && matches!(syntax.text(at), "unsafe" | "extern" | "fn")
    };
    if !ty.is_empty() && word(ty.start) {
        return function_pointer(syntax, ty, names);
    }
    plain_type(syntax, ty, names)
}

fn plain_type(syntax: Syntax<'_>, ty: Range<usize>, names: &Names) -> Result<CType, String> {
    if syntax.kind(ty.start) != Some(Kind::Punct(b'*')) || ty.is_empty() {
        return Ok(CType {
            base: scalar(syntax, ty, names)?,
            pointer: false,
            fn_params: None,
        });
    }
    let constant = syntax.text(ty.start + 1) == "const";
    let target = scalar(syntax, ty.start + 2..ty.end, names)?;
    Ok(CType {
        base: if constant {
            format!("const {target}")
        } else {
            target
        },
        pointer: true,
        fn_params: None,
    })
}

fn function_pointer(syntax: Syntax<'_>, ty: Range<usize>, names: &Names) -> Result<CType, String> {
    let mut at = ty.start;
    if syntax.text(at) == "unsafe" {
        at += 1;
    }
    let c_abi =
        syntax.text(at) == "extern" && str_value(syntax.text(at + 1)).is_some_and(|abi| abi == "C");
    if !c_abi
        || syntax.text(at + 2) != "fn"
        || syntax.kind(at + 3) != Some(Kind::Open(Delim::Paren))
    {
        return Err("a function pointer that is not extern \"C\"".into());
    }
    let mut params = Vec::new();
    let (mut start, mut depth) = (at + 4, 0usize);
    let mut close = None;
    // Bound: each pass reads one token of the type.
    for index in at + 4..ty.end {
        match syntax.kind(index) {
            Some(Kind::Open(_)) => depth += 1,
            Some(Kind::Close(_)) if depth > 0 => depth -= 1,
            Some(Kind::Close(Delim::Paren)) => {
                if index > start {
                    params.push(plain_type(syntax, start..index, names)?.text());
                }
                close = Some(index);
                break;
            }
            Some(Kind::Punct(b',')) if depth == 0 => {
                params.push(plain_type(syntax, start..index, names)?.text());
                start = index + 1;
            }
            _ => {}
        }
    }
    let close = close.ok_or("a function pointer without its parameter list's end")?;
    let rest = close + 1..ty.end;
    let base = if rest.is_empty() {
        "void".to_owned()
    } else if syntax.kind(rest.start) == Some(Kind::Punct(b'-'))
        && syntax.kind(rest.start + 1) == Some(Kind::Punct(b'>'))
    {
        plain_type(syntax, rest.start + 2..rest.end, names)?.text()
    } else {
        return Err("a function pointer with tokens after its parameters".into());
    };
    Ok(CType {
        base,
        pointer: false,
        fn_params: Some(params),
    })
}

fn int_text(syntax: Syntax<'_>, token: usize) -> Option<String> {
    if syntax.kind(token) != Some(Kind::Literal(LitKind::Int)) {
        return None;
    }
    let (value, suffix) = int_digits(syntax.text(token))?;
    (!matches!(suffix, "f32" | "f64")).then(|| value.to_string())
}

fn constant(syntax: Syntax<'_>, item: &Item, names: &Names) -> Result<Constant, String> {
    let name = item.ident.map_or("", |ident| syntax.text(ident)).to_owned();
    let value = item.value.clone().unwrap_or_default();
    let digits = match value.len() {
        1 => int_text(syntax, value.start),
        2 if syntax.kind(value.start) == Some(Kind::Punct(b'-')) => {
            int_text(syntax, value.start + 1).map(|digits| format!("-{digits}"))
        }
        _ => None,
    };
    let value = digits.ok_or_else(|| format!("{name} is not an integer literal"))?;
    let ty = scalar(syntax, item.ty.clone().unwrap_or_default(), names)
        .map_err(|e| format!("{name}: {e}"))?;
    Ok(Constant {
        aliased: names.aliases.contains(&ty),
        name,
        value,
    })
}

fn alias(syntax: Syntax<'_>, item: &Item) -> Result<Declaration, String> {
    let name = item.ident.map_or("", |ident| syntax.text(ident)).to_owned();
    if item.generic_params > 0 {
        return Err(format!("{name} is generic"));
    }
    let target = scalar(
        syntax,
        item.ty.clone().unwrap_or_default(),
        &Names::default(),
    )
    .map_err(|e| format!("{name}: {e}"))?;
    Ok(Declaration::Alias { name, target })
}

fn structure(syntax: Syntax<'_>, item: &Item, names: &Names) -> Result<Declaration, String> {
    let name = item.ident.map_or("", |ident| syntax.text(ident)).to_owned();
    if item.shape != Fields::Named {
        return Err(format!("{name} has no named fields"));
    }
    if item.generic_params > 0 {
        return Err(format!("{name} is generic"));
    }
    let mut fields = Vec::new();
    for field in &item.fields {
        let field_name = field
            .ident
            .map(|ident| syntax.text(ident))
            .ok_or("a named field without a name")?;
        let ty = c_type(syntax, field.ty.clone(), names)
            .map_err(|e| format!("{name}.{field_name}: {e}"))?;
        fields.push((field_name.to_owned(), ty));
    }
    Ok(Declaration::Struct { name, fields })
}

fn function(syntax: Syntax<'_>, item: &Item, names: &Names) -> Result<Function, String> {
    let name = item.ident.map_or("", |ident| syntax.text(ident)).to_owned();
    let c_abi = item
        .abi
        .and_then(|abi| str_value(syntax.text(abi)))
        .is_some_and(|abi| abi == "C");
    let generic = item.generic_params > 0;
    if !item.public || !c_abi || generic || item.variadic {
        return Err(format!(
            "{name} is not a public, non-generic extern \"C\" function"
        ));
    }
    let mut params = Vec::new();
    for param in &item.params {
        if param.receiver {
            return Err(format!("{name} takes self"));
        }
        let Some(binding) = param.binding else {
            return Err(format!("{name} takes a pattern"));
        };
        let ty = c_type(syntax, param.ty.clone(), names).map_err(|e| format!("{name}: {e}"))?;
        params.push((syntax.text(binding).to_owned(), ty));
    }
    let returns = match item.output.clone() {
        None => None,
        Some(ty) => Some(c_type(syntax, ty, names).map_err(|e| format!("{name}: {e}"))?),
    };
    Ok(Function {
        docs: item
            .attrs
            .iter()
            .filter_map(|&attr| syntax.doc_value(attr))
            .collect(),
        name,
        params,
        returns,
    })
}
