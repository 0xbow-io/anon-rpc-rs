#![expect(
    clippy::items_after_statements,
    clippy::option_option,
    clippy::redundant_closure_call,
    clippy::semicolon_if_nothing_returned,
    clippy::single_match,
    clippy::too_many_lines,
    clippy::unreadable_literal,
    reason = "the derive's output, kept as it wrote it"
)]

use std::collections::BTreeMap;

use super::{
    Adjacent, Any, External, Flat, FlatDeny, FlatTagged, Generic, Inner, Keyed, Long, Loose, Obj,
    Pair, Strict, Tagged, Tagged2, Unit, Untagged, Wrap,
};

#[automatically_derived]
impl ::json::Decode for Strict {
    const FIELDS: ::core::option::Option<&'static [&'static str]> =
        ::core::option::Option::Some(&["a", "b", "k"]);
    fn decode(parser: &mut ::json::Parser<'_>) -> ::core::result::Result<Self, ::json::Error> {
        {
            struct __Slots {
                __field0: ::core::option::Option<Option<u64>>,
                __field1: ::core::option::Option<Vec<bool>>,
                __field2: ::core::option::Option<Option<String>>,
            }
            impl ::json::de::SlotsTable for __Slots {
                const TABLE: ::json::de::StructTable<'static> = ::json::de::StructTable {
                    expecting: "struct Strict",
                    keys: "abk",
                    key_ends: &[1u16, 2u16, 3u16],
                    key_fields: &[0u8, 1u8, 2u8],
                    deny_unknown_fields: true,
                    order: &[
                        ::json::de::KeyField {
                            words: [
                                ::core::primitive::u64::to_le_bytes(8801u64),
                                ::core::primitive::u64::to_le_bytes(0u64),
                            ],
                            len: 2u8,
                            sorted_next: 1u8,
                            sorted_rank: 0u8,
                        },
                        ::json::de::KeyField {
                            words: [
                                ::core::primitive::u64::to_le_bytes(8802u64),
                                ::core::primitive::u64::to_le_bytes(0u64),
                            ],
                            len: 2u8,
                            sorted_next: 2u8,
                            sorted_rank: 1u8,
                        },
                        ::json::de::KeyField {
                            words: [
                                ::core::primitive::u64::to_le_bytes(8811u64),
                                ::core::primitive::u64::to_le_bytes(0u64),
                            ],
                            len: 2u8,
                            sorted_next: 3u8,
                            sorted_rank: 2u8,
                        },
                    ],
                    names_only: true,
                };
            }
            impl<'__a> ::json::de::FieldSlots<'__a> for __Slots {
                #[inline]
                fn field(
                    &mut self,
                    parser: &mut ::json::Parser<'__a>,
                    index: usize,
                ) -> ::core::result::Result<(), ::json::Error> {
                    match index {
                        0usize => {
                            self.__field0 = ::core::option::Option::Some(
                                <Option<u64> as ::json::Decode>::decode(parser)?,
                            )
                        }
                        1usize => {
                            self.__field1 = ::core::option::Option::Some(
                                <Vec<bool> as ::json::Decode>::decode(parser)?,
                            )
                        }
                        2usize => {
                            self.__field2 = ::core::option::Option::Some(
                                <Option<String> as ::json::Decode>::decode(parser)?,
                            )
                        }
                        _ => {}
                    }
                    ::core::result::Result::Ok(())
                }
            }
            let mut __slots = __Slots {
                __field0: ::core::option::Option::None,
                __field1: ::core::option::Option::None,
                __field2: ::core::option::Option::None,
            };
            ::json::de::decode_slots(parser, &mut __slots)?;
            let __Slots {
                __field0,
                __field1,
                __field2,
            } = __slots;
            let __built: ::core::result::Result<_, ::json::Error> = (|| {
                let __value0 = ::json::de::take(__field0, "a")?;
                let __value1 = __field1.unwrap_or_default();
                let __value2 = ::json::de::take(__field2, "k")?;
                ::core::result::Result::Ok(Self {
                    a: __value0,
                    b: __value1,
                    k: __value2,
                })
            })();
            __built.map_err(|error| ::json::de::fix(parser, error))
        }
    }
}

#[automatically_derived]
impl ::json::Encode for Strict {
    fn encode(&self, writer: &mut ::json::Writer) {
        writer.begin_object();
        let mut first = true;
        writer.quoted_key(&mut first, "\"a\":");
        ::json::Encode::encode(&self.a, writer);
        writer.quoted_key(&mut first, "\"b\":");
        ::json::Encode::encode(&self.b, writer);
        writer.quoted_key(&mut first, "\"k\":");
        ::json::Encode::encode(&self.k, writer);
        writer.end_object();
    }
    fn encode_value(&self) -> ::json::Value {
        {
            let mut map = ::json::Map::with_capacity(3usize);
            map.insert(
                ::std::string::String::from("a"),
                ::json::Encode::encode_value(&self.a),
            );
            map.insert(
                ::std::string::String::from("b"),
                ::json::Encode::encode_value(&self.b),
            );
            map.insert(
                ::std::string::String::from("k"),
                ::json::Encode::encode_value(&self.k),
            );
            ::json::Value::Object(map)
        }
    }
}

#[automatically_derived]
impl ::json::Decode for Loose {
    const FIELDS: ::core::option::Option<&'static [&'static str]> =
        ::core::option::Option::Some(&["a", "", "b", "k"]);
    fn decode(parser: &mut ::json::Parser<'_>) -> ::core::result::Result<Self, ::json::Error> {
        {
            struct __Slots {
                __field0: ::core::option::Option<u64>,
                __field1: ::core::option::Option<Option<Strict>>,
                __field2: ::core::option::Option<Option<bool>>,
            }
            impl ::json::de::SlotsTable for __Slots {
                const TABLE: ::json::de::StructTable<'static> = ::json::de::StructTable {
                    expecting: "struct Loose",
                    keys: "abk",
                    key_ends: &[1u16, 1u16, 2u16, 3u16],
                    key_fields: &[0u8, 1u8, 1u8, 2u8],
                    deny_unknown_fields: false,
                    order: &[
                        ::json::de::KeyField {
                            words: [
                                ::core::primitive::u64::to_le_bytes(8801u64),
                                ::core::primitive::u64::to_le_bytes(0u64),
                            ],
                            len: 2u8,
                            sorted_next: 1u8,
                            sorted_rank: 0u8,
                        },
                        ::json::de::KeyField {
                            words: [
                                ::core::primitive::u64::to_le_bytes(8802u64),
                                ::core::primitive::u64::to_le_bytes(0u64),
                            ],
                            len: 2u8,
                            sorted_next: 2u8,
                            sorted_rank: 1u8,
                        },
                        ::json::de::KeyField {
                            words: [
                                ::core::primitive::u64::to_le_bytes(8811u64),
                                ::core::primitive::u64::to_le_bytes(0u64),
                            ],
                            len: 2u8,
                            sorted_next: 3u8,
                            sorted_rank: 2u8,
                        },
                    ],
                    names_only: false,
                };
            }
            impl<'__a> ::json::de::FieldSlots<'__a> for __Slots {
                #[inline]
                fn field(
                    &mut self,
                    parser: &mut ::json::Parser<'__a>,
                    index: usize,
                ) -> ::core::result::Result<(), ::json::Error> {
                    match index {
                        0usize => {
                            self.__field0 = ::core::option::Option::Some(
                                <u64 as ::json::Decode>::decode(parser)?,
                            )
                        }
                        1usize => {
                            self.__field1 = ::core::option::Option::Some(
                                <Option<Strict> as ::json::Decode>::decode(parser)?,
                            )
                        }
                        2usize => {
                            self.__field2 = ::core::option::Option::Some(
                                <Option<bool> as ::json::Decode>::decode(parser)?,
                            )
                        }
                        _ => {}
                    }
                    ::core::result::Result::Ok(())
                }
            }
            let mut __slots = __Slots {
                __field0: ::core::option::Option::None,
                __field1: ::core::option::Option::None,
                __field2: ::core::option::Option::None,
            };
            ::json::de::decode_slots(parser, &mut __slots)?;
            let __Slots {
                __field0,
                __field1,
                __field2,
            } = __slots;
            let __built: ::core::result::Result<_, ::json::Error> = (|| {
                let __value0 = ::json::de::take(__field0, "a")?;
                let __value1 = ::json::de::take(__field1, "b")?;
                let __value2 = __field2.unwrap_or_default();
                ::core::result::Result::Ok(Self {
                    a: __value0,
                    b: __value1,
                    k: __value2,
                })
            })();
            __built.map_err(|error| ::json::de::fix(parser, error))
        }
    }
}

#[automatically_derived]
impl ::json::Encode for Loose {
    fn encode(&self, writer: &mut ::json::Writer) {
        writer.begin_object();
        let mut first = true;
        writer.quoted_key(&mut first, "\"a\":");
        ::json::Encode::encode(&self.a, writer);
        writer.quoted_key(&mut first, "\"b\":");
        ::json::Encode::encode(&self.b, writer);
        if !Option::is_none(&self.k) {
            writer.quoted_key(&mut first, "\"k\":");
            ::json::Encode::encode(&self.k, writer);
        }
        writer.end_object();
    }
    fn encode_value(&self) -> ::json::Value {
        {
            let mut map = ::json::Map::with_capacity(3usize);
            map.insert(
                ::std::string::String::from("a"),
                ::json::Encode::encode_value(&self.a),
            );
            map.insert(
                ::std::string::String::from("b"),
                ::json::Encode::encode_value(&self.b),
            );
            if !Option::is_none(&self.k) {
                map.insert(
                    ::std::string::String::from("k"),
                    ::json::Encode::encode_value(&self.k),
                );
            }
            ::json::Value::Object(map)
        }
    }
}

#[automatically_derived]
impl<T: ::json::Decode> ::json::Decode for Generic<T> {
    const FIELDS: ::core::option::Option<&'static [&'static str]> =
        ::core::option::Option::Some(&["a", "b"]);
    fn decode(parser: &mut ::json::Parser<'_>) -> ::core::result::Result<Self, ::json::Error> {
        {
            fn __index(key: &str) -> ::core::option::Option<usize> {
                match key {
                    "a" => ::core::option::Option::Some(0usize),
                    "b" => ::core::option::Option::Some(1usize),
                    _ => ::core::option::Option::None,
                }
            }
            const __FIELDS: &[&str] = &["a", "b"];
            const SHAPE: ::json::de::StructShape = ::json::de::StructShape {
                expecting: "struct Generic",
                fields: __FIELDS,
                expected: __FIELDS,
                index: __index,
                deny_unknown_fields: true,
            };
            let mut __field0: ::core::option::Option<T> = ::core::option::Option::None;
            let mut __field1: ::core::option::Option<Option<T>> = ::core::option::Option::None;
            static ORDER: ::json::de::StructTable<'static> = ::json::de::StructTable {
                expecting: "struct Generic",
                keys: "ab",
                key_ends: &[1u16, 2u16],
                key_fields: &[0u8, 1u8],
                deny_unknown_fields: true,
                order: &[
                    ::json::de::KeyField {
                        words: [
                            ::core::primitive::u64::to_le_bytes(8801u64),
                            ::core::primitive::u64::to_le_bytes(0u64),
                        ],
                        len: 2u8,
                        sorted_next: 1u8,
                        sorted_rank: 0u8,
                    },
                    ::json::de::KeyField {
                        words: [
                            ::core::primitive::u64::to_le_bytes(8802u64),
                            ::core::primitive::u64::to_le_bytes(0u64),
                        ],
                        len: 2u8,
                        sorted_next: 2u8,
                        sorted_rank: 1u8,
                    },
                ],
                names_only: true,
            };
            ::json::de::decode_struct_ordered(parser, &SHAPE, &ORDER, &mut |parser, index| {
                match index {
                    0usize => {
                        __field0 =
                            ::core::option::Option::Some(<T as ::json::Decode>::decode(parser)?)
                    }
                    1usize => {
                        __field1 = ::core::option::Option::Some(
                            <Option<T> as ::json::Decode>::decode(parser)?,
                        )
                    }
                    _ => {}
                }
                ::core::result::Result::Ok(())
            })?;
            let __built: ::core::result::Result<_, ::json::Error> = (|| {
                let __value0 = ::json::de::take(__field0, "a")?;
                let __value1 = __field1.unwrap_or_default();
                ::core::result::Result::Ok(Self {
                    a: __value0,
                    b: __value1,
                })
            })();
            __built.map_err(|error| ::json::de::fix(parser, error))
        }
    }
}

#[automatically_derived]
impl<T: ::json::Encode> ::json::Encode for Generic<T> {
    fn encode(&self, writer: &mut ::json::Writer) {
        writer.begin_object();
        let mut first = true;
        writer.quoted_key(&mut first, "\"a\":");
        ::json::Encode::encode(&self.a, writer);
        writer.quoted_key(&mut first, "\"b\":");
        ::json::Encode::encode(&self.b, writer);
        writer.end_object();
    }
    fn encode_value(&self) -> ::json::Value {
        {
            let mut map = ::json::Map::with_capacity(2usize);
            map.insert(
                ::std::string::String::from("a"),
                ::json::Encode::encode_value(&self.a),
            );
            map.insert(
                ::std::string::String::from("b"),
                ::json::Encode::encode_value(&self.b),
            );
            ::json::Value::Object(map)
        }
    }
}

#[automatically_derived]
impl ::json::Decode for Inner {
    const FIELDS: ::core::option::Option<&'static [&'static str]> =
        ::core::option::Option::Some(&["b", "k"]);
    fn decode(parser: &mut ::json::Parser<'_>) -> ::core::result::Result<Self, ::json::Error> {
        {
            struct __Slots {
                __field0: ::core::option::Option<Option<bool>>,
                __field1: ::core::option::Option<Option<String>>,
            }
            impl ::json::de::SlotsTable for __Slots {
                const TABLE: ::json::de::StructTable<'static> = ::json::de::StructTable {
                    expecting: "struct Inner",
                    keys: "bk",
                    key_ends: &[1u16, 2u16],
                    key_fields: &[0u8, 1u8],
                    deny_unknown_fields: false,
                    order: &[
                        ::json::de::KeyField {
                            words: [
                                ::core::primitive::u64::to_le_bytes(8802u64),
                                ::core::primitive::u64::to_le_bytes(0u64),
                            ],
                            len: 2u8,
                            sorted_next: 1u8,
                            sorted_rank: 0u8,
                        },
                        ::json::de::KeyField {
                            words: [
                                ::core::primitive::u64::to_le_bytes(8811u64),
                                ::core::primitive::u64::to_le_bytes(0u64),
                            ],
                            len: 2u8,
                            sorted_next: 2u8,
                            sorted_rank: 1u8,
                        },
                    ],
                    names_only: true,
                };
            }
            impl<'__a> ::json::de::FieldSlots<'__a> for __Slots {
                #[inline]
                fn field(
                    &mut self,
                    parser: &mut ::json::Parser<'__a>,
                    index: usize,
                ) -> ::core::result::Result<(), ::json::Error> {
                    match index {
                        0usize => {
                            self.__field0 = ::core::option::Option::Some(
                                <Option<bool> as ::json::Decode>::decode(parser)?,
                            )
                        }
                        1usize => {
                            self.__field1 = ::core::option::Option::Some(
                                <Option<String> as ::json::Decode>::decode(parser)?,
                            )
                        }
                        _ => {}
                    }
                    ::core::result::Result::Ok(())
                }
            }
            let mut __slots = __Slots {
                __field0: ::core::option::Option::None,
                __field1: ::core::option::Option::None,
            };
            ::json::de::decode_slots(parser, &mut __slots)?;
            let __Slots { __field0, __field1 } = __slots;
            let __built: ::core::result::Result<_, ::json::Error> = (|| {
                let __value0 = __field0.unwrap_or_default();
                let __value1 = __field1.unwrap_or_default();
                ::core::result::Result::Ok(Self {
                    b: __value0,
                    k: __value1,
                })
            })();
            __built.map_err(|error| ::json::de::fix(parser, error))
        }
    }
}

#[automatically_derived]
impl ::json::Encode for Inner {
    fn encode(&self, writer: &mut ::json::Writer) {
        writer.begin_object();
        let mut first = true;
        writer.quoted_key(&mut first, "\"b\":");
        ::json::Encode::encode(&self.b, writer);
        writer.quoted_key(&mut first, "\"k\":");
        ::json::Encode::encode(&self.k, writer);
        writer.end_object();
    }
    fn encode_value(&self) -> ::json::Value {
        {
            let mut map = ::json::Map::with_capacity(2usize);
            map.insert(
                ::std::string::String::from("b"),
                ::json::Encode::encode_value(&self.b),
            );
            map.insert(
                ::std::string::String::from("k"),
                ::json::Encode::encode_value(&self.k),
            );
            ::json::Value::Object(map)
        }
    }
}

#[automatically_derived]
impl ::json::Decode for Flat {
    fn decode(parser: &mut ::json::Parser<'_>) -> ::core::result::Result<Self, ::json::Error> {
        {
            fn __index(key: &str) -> ::core::option::Option<usize> {
                match key {
                    "a" => ::core::option::Option::Some(0usize),
                    _ => ::core::option::Option::None,
                }
            }
            const __FIELDS: &[&str] = &["a"];
            const SHAPE: ::json::de::StructShape = ::json::de::StructShape {
                expecting: "struct Flat",
                fields: __FIELDS,
                expected: __FIELDS,
                index: __index,
                deny_unknown_fields: false,
            };
            let mut __field0: ::core::option::Option<Option<u64>> = ::core::option::Option::None;
            let mut __rest = ::std::vec::Vec::new();
            ::json::de::decode_struct_flat(
                parser,
                &SHAPE,
                &mut |parser, index| {
                    match index {
                        0usize => {
                            __field0 = ::core::option::Option::Some(
                                <Option<u64> as ::json::Decode>::decode(parser)?,
                            )
                        }
                        _ => {}
                    }
                    ::core::result::Result::Ok(())
                },
                &mut __rest,
            )?;
            let __built: ::core::result::Result<_, ::json::Error> = (|| {
                let __value0 = ::json::de::take(__field0, "a")?;
                let __flat1 = ::json::de::take_flat::<Inner>(&mut __rest)?;
                ::core::result::Result::Ok(Self {
                    a: __value0,
                    rest: __flat1,
                })
            })();
            __built.map_err(|error| ::json::de::fix(parser, error))
        }
    }
}

#[automatically_derived]
impl ::json::Encode for Flat {
    fn encode(&self, writer: &mut ::json::Writer) {
        writer.begin_object();
        let mut first = true;
        writer.quoted_key(&mut first, "\"a\":");
        ::json::Encode::encode(&self.a, writer);
        let mark = writer.len();
        ::json::Encode::encode(&self.rest, writer);
        writer.splice_flat(mark, &mut first);
        writer.end_object();
    }
}

#[automatically_derived]
impl ::json::Decode for Tagged {
    fn decode(parser: &mut ::json::Parser<'_>) -> ::core::result::Result<Self, ::json::Error> {
        fn __variant(key: &str) -> ::core::option::Option<usize> {
            match key {
                "a" => ::core::option::Option::Some(0usize),
                "b" => ::core::option::Option::Some(1usize),
                "" => ::core::option::Option::Some(2usize),
                "k" => ::core::option::Option::Some(3usize),
                _ => ::core::option::Option::None,
            }
        }
        const SHAPE: ::json::de::TaggedShape = ::json::de::TaggedShape {
            expecting: "internally tagged enum Tagged",
            tag: "k",
            variants: &["a", "b", "", "k"],
            count: 4,
            index: __variant,
        };
        let mut out = ::core::option::Option::None;
        ::json::de::decode_internally_tagged(parser, &SHAPE, &mut |parser, index| {
            out = ::core::option::Option::Some(match index {
                0usize => {
                    ({
                        struct __Slots {
                            __field0: ::core::option::Option<Option<u64>>,
                        }
                        impl ::json::de::SlotsTable for __Slots {
                            const TABLE: ::json::de::StructTable<'static> =
                                ::json::de::StructTable {
                                    expecting: "struct variant Tagged::A",
                                    keys: "b",
                                    key_ends: &[1u16],
                                    key_fields: &[0u8],
                                    deny_unknown_fields: false,
                                    order: &[::json::de::KeyField {
                                        words: [
                                            ::core::primitive::u64::to_le_bytes(8802u64),
                                            ::core::primitive::u64::to_le_bytes(0u64),
                                        ],
                                        len: 2u8,
                                        sorted_next: 1u8,
                                        sorted_rank: 0u8,
                                    }],
                                    names_only: true,
                                };
                        }
                        impl<'__a> ::json::de::FieldSlots<'__a> for __Slots {
                            #[inline]
                            fn field(
                                &mut self,
                                parser: &mut ::json::Parser<'__a>,
                                index: usize,
                            ) -> ::core::result::Result<(), ::json::Error>
                            {
                                match index {
                                    0usize => {
                                        self.__field0 = ::core::option::Option::Some(
                                            <Option<u64> as ::json::Decode>::decode(parser)?,
                                        )
                                    }
                                    _ => {}
                                }
                                ::core::result::Result::Ok(())
                            }
                        }
                        let mut __slots = __Slots {
                            __field0: ::core::option::Option::None,
                        };
                        ::json::de::decode_slots(parser, &mut __slots)?;
                        let __Slots { __field0 } = __slots;
                        let __built: ::core::result::Result<_, ::json::Error> = (|| {
                            let __value0 = ::json::de::take(__field0, "b")?;
                            ::core::result::Result::Ok(Self::A { b: __value0 })
                        })(
                        );
                        __built.map_err(|error| ::json::de::fix(parser, error))
                    })?
                }
                1usize => Self::B(<Generic<bool> as ::json::Decode>::decode(parser)?),
                2usize => {
                    ::json::de::decode_tagged_unit(parser)?;
                    Self::Empty
                }
                _ => Self::K(<Any as ::json::Decode>::decode(parser)?),
            });
            ::core::result::Result::Ok(())
        })?;
        out.ok_or_else(|| ::json::Error::missing_field("k"))
    }
}

#[automatically_derived]
impl ::json::Encode for Tagged {
    fn encode(&self, writer: &mut ::json::Writer) {
        match self {
            Self::A { b: __field0 } => {
                writer.begin_tagged("k", "a");
                let mut first = false;
                writer.quoted_key(&mut first, "\"b\":");
                ::json::Encode::encode(__field0, writer);
                writer.end_object();
            }
            Self::B(inner) => {
                writer.begin_tagged("k", "b");
                let mark = writer.len();
                ::json::Encode::encode(inner, writer);
                writer.splice_tagged(mark);
            }
            Self::Empty => {
                writer.begin_tagged("k", "");
                writer.end_object();
            }
            Self::K(inner) => {
                writer.begin_tagged("k", "k");
                let mark = writer.len();
                ::json::Encode::encode(inner, writer);
                writer.splice_tagged(mark);
            }
        }
    }
}

#[automatically_derived]
impl ::json::Decode for Adjacent {
    fn decode(parser: &mut ::json::Parser<'_>) -> ::core::result::Result<Self, ::json::Error> {
        fn __variant(key: &str) -> ::core::option::Option<usize> {
            match key {
                "a" => ::core::option::Option::Some(0usize),
                "b" => ::core::option::Option::Some(1usize),
                "k" => ::core::option::Option::Some(2usize),
                _ => ::core::option::Option::None,
            }
        }
        const SHAPE: ::json::de::AdjacentShape = ::json::de::AdjacentShape {
            expecting: "adjacently tagged enum Adjacent",
            tag: "k",
            content: "a",
            keys: "\"k\" or \"a\"",
            variants: &["a", "b", "k"],
            index: __variant,
            deny_unknown_fields: true,
        };
        let mut out = ::core::option::Option::None;
        ::json::de::decode_adjacently_tagged(parser, &SHAPE, &mut |parser, index, present| {
            out = ::core::option::Option::Some(match index {
                0usize => Self::A(if present {
                    <u64 as ::json::Decode>::decode(parser)?
                } else {
                    <u64 as ::json::Decode>::absent("a")?
                }),
                1usize => {
                    if !present {
                        return ::core::result::Result::Err(::json::Error::missing_field("a"));
                    }
                    ({
                        struct __Slots {
                            __field0: ::core::option::Option<Option<bool>>,
                        }
                        impl ::json::de::SlotsTable for __Slots {
                            const TABLE: ::json::de::StructTable<'static> =
                                ::json::de::StructTable {
                                    expecting: "struct variant Adjacent::B",
                                    keys: "k",
                                    key_ends: &[1u16],
                                    key_fields: &[0u8],
                                    deny_unknown_fields: true,
                                    order: &[::json::de::KeyField {
                                        words: [
                                            ::core::primitive::u64::to_le_bytes(8811u64),
                                            ::core::primitive::u64::to_le_bytes(0u64),
                                        ],
                                        len: 2u8,
                                        sorted_next: 1u8,
                                        sorted_rank: 0u8,
                                    }],
                                    names_only: true,
                                };
                        }
                        impl<'__a> ::json::de::FieldSlots<'__a> for __Slots {
                            #[inline]
                            fn field(
                                &mut self,
                                parser: &mut ::json::Parser<'__a>,
                                index: usize,
                            ) -> ::core::result::Result<(), ::json::Error>
                            {
                                match index {
                                    0usize => {
                                        self.__field0 = ::core::option::Option::Some(
                                            <Option<bool> as ::json::Decode>::decode(parser)?,
                                        )
                                    }
                                    _ => {}
                                }
                                ::core::result::Result::Ok(())
                            }
                        }
                        let mut __slots = __Slots {
                            __field0: ::core::option::Option::None,
                        };
                        ::json::de::decode_slots(parser, &mut __slots)?;
                        let __Slots { __field0 } = __slots;
                        let __built: ::core::result::Result<_, ::json::Error> = (|| {
                            let __value0 = ::json::de::take(__field0, "k")?;
                            ::core::result::Result::Ok(Self::B { k: __value0 })
                        })(
                        );
                        __built.map_err(|error| ::json::de::fix(parser, error))
                    })?
                }
                _ => {
                    if present {
                        ::json::de::decode_unit_content(parser, "unit variant Adjacent::K")?;
                    }
                    Self::K
                }
            });
            ::core::result::Result::Ok(())
        })?;
        out.ok_or_else(|| ::json::Error::missing_field("k"))
    }
}

#[automatically_derived]
impl ::json::Encode for Adjacent {
    fn encode(&self, writer: &mut ::json::Writer) {
        match self {
            Self::A(inner) => {
                writer.begin_tagged("k", "a");
                let mut first = false;
                writer.quoted_key(&mut first, "\"a\":");
                ::json::Encode::encode(inner, writer);
                writer.end_object();
            }
            Self::B { k: __field0 } => {
                writer.begin_tagged("k", "b");
                let mut first = false;
                writer.quoted_key(&mut first, "\"a\":");
                writer.begin_object();
                let mut first = true;
                writer.quoted_key(&mut first, "\"k\":");
                ::json::Encode::encode(__field0, writer);
                writer.end_object();
                writer.end_object();
            }
            Self::K => {
                writer.begin_tagged("k", "k");
                writer.end_object();
            }
        }
    }
    fn encode_value(&self) -> ::json::Value {
        match self {
            Self::A(inner) => {
                let mut map = ::json::Map::with_capacity(2usize);
                map.insert(
                    ::std::string::String::from("k"),
                    ::json::Value::String(::std::string::String::from("a")),
                );
                map.insert(
                    ::std::string::String::from("a"),
                    ::json::Encode::encode_value(inner),
                );
                ::json::Value::Object(map)
            }
            Self::B { k: __field0 } => {
                let mut map = ::json::Map::with_capacity(2usize);
                map.insert(
                    ::std::string::String::from("k"),
                    ::json::Value::String(::std::string::String::from("b")),
                );
                map.insert(::std::string::String::from("a"), {
                    let mut map = ::json::Map::with_capacity(1usize);
                    map.insert(
                        ::std::string::String::from("k"),
                        ::json::Encode::encode_value(__field0),
                    );
                    ::json::Value::Object(map)
                });
                ::json::Value::Object(map)
            }
            Self::K => {
                let mut map = ::json::Map::with_capacity(1usize);
                map.insert(
                    ::std::string::String::from("k"),
                    ::json::Value::String(::std::string::String::from("k")),
                );
                ::json::Value::Object(map)
            }
        }
    }
}

#[automatically_derived]
impl ::json::Decode for External {
    fn decode(parser: &mut ::json::Parser<'_>) -> ::core::result::Result<Self, ::json::Error> {
        fn __variant(key: &str) -> ::core::option::Option<usize> {
            match key {
                "a" => ::core::option::Option::Some(0usize),
                "b" => ::core::option::Option::Some(1usize),
                "k" => ::core::option::Option::Some(2usize),
                "" => ::core::option::Option::Some(3usize),
                _ => ::core::option::Option::None,
            }
        }
        const SHAPE: ::json::de::ExternalShape = ::json::de::ExternalShape {
            variants: &["a", "b", "k", ""],
            index: __variant,
        };
        let mut out = ::core::option::Option::None;
        ::json::de::decode_external(parser, &SHAPE, &mut |parser, index, present| {
            out = ::core::option::Option::Some(match index {
                0usize => {
                    if !present {
                        return ::core::result::Result::Err(::json::de::bare_variant(
                            "newtype variant",
                        ));
                    }
                    Self::A(<u64 as ::json::Decode>::decode(parser)?)
                }
                1usize => {
                    if !present {
                        return ::core::result::Result::Err(::json::de::bare_variant(
                            "struct variant",
                        ));
                    }
                    if let ::core::option::Option::Some(error) =
                        ::json::de::buffered_mismatch(parser, "struct variant")
                    {
                        return ::core::result::Result::Err(error);
                    }
                    ({
                        struct __Slots {
                            __field0: ::core::option::Option<Option<bool>>,
                        }
                        impl ::json::de::SlotsTable for __Slots {
                            const TABLE: ::json::de::StructTable<'static> =
                                ::json::de::StructTable {
                                    expecting: "struct variant External::B",
                                    keys: "k",
                                    key_ends: &[1u16],
                                    key_fields: &[0u8],
                                    deny_unknown_fields: false,
                                    order: &[::json::de::KeyField {
                                        words: [
                                            ::core::primitive::u64::to_le_bytes(8811u64),
                                            ::core::primitive::u64::to_le_bytes(0u64),
                                        ],
                                        len: 2u8,
                                        sorted_next: 1u8,
                                        sorted_rank: 0u8,
                                    }],
                                    names_only: true,
                                };
                        }
                        impl<'__a> ::json::de::FieldSlots<'__a> for __Slots {
                            #[inline]
                            fn field(
                                &mut self,
                                parser: &mut ::json::Parser<'__a>,
                                index: usize,
                            ) -> ::core::result::Result<(), ::json::Error>
                            {
                                match index {
                                    0usize => {
                                        self.__field0 = ::core::option::Option::Some(
                                            <Option<bool> as ::json::Decode>::decode(parser)?,
                                        )
                                    }
                                    _ => {}
                                }
                                ::core::result::Result::Ok(())
                            }
                        }
                        let mut __slots = __Slots {
                            __field0: ::core::option::Option::None,
                        };
                        ::json::de::decode_slots(parser, &mut __slots)?;
                        let __Slots { __field0 } = __slots;
                        let __built: ::core::result::Result<_, ::json::Error> = (|| {
                            let __value0 = ::json::de::take(__field0, "k")?;
                            ::core::result::Result::Ok(Self::B { k: __value0 })
                        })(
                        );
                        __built.map_err(|error| ::json::de::fix(parser, error))
                    })?
                }
                2usize => {
                    if present {
                        <() as ::json::Decode>::decode(parser)?;
                    }
                    Self::K
                }
                _ => {
                    if !present {
                        return ::core::result::Result::Err(::json::de::bare_variant(
                            "tuple variant",
                        ));
                    }
                    if let ::core::option::Option::Some(error) =
                        ::json::de::buffered_mismatch(parser, "tuple variant")
                    {
                        return ::core::result::Result::Err(error);
                    }
                    {
                        let mut __element0: ::core::option::Option<u64> =
                            ::core::option::Option::None;
                        let mut __element1: ::core::option::Option<bool> =
                            ::core::option::Option::None;
                        ::json::de::decode_tuple(
                            parser,
                            "tuple variant External::Pair",
                            "tuple variant External::Pair with 2 elements",
                            2usize,
                            &mut |parser, index| {
                                match index {
                                    0usize => {
                                        __element0 = ::core::option::Option::Some(
                                            <u64 as ::json::Decode>::decode(parser)?,
                                        )
                                    }
                                    1usize => {
                                        __element1 = ::core::option::Option::Some(
                                            <bool as ::json::Decode>::decode(parser)?,
                                        )
                                    }
                                    _ => {}
                                }
                                ::core::result::Result::Ok(())
                            },
                        )
                        .and_then(|()| {
                            ::core::result::Result::Ok(Self::Pair(
                                __element0.ok_or_else(|| {
                                    ::json::Error::invalid_length(
                                        0,
                                        "tuple variant External::Pair with 2 elements",
                                    )
                                })?,
                                __element1.ok_or_else(|| {
                                    ::json::Error::invalid_length(
                                        0,
                                        "tuple variant External::Pair with 2 elements",
                                    )
                                })?,
                            ))
                        })
                    }?
                }
            });
            ::core::result::Result::Ok(())
        })?;
        out.ok_or_else(|| ::json::Error::custom("an enum read no variant"))
    }
}

#[automatically_derived]
impl ::json::Encode for External {
    fn encode(&self, writer: &mut ::json::Writer) {
        match self {
            Self::A(inner) => {
                writer.begin_object();
                let mut first = true;
                writer.quoted_key(&mut first, "\"a\":");
                ::json::Encode::encode(inner, writer);
                writer.end_object();
            }
            Self::B { k: __field0 } => {
                writer.begin_object();
                let mut first = true;
                writer.quoted_key(&mut first, "\"b\":");
                writer.begin_object();
                let mut first = true;
                writer.quoted_key(&mut first, "\"k\":");
                ::json::Encode::encode(__field0, writer);
                writer.end_object();
                writer.end_object();
            }
            Self::K => {
                writer.raw("\"k\"");
            }
            Self::Pair(__element0, __element1) => {
                writer.begin_object();
                let mut first = true;
                writer.quoted_key(&mut first, "\"\":");
                writer.begin_array();
                let mut first = true;
                writer.element(&mut first);
                ::json::Encode::encode(__element0, writer);
                writer.element(&mut first);
                ::json::Encode::encode(__element1, writer);
                writer.end_array();
                writer.end_object();
            }
        }
    }
    fn encode_value(&self) -> ::json::Value {
        match self {
            Self::A(inner) => {
                let mut map = ::json::Map::with_capacity(1usize);
                map.insert(
                    ::std::string::String::from("a"),
                    ::json::Encode::encode_value(inner),
                );
                ::json::Value::Object(map)
            }
            Self::B { k: __field0 } => {
                let mut map = ::json::Map::with_capacity(1usize);
                map.insert(::std::string::String::from("b"), {
                    let mut map = ::json::Map::with_capacity(1usize);
                    map.insert(
                        ::std::string::String::from("k"),
                        ::json::Encode::encode_value(__field0),
                    );
                    ::json::Value::Object(map)
                });
                ::json::Value::Object(map)
            }
            Self::K => ::json::Value::String(::std::string::String::from("k")),
            Self::Pair(__element0, __element1) => {
                let mut map = ::json::Map::with_capacity(1usize);
                map.insert(
                    ::std::string::String::from(""),
                    ::json::Value::Array(::std::vec![
                        ::json::Encode::encode_value(__element0),
                        ::json::Encode::encode_value(__element1)
                    ]),
                );
                ::json::Value::Object(map)
            }
        }
    }
}

#[automatically_derived]
impl ::json::Decode for Unit {
    fn decode(parser: &mut ::json::Parser<'_>) -> ::core::result::Result<Self, ::json::Error> {
        fn __variant(key: &str) -> ::core::option::Option<usize> {
            match key {
                "a" => ::core::option::Option::Some(0usize),
                "b" => ::core::option::Option::Some(1usize),
                "k" => ::core::option::Option::Some(2usize),
                _ => ::core::option::Option::None,
            }
        }
        const VARIANTS: &[&str] = &["a", "b", "k"];
        ::core::result::Result::Ok(
            match ::json::de::decode_unit_variant(
                parser,
                ::json::de::Names {
                    variants: VARIANTS,
                    index: __variant,
                },
            )? {
                0usize => Self::A,
                1usize => Self::B,
                _ => Self::K,
            },
        )
    }
    #[inline]
    fn decode_value_whole(
        value: ::json::Value,
    ) -> ::core::result::Result<::core::result::Result<Self, ::json::Error>, ::json::Value> {
        fn __variant(key: &str) -> ::core::option::Option<usize> {
            match key {
                "a" => ::core::option::Option::Some(0usize),
                "b" => ::core::option::Option::Some(1usize),
                "k" => ::core::option::Option::Some(2usize),
                _ => ::core::option::Option::None,
            }
        }
        const VARIANTS: &[&str] = &["a", "b", "k"];
        ::json::de::unit_variant_value(
            value,
            ::json::de::Names {
                variants: VARIANTS,
                index: __variant,
            },
        )
        .map(|read| {
            read.map(|index| match index {
                0usize => Self::A,
                1usize => Self::B,
                _ => Self::K,
            })
        })
    }
    #[inline]
    fn decode_text_whole(src: &str) -> ::core::option::Option<Self> {
        const TABLE: ::json::de::StructTable<'static> = ::json::de::StructTable {
            expecting: "",
            keys: "abk",
            key_ends: &[1u16, 2u16, 3u16],
            key_fields: &[0u8, 1u8, 2u8],
            deny_unknown_fields: false,
            order: &[],
            names_only: false,
        };
        ::json::de::unit_variant_text(src, TABLE).map(|index| match index {
            0usize => Self::A,
            1usize => Self::B,
            _ => Self::K,
        })
    }
}

#[automatically_derived]
impl ::json::Encode for Unit {
    fn encode(&self, writer: &mut ::json::Writer) {
        match self {
            Self::A => {
                writer.raw("\"a\"");
            }
            Self::B => {
                writer.raw("\"b\"");
            }
            Self::K => {
                writer.raw("\"k\"");
            }
        }
    }
    fn encode_value(&self) -> ::json::Value {
        match self {
            Self::A => ::json::Value::String(::std::string::String::from("a")),
            Self::B => ::json::Value::String(::std::string::String::from("b")),
            Self::K => ::json::Value::String(::std::string::String::from("k")),
        }
    }
}

#[automatically_derived]
impl ::json::Decode for Untagged {
    fn decode(parser: &mut ::json::Parser<'_>) -> ::core::result::Result<Self, ::json::Error> {
        let mut out = ::core::option::Option::None;
        ::json::de::decode_untagged(parser, "Untagged", 4usize, &mut |parser, index| {
            out = ::core::option::Option::Some(match index {
                0usize => Self::Number(<u64 as ::json::Decode>::decode(parser)?),
                1usize => Self::Text(<String as ::json::Decode>::decode(parser)?),
                2usize => Self::Strict(<Strict as ::json::Decode>::decode(parser)?),
                _ => Self::List(<Vec<Unit> as ::json::Decode>::decode(parser)?),
            });
            ::core::result::Result::Ok(())
        })?;
        out.ok_or_else(|| ::json::Error::custom("an untagged enum read no variant"))
    }
}

#[automatically_derived]
impl ::json::Encode for Untagged {
    fn encode(&self, writer: &mut ::json::Writer) {
        match self {
            Self::Number(inner) => {
                ::json::Encode::encode(inner, writer);
            }
            Self::Text(inner) => {
                ::json::Encode::encode(inner, writer);
            }
            Self::Strict(inner) => {
                ::json::Encode::encode(inner, writer);
            }
            Self::List(inner) => {
                ::json::Encode::encode(inner, writer);
            }
        }
    }
    fn encode_value(&self) -> ::json::Value {
        match self {
            Self::Number(inner) => ::json::Encode::encode_value(inner),
            Self::Text(inner) => ::json::Encode::encode_value(inner),
            Self::Strict(inner) => ::json::Encode::encode_value(inner),
            Self::List(inner) => ::json::Encode::encode_value(inner),
        }
    }
}

#[automatically_derived]
impl ::json::Decode for Pair {
    fn decode(parser: &mut ::json::Parser<'_>) -> ::core::result::Result<Self, ::json::Error> {
        {
            let mut __element0: ::core::option::Option<u64> = ::core::option::Option::None;
            let mut __element1: ::core::option::Option<Option<String>> =
                ::core::option::Option::None;
            ::json::de::decode_tuple(
                parser,
                "tuple struct Pair",
                "tuple struct Pair with 2 elements",
                2usize,
                &mut |parser, index| {
                    match index {
                        0usize => {
                            __element0 = ::core::option::Option::Some(
                                <u64 as ::json::Decode>::decode(parser)?,
                            )
                        }
                        1usize => {
                            __element1 = ::core::option::Option::Some(
                                <Option<String> as ::json::Decode>::decode(parser)?,
                            )
                        }
                        _ => {}
                    }
                    ::core::result::Result::Ok(())
                },
            )
            .and_then(|()| {
                ::core::result::Result::Ok(Self(
                    __element0.ok_or_else(|| {
                        ::json::Error::invalid_length(0, "tuple struct Pair with 2 elements")
                    })?,
                    __element1.ok_or_else(|| {
                        ::json::Error::invalid_length(0, "tuple struct Pair with 2 elements")
                    })?,
                ))
            })
        }
    }
}

#[automatically_derived]
impl ::json::Encode for Pair {
    fn encode(&self, writer: &mut ::json::Writer) {
        writer.begin_array();
        let mut first = true;
        writer.element(&mut first);
        ::json::Encode::encode(&self.0, writer);
        writer.element(&mut first);
        ::json::Encode::encode(&self.1, writer);
        writer.end_array();
    }
    fn encode_value(&self) -> ::json::Value {
        ::json::Value::Array(::std::vec![
            ::json::Encode::encode_value(&self.0),
            ::json::Encode::encode_value(&self.1)
        ])
    }
}

#[automatically_derived]
impl ::json::Decode for Wrap {
    fn decode(parser: &mut ::json::Parser<'_>) -> ::core::result::Result<Self, ::json::Error> {
        ::json::de::decode_newtype::<Strict>(parser).map(Self)
    }
}

#[automatically_derived]
impl ::json::Encode for Wrap {
    fn encode(&self, writer: &mut ::json::Writer) {
        ::json::Encode::encode(&self.0, writer);
    }
    fn encode_value(&self) -> ::json::Value {
        ::json::Encode::encode_value(&self.0)
    }
}

#[automatically_derived]
impl ::json::Decode for Keyed {
    const FIELDS: ::core::option::Option<&'static [&'static str]> =
        ::core::option::Option::Some(&["a", "b"]);
    fn decode(parser: &mut ::json::Parser<'_>) -> ::core::result::Result<Self, ::json::Error> {
        {
            struct __Slots {
                __field0: ::core::option::Option<BTreeMap<String, bool>>,
                __field1: ::core::option::Option<BTreeMap<String, Unit>>,
            }
            impl ::json::de::SlotsTable for __Slots {
                const TABLE: ::json::de::StructTable<'static> = ::json::de::StructTable {
                    expecting: "struct Keyed",
                    keys: "ab",
                    key_ends: &[1u16, 2u16],
                    key_fields: &[0u8, 1u8],
                    deny_unknown_fields: false,
                    order: &[
                        ::json::de::KeyField {
                            words: [
                                ::core::primitive::u64::to_le_bytes(8801u64),
                                ::core::primitive::u64::to_le_bytes(0u64),
                            ],
                            len: 2u8,
                            sorted_next: 1u8,
                            sorted_rank: 0u8,
                        },
                        ::json::de::KeyField {
                            words: [
                                ::core::primitive::u64::to_le_bytes(8802u64),
                                ::core::primitive::u64::to_le_bytes(0u64),
                            ],
                            len: 2u8,
                            sorted_next: 2u8,
                            sorted_rank: 1u8,
                        },
                    ],
                    names_only: true,
                };
            }
            impl<'__a> ::json::de::FieldSlots<'__a> for __Slots {
                #[inline]
                fn field(
                    &mut self,
                    parser: &mut ::json::Parser<'__a>,
                    index: usize,
                ) -> ::core::result::Result<(), ::json::Error> {
                    match index {
                        0usize => {
                            self.__field0 = ::core::option::Option::Some(
                                <BTreeMap<String, bool> as ::json::Decode>::decode(parser)?,
                            )
                        }
                        1usize => {
                            self.__field1 = ::core::option::Option::Some(
                                <BTreeMap<String, Unit> as ::json::Decode>::decode(parser)?,
                            )
                        }
                        _ => {}
                    }
                    ::core::result::Result::Ok(())
                }
            }
            let mut __slots = __Slots {
                __field0: ::core::option::Option::None,
                __field1: ::core::option::Option::None,
            };
            ::json::de::decode_slots(parser, &mut __slots)?;
            let __Slots { __field0, __field1 } = __slots;
            let __built: ::core::result::Result<_, ::json::Error> = (|| {
                let __value0 = ::json::de::take(__field0, "a")?;
                let __value1 = __field1.unwrap_or_default();
                ::core::result::Result::Ok(Self {
                    a: __value0,
                    b: __value1,
                })
            })();
            __built.map_err(|error| ::json::de::fix(parser, error))
        }
    }
}

#[automatically_derived]
impl ::json::Encode for Keyed {
    fn encode(&self, writer: &mut ::json::Writer) {
        writer.begin_object();
        let mut first = true;
        writer.quoted_key(&mut first, "\"a\":");
        ::json::Encode::encode(&self.a, writer);
        writer.quoted_key(&mut first, "\"b\":");
        ::json::Encode::encode(&self.b, writer);
        writer.end_object();
    }
    fn encode_value(&self) -> ::json::Value {
        {
            let mut map = ::json::Map::with_capacity(2usize);
            map.insert(
                ::std::string::String::from("a"),
                ::json::Encode::encode_value(&self.a),
            );
            map.insert(
                ::std::string::String::from("b"),
                ::json::Encode::encode_value(&self.b),
            );
            ::json::Value::Object(map)
        }
    }
}

#[automatically_derived]
impl ::json::Decode for FlatTagged {
    fn decode(parser: &mut ::json::Parser<'_>) -> ::core::result::Result<Self, ::json::Error> {
        {
            fn __index(key: &str) -> ::core::option::Option<usize> {
                match key {
                    "a" => ::core::option::Option::Some(0usize),
                    _ => ::core::option::Option::None,
                }
            }
            const __FIELDS: &[&str] = &["a"];
            const SHAPE: ::json::de::StructShape = ::json::de::StructShape {
                expecting: "struct FlatTagged",
                fields: __FIELDS,
                expected: __FIELDS,
                index: __index,
                deny_unknown_fields: false,
            };
            let mut __field0: ::core::option::Option<Option<u64>> = ::core::option::Option::None;
            let mut __rest = ::std::vec::Vec::new();
            ::json::de::decode_struct_flat(
                parser,
                &SHAPE,
                &mut |parser, index| {
                    match index {
                        0usize => {
                            __field0 = ::core::option::Option::Some(
                                <Option<u64> as ::json::Decode>::decode(parser)?,
                            )
                        }
                        _ => {}
                    }
                    ::core::result::Result::Ok(())
                },
                &mut __rest,
            )?;
            let __built: ::core::result::Result<_, ::json::Error> = (|| {
                let __value0 = ::json::de::take(__field0, "a")?;
                let __flat1 = ::json::de::take_flat::<Tagged>(&mut __rest)?;
                ::core::result::Result::Ok(Self {
                    a: __value0,
                    tagged: __flat1,
                })
            })();
            __built.map_err(|error| ::json::de::fix(parser, error))
        }
    }
}

#[automatically_derived]
impl ::json::Encode for FlatTagged {
    fn encode(&self, writer: &mut ::json::Writer) {
        writer.begin_object();
        let mut first = true;
        writer.quoted_key(&mut first, "\"a\":");
        ::json::Encode::encode(&self.a, writer);
        let mark = writer.len();
        ::json::Encode::encode(&self.tagged, writer);
        writer.splice_flat(mark, &mut first);
        writer.end_object();
    }
}

#[automatically_derived]
impl ::json::Decode for Long {
    const FIELDS: ::core::option::Option<&'static [&'static str]> =
        ::core::option::Option::Some(&["abcdefgh1", "abcdefgh2", "ab", "k", "abcdefghijklmnop1"]);
    fn decode(parser: &mut ::json::Parser<'_>) -> ::core::result::Result<Self, ::json::Error> {
        {
            struct __Slots {
                __field0: ::core::option::Option<Option<u64>>,
                __field1: ::core::option::Option<Option<u64>>,
                __field2: ::core::option::Option<Option<u64>>,
                __field3: ::core::option::Option<Option<Inner>>,
                __field4: ::core::option::Option<Option<u64>>,
            }
            impl ::json::de::SlotsTable for __Slots {
                const TABLE: ::json::de::StructTable<'static> = ::json::de::StructTable {
                    expecting: "struct Long",
                    keys: "abcdefgh1abcdefgh2abkabcdefghijklmnop1",
                    key_ends: &[9u16, 18u16, 20u16, 21u16, 38u16],
                    key_fields: &[0u8, 1u8, 2u8, 3u8, 4u8],
                    deny_unknown_fields: false,
                    order: &[
                        ::json::de::KeyField {
                            words: [
                                ::core::primitive::u64::to_le_bytes(7523094288207667809u64),
                                ::core::primitive::u64::to_le_bytes(2463865264457213027u64),
                            ],
                            len: 10u8,
                            sorted_next: 1u8,
                            sorted_rank: 1u8,
                        },
                        ::json::de::KeyField {
                            words: [
                                ::core::primitive::u64::to_le_bytes(7523094288207667809u64),
                                ::core::primitive::u64::to_le_bytes(2464146739433923683u64),
                            ],
                            len: 10u8,
                            sorted_next: 4u8,
                            sorted_rank: 2u8,
                        },
                        ::json::de::KeyField {
                            words: [
                                ::core::primitive::u64::to_le_bytes(2253409u64),
                                ::core::primitive::u64::to_le_bytes(0u64),
                            ],
                            len: 3u8,
                            sorted_next: 0u8,
                            sorted_rank: 0u8,
                        },
                        ::json::de::KeyField {
                            words: [
                                ::core::primitive::u64::to_le_bytes(8811u64),
                                ::core::primitive::u64::to_le_bytes(0u64),
                            ],
                            len: 2u8,
                            sorted_next: 5u8,
                            sorted_rank: 4u8,
                        },
                        ::json::de::KeyField {
                            words: [
                                ::core::primitive::u64::to_le_bytes(7523094288207667809u64),
                                ::core::primitive::u64::to_le_bytes(2463874095044717675u64),
                            ],
                            len: 18u8,
                            sorted_next: 3u8,
                            sorted_rank: 3u8,
                        },
                    ],
                    names_only: true,
                };
            }
            impl<'__a> ::json::de::FieldSlots<'__a> for __Slots {
                #[inline]
                fn field(
                    &mut self,
                    parser: &mut ::json::Parser<'__a>,
                    index: usize,
                ) -> ::core::result::Result<(), ::json::Error> {
                    match index {
                        0usize => {
                            self.__field0 = ::core::option::Option::Some(
                                <Option<u64> as ::json::Decode>::decode(parser)?,
                            )
                        }
                        1usize => {
                            self.__field1 = ::core::option::Option::Some(
                                <Option<u64> as ::json::Decode>::decode(parser)?,
                            )
                        }
                        2usize => {
                            self.__field2 = ::core::option::Option::Some(
                                <Option<u64> as ::json::Decode>::decode(parser)?,
                            )
                        }
                        3usize => {
                            self.__field3 = ::core::option::Option::Some(
                                <Option<Inner> as ::json::Decode>::decode(parser)?,
                            )
                        }
                        4usize => {
                            self.__field4 = ::core::option::Option::Some(
                                <Option<u64> as ::json::Decode>::decode(parser)?,
                            )
                        }
                        _ => {}
                    }
                    ::core::result::Result::Ok(())
                }
            }
            let mut __slots = __Slots {
                __field0: ::core::option::Option::None,
                __field1: ::core::option::Option::None,
                __field2: ::core::option::Option::None,
                __field3: ::core::option::Option::None,
                __field4: ::core::option::Option::None,
            };
            ::json::de::decode_slots(parser, &mut __slots)?;
            let __Slots {
                __field0,
                __field1,
                __field2,
                __field3,
                __field4,
            } = __slots;
            let __built: ::core::result::Result<_, ::json::Error> = (|| {
                let __value0 = ::json::de::take(__field0, "abcdefgh1")?;
                let __value1 = ::json::de::take(__field1, "abcdefgh2")?;
                let __value2 = ::json::de::take(__field2, "ab")?;
                let __value3 = ::json::de::take(__field3, "k")?;
                let __value4 = ::json::de::take(__field4, "abcdefghijklmnop1")?;
                ::core::result::Result::Ok(Self {
                    first: __value0,
                    second: __value1,
                    short: __value2,
                    nested: __value3,
                    longest: __value4,
                })
            })();
            __built.map_err(|error| ::json::de::fix(parser, error))
        }
    }
}

#[automatically_derived]
impl ::json::Encode for Long {
    fn encode(&self, writer: &mut ::json::Writer) {
        writer.begin_object();
        let mut first = true;
        writer.quoted_key(&mut first, "\"abcdefgh1\":");
        ::json::Encode::encode(&self.first, writer);
        writer.quoted_key(&mut first, "\"abcdefgh2\":");
        ::json::Encode::encode(&self.second, writer);
        writer.quoted_key(&mut first, "\"ab\":");
        ::json::Encode::encode(&self.short, writer);
        writer.quoted_key(&mut first, "\"k\":");
        ::json::Encode::encode(&self.nested, writer);
        writer.quoted_key(&mut first, "\"abcdefghijklmnop1\":");
        ::json::Encode::encode(&self.longest, writer);
        writer.end_object();
    }
    fn encode_value(&self) -> ::json::Value {
        {
            let mut map = ::json::Map::with_capacity(5usize);
            map.insert(
                ::std::string::String::from("ab"),
                ::json::Encode::encode_value(&self.short),
            );
            map.insert(
                ::std::string::String::from("abcdefgh1"),
                ::json::Encode::encode_value(&self.first),
            );
            map.insert(
                ::std::string::String::from("abcdefgh2"),
                ::json::Encode::encode_value(&self.second),
            );
            map.insert(
                ::std::string::String::from("abcdefghijklmnop1"),
                ::json::Encode::encode_value(&self.longest),
            );
            map.insert(
                ::std::string::String::from("k"),
                ::json::Encode::encode_value(&self.nested),
            );
            ::json::Value::Object(map)
        }
    }
}

#[automatically_derived]
impl ::json::Decode for Tagged2 {
    fn decode(parser: &mut ::json::Parser<'_>) -> ::core::result::Result<Self, ::json::Error> {
        fn __variant(key: &str) -> ::core::option::Option<usize> {
            match key {
                "b" => ::core::option::Option::Some(0usize),
                "k" => ::core::option::Option::Some(1usize),
                "a" => ::core::option::Option::Some(2usize),
                "x" => ::core::option::Option::Some(3usize),
                _ => ::core::option::Option::None,
            }
        }
        const SHAPE: ::json::de::TaggedShape = ::json::de::TaggedShape {
            expecting: "internally tagged enum Tagged2",
            tag: "",
            variants: &["b", "k", "a", "x"],
            count: 4,
            index: __variant,
        };
        let mut out = ::core::option::Option::None;
        ::json::de::decode_internally_tagged(parser, &SHAPE, &mut |parser, index| {
            out = ::core::option::Option::Some(match index {
                0usize => Self::B(<BTreeMap<String, bool> as ::json::Decode>::decode(parser)?),
                1usize => Self::K(<FlatDeny as ::json::Decode>::decode(parser)?),
                2usize => Self::E(<Obj as ::json::Decode>::decode(parser)?),
                _ => {
                    ({
                        struct __Slots {
                            __field0: ::core::option::Option<Option<Unit>>,
                            __field1: ::core::option::Option<Option<External>>,
                        }
                        impl ::json::de::SlotsTable for __Slots {
                            const TABLE: ::json::de::StructTable<'static> =
                                ::json::de::StructTable {
                                    expecting: "struct variant Tagged2::X",
                                    keys: "kb",
                                    key_ends: &[1u16, 2u16],
                                    key_fields: &[0u8, 1u8],
                                    deny_unknown_fields: false,
                                    order: &[
                                        ::json::de::KeyField {
                                            words: [
                                                ::core::primitive::u64::to_le_bytes(8811u64),
                                                ::core::primitive::u64::to_le_bytes(0u64),
                                            ],
                                            len: 2u8,
                                            sorted_next: 2u8,
                                            sorted_rank: 1u8,
                                        },
                                        ::json::de::KeyField {
                                            words: [
                                                ::core::primitive::u64::to_le_bytes(8802u64),
                                                ::core::primitive::u64::to_le_bytes(0u64),
                                            ],
                                            len: 2u8,
                                            sorted_next: 0u8,
                                            sorted_rank: 0u8,
                                        },
                                    ],
                                    names_only: true,
                                };
                        }
                        impl<'__a> ::json::de::FieldSlots<'__a> for __Slots {
                            #[inline]
                            fn field(
                                &mut self,
                                parser: &mut ::json::Parser<'__a>,
                                index: usize,
                            ) -> ::core::result::Result<(), ::json::Error>
                            {
                                match index {
                                    0usize => {
                                        self.__field0 = ::core::option::Option::Some(
                                            <Option<Unit> as ::json::Decode>::decode(parser)?,
                                        )
                                    }
                                    1usize => {
                                        self.__field1 = ::core::option::Option::Some(<Option<
                                            External,
                                        > as ::json::Decode>::decode(
                                            parser
                                        )?)
                                    }
                                    _ => {}
                                }
                                ::core::result::Result::Ok(())
                            }
                        }
                        let mut __slots = __Slots {
                            __field0: ::core::option::Option::None,
                            __field1: ::core::option::Option::None,
                        };
                        ::json::de::decode_slots(parser, &mut __slots)?;
                        let __Slots { __field0, __field1 } = __slots;
                        let __built: ::core::result::Result<_, ::json::Error> = (|| {
                            let __value0 = ::json::de::take(__field0, "k")?;
                            let __value1 = ::json::de::take(__field1, "b")?;
                            ::core::result::Result::Ok(Self::X {
                                k: __value0,
                                b: __value1,
                            })
                        })(
                        );
                        __built.map_err(|error| ::json::de::fix(parser, error))
                    })?
                }
            });
            ::core::result::Result::Ok(())
        })?;
        out.ok_or_else(|| ::json::Error::missing_field(""))
    }
}

#[automatically_derived]
impl ::json::Encode for Tagged2 {
    fn encode(&self, writer: &mut ::json::Writer) {
        match self {
            Self::B(inner) => {
                writer.begin_tagged("", "b");
                let mark = writer.len();
                ::json::Encode::encode(inner, writer);
                writer.splice_tagged(mark);
            }
            Self::K(inner) => {
                writer.begin_tagged("", "k");
                let mark = writer.len();
                ::json::Encode::encode(inner, writer);
                writer.splice_tagged(mark);
            }
            Self::E(inner) => {
                writer.begin_tagged("", "a");
                let mark = writer.len();
                ::json::Encode::encode(inner, writer);
                writer.splice_tagged(mark);
            }
            Self::X {
                k: __field0,
                b: __field1,
            } => {
                writer.begin_tagged("", "x");
                let mut first = false;
                writer.quoted_key(&mut first, "\"k\":");
                ::json::Encode::encode(__field0, writer);
                writer.quoted_key(&mut first, "\"b\":");
                ::json::Encode::encode(__field1, writer);
                writer.end_object();
            }
        }
    }
}

#[automatically_derived]
impl ::json::Decode for FlatDeny {
    fn decode(parser: &mut ::json::Parser<'_>) -> ::core::result::Result<Self, ::json::Error> {
        {
            fn __index(key: &str) -> ::core::option::Option<usize> {
                match key {
                    "a" => ::core::option::Option::Some(0usize),
                    _ => ::core::option::Option::None,
                }
            }
            const __FIELDS: &[&str] = &["a"];
            const SHAPE: ::json::de::StructShape = ::json::de::StructShape {
                expecting: "struct FlatDeny",
                fields: __FIELDS,
                expected: __FIELDS,
                index: __index,
                deny_unknown_fields: false,
            };
            let mut __field0: ::core::option::Option<Option<u64>> = ::core::option::Option::None;
            let mut __rest = ::std::vec::Vec::new();
            ::json::de::decode_struct_flat(
                parser,
                &SHAPE,
                &mut |parser, index| {
                    match index {
                        0usize => {
                            __field0 = ::core::option::Option::Some(
                                <Option<u64> as ::json::Decode>::decode(parser)?,
                            )
                        }
                        _ => {}
                    }
                    ::core::result::Result::Ok(())
                },
                &mut __rest,
            )?;
            let __built: ::core::result::Result<_, ::json::Error> = (|| {
                let __value0 = ::json::de::take(__field0, "a")?;
                let __flat1 = ::json::de::take_flat::<Inner>(&mut __rest)?;
                ::json::de::untaken(&__rest)?;
                ::core::result::Result::Ok(Self {
                    a: __value0,
                    rest: __flat1,
                })
            })();
            __built.map_err(|error| ::json::de::fix(parser, error))
        }
    }
}

#[automatically_derived]
impl ::json::Encode for FlatDeny {
    fn encode(&self, writer: &mut ::json::Writer) {
        writer.begin_object();
        let mut first = true;
        writer.quoted_key(&mut first, "\"a\":");
        ::json::Encode::encode(&self.a, writer);
        let mark = writer.len();
        ::json::Encode::encode(&self.rest, writer);
        writer.splice_flat(mark, &mut first);
        writer.end_object();
    }
}
