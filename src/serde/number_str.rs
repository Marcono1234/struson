use std::{fmt::Formatter, marker::PhantomData};

use serde_core::{
    de::{Deserialize, Deserializer, Visitor},
    forward_to_deserialize_any,
    ser::{Impossible, Serialize, Serializer},
};

use crate::{
    json_number::is_valid_json_number,
    reader::JsonReader,
    serde::{DeserializerError, SerializerError, map_number_err},
    writer::JsonWriter,
};

/// TODO (doc): newtype struct name unique enough to avoid collisions with user code; similar to serde_json's special tokens
pub(crate) const NUMBER_STR_TOKEN: &str = "$struson::private::NumberStr";

// Note: In theory could make this just `NumberStr` and then for deserialization require that `'a == 'de`
// (and expect that visitor method `visit_borrowed_str` is called), however Struson
// itself does not support deserializing borrowed str with lifetime `'de`, so there would
// be not value in supporting this

#[derive(Debug)]
pub struct SerializeNumberStr<'a>(pub &'a str);

impl Serialize for SerializeNumberStr<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_newtype_struct(NUMBER_STR_TOKEN, self.0)
    }
}

// Note: Could simplify this deserialization implementation by responding to `deserialize_newtype_struct`
// call directly with `visit_str` / `visit_string` (instead of `visit_newtype_struct`), but not
// sure if that would be considered Serde API misuse, and the caller could then not specify
// anymore whether they prefer a `&str` or a `String` (by calling `deserialize_str` / `deserialize_string`)
//   On the other hand Serde has the `forward_to_deserialize_any!` macro which is intended
//   for cases where the deserializer ignores the visitor hint, so probably would not be Serde API misuse

// TODO: Not sure if this support for deserializing as `&str` is really worth it; maybe the
// performance difference compared to deserializing as `String` is not so big (or there is no
// difference at all)

pub trait NumberStrHandler<T> {
    fn handle<E: serde_core::de::Error>(number_str: &str) -> Result<T, E>;
}

#[derive(Debug)]
pub struct DeserializeNumberStr<H: NumberStrHandler<T>, T> {
    // TODO: This `PhantomData` usage here feels rather hacky, but is needed to allow using
    // generic type param `H`; is there a better way to solve this?
    //   Alternatively could add `&mut self` to `NumberStrHandler::handle` and then make
    //   the handler a field of this `Deserialize` and then use `Deserialize::deserialize_in_place`?
    h: PhantomData<H>,
    pub value: T,
}

impl<'de, H: NumberStrHandler<T>, T> Deserialize<'de> for DeserializeNumberStr<H, T> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct NewtypeStructVisitor<H: NumberStrHandler<T>, T>(PhantomData<T>, PhantomData<H>);
        impl<'de, H: NumberStrHandler<T>, T> Visitor<'de> for NewtypeStructVisitor<H, T> {
            type Value = T;

            fn expecting(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
                write!(formatter, "a newtype struct")
            }

            fn visit_newtype_struct<D: Deserializer<'de>>(
                self,
                deserializer: D,
            ) -> Result<Self::Value, D::Error> {
                struct StrVisitor<H: NumberStrHandler<T>, T>(PhantomData<T>, PhantomData<H>);
                impl<'de, H: NumberStrHandler<T>, T> Visitor<'de> for StrVisitor<H, T> {
                    type Value = T;

                    fn expecting(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
                        write!(formatter, "a str")
                    }

                    fn visit_str<E: serde_core::de::Error>(
                        self,
                        v: &str,
                    ) -> Result<Self::Value, E> {
                        H::handle(v)
                    }
                }
                deserializer.deserialize_str(StrVisitor(PhantomData::<T>, PhantomData::<H>))
            }
        }

        deserializer
            .deserialize_newtype_struct(
                NUMBER_STR_TOKEN,
                NewtypeStructVisitor(PhantomData::<T>, PhantomData::<H>),
            )
            .map(|value| DeserializeNumberStr {
                h: PhantomData,
                value,
            })
    }
}

#[derive(Debug)]
pub struct DeserializeNumberString(pub String);
impl<'de> Deserialize<'de> for DeserializeNumberString {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct NewtypeStructVisitor;
        impl<'de> Visitor<'de> for NewtypeStructVisitor {
            type Value = String;

            fn expecting(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
                write!(formatter, "a newtype struct")
            }

            fn visit_newtype_struct<D: Deserializer<'de>>(
                self,
                deserializer: D,
            ) -> Result<Self::Value, D::Error> {
                String::deserialize(deserializer)
            }
        }

        deserializer
            .deserialize_newtype_struct(NUMBER_STR_TOKEN, NewtypeStructVisitor)
            .map(|value| DeserializeNumberString(value))
    }
}

#[derive(Debug)]
pub(crate) struct JsonWriterNumberStrSerializer<'a, W: JsonWriter + ?Sized> {
    pub(crate) json_writer: &'a mut W,
}

impl<W: JsonWriter + ?Sized> Serializer for JsonWriterNumberStrSerializer<'_, W> {
    type Ok = ();
    type Error = SerializerError;

    type SerializeSeq = Impossible<(), Self::Error>;
    type SerializeTuple = Impossible<(), Self::Error>;
    type SerializeTupleStruct = Impossible<(), Self::Error>;
    type SerializeTupleVariant = Impossible<(), Self::Error>;
    type SerializeMap = Impossible<(), Self::Error>;
    type SerializeStruct = Impossible<(), Self::Error>;
    type SerializeStructVariant = Impossible<(), Self::Error>;

    // Caller code is part of internal Struson implementation (defined above), so only
    // have to support what is actually used
    fn serialize_str(self, v: &str) -> Result<Self::Ok, Self::Error> {
        self.json_writer
            .number_value_from_string(v)
            .map_err(map_number_err)
    }

    fn serialize_bool(self, v: bool) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_i8(self, v: i8) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_i16(self, v: i16) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_i32(self, v: i32) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_i64(self, v: i64) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_u8(self, v: u8) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_u16(self, v: u16) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_u32(self, v: u32) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_u64(self, v: u64) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_f32(self, v: f32) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_f64(self, v: f64) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_char(self, v: char) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_bytes(self, v: &[u8]) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_none(self) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_some<T: ?Sized + Serialize>(self, value: &T) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_unit(self) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_unit_struct(self, name: &'static str) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_unit_variant(
        self,
        name: &'static str,
        variant_index: u32,
        variant: &'static str,
    ) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_newtype_struct<T: ?Sized + Serialize>(
        self,
        name: &'static str,
        value: &T,
    ) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_newtype_variant<T: ?Sized + Serialize>(
        self,
        name: &'static str,
        variant_index: u32,
        variant: &'static str,
        value: &T,
    ) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_seq(self, len: Option<usize>) -> Result<Self::SerializeSeq, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_tuple(self, len: usize) -> Result<Self::SerializeTuple, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_tuple_struct(
        self,
        name: &'static str,
        len: usize,
    ) -> Result<Self::SerializeTupleStruct, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_tuple_variant(
        self,
        name: &'static str,
        variant_index: u32,
        variant: &'static str,
        len: usize,
    ) -> Result<Self::SerializeTupleVariant, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_map(self, len: Option<usize>) -> Result<Self::SerializeMap, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_struct(
        self,
        name: &'static str,
        len: usize,
    ) -> Result<Self::SerializeStruct, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_struct_variant(
        self,
        name: &'static str,
        variant_index: u32,
        variant: &'static str,
        len: usize,
    ) -> Result<Self::SerializeStructVariant, Self::Error> {
        err_number_str_not_str()
    }
}

fn err_number_str_not_str<T>() -> Result<T, SerializerError> {
    Err(SerializerError::InvalidNumber {
        message: "number string can only be serialized as string".to_owned(),
    })
}

#[derive(Debug)]
pub(crate) struct JsonReaderNumberStrDeserializer<'a, R: JsonReader + ?Sized> {
    pub(crate) json_reader: &'a mut R,
}
impl<'de, R: JsonReader + ?Sized> Deserializer<'de> for JsonReaderNumberStrDeserializer<'_, R> {
    type Error = DeserializerError;

    fn deserialize_str<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        visitor.visit_str(self.json_reader.next_number_as_str()?)
    }

    fn deserialize_string<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        visitor.visit_string(self.json_reader.next_number_as_string()?)
    }

    fn deserialize_any<V: Visitor<'de>>(self, _visitor: V) -> Result<V::Value, Self::Error> {
        // Caller code is part of internal Struson implementation (defined above), so only
        // have to support what is actually used
        Err(DeserializerError::Custom {
            message: "number string can only be deserialized as string".to_owned(),
        })
    }

    forward_to_deserialize_any! {
        bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char
        bytes byte_buf option unit unit_struct newtype_struct seq tuple
        tuple_struct map struct enum identifier ignored_any
    }
}

// TODO: Supporting this for map keys is not worth it? User can just deserialize as `String`?
#[derive(Debug)]
pub(crate) struct MapKeyAsNumberStrDeserializer<'a> {
    pub(crate) key: &'a str,
}
impl<'de> Deserializer<'de> for MapKeyAsNumberStrDeserializer<'_> {
    type Error = DeserializerError;

    fn deserialize_str<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        if is_valid_json_number(self.key) {
            visitor.visit_str(self.key)
        } else {
            Err(DeserializerError::InvalidNumber {
                message: format!("invalid number: {}", self.key),
            })
        }
    }

    fn deserialize_string<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        // Let the caller convert the `&str` to `String` if they really needed it
        self.deserialize_str(visitor)
    }

    fn deserialize_any<V: Visitor<'de>>(self, _visitor: V) -> Result<V::Value, Self::Error> {
        // Caller code is part of internal Struson implementation (defined above), so only
        // have to support what is actually used
        Err(DeserializerError::Custom {
            message: "number string can only be deserialized as string".to_owned(),
        })
    }

    forward_to_deserialize_any! {
        bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char
        bytes byte_buf option unit unit_struct newtype_struct seq tuple
        tuple_struct map struct enum identifier ignored_any
    }
}
