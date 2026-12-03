//! TODO doc: only works in combination with Struson Serde integration, not with other Serde Serializer and Deserializer implementations
//! TODO doc: experimental
//! TODO doc: use case: preserving number format / reading and writing with arbitrary precision
//! TODO doc: don't use Struson Serde integration only for this purpose; can directly use `JsonReader::next_number_as_str` and `JsonWriter::number_value_from_string`
//! TODO: If this module is kept re-exported, then this doc here will not be seen by user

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

/// Serialize the string representation of a JSON number
///
/// `SerializeNumberStr` can either directly be used during serialization (e.g. by
/// declaring it as struct field type), see the example below, or a user-defined type with
/// a custom `Serialize` implementation can be used which delegates to `SerializeNumberStr`.
///
/// # Examples
/// ```
/// # use struson::writer::*;
/// # use struson::serde::*;
/// let mut writer = Vec::<u8>::new();
/// let mut json_writer = JsonStreamWriter::new(&mut writer);
/// let numbers = vec![
///     SerializeNumberStr::new("1.0").unwrap(),
///     SerializeNumberStr::new("2.3e4").unwrap(),
/// ];
/// json_writer.serialize_value(&numbers)?;
/// json_writer.finish_document()?;
///
/// let json = String::from_utf8(writer)?;
/// assert_eq!(json, "[1.0,2.3e4]");
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[derive(Debug)]
pub struct SerializeNumberStr<'a>(
    /// The number string
    &'a str,
);
impl<'a> SerializeNumberStr<'a> {
    /// Creates a new `SerializeNumberStr`
    ///
    /// Returns `None` if the given number string is not a valid JSON number.
    pub fn new(number_str: &'a str) -> Option<Self> {
        // Note: This validation is duplicated, here and when writing using `JsonWriter::number_value_from_string`,
        // however that is probably fine for now; the check here allows failing fast, and the check for
        // `number_value_from_string` is needed (instead of omitting it with something similar to `TransferredNumber`)
        // because otherwise the user could write custom a `Serialize` which pretends to be Struson's `SerializeNumberStr`
        // (using same token) but actually writes invalid JSON number
        if is_valid_json_number(number_str) {
            Some(Self(number_str))
        } else {
            None
        }
    }
}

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

/// Converts a number string `str` to a user-defined type `T`.
///
/// Used by [`DeserializeNumberStr`].
pub trait NumberStrConverter<T> {
    /// Converts the number string
    fn convert<E: serde_core::de::Error>(number_str: &str) -> Result<T, E>;
}

/// Deserialize the string representation of a JSON number as `str`
///
/// The `str` is converted to a user-defined type `T` using the converter `C`.
/// If the number string is needed as owned `String`, prefer [`DeserializeNumberString`].
///
/// `DeserializeNumberStr` can either directly be used during deserialization (e.g. by
/// declaring it as struct field type) or a user-defined type with a custom `Deserialize`
/// implementation can be used which delegates to `DeserializeNumberStr`, see the example
/// below.\
/// After deserialization the number string is available in [field `0`](Self::0) of this
/// struct.
///
/// # Examples
/// Let's assume during deserialization you only want to determine whether a JSON number
/// has a decimal separator, ignoring the number value.
///
/// ```
/// # use struson::reader::*;
/// # use struson::serde::*;
/// # use serde::*;
/// struct IsDecimalConverter;
/// impl NumberStrConverter<bool> for IsDecimalConverter {
///     fn convert<E: serde_core::de::Error>(number_str: &str) -> Result<bool, E> {
///         Ok(number_str.contains('.'))
///     }
/// }
///
/// #[derive(Debug, PartialEq)]
/// struct IsDecimal(bool);
/// impl<'de> Deserialize<'de> for IsDecimal {
///     fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
///         let converted =
///             DeserializeNumberStr::<bool, IsDecimalConverter>::deserialize(deserializer)?;
///         Ok(IsDecimal(converted.0))
///     }
/// }
///
/// let mut json_reader = JsonStreamReader::new("[1, 2.3]".as_bytes());
/// let are_decimals: Vec<IsDecimal> = json_reader.deserialize_next()?;
/// assert_eq!(are_decimals, vec![IsDecimal(false), IsDecimal(true)]);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[non_exhaustive] // prevent construction by user (currently redundant due to the private `PhantomData` field)
#[derive(Debug)]
// TODO: This `PhantomData` usage here feels rather hacky, but is needed to allow using
// generic type param `H`; is there a better way to solve this?
//   Alternatively could add `&mut self` to `NumberStrHandler::handle` and then make
//   the handler a field of this `Deserialize` and then use `Deserialize::deserialize_in_place`?
//   Other alternative: Add a trait `FromNumberStr` (or similar) and require `T: FromNumberStr`,
//   but maybe inconvenient because due to Rust's 'orphan rule' user cannot impl trait for external
//   types (e.g. `bool`) and would need newtype wrapper
pub struct DeserializeNumberStr<T, C: NumberStrConverter<T>>(
    /// The deserialized number string
    pub T,
    PhantomData<C>,
);

impl<'de, T, C: NumberStrConverter<T>> Deserialize<'de> for DeserializeNumberStr<T, C> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct NewtypeStructVisitor<T, C: NumberStrConverter<T>>(PhantomData<T>, PhantomData<C>);
        impl<'de, T, C: NumberStrConverter<T>> Visitor<'de> for NewtypeStructVisitor<T, C> {
            type Value = T;

            fn expecting(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
                write!(formatter, "a newtype struct")
            }

            fn visit_newtype_struct<D: Deserializer<'de>>(
                self,
                deserializer: D,
            ) -> Result<Self::Value, D::Error> {
                struct StrVisitor<T, C: NumberStrConverter<T>>(PhantomData<T>, PhantomData<C>);
                impl<'de, T, C: NumberStrConverter<T>> Visitor<'de> for StrVisitor<T, C> {
                    type Value = T;

                    fn expecting(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
                        write!(formatter, "a str")
                    }

                    fn visit_str<E: serde_core::de::Error>(
                        self,
                        v: &str,
                    ) -> Result<Self::Value, E> {
                        C::convert(v)
                    }
                }
                deserializer.deserialize_str(StrVisitor(PhantomData::<T>, PhantomData::<C>))
            }
        }

        deserializer
            .deserialize_newtype_struct(
                NUMBER_STR_TOKEN,
                NewtypeStructVisitor(PhantomData::<T>, PhantomData::<C>),
            )
            .map(|value| DeserializeNumberStr(value, PhantomData))
    }
}

// TODO: prevent construction of `DeserializeNumberString` by user? but does not matter that much because it is only for
//   for deserialization, so invalid number str would only cause issues for user's own code but not Struson
//   Could use `#[non_exhaustive]` to prevent construction?

/// Deserialize the string representation of a JSON number as `String`
///
/// If the number string is needed only as borrowed `str`, prefer [`DeserializeNumberStr`].
///
/// `DeserializeNumberString` can either directly be used during deserialization (e.g. by
/// declaring it as struct field type) or a user-defined type with a custom `Deserialize`
/// implementation can be used which delegates to `DeserializeNumberString`, see the example
/// below.\
/// After deserialization the number string is available in [field `0`](Self::0) of this
/// struct.
///
/// # Examples
/// ```
/// # use struson::reader::*;
/// # use struson::serde::*;
/// # use serde::*;
/// #[derive(Debug, PartialEq)]
/// struct MyNumberStr(String);
/// impl<'de> Deserialize<'de> for MyNumberStr {
///     fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
///         let number_str = DeserializeNumberString::deserialize(deserializer)?;
///         Ok(MyNumberStr(number_str.0))
///     }
/// }
///
/// let mut json_reader = JsonStreamReader::new("[1.0, 2.3e4]".as_bytes());
/// let numbers: Vec<MyNumberStr> = json_reader.deserialize_next()?;
/// assert_eq!(numbers, vec![MyNumberStr("1.0".to_owned()), MyNumberStr("2.3e4".to_owned())]);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[non_exhaustive] // prevent construction by user
#[derive(Debug)]
// TODO: Convert this to a `NumberString(String)` struct instead, which supports both serialization and deserialization?
//   Useful when users directly use this struct, instead of using their own one
pub struct DeserializeNumberString(
    /// The deserialized number string
    pub String,
);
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
            .map(DeserializeNumberString)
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

    fn serialize_bool(self, _v: bool) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_i8(self, _v: i8) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_i16(self, _v: i16) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_i32(self, _v: i32) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_i64(self, _v: i64) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_u8(self, _v: u8) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_u16(self, _v: u16) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_u32(self, _v: u32) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_u64(self, _v: u64) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_f32(self, _v: f32) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_f64(self, _v: f64) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_char(self, _v: char) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_bytes(self, _v: &[u8]) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_none(self) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_some<T: ?Sized + Serialize>(self, _value: &T) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_unit(self) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_unit_struct(self, _name: &'static str) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_unit_variant(
        self,
        _name: &'static str,
        _variant_index: u32,
        _variant: &'static str,
    ) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_newtype_struct<T: ?Sized + Serialize>(
        self,
        _name: &'static str,
        _value: &T,
    ) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_newtype_variant<T: ?Sized + Serialize>(
        self,
        _name: &'static str,
        _variant_index: u32,
        _variant: &'static str,
        _value: &T,
    ) -> Result<Self::Ok, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_seq(self, _len: Option<usize>) -> Result<Self::SerializeSeq, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_tuple(self, _len: usize) -> Result<Self::SerializeTuple, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_tuple_struct(
        self,
        _name: &'static str,
        _len: usize,
    ) -> Result<Self::SerializeTupleStruct, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_tuple_variant(
        self,
        _name: &'static str,
        _variant_index: u32,
        _variant: &'static str,
        _len: usize,
    ) -> Result<Self::SerializeTupleVariant, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_map(self, _len: Option<usize>) -> Result<Self::SerializeMap, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_struct(
        self,
        _name: &'static str,
        _len: usize,
    ) -> Result<Self::SerializeStruct, Self::Error> {
        err_number_str_not_str()
    }

    fn serialize_struct_variant(
        self,
        _name: &'static str,
        _variant_index: u32,
        _variant: &'static str,
        _len: usize,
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

// TODO test: serializer rejects invalid numbers (but have to create struct directly without `new` to match release behavior)
// TODO test: deserializer fails if JSON value is string instead of number
