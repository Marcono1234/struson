//! Supports serializing and deserializing the string representation of JSON numbers
//!
//! ----
//!
//! **🔬 Experimental**\
//! This module is currently experimental. Please share your feedback in [this discussion](TODO).
//!
//! ----
//!
//! This module provides traits for serializing JSON numbers based on their string representation
//! and deserializing JSON numbers from their string representation, preserving the the original
//! number format and supporting arbitrarily precise numbers.
//!
//! Serialization:
//! - [`SerializeAsNumberStr`]
//!
//! Deserialization:
//! - [`DeserializeFromNumberStr`] (for borrowed `str`)
//! - [`DeserializeFromNumberString`] (for owned `String`)
//!
//! **Important:**
//! - This module only works in combination with Struson's Serde integration
//!   (e.g. methods [`JsonWriter::serialize_value`] or [`JsonReader::deserialize_next`]),
//!   it does not work with any other Serde implementation
//! - This module is only intended for use cases where the Serde integration is already used;
//!   otherwise when using `JsonWriter` or `JsonReader`, their methods [`JsonWriter::number_value_from_string`]
//!   and [`JsonReader::next_number_as_str`] can be used instead

use std::{fmt::Formatter, marker::PhantomData};

use serde_core::{
    de::{Deserializer, Visitor},
    forward_to_deserialize_any,
    ser::{Impossible, Serialize, Serializer},
};

use crate::{
    reader::JsonReader,
    serde::{DeserializerError, SerializerError, map_number_err},
    writer::JsonWriter,
};

/// 'Token' identifying a number str
///
/// Used as `name` for [`Serializer::serialize_newtype_struct`] and [`Deserializer::deserialize_newtype_struct`]
/// within Struson's Serde integration to indicate special handling for 'number as string'.
/// This is similar to serde_json's approach for `arbitrary_precision` and `raw_value`.
///
/// The token is hopefully unique enough to avoid accidental collision with user-defined `name`
/// values.
pub(crate) const NUMBER_STR_TOKEN: &str = "$struson::private::NumberStr";

/// Serialize a value as string representation of a JSON number
///
/// The number string is obtained from [`as_number_str`](Self::as_number_str).
/// When implementing this trait it is necessary to separately implement Serde
/// [`Serialize`] as well (a blanket impl is not possible due to Rust's 'orphan rule'),
/// however that `Serialize` implementation can simply delegate to the default
/// [`serialize`](Self::serialize) method of this trait here. See the examples
/// below for details.
///
/// # Examples
/// ```
/// # use struson::writer::*;
/// # use struson::serde::number_str::*;
/// # use serde::*;
/// struct MyNumberStr(String);
///
/// impl SerializeAsNumberStr for MyNumberStr {
///     fn as_number_str<E: serde_core::ser::Error>(&self) -> Result<&str, E> {
///         Ok(&self.0)
///     }
/// }
///
/// // This boilerplate code is always the same, just need to replace `for MyNumberStr`
/// impl Serialize for MyNumberStr {
///     fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
///         SerializeAsNumberStr::serialize(self, serializer)
///     }
/// }
///
/// let mut writer = Vec::<u8>::new();
/// let mut json_writer = JsonStreamWriter::new(&mut writer);
/// let numbers = vec![
///     MyNumberStr("1.00".to_owned()),
///     MyNumberStr("2.3e4".to_owned()),
/// ];
/// json_writer.serialize_value(&numbers)?;
/// json_writer.finish_document()?;
///
/// let json = String::from_utf8(writer)?;
/// assert_eq!(json, "[1.00,2.3e4]");
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub trait SerializeAsNumberStr {
    /// Obtains the number string to be serialized
    ///
    /// May return `Err` if obtaining the number string fails, for example
    /// when deriving it from another value.
    fn as_number_str<E: serde_core::ser::Error>(&self) -> Result<&str, E>;

    /// Serializes the number string
    ///
    /// The default implementation first obtains the number string using
    /// [`as_number_str`](Self::as_number_str) and then serializes it in a
    /// Struson-specific way. The default implementation should not be
    /// overridden.
    ///
    /// The Serde `Serialize::serialize` implementation should delegate to this method:
    /// ```
    /// # use struson::serde::number_str::*;
    /// # use serde::*;
    /// # #[expect(unused)]
    /// # struct MyStruct(String);
    /// # impl SerializeAsNumberStr for MyStruct {
    /// #     fn as_number_str<E: serde_core::ser::Error>(&self) -> Result<&str, E> {
    /// #         Ok(&self.0)
    /// #     }
    /// # }
    /// // This boilerplate code is always the same, just need to replace `for MyStruct`
    /// impl Serialize for MyStruct {
    ///     fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
    ///         SerializeAsNumberStr::serialize(self, serializer)
    ///     }
    /// }
    /// ```
    /*
     * Note: Instead of this method would ideally have a blanket impl:
     * `impl<T> Serialize for T where T: SerializeAsNumberStr + ?Sized`
     * but that is unfortunately not possible due to Rust's orphan rule
     */
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let number_str = self.as_number_str()?;
        serializer.serialize_newtype_struct(NUMBER_STR_TOKEN, number_str)
    }
}

/*
 * Note: The deserialization implementation here is a bit complex and verbose.
 * Could simplify it by responding to `deserialize_newtype_struct` call directly with
 * `visit_str` / `visit_string` (instead of `visit_newtype_struct`), but:
 * - not sure if that would be considered Serde API misuse
 *   (maybe not, Serde's `forward_to_deserialize_any!` behaves the same way, ignoring the visitor hint)
 * - the caller cannot specify anymore whether they prefer `&str` or `String`
 *   (by calling `deserialize_str` / `deserialize_string`)
 */

/// Deserialize a value from the string representation of a JSON number (as `str`)
///
/// If the number string is needed as owned `String`, prefer [`DeserializeFromNumberString`].
///
/// The deserialized number string is provided to [`from_number_str`](Self::from_number_str)
/// which then creates an instance of `Self`.
/// When implementing this trait it is necessary to separately implement Serde
/// [`Deserialize`](serde_core::de::Deserialize) as well (a blanket impl is not possible due to Rust's 'orphan rule'),
/// however that `Deserialize` implementation can simply delegate to the default
/// [`deserialize`](Self::deserialize) method of this trait here. See the examples
/// below for details.
///
/// # Examples
/// Let's assume during deserialization you only want to determine whether a JSON number
/// is negative, ignoring the number value.
///
/// ```
/// # use struson::reader::*;
/// # use struson::serde::number_str::*;
/// # use serde::*;
/// #[derive(Debug, PartialEq)]
/// struct IsNegative(bool);
///
/// impl DeserializeFromNumberStr for IsNegative {
///     fn from_number_str<E: serde_core::de::Error>(number_str: &str) -> Result<Self, E> {
///         Ok(Self(number_str.starts_with('-')))
///     }
/// }
///
/// // This boilerplate code is always the same, just need to replace `for IsNegative`
/// impl<'de> Deserialize<'de> for IsNegative {
///     fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
///         DeserializeFromNumberStr::deserialize(deserializer)
///     }
/// }
///
/// let mut json_reader = JsonStreamReader::new("[-1, 2, -0, 3]".as_bytes());
/// let numbers: Vec<IsNegative> = json_reader.deserialize_next()?;
/// assert_eq!(
///     numbers,
///     vec![
///         IsNegative(true),
///         IsNegative(false),
///         IsNegative(true),
///         IsNegative(false),
///     ]
/// );
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub trait DeserializeFromNumberStr: Sized {
    /// Creates an instance of `Self` from the deserialized number string
    ///
    /// May return `Err` if the implementation enforces additional restrictions
    /// on the number, for example that it has to match a certain pattern.
    fn from_number_str<E: serde_core::de::Error>(number_str: &str) -> Result<Self, E>;

    /// Deserializes this value from a number string
    ///
    /// The default implementation first deserializes the number string in
    /// a Struson-specific way and then passes it to [`from_number_str`](Self::from_number_str).
    /// The default implementation should not be overridden.
    ///
    /// The Serde `Deserialize::deserialize` implementation should delegate to this method:
    /// ```
    /// # use struson::serde::number_str::*;
    /// # use serde::*;
    /// # #[expect(unused)]
    /// # struct MyStruct(String);
    /// # impl DeserializeFromNumberStr for MyStruct {
    /// #     fn from_number_str<E: serde_core::de::Error>(number_str: &str) -> Result<Self, E> {
    /// #         Ok(Self(number_str.to_owned()))
    /// #     }
    /// # }
    /// // This boilerplate code is always the same, just need to replace `for MyStruct`
    /// impl<'de> Deserialize<'de> for MyStruct {
    ///     fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
    ///         DeserializeFromNumberStr::deserialize(deserializer)
    ///     }
    /// }
    /// ```
    /*
     * Note: Instead of this method would ideally have a blanket impl
     * `impl<'de, T> Deserialize<'de> for T where T: DeserializeFromNumberStr`
     * but that is unfortunately not possible due to Rust's orphan rule
     *
     * Note: Lifetime `'de` it declared for this method instead of for the complete trait
     * (unlike Serde's `Deserialize`); that is probably fine though? (otherwise there seem
     * to be lifetime issues with the default impl of this method?)
     * Also Struson does not support `Visitor::visit_borrowed_str` and borrowing data
     * with lifetime `'de`, so probably does not matter either way.
     */
    fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct NewtypeStructVisitor<N: DeserializeFromNumberStr>(PhantomData<N>);
        impl<'de, N: DeserializeFromNumberStr> Visitor<'de> for NewtypeStructVisitor<N> {
            type Value = N;

            fn expecting(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
                write!(formatter, "a newtype struct")
            }

            fn visit_newtype_struct<D: Deserializer<'de>>(
                self,
                deserializer: D,
            ) -> Result<Self::Value, D::Error> {
                struct StrVisitor<N: DeserializeFromNumberStr>(PhantomData<N>);
                impl<'de, N: DeserializeFromNumberStr> Visitor<'de> for StrVisitor<N> {
                    type Value = N;

                    fn expecting(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
                        write!(formatter, "a str")
                    }

                    fn visit_str<E: serde_core::de::Error>(
                        self,
                        v: &str,
                    ) -> Result<Self::Value, E> {
                        N::from_number_str(v)
                    }
                }
                deserializer.deserialize_str(StrVisitor(PhantomData))
            }
        }

        deserializer.deserialize_newtype_struct(NUMBER_STR_TOKEN, NewtypeStructVisitor(PhantomData))
    }
}

/// Deserialize a value from the string representation of a JSON number (as `String`)
///
/// If the number string is only needed as borrowed `str`, prefer [`DeserializeFromNumberStr`].
///
/// The deserialized number string is provided to [`from_number_str`](Self::from_number_str)
/// which then creates an instance of `Self`.
/// When implementing this trait it is necessary to separately implement Serde
/// [`Deserialize`](serde_core::de::Deserialize) as well (a blanket impl is not possible due to Rust's 'orphan rule'),
/// however that `Deserialize` implementation can simply delegate to the default
/// [`deserialize`](Self::deserialize) method of this trait here. See the examples
/// below for details.
///
/// # Examples
/// ```
/// # use struson::reader::*;
/// # use struson::serde::number_str::*;
/// # use serde::*;
/// #[derive(Debug, PartialEq)]
/// struct MyNumberStr(String);
///
/// impl DeserializeFromNumberString for MyNumberStr {
///     fn from_number_str<E: serde_core::de::Error>(number_str: String) -> Result<Self, E> {
///         Ok(Self(number_str))
///     }
/// }
///
/// // This boilerplate code is always the same, just need to replace `for MyNumberStr`
/// impl<'de> Deserialize<'de> for MyNumberStr {
///     fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
///         DeserializeFromNumberString::deserialize(deserializer)
///     }
/// }
///
/// let mut json_reader = JsonStreamReader::new("[1.00, 2.3e4]".as_bytes());
/// let numbers: Vec<MyNumberStr> = json_reader.deserialize_next()?;
/// assert_eq!(
///     numbers,
///     vec![
///         MyNumberStr("1.00".to_owned()),
///         MyNumberStr("2.3e4".to_owned()),
///     ]
/// );
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub trait DeserializeFromNumberString: Sized {
    /// Creates an instance of `Self` from the deserialized number string
    ///
    /// May return `Err` if the implementation enforces additional restrictions
    /// on the number, for example that it has to match a certain pattern.
    fn from_number_str<E: serde_core::de::Error>(number_str: String) -> Result<Self, E>;

    /// Deserializes this value from a number string
    ///
    /// The default implementation first deserializes the number string in
    /// a Struson-specific way and then passes it to [`from_number_str`](Self::from_number_str).
    /// The default implementation should not be overridden.
    ///
    /// The Serde `Deserialize::deserialize` implementation should delegate to this method:
    /// ```
    /// # use struson::serde::number_str::*;
    /// # use serde::*;
    /// # #[expect(unused)]
    /// # struct MyStruct(String);
    /// # impl DeserializeFromNumberString for MyStruct {
    /// #     fn from_number_str<E: serde_core::de::Error>(number_str: String) -> Result<Self, E> {
    /// #         Ok(Self(number_str.to_owned()))
    /// #     }
    /// # }
    /// // This boilerplate code is always the same, just need to replace `for MyStruct`
    /// impl<'de> Deserialize<'de> for MyStruct {
    ///     fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
    ///         DeserializeFromNumberString::deserialize(deserializer)
    ///     }
    /// }
    /// ```
    /*
     * Note: Instead of this method would ideally have a blanket impl
     * `impl<'de, T> Deserialize<'de> for T where T: DeserializeFromNumberString`
     * but that is unfortunately not possible due to Rust's orphan rule
     *
     * Note: Lifetime `'de` it declared for this method instead of for the complete trait
     * (unlike Serde's `Deserialize`); that is probably fine though? (otherwise there seem
     * to be lifetime issues with the default impl of this method?)
     * Also Struson does not support `Visitor::visit_borrowed_str` and borrowing data
     * with lifetime `'de`, so probably does not matter either way.
     */
    fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct NewtypeStructVisitor<N: DeserializeFromNumberString>(PhantomData<N>);
        impl<'de, N: DeserializeFromNumberString> Visitor<'de> for NewtypeStructVisitor<N> {
            type Value = N;

            fn expecting(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
                write!(formatter, "a newtype struct")
            }

            fn visit_newtype_struct<D: Deserializer<'de>>(
                self,
                deserializer: D,
            ) -> Result<Self::Value, D::Error> {
                struct StrVisitor<N: DeserializeFromNumberString>(PhantomData<N>);
                impl<'de, N: DeserializeFromNumberString> Visitor<'de> for StrVisitor<N> {
                    type Value = N;

                    fn expecting(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
                        write!(formatter, "a str")
                    }

                    fn visit_string<E: serde_core::de::Error>(
                        self,
                        v: String,
                    ) -> Result<Self::Value, E> {
                        N::from_number_str(v)
                    }

                    // Note: The Struson implementation should never call `visit_str` (instead of `visit_string`)
                    // when `deserialize_string` was used for number str; but for completeness handle this nonetheless
                    fn visit_str<E: serde_core::de::Error>(
                        self,
                        v: &str,
                    ) -> Result<Self::Value, E> {
                        N::from_number_str(v.to_owned())
                    }
                }
                deserializer.deserialize_string(StrVisitor(PhantomData))
            }
        }

        deserializer.deserialize_newtype_struct(NUMBER_STR_TOKEN, NewtypeStructVisitor(PhantomData))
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
        // Note: Don't perform any optimizations here skipping validation (like `TransferredNumber`)
        // because the value might not be a valid JSON number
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

// Mainly covers cases not covered by the doc tests
#[cfg(test)]
mod tests {
    use serde_core::Deserialize;

    use super::*;
    use crate::{
        reader::{JsonStreamReader, ReaderErrorKind, ValueType},
        writer::JsonStreamWriter,
    };

    fn serialize(s: &impl Serialize) -> Result<String, SerializerError> {
        let mut json_writer = JsonStreamWriter::new(Vec::new());
        json_writer.serialize_value(&s)?;
        let json = String::from_utf8(json_writer.finish_document().unwrap()).unwrap();
        Ok(json)
    }

    #[test]
    fn serialize_rejects_invalid_numbers() {
        struct MyNumberStr(&'static str);

        impl SerializeAsNumberStr for MyNumberStr {
            fn as_number_str<E: serde_core::ser::Error>(&self) -> Result<&str, E> {
                Ok(self.0)
            }
        }

        impl Serialize for MyNumberStr {
            fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                SerializeAsNumberStr::serialize(self, serializer)
            }
        }

        match serialize(&MyNumberStr("invalid")) {
            Err(SerializerError::InvalidNumber { message }) => {
                assert_eq!(message, "invalid JSON number: invalid")
            }
            r => panic!("unexpected result: {r:?}"),
        }
    }

    #[test]
    fn serialize_propagates_error() {
        struct FailingNumberStr;

        impl SerializeAsNumberStr for FailingNumberStr {
            fn as_number_str<E: serde_core::ser::Error>(&self) -> Result<&str, E> {
                Err(E::custom("failing number str"))
            }
        }

        impl Serialize for FailingNumberStr {
            fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                SerializeAsNumberStr::serialize(self, serializer)
            }
        }

        match serialize(&FailingNumberStr) {
            Err(SerializerError::Custom { message }) => assert_eq!(message, "failing number str"),
            r => panic!("unexpected result: {r:?}"),
        }
    }

    /// Tests behavior when a custom `Serialize` uses `NUMBER_STR_TOKEN` and tries to serialize
    /// unexpected data
    #[test]
    fn serialize_bogus() {
        struct BogusSerialize<T: Serialize>(T);

        // Custom `Serialize` which writes invalid data despite using Struson's `NUMBER_STR_TOKEN`
        impl<T: Serialize> Serialize for BogusSerialize<T> {
            fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                serializer.serialize_newtype_struct(NUMBER_STR_TOKEN, &self.0)
            }
        }

        // Serialize something other than a string
        match serialize(&BogusSerialize(true)) {
            Err(SerializerError::InvalidNumber { message }) => {
                assert_eq!(message, "number string can only be serialized as string")
            }
            r => panic!("unexpected result: {r:?}"),
        }

        // This actually matches the number str serialization logic, but the invalid number
        // should be rejected nonetheless
        match serialize(&BogusSerialize("invalid")) {
            Err(SerializerError::InvalidNumber { message }) => {
                assert_eq!(message, "invalid JSON number: invalid")
            }
            r => panic!("unexpected result: {r:?}"),
        }
    }

    fn deserialize<'de, D: Deserialize<'de>>(json: &str) -> Result<D, DeserializerError> {
        let mut json_reader = JsonStreamReader::new(json.as_bytes());
        json_reader.deserialize_next()
    }

    #[test]
    fn deserialize_str_fails_wrong_value_type() {
        #[derive(Debug)]
        struct MyNumberStr;

        impl DeserializeFromNumberStr for MyNumberStr {
            fn from_number_str<E: serde_core::de::Error>(_number_str: &str) -> Result<Self, E> {
                unreachable!("should not be called")
            }
        }

        impl<'de> Deserialize<'de> for MyNumberStr {
            fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                DeserializeFromNumberStr::deserialize(deserializer)
            }
        }

        match deserialize::<MyNumberStr>("true") {
            Err(DeserializerError::ReaderError(err)) => match err.kind() {
                ReaderErrorKind::UnexpectedValueType {
                    expected: ValueType::Number,
                    actual: ValueType::Boolean,
                } => {}
                _ => panic!("unexpected error: {err:?}"),
            },
            r => panic!("unexpected result: {r:?}"),
        }
    }

    #[test]
    fn deserialize_string_fails_wrong_value_type() {
        #[derive(Debug)]
        struct MyNumberStr;

        impl DeserializeFromNumberString for MyNumberStr {
            fn from_number_str<E: serde_core::de::Error>(_number_str: String) -> Result<Self, E> {
                unreachable!("should not be called")
            }
        }

        impl<'de> Deserialize<'de> for MyNumberStr {
            fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                DeserializeFromNumberString::deserialize(deserializer)
            }
        }

        match deserialize::<MyNumberStr>("true") {
            Err(DeserializerError::ReaderError(err)) => match err.kind() {
                ReaderErrorKind::UnexpectedValueType {
                    expected: ValueType::Number,
                    actual: ValueType::Boolean,
                } => {}
                _ => panic!("unexpected error: {err:?}"),
            },
            r => panic!("unexpected result: {r:?}"),
        }
    }

    #[test]
    fn deserialize_str_propagates_error() {
        #[derive(Debug)]
        struct FailingNumberStr;

        impl DeserializeFromNumberStr for FailingNumberStr {
            fn from_number_str<E: serde_core::de::Error>(_number_str: &str) -> Result<Self, E> {
                Err(E::custom("failing number str"))
            }
        }

        impl<'de> Deserialize<'de> for FailingNumberStr {
            fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                DeserializeFromNumberStr::deserialize(deserializer)
            }
        }

        match deserialize::<FailingNumberStr>("1") {
            Err(DeserializerError::Custom { message }) => assert_eq!(message, "failing number str"),
            r => panic!("unexpected result: {r:?}"),
        }
    }

    #[test]
    fn deserialize_string_propagates_error() {
        #[derive(Debug)]
        struct FailingNumberStr;

        impl DeserializeFromNumberString for FailingNumberStr {
            fn from_number_str<E: serde_core::de::Error>(_number_str: String) -> Result<Self, E> {
                Err(E::custom("failing number str"))
            }
        }

        impl<'de> Deserialize<'de> for FailingNumberStr {
            fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                DeserializeFromNumberString::deserialize(deserializer)
            }
        }

        match deserialize::<FailingNumberStr>("1") {
            Err(DeserializerError::Custom { message }) => assert_eq!(message, "failing number str"),
            r => panic!("unexpected result: {r:?}"),
        }
    }

    /// Tests behavior when a custom `Deserialize` uses `NUMBER_STR_TOKEN` and tries to deserialize
    /// unexpected data
    #[test]
    fn deserialize_bogus() {
        #[derive(Debug)]
        struct BogusDeserialize;

        impl<'de> Deserialize<'de> for BogusDeserialize {
            fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                struct BogusVisitor;

                impl<'de> Visitor<'de> for BogusVisitor {
                    type Value = BogusDeserialize;

                    fn expecting(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
                        write!(formatter, "a newtype struct")
                    }

                    fn visit_newtype_struct<D: Deserializer<'de>>(
                        self,
                        deserializer: D,
                    ) -> Result<Self::Value, D::Error> {
                        // Call an unexpected deserializer method
                        // Note: Does not matter which `visitor` is provided here
                        deserializer.deserialize_bool(BogusVisitor)
                    }
                }

                deserializer.deserialize_newtype_struct(NUMBER_STR_TOKEN, BogusVisitor)
            }
        }

        match deserialize::<BogusDeserialize>("1") {
            Err(DeserializerError::Custom { message }) => {
                assert_eq!(message, "number string can only be deserialized as string")
            }
            r => panic!("unexpected result: {r:?}"),
        }
    }
}
