(* Distributed under the terms of the MIT license. *)

(* The bytes in a source string are retained exactly, within Rocq's
   primitive-string limit. *)
let primitive_payload source =
  Pstring.of_string (Byte_string.to_string source)

(* The UTF-8 decoder rejects malformed sequences, overlong encodings,
   surrogate code points, and values beyond U+10FFFF. *)
let literal_payload payload =
  let bytes = Pstring.to_string payload in
  let length = Stdlib.String.length bytes in
  let rec decode offset points =
    if offset = length then Some (Stdlib.List.rev points)
    else
      let codepoint = Stdlib.String.get_utf_8_uchar bytes offset in
      if Uchar.utf_decode_is_valid codepoint then
        decode (offset + Uchar.utf_decode_length codepoint)
          (Z.of_int (Uchar.to_int (Uchar.utf_decode_uchar codepoint)) :: points)
      else None
  in
  decode 0 []
