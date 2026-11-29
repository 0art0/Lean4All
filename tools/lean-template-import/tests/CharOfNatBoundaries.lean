import Init
/-! Genuine ordinary Char.ofNat decisions, independent of string-cache markers. -/
namespace CharOfNatBoundaries
 theorem zero : (Char.ofNat 0).toNat = 0 := rfl
 theorem beforeSurrogates : (Char.ofNat 55295).toNat = 55295 := rfl
 theorem firstSurrogate : (Char.ofNat 55296).toNat = 0 := rfl
 theorem lastSurrogate : (Char.ofNat 57343).toNat = 0 := rfl
 theorem afterSurrogates : (Char.ofNat 57344).toNat = 57344 := rfl
 theorem lastThreeByte : (Char.ofNat 65535).toNat = 65535 := rfl
 theorem firstFourByte : (Char.ofNat 65536).toNat = 65536 := rfl
 theorem lastScalar : (Char.ofNat 1114111).toNat = 1114111 := rfl
 theorem aboveScalars : (Char.ofNat 1114112).toNat = 0 := rfl
 theorem wordBoundary : (Char.ofNat 4294967296).toNat = 0 := rfl
 theorem huge : (Char.ofNat 340282366920938463463374607431768211456).toNat = 0 := rfl
end CharOfNatBoundaries
