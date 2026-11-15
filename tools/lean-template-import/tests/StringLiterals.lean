import Init
/-! Genuine Lean 4.34.0 UTF-8 literals and constructor/byte equations.
    Export with lean4export StringLiterals -- PrimitiveStringImport.{...}. -/
namespace PrimitiveStringImport
noncomputable def empty : String := ""
noncomputable def ascii : String := "Lean"
noncomputable def unicode : String := ""
noncomputable def nul : String := "a\x00b"
theorem ascii_equation : ascii = String.ofList [Char.ofNatAux 76 (Or.inl (by decide)), Char.ofNatAux 101 (Or.inl (by decide)), Char.ofNatAux 97 (Or.inl (by decide)), Char.ofNatAux 110 (Or.inl (by decide))] := rfl
theorem unicode_equation : unicode = String.ofList [Char.ofNatAux 128 (Or.inl (by decide))] := rfl
theorem unicode_bytes : unicode.toByteArray.data.toList.map UInt8.toNat =
  [194, 128] := rfl
end PrimitiveStringImport
