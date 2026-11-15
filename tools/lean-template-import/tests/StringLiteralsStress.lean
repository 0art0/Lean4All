import Init
/-! Lean 4.34.0 mixed-width UTF-8 regression fixture.
    Export with lean4export StringLiteralsStress -- PrimitiveStringStress.{...}. -/
namespace PrimitiveStringStress
noncomputable def empty : String := ""
noncomputable def ascii : String := "Lean"
noncomputable def unicode : String := "λ∃∀🎉"
noncomputable def nul : String := "a\x00b"
theorem ascii_equation : ascii = String.ofList [Char.ofNatAux 76 (Or.inl (by decide)), Char.ofNatAux 101 (Or.inl (by decide)), Char.ofNatAux 97 (Or.inl (by decide)), Char.ofNatAux 110 (Or.inl (by decide))] := rfl
theorem unicode_equation : unicode = String.ofList [Char.ofNatAux 955 (Or.inl (by decide)), Char.ofNatAux 8707 (Or.inl (by decide)), Char.ofNatAux 8704 (Or.inl (by decide)), Char.ofNatAux 127881 (Or.inr ⟨by decide, by decide⟩)] := rfl
theorem unicode_bytes : unicode.toByteArray.data.toList.map UInt8.toNat =
  [206, 187, 226, 136, 131, 226, 136, 128, 240, 159, 142, 137] := rfl
end PrimitiveStringStress
