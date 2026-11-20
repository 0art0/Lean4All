namespace SameHeadCongruence

class Operation where
  apply : Nat → Nat

noncomputable def slow : Operation :=
  ⟨fun value => Nat.rec value (fun _ result => result) (2 ^ 128)⟩

def alias : Nat := 7

def aliasAgain : Nat := alias

-- The field projection is an abbreviation. Equal arguments must be compared
-- before unfolding the operation into its enormous course of recursion.
theorem shared (value : Nat) :
    @Operation.apply slow (alias + value) = @Operation.apply slow (7 + value) :=
  congrArg (@Operation.apply slow) (show alias + value = 7 + value from rfl)

theorem underBinder :
    (fun value : Nat => @Operation.apply slow (aliasAgain + value)) =
      (fun value : Nat => @Operation.apply slow (7 + value)) :=
  funext (fun value => congrArg (@Operation.apply slow)
    (show aliasAgain + value = 7 + value from rfl))

theorem motiveTransport (value : Nat) :
    @Operation.apply slow (alias + value) = @Operation.apply slow (7 + value) :=
  (congrArg (fun number => @Operation.apply slow number = @Operation.apply slow (7 + value))
    (show alias + value = 7 + value from rfl)).mpr rfl

def ignores : Operation := ⟨fun _ => 42⟩

theorem differentArguments :
    @Operation.apply ignores 7 = @Operation.apply ignores 8 := rfl

def identity : Operation := ⟨fun value => value⟩

theorem payloadControl : @Operation.apply identity 7 = 7 := rfl

end SameHeadCongruence
