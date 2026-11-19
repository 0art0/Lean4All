/- Genuine lazy-delta scheduling: aliases must expose the shared function
   without evaluating its enormous recursion. -/
namespace LeanHintScheduling
noncomputable def slow (n : Nat) : Nat := Nat.rec n (fun _ result => result) (2 ^ 128)
noncomputable abbrev short (n : Nat) : Nat := slow n
noncomputable abbrev shortAgain (n : Nat) : Nat := short n
@[irreducible] noncomputable def hidden (n : Nat) : Nat := slow n
theorem ordinary (n : Nat) : short n = slow n := rfl
theorem abbreviations (n : Nat) : short n = shortAgain n := rfl
end LeanHintScheduling
