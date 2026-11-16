import Init.Data.Nat.Bitwise.Basic

/-! Native arithmetic remains available after unfolding aliases and data projections. -/
namespace NativeArithmeticUnfolding

def sentinel : Nat := 100000000
def alias : Nat := sentinel
def aliasAgain : Nat := alias

theorem exact_value : aliasAgain = 100000000 := rfl

theorem direct_bound : Nat.blt sentinel sentinel = false := rfl
theorem alias_bound : Nat.blt aliasAgain aliasAgain = false := rfl
theorem projected_bound :
    Nat.blt (Prod.snd (1, aliasAgain)) (Prod.snd (2, aliasAgain)) = false := rfl
theorem projected_successor_bound :
    Nat.ble (Nat.succ (Prod.snd (1, aliasAgain))) (Prod.snd (2, aliasAgain)) = false := rfl
theorem projected_equality :
    Nat.beq (Prod.snd (1, aliasAgain)) (Prod.snd (2, aliasAgain)) = true := rfl
theorem unequal_fields :
    Nat.beq (Prod.fst (1, aliasAgain)) (Prod.fst (2, aliasAgain)) = false := rfl
theorem surrounding_computation :
    (if Nat.blt (Prod.snd (1, aliasAgain)) (Prod.snd (2, aliasAgain))
     then 7 else Nat.add aliasAgain 1) = 100000001 := rfl
end NativeArithmeticUnfolding
