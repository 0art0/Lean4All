-- Lean 4.34.0. Nonrecursive native mutual families must retain their nonrecursive source metadata.
mutual
  inductive FirstEnum : Type where
    | left | right
  inductive SecondEnum : Type where
    | one | two
end
