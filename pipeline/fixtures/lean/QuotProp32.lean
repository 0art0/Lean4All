import Init
theorem QAll (p : Prop) (r : p → p → Prop) (q : Quot r) (P : Quot r → Prop)
    (h : ∀ a, P (Quot.mk r a)) : P q := Quot.ind h q
def QFun (p : Prop) (r : p → p → Prop) (q : Quot r) (α : Type) (f : p → α)
    (h : ∀ a b, r a b → f a = f b) := Quot.lift f h q
theorem QProof (p : Prop) (r : p → p → Prop) (q : Quot r) (α : Prop) (f : p → α)
    (h : ∀ a b, r a b → f a = f b) : α := Quot.lift f h q
