prelude
namespace PropRec32

inductive Chain (α : Type) (r : α → α → Prop) : α → Prop where
  | start (x : α) : Chain α r x
  | step (x : α) (next : ∀ y, r y x → Chain α r y) : Chain α r x

theorem induction (α : Type) (r : α → α → Prop) (P : α → Prop)
    (base : ∀ x, P x)
    (step : ∀ x, (∀ y, r y x → P y) → P x)
    (x : α) (h : Chain α r x) : P x :=
  Chain.rec (motive := fun y _ => P y) base (fun y _ ih => step y ih) h

end PropRec32
