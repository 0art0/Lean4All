/- Lean 4.34.0. The auxiliary B/C cycle requires ordered recursor closure.
   Both open constructor equations are definitional in Lean. Export with
   lean4export MutualRecursorEquations -- foldB_next foldC_aux.
   noncomputable avoids Lean's code-generator restriction on mutual recursors;
   the definitions are ordinary kernel terms and the proofs are rfl. -/
mutual
  inductive A : Type where
    | seed : A
    | next : B → A
  inductive B : Type where
    | next : C → B
  inductive C : Type where
    | main : A → C
    | aux : B → C
end
noncomputable def foldA (t : A) : Bool :=
  A.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    true (fun _ ih => ih) (fun _ ih => ih) (fun _ ih => ih) (fun _ ih => ih) t
noncomputable def foldB (t : B) : Bool :=
  B.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    true (fun _ ih => ih) (fun _ ih => ih) (fun _ ih => ih) (fun _ ih => ih) t
noncomputable def foldC (t : C) : Bool :=
  C.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    true (fun _ ih => ih) (fun _ ih => ih) (fun _ ih => ih) (fun _ ih => ih) t
theorem foldB_next (t : C) : foldB (.next t) = foldC t := rfl
theorem foldC_aux (t : B) : foldC (.aux t) = foldB t := rfl
