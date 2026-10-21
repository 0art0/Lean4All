def natRelation (a b : Nat) : Prop := a = b
def proofRelation (_ _ : True) : Prop := True

def liftTypeType (q : Quot natRelation) : Nat :=
  Quot.lift (fun n => n) (fun _ _ h => h) q

theorem liftTypeProp (q : Quot natRelation) : True :=
  Quot.lift (fun _ => True.intro) (fun _ _ _ => rfl) q

def liftPropType (q : Quot proofRelation) : Nat :=
  Quot.lift (fun _ => 7) (fun _ _ _ => rfl) q

theorem liftPropProp (q : Quot proofRelation) : True :=
  Quot.lift (fun _ => True.intro) (fun _ _ _ => rfl) q

theorem liftTypeTypeMk (n : Nat) : liftTypeType (Quot.mk natRelation n) = n := rfl
theorem liftPropTypeMk : liftPropType (Quot.mk proofRelation True.intro) = 7 := rfl

theorem indType (q : Quot natRelation) : True :=
  Quot.ind (β := fun _ => True) (fun _ => True.intro) q

theorem indProp (q : Quot proofRelation) : True :=
  Quot.ind (β := fun _ => True) (fun _ => True.intro) q

theorem soundType (a b : Nat) (h : natRelation a b) :
    Quot.mk natRelation a = Quot.mk natRelation b := Quot.sound h

theorem soundProp (a b : True) (h : proofRelation a b) :
    Quot.mk proofRelation a = Quot.mk proofRelation b := Quot.sound h
