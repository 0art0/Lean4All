(* Distributed under the terms of the MIT license. *)
(** Connect the model's valuation-invariant block fixed point with the
    ordinary predicate fixed points used by observed mutual signatures.
    Taking the invariant core of a candidate is logical quantification;
    it does not require a quotient, chosen representative or new choice axiom. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelRecursive NestedFixedPoint.
From MetaRocq.SetModel Require Import GuardInst.
Module ModelNestedInvariantFixedPoint (Import Z : IZFU).
Include ModelRecursive.ModelRecursive Z.
Import L.
Set Default Goal Selector "!".
Definition invariant_core (R : vfam) : vfam :=
 fun w j args x => forall w', vagree w w' -> R w' j args x.
Lemma invariant_core_invariant R : vfam_inv (invariant_core R).
Proof.
 intros w w' [mono poly] j args x h w'' [mono' poly']. apply h.
 split; intro l; [now rw mono mono'|now rw poly poly'].
Qed.
Lemma invariant_core_counit R : vfam_le (invariant_core R) R.
Proof. intros w j args x h. apply (h w). split; reflexivity. Qed.
Lemma invariant_core_unit R : vfam_inv R -> vfam_le R (invariant_core R).
Proof. intros inv w j args x h w' same. exact (inv w w' same j args x h). Qed.
Lemma invariant_core_mono R S : vfam_le R S -> vfam_le (invariant_core R) (invariant_core S).
Proof. intros incl w j args x h w' same. exact (incl _ _ _ _ (h w' same)). Qed.
Definition nested_block_index : Set := valuation * (nat * (list ZFSet * ZFSet)).
Definition flatten_family (R : vfam) (ix : nested_block_index) : SProp :=
 R (fst ix) (fst (snd ix)) (fst (snd (snd ix))) (snd (snd (snd ix))).
Definition expand_family (P : nested_pred nested_block_index) : vfam :=
 fun w j args x => P (w,(j,(args,x))).
(** Slice invariant families directly. No quotient of valuations or chosen
    representative is needed; locality is used only below the old family. *)
Section InvariantSlice.
Context (F : vfam -> vfam)
 (preserves : forall R, vfam_inv R -> vfam_inv (F R))
 (mono : forall R S, vfam_inv R -> vfam_inv S -> vfam_le R S -> vfam_le (F R) (F S)).
Definition invariant_family_lfp : vfam :=
 fun w j args x => forall R, vfam_inv R -> vfam_le (F R) R -> R w j args x.
Lemma invariant_family_lfp_invariant : vfam_inv invariant_family_lfp.
Proof. intros w w' same j args x member R inv closed. exact (inv _ _ same _ _ _ (member R inv closed)). Qed.
Lemma invariant_family_lfp_closed : vfam_le (F invariant_family_lfp) invariant_family_lfp.
Proof.
 intros w j args x step R inv closed. apply closed.
 exact (mono _ R invariant_family_lfp_invariant inv (fun v k ps y h => h R inv closed) w j args x step).
Qed.
Context (region : vfam) (region_inv : vfam_inv region).
Definition invariant_slice_operator (R : vfam) : vfam :=
 fun w j args x => region w j args x ∧ F (fun v k ps y => invariant_family_lfp v k ps y ∧ R v k ps y) w j args x.
Lemma invariant_pair R S : vfam_inv R -> vfam_inv S ->
 vfam_inv (fun w j args x => R w j args x ∧ S w j args x).
Proof. intros invR invS w w' same j args x [a b]. split; [exact (invR _ _ same _ _ _ a)|exact (invS _ _ same _ _ _ b)]. Qed.
Lemma invariant_slice_preserves R : vfam_inv R -> vfam_inv (invariant_slice_operator R).
Proof. intro inv. apply invariant_pair; [exact region_inv|apply preserves, invariant_pair; [exact invariant_family_lfp_invariant|exact inv]]. Qed.
Lemma invariant_slice_mono R S : vfam_inv R -> vfam_inv S -> vfam_le R S ->
 vfam_le (invariant_slice_operator R) (invariant_slice_operator S).
Proof.
 intros invR invS incl w j args x [inside step]. split; [exact inside|].
 refine (mono _ _ (invariant_pair _ _ invariant_family_lfp_invariant invR)
   (invariant_pair _ _ invariant_family_lfp_invariant invS) _ w j args x step).
 intros v k ps y [old member]. split; [exact old|exact (incl _ _ _ _ member)].
Qed.
Definition invariant_sliced_lfp : vfam :=
 fun w j args x => forall R, vfam_inv R -> vfam_le (invariant_slice_operator R) R -> R w j args x.
Lemma invariant_sliced_lfp_invariant : vfam_inv invariant_sliced_lfp.
Proof. intros w w' same j args x member R inv closed. exact (inv _ _ same _ _ _ (member R inv closed)). Qed.
Lemma invariant_sliced_lfp_closed : vfam_le (invariant_slice_operator invariant_sliced_lfp) invariant_sliced_lfp.
Proof.
 intros w j args x step R inv closed. apply closed.
 exact (invariant_slice_mono _ R invariant_sliced_lfp_invariant inv
   (fun v k ps y h => h R inv closed) w j args x step).
Qed.
Lemma invariant_slice_forward : vfam_le invariant_sliced_lfp invariant_family_lfp.
Proof.
 intros w j args x member. apply (member invariant_family_lfp invariant_family_lfp_invariant).
 intros v k ps y [_ step]. apply invariant_family_lfp_closed.
 exact (mono _ _ (invariant_pair _ _ invariant_family_lfp_invariant invariant_family_lfp_invariant)
   invariant_family_lfp_invariant (fun _ _ _ _ h => fstS h) v k ps y step).
Qed.
Lemma invariant_slice_region : vfam_le invariant_sliced_lfp region.
Proof. intros w j args x member. exact (member region region_inv (fun _ _ _ _ h => fstS h)). Qed.
Context (local : forall R, vfam_inv R -> vfam_le R invariant_family_lfp ->
 forall w j args x, region w j args x -> F R w j args x ->
 F (fun v k ps y => region v k ps y ∧ R v k ps y) w j args x).
Theorem invariant_slice_exact w j args x :
 invariant_sliced_lfp w j args x ↔ region w j args x ∧ invariant_family_lfp w j args x.
Proof.
 split; [intro member; split; [exact (invariant_slice_region _ _ _ _ member)|exact (invariant_slice_forward _ _ _ _ member)]|].
 intros [inside member].
 pose (Q := fun v k ps y => invariant_family_lfp v k ps y ∧ (region v k ps y -> invariant_sliced_lfp v k ps y)).
 assert (invQ : vfam_inv Q).
 { apply invariant_pair; [exact invariant_family_lfp_invariant|].
   intros v v' same k ps y h valid. apply (invariant_sliced_lfp_invariant v v' same).
   exact (h (region_inv v' v (vagree_sym' _ _ same) k ps y valid)). }
 assert (closedQ : vfam_le (F Q) Q).
 { intros v k ps y step. split.
   - apply invariant_family_lfp_closed. exact (mono _ _ invQ invariant_family_lfp_invariant
       (fun _ _ _ _ h => fstS h) v k ps y step).
   - intro valid. apply invariant_sliced_lfp_closed. split; [exact valid|].
     refine (mono _ _ (invariant_pair _ _ region_inv invQ)
       (invariant_pair _ _ invariant_family_lfp_invariant invariant_sliced_lfp_invariant) _
       v k ps y (local Q invQ (fun _ _ _ _ h => fstS h) v k ps y valid step)).
     intros v' k' ps' y' [valid' [old prove]]. split; [exact old|exact (prove valid')]. }
 exact (sndS (member Q invQ closedQ) inside).
Qed.
End InvariantSlice.

(** The bound on candidates is a proof device: it need not occur in the
    resulting regional operator. *)
Section RegionalSlice.
Context (F : vfam -> vfam)
 (mono : forall R S, vfam_inv R -> vfam_inv S -> vfam_le R S -> vfam_le (F R) (F S))
 (region : vfam) (region_inv : vfam_inv region).
Definition invariant_region_operator (R : vfam) : vfam :=
 fun w j args x => region w j args x ∧ F R w j args x.
Lemma invariant_region_preserves
 (preserves : forall R, vfam_inv R -> vfam_inv (F R)) R :
 vfam_inv R -> vfam_inv (invariant_region_operator R).
Proof. intro inv. apply invariant_pair; [exact region_inv|exact (preserves R inv)]. Qed.
Lemma invariant_region_mono R S : vfam_inv R -> vfam_inv S -> vfam_le R S ->
 vfam_le (invariant_region_operator R) (invariant_region_operator S).
Proof. intros invR invS incl w j args x [valid step]. split; [exact valid|exact (mono _ _ invR invS incl _ _ _ _ step)]. Qed.
Lemma invariant_region_bounded w j args x :
 invariant_family_lfp invariant_region_operator w j args x ↔ invariant_sliced_lfp F region w j args x.
Proof.
 split; intro member.
 - apply (member _ (invariant_sliced_lfp_invariant F region)).
   intros v k ps y [valid step]. apply (invariant_sliced_lfp_closed F mono region). split; [exact valid|].
   refine (mono _ _ (invariant_sliced_lfp_invariant F region)
     (invariant_pair _ _ (invariant_family_lfp_invariant F) (invariant_sliced_lfp_invariant F region)) _ v k ps y step).
   intros v' k' ps' y' h. split; [exact (invariant_slice_forward F mono region _ _ _ _ h)|exact h].
 - apply (member _ (invariant_family_lfp_invariant invariant_region_operator)).
   intros v k ps y [valid step]. apply (invariant_family_lfp_closed invariant_region_operator invariant_region_mono).
   split; [exact valid|].
   refine (mono _ _ (invariant_pair _ _ (invariant_family_lfp_invariant F)
     (invariant_family_lfp_invariant invariant_region_operator))
     (invariant_family_lfp_invariant invariant_region_operator) _ v k ps y step).
   intros v' k' ps' y' [_ h]. exact h.
Qed.
Theorem invariant_region_exact
 (local : forall R, vfam_inv R -> vfam_le R (invariant_family_lfp F) ->
 forall w j args x, region w j args x -> F R w j args x ->
 F (fun v k ps y => region v k ps y ∧ R v k ps y) w j args x) w j args x :
 invariant_family_lfp invariant_region_operator w j args x ↔
 region w j args x ∧ invariant_family_lfp F w j args x.
Proof.
 split; intro h.
 - exact (fstS (invariant_slice_exact F mono region region_inv local w j args x)
     (fstS (invariant_region_bounded w j args x) h)).
 - exact (sndS (invariant_region_bounded w j args x)
     (sndS (invariant_slice_exact F mono region region_inv local w j args x) h)).
Qed.
End RegionalSlice.

Section PredicateBridge.
Context (F : vfam -> vfam)
 (preserves : forall R, vfam_inv R -> vfam_inv (F R))
 (monotone : forall R S, vfam_inv R -> vfam_inv S -> vfam_le R S -> vfam_le (F R) (F S)).
Definition invariant_predicate_operator (P : nested_pred nested_block_index) : nested_pred nested_block_index :=
 flatten_family (F (invariant_core (expand_family P))).
Lemma invariant_predicate_operator_mono : nested_mono invariant_predicate_operator.
Proof.
 intros P Q incl [w [j [args x]]] h.
 refine (monotone _ _ (invariant_core_invariant _) (invariant_core_invariant _) _ w j args x h).
 apply invariant_core_mono. intros w' j' args' x' hx. exact (incl _ hx).
Qed.
Theorem invariant_family_predicate_lfp w j args x :
 invariant_family_lfp F w j args x ↔
 nested_lfp invariant_predicate_operator (w,(j,(args,x))).
Proof.
 split.
 - intros member P closed.
   assert (prefixed : vfam_le (F (invariant_core (expand_family P)))
     (invariant_core (expand_family P))).
   { intros v k parameters value h v' same. apply (closed (v',(k,(parameters,value)))).
     exact (preserves _ (invariant_core_invariant _) v v' same k parameters value h). }
   exact (invariant_core_counit _ w j args x
     (member _ (invariant_core_invariant _) prefixed)).
 - intros member R invariant closed. apply (member (flatten_family R)).
   intros [v [k [parameters value]]] h. apply closed.
   exact (monotone _ _ (invariant_core_invariant _) invariant (invariant_core_counit _)
     v k parameters value h).
Qed.
End PredicateBridge.

(** Equality of invariant candidates suffices for the predicate bridge. This
    does not assert monotonicity or the unfolding equation for a nonmonotone
    operator. It transports the intersection of closed candidates exactly. *)
Theorem invariant_family_predicate_extensional_lfp
 (F : vfam -> vfam)
 (preserves : forall R, vfam_inv R -> vfam_inv (F R))
 (respects : forall R S, vfam_le R S -> vfam_le S R -> vfam_le (F R) (F S))
 w j args x :
 invariant_family_lfp F w j args x ↔
 nested_lfp (invariant_predicate_operator F) (w,(j,(args,x))).
Proof.
 split.
 - intros member P closed.
   assert (prefixed : vfam_le (F (invariant_core (expand_family P)))
     (invariant_core (expand_family P))).
   { intros v k parameters value step v' same. apply (closed (v',(k,(parameters,value)))).
     exact (preserves _ (invariant_core_invariant _) v v' same k parameters value step). }
   exact (invariant_core_counit _ w j args x
     (member _ (invariant_core_invariant _) prefixed)).
 - intros member R invariant closed. apply (member (flatten_family R)).
   intros [v [k [parameters value]]] step. apply closed.
   exact (respects _ R (invariant_core_counit _) (invariant_core_unit _ invariant)
     v k parameters value step).
Qed.

Section Block.
Context (g : genv) (kn : kername) (md : mutual_inductive_body) (good : genv_ok g).
Context (monotone : forall R S, vfam_inv R -> vfam_inv S -> vfam_le R S ->
 vfam_le (blockΨ g kn md R) (blockΨ g kn md S)).
(** Run 246: [block_lfp] ranges over families below which the constructors
    grow (design note R245); the bound comes with the block. *)
Context (bounded : ctor_mono g kn md).
Definition invariant_block_operator (P : nested_pred nested_block_index) : nested_pred nested_block_index :=
 flatten_family (blockΨ g kn md (invariant_core (expand_family P))).
Lemma invariant_block_operator_mono : nested_mono invariant_block_operator.
Proof.
 intros P Q incl [w [j [args x]]] h.
 refine (monotone _ _ (invariant_core_invariant _) (invariant_core_invariant _) _ w j args x h).
 apply invariant_core_mono. intros w' j' args' x' hx. exact (incl _ hx).
Qed.
Theorem invariant_block_lfp w j args x :
 block_lfp g kn md w j args x ↔
 nested_lfp invariant_block_operator (w,(j,(args,x))).
Proof.
 split.
 - intros member P closed.
   assert (prefixed : vfam_le (blockΨ g kn md (invariant_core (expand_family P)))
     (invariant_core (expand_family P))).
   { intros v k parameters value h v' same. apply (closed (v',(k,(parameters,value)))).
     exact (blockΨ_inv g kn md good _ (invariant_core_invariant _) v v' same k parameters value h). }
   exact (invariant_core_counit _ w j args x
     (block_lfp_least_mono g kn md bounded monotone _ (invariant_core_invariant _) prefixed w j args x member)).
 - intros member. split; [exact (lfp_wit_intro _ _ _ w (fun _ => True) I (ctor_mono_on_true _ _ _ bounded))|].
   intros G hG hw R invariant closed _.
   pose (R2 := fun v k a y => G v -> R v k a y).
   assert (inv2 : vfam_inv R2).
   { intros v v' same k a y h hv'.
     exact (invariant v v' same k a y (h (proj1 hG v' v (vagree_sym' _ _ same) hv'))). }
   refine (member (flatten_family R2) _ hw).
   intros [v [k [parameters value]]] h hv. apply (closed v k parameters value hv).
   refine (blockΨ_eq_at _ _ _ R2 R v k parameters value (gV_eq_at _ _ _ G R2 R v hG hv _ _) _).
   + intros v0 gv j0 a0 x0 y. exact (y gv).
   + intros v0 gv j0 a0 x0 y _. exact y.
   + exact (monotone _ _ (invariant_core_invariant _) inv2 (invariant_core_counit _) v k parameters value h).
Qed.
End Block.
End ModelNestedInvariantFixedPoint.
