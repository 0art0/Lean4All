(* Distributed under the terms of the MIT license. *)
(** Result constraints computed from finite source expansion certificates.
    No field membership is consulted by these constraints; positivity itself
    proves that they do not vary with the recursive interpretation. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedPositivityExpansion
 NestedGenericExpansion NestedGenericMaterialReduction ModelNestedConstructorObservation.
Set Default Goal Selector "!".
Fixpoint expanded_result_absent owner c :=
 match c with
 | nec_result args => forallb (no_ind_occ owner) args
 | nec_field _ _ _ _ rest => expanded_result_absent owner rest
 end.
Lemma generic_expansion_result_absent {cf : checker_flags} {gc : GuardChecker}
 abstracts Σ owner md heads Γ marker u t c :
 generic_container_expansion_using abstracts Σ owner md heads Γ marker u t c ->
 expanded_result_absent owner c.
Proof.
 intro checked. induction checked; cbn; try assumption.
 apply All_forallb. eapply All_impl; [eassumption|].
 intros argument absent. exact (proj2 (andb_prop _ _ absent)).
Qed.
Module ModelNestedExpandedGuards (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedConstructorObservation.ModelNestedConstructorObservation Z C.
Import L.
Fixpoint expanded_result_guard (g : genv) v E c (values result : list ZFSet) : SProp :=
 match c with
 | nec_result args => values ≡ [] ∧ map (interp g v E) args ≡ result
 | nec_field _ _ _ _ rest => match values with
   | [] => FalseS | x :: xs => expanded_result_guard g v (scons x E) rest xs result end
 end.
Fixpoint expanded_constructor_fields (g : genv) v E owner ui c (values : list ZFSet) : SProp :=
 match c with
 | nec_result _ => values ≡ []
 | nec_field _ _ _ field rest => match values with
   | [] => FalseS | x :: xs => x ∈ interp g v E (material_field_term owner ui field) ∧
     expanded_constructor_fields g v (scons x E) owner ui rest xs end
 end.
Lemma expanded_observation_factorization g v owner ui marker u c E values result :
 nested_constructor_observation g v E (material_constructor_term owner ui marker u c) values result ↔
 expanded_constructor_fields g v E owner ui c values ∧ expanded_result_guard g v E c values result.
Proof.
 induction c in E,values |- *; cbn.
 - split; [intros [empty indices]; split; [exact empty|split; assumption]|
     intros [empty [_ indices]]; split; assumption].
 - destruct values as [|x xs]; cbn; [split; [intro bad; destruct bad|intros [bad _]; destruct bad]|].
   split.
   + intros [field rest]. destruct (fstS (IHc _ _) rest) as [fields guard]. split; [split; assumption|exact guard].
   + intros [[field fields] guard]. split; [exact field|]. apply (sndS (IHc _ _)). split; assumption.
Qed.
Lemma expanded_result_guard_agree g g' v owner c :
 (forall name u w, g.(g_const) name u w ≡ g'.(g_const) name u w) ->
 genv_agree (fun name => negb (owner == name)) g g' ->
 expanded_result_absent owner c ->
 forall E values result, expanded_result_guard g v E c values result ↔ expanded_result_guard g' v E c values result.
Proof.
 intros constants agreement absent. induction c in absent |- *; intros E values result; cbn in *.
 - assert (same : map (interp g v E) args ≡ map (interp g' v E) args).
   { apply map_eqS. apply forallb_All in absent. eapply All_impl; [exact absent|].
     intros a free. constructor. exact (interp_genv_noocc g g' v a E owner constants agreement free). }
   split; intros [empty indices]; split; [exact empty| |exact empty|].
   + exact (trans (sym same) indices).
   + exact (trans same indices).
 - destruct values; cbn; [split; exact (fun bad => bad)|]. apply IHc, absent.
Qed.
Theorem generic_expanded_result_guard_independent {cf : checker_flags} {gc : GuardChecker}
 abstracts Σ owner md heads Γ marker u t c
 (checked : generic_container_expansion_using abstracts Σ owner md heads Γ marker u t c)
 g g' v E values result :
 (forall name instance w, g.(g_const) name instance w ≡ g'.(g_const) name instance w) ->
 genv_agree (fun name => negb (owner == name)) g g' ->
 expanded_result_guard g v E c values result ↔ expanded_result_guard g' v E c values result.
Proof.
 intros constants agreement. apply (expanded_result_guard_agree g g' v owner c constants agreement).
 exact (generic_expansion_result_absent _ _ _ _ _ _ _ _ _ _ checked).
Qed.
End ModelNestedExpandedGuards.
