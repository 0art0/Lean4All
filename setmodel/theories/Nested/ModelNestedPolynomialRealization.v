(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICPositivityDefault.
Require MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.SetModel.SetTheory MetaRocq.SetModel.SetLogic.
Require MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.Nested.NestedFiniteTarget.
(** The parameter/self cases of the paper's structural views share one
    constructor algebra. This module retains all constructor tags and field
    positions; it does not assume that a source container has already been
    identified with a specialized copy. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst PCUICClosed.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint
 ModelNestedFiniteAlgebra NestedFiniteTarget NestedPolynomialOpening NestedMutualDeclarations NestedFiniteTargetReading.
Module ModelNestedPolynomialRealization (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedFiniteAlgebra.ModelNestedFiniteAlgebra Z C.
Import L.
Set Default Goal Selector "!".
Definition polynomial_values (A P : nested_pred ZFSet) (fields : list polynomial_field) (values : list ZFSet) :=
 #|values| ≡ #|fields| ∧ forall q field a,
 nth_error fields q = Some field -> nth_error values q = Some a ->
 if field.(pf_parameter) then A a else P a.
Definition polynomial_operator templates (A P : nested_pred ZFSet) x :=
 exS nat (fun k => match nth_error templates k with
 | None => FalseS
 | Some fields => exS (list ZFSet) (fun values =>
    polynomial_values A P fields values ∧ x ≡ ⟨tag k;enc values⟩)
 end).
Lemma polynomial_values_mono A A' P P' fields values :
 nested_le A A' -> nested_le P P' ->
 polynomial_values A P fields values -> polynomial_values A' P' fields values.
Proof.
 intros parameters recursive [length each]. split; [exact length|]. intros q field a found value.
 have member := each q field a found value. destruct field.(pf_parameter); [apply parameters|apply recursive]; exact member.
Qed.
Lemma polynomial_operator_mono templates A : nested_mono (polynomial_operator templates A).
Proof.
 intros P Q grow x [k step]. exists k. destruct (nth_error templates k) as [fields|]; [|exact step].
 destruct step as [values [fit code]]. exists values. split; [|exact code].
 exact (polynomial_values_mono _ _ _ _ _ _ (fun _ h => h) grow fit).
Qed.
Definition polynomial_reference parameter self field : finite_field :=
 (field.(pf_name),if field.(pf_parameter) then parameter else self).
Definition polynomial_references parameter self := map (polynomial_reference parameter self).
Lemma polynomial_reference_values parameter self P fields values :
 finite_field_values P (polynomial_references parameter self fields) values ↔
 polynomial_values (P parameter) (P self) fields values.
Proof.
 unfold finite_field_values,polynomial_values,polynomial_references. rw length_map.
 split; intros [length each]; split; try exact length.
 - intros q field a found value.
   have mapped : nth_error (map (polynomial_reference parameter self) fields) q = Some (polynomial_reference parameter self field)
     by (rw nth_error_map found; reflexivity).
   have member := each q field.(pf_name) (if field.(pf_parameter) then parameter else self) a mapped value.
   destruct field.(pf_parameter); exact member.
 - intros q na j a found value. rw nth_error_map in found.
   destruct (nth_error fields q) as [field|] eqn:field_at; [|discriminate found].
   inversion found; subst na j. have member := each q field a field_at value.
   destruct field.(pf_parameter); exact member.
Qed.
Definition polynomial_copy_shape parameter self templates family :=
 map snd family.(ff_constructors) = map (polynomial_references parameter self) templates.
(** Metadata for the same parameter/self view, before specialization. It
    constrains syntax only; all semantic closure and induction are derived. *)
Fixpoint polynomial_source_context self fields depth : context :=
 match fields with
 | [] => []
 | field::rest => vass field.(pf_name) field.(pf_sort)
    (if field.(pf_parameter) then tRel depth else tInd self [] [tRel depth]) ::
    polynomial_source_context self rest (S depth)
 end.
Lemma polynomial_context_length self fields : forall depth,
 #|polynomial_source_context self fields depth| = #|fields|.
Proof. induction fields; intro depth; cbn; [reflexivity|now rw IHfields]. Qed.
Lemma polynomial_context_assumptions self fields : forall depth,
 context_assumptions (polynomial_source_context self fields depth) = #|fields|.
Proof. induction fields; intro depth; cbn; [reflexivity|now rw IHfields]. Qed.
Lemma polynomial_context_nth self fields q field : nth_error fields q = Some field -> forall depth,
 nth_error (polynomial_source_context self fields depth) q = Some (vass field.(pf_name) field.(pf_sort)
   (if field.(pf_parameter) then tRel (depth+q) else tInd self [] [tRel (depth+q)])).
Proof.
 induction fields as [|first rest IH] in q |- *; [destruct q; discriminate|].
 destruct q as [|q]; cbn; intros found depth.
 - inversion found; subst first. now rw Nat.add_0_r.
 - rw (IH q found (S depth)). now replace (S depth+q)%nat with (depth+S q)%nat by lia.
Qed.
Record polynomial_source_shape ind md body templates := {
 pss_single : md.(ind_bodies) = [body];
 pss_index : ind.(inductive_ind) = 0;
 pss_count : md.(ind_npars) = 1;
 pss_parameter_name : aname;
 pss_parameter_sort : sort;
 pss_parameters : md.(ind_params) = [vass pss_parameter_name pss_parameter_sort (tSort Sort.type0)];
 pss_universes : md.(ind_universes) = Monomorphic_ctx;
 pss_informative : Sort.is_propositional body.(ind_sort) = false;
 pss_constructors : All2 (fun cd fields =>
   (cd.(cstr_args) = List.rev (polynomial_source_context ind fields 0)) * (cd.(cstr_indices) = []))%type
   body.(ind_ctors) templates
}.
Lemma polynomial_source_tsat g ind v E A fields values : genv_ok g -> forall depth,
 E depth ≡ A ->
 (#|values| ≡ #|fields| ∧ tsat g (subst_instance_valuation [] v) (polynomial_source_context ind fields depth) E values) ↔
 polynomial_values (fun a => a ∈ A) (fun a => a ∈ g.(g_ind) ind [] v [A]) fields values.
Proof.
 intro good. induction fields as [|field rest IH] in E,values |- *; intros depth parameter.
 - split; intros [length fit]; split; try exact length.
   + intros q f a found. destruct q; discriminate.
   + constructor.
 - destruct values as [|a values]; [split; intros [length fit]; destruct (eqS_S_0 _ (sym length))|].
   assert (domain : interp g (subst_instance_valuation [] v) E
     (if field.(pf_parameter) then tRel depth else tInd ind [] [tRel depth]) ≡
     (if field.(pf_parameter) then A else g.(g_ind) ind [] v [A])).
   { destruct field.(pf_parameter); [exact parameter|].
     refine (trans (fequal (fun B => g.(g_ind) ind [] (subst_instance_valuation [] v) [B]) parameter) _).
     apply finite_empty_instance_stable,good. }
   split.
   + intros [length [inside tail]]. split; [exact length|]. intros [|q] f a' found value.
     * inversion found; inversion value; subst f a'.
       have member := transpS (fun X => a ∈ X) domain inside. destruct field.(pf_parameter); exact member.
     * destruct (fstS (IH (scons a E) values (S depth) parameter) (mkAndS (fequal Nat.pred length) tail)) as [_ each].
       exact (each q f a' found value).
   + intros [length each]. split; [exact length|]. split.
     * apply (transpS (fun X => a ∈ X) (sym domain)). have member := each 0 field a eq_refl eq_refl.
       destruct field.(pf_parameter); exact member.
     * apply (sndS (IH (scons a E) values (S depth) parameter)). split; [exact (fequal Nat.pred length)|].
       intros q f a' found value. exact (each (S q) f a' found value).
Qed.
Lemma polynomial_tenv_field g v ind fields values E q field a :
 nth_error fields q = Some field -> nth_error values q = Some a -> forall depth,
 tenv g v (polynomial_source_context ind fields depth) E values (#|fields| - S q) ≡ a.
Proof.
 induction fields as [|first rest IH] in E,values,q |- *; [destruct q; discriminate|].
 destruct values as [|b values]; [destruct q; discriminate|].
 destruct q as [|q]; cbn; intros found value depth.
 - inversion value; subst b.
   replace (S #|rest| - 1) with (#|polynomial_source_context ind rest (S depth)| + 0) by (rw polynomial_context_length; lia).
   exact (tenv_shift g v _ (scons a E) values 0).
 - exact (IH values (scons b E) q found value (S depth)).
Qed.
Section Original.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 ind md body templates (shape : polynomial_source_shape ind md body templates)
 (declared : declared_minductive Σ ind.(inductive_mind) md)
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))).
Let g := genv_of Σ.(declarations).
Definition polynomial_original A := g.(g_ind) ind [] v [A].
Definition polynomial_source_lfp A := nested_lfp (polynomial_operator templates (fun a => a ∈ A)).
Lemma polynomial_source_parameter A : penv g (subst_instance_valuation [] v) md [A] 0 ≡ A.
Proof. unfold penv,ptel. rw (pss_parameters _ _ _ _ shape). reflexivity. Qed.
Lemma polynomial_source_fits A k cd fields values indices :
 nth_error body.(ind_ctors) k = Some cd -> nth_error templates k = Some fields ->
 ctor_fits g (subst_instance_valuation [] v) md body [A] indices k values ↔
 (polynomial_values (fun a => a ∈ A) (fun a => a ∈ polynomial_original A) fields values ∧ (nil : list ZFSet) ≡ indices).
Proof.
 intros found selected.
 destruct (All2_nth_error_Some k cd (pss_constructors _ _ _ _ shape) found) as [fs [source_at [args results]]].
 rw selected in source_at. inversion source_at; subst fs. unfold ctor_fits. rw found.
 unfold ctel,cindices. rw args results List.rev_involutive context_assumptions_rev polynomial_context_assumptions.
 cbn [map]. split.
 - intros [length [fit result]]. split; [|exact result].
   exact (fstS (polynomial_source_tsat g ind v _ A fields values (genv_of_ok _) 0 (polynomial_source_parameter A)) (mkAndS length fit)).
 - intros [[length each] result]. split; [exact length|]. split; [|exact result].
   exact (sndS (sndS (polynomial_source_tsat g ind v _ A fields values (genv_of_ok _) 0 (polynomial_source_parameter A)) (mkAndS length each))).
Qed.
Lemma polynomial_original_closed A : A ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0) ->
 forall x, polynomial_operator templates (fun a => a ∈ A) (fun a => a ∈ polynomial_original A) x -> x ∈ polynomial_original A.
Proof.
 intros small x [k step]. destruct (nth_error templates k) as [fields|] eqn:selected; [|destruct step].
 destruct step as [values [fit code]].
 destruct (All2_nth_error_Some_r k fields (pss_constructors _ _ _ _ shape) selected) as [cd [found metadata]].
 assert (informative : ind_informative body).
 { left. intro empty. rw empty nth_error_nil in found. discriminate. }
 assert (body_found : declared_inductive Σ ind md body).
 { split; [exact declared|]. rw (pss_index _ _ _ _ shape) (pss_single _ _ _ _ shape). reflexivity. }
 assert (parameters : pars_fit g md (subst_instance_valuation [] v) [A]).
 { unfold pars_fit,ptel. rw (pss_count _ _ _ _ shape) (pss_parameters _ _ _ _ shape).
   exact (mkAndS ttS (mkAndS small ttS)). }
 assert (instance : consistent_instance_ext (Σ,Monomorphic_ctx) md.(ind_universes) []).
 { unfold consistent_instance_ext. rw (pss_universes _ _ _ _ shape). reflexivity. }
 destruct (em_ind Σ modeled Monomorphic_ctx ind md body [] v [A] body_found informative instance valid parameters) as [same].
 apply (transpS (fun X => x ∈ X) (sym same)).
 assert (value : x ≡ ctor_sem md body k [] v ([A] ++ values)).
 { unfold ctor_sem,ctor_val. rw (pss_count _ _ _ _ shape) (pss_informative _ _ _ _ shape). exact code. }
 apply (transpS (fun x => x ∈ ind_sem g md body [] v [A]) (sym value)).
 apply (ind_sem_intro g md body k [] v [A] [] values); [symmetry; exact (pss_count _ _ _ _ shape)|].
 apply (sndS (polynomial_source_fits A k cd fields values [] found selected)). split; [exact fit|reflexivity].
Qed.
Lemma polynomial_source_recursion A k cd fields values :
 nth_error body.(ind_ctors) k = Some cd -> nth_error templates k = Some fields ->
 polynomial_values (fun a => a ∈ A) (fun a => a ∈ polynomial_original A) fields values ->
 rec_ih g ind.(inductive_mind) [] v (subst_instance_valuation [] v)
   (fun _ args x => polynomial_source_lfp (hd ∅ args) x) cd
   (tenv g (subst_instance_valuation [] v) (ctel cd) (penv g (subst_instance_valuation [] v) md [A]) values) ->
 polynomial_values (fun a => a ∈ A) (polynomial_source_lfp A) fields values.
Proof.
 intros found selected [length each] ih.
 destruct (All2_nth_error_Some k cd (pss_constructors _ _ _ _ shape) found) as [fs [source_at [args results]]].
 rw selected in source_at. inversion source_at; subst fs.
 unfold ctel in ih. rw args List.rev_involutive in ih.
 pose (E := tenv g (subst_instance_valuation [] v) (polynomial_source_context ind fields 0)
    (penv g (subst_instance_valuation [] v) md [A]) values).
 split; [exact length|]. intros q field a field_at value.
 have member := each q field a field_at value.
 destruct field.(pf_parameter) eqn:recursive; [exact member|].
 assert (bound : q < #|fields|) by (apply nth_error_Some; rw field_at; discriminate).
 assert (lookup : nth_error (cstr_args cd) (#|fields| - S q) =
   Some (vass field.(pf_name) field.(pf_sort) (tInd ind [] [tRel q]))).
 { have forward := polynomial_context_nth ind fields q field field_at 0.
   cbn in forward. rw recursive in forward.
   assert (bound_context : q < #|polynomial_source_context ind fields 0|) by (rw polynomial_context_length; exact bound).
   rw (nth_error_rev _ _ bound_context) polynomial_context_length in forward.
   rw args. exact forward. }
 assert (value_eq : E (#|fields| - S q) ≡ a).
 { exact (polynomial_tenv_field g (subst_instance_valuation [] v) ind fields values _ q field a field_at value 0). }
 assert (parameter_eq : E (S (#|fields| - S q) + q) ≡ A).
 { unfold E. replace (S (#|fields| - S q) + q)%nat with (#|polynomial_source_context ind fields 0| + 0)%nat
     by (rw polynomial_context_length; lia).
   exact (trans (tenv_shift g (subst_instance_valuation [] v) _ _ values 0) (polynomial_source_parameter A)). }
 apply (transpS (polynomial_source_lfp A) value_eq).
 apply (transpS (fun B => polynomial_source_lfp B (E (#|fields| - S q))) parameter_eq).
 refine (ih (#|fields| - S q) (vass field.(pf_name) field.(pf_sort) (tInd ind [] [tRel q])) [] ind [] [tRel q] sProp
   lookup eq_refl eq_refl eq_refl ∅ empty_in_oneS _).
 change (E (#|fields| - S q) ∈ g.(g_ind) ind [] v [E (S (#|fields| - S q) + q)]).
 apply (transpS (fun B => E (#|fields| - S q) ∈ g.(g_ind) ind [] v [B]) (sym parameter_eq)).
 exact (transpS (fun a => a ∈ polynomial_original A) (sym value_eq) member).
Qed.
Theorem polynomial_original_least A x : x ∈ polynomial_original A -> polynomial_source_lfp A x.
Proof.
 assert (step : rec_step g ind.(inductive_mind) md [] v (fun _ args x => polynomial_source_lfp (hd ∅ args) x)).
 { intros j idecl k cd pv iv values found ctor count parameters fit ih.
   rw (pss_single _ _ _ _ shape) in found. destruct j as [|j]; cbn in found;
   [|rw nth_error_nil in found; discriminate]. inversion found; subst idecl.
   rw (pss_count _ _ _ _ shape) in count. destruct pv as [|B [|extra pv]]; try discriminate count.
   destruct (All2_nth_error_Some k cd (pss_constructors _ _ _ _ shape) ctor) as [fields [selected metadata]].
   destruct (fstS (polynomial_source_fits B k cd fields values iv ctor selected) fit) as [fields_fit result].
   unfold polynomial_source_lfp. apply (nested_lfp_closed _ (polynomial_operator_mono templates (fun a => a ∈ B))).
   exists k. rw selected. exists values. split.
   - exact (polynomial_source_recursion B k cd fields values ctor selected fields_fit ih).
   - unfold ctor_val. rw (pss_informative _ _ _ _ shape). reflexivity. }
 intro member.
 assert (size : #|([] : Instance.t)| = #|abstract_instance md.(ind_universes)|).
 { rw (pss_universes _ _ _ _ shape). reflexivity. }
 assert (rebuilt : x ∈ g.(g_ind) (mkInd ind.(inductive_mind) ind.(inductive_ind)) [] v [A]).
 { unfold polynomial_original in member. destruct ind; exact member. }
 destruct (em_rec Σ modeled ind.(inductive_mind) md [] v (fun _ args x => polynomial_source_lfp (hd ∅ args) x)
   declared size step ind.(inductive_ind) [A] x rebuilt) as [result]. exact result.
Qed.
Theorem polynomial_original_fixed_point A x : A ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0) ->
 x ∈ polynomial_original A ↔ polynomial_source_lfp A x.
Proof.
 intro small. split; [apply polynomial_original_least|].
 intro least. exact (least _ (polynomial_original_closed A small)).
Qed.
End Original.

Section Copy.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 target families (declared : declared_minductive Σ target (finite_target target families))
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx)))
 parameter self (different : parameter <> self) templates family
 (found : nth_error families self = Some family)
 (shape : polynomial_copy_shape parameter self templates family).
Let A := fun a => a ∈ finite_completed Σ target v parameter.
Definition polynomial_selected := finite_selected_operator Σ target families v (fun i => Nat.eqb i self).
Lemma polynomial_selected_step P x : polynomial_selected P (self,x) ↔
 polynomial_operator templates A (fun a => P (self,a)) x.
Proof.
 unfold polynomial_selected,finite_selected_operator. cbn. rw Nat.eqb_refl.
 unfold finite_algebra. rw found. unfold polynomial_operator.
 assert (parameter_not_self : Nat.eqb parameter self = false) by (apply Nat.eqb_neq; exact different).
 assert (entries : forall k, option_map snd (nth_error family.(ff_constructors) k) =
   option_map (polynomial_references parameter self) (nth_error templates k)).
 { intro k. unfold polynomial_copy_shape in shape. rw -!nth_error_map shape nth_error_map. reflexivity. }
 split; intros [k step]; exists k; specialize (entries k);
 destruct (nth_error family.(ff_constructors) k) as [[name fields]|];
 destruct (nth_error templates k) as [source|]; cbn in entries; try discriminate entries; try exact step.
 - inversion entries; subst fields. destruct step as [values [fit code]]. exists values. split; [|exact code].
   have converted := fstS (polynomial_reference_values parameter self _ source values) fit.
   cbn in converted. rw Nat.eqb_refl parameter_not_self in converted. exact converted.
 - inversion entries; subst fields. destruct step as [values [fit code]]. exists values. split; [|exact code].
   apply (sndS (polynomial_reference_values parameter self _ source values)).
   cbn. rw Nat.eqb_refl parameter_not_self. exact fit.
Qed.
Theorem completed_polynomial_copy x :
 x ∈ finite_completed Σ target v self ↔ nested_lfp (polynomial_operator templates A) x.
Proof.
 have selected := finite_completed_selected Σ modeled target families declared v valid (fun i => Nat.eqb i self) self x (Nat.eqb_refl self).
 split.
 - intro member. have least := fstS selected member.
   intros P closed. apply (least (fun ix => P ix.2)).
   intros [j a] step. unfold polynomial_selected,finite_selected_operator in step; cbn in step.
   destruct (Nat.eqb j self) eqn:pick; [|destruct step]. apply Nat.eqb_eq in pick; subst j.
   apply closed. apply (fstS (polynomial_selected_step (fun ix => P ix.2) a)).
   unfold polynomial_selected,finite_selected_operator; cbn. now rw Nat.eqb_refl.
 - intro least. apply (sndS selected).
   apply (least (fun a => nested_lfp polynomial_selected (self,a))). intros a step.
   apply (nested_lfp_closed _ (finite_selected_mono Σ target families v (fun i => Nat.eqb i self)) (self,a)).
   exact (sndS (polynomial_selected_step _ a) step).
Qed.
End Copy.
Lemma polynomial_reverse_assumptions ind fields : forall depth,
 assumption_context (List.rev (polynomial_source_context ind fields depth)).
Proof.
 induction fields; intro depth; cbn; [constructor|].
 apply assumption_context_app_inv; [apply IHfields|repeat constructor].
Qed.
Lemma finite_reverse_assumptions target fields : assumption_context (List.rev (finite_context target fields)).
Proof.
 induction fields as [|[na j] fields IH]; cbn; [constructor|].
 apply assumption_context_app_inv; [exact IH|repeat constructor].
Qed.
Lemma assumption_branch_encoding g md body k cd u v pv value :
 nth_error body.(ind_ctors) k = Some cd -> Sort.is_propositional body.(ind_sort) = false ->
 assumption_context cd.(cstr_args) ->
 branch_sem g md body k u v pv value ≡
 map (fun i => nth i (List.rev (dec #|cd.(cstr_args)| (psnd value))) ∅) (seq 0 #|cd.(cstr_args)|).
Proof.
 intros found informative assumptions. unfold branch_sem. rw found.
 unfold branch_bs. rw informative (assumption_context_assumptions _ assumptions).
 apply map_eqS. apply forall_nth_error_All. intros q i index. constructor.
 apply (tenv_assumption_context g (subst_instance_valuation u v) cd.(cstr_args) _ _ assumptions (dec_length _ _)).
 apply nth_error_In in index. apply in_seq in index. lia.
Qed.
Section Realization.
Context {cf : checker_flags} (Σ : global_env) (wfΣ : wf Σ) (modeled : env_model Σ)
 target families (target_declared : declared_minductive Σ target (finite_target target families))
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx)))
 parameter self (different : parameter <> self) parameter_family family
 (parameter_found : nth_error families parameter = Some parameter_family)
 (found : nth_error families self = Some family)
 ind md body templates (source_shape : polynomial_source_shape ind md body templates)
 (source_declared : declared_minductive Σ ind.(inductive_mind) md)
 (copy_shape : polynomial_copy_shape parameter self templates family).
Theorem completed_polynomial_equivalence :
 finite_completed Σ target v self ≡ g_ind (genv_of Σ.(declarations)) ind [] v [finite_completed Σ target v parameter].
Proof.
 have small := finite_completed_family_small Σ wfΣ modeled target families target_declared
   parameter parameter_family parameter_found v valid.
 apply ZFext; intros x member.
 all: have copy := completed_polynomial_copy Σ modeled target families target_declared v valid
   parameter self different templates family found copy_shape x.
 all: have original := polynomial_original_fixed_point Σ modeled ind md body templates source_shape source_declared v valid
   (finite_completed Σ target v parameter) x small.
 - exact (sndS original (fstS copy member)).
 - exact (sndS copy (fstS original member)).
Qed.
(** Constructor and case coherence use the exact shared representation. *)
Lemma polynomial_source_declared : declared_inductive Σ ind md body.
Proof. split; [exact source_declared|]. rw (pss_single _ _ _ _ source_shape) (pss_index _ _ _ _ source_shape). reflexivity. Qed.
Lemma polynomial_target_declared : declared_inductive Σ (mkInd target self) (finite_target target families)
 (nested_declaration_body target [] #|families| [] self (finite_family_view family)).
Proof. split; [exact target_declared|exact (finite_body_lookup _ _ _ _ found)]. Qed.
Theorem polynomial_constructor_coherence k values :
 g_ctor (genv_of Σ.(declarations)) ind k [] v (finite_completed Σ target v parameter :: values) ≡
 g_ctor (genv_of Σ.(declarations)) (mkInd target self) k [] v values.
Proof.
 destruct (em_ctor Σ modeled ind k md body [] v (finite_completed Σ target v parameter :: values) polynomial_source_declared) as [source].
 destruct (em_ctor Σ modeled (mkInd target self) k (finite_target target families) _ [] v values polynomial_target_declared) as [copy].
 refine (trans source (trans _ (sym copy))). unfold ctor_sem,ctor_val.
 rw (pss_count _ _ _ _ source_shape) (pss_informative _ _ _ _ source_shape). reflexivity.
Qed.
Theorem polynomial_branch_coherence k fields value : nth_error templates k = Some fields ->
 g_branch (genv_of Σ.(declarations)) ind k [] v [finite_completed Σ target v parameter] value ≡
 g_branch (genv_of Σ.(declarations)) (mkInd target self) k [] v [] value.
Proof.
 intro selected.
 destruct (All2_nth_error_Some_r k fields (pss_constructors _ _ _ _ source_shape) selected) as [cd [source_at [source_args source_indices]]].
 assert (entries : option_map snd (nth_error family.(ff_constructors) k) = Some (polynomial_references parameter self fields)).
 { unfold polynomial_copy_shape in copy_shape. rw -nth_error_map copy_shape nth_error_map selected. reflexivity. }
 destruct (nth_error family.(ff_constructors) k) as [[name references]|] eqn:copy_at; [|discriminate entries].
 inversion entries; subst references.
 destruct (em_branch Σ modeled ind k md body [] v [finite_completed Σ target v parameter] value polynomial_source_declared) as [source].
 destruct (em_branch Σ modeled (mkInd target self) k (finite_target target families) _ [] v [] value polynomial_target_declared) as [copy].
 refine (trans source (trans _ (sym copy))).
 assert (source_assumptions : assumption_context cd.(cstr_args)).
 { rw source_args. apply polynomial_reverse_assumptions. }
 have source_encoding := assumption_branch_encoding (genv_of Σ.(declarations)) md body k cd [] v
   [finite_completed Σ target v parameter] value source_at (pss_informative _ _ _ _ source_shape) source_assumptions.
 rw source_args List.length_rev polynomial_context_length in source_encoding.
 refine (trans source_encoding (sym _)).
 pose (copy_cd := nested_declaration_constructor target [] #|families| [] self Sort.type0
   (name,finite_constructor_view (polynomial_references parameter self fields))).
 assert (copy_lookup : nth_error (ind_ctors (nested_declaration_body target [] #|families| [] self (finite_family_view family))) k = Some copy_cd).
 { apply finite_constructor_lookup. exact copy_at. }
 assert (copy_assumptions : assumption_context copy_cd.(cstr_args)).
 { unfold copy_cd. cbn [nested_declaration_constructor cstr_args]. rw finite_constructor_fields. apply finite_reverse_assumptions. }
 have copy_encoding := assumption_branch_encoding (genv_of Σ.(declarations)) (finite_target target families) _ k copy_cd [] v [] value
   copy_lookup eq_refl copy_assumptions.
 unfold copy_cd in copy_encoding. cbn [nested_declaration_constructor cstr_args] in copy_encoding.
 rw finite_constructor_fields List.length_rev in copy_encoding.
 unfold finite_context,polynomial_references in copy_encoding. rw !length_map in copy_encoding. exact copy_encoding.
Qed.
End Realization.
(** Entry point over actual emissions. The target model and parameter bound
    are conclusions of the finite backend, not premises of realization. *)
Theorem read_polynomial_realization {cf : checker_flags} univs retro rest target labels outputs families
 (wellformed : wf (mk_global_env univs rest retro))
 (modeled : env_model (mk_global_env univs rest retro))
 (fresh : fresh_global target rest) (legal : on_udecl univs Monomorphic_ctx)
 (read : read_finite_emissions target labels outputs = Some families)
 parameter self (different : parameter <> self) parameter_family family
 (parameter_found : nth_error families parameter = Some parameter_family)
 (found : nth_error families self = Some family)
 ind md body templates (source_shape : polynomial_source_shape ind md body templates)
 (source : declared_minductive (mk_global_env univs rest retro) ind.(inductive_mind) md)
 (copy_shape : polynomial_copy_shape parameter self templates family)
 v (valid : satisfies v (global_ext_constraints (mk_global_env univs rest retro,Monomorphic_ctx))) :
 let extended := mk_global_env univs ((target,InductiveDecl (finite_target target families))::rest) retro in
 g_ind (genv_of extended.(declarations)) (mkInd target self) [] v [] ≡
 g_ind (genv_of extended.(declarations)) ind [] v
  [g_ind (genv_of extended.(declarations)) (mkInd target parameter) [] v []].
Proof.
 cbn zeta. destruct (read_finite_emissions_model univs retro rest target labels outputs families
  wellformed modeled fresh legal read) as [wf_target model_target].
 refine (completed_polynomial_equivalence _ wf_target model_target target families _ v valid parameter self different
  parameter_family family parameter_found found ind md body templates source_shape _ copy_shape).
 - now left.
 - now right.
Qed.
End ModelNestedPolynomialRealization.

(* ---- run 212: merged from ModelNestedFinitePair.v ---- *)
Module ModelNestedFinitePair.
(** Eliminate a pair of specialized families from an actual completed mutual
    model. Other families are frozen at their completed interpretations. *)
Import Stdlib.ssr.ssreflect.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SetTheory MetaRocq.SetModel.SetLogic MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.Nested.NestedFiniteTarget.
Module ModelNestedFinitePair (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedPolynomialRealization.ModelNestedPolynomialRealization Z C.
Import L.
Set Default Goal Selector "!".
Section Pair.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 target families (declared : declared_minductive Σ target (finite_target target families))
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx)))
 (main copy : nat) (different : main <> copy).
Definition finite_pair_members (X Y : nested_pred ZFSet) j a :=
 if Nat.eqb j main then X a else if Nat.eqb j copy then Y a
 else a ∈ finite_completed Σ target v j.
Definition finite_pair_main X Y := finite_algebra families (finite_pair_members X Y) main.
Definition finite_pair_copy X Y := finite_algebra families (finite_pair_members X Y) copy.
Lemma finite_pair_members_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 forall j, nested_le (finite_pair_members X Y j) (finite_pair_members X' Y' j).
Proof. intros hx hy j a. unfold finite_pair_members. destruct (Nat.eqb j main); [apply hx|].
 destruct (Nat.eqb j copy); [apply hy|exact (fun h => h)]. Qed.
Lemma finite_pair_main_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (finite_pair_main X Y) (finite_pair_main X' Y').
Proof. intros hx hy x step. refine (finite_algebra_mono families _ _ _ _ x step). now apply finite_pair_members_mono. Qed.
Lemma finite_pair_copy_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (finite_pair_copy X Y) (finite_pair_copy X' Y').
Proof. intros hx hy x step. refine (finite_algebra_mono families _ _ _ _ x step). now apply finite_pair_members_mono. Qed.
Lemma finite_pair_included : forall ix,
 mutual_carrier finite_pair_main finite_pair_copy ix ->
 match ix with inl a => a ∈ finite_completed Σ target v main
 | inr a => a ∈ finite_completed Σ target v copy end.
Proof.
 apply nested_lfp_least. intros [a|a] step;
 apply (finite_completed_closed Σ modeled target families declared v valid).
 all: refine (finite_algebra_mono families _ _ _ _ a step).
 all: intros j x; unfold finite_pair_members; destruct (Nat.eqb_spec j main); [subst j; exact (fun h => h)|];
 destruct (Nat.eqb_spec j copy); [subst j; exact (fun h => h)|exact (fun h => h)].
Qed.
Lemma finite_pair_completed : forall j a, a ∈ finite_completed Σ target v j ->
 finite_pair_members (mutual_main finite_pair_main finite_pair_copy)
   (mutual_container finite_pair_main finite_pair_copy) j a.
Proof.
 apply (finite_completed_induction Σ modeled target families declared v).
 intros j a step. unfold finite_pair_members at 1.
 destruct (Nat.eqb_spec j main) as [same|other]; [subst j|].
 - exact (nested_lfp_closed _ (mutual_operator_mono _ _ finite_pair_main_mono finite_pair_copy_mono) (inl a) step).
 - destruct (Nat.eqb_spec j copy) as [same|outside]; [subst j|].
   + exact (nested_lfp_closed _ (mutual_operator_mono _ _ finite_pair_main_mono finite_pair_copy_mono) (inr a) step).
   + apply (finite_completed_closed Σ modeled target families declared v valid).
     refine (finite_algebra_mono families _ _ _ j a step). intros i x.
     unfold finite_pair_members. destruct (Nat.eqb_spec i main); [subst i; apply (finite_pair_included (inl x))|].
     destruct (Nat.eqb_spec i copy); [subst i; apply (finite_pair_included (inr x))|exact (fun h => h)].
Qed.
Theorem finite_pair_main_exact a : a ∈ finite_completed Σ target v main ↔
 mutual_main finite_pair_main finite_pair_copy a.
Proof.
 split; [|apply (finite_pair_included (inl a))]. intro member.
 have result := finite_pair_completed main a member.
 unfold finite_pair_members in result. now rw Nat.eqb_refl in result.
Qed.
Theorem finite_pair_copy_exact a : a ∈ finite_completed Σ target v copy ↔
 mutual_container finite_pair_main finite_pair_copy a.
Proof.
 split; [|apply (finite_pair_included (inr a))]. intro member.
 have result := finite_pair_completed copy a member.
 unfold finite_pair_members in result. destruct (Nat.eqb_spec copy main); [congruence|].
 now rw Nat.eqb_refl in result.
Qed.
Theorem finite_pair_nested_main a : a ∈ finite_completed Σ target v main ↔
 nested_main finite_pair_main finite_pair_copy a.
Proof.
 have same := nested_mutual_main finite_pair_main finite_pair_copy finite_pair_main_mono finite_pair_copy_mono a.
 split; intro member.
 - exact (sndS same (fstS (finite_pair_main_exact a) member)).
 - exact (sndS (finite_pair_main_exact a) (fstS same member)).
Qed.
Theorem finite_pair_at_completed a : a ∈ finite_completed Σ target v copy ↔
 nested_lfp (finite_pair_copy (fun x => x ∈ finite_completed Σ target v main)) a.
Proof.
 have same := mutual_container_at_completed_main finite_pair_main finite_pair_copy finite_pair_main_mono finite_pair_copy_mono a.
 split.
 - intro member. have least := sndS same (fstS (finite_pair_copy_exact a) member).
   apply (least _). intros x step. apply nested_lfp_closed.
   + intros P Q grow. apply finite_pair_copy_mono; [exact (fun _ h => h)|exact grow].
   + refine (finite_pair_copy_mono _ _ _ _ _ (fun _ h => h) x step).
     intros y inside. exact (sndS (finite_pair_main_exact y) inside).
 - intro member. apply (sndS (finite_pair_copy_exact a)), (fstS same).
   apply (member _). intros x step. apply nested_lfp_closed.
   + intros P Q grow. apply finite_pair_copy_mono; [exact (fun _ h => h)|exact grow].
   + refine (finite_pair_copy_mono _ _ _ _ _ (fun _ h => h) x step).
     intros y inside. exact (fstS (finite_pair_main_exact y) inside).
Qed.
End Pair.
End ModelNestedFinitePair.
End ModelNestedFinitePair.
