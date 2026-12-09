(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.PCUIC.PCUICPositivityDefault.
Require MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.SetModel.SetTheory MetaRocq.SetModel.SetLogic.
Require MetaRocq.SetModel.Nested.ModelNestedMutualRealization MetaRocq.SetModel.Nested.NestedFiniteTarget.
Require MetaRocq.SetModel.Nested.NestedFiniteTargetReading MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedMutualTyping MetaRocq.SetModel.Nested.NestedMutualChecking.
Require Stdlib.ssr.ssreflect.

(* ---- run 212: merged from ModelNestedFiniteTarget.v ---- *)
Module ModelNestedFiniteTarget.
(** Model the ordinary finite target before interpreting its source interface. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SetTheory MetaRocq.SetModel.SetLogic MetaRocq.SetModel.Nested.ModelNestedMutualRealization MetaRocq.SetModel.Nested.NestedFiniteTarget MetaRocq.SetModel.Nested.NestedFiniteTargetReading MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualTyping MetaRocq.SetModel.Nested.NestedMutualChecking.
Import Stdlib.ssr.ssreflect.
Module ModelNestedFiniteTarget (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedMutualRealization.ModelNestedMutualRealization Z C.
Import L.
Set Default Goal Selector "!".
Theorem finite_target_model {cf : checker_flags} univs retro rest target bs :
 wf (mk_global_env univs rest retro) -> env_model (mk_global_env univs rest retro) ->
 fresh_global target rest -> on_udecl univs Monomorphic_ctx -> finite_target_bounded bs ->
 wf (mk_global_env univs ((target,InductiveDecl (finite_target target bs))::rest) retro) ×
 env_model (mk_global_env univs ((target,InductiveDecl (finite_target target bs))::rest) retro).
Proof.
 intros wellformed modeled fresh legal bounded.
 apply (nested_declaration_model univs retro rest target target Monomorphic_ctx [] (map finite_family_view bs) []
   wellformed modeled fresh legal);
 [repeat constructor|constructor; constructor|constructor; constructor| |apply finite_target_supported|apply finite_target_plain].
 rw length_map app_nil_r. now apply finite_bodies_checked.
Qed.
Theorem read_finite_target_model {cf : checker_flags} univs retro rest target sources bs :
 wf (mk_global_env univs rest retro) -> env_model (mk_global_env univs rest retro) ->
 fresh_global target rest -> on_udecl univs Monomorphic_ctx ->
 read_finite_target target sources = Some bs ->
 wf (mk_global_env univs ((target,InductiveDecl (finite_target target bs))::rest) retro) ×
 env_model (mk_global_env univs ((target,InductiveDecl (finite_target target bs))::rest) retro).
Proof.
 intros wellformed modeled fresh legal read. apply finite_target_model; try assumption.
 exact (proj1 (read_finite_target_sound _ _ _ read)).
Qed.
Theorem read_finite_emissions_model {cf : checker_flags} univs retro rest target labels outputs bs :
 wf (mk_global_env univs rest retro) -> env_model (mk_global_env univs rest retro) ->
 fresh_global target rest -> on_udecl univs Monomorphic_ctx ->
 read_finite_emissions target labels outputs = Some bs ->
 wf (mk_global_env univs ((target,InductiveDecl (finite_target target bs))::rest) retro) ×
 env_model (mk_global_env univs ((target,InductiveDecl (finite_target target bs))::rest) retro).
Proof.
 intros wellformed modeled fresh legal read. apply finite_target_model; try assumption.
 exact (proj1 (read_finite_emissions_sound _ _ _ _ read)).
Qed.
(** Every completed target family is small, including empty-constructor
    families. This is obtained from the ordinary model after construction. *)
Theorem finite_completed_family_small {cf : checker_flags}
 (Σ : global_env) (wellformed : wf Σ) (modeled : env_model Σ)
 target bs (declared : declared_minductive Σ target (finite_target target bs))
 i b (found : nth_error bs i = Some b) v
 (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))) :
 (genv_of Σ.(declarations)).(g_ind) (mkInd target i) [] v [] ∈
 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0).
Proof.
 assert (substituted : satisfies (subst_instance_valuation [] v) (global_ext_constraints (Σ,Monomorphic_ctx))).
 { apply (instance_valuation_satisfies Σ Σ Monomorphic_ctx Monomorphic_ctx [] v wellformed eq_refl);
   [exact (em_udecl Σ modeled target (finite_target target bs) declared)|reflexivity|exact valid]. }
 set (body := nested_declaration_body target [] #|bs| [] i (finite_family_view b)).
 assert (informative : ind_informative body) by (right; discriminate).
 apply (modeled_completed_family_small Σ modeled Monomorphic_ctx (mkInd target i)
   (finite_target target bs) body [] v []);
 [split; [exact declared|now apply finite_body_lookup]|exact informative|reflexivity|reflexivity|
 exact valid|exact substituted|exact (mkAndS ttS ttS)].
Qed.
End ModelNestedFiniteTarget.
End ModelNestedFiniteTarget.

(* ---- run 212: host file ModelNestedFiniteAlgebra.v ---- *)
(** Constructor algebras of completed ordinary targets. Leastness is derived
    from the modeled target's induction principle, not assumed for a guarded
    nested-source operator. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint NestedFiniteTarget NestedMutualDeclarations.
Import ModelNestedFiniteAlgebra.ModelNestedFiniteTarget.
Module ModelNestedFiniteAlgebra (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedFiniteTarget.ModelNestedFiniteTarget Z C.
Import L.
Set Default Goal Selector "!".
Definition finite_field_values (P : nat -> ZFSet -> SProp) (fields : list finite_field) (values : list ZFSet) : SProp :=
 #|values| ≡ #|fields| ∧ forall q na j a,
 nth_error fields q = Some (na,j) -> nth_error values q = Some a -> P j a.
Definition finite_algebra (families : list finite_family) (P : nat -> ZFSet -> SProp) j x : SProp :=
 match nth_error families j with
 | None => FalseS
 | Some b => exS nat (fun k => match nth_error b.(ff_constructors) k with
   | None => FalseS
   | Some (_,fields) => exS (list ZFSet) (fun values =>
       finite_field_values P fields values ∧ x ≡ ⟨tag k;enc values⟩)
   end)
 end.
Lemma finite_field_values_mono P Q fields values :
 (forall j x, P j x -> Q j x) -> finite_field_values P fields values -> finite_field_values Q fields values.
Proof. intros grow [length each]. split; [exact length|]. intros; apply grow; eapply each; eassumption. Qed.
Lemma finite_algebra_mono families P Q :
 (forall j x, P j x -> Q j x) -> forall j x, finite_algebra families P j x -> finite_algebra families Q j x.
Proof.
 intros grow j x. unfold finite_algebra.
 destruct (nth_error families j) as [b|]; [|intro impossible; destruct impossible].
 intros [k value]. exists k. destruct (nth_error (ff_constructors b) k) as [[name fields]|]; [|exact value].
 destruct value as [values [fit code]]. exists values. split; [|exact code].
 exact (finite_field_values_mono _ _ _ _ grow fit).
Qed.
Lemma finite_fields_assumptions target fields : context_assumptions (List.rev (finite_context target fields)) = #|fields|.
Proof.
 rw context_assumptions_rev. induction fields as [|[na j] fields IH]; cbn; [reflexivity|now rw IH].
Qed.
Lemma finite_empty_instance_stable g ind v args : genv_ok g ->
 g.(g_ind) ind [] (subst_instance_valuation [] v) args ≡ g.(g_ind) ind [] v args.
Proof. intros [_ [same _]]. apply same. split; [intro; reflexivity|intro i; destruct i; reflexivity]. Qed.
Lemma finite_fields_tsat g target v E fields values : genv_ok g ->
 (#|values| ≡ #|fields| ∧ tsat g (subst_instance_valuation [] v) (finite_context target fields) E values) ↔
 finite_field_values (fun j a => a ∈ g.(g_ind) (mkInd target j) [] v []) fields values.
Proof.
 intro good. induction fields as [|[na j] rest IH] in E,values |- *.
 - split; intros [length fit]; split; try exact length.
   + intros q na j a found. destruct q; discriminate.
   + constructor.
 - destruct values as [|a values].
   + split; intros [length fit]; destruct (eqS_S_0 _ (sym length)).
   + cbn [finite_context tsat]. split.
     * intros [length [inside tail]]. split; [exact length|].
       intros [|q] na' j' a' found value.
       -- inversion found; inversion value; subst na' j' a'. exact (transpS (fun A => a ∈ A)
            (finite_empty_instance_stable g _ v [] good) inside).
       -- destruct (fstS (IH (scons a E) values) (mkAndS (fequal Nat.pred length) tail)) as [_ each].
          exact (each q na' j' a' found value).
     * intros [length each]. split; [exact length|]. split.
       -- apply (transpS (fun A => a ∈ A) (sym (finite_empty_instance_stable g _ v [] good))).
          exact (each 0 na j a eq_refl eq_refl).
       -- apply (sndS (IH (scons a E) values)). split; [exact (fequal Nat.pred length)|].
          intros q na' j' a' found value. exact (each (S q) na' j' a' found value).
Qed.
Lemma finite_tenv_field g v target fields values E q na j a :
 nth_error fields q = Some (na,j) -> nth_error values q = Some a ->
 tenv g v (finite_context target fields) E values (#|fields| - S q) ≡ a.
Proof.
 induction fields as [|[nb k] rest IH] in values,E,q |- *; [destruct q; discriminate|].
 destruct values as [|b values]; [destruct q; discriminate|].
 destruct q as [|q]; cbn; intros found value.
 - inversion value; subst b. replace (S #|rest| - 1) with (#|finite_context target rest| + 0) by (unfold finite_context; rw length_map; lia).
   exact (tenv_shift g v (finite_context target rest) (scons a E) values 0).
 - exact (IH values (scons b E) q found value).
Qed.
Section Completed.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 target (families : list finite_family)
 (declared : declared_minductive Σ target (finite_target target families))
 (v : valuation) (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))).
Let g := genv_of Σ.(declarations).
Let md := finite_target target families.
Definition finite_completed j := g.(g_ind) (mkInd target j) [] v [].
Let members := fun j a => a ∈ finite_completed j.
Let body j b := nested_declaration_body target [] #|families| [] j (finite_family_view b).
Lemma finite_constructor_lookup j b k name fields :
 nth_error b.(ff_constructors) k = Some (name,fields) ->
 nth_error (body j b).(ind_ctors) k = Some
 (nested_declaration_constructor target [] #|families| [] j Sort.type0 (name,finite_constructor_view fields)).
Proof. intro found. cbn [body nested_declaration_body finite_family_view nbv_constructors ind_ctors]. rw !nth_error_map found. reflexivity. Qed.
Lemma finite_constructor_fits j b k name fields values iv :
 nth_error b.(ff_constructors) k = Some (name,fields) ->
 ctor_fits g (subst_instance_valuation [] v) md (body j b) [] iv k values ↔
 (finite_field_values members fields values ∧ (nil : list ZFSet) ≡ iv).
Proof.
 intro found. unfold ctor_fits. rw (finite_constructor_lookup _ _ _ _ _ found).
 unfold ctel, cindices. cbn [nested_declaration_constructor cstr_args cstr_indices].
 rw !finite_constructor_fields finite_constructor_result List.rev_involutive finite_fields_assumptions.
 cbn [skipn map].
 split.
 - intros [length [fit indices]]. split; [|exact indices]. exact (fstS (finite_fields_tsat g target v _ fields values (genv_of_ok _)) (mkAndS length fit)).
 - intros [[length each] indices]. split; [exact length|]. split; [|exact indices].
   exact (sndS (sndS (finite_fields_tsat g target v _ fields values (genv_of_ok _)) (mkAndS length each))).
Qed.
Lemma finite_completed_intro j b k name fields values :
 nth_error families j = Some b -> nth_error b.(ff_constructors) k = Some (name,fields) ->
 finite_field_values members fields values -> ⟨tag k;enc values⟩ ∈ finite_completed j.
Proof.
 intros found ctor fit.
 assert (informative : ind_informative (body j b)) by (right; discriminate).
 destruct (em_ind Σ modeled Monomorphic_ctx (mkInd target j) md (body j b) [] v []
   (conj declared (finite_body_lookup _ _ _ _ found)) informative eq_refl valid (mkAndS ttS ttS)) as [same].
 apply (transpS (fun A => ⟨tag k;enc values⟩ ∈ A) (sym same)).
 apply (ind_sem_intro g md (body j b) k [] v [] [] values eq_refl).
 apply (sndS (finite_constructor_fits j b k name fields values [] ctor)). split; [exact fit|reflexivity].
Qed.
Lemma finite_completed_closed j x : finite_algebra families members j x -> members j x.
Proof.
 unfold finite_algebra. destruct (nth_error families j) as [b|] eqn:found;
 [|intro impossible; destruct impossible].
 intros [k step]. destruct (nth_error b.(ff_constructors) k) as [[name fields]|] eqn:ctor;
 [|destruct step]. destruct step as [values [fit code]].
 exact (transpS (fun x => members j x) (sym code) (finite_completed_intro j b k name fields values found ctor fit)).
Qed.
Lemma finite_constructor_ih j name fields values E (P : nat -> ZFSet -> SProp) :
 finite_field_values members fields values ->
 rec_ih g target [] v (subst_instance_valuation [] v) (fun j _ x => P j x)
   (nested_declaration_constructor target [] #|families| [] j Sort.type0 (name,finite_constructor_view fields))
   (tenv g (subst_instance_valuation [] v) (finite_context target fields) E values) ->
 finite_field_values P fields values.
Proof.
 intros [length each] ih. split; [exact length|]. intros q na i a field value.
 assert (bound : q < #|fields|) by (apply nth_error_Some; rw field; discriminate).
 assert (lookup : nth_error (List.rev (finite_context target fields)) (#|fields| - S q) =
   Some (vass na Sort.type0 (tInd (mkInd target i) [] []))).
 { assert (bound_context : q < #|finite_context target fields|).
   { unfold finite_context. rw length_map. exact bound. }
   assert (found_context : nth_error (finite_context target fields) q =
      Some (vass na Sort.type0 (tInd (mkInd target i) [] []))).
   { unfold finite_context. rw nth_error_map field. reflexivity. }
   rw (nth_error_rev _ _ bound_context) in found_context.
   unfold finite_context in found_context. rw length_map in found_context. exact found_context. }
 have same := finite_tenv_field g (subst_instance_valuation [] v) target fields values E q na i a field value.
 apply (transpS (P i) same).
 refine (ih (#|fields| - S q) (vass na Sort.type0 (tInd (mkInd target i) [] [])) []
   (mkInd target i) [] [] sProp _ eq_refl eq_refl eq_refl ∅ empty_in_oneS _).
 - cbn [nested_declaration_constructor cstr_args]. rw finite_constructor_fields. exact lookup.
 - exact (transpS (fun a => members i a) (sym same) (each q na i a field value)).
Qed.
Theorem finite_completed_induction (P : nat -> ZFSet -> SProp) :
 (forall j x, finite_algebra families P j x -> P j x) ->
 forall j x, x ∈ finite_completed j -> P j x.
Proof.
 intro closed. assert (step : rec_step g target md [] v (fun j _ x => P j x)).
 { intros j idecl k cd pv iv values found ctor count params fit ih.
   destruct pv; [|discriminate count].
   unfold md,finite_target,nested_declaration_block in found. cbn [ind_bodies] in found.
   rw length_map app_nil_r nth_error_mapi nth_error_map in found.
   destruct (nth_error families j) as [b|] eqn:family; [|discriminate found].
   inversion found; subst idecl.
   cbn [nested_declaration_body finite_family_view nbv_constructors ind_ctors] in ctor.
   rw !nth_error_map in ctor.
   destruct (nth_error (ff_constructors b) k) as [[name fields]|] eqn:constructor; [|discriminate ctor].
   inversion ctor; subst cd.
   destruct (fstS (finite_constructor_fits j b k name fields values iv constructor) fit) as [values_fit indices].
   apply closed. unfold finite_algebra. rw family. exists k. rw constructor. exists values. split; [|reflexivity].
   apply (finite_constructor_ih j name fields values (penv g (subst_instance_valuation [] v) md []) P values_fit).
   unfold ctel in ih. cbn [nested_declaration_constructor cstr_args] in ih.
   rw finite_constructor_fields List.rev_involutive in ih. exact ih. }
 intros j x member.
 destruct (em_rec Σ modeled target md [] v (fun j _ x => P j x) declared eq_refl step j [] x member) as [result].
 exact result.
Qed.
Theorem finite_completed_induction_strong (P : nat -> ZFSet -> SProp) :
 (forall j x, finite_algebra families (fun i a => members i a ∧ P i a) j x -> P j x) ->
 forall j x, members j x -> P j x.
Proof.
 intro step. assert (closed : forall j x,
   finite_algebra families (fun i a => members i a ∧ P i a) j x -> members j x ∧ P j x).
 { intros j x fields. split; [|exact (step j x fields)]. apply finite_completed_closed.
   refine (finite_algebra_mono families _ members _ j x fields). intros i a member. exact (fstS member). }
 intros j x member. exact (sndS (finite_completed_induction _ closed j x member)).
Qed.
Definition finite_predicate_operator (P : nested_pred (nat * ZFSet)) : nested_pred (nat * ZFSet) :=
 fun jx => finite_algebra families (fun j x => P (j,x)) jx.1 jx.2.
Lemma finite_predicate_operator_mono : nested_mono finite_predicate_operator.
Proof. intros P Q grow [j x]. apply finite_algebra_mono. intros i a. exact (grow (i,a)). Qed.
Theorem finite_completed_fixed_point j x :
 x ∈ finite_completed j ↔ nested_lfp finite_predicate_operator (j,x).
Proof.
 split.
 - intro member. apply (finite_completed_induction (fun j x => nested_lfp finite_predicate_operator (j,x))); [|exact member].
   intros i a step. exact (nested_lfp_closed _ finite_predicate_operator_mono (i,a) step).
 - intro member. apply (member (fun jx => members jx.1 jx.2)). intros [i a]. exact (finite_completed_closed i a).
Qed.
Theorem finite_completed_equation j x :
 x ∈ finite_completed j ↔ finite_algebra families members j x.
Proof.
 split; [|apply finite_completed_closed]. intro member.
 have least := fstS (finite_completed_fixed_point j x) member.
 have unfolded := nested_lfp_unfold _ finite_predicate_operator_mono (j,x) least.
 refine (finite_algebra_mono families _ members _ j x unfolded).
 intros i a value. exact (sndS (finite_completed_fixed_point i a) value).
Qed.
Lemma finite_completed_missing j x : nth_error families j = None -> x ∈ finite_completed j -> FalseS.
Proof.
 intros absent member. have step := fstS (finite_completed_equation j x) member.
 unfold finite_algebra in step. now rw absent in step.
Qed.
Lemma finite_completed_empty j b x : nth_error families j = Some b -> b.(ff_constructors) = [] ->
 x ∈ finite_completed j -> FalseS.
Proof.
 intros found empty member. have step := fstS (finite_completed_equation j x) member.
 unfold finite_algebra in step. rw found in step. destruct step as [k constructor].
 now rw empty nth_error_nil in constructor.
Qed.
(** Freeze the unselected families at their completed interpretations. The
    selected copies still form a least fixed point, even when the original
    and copied families are mutually recursive. *)
Definition finite_selected_operator (selected : nat -> bool)
 (P : nested_pred (nat * ZFSet)) : nested_pred (nat * ZFSet) := fun jx =>
 if selected jx.1 then finite_algebra families
   (fun j a => if selected j then P (j,a) else members j a) jx.1 jx.2 else FalseS.
Lemma finite_selected_mono selected : nested_mono (finite_selected_operator selected).
Proof.
 intros P Q grow [j x]. unfold finite_selected_operator; cbn.
 destruct (selected j); [|intro impossible; destruct impossible].
 apply finite_algebra_mono. intros i a. destruct (selected i); [exact (grow (i,a))|exact (fun h => h)].
Qed.
Lemma finite_selected_included selected j x :
 nested_lfp (finite_selected_operator selected) (j,x) -> members j x.
Proof.
 intro member. apply (member (fun jx => members jx.1 jx.2)).
 intros [i a]. unfold finite_selected_operator; cbn.
 destruct (selected i); [|intro impossible; destruct impossible].
 intro step. apply finite_completed_closed.
 refine (finite_algebra_mono families _ members _ i a step).
 intros k y. destruct (selected k); exact (fun h => h).
Qed.
Theorem finite_completed_selected selected j x : selected j = true ->
 x ∈ finite_completed j ↔ nested_lfp (finite_selected_operator selected) (j,x).
Proof.
 intro chosen. split; [|exact (finite_selected_included selected j x)].
 pose (mixed := fun i a => if selected i then nested_lfp (finite_selected_operator selected) (i,a) else members i a).
 assert (mixed_closed : forall i a, finite_algebra families mixed i a -> mixed i a).
 { intros i a step. unfold mixed. destruct (selected i) eqn:pick.
   - apply (nested_lfp_closed _ (finite_selected_mono selected) (i,a)).
     unfold finite_selected_operator; cbn. rw pick. exact step.
   - apply finite_completed_closed. refine (finite_algebra_mono families mixed members _ i a step).
     intros k y. unfold mixed. destruct (selected k); [apply finite_selected_included|exact (fun h => h)]. }
 intro member. have result := finite_completed_induction mixed mixed_closed j x member.
 unfold mixed in result. now rw chosen in result.
Qed.
End Completed.


End ModelNestedFiniteAlgebra.
