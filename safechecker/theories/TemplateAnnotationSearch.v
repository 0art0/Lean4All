(* Distributed under the terms of the MIT license. *)
(** * Executable Template annotation recovery and checked PCUIC metadata *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UniversesDec uGraph.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICConversionBoundary
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICWfUniverses PCUICCtxInst
  PCUICSubstitution PCUICSubslet PCUICEquality PCUICCases PCUICAnnotatedProjection PCUICGlobalEnv.
From MetaRocq.PCUIC Require Import PCUICCaseInstantiation PCUICLiftSubst.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp PCUICContextConversionTyp PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalInjectivity PCUICNormalCertificate PCUICComputationalNormalComparison.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion PCUICSafeConversionView
  TemplateBidirectional TemplateCaseTyping TemplateRecursiveTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Branch on the boolean, keeping opaque reflection proofs in certificates. *)
Definition decide_reflected {P : Prop} {b : bool} (spec : reflect P b) : {P} + {~ P}.
Proof.
  destruct b.
  - left. exact (elimT spec eq_refl).
  - right. intro h. pose proof (introT spec h) as contra. discriminate contra.
Defined.

(** Continue after a successful boolean test, passing its verification only
    to the certificate-producing continuation. *)
Definition when_verified {X : Type} (test : bool) (next : test = true -> option X) : option X.
Proof. destruct test; [exact (next eq_refl)|exact None]. Defined.

(** Read optional data before using its lookup certificate. *)
Definition from_some {X Y : Type} (reading : option X)
    (next : forall value, reading = Some value -> option Y) : option Y.
Proof. destruct reading as [value|]; [exact (next value eq_refl)|exact None]. Defined.

(** This function reads the type determined by the node's annotations. It does
    not validate an arbitrary annotated term. Its correctness lemma requires
    typing, and returns typing at the computed principal type. *)
Definition principal_type (Σ : global_env_ext) (Γ : context) (t : term) : option term :=
  match t with
  | tRel n => option_map (fun d => lift0 (S n) d.(decl_type)) (nth_error Γ n)
  | tSort s => Some (tSort (Sort.super s))
  | tProd _ sA sB _ _ => Some (tSort (Sort.sort_of_product sA sB))
  | tLambda na sA sB A B _ => Some (tProd na sA sB A B)
  | tLetIn _ _ b _ _ B => Some (subst0 [b] B)
  | tApp _ _ _ _ B _ a => Some (subst0 [a] B)
  | tConst c u => option_map (fun d => d.(cst_type)@[u]) (lookup_constant Σ c)
  | tInd ind u _ => option_map (fun mi => tSort mi.2.(ind_sort)@[u]) (lookup_inductive Σ ind)
  | tConstruct ind k u args => option_map (fun mic =>
      cstr_node_type ind mic.1.1 mic.2 u args) (lookup_constructor Σ ind k)
  | tProj p u args _ c => option_map (fun micp =>
      subst0 (c :: List.rev args) micp.2.(proj_type)@[u]) (lookup_projection Σ p)
  | tCase ci p c _ => option_map (fun mi =>
      case_type (case_predicate_context ci.(ci_ind) mi.1 mi.2 p) p p.(pindices) c)
      (lookup_inductive Σ ci.(ci_ind))
  | tFix ds n | tCoFix ds n => option_map dtype (nth_error ds n)
  | _ => None
  end.

Section Principal.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma principal_type_complete {Γ t A} (ht : typing Σ Γ t A) :
  { T : term & (principal_type Σ Γ t = Some T) * typing Σ Γ t T }.
Proof.
  induction ht; cbn [principal_type].
  - eexists. split; [now rw e|]. now eapply type_Rel.
  - eexists. split; [reflexivity|]. now apply type_Sort.
  - eexists. split; [reflexivity|]. now apply type_Prod.
  - eexists. split; [reflexivity|]. now apply type_Lambda.
  - eexists. split; [reflexivity|]. now eapply type_LetIn.
  - eexists. split; [reflexivity|]. now eapply type_App.
  - pose proof (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d) as hd.
    apply declared_constant_lookup_gen in hd. change (lookup_constant Σ cst = Some decl) in hd. eexists. split; [now rw hd|].
    now eapply type_Const.
  - pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d) as hd.
    apply declared_inductive_lookup_gen in hd. change (lookup_inductive Σ ind = Some (mdecl, idecl)) in hd. eexists. split; [now rw hd|].
    now eapply type_Ind.
  - pose proof (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d) as hd.
    apply declared_constructor_lookup_gen in hd. change (lookup_constructor Σ ind i = Some (mdecl, idecl, cdecl)) in hd. eexists. split; [now rw hd|].
    now eapply type_Construct.
  - pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d) as hd.
    apply declared_inductive_lookup_gen in hd. change (lookup_inductive Σ ci.(ci_ind) = Some (mdecl, idecl)) in hd.
    destruct c0. subst indices. eexists. split; [now rw hd|].
    eapply type_Case; try eassumption. now constructor.
  - pose proof (declared_projection_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d) as hd.
    apply declared_projection_lookup_gen in hd. change (lookup_projection Σ p = Some (mdecl, idecl, cdecl, pdecl)) in hd. eexists. split; [now rw hd|].
    now eapply type_Proj.
  - eexists. split; [now rw e|]. now eapply type_Fix.
  - eexists. split; [now rw e|]. now eapply type_CoFix.
  - exact (IHht1 wfΣ).
Qed.

Definition principal_type_typing {Γ t A T} (ht : typing Σ Γ t A)
    (computed : principal_type Σ Γ t = Some T) : typing Σ Γ t T.
Proof.
  destruct (principal_type_complete ht) as [T' [eq ht']].
  rw computed in eq. inversion eq; subst. exact ht'.
Defined.
End Principal.

Section HeadReduction.
Context {cf : checker_flags} {Σ : global_env_ext}.

Fixpoint reduce_head (fuel : nat) (Γ : context) (t : term) :
  { u : term & whred Σ Γ t u } :=
  match fuel with
  | 0 => existT _ t (dn_red_refl Σ Γ t)
  | S fuel =>
    match shallow_head_step Γ t with
    | None => existT _ t (dn_red_refl Σ Γ t)
    | Some (existT u step) =>
      match reduce_head fuel Γ u with
      | existT v steps => existT _ v (dn_red_step Σ Γ t u v step.(shallow_derivation) steps)
      end
    end
  end.
End HeadReduction.

Section HeadCertification.
Context {cf : checker_flags} {Σ : global_env_ext}.

Definition normal_head {Γ t n A nA s}
    (h : normal_derivation Σ (nj_normal Γ t n A nA s))
    (nonproof : Sort.is_sprop s = false) : { u : term & whred Σ Γ t u * whnf Σ Γ u }.
Proof.
  depelim h.
  - match goal with hr : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => depelim hr end.
    eexists. split; eassumption.
  - discriminate nonproof.
Defined.

Lemma super_is_not_sprop s : Sort.is_sprop (Sort.super s) = false.
Proof. destruct s; reflexivity. Qed.

Context (wfΣ : wf Σ) (normalize : normalization_function (Σ := Σ)).

(** Shallow exposure avoids deep normalization when a type head is already
    visible. The supplied certified normalizer handles the remaining reductions,
    including case, fixpoint and cofixpoint reductions. *)
Definition normalize_assigned_head {Γ t A} (ht : typing Σ Γ t A) :
    { u : term & whred Σ Γ A u }.
Proof.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [s hA].
  assert (hSort : typing Σ Γ (tSort s) (tSort (Sort.super s))).
  { apply type_Sort; [exact (typing_wf_local ht)|exact (typing_wf_sort wfΣ hA)]. }
  destruct (normal_head (normalization_derivation (normalize Γ A (tSort s) (Sort.super s) hA hSort))
    (super_is_not_sprop s)) as [v [steps head]].
  exact (existT _ v steps).
Defined.

Definition certified_type_head (fuel : nat) {Γ t A} (ht : typing Σ Γ t A) :
    { u : term & whred Σ Γ A u }.
Proof.
  destruct (reduce_head (Σ := Σ) fuel Γ A) as [u red].
  exact (match u as u0 return whred Σ Γ A u0 -> { v : term & whred Σ Γ A v } with
  | tSort _ | tProd _ _ _ _ _ | tInd _ _ _ => fun red => existT _ _ red
  | _ => fun _ => normalize_assigned_head ht
  end red).
Defined.
End HeadCertification.

Section Exposure.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (normalize : normalization_function (Σ := Σ)).

Definition transport_reduced_type {Γ t A A'}
    (ht : typing Σ Γ t A) (red : whred Σ Γ A A') : typing Σ Γ t A'.
Proof.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [s hA].
  destruct (ComputationalComparison.comp_whred_comparison_sound wfΣ hInj red hA) as [hA' conv].
  eapply type_Cumul; eassumption.
Defined.

Definition computed_sort (head_fuel : nat) {Γ t A} (ht : typing Σ Γ t A) :
    option ({ s : sort & typing Σ Γ t (tSort s) }).
Proof.
  destruct (principal_type Σ Γ t) as [T|] eqn:computed; [|exact None].
  pose proof (hT := principal_type_typing wfΣ ht computed).
  destruct (certified_type_head wfΣ normalize head_fuel hT) as [u red].
  exact (match u as u0 return whred Σ Γ T u0 -> option ({ s : sort & typing Σ Γ t (tSort s) }) with
  | tSort s => fun red => Some (existT _ s (transport_reduced_type hT red))
  | _ => fun _ => None
  end red).
Defined.

(** A type reader supplies data separately from its correctness certificates.
    Head exposure works for any such reader, including [principal_type]. *)
Definition certified_reader_sort (head_fuel : nat) {Γ t} (reading : option term)
    (correct : forall T, reading = Some T -> typing Σ Γ t T) :
    option ({ s : sort & typing Σ Γ t (tSort s) }).
Proof.
  destruct reading as [T|]; [|exact None].
  pose proof (hT := correct T eq_refl).
  destruct (certified_type_head wfΣ normalize head_fuel hT) as [u red].
  exact (match u as u0 return whred Σ Γ T u0 -> option ({ s : sort & typing Σ Γ t (tSort s) }) with
  | tSort s => fun red => Some (existT _ s (transport_reduced_type hT red))
  | _ => fun _ => None end red).
Defined.

(** Read the assigned type's sort from its annotations. Typing boundaries are
    used only to justify that reading, never to choose the returned sort. *)
Definition computed_assigned_sort (head_fuel : nat) {Γ t A} (ht : typing Σ Γ t A) :
    option ({ s : sort & typing Σ Γ A (tSort s) }).
Proof.
  refine (certified_reader_sort head_fuel (principal_type Σ Γ A) _).
  intros T computed.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [s hA].
  exact (principal_type_typing wfΣ hA computed).
Defined.

Definition inferred_term (Γ : context) (raw : Ast.term) : Type :=
  { t : term & { A : term & typing Σ Γ t A * template_adaptation raw (trans t) } }.
Definition sorted_term (Γ : context) (raw : Ast.term) : Type :=
  { t : term & { s : sort & typing Σ Γ t (tSort s) * template_adaptation raw (trans t) } }.

Definition expose_sort (head_fuel : nat) {Γ raw} (inferred : inferred_term Γ raw) :
    option (sorted_term Γ raw).
Proof.
  destruct inferred as [t [A [ht readback]]].
  destruct (certified_type_head wfΣ normalize head_fuel ht) as [u red].
  exact (match u as u0 return whred Σ Γ A u0 -> option (sorted_term Γ raw) with
  | tSort s => fun red => Some (existT _ t (existT _ s (transport_reduced_type ht red, readback)))
  | _ => fun _ => None
  end red).
Defined.

Definition product_term (Γ : context) (raw : Ast.term) : Type :=
  { f : term & { na : aname & { sA : sort & { sB : sort & { A : term & { B : term &
    ((typing Σ Γ f (tProd na sA sB A B) *
      lift_typing typing Σ Γ (j_vass_s na A sA)) *
      typing Σ (Γ ,, vass na sA A) B (tSort sB)) * template_adaptation raw (trans f) } } } } } }.

Definition expose_product (head_fuel : nat) {Γ raw} (inferred : inferred_term Γ raw) :
    option (product_term Γ raw).
Proof.
  destruct inferred as [t [A [ht readback]]].
  destruct (certified_type_head wfΣ normalize head_fuel ht) as [u red].
  refine (match u as u0 return whred Σ Γ A u0 -> option (product_term Γ raw) with
  | tProd na sA sB D C => fun red => _
  | _ => fun _ => None
  end red).
  pose proof (hf := transport_reduced_type ht red).
  assert (hD : lift_typing typing Σ Γ (j_vass_s na D sA)).
  { destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [s hA].
    destruct (ComputationalComparison.comp_whred_comparison_sound wfΣ hInj red hA) as [hp conv].
    exact (annotated_prod_decl hp). }
  assert (hC : typing Σ (Γ ,, vass na sA D) C (tSort sB)).
  { destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [s hA].
    destruct (ComputationalComparison.comp_whred_comparison_sound wfΣ hInj red hA) as [hp conv].
    exact (recovered_product_codom hp). }
  exact (Some (existT _ t (existT _ na (existT _ sA (existT _ sB (existT _ D (existT _ C
    (((hf, hD), hC), readback)))))))).
Defined.
End Exposure.

Section Checking.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hApp : CertifiedNeutralAppComparison Σ)
  (normalize : normalization_function (Σ := Σ)) (conversion_budget head_fuel : nat).

Definition checked_term (Γ : context) (raw : Ast.term) (A : term) : Type :=
  { t : term & typing Σ Γ t A * template_adaptation raw (trans t) }.

Definition align_type_sort {Γ A s s'} (hA : typing Σ Γ A (tSort s))
    (hs' : wf_sort Σ s') (equal : normal_sort_eqb Σ s s' = true) :
    typing Σ Γ A (tSort s').
Proof.
  eapply type_Cumul; [exact hA| |].
  - apply type_Sort; [exact (typing_wf_local hA)|exact hs'].
  - apply cumul_Sort; [exact (typing_wf_local hA)|exact (typing_wf_sort wfΣ hA)|exact hs'|].
    now apply normal_sort_eqb_spec.
Defined.

(** Equality of the inferred and expected types succeeds without reduction or
    normalization. Otherwise sorts are exposed and the safe comparator checks
    conversion before constructing a type conversion. *)
Definition check_inferred {Γ raw A s} (expected : typing Σ Γ A (tSort s))
    (inferred : inferred_term (Σ := Σ) Γ raw) : option (checked_term Γ raw A).
Proof.
  destruct inferred as [t [I [ht readback]]].
  destruct (Classes.eq_dec I A) as [same|different].
  - assert (ha : typing Σ Γ t A) by now rw -same.
    exact (Some (existT _ t (ha, readback))).
  - destruct (computed_assigned_sort wfΣ hInj normalize head_fuel ht) as [[sI hI']|]; [|exact None].
    refine (when_verified (normal_sort_eqb Σ sI s) _). intro equal.
    pose proof (hIA := align_type_sort hI' (typing_wf_sort wfΣ expected) equal).
    destruct (isconv_term_view wfΣ hInj hNorm hApp conversion_budget normalize hIA expected)
      as [conv|error no]; [|exact None].
    refine (Some (existT _ t (_, readback))).
    eapply type_Cumul; eassumption.
Defined.
End Checking.

(** The universe graph decides implication of constraints. Proofs of the graph
    specification are confined to the two certificate fields. *)
Section ConstraintDecision.
Import UnivLoopChecking.UnivLoopChecking UnivConstraintType.ConstraintType Clauses.FLS.

Definition computational_constraints_dec ϕ cstrs :
    {valid_constraints ϕ cstrs} + {~ valid_constraints ϕ cstrs}.
Proof.
  set (levels := LevelSet.union (univ_constraints_levels ϕ) (univ_constraints_levels cstrs)).
  set (uctx := (LevelSet.remove Level.lzero levels, ϕ)).
  assert (hc : global_uctx_invariants uctx).
  { red. split.
    - intros hin. now apply LevelSet.remove_spec in hin.
    - red. cbn. subst levels.
      eapply (declared_univ_cstrs_levels_subset (univ_constraints_levels ϕ)).
      all: try solve [lsets | reflexivity].
      intros cl hin. apply declared_univ_cstr_levels_spec.
      intros l; rw univ_constraints_levels_spec. exists cl; split => //. }
  destruct (push_uctx init_model uctx) as [model|] eqn:pushed.
  - assert (spec : check_constraints_gen (checkb model) cstrs <-> valid_constraints ϕ cstrs).
    { assert (hm : model_of_uctx model uctx) by now apply push_uctx_init_model_sat.
      assert (hcs : global_uctx_invariants (uctx.1, cstrs)).
      { cbn. red. cbn. split.
        - lsets.
        - red. cbn. rw levelset_add_remove /levels levelset_add_union.
          eapply (declared_univ_cstrs_levels_subset (univ_constraints_levels cstrs)).
          all: try solve [lsets | reflexivity].
          apply declared_univ_cstrs_levels_spec. }
      exact (check_constraints_spec model uctx hc hm cstrs hcs). }
    destruct (check_constraints_gen (checkb model) cstrs) eqn:checked.
    + left. now apply spec.
    + right. intro valid. apply spec in valid. discriminate valid.
  - left. red. intros v sat.
    apply (push_uctx_init_model_unsat hc) in pushed.
    exfalso. apply pushed. now exists v.
Defined.

End ConstraintDecision.
Close Scope levels_scope.

Section Instances.
Context {cf : checker_flags} {Σ : global_env_ext}.
Definition instance_dec (univs : universes_decl) (u : Instance.t) :
    {consistent_instance_ext Σ univs u} + {~ consistent_instance_ext Σ univs u}.
Proof.
  unfold consistent_instance_ext, consistent_instance. destruct univs as [|[levels constraints]].
  - exact (Nat.eq_dec #|u| 0).
  - destruct (forallb (fun l => LevelSet.subset (Universe.levels l) (global_ext_levels Σ)) u) eqn:declared.
    + destruct (Nat.eq_dec #|u| #|levels|) as [length|length].
      * destruct (computational_constraints_dec (global_ext_constraints Σ)
          (subst_instance_cstrs u constraints)) as [valid|invalid].
        -- left. repeat split; assumption.
        -- right. intros [_ [_ valid]]. contradiction.
      * right. intros [_ [length' _]]. contradiction.
    + right. intros [declared' _]. discriminate declared'.
Defined.
End Instances.

Section Telescopes.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma reverse_subst_telescope σ Δ :
  List.rev (subst_telescope σ 0 Δ) = subst_context σ 0 (List.rev Δ).
Proof.
  pose proof (subst_telescope_subst_context σ 0 (List.rev Δ)) as e.
  rw List.rev_involutive in e. rw e List.rev_involutive. reflexivity.
Qed.

Definition telescope_head {Γ d Δ} (hw : wf_local Σ (Γ ,,, List.rev (d :: Δ))) :
    wf_local Σ (Γ ,, d).
Proof.
  cbn in hw. rw /app_context -app_assoc in hw.
  exact (All_local_env_app_inv hw).1.
Defined.

Definition telescope_argument_context {Γ Δ na A sd arg}
    (hw : wf_local Σ (Γ ,,, List.rev (vass na sd A :: Δ)))
    (ha : typing Σ Γ arg A) : wf_local Σ (Γ ,,, List.rev (subst_telescope [arg] 0 Δ)).
Proof.
  rw reverse_subst_telescope. eapply (substitution_wf_local (wfΣ := wfΣ) (Γ' := [vass na sd A])); [exact (subslet_ass_tip ha)|].
  cbn in hw. rw /app_context -app_assoc in hw. exact hw.
Defined.

Definition telescope_definition_context {Γ Δ na A sd b}
    (hw : wf_local Σ (Γ ,,, List.rev (vdef na sd b A :: Δ))) :
    wf_local Σ (Γ ,,, List.rev (subst_telescope [b] 0 Δ)).
Proof.
  pose proof (hb := unlift_TermTyp (All_local_env_tip (telescope_head hw)).2).
  rw reverse_subst_telescope. eapply (substitution_wf_local (wfΣ := wfΣ) (Γ' := [vdef na sd b A])); [exact (subslet_def_tip hb)|].
  cbn in hw. rw /app_context -app_assoc in hw. exact hw.
Defined.
End Telescopes.

Section ArgumentSearch.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hApp : CertifiedNeutralAppComparison Σ)
  (normalize : normalization_function (Σ := Σ)) (conversion_budget head_fuel : nat).
Context (infer : forall Γ, wf_local Σ Γ -> forall raw,
  option (inferred_term (Σ := Σ) Γ raw)).

Definition argument_result Γ raw Δ : Type :=
  { args : list term & ctx_inst (typing Σ) Γ args Δ * All2 template_adaptation raw (List.map trans args) }.

Fixpoint walk_arguments (fuel : nat) Γ (hwΓ : wf_local Σ Γ) Δ
    (hwΔ : wf_local Σ (Γ ,,, List.rev Δ)) raw {struct fuel} : option (argument_result Γ raw Δ).
Proof.
  destruct Δ as [|[na [b|] A sd] Δ].
  - destruct raw; [|exact None]. refine (Some (existT _ [] (_, _))); constructor.
  - destruct fuel as [|fuel]; [exact None|].
    destruct (walk_arguments fuel Γ hwΓ (subst_telescope [b] 0 Δ)
      (telescope_definition_context wfΣ hwΔ) raw) as [[args [typed readback]]|]; [|exact None].
    refine (Some (existT _ args (_, readback))). now constructor.
  - destruct fuel as [|fuel]; [exact None|]. destruct raw as [|arg raw]; [exact None|].
    destruct (infer Γ hwΓ arg) as [inferred|]; [|exact None].
    pose proof (hA := unlift_TypUniv (All_local_env_tip (telescope_head hwΔ)).2).
    destruct (check_inferred wfΣ hInj hNorm hApp normalize conversion_budget head_fuel hA inferred)
      as [[a [ha readback_a]]|]; [|exact None].
    destruct (walk_arguments fuel Γ hwΓ (subst_telescope [a] 0 Δ)
      (telescope_argument_context wfΣ hwΔ ha) raw) as [[args [typed readback]]|]; [|exact None].
    refine (Some (existT _ (a :: args) (_, _))).
    + now constructor.
    + now constructor.
Defined.
End ArgumentSearch.

Section ApplicationSearch.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hApp : CertifiedNeutralAppComparison Σ)
  (normalize : normalization_function (Σ := Σ)) (conversion_budget head_fuel : nat).
Context (infer : forall Γ, wf_local Σ Γ -> forall raw,
  option (inferred_term (Σ := Σ) Γ raw)).

Fixpoint apply_arguments Γ (hwΓ : wf_local Σ Γ) rawf
    (head : inferred_term (Σ := Σ) Γ rawf) rawargs {struct rawargs} :
    option (inferred_term (Σ := Σ) Γ (Ast.mkApps rawf rawargs)).
Proof.
  destruct rawargs as [|arg rawargs].
  - exact (Some head).
  - destruct (expose_product wfΣ hInj normalize head_fuel head)
      as [[f [na [sA [sB [A [B [[[hf hA] hB] read_f]]]]]]]|]; [|exact None].
    destruct (infer Γ hwΓ arg) as [inferred|]; [|exact None].
    destruct (check_inferred wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      (unlift_TypUniv hA) inferred) as [[a [ha read_a]]|]; [|exact None].
    assert (ht : typing Σ Γ (tApp na sA sB A B f a) (subst0 [a] B)).
    { eapply type_App; eassumption. }
    assert (read_app : template_adaptation (Ast.mkApps rawf [arg])
      (trans (tApp na sA sB A B f a))).
    { apply adapt_apps; [exact read_f|]. constructor; [exact read_a|constructor]. }
    destruct (apply_arguments Γ hwΓ (Ast.mkApps rawf [arg])
      (existT _ _ (existT _ _ (ht, read_app))) rawargs) as [[t [T [ht' readback]]]|]; [|exact None].
    refine (Some (existT _ t (existT _ T (ht', _)))).
    rw AstUtils.mkApps_app in readback. exact readback.
Defined.
End ApplicationSearch.

Section GlobalHeadSearch.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hApp : CertifiedNeutralAppComparison Σ)
  (normalize : normalization_function (Σ := Σ)) (conversion_budget head_fuel : nat).
Context (infer : forall Γ, wf_local Σ Γ -> forall raw,
  option (inferred_term (Σ := Σ) Γ raw)).

Definition infer_inductive_head Γ (hwΓ : wf_local Σ Γ) ind inst :
    option (inferred_term (Σ := Σ) Γ (Ast.tInd ind inst)).
Proof.
  refine (from_some (lookup_inductive Σ ind) _). intros [md id] lookup.
  assert (hd : declared_inductive Σ ind md id).
  { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
  destruct (instance_dec (Σ := Σ) md.(ind_universes) inst) as [hu|invalid]; [|exact None].
  pose (Δ := ind_telescope md id inst).
  pose (args := to_extended_list Δ).
  pose proof (hwΔ := (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ hd hu).1).
  pose proof (hs := (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ hd hu).2).
  assert (hwΔ' : wf_local Σ ((Γ ,,, Δ) ,,, List.rev (List.rev Δ))).
  { rw List.rev_involutive. exact (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΔ hd hu).1. }
  destruct (walk_arguments wfΣ hInj hNorm hApp normalize conversion_budget head_fuel infer
    #|Δ| (Γ ,,, Δ) hwΔ (List.rev Δ) hwΔ' (List.map trans args))
    as [[args' [typed readback]]|]; [|exact None].
  destruct (Classes.eq_dec args' args) as [same|different]; [|exact None].
  assert (typedArgs : ctx_inst (typing Σ) (Γ ,,, Δ) args (List.rev Δ)) by now rw -same.
  pose (T := tSort id.(ind_sort)@[inst]).
  assert (hbody : typing Σ (Γ ,,, Δ) (tInd ind inst args) T).
  { eapply type_Ind; [exact hwΔ|exact hd|exact hu|exact typedArgs]. }
  assert (hT : typing Σ (Γ ,,, Δ) T (tSort (Sort.super id.(ind_sort)@[inst]))).
  { now apply type_Sort. }
  refine (Some (existT _ (it_mkLambda_or_LetIn Δ T (Sort.super id.(ind_sort)@[inst]) (tInd ind inst args))
    (existT _ (it_type_of_lambda_or_LetIn Δ (T, Sort.super id.(ind_sort)@[inst])).1 (_, _)))).
  - exact (type_annotated_lambda (wfΣ := wfΣ) hbody hT).1.
  - apply adapt_ind_eta.
Defined.

Definition infer_constructor_head Γ (hwΓ : wf_local Σ Γ) ind k inst :
    option (inferred_term (Σ := Σ) Γ (Ast.tConstruct ind k inst)).
Proof.
  refine (from_some (lookup_constructor Σ ind k) _). intros [[md id] cd] lookup.
  assert (hd : declared_constructor Σ (ind, k) md id cd).
  { apply declared_constructor_from_gen. now apply lookup_constructor_declared_gen. }
  destruct (instance_dec (Σ := Σ) md.(ind_universes) inst) as [hu|invalid]; [|exact None].
  pose (Δ := cstr_telescope ind md cd inst).
  pose (args := to_extended_list Δ).
  pose proof (hwΔ := conv_boundary_cstr_telescope (wfΣ := wfΣ) hwΓ hd hu).
  assert (hwΔ' : wf_local Σ ((Γ ,,, Δ) ,,, List.rev (List.rev Δ))).
  { rw List.rev_involutive. exact (conv_boundary_cstr_telescope (wfΣ := wfΣ) hwΔ hd hu). }
  destruct (walk_arguments wfΣ hInj hNorm hApp normalize conversion_budget head_fuel infer
    #|Δ| (Γ ,,, Δ) hwΔ (List.rev Δ) hwΔ' (List.map trans args))
    as [[args' [typed readback]]|]; [|exact None].
  destruct (Classes.eq_dec args' args) as [same|different]; [|exact None].
  assert (typedArgs : ctx_inst (typing Σ) (Γ ,,, Δ) args (List.rev Δ)) by now rw -same.
  pose (T := cstr_node_type ind md cd inst args).
  assert (hbody : typing Σ (Γ ,,, Δ) (tConstruct ind k inst args) T).
  { eapply type_Construct; [exact hwΔ|exact hd|exact hu|exact typedArgs]. }
  pose proof (hT := conv_boundary_cstr_type_sorting (wfΣ := wfΣ) hwΔ hd hu typedArgs).
  refine (Some (existT _ (it_mkLambda_or_LetIn Δ T id.(ind_sort)@[inst] (tConstruct ind k inst args))
    (existT _ (it_type_of_lambda_or_LetIn Δ (T, id.(ind_sort)@[inst])).1 (_, _)))).
  - exact (type_annotated_lambda (wfΣ := wfΣ) hbody hT).1.
  - apply adapt_construct_eta.
Defined.
Definition infer_saturated_application Γ (hwΓ : wf_local Σ Γ) rawf rawargs :
    option (inferred_term (Σ := Σ) Γ (Ast.mkApps rawf rawargs)).
Proof.
  refine (match rawf as raw0 return option (inferred_term (Σ := Σ) Γ (Ast.mkApps raw0 rawargs)) with
  | Ast.tInd ind inst => _
  | Ast.tConstruct ind k inst => _
  | _ => None end).
  - refine (from_some (lookup_inductive Σ ind) _). intros [md id] lookup.
    assert (hd : declared_inductive Σ ind md id).
    { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
    destruct (instance_dec (Σ := Σ) md.(ind_universes) inst) as [hu|invalid]; [|exact None].
    pose (Δ := ind_telescope md id inst).
    assert (hwΔ : wf_local Σ (Γ ,,, List.rev (List.rev Δ))).
    { rw List.rev_involutive. exact (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ hd hu).1. }
    destruct (walk_arguments wfΣ hInj hNorm hApp normalize conversion_budget head_fuel infer
      #|Δ| Γ hwΓ (List.rev Δ) hwΔ rawargs) as [[args [typed readargs]]|]; [|exact None].
    refine (Some (existT _ (tInd ind inst args) (existT _ (tSort id.(ind_sort)@[inst]) (_, _)))).
    + now eapply type_Ind.
    + apply adapt_apps; [apply adapt_refl|exact readargs].
  - refine (from_some (lookup_constructor Σ ind k) _). intros [[md id] cd] lookup.
    assert (hd : declared_constructor Σ (ind, k) md id cd).
    { apply declared_constructor_from_gen. now apply lookup_constructor_declared_gen. }
    destruct (instance_dec (Σ := Σ) md.(ind_universes) inst) as [hu|invalid]; [|exact None].
    pose (Δ := cstr_telescope ind md cd inst).
    assert (hwΔ : wf_local Σ (Γ ,,, List.rev (List.rev Δ))).
    { rw List.rev_involutive. exact (conv_boundary_cstr_telescope (wfΣ := wfΣ) hwΓ hd hu). }
    destruct (walk_arguments wfΣ hInj hNorm hApp normalize conversion_budget head_fuel infer
      #|Δ| Γ hwΓ (List.rev Δ) hwΔ rawargs) as [[args [typed readargs]]|]; [|exact None].
    refine (Some (existT _ (tConstruct ind k inst args)
      (existT _ (cstr_node_type ind md cd inst args) (_, _)))).
    + now eapply type_Construct.
    + apply adapt_apps; [apply adapt_refl|exact readargs].
Defined.

Definition infer_application Γ (hwΓ : wf_local Σ Γ) rawf rawargs :
    option (inferred_term (Σ := Σ) Γ (Ast.tApp rawf rawargs)).
Proof.
  refine (when_verified (negb (Ast.isApp rawf)) _). intro canonical.
  apply negb_true_iff in canonical.
  destruct rawargs as [|arg rawargs]; [exact None|].
  assert (same : Ast.mkApps rawf (arg :: rawargs) = Ast.tApp rawf (arg :: rawargs)).
  { unfold Ast.mkApps. destruct rawf; cbn in canonical; try discriminate; reflexivity. }
  destruct (infer_saturated_application Γ hwΓ rawf (arg :: rawargs))
    as [[t [A [ht readback]]]|].
  - refine (Some (existT _ t (existT _ A (ht, _)))). now rw -same.
  - destruct (infer Γ hwΓ rawf) as [head|]; [|exact None].
    destruct (apply_arguments wfΣ hInj hNorm hApp normalize conversion_budget head_fuel infer
      Γ hwΓ rawf head (arg :: rawargs)) as [[t [A [ht readback]]]|]; [|exact None].
    refine (Some (existT _ t (existT _ A (ht, _)))). now rw -same.
Defined.
End GlobalHeadSearch.

Section MetadataChecking.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hApp : CertifiedNeutralAppComparison Σ)
  (normalize : normalization_function (Σ := Σ)) (conversion_budget head_fuel : nat).

Definition metadata_result Γ t := { A : term & typing Σ Γ t A }.
Definition metadata_sorted Γ t := { s : sort & typing Σ Γ t (tSort s) }.

Definition check_metadata_inferred {Γ t A s} (expected : typing Σ Γ A (tSort s))
    (inferred : metadata_result Γ t) : option (typing Σ Γ t A).
Proof.
  destruct inferred as [I ht].
  destruct (check_inferred wfΣ hInj hNorm hApp normalize conversion_budget head_fuel expected
    (existT _ t (existT _ I (ht, adapt_refl _)))) as [[t' [ht' readback]]|]; [|exact None].
  destruct (Classes.eq_dec t' t) as [same|different]; [|exact None].
  refine (Some _). now rw -same.
Defined.

Context (validate : forall Γ, wf_local Σ Γ -> forall t, option (metadata_result Γ t)).

Definition sort_metadata Γ (hw : wf_local Σ Γ) t : option (metadata_sorted Γ t).
Proof.
  destruct (validate Γ hw t) as [[A ht]|]; [|exact None].
  destruct (certified_type_head wfΣ normalize head_fuel ht) as [u red].
  exact (match u as u0 return whred Σ Γ A u0 -> option (metadata_sorted Γ t) with
  | tSort s => fun red => Some (existT _ s (transport_reduced_type wfΣ hInj ht red))
  | _ => fun _ => None
  end red).
Defined.

Definition sort_metadata_at Γ (hw : wf_local Σ Γ) t s : option (typing Σ Γ t (tSort s)).
Proof.
  destruct (sort_metadata Γ hw t) as [[s' ht]|]; [|exact None].
  destruct (Classes.eq_dec s' s) as [same|different].
  - refine (Some _). now rw -same.
  - destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [valid|invalid]; [|exact None].
    refine (when_verified (normal_sort_eqb Σ s' s) _). intro equal.
    exact (Some (align_type_sort wfΣ ht valid equal)).
Defined.

Definition check_metadata Γ (hw : wf_local Σ Γ) t A : option (typing Σ Γ t A).
Proof.
  destruct (sort_metadata Γ hw A) as [[s hA]|]; [|exact None].
  destruct (validate Γ hw t) as [inferred|]; [|exact None].
  exact (check_metadata_inferred hA inferred).
Defined.

Fixpoint validate_context Γ (hw : wf_local Σ Γ) Δ {struct Δ} : option (wf_local Σ (Γ ,,, Δ)).
Proof.
  destruct Δ as [|[na [b|] A sd] Δ].
  - exact (Some hw).
  - destruct (validate_context Γ hw Δ) as [hwΔ|]; [|exact None].
    destruct (sort_metadata_at (Γ ,,, Δ) hwΔ A sd) as [hA|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sd) na.(binder_relevance)) as [rel|invalid]; [|exact None].
    destruct (validate (Γ ,,, Δ) hwΔ b) as [inferred|]; [|exact None].
    destruct (check_metadata_inferred hA inferred) as [hb|]; [|exact None].
    refine (Some _). change (wf_local Σ ((Γ ,,, Δ) ,, vdef na sd b A)).
    constructor; [exact hwΔ|exact (recovered_definition hA rel hb)].
  - destruct (validate_context Γ hw Δ) as [hwΔ|]; [|exact None].
    destruct (sort_metadata_at (Γ ,,, Δ) hwΔ A sd) as [hA|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sd) na.(binder_relevance)) as [rel|invalid]; [|exact None].
    refine (Some _). change (wf_local Σ ((Γ ,,, Δ) ,, vass na sd A)).
    constructor; [exact hwΔ|exact (recovered_assumption hA rel)].
Defined.

Fixpoint validate_arguments (fuel : nat) Γ (hwΓ : wf_local Σ Γ) Δ
    (hwΔ : wf_local Σ (Γ ,,, List.rev Δ)) args {struct fuel} : option (ctx_inst (typing Σ) Γ args Δ).
Proof.
  destruct Δ as [|[na [b|] A sd] Δ].
  - destruct args; [exact (Some (ctx_inst_nil _ _))|exact None].
  - destruct fuel as [|fuel]; [exact None|].
    destruct (validate_arguments fuel Γ hwΓ (subst_telescope [b] 0 Δ)
      (telescope_definition_context wfΣ hwΔ) args) as [tail|]; [|exact None].
    refine (Some _). now constructor.
  - destruct fuel as [|fuel]; [exact None|]. destruct args as [|arg args]; [exact None|].
    destruct (validate Γ hwΓ arg) as [inferred|]; [|exact None].
    pose proof (hA := unlift_TypUniv (All_local_env_tip (telescope_head hwΔ)).2).
    destruct (check_metadata_inferred hA inferred) as [ha|]; [|exact None].
    destruct (validate_arguments fuel Γ hwΓ (subst_telescope [arg] 0 Δ)
      (telescope_argument_context wfΣ hwΔ ha) args) as [tail|]; [|exact None].
    refine (Some _). now constructor.
Defined.
End MetadataChecking.

(** Retain the typings already supplied by a dependent argument walk. *)
Definition argument_certificates {cf : checker_flags} {Σ Γ args Δ}
    (typed : ctx_inst (typing Σ) Γ args Δ) :
    All (metadata_result (Σ := Σ) Γ) args.
Proof.
  induction typed.
  - constructor.
  - constructor; [now eexists|exact IHtyped].
  - exact IHtyped.
Defined.

Lemma typed_inductive_arguments {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ind u args T md id}
    (declared : declared_inductive Σ ind md id) (typed : typing Σ Γ (tInd ind u args) T) :
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u)).
Proof.
  depind typed.
  - assert (same : mdecl = md /\ idecl = id).
    { pose proof declared as left. pose proof d as right.
      unshelve eapply declared_inductive_to_gen in left; tea.
      unshelve eapply declared_inductive_to_gen in right; tea.
      exact (declared_inductive_inj left right). }
    destruct same as [-> ->]. assumption.
  - eauto.
Qed.

Section KnownArguments.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat).

Definition split_argument_certificates Γ arg args
    (certificates : All (metadata_result (Σ := Σ) Γ) (arg :: args)) :
    metadata_result (Σ := Σ) Γ arg * All (metadata_result (Σ := Σ) Γ) args :=
  match certificates in All _ terms return
    match terms with
    | [] => unit
    | head :: tail => metadata_result (Σ := Σ) Γ head * All (metadata_result (Σ := Σ) Γ) tail
    end
  with
  | All_nil => tt
  | All_cons _ _ head tail => (head, tail)
  end.

(** Check existing argument certificates against another telescope. In
    particular, exposed scrutinee indices are never recursively revalidated. *)
Fixpoint check_argument_certificates (fuel : nat) Γ (hwΓ : wf_local Σ Γ) Δ
    (hwΔ : wf_local Σ (Γ ,,, List.rev Δ)) args
    (certificates : All (metadata_result (Σ := Σ) Γ) args) {struct fuel} :
    option (ctx_inst (typing Σ) Γ args Δ).
Proof.
  destruct Δ as [|[na [b|] A sd] Δ].
  - destruct args; [exact (Some (ctx_inst_nil _ _))|exact None].
  - destruct fuel as [|fuel]; [exact None|].
    destruct (check_argument_certificates fuel Γ hwΓ (subst_telescope [b] 0 Δ)
      (telescope_definition_context wfΣ hwΔ) args certificates) as [tail|]; [|exact None].
    refine (Some _). now constructor.
  - destruct fuel as [|fuel]; [exact None|]. destruct args as [|arg args]; [exact None|].
    destruct (split_argument_certificates Γ arg args certificates) as [inferred rest].
    pose proof (hA := unlift_TypUniv (All_local_env_tip (telescope_head hwΔ)).2).
    destruct (check_metadata_inferred wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      hA inferred) as [ha|]; [|exact None].
    destruct (check_argument_certificates fuel Γ hwΓ (subst_telescope [arg] 0 Δ)
      (telescope_argument_context wfΣ hwΔ ha) args rest) as [tail|]; [|exact None].
    refine (Some _). now constructor.
Defined.
End KnownArguments.

(** Canonical variables are certified by lookup, without examining the types
    stored in their declarations. *)
Fixpoint variable_certificates {cf : checker_flags} {Σ : global_env_ext}
    Γ (hwΓ : wf_local Σ Γ) args : option (All (metadata_result (Σ := Σ) Γ) args).
Proof.
  destruct args as [|arg args]; [exact (Some All_nil)|].
  refine (match arg as a return option (All (metadata_result (Σ := Σ) Γ) (a :: args)) with
    | tRel n => _ | _ => None end).
  refine (from_some (nth_error Γ n) _). intros d lookup.
  destruct (@variable_certificates cf Σ Γ hwΓ args) as [tail|]; [|exact None].
  refine (Some _). constructor; [|exact tail].
  exists (lift0 (S n) d.(decl_type)). now eapply type_Rel.
Defined.

Definition lift_argument_certificates {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ args} Δ (hwΔ : wf_local Σ (Γ ,,, Δ))
    (certificates : All (metadata_result (Σ := Σ) Γ) args) :
    All (metadata_result (Σ := Σ) (Γ ,,, Δ)) (map (lift0 #|Δ|) args).
Proof.
  induction certificates as [|arg args [A typed] tail ih]; cbn.
  - constructor.
  - constructor; [|exact ih].
    exists (lift0 #|Δ| A). exact (weakening Σ Γ Δ arg A wfΣ hwΔ typed).
Defined.

Section PredicateCertificates.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat).

Definition certify_predicate_context Γ (hwΓ : wf_local Σ Γ) ind md id u params cache
    (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : ctx_inst (typing Σ) Γ params (List.rev (subst_instance u md.(ind_params))))
    (cached : eq_context_upto_names cache (ind_predicate_context ind md id)) :
    option (wf_local Σ (Γ ,,, case_predicate_context_gen ind md id params u (forget_types cache))).
Proof.
  pose (indices := expand_lets_ctx md.(ind_params) id.(ind_indices)).
  pose (Δ := inst_case_context params u indices).
  pose (hwΔ := recovered_index_context_wf wfΣ hwΓ declared instance parameters).
  destruct (variable_certificates (Γ ,,, Δ) hwΔ (to_extended_list indices))
    as [variables|]; [|exact None].
  pose (lifted := lift_argument_certificates wfΣ Δ hwΔ (argument_certificates parameters)).
  pose (certificates := All_app_inv (metadata_result (Σ := Σ) (Γ ,,, Δ))
    (map (lift0 #|Δ|) params) (to_extended_list indices) lifted variables).
  pose (tel := ind_telescope md id u).
  assert (hwTel : wf_local Σ ((Γ ,,, Δ) ,,, List.rev (List.rev tel))).
  { rw List.rev_involutive. exact (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΔ declared instance).1. }
  destruct (check_argument_certificates wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    #|tel| (Γ ,,, Δ) hwΔ (List.rev tel) hwTel
    (map (lift0 #|Δ|) params ++ to_extended_list indices) certificates)
    as [arguments|]; [|exact None].
  assert (head : typing Σ (Γ ,,, Δ)
    (tInd ind u (map (lift0 #|indices|) params ++ to_extended_list indices))
    (tSort id.(ind_sort)@[u])).
  { assert (size : #|Δ| = #|indices|) by (unfold Δ, inst_case_context; now len).
    rw -size. exact (type_Ind Σ (Γ ,,, Δ) ind u _ md id hwΔ declared instance arguments). }
  exact (Some (recovered_cached_predicate_context_wf wfΣ
    (recovered_predicate_context_wf wfΣ hwΓ declared instance parameters head) cached)).
Defined.
End PredicateCertificates.

Section BranchCertificates.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat).

(** Assemble a branch result type from the retained motive and declaration
    certificates. All checks walk declared telescopes; none traverses the
    annotations of a generated term. *)
Definition certify_case_branch_type Γ (hwΓ : wf_local Σ Γ) ind md id p
    (parameters : ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (returns : typing Σ (Γ ,,, case_predicate_context ind md id p) p.(preturn) (tSort p.(psort)))
    i cd (declared : declared_constructor Σ (ind, i) md id cd)
    br (cached : eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd))
    (hwBranch : wf_local Σ (Γ ,,, case_branch_context ind md p (forget_types br.(bcontext)) cd)) :
    option (typing Σ (Γ ,,, (case_branch_type ind md id p br
      (case_motive (case_predicate_context ind md id p) p) i cd).1)
      (case_branch_type ind md id p br
        (case_motive (case_predicate_context ind md id p) p) i cd).2 (tSort p.(psort))).
Proof.
  pose (Δ := case_branch_context ind md p (forget_types br.(bcontext)) cd).
  pose (nargs := #|cd.(cstr_args)|).
  assert (length : #|Δ| = nargs).
  { unfold Δ. rw (case_branch_context_eq cached) inst_case_branch_context_length.
    pose proof (size := All2_length cached). now rw cstr_branch_context_length in size. }
  pose (indices := map (subst (List.rev p.(pparams)) nargs)
    (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params)) nargs)
      (map (subst_instance p.(puinst)) cd.(cstr_indices)))).
  pose proof (canonical := recovered_branch_conclusion wfΣ hwΓ declared instance parameters).
  assert (conclusion : typing Σ (Γ ,,, Δ)
    (tInd ind p.(puinst) (map (lift0 nargs) p.(pparams) ++ indices))
    (tSort id.(ind_sort)@[p.(puinst)])).
  { eapply context_cumulativity_typing; [|exact hwBranch|exact canonical].
    apply conv_ctx_cumul_ctx. unfold Δ. rw (case_branch_context_eq cached).
    apply alpha_names_cc; [now apply inst_case_context_alpha|].
    now rw -(case_branch_context_eq cached). }
  pose (all_indices := argument_certificates (typed_inductive_arguments wfΣ (proj1 declared) conclusion)).
  assert (index_certificates : All (metadata_result (Σ := Σ) (Γ ,,, Δ)) indices).
  { pose proof (certificates := @All_skipn _ _ _ #|p.(pparams)| all_indices).
    change (All (metadata_result (Σ := Σ) (Γ ,,, Δ))
      (List.skipn #|p.(pparams)| (map (lift0 nargs) p.(pparams) ++ indices))) in certificates.
    rw (skipn_all_app_eq #|p.(pparams)| (map (lift0 nargs) p.(pparams)) indices
      ltac:(now rw length_map)) in certificates. exact certificates. }
  destruct (variable_certificates (Γ ,,, Δ) hwBranch (to_extended_list cd.(cstr_args)))
    as [variables|]; [|exact None].
  pose (lifted := lift_argument_certificates wfΣ Δ hwBranch (argument_certificates parameters)).
  assert (known : All (metadata_result (Σ := Σ) (Γ ,,, Δ))
    (map (lift0 nargs) p.(pparams) ++ to_extended_list cd.(cstr_args))).
  { rw -length. exact (All_app_inv _ _ _ lifted variables). }
  pose (tel := cstr_telescope ind md cd p.(puinst)).
  assert (hwTel : wf_local Σ ((Γ ,,, Δ) ,,, List.rev (List.rev tel))).
  { rw List.rev_involutive. exact (conv_boundary_cstr_telescope (wfΣ := wfΣ) hwBranch declared instance). }
  destruct (check_argument_certificates wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    #|tel| (Γ ,,, Δ) hwBranch (List.rev tel) hwTel
    (map (lift0 nargs) p.(pparams) ++ to_extended_list cd.(cstr_args)) known)
    as [arguments|]; [|exact None].
  pose (constructor := tConstruct ind i p.(puinst)
    (map (lift0 nargs) p.(pparams) ++ to_extended_list cd.(cstr_args))).
  pose proof (typed_constructor := type_Construct Σ (Γ ,,, Δ) ind i p.(puinst) _ md id cd
    hwBranch declared instance arguments).
  destruct (check_metadata_inferred wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    conclusion (existT _ _ typed_constructor)) as [checked_constructor|]; [|exact None].
  pose (predctx := case_predicate_context ind md id p).
  pose (ptel := lift_context nargs 0 predctx).
  assert (hwPredicate : wf_local Σ ((Γ ,,, Δ) ,,, List.rev (List.rev ptel))).
  { rw List.rev_involutive. unfold ptel. rw -length.
    exact (weakening_wf_local (wfΣ := wfΣ) (typing_wf_local returns) hwBranch). }
  assert (known_spine : All (metadata_result (Σ := Σ) (Γ ,,, Δ)) (indices ++ [constructor])).
  { apply All_app_inv; [exact index_certificates|]. constructor; [now eexists|constructor]. }
  destruct (check_argument_certificates wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    #|ptel| (Γ ,,, Δ) hwBranch (List.rev ptel) hwPredicate
    (indices ++ [constructor]) known_spine) as [spine|]; [|exact None].
  assert (sorted : typing Σ (Γ ,,, predctx) (tSort p.(psort)) (tSort (Sort.super p.(psort)))).
  { apply type_Sort; [exact (typing_wf_local returns)|exact (typing_wf_sort wfΣ returns)]. }
  pose proof (motive := type_annotated_lambda_prod returns sorted).
  pose proof (motive_type := type_annotated_prod sorted).
  assert (lifted_motive : typing Σ (Γ ,,, Δ)
    (lift0 nargs (case_motive predctx p))
    (it_mkProd_or_LetIn ptel (Sort.super p.(psort)) (tSort p.(psort)))).
  { pose proof (typed := weakening Σ Γ Δ _ _ wfΣ hwBranch motive).
    rw length lift_it_mkProd_or_LetIn in typed. exact typed. }
  assert (lifted_type : typing Σ (Γ ,,, Δ)
    (it_mkProd_or_LetIn ptel (Sort.super p.(psort)) (tSort p.(psort)))
    (tSort (it_sort_of_prod predctx (Sort.super p.(psort))))).
  { pose proof (typed := weakening Σ Γ Δ _ _ wfΣ hwBranch motive_type).
    rw length lift_it_mkProd_or_LetIn in typed. exact typed. }
  refine (Some _). exact (type_app_spine_sort (wfΣ := wfΣ) spine lifted_motive lifted_type).
Defined.
End BranchCertificates.

Definition branch_type_checker {cf : checker_flags} {Σ : global_env_ext}
    Γ ind md id p ptm : Type :=
  forall i cd br,
    eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd) ->
    wf_local Σ (Γ ,,, case_branch_context ind md p (forget_types br.(bcontext)) cd) ->
    option (typing Σ (Γ ,,, (case_branch_type ind md id p br ptm i cd).1)
      (case_branch_type ind md id p br ptm i cd).2 (tSort p.(psort))).

Definition metadata_branch_type_checker {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hInj : Property1 Σ) (normalize : normalization_function (Σ := Σ))
    head_fuel (validate : forall Γ, wf_local Σ Γ -> forall t, option (metadata_result (Σ := Σ) Γ t))
    Γ ind md id p ptm : branch_type_checker (Σ := Σ) Γ ind md id p ptm :=
  fun i cd br _ hw => sort_metadata_at wfΣ hInj normalize head_fuel validate _ hw
    (case_branch_type ind md id p br ptm i cd).2 p.(psort).

Definition declared_branch_type_checker {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
    (conversion_budget head_fuel : nat) Γ (hwΓ : wf_local Σ Γ) ind md id p
    (parameters : ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (returns : typing Σ (Γ ,,, case_predicate_context ind md id p) p.(preturn) (tSort p.(psort))) :
    branch_type_checker (Σ := Σ) Γ ind md id p (case_motive (case_predicate_context ind md id p) p).
Proof.
  intros i cd br cached hwBranch.
  refine (from_some (lookup_constructor Σ ind i) _). intros [[md' id'] cd'] lookup.
  destruct (Classes.eq_dec ((md', id'), cd') ((md, id), cd)) as [same|different]; [|exact None].
  injection same as -> -> ->.
  assert (declared : declared_constructor Σ (ind, i) md id cd).
  { apply declared_constructor_from_gen. now apply lookup_constructor_declared_gen. }
  exact (certify_case_branch_type wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    Γ hwΓ ind md id p parameters instance returns i cd declared br cached hwBranch).
Defined.

Definition declaration_key (d : context_decl) :=
  (d.(decl_name).(binder_relevance), d.(decl_body), d.(decl_type), d.(decl_sort)).

Lemma declaration_key_sound d d' : declaration_key d = declaration_key d' -> eq_decl_upto_names d d'.
Proof.
  destruct d as [na [b|] A sd], d' as [na' [b'|] A' sd'];
    cbn [declaration_key]; intros [=]; subst; constructor; assumption.
Qed.
Lemma declaration_key_complete d d' : eq_decl_upto_names d d' -> declaration_key d = declaration_key d'.
Proof. intros h. destruct h; unfold eq_binder_annot in e; unfold declaration_key; cbn; now rw e. Qed.

Lemma context_keys_sound Γ Δ : List.map declaration_key Γ = List.map declaration_key Δ ->
    eq_context_upto_names Γ Δ.
Proof.
  induction Γ as [|d Γ ih] in Δ |- *; destruct Δ as [|d' Δ]; cbn; try discriminate.
  - intros _. constructor.
  - intro e. constructor.
    + apply (declaration_key_sound d d'). exact (f_equal (List.hd (declaration_key d)) e).
    + apply ih. exact (f_equal (@List.tl _) e).
Qed.
Lemma context_keys_complete Γ Δ : eq_context_upto_names Γ Δ ->
    List.map declaration_key Γ = List.map declaration_key Δ.
Proof. induction 1; cbn; [reflexivity|]. f_equal; [now apply declaration_key_complete|assumption]. Qed.

Definition context_names_dec Γ Δ : eq_context_upto_names Γ Δ + (eq_context_upto_names Γ Δ -> False).
Proof.
  destruct (decide_reflected (eqb_specT (List.map declaration_key Γ)
    (List.map declaration_key Δ))) as [same|different].
  - left. now apply context_keys_sound.
  - right. intro h. apply different. now apply context_keys_complete.
Defined.

Section CaseShapeChecking.
Context {cf : checker_flags} {Σ : global_env_ext}.
Definition check_case_shape ci (p : predicate term) md id :
    option (case_annotation_constraints (Σ := Σ) ci p p.(psort) md id p.(pindices)).
Proof.
  destruct (Nat.eq_dec md.(ind_npars) ci.(ci_npar)) as [npars|different]; [|exact None].
  refine (when_verified (wf_predicateb md id p) _). intro wfp.
  pose proof (pred := elimP (wf_predicateP md id p) wfp).
  destruct (instance_dec (Σ := Σ) md.(ind_universes) p.(puinst)) as [instance|invalid]; [|exact None].
  destruct (context_names_dec p.(pcontext) (ind_predicate_context ci.(ci_ind) md id)) as [names|invalid]; [|exact None].
  refine (when_verified (is_allowed_elimination id.(ind_kelim) p.(psort)) _). intro elim.
  destruct (Classes.eq_dec (relevance_of_sort p.(psort)) ci.(ci_relevance)) as [rel|invalid]; [|exact None].
  refine (when_verified (negb (isCoFinite md.(ind_finite))) _). intro finite_test.
  assert (finite : isCoFinite md.(ind_finite) = false) by now apply negb_true_iff.
  refine (when_verified (negb (eta_record id)) _). intro eta_test.
  assert (eta : eta_record id = false) by now apply negb_true_iff.
  refine (Some _). constructor; assumption || reflexivity.
Defined.
End CaseShapeChecking.

Section MetadataFamilies.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hApp : CertifiedNeutralAppComparison Σ)
  (normalize : normalization_function (Σ := Σ)) (conversion_budget head_fuel : nat).
Context (validate : forall Γ, wf_local Σ Γ -> forall t, option (metadata_result (Σ := Σ) Γ t)).
Local Abbreviation sorted_at :=
  (sort_metadata_at wfΣ hInj normalize head_fuel validate).
Local Abbreviation context_check :=
  (validate_context wfΣ hInj hNorm hApp normalize conversion_budget head_fuel validate).
Local Abbreviation checked :=
  (check_metadata_inferred wfΣ hInj hNorm hApp normalize conversion_budget head_fuel).

Fixpoint validate_definitions Γ (hwΓ : wf_local Σ Γ) Ξ (hwΞ : wf_local Σ (Γ ,,, Ξ)) ds {struct ds} :
    option (All (on_def_type (lift_typing1 (typing Σ)) Γ) ds *
      All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) ds).
Proof.
  destruct ds as [|d ds].
  - refine (Some (_, _)); constructor.
  - destruct (sorted_at Γ hwΓ d.(dtype) d.(dsort)) as [hA|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort d.(dsort)) d.(dname).(binder_relevance)) as [rel|invalid]; [|exact None].
    destruct (sorted_at (Γ ,,, Ξ) hwΞ (lift0 #|Ξ| d.(dtype)) d.(dsort)) as [hA'|]; [|exact None].
    destruct (validate (Γ ,,, Ξ) hwΞ d.(dbody)) as [body|]; [|exact None].
    destruct (checked hA' body) as [hb|]; [|exact None].
    destruct (validate_definitions Γ hwΓ Ξ hwΞ ds) as [[types bodies]|]; [|exact None].
    refine (Some (_, _)).
    + constructor; [exact (recovered_assumption hA rel)|exact types].
    + constructor; [exact (recovered_body hA' rel hb)|exact bodies].
Defined.

Definition metadata_branch_condition Γ ci p ps md id ptm i cd br :=
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) *
  let cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd in
  (wf_local Σ (Γ ,,, cbty.1) *
   (typing Σ (Γ ,,, cbty.1) br.(bbody) cbty.2 * typing Σ (Γ ,,, cbty.1) cbty.2 (tSort ps))).

Fixpoint validate_branches Γ (hwΓ : wf_local Σ Γ) ci p ps md id ptm i cds brs {struct cds} :
    option (All2i (metadata_branch_condition Γ ci p ps md id ptm) i cds brs).
Proof.
  destruct cds as [|cd cds].
  - destruct brs; [|exact None]. refine (Some _). constructor.
  - destruct brs as [|br brs]; [exact None|].
    destruct (context_names_dec br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd)) as [names|invalid]; [|exact None].
    pose (cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd).
    destruct (context_check Γ hwΓ cbty.1) as [hwcb|]; [|exact None].
    destruct (sorted_at (Γ ,,, cbty.1) hwcb cbty.2 ps) as [hT|]; [|exact None].
    destruct (validate (Γ ,,, cbty.1) hwcb br.(bbody)) as [inferred|]; [|exact None].
    destruct (checked hT inferred) as [hb|]; [|exact None].
    destruct (validate_branches Γ hwΓ ci p ps md id ptm (S i) cds brs) as [tail|]; [|exact None].
    exact (Some (All2i_cons (names, (hwcb, (hb, hT))) tail)).
Defined.
End MetadataFamilies.

Section ParameterContext.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Definition inductive_parameters_wf {Γ ind md id u}
    (hwΓ : wf_local Σ Γ) (hd : declared_inductive Σ ind md id)
    (hu : consistent_instance_ext Σ md.(ind_universes) u) :
    wf_local Σ (Γ ,,, subst_instance u md.(ind_params)).
Proof.
  pose proof (hw := (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ hd hu).1).
  unfold ind_telescope in hw.
  change (wf_local Σ (Γ ,,, map (subst_instance u) (md.(ind_params) ,,, id.(ind_indices)))) in hw.
  rw /app_context map_app -app_assoc in hw.
  exact (All_local_env_app_inv hw).1.
Defined.
End ParameterContext.

Section KernelMetadataSearch.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hApp : CertifiedNeutralAppComparison Σ)
  (normalize : normalization_function (Σ := Σ)) (conversion_budget head_fuel : nat).
(** The kernel's guard predicate is abstract. A checker must receive a decision
    procedure for that predicate, as it receives a certified normalizer. *)
Context (guard_decision : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Local Abbreviation C := (check_metadata_inferred wfΣ hInj hNorm hApp normalize conversion_budget head_fuel).

Fixpoint validate_annotations (fuel : nat) Γ (hwΓ : wf_local Σ Γ) t {struct fuel} :
    option (metadata_result (Σ := Σ) Γ t).
Proof.
  destruct fuel as [|fuel]; [exact None|].
  pose (V := validate_annotations fuel).
  pose (Sorted := sort_metadata_at wfΣ hInj normalize head_fuel V).
  pose (W := validate_context wfΣ hInj hNorm hApp normalize conversion_budget head_fuel V).
  pose (Args := validate_arguments wfΣ hInj hNorm hApp normalize conversion_budget head_fuel V).
  refine (match t as t0 return option (metadata_result (Σ := Σ) Γ t0) with
  | tRel n => _
  | tSort s => _
  | tProd na sA sB A B => _
  | tLambda na sA sB A B b => _
  | tLetIn na sd b A body B => _
  | tApp na sA sB A B f a => _
  | tConst c u => _
  | tInd ind u args => _
  | tConstruct ind k u args => _
  | tCase ci p c brs => _
  | tProj p u args s c => _
  | tFix ds n => _
  | tCoFix ds n => _
  | _ => None end).
  - refine (from_some (nth_error Γ n) _). intros d lookup.
    refine (Some (existT _ (lift0 (S n) d.(decl_type)) _)). now eapply type_Rel.
  - destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [valid|invalid]; [|exact None].
    refine (Some (existT _ (tSort (Sort.super s)) _)). now apply type_Sort.
  - destruct (Sorted Γ hwΓ A sA) as [hA|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sA) na.(binder_relevance)) as [rel|invalid]; [|exact None].
    pose proof (hdecl := recovered_assumption hA rel).
    pose proof (hw' := localenv_cons_abs hwΓ hdecl).
    destruct (Sorted (Γ ,, vass na sA A) hw' B sB) as [hB|]; [|exact None].
    refine (Some (existT _ (tSort (Sort.sort_of_product sA sB)) _)). now apply type_Prod.
  - destruct (Sorted Γ hwΓ A sA) as [hA|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sA) na.(binder_relevance)) as [rel|invalid]; [|exact None].
    pose proof (hdecl := recovered_assumption hA rel).
    pose proof (hw' := localenv_cons_abs hwΓ hdecl).
    destruct (Sorted (Γ ,, vass na sA A) hw' B sB) as [hB|]; [|exact None].
    destruct (V (Γ ,, vass na sA A) hw' b) as [inferred|]; [|exact None].
    destruct (C hB inferred) as [hb|]; [|exact None].
    refine (Some (existT _ (tProd na sA sB A B) _)). now apply type_Lambda.
  - destruct (Sorted Γ hwΓ A sd) as [hA|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sd) na.(binder_relevance)) as [rel|invalid]; [|exact None].
    destruct (V Γ hwΓ b) as [inferred|]; [|exact None].
    destruct (C hA inferred) as [hb|]; [|exact None].
    pose proof (hdecl := recovered_definition hA rel hb).
    pose proof (hw' := localenv_cons_def hwΓ hdecl).
    destruct (sort_metadata wfΣ hInj normalize head_fuel V (Γ ,, vdef na sd b A) hw' B)
      as [[sB hB]|]; [|exact None].
    destruct (V (Γ ,, vdef na sd b A) hw' body) as [inferred_body|]; [|exact None].
    destruct (C hB inferred_body) as [hbody|]; [|exact None].
    refine (Some (existT _ (subst0 [b] B) _)). now eapply type_LetIn.
  - destruct (Sorted Γ hwΓ A sA) as [hA|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sA) na.(binder_relevance)) as [rel|invalid]; [|exact None].
    pose proof (hdecl := recovered_assumption hA rel).
    pose proof (hw' := localenv_cons_abs hwΓ hdecl).
    destruct (Sorted (Γ ,, vass na sA A) hw' B sB) as [hB|]; [|exact None].
    assert (hProd : typing Σ Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product sA sB))).
    { now apply type_Prod. }
    destruct (V Γ hwΓ f) as [inferred_f|]; [|exact None].
    destruct (C hProd inferred_f) as [hf|]; [|exact None].
    destruct (V Γ hwΓ a) as [inferred_a|]; [|exact None].
    destruct (C hA inferred_a) as [ha|]; [|exact None].
    refine (Some (existT _ (subst0 [a] B) _)). now eapply type_App.
  - refine (from_some (lookup_constant Σ c) _). intros decl lookup.
    assert (hd : declared_constant Σ c decl).
    { apply declared_constant_from_gen. now apply lookup_constant_declared_gen. }
    destruct (instance_dec (Σ := Σ) decl.(cst_universes) u) as [hu|invalid]; [|exact None].
    refine (Some (existT _ decl.(cst_type)@[u] _)). now eapply type_Const.
  - refine (from_some (lookup_inductive Σ ind) _). intros [md id] lookup.
    assert (hd : declared_inductive Σ ind md id).
    { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
    destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [hu|invalid]; [|exact None].
    pose (Δ := ind_telescope md id u).
    assert (hwΔ : wf_local Σ (Γ ,,, List.rev (List.rev Δ))).
    { rw List.rev_involutive. exact (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ hd hu).1. }
    destruct (Args #|Δ| Γ hwΓ (List.rev Δ) hwΔ args) as [typed|]; [|exact None].
    refine (Some (existT _ (tSort id.(ind_sort)@[u]) _)). now eapply type_Ind.
  - refine (from_some (lookup_constructor Σ ind k) _). intros [[md id] cd] lookup.
    assert (hd : declared_constructor Σ (ind,k) md id cd).
    { apply declared_constructor_from_gen. now apply lookup_constructor_declared_gen. }
    destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [hu|invalid]; [|exact None].
    pose (Δ := cstr_telescope ind md cd u).
    assert (hwΔ : wf_local Σ (Γ ,,, List.rev (List.rev Δ))).
    { rw List.rev_involutive. exact (conv_boundary_cstr_telescope (wfΣ := wfΣ) hwΓ hd hu). }
    destruct (Args #|Δ| Γ hwΓ (List.rev Δ) hwΔ args) as [typed|]; [|exact None].
    refine (Some (existT _ (cstr_node_type ind md cd u args) _)). now eapply type_Construct.
  - refine (from_some (lookup_inductive Σ ci.(ci_ind)) _). intros [md id] lookup.
    assert (hd : declared_inductive Σ ci.(ci_ind) md id).
    { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
    destruct (check_case_shape (Σ := Σ) ci p md id) as [shape|]; [|exact None].
    pose (predctx := case_predicate_context ci.(ci_ind) md id p).
    destruct (W Γ hwΓ predctx) as [hwPred|]; [|exact None].
    destruct (Sorted (Γ ,,, predctx) hwPred p.(preturn) p.(psort)) as [hret|]; [|exact None].
    pose (Δ := ind_telescope md id p.(puinst)).
    assert (hwΔ : wf_local Σ (Γ ,,, List.rev (List.rev Δ))).
    { rw List.rev_involutive. exact (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ hd (recovery_case_instance ci p p.(psort) md id p.(pindices) shape)).1. }
    destruct (Args #|Δ| Γ hwΓ (List.rev Δ) hwΔ (p.(pparams) ++ p.(pindices))) as [typed|]; [|exact None].
    assert (hInd : typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
      (tSort id.(ind_sort)@[p.(puinst)])).
    { eapply type_Ind; [exact hwΓ|exact hd|exact (recovery_case_instance ci p p.(psort) md id p.(pindices) shape)|exact typed]. }
    destruct (V Γ hwΓ c) as [inferred|]; [|exact None].
    destruct (C hInd inferred) as [hc|]; [|exact None].
    destruct (decide_reflected (wf_branchesP id brs)) as [wfBrs|invalid]; [|exact None].
    destruct (validate_branches wfΣ hInj hNorm hApp normalize conversion_budget head_fuel V
      Γ hwΓ ci p p.(psort) md id (case_motive predctx p) 0 id.(ind_ctors) brs) as [typedBrs|]; [|exact None].
    assert (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort)
      md id p.(pindices) predctx).
    { destruct shape. constructor; assumption. }
    refine (Some (existT _ (case_type predctx p p.(pindices) c) _)).
    eapply type_Case; [exact hd|exact hret|exact hc|exact side| |].
    + now constructor.
    + exact (case_type_sorting (wfΣ := wfΣ) hd hret side hc).
  - refine (from_some (lookup_projection Σ p) _). intros [[[md id] cd] pd] lookup.
    destruct (Nat.eq_dec md.(ind_npars) p.(proj_npars)) as [npars|invalid]; [|exact None].
    assert (hd : declared_projection Σ p md id cd pd).
    { apply declared_projection_from_gen. eapply lookup_projection_declared_gen; eassumption. }
    destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [hu|invalid]; [|exact None].
    destruct (Nat.eq_dec #|args| md.(ind_npars)) as [length|invalid]; [|exact None].
    pose (Δ := ind_telescope md id u).
    assert (hwΔ : wf_local Σ (Γ ,,, List.rev (List.rev Δ))).
    { rw List.rev_involutive. exact (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ (proj1 (proj1 hd)) hu).1. }
    destruct (Args #|Δ| Γ hwΓ (List.rev Δ) hwΔ args) as [typedInd|]; [|exact None].
    assert (hInd : typing Σ Γ (tInd p.(proj_ind) u args) (tSort id.(ind_sort)@[u])).
    { eapply type_Ind; [exact hwΓ|exact (proj1 (proj1 hd))|exact hu|exact typedInd]. }
    destruct (V Γ hwΓ c) as [inferred|]; [|exact None].
    destruct (C hInd inferred) as [hc|]; [|exact None].
    pose (P := subst_instance u md.(ind_params)).
    assert (hwP : wf_local Σ (Γ ,,, List.rev (List.rev P))).
    { rw List.rev_involutive. exact (inductive_parameters_wf wfΣ hwΓ (proj1 (proj1 hd)) hu). }
    destruct (Args #|P| Γ hwΓ (List.rev P) hwP args) as [typedPars|]; [|exact None].
    destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [validSort|invalid]; [|exact None].
    refine (when_verified (normal_sort_eqb Σ (subst_instance_sort u pd.(proj_sort)) s) _). intro equal.
    pose proof (hT := declared_projection_sorting (wfΣ := wfΣ) hd hc length typedPars).
    pose proof (hT' := align_type_sort wfΣ hT validSort equal).
    refine (Some (existT _ (subst0 (c :: List.rev args) pd.(proj_type)@[u]) _)).
    eapply type_Proj; [exact hd|exact hu|exact hc|exact length|exact typedPars|exact hT'|].
    now apply normal_sort_eqb_spec.
  - destruct (W Γ hwΓ (fix_context ds)) as [hwΞ|]; [|exact None].
    destruct (validate_definitions wfΣ hInj hNorm hApp normalize conversion_budget head_fuel V
      Γ hwΓ (fix_context ds) hwΞ ds) as [[types bodies]|]; [|exact None].
    destruct (guard_decision Fix Γ ds) as [guarded|invalid]; [|exact None].
    refine (from_some (nth_error ds n) _). intros d lookup.
    refine (when_verified (wf_fixpoint Σ ds) _). intro wfFix.
    refine (Some (existT _ d.(dtype) _)). now eapply type_Fix.
  - destruct (W Γ hwΓ (fix_context ds)) as [hwΞ|]; [|exact None].
    destruct (validate_definitions wfΣ hInj hNorm hApp normalize conversion_budget head_fuel V
      Γ hwΓ (fix_context ds) hwΞ ds) as [[types bodies]|]; [|exact None].
    destruct (guard_decision CoFix Γ ds) as [guarded|invalid]; [|exact None].
    refine (from_some (nth_error ds n) _). intros d lookup.
    refine (when_verified (wf_cofixpoint Σ ds) _). intro wfFix.
    refine (Some (existT _ d.(dtype) _)). now eapply type_CoFix.
Defined.
End KernelMetadataSearch.

Section ProjectionSearch.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hApp : CertifiedNeutralAppComparison Σ)
  (normalize : normalization_function (Σ := Σ)) (conversion_budget head_fuel : nat).
Context (infer : forall Γ, wf_local Σ Γ -> forall raw,
  option (inferred_term (Σ := Σ) Γ raw)).

Definition infer_projection Γ (hwΓ : wf_local Σ Γ) p rawc :
    option (inferred_term (Σ := Σ) Γ (Ast.tProj p rawc)).
Proof.
  refine (from_some (lookup_projection Σ p) _). intros [[[md id] cd] pd] lookup.
  destruct (Nat.eq_dec md.(ind_npars) p.(proj_npars)) as [npars|invalid]; [|exact None].
  assert (hd : declared_projection Σ p md id cd pd).
  { apply declared_projection_from_gen. eapply lookup_projection_declared_gen; eassumption. }
  destruct (infer Γ hwΓ rawc) as [[c [I [hc readc]]]|]; [|exact None].
  destruct (certified_type_head wfΣ normalize head_fuel hc) as [head red].
  refine (match head as head0 return whred Σ Γ I head0 ->
    option (inferred_term (Σ := Σ) Γ (Ast.tProj p rawc)) with
  | tInd ind u args => fun red => _
  | _ => fun _ => None end red).
  destruct (Classes.eq_dec ind p.(proj_ind)) as [same|different]; [|exact None].
  assert (hc' : typing Σ Γ c (tInd p.(proj_ind) u args)).
  { rw -same. exact (transport_reduced_type wfΣ hInj hc red). }
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [hu|invalid]; [|exact None].
  destruct (Nat.eq_dec #|args| md.(ind_npars)) as [length|invalid]; [|exact None].
  pose (P := subst_instance u md.(ind_params)).
  assert (hwP : wf_local Σ (Γ ,,, List.rev (List.rev P))).
  { rw List.rev_involutive. exact (inductive_parameters_wf wfΣ hwΓ (proj1 (proj1 hd)) hu). }
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [headSort headTyped].
  pose (certificates := argument_certificates (typed_inductive_arguments wfΣ (proj1 (proj1 hd)) headTyped)).
  destruct (check_argument_certificates wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    #|P| Γ hwΓ (List.rev P) hwP args certificates) as [typedPars|]; [|exact None].
  refine (Some (existT _ (tProj p u args pd.(proj_sort)@[u] c)
    (existT _ (subst0 (c :: List.rev args) pd.(proj_type)@[u]) (_, _)))).
  - exact (declared_projection_typing (wfΣ := wfΣ) hd hc' length typedPars).
  - now apply adapt_proj.
Defined.
End ProjectionSearch.

Section CompoundSearch.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hApp : CertifiedNeutralAppComparison Σ)
  (normalize : normalization_function (Σ := Σ)) (conversion_budget head_fuel : nat).
Context (infer : forall Γ, wf_local Σ Γ -> forall raw,
  option (inferred_term (Σ := Σ) Γ raw)).
Context (validate : forall Γ, wf_local Σ Γ -> forall t,
  option (metadata_result (Σ := Σ) Γ t)).
Local Abbreviation contexts :=
  (validate_context wfΣ hInj hNorm hApp normalize conversion_budget head_fuel validate).

Definition certify_adaptation Γ (hwΓ : wf_local Σ Γ) raw t
    (readback : template_adaptation raw (trans t)) : option (inferred_term (Σ := Σ) Γ raw).
Proof.
  destruct (validate Γ hwΓ t) as [[A ht]|]; [|exact None].
  exact (Some (existT _ t (existT _ A (ht, readback)))).
Defined.

Fixpoint recover_terms Γ (hwΓ : wf_local Σ Γ) raws :
    option ({ts : list term & All2 template_adaptation raws (map trans ts)}).
Proof.
  destruct raws as [|raw raws].
  - exact (Some (existT _ [] All2_nil)).
  - destruct (infer Γ hwΓ raw) as [[t [A [ht readback]]]|]; [|exact None].
    destruct (recover_terms Γ hwΓ raws) as [[ts tail]|]; [|exact None].
    exact (Some (existT _ (t :: ts) (All2_cons readback tail))).
Defined.

Fixpoint recover_branches Γ (hwΓ : wf_local Σ Γ) (ci : inductive) (md : mutual_inductive_body) (p : predicate term)
    (cds : list constructor_body) (raws : list (Ast.branch Ast.term)) {struct cds} :
    option ({brs : list (branch term) &
      All2 (fun b b' => (Ast.bcontext b = Ast.bcontext b') *
        template_adaptation (Ast.bbody b) (Ast.bbody b')) raws
        (map (fun b => {| Ast.bcontext := map decl_name b.(bcontext); Ast.bbody := trans b.(bbody) |}) brs)}).
Proof.
  destruct cds as [|cd cds].
  - destruct raws; [|exact None]. exact (Some (existT _ [] All2_nil)).
  - destruct raws as [|raw raws]; [exact None|].
    pose (cache := map2 set_binder_name raw.(Ast.bcontext) (cstr_branch_context ci md cd)).
    destruct (Classes.eq_dec raw.(Ast.bcontext) (map decl_name cache)) as [names|invalid]; [|exact None].
    pose (Δ := case_branch_context ci md p (map decl_name cache) cd).
    destruct (contexts Γ hwΓ Δ) as [hwΔ|]; [|exact None].
    destruct (infer (Γ ,,, Δ) hwΔ raw.(Ast.bbody)) as [[body [A [ht readback]]]|]; [|exact None].
    destruct (recover_branches Γ hwΓ ci md p cds raws) as [[brs tail]|]; [|exact None].
    refine (Some (existT _ ({| bcontext := cache; bbody := body |} :: brs) _)).
    constructor; [exact (names, readback)|exact tail].
Defined.

Fixpoint recover_typed_branches Γ (hwΓ : wf_local Σ Γ) (ci : case_info)
    (md : mutual_inductive_body) (id : one_inductive_body) (p : predicate term)
    ptm i (cds : list constructor_body) (raws : list (Ast.branch Ast.term))
    (context_certificates : All (constructor_context_certificate (Σ := Σ) Γ ci.(ci_ind) md p) cds)
    (sort_branches : branch_type_checker (Σ := Σ) Γ ci.(ci_ind) md id p ptm)
    {struct cds} :
    option ({brs : list (branch term) &
      All2 (fun b b' => (Ast.bcontext b = Ast.bcontext b') *
        template_adaptation (Ast.bbody b) (Ast.bbody b')) raws
        (map (fun b => {| Ast.bcontext := map decl_name b.(bcontext); Ast.bbody := trans b.(bbody) |}) brs) *
      All2i (metadata_branch_condition (Σ := Σ) Γ ci p p.(psort) md id ptm) i cds brs}).
Proof.
  destruct cds as [|cd cds].
  - destruct raws; [|exact None]. refine (Some (existT _ [] (_, _))); constructor.
  - destruct raws as [|raw raws]; [exact None|].
    destruct (split_case_certificates cd cds context_certificates) as [context_rule rest_rules].
    pose (cache := map2 set_binder_name raw.(Ast.bcontext) (cstr_branch_context ci.(ci_ind) md cd)).
    destruct (Classes.eq_dec raw.(Ast.bcontext) (map decl_name cache)) as [names|invalid]; [|exact None].
    destruct (context_names_dec cache (cstr_branch_context ci.(ci_ind) md cd)) as [cached|invalid]; [|exact None].
    pose (br := {| bcontext := cache; bbody := tRel 0 |}).
    pose (cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd).
    pose proof (hwΔ := context_rule br cached).
    destruct (sort_branches i cd br cached hwΔ) as [hT|]; [|exact None].
    destruct (infer (Γ ,,, cbty.1) hwΔ raw.(Ast.bbody)) as [[body [A [ht readback]]]|]; [|exact None].
    destruct (check_metadata_inferred wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      hT (existT _ A ht)) as [hb|]; [|exact None].
    destruct (recover_typed_branches Γ hwΓ ci md id p ptm (S i) cds raws rest_rules sort_branches)
      as [[brs [tail typed]]|]; [|exact None].
    refine (Some (existT _ ({| bcontext := cache; bbody := body |} :: brs) (_, _))).
    + constructor; [exact (names, readback)|exact tail].
    + constructor; [exact (cached, (hwΔ, (hb, hT)))|exact typed].
Defined.

Definition infer_case Γ (hwΓ : wf_local Σ Γ) ci (rawp : Ast.predicate Ast.term) rawc rawbrs :
    option (inferred_term (Σ := Σ) Γ (Ast.tCase ci rawp rawc rawbrs)).
Proof.
  refine (from_some (lookup_inductive Σ ci.(ci_ind)) _). intros [md id] lookup.
  assert (hd : declared_inductive Σ ci.(ci_ind) md id).
  { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
  destruct (infer Γ hwΓ rawc) as [[c [I [hc readc]]]|]; [|exact None].
  destruct (certified_type_head wfΣ normalize head_fuel hc) as [head red].
  refine (match head as head0 return whred Σ Γ I head0 ->
    option (inferred_term (Σ := Σ) Γ (Ast.tCase ci rawp rawc rawbrs)) with
  | tInd ind u args => fun red => _
  | _ => fun _ => None end red).
  destruct (Classes.eq_dec ind ci.(ci_ind)) as [same|different]; [|exact None].
  subst ind.
  pose proof (headtyped := transport_reduced_type wfΣ hInj hc red).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) headtyped) as [heads headsorted].
  pose (headarguments := argument_certificates (typed_inductive_arguments wfΣ hd headsorted)).
  destruct (instance_dec (Σ := Σ) md.(ind_universes) rawp.(Ast.puinst)) as [hu|invalid]; [|exact None].
  pose (partel := subst_instance rawp.(Ast.puinst) md.(ind_params)).
  assert (hwPars : wf_local Σ (Γ ,,, List.rev (List.rev partel))).
  { rw List.rev_involutive. exact (inductive_parameters_wf wfΣ hwΓ hd hu). }
  destruct (walk_arguments wfΣ hInj hNorm hApp normalize conversion_budget head_fuel infer
    #|partel| Γ hwΓ (List.rev partel) hwPars rawp.(Ast.pparams))
    as [[params [typedParams readparams]]|]; [|exact None].
  pose (cache := map2 set_binder_name rawp.(Ast.pcontext) (ind_predicate_context ci.(ci_ind) md id)).
  destruct (Classes.eq_dec rawp.(Ast.pcontext) (map decl_name cache)) as [names|invalid]; [|exact None].
  destruct (context_names_dec cache (ind_predicate_context ci.(ci_ind) md id)) as [cached|invalid]; [|exact None].
  pose (Δ := case_predicate_context_gen ci.(ci_ind) md id params rawp.(Ast.puinst) (map decl_name cache)).
  destruct (certify_predicate_context wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    Γ hwΓ ci.(ci_ind) md id rawp.(Ast.puinst) params cache hd hu typedParams cached)
    as [hwΔ|]; [|exact None].
  destruct (infer (Γ ,,, Δ) hwΔ rawp.(Ast.preturn)) as [inferredret|]; [|exact None].
  destruct (expose_sort wfΣ hInj normalize head_fuel inferredret) as [[ret [ps [hret readret]]]|]; [|exact None].
  pose (p := {| puinst := rawp.(Ast.puinst); pparams := params; pcontext := cache;
    preturn := ret; psort := ps; pindices := List.skipn ci.(ci_npar) args |}).
  destruct (check_case_shape (Σ := Σ) ci p md id) as [shape|]; [|exact None].
  pose (tel := ind_telescope md id p.(puinst)).
  assert (hwTel : wf_local Σ (Γ ,,, List.rev (List.rev tel))).
  { rw List.rev_involutive. exact (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ hd
      (recovery_case_instance ci p p.(psort) md id p.(pindices) shape)).1. }
  pose (certificates := All_app_inv (metadata_result (Σ := Σ) Γ) params
    (List.skipn ci.(ci_npar) args) (argument_certificates typedParams) (All_skipn headarguments)).
  destruct (check_argument_certificates wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    #|tel| Γ hwΓ (List.rev tel) hwTel (p.(pparams) ++ p.(pindices)) certificates)
    as [typedArgs|]; [|exact None].
  assert (hInd : typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tSort id.(ind_sort)@[p.(puinst)])).
  { eapply type_Ind; [exact hwΓ|exact hd|exact
      (recovery_case_instance ci p p.(psort) md id p.(pindices) shape)|exact typedArgs]. }
  destruct (check_metadata_inferred wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    hInd (existT _ I hc)) as [checkedc|]; [|exact None].
  pose (predctx := case_predicate_context ci.(ci_ind) md id p).
  destruct (recover_typed_branches Γ hwΓ ci md id p (case_motive predctx p) 0
    id.(ind_ctors) rawbrs (recovered_constructor_context_certificates wfΣ (p := p) hwΓ hd hu typedParams)
    (declared_branch_type_checker wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      Γ hwΓ ci.(ci_ind) md id p typedParams hu hret))
    as [[brs [readbrs typedBrs]]|]; [|exact None].
  destruct (decide_reflected (wf_branchesP id brs)) as [wfBrs|invalid]; [|exact None].
  assert (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort)
    md id p.(pindices) predctx).
  { destruct shape. constructor; assumption. }
  refine (Some (existT _ (tCase ci p c brs) (existT _ (case_type predctx p p.(pindices) c) (_, _)))).
  - refine (type_Case Σ Γ ci p c brs p.(pindices) p.(psort) md id hd _ checkedc side _ _).
    + exact hret.
    + now constructor.
    + exact (case_type_sorting (wfΣ := wfΣ) (p := p) hd hret side checkedc).
  - apply adapt_case; [reflexivity|exact names|exact readparams|exact readret|exact readc|exact readbrs].
Defined.

Definition definition_readback (d : TemplateBasicAst.def Ast.term) (d' : TemplateBasicAst.def Ast.term) :=
  (TemplateBasicAst.dname d = TemplateBasicAst.dname d') *
  ((TemplateBasicAst.rarg d = TemplateBasicAst.rarg d') *
   (template_adaptation (TemplateBasicAst.dtype d) (TemplateBasicAst.dtype d') *
    template_adaptation (TemplateBasicAst.dbody d) (TemplateBasicAst.dbody d'))).
Definition translate_definition (d : def sort term) : TemplateBasicAst.def Ast.term :=
  {| TemplateBasicAst.dname := d.(dname); TemplateBasicAst.dtype := trans d.(dtype);
     TemplateBasicAst.dbody := trans d.(dbody); TemplateBasicAst.rarg := d.(rarg) |}.

Definition definition_type_readback (raw : TemplateBasicAst.def Ast.term) (d : def sort term) :=
  (TemplateBasicAst.dname raw = d.(dname)) *
  ((TemplateBasicAst.rarg raw = d.(rarg)) *
    template_adaptation (TemplateBasicAst.dtype raw) (trans d.(dtype))).

Fixpoint recover_definition_types Γ (hwΓ : wf_local Σ Γ) raws :
    option ({ds : mfixpoint & All2 definition_type_readback raws ds *
      All (on_def_type (lift_typing1 (typing Σ)) Γ) ds}).
Proof.
  destruct raws as [|raw raws].
  - refine (Some (existT _ [] (_, _))); constructor.
  - destruct (infer Γ hwΓ raw.(TemplateBasicAst.dtype)) as [inferred|]; [|exact None].
    destruct (expose_sort wfΣ hInj normalize head_fuel inferred) as [[A [s [hA readA]]]|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort s) raw.(TemplateBasicAst.dname).(binder_relevance))
      as [rel|invalid]; [|exact None].
    destruct (recover_definition_types Γ hwΓ raws) as [[ds [tail typed]]|]; [|exact None].
    refine (Some (existT _ ({| dname := raw.(TemplateBasicAst.dname); dtype := A;
      dsort := s; dbody := tRel 0; rarg := raw.(TemplateBasicAst.rarg) |} :: ds) (_, _))).
    + constructor; [exact (eq_refl, (eq_refl, readA))|exact tail].
    + constructor; [exact (recovered_assumption hA rel)|exact typed].
Defined.

Fixpoint recover_definition_bodies Γ (hwΓ : wf_local Σ Γ) Ξ (hwΞ : wf_local Σ (Γ ,,, Ξ))
    raws ds (types : All2 definition_type_readback raws ds)
    (typed : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds) {struct types} :
    option ({out : mfixpoint & All2 definition_readback raws (map translate_definition out) *
      (All2 recursive_signature ds out *
        (All (on_def_type (lift_typing1 (typing Σ)) Γ) out *
         All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) out))}).
Proof.
  destruct types as [|raw d raws ds [names [arguments readA]] tail].
  - refine (Some (existT _ [] (_, (_, (_, _))))); constructor.
  - destruct (recursive_types_split d ds typed) as [typedHead typedTail].
    pose (hA := recursive_lifted_type wfΣ hwΞ typedHead).
    destruct (infer (Γ ,,, Ξ) hwΞ raw.(TemplateBasicAst.dbody)) as [[body [A [ht readbody]]]|]; [|exact None].
    destruct (check_metadata_inferred wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      hA (existT _ A ht)) as [hb|]; [|exact None].
    destruct (recover_definition_bodies Γ hwΓ Ξ hwΞ raws ds tail typedTail)
      as [[out [readout [same [outTypes outBodies]]]]|]; [|exact None].
    refine (Some (existT _ ({| dname := d.(dname); dtype := d.(dtype); dsort := d.(dsort);
      dbody := body; rarg := d.(rarg) |} :: out) (_, (_, (_, _))))).
    + constructor; [exact (names, (arguments, (readA, readbody)))|exact readout].
    + constructor; [repeat split; reflexivity|exact same].
    + constructor; [exact typedHead|exact outTypes].
    + constructor; [exact (recovered_body hA (recursive_declaration_relevance typedHead) hb)|exact outBodies].
Defined.

Definition infer_recursive (guard_decision : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
    Γ (hwΓ : wf_local Σ Γ) kind raws n :
    option (inferred_term (Σ := Σ) Γ
      (match kind with Fix => Ast.tFix raws n | CoFix => Ast.tCoFix raws n end)).
Proof.
  destruct (recover_definition_types Γ hwΓ raws) as [[ds [types typed]]|]; [|exact None].
  pose (hwΞ := recursive_context_certificate wfΣ Γ ds typed hwΓ).
  destruct (recover_definition_bodies Γ hwΓ (fix_context ds) hwΞ raws ds types typed)
    as [[out [readback [same [outTypes outBodies]]]]|]; [|exact None].
  assert (bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ) out).
  { now rw -(recursive_signature_context ds out same). }
  destruct (guard_decision kind Γ out) as [guarded|invalid]; [|exact None].
  refine (from_some (nth_error out n) _). intros d lookup.
  destruct kind.
  - refine (when_verified (wf_fixpoint Σ out) _). intro valid.
    refine (Some (existT _ (tFix out n) (existT _ d.(dtype) (_, _)))).
    + now eapply type_Fix.
    + now apply adapt_fix.
  - refine (when_verified (wf_cofixpoint Σ out) _). intro valid.
    refine (Some (existT _ (tCoFix out n) (existT _ d.(dtype) (_, _)))).
    + now eapply type_CoFix.
    + now apply adapt_cofix.
Defined.
End CompoundSearch.

Section TemplateSearch.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hApp : CertifiedNeutralAppComparison Σ)
  (normalize : normalization_function (Σ := Σ)) (conversion_budget head_fuel : nat).
Context (guard_decision : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Local Abbreviation E := (expose_sort wfΣ hInj normalize head_fuel).
Local Abbreviation C := (check_inferred wfΣ hInj hNorm hApp normalize conversion_budget head_fuel).

Fixpoint infer_template (fuel : nat) Γ (hwΓ : wf_local Σ Γ) raw {struct fuel} :
    option (inferred_term (Σ := Σ) Γ raw).
Proof.
  destruct fuel as [|fuel]; [exact None|].
  pose (I := infer_template fuel).
  refine (match raw as raw0 return option (inferred_term (Σ := Σ) Γ raw0) with
  | Ast.tRel n => _
  | Ast.tSort s => _
  | Ast.tProd na rawA rawB => _
  | Ast.tLambda na rawA rawb => _
  | Ast.tLetIn na rawb rawA rawbody => _
  | Ast.tCast rawt kind rawA => _
  | Ast.tApp rawf rawargs => _
  | Ast.tConst c u => _
  | Ast.tInd ind u => _
  | Ast.tConstruct ind k u => _
  | Ast.tProj p rawc => _
  | Ast.tCase ci p c brs => _
  | Ast.tFix ds n => _
  | Ast.tCoFix ds n => _
  | _ => None end).
  - refine (from_some (nth_error Γ n) _). intros d lookup.
    refine (Some (existT _ (tRel n) (existT _ (lift0 (S n) d.(decl_type)) (_, adapt_refl _)))).
    now eapply type_Rel.
  - destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [valid|invalid]; [|exact None].
    refine (Some (existT _ (tSort s) (existT _ (tSort (Sort.super s)) (_, adapt_refl _)))).
    now apply type_Sort.
  - destruct (I Γ hwΓ rawA) as [inferredA|]; [|exact None].
    destruct (E inferredA) as [[A [sA [hA readA]]]|]; [|exact None].
    destruct (I Γ hwΓ rawt) as [inferredt|]; [|exact None].
    destruct (C hA inferredt) as [[t [ht readt]]|]; [|exact None].
    refine (Some (existT _ t (existT _ A (ht, _)))). now apply adapt_cast.
  - destruct (I Γ hwΓ rawA) as [inferredA|]; [|exact None].
    destruct (E inferredA) as [[A [sA [hA readA]]]|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sA) na.(binder_relevance)) as [rel|invalid]; [|exact None].
    pose proof (hdecl := recovered_assumption hA rel).
    pose proof (hw' := localenv_cons_abs hwΓ hdecl).
    destruct (I (Γ ,, vass na sA A) hw' rawB) as [inferredB|]; [|exact None].
    destruct (E inferredB) as [[B [sB [hB readB]]]|]; [|exact None].
    refine (Some (existT _ (tProd na sA sB A B)
      (existT _ (tSort (Sort.sort_of_product sA sB)) (_, _)))).
    + now apply type_Prod.
    + now apply adapt_prod.
  - destruct (I Γ hwΓ rawA) as [inferredA|]; [|exact None].
    destruct (E inferredA) as [[A [sA [hA readA]]]|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sA) na.(binder_relevance)) as [rel|invalid]; [|exact None].
    pose proof (hdecl := recovered_assumption hA rel).
    pose proof (hw' := localenv_cons_abs hwΓ hdecl).
    destruct (I (Γ ,, vass na sA A) hw' rawb) as [[b [B [hb readb]]]|]; [|exact None].
    destruct (computed_assigned_sort wfΣ hInj normalize head_fuel hb) as [[sB hB]|]; [|exact None].
    refine (Some (existT _ (tLambda na sA sB A B b) (existT _ (tProd na sA sB A B) (_, _)))).
    + now apply type_Lambda.
    + now apply adapt_lambda.
  - destruct (I Γ hwΓ rawA) as [inferredA|]; [|exact None].
    destruct (E inferredA) as [[A [sd [hA readA]]]|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sd) na.(binder_relevance)) as [rel|invalid]; [|exact None].
    destruct (I Γ hwΓ rawb) as [inferredb|]; [|exact None].
    destruct (C hA inferredb) as [[b [hb readb]]|]; [|exact None].
    pose proof (hdecl := recovered_definition hA rel hb).
    pose proof (hw' := localenv_cons_def hwΓ hdecl).
    destruct (I (Γ ,, vdef na sd b A) hw' rawbody) as [[body [B [hbody readbody]]]|]; [|exact None].
    destruct (computed_assigned_sort wfΣ hInj normalize head_fuel hbody) as [[sB hB]|]; [|exact None].
    refine (Some (existT _ (tLetIn na sd b A body B) (existT _ (subst0 [b] B) (_, _)))).
    + now eapply type_LetIn.
    + now apply adapt_let.
  - exact (infer_application wfΣ hInj hNorm hApp normalize conversion_budget head_fuel I Γ hwΓ rawf rawargs).
  - refine (from_some (lookup_constant Σ c) _). intros decl lookup.
    assert (hd : declared_constant Σ c decl).
    { apply declared_constant_from_gen. now apply lookup_constant_declared_gen. }
    destruct (instance_dec (Σ := Σ) decl.(cst_universes) u) as [hu|invalid]; [|exact None].
    refine (Some (existT _ (tConst c u) (existT _ decl.(cst_type)@[u] (_, adapt_refl _)))).
    now eapply type_Const.
  - destruct (infer_saturated_application wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      I Γ hwΓ (Ast.tInd ind u) []) as [saturated|].
    + exact (Some saturated).
    + exact (infer_inductive_head wfΣ hInj hNorm hApp normalize conversion_budget head_fuel I Γ hwΓ ind u).
  - destruct (infer_saturated_application wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      I Γ hwΓ (Ast.tConstruct ind k u) []) as [saturated|].
    + exact (Some saturated).
    + exact (infer_constructor_head wfΣ hInj hNorm hApp normalize conversion_budget head_fuel I Γ hwΓ ind k u).
  - exact (infer_case wfΣ hInj hNorm hApp normalize conversion_budget head_fuel I Γ hwΓ ci p c brs).
  - exact (infer_projection wfΣ hInj hNorm hApp normalize conversion_budget head_fuel I Γ hwΓ p rawc).
  - exact (infer_recursive wfΣ hInj hNorm hApp normalize conversion_budget head_fuel I guard_decision Γ hwΓ Fix ds n).
  - exact (infer_recursive wfΣ hInj hNorm hApp normalize conversion_budget head_fuel I guard_decision Γ hwΓ CoFix ds n).
Defined.
End TemplateSearch.

Section SearchInterface.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hApp : CertifiedNeutralAppComparison Σ)
  (normalize : normalization_function (Σ := Σ)) (conversion_budget head_fuel : nat).
Context (guard_decision : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** Fuel bounds annotation search and metadata validation. [None] is an
    unsuccessful search; it is not a certificate of untypability. *)
Definition check_template fuel {Γ} (hwΓ : wf_local Σ Γ) raw {A s}
    (expected : typing Σ Γ A (tSort s)) : option (checked_term (Σ := Σ) Γ raw A) :=
  match infer_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guard_decision fuel Γ hwΓ raw with
  | Some inferred => check_inferred wfΣ hInj hNorm hApp normalize conversion_budget head_fuel expected inferred
  | None => None
  end.

Definition inferred_annotations {Γ raw} (result : inferred_term (Σ := Σ) Γ raw) : term := result.π1.
Definition inferred_annotations_type {Γ raw} (result : inferred_term (Σ := Σ) Γ raw) : term := result.π2.π1.

Theorem inference_search_sound fuel Γ (hwΓ : wf_local Σ Γ) raw result :
    infer_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guard_decision fuel Γ hwΓ raw = Some result ->
    typing Σ Γ (inferred_annotations result) (inferred_annotations_type result) *
    template_adaptation raw (trans (inferred_annotations result)).
Proof. intros _. exact result.π2.π2. Qed.

Theorem checking_search_sound fuel Γ (hwΓ : wf_local Σ Γ) raw A s
    (expected : typing Σ Γ A (tSort s)) result :
    check_template fuel hwΓ raw expected = Some result ->
    typing Σ Γ result.π1 A * template_adaptation raw (trans result.π1).
Proof. intros _. exact result.π2. Qed.

Definition search_for_conversion (fuel : nat) Γ (hwΓ : wf_local Σ Γ) raw A s
    (expected : typing Σ Γ A (tSort s)) :
    option ({adapted : Ast.term & template_adaptation raw adapted * typed_translation (Σ := Σ) Γ A adapted}).
Proof.
  destruct (check_template fuel hwΓ raw expected) as [[t [ht readback]]|]; [|exact None].
  exact (Some (existT _ (trans t) (readback, translate_typed ht))).
Defined.
End SearchInterface.
