(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes UniversesDec uGraph.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedSpine PCUICConversionBoundary PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionChain PCUICWfUniverses PCUICCtxInst PCUICAnnotatedTypingBoundary PCUICPrimitiveFree PCUICSubstitution PCUICSubslet PCUICEquality PCUICCases PCUICAnnotatedProjection PCUICGlobalEnv PCUICCaseInstantiation PCUICLiftSubst PCUICContextSubst PCUICSize.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp PCUICWeakeningTyp PCUICContextConversionTyp PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal PCUICNormalInjectivity PCUICComputationalNormalComparison PCUICNormalComparisonInduction PCUICNormalCertificate PCUICAlphaCase PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require TemplateBidirectional PCUICCaseParameters.
From MetaRocq.PCUIC Require PCUICIndProjCheck.
From MetaRocq.SafeChecker Require PCUICSafeConversion PCUICSafeConversionComplete PCUICCertifiedHeadExposure TemplateCaseTyping TemplateRecursiveTyping.
From Equations.Prop Require DepElim.
From Stdlib Require ssreflect ssrbool.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From Equations Require Equations.

(** * PCUICCacheArguments *)
(** Typing predicate for cache-head reducers. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedSpine PCUICConversionBoundary PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionChain PCUICWfUniverses PCUICCtxInst PCUICAnnotatedTypingBoundary.
Import PCUICClosedTyp.
Import PCUICDeepNormal PCUICNormalInjectivity PCUICComputationalNormalComparison.
Import TemplateBidirectional PCUICCaseParameters.
Import DepElim.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section CacheArguments.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

(** The pass runs on terms that have SOME type. The type is never computed
    here: the hypothesis only justifies the reducer's termination. *)
Definition typed_term Γ t : Prop := ∥ ∑ T, Σ ⨾ Γ ⊢ t : T ∥.

End CacheArguments.

(** * TemplateAnnotationSearch *)
Set Default Goal Selector "1".
Import PCUICPrimitiveFree.
Import PCUICIndProjCheck PCUICCaseParameters.
Import PCUICNormalComparisonInduction.
(** * Shared principal typing and metadata lemmas for direct Template checking *)
Import utils.
Import config BasicAst Universes UniversesDec uGraph.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICWfUniverses PCUICCtxInst PCUICSubstitution PCUICSubslet PCUICEquality PCUICCases PCUICAnnotatedProjection PCUICGlobalEnv.
Import PCUICAnnotatedTypingUnique PCUICConversionChain.
Import PCUICCaseInstantiation PCUICLiftSubst PCUICContextSubst.
Import PCUICSize.
Import PCUICWeakeningTyp PCUICContextConversionTyp PCUICRenameTyp PCUICClosedTyp.
Import PCUICDeepNormal PCUICNormalInjectivity PCUICNormalCertificate PCUICComputationalNormalComparison.
Import PCUICAlphaCase PCUICComputationalNormalCertification.
Import PCUICSafeConversion PCUICSafeConversionComplete PCUICCertifiedHeadExposure TemplateBidirectional TemplateCaseTyping TemplateRecursiveTyping.
Import PCUICToTemplate.
Import Equations.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Combining squashed certificates without destructing them in the caller's
    context: the [sq] tactic has to CLEAR a hypothesis to case it, which fails
    once a local definition mentions it, and in this file many do. *)
Definition sq2 {A B C : Type} (f : A -> B -> C) (a : ∥ A ∥) (b : ∥ B ∥) : ∥ C ∥.
Proof. destruct a as [a]. destruct b as [b]. exact (sq (f a b)). Defined.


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
  | tUp _ s' _ => Some (tSort s')
  | tUpA T s' _ => Some (arity_up T s')
  | tNat ind _ => Some (tInd ind [] [])
  | tStr n _ _ => Some (PCUICEraseAnnotations.string_type n)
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
  | tPrim p => option_map (prim_type p) (primitive_constant Σ (prim_val_tag p))
  | _ => None
  end.

Section Principal.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma principal_type_complete {Γ t A} (ht : Σ ⨾ Γ ⊢ t : A) :
  { T : term & (principal_type Σ Γ t = Some T) * (Σ ⨾ Γ ⊢ t : T) }.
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
  - eexists. split; [now rw e|]. now eapply type_Prim.
  - exact (IHht1 wfΣ).
  - eexists. split; [reflexivity|]. now apply type_Up.
  - exact (IHht1 wfΣ).
  - exact (IHht1 wfΣ).
  - eexists. split; [reflexivity|]. eapply type_UpA; eassumption.
  - eexists. split;[reflexivity|]. eapply type_Nat with (view := view);
     first [eassumption|now apply wf_local_c_of_wf_local].
  - eexists. split; [reflexivity|]. eapply type_Str; eassumption.
Qed.

Definition principal_type_typing {Γ t A T} (ht : Σ ⨾ Γ ⊢ t : A)
    (computed : principal_type Σ Γ t = Some T) : Σ ⨾ Γ ⊢ t : T.
Proof.
  destruct (principal_type_complete ht) as [T' [eq ht']].
  rw computed in eq. inversion eq; subst. exact ht'.
Defined.
End Principal.

(** ** Certified head exposure and its typing transport. *)
Record annotated_head_exposure {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) : Type := {
  expose_annotated_head : forall Γ A, ∥ ∑ s : sort, typing Σ Γ A (tSort s) ∥ ->
    { u : term & ∥ exposed_head Σ Γ A u ∥ };
  reduce_cache_head : forall Γ t, typed_term (Σ := Σ) Γ t -> { u : term & whred Σ Γ t u } }.
Arguments expose_annotated_head {cf gc pc pst Σ} _ _ _ _.
Arguments reduce_cache_head {cf gc pc pst Σ} _ _ _ _.
Coercion expose_annotated_head : annotated_head_exposure >-> Funclass.

Section Exposure.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).

(** Retyping along an exposure, whose certificate carries the conversion at
    every sort of the exposed type. *)
Lemma transport_exposed_type {Γ t A A'}
    (ht : ∥ Σ ⨾ Γ ⊢ t : A ∥) (exposed : ∥ exposed_head Σ Γ A A' ∥) : ∥ Σ ⨾ Γ ⊢ t : A' ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h]. destruct exposed as [[convs _]].
  destruct (annotated_typing_boundary (wfΣ := w) h) as [s hA].
  destruct (convs s hA) as [_ conv].
  apply sq. eapply type_Conv; [exact h|exact (conv_typing w Γ  A A' (tSort s) conv).2|exact conv].
Qed.

(** ** Reading sorts from principal types and certified head exposure. *)
Definition is_type (Γ : context) (A : term) : Prop :=
  ∥ ∑ s : sort, Σ ⨾ Γ ⊢ A : tSort s ∥.

Definition is_type_of_typing {Γ t A} (ht : ∥ Σ ⨾ Γ ⊢ t : A ∥) : is_type Γ A :=
  sq2 (fun w h => annotated_typing_boundary (wfΣ := w) h) wfΣ ht.

Definition read_type_sort (Γ : context) (A : term) (hA : is_type Γ A) :
    option ({ s : sort & ∥ Σ ⨾ Γ ⊢ A : tSort s ∥ }).
Proof.
  refine (from_some (principal_type Σ Γ A) _). intros T reading.
  assert (hAT : ∥ typing Σ Γ A T ∥).
  { destruct wfΣ as [w]. destruct hA as [[s hs]].
    exact (sq (principal_type_typing w hs reading)). }
  assert (hT : is_type Γ T).
  { destruct wfΣ as [w]. destruct hAT as [h].
    exact (sq (annotated_typing_boundary (wfΣ := w) h)). }
  (* The exposure takes the typing witness propositionally. It does not need
     to read the sort of T before reducing it. *)
  destruct (normalize Γ T hT) as [u' exposed].
  refine (match u' as u0 return ∥ exposed_head Σ Γ T u0 ∥ ->
      option ({ s : sort & ∥ typing Σ Γ A (tSort s) ∥ }) with
  | tSort s => fun e =>
      Some (existT _ s (transport_exposed_type hAT e))
  | _ => fun _ => None
  end exposed).
Defined.

(** Read the assigned type's sort from its annotations. Typing boundaries are
    used only to justify that reading, never to choose the returned sort. *)
Definition computed_assigned_sort {Γ t A}
    (ht : ∥ Σ ⨾ Γ ⊢ t : A ∥) :
    option ({ s : sort & ∥ Σ ⨾ Γ ⊢ A : tSort s ∥ }) :=
  read_type_sort Γ A (is_type_of_typing ht).

Definition inferred_term (Γ : context) (raw : Ast.term) : Type :=
  { t : term & { A : term &
    ∥ (Σ ⨾ Γ ⊢ t : A) * template_adaptation raw (trans t) ∥ } }.

End Exposure.

Section Checking.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).

Definition checked_term (Γ : context) (raw : Ast.term) (A : term) : Type :=
  { t : term & ∥ (Σ ⨾ Γ ⊢ t : A) * template_adaptation raw (trans t) ∥ }.

Definition align_type_sort {Γ A s s'} (hA : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥)
    (hs' : wf_sort Σ s') (equal : normal_sort_eqb Σ s s' = true) :
    ∥ Σ ⨾ Γ ⊢ A : tSort s' ∥.
Proof.
  destruct wfΣ as [wfΣ']. destruct hA as [hA'].
  apply sq. eapply type_Conv; [exact hA'| |].
  - apply type_Sort; [exact (typing_wf_local hA')|exact hs'].
  - apply conv_Sort;
      [exact (typing_wf_local hA')|exact (typing_wf_sort wfΣ' hA')|exact hs'|].
    now apply normal_sort_eqb_spec.
Defined.

(** The sort a sort lives at, which is what the conversion checker is called
    with when two TYPES are compared. *)
Definition sort_of_sort {Γ A s} (hA : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
    ∥ Σ ⨾ Γ ⊢ tSort s : tSort (Sort.super s) ∥.
Proof.
  destruct wfΣ as [wfΣ']. destruct hA as [hA'].
  apply sq. apply type_Sort;
    [exact (typing_wf_local hA')|exact (typing_wf_sort wfΣ' hA')].
Defined.

(** Equality of the inferred and expected types succeeds without reduction or
    normalization. Otherwise sorts are exposed and the safe comparator checks
    conversion before constructing a type conversion. *)
Definition check_inferred {Γ raw A s} (expected : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥)
    (inferred : inferred_term (Σ := Σ) Γ raw) :
    option (checked_term Γ raw A).
Proof.
  destruct inferred as [t [I hpf]].
  destruct (Classes.eq_dec I A) as [same|different].
  - refine (Some (existT _ t _)). rw -same. exact hpf.
  - destruct (computed_assigned_sort wfΣ normalize
      (map_squash fst hpf)) as [[sI hI']|]; [|exact None].
    refine (when_verified (normal_sort_eqb Σ sI s) _). intro equal.
    (* the expected sort's well-formedness is DECIDED on the syntax, not read
       out of the expected typing: that typing is a proposition, so a proof
       taken from it would block every statement about this function from
       computing. *)
    destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [hs|invalid]; [|exact None].
    pose proof (hIA := align_type_sort hI' hs equal).
    destruct (isconv_term_view wfΣ hInj hHeads hNorm hComparison
      hIA expected (sort_of_sort expected)) as [conv|error no]; [|exact None].
    refine (Some (existT _ t _)).
    destruct hpf as [hpf]. destruct conv as [conv]. destruct expected as [expected'].
    exact (sq (type_Conv _ _ _ _ _ _ hpf.1 expected' conv, hpf.2)).
Defined.
End Checking.

(** The universe graph decides implication of constraints. Proofs of the graph
    specification are confined to the two certificate fields. *)
Section ConstraintDecision.
Import UnivLoopChecking.UnivLoopChecking UnivConstraintType.ConstraintType Clauses.FLS.

Definition computational_constraints_dec := valid_constraints_dec.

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
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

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
    (ha : Σ ⨾ Γ ⊢ arg : A) : wf_local Σ (Γ ,,, List.rev (subst_telescope [arg] 0 Δ)).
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

Section MetadataChecking.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).

Definition metadata_result Γ t := { A : term & ∥ typing Σ Γ t A ∥ }.

Definition check_metadata_inferred {Γ t A s} (expected : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥)
    (inferred : metadata_result Γ t) : option (∥ Σ ⨾ Γ ⊢ t : A ∥).
Proof.
  destruct inferred as [I ht].
  destruct (check_inferred wfΣ hInj hHeads hNorm hComparison normalize expected
    (existT _ t (existT _ I (map_squash (fun h => (h, adapt_refl _)) ht))))
    as [[t' hpf]|]; [|exact None].
  destruct (Classes.eq_dec t' t) as [same|different]; [|exact None].
  refine (Some _). rw -same. exact (map_squash fst hpf).
Defined.

Context (validate : forall Γ, ∥ wf_local Σ Γ ∥ -> forall t,
  option (metadata_result Γ t)).
End MetadataChecking.

Lemma typed_inductive_arguments {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ind u args T md id}
    (declared : declared_inductive Σ ind md id) (typed : Σ ⨾ Γ ⊢ tInd ind u args : T) :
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
  - exact (IHtyped1 wfΣ _ _ declared).
  - exact (IHtyped1 wfΣ _ _ declared).
Qed.

Section MetadataFamilies.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).
Context (validate : forall Γ, ∥ wf_local Σ Γ ∥ -> forall t,
  option (metadata_result (Σ := Σ) Γ t)).
Local Abbreviation checked :=
  (check_metadata_inferred wfΣ hInj hHeads hNorm hComparison normalize).

Definition metadata_branch_condition Γ ci p ps md id ptm i cd br :=
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) *
  let cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd in
  (wf_local Σ (Γ ,,, cbty.1) *
   (typing Σ (Γ ,,, cbty.1) br.(bbody) cbty.2 * typing Σ (Γ ,,, cbty.1) cbty.2 (tSort ps))).
End MetadataFamilies.

Section KernelMetadataSearch.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).
(** The kernel's guard predicate is abstract. A checker must receive a decision
    procedure for that predicate, as it receives a certified normalizer. *)
Context (guard_decision : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Local Abbreviation C := (check_metadata_inferred wfΣ hInj hHeads hNorm hComparison normalize).
End KernelMetadataSearch.

Section CompoundSearch.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).
Context (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
  option (inferred_term (Σ := Σ) Γ raw)).
Context (validate : forall Γ, ∥ wf_local Σ Γ ∥ -> forall t,
  option (metadata_result (Σ := Σ) Γ t)).

Definition definition_readback (d : TemplateBasicAst.def Ast.term) (d' : TemplateBasicAst.def Ast.term) :=
  (TemplateBasicAst.dname d = TemplateBasicAst.dname d') *
  ((TemplateBasicAst.rarg d = TemplateBasicAst.rarg d') *
   (template_adaptation (TemplateBasicAst.dtype d) (TemplateBasicAst.dtype d') *
    template_adaptation (TemplateBasicAst.dbody d) (TemplateBasicAst.dbody d'))).
Definition translate_definition (d : def sort term) : TemplateBasicAst.def Ast.term :=
  {| TemplateBasicAst.dname := d.(dname); TemplateBasicAst.dtype := trans d.(dtype);
     TemplateBasicAst.dbody := trans d.(dbody); TemplateBasicAst.rarg := d.(rarg) |}.
End CompoundSearch.

Section TemplateSearch.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).
Context (guard_decision : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Abbreviation C := (check_inferred wfΣ hInj hHeads hNorm hComparison normalize).
End TemplateSearch.
