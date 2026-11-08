(* Distributed under the terms of the MIT license. *)
(** * Structural checking of Template syntax

    The core checks variables, sorts, products, lambdas, let-bindings,
    constants and application spines. All computational terms are Template
    terms. PCUIC witnesses are
    used only in propositions proving soundness and definedness.

    A successful recursive inference precedes every head exposure. Argument
    conversion compares an inferred type with an already sorted domain.
    Unsupported constructors are rejected by this fragment; this is not yet
    the replacement for the environment checker. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst UniversesDec Universes Reflect.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAlphaAdmissible
  PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionSimulations
  TemplateConversionSplitTotality TemplateAnnotationSearch
  TemplateDirectConversionModel TemplateConversionBackend TemplateConversionEnvironmentModel.
From MetaRocq.SafeChecker Require TemplateConversionCumulSound.
From MetaRocq.PCUIC Require Import PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require PCUICChainCollapse PCUICRaiseJoin.
From MetaRocq.PCUIC.Syntax Require PCUICLiftSubst.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningTyp.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.
Module T := Ast.
Module E := Ast.Env.
Module TB := TemplateBasicAst.

(** The outer recursion is structural and has no budget. With certified
    metadata, [None] rejects this fragment, including unsupported syntax.
    Partiality in the generic interface belongs to the imported operations. *)
Definition direct_bind {X Y} (p : partial (option X))
    (k : X -> partial (option Y)) : partial (option Y) :=
  p_bind p (fun answer => match answer with Some x => k x | None => p_ret None end).
Local Notation "'let*' x ':=' p 'in' q" :=
  (direct_bind p (fun x => q)) (at level 10, x pattern, p at level 100, q at level 200).

Definition direct_head declarations universes
    `{backend : template_split_backend declarations universes} Γ A :=
  template_backend_run declarations universes (split_local (request_whnf Γ A)).

(** Instance checking consumes universe metadata only. The graph decision
    already used by annotation search is independent of recovery and returns
    a definite answer, including for inconsistent ambient constraints. *)
Definition direct_prepared_instanceb (levels : LevelSet.t) (prepared : prepared_universes)
    : universes_decl -> Instance.t -> bool :=
  let check_constraints := prepared_constraints_dec prepared in
  fun univs u => match univs with
  | Monomorphic_ctx => Nat.eqb #|u| 0
  | Polymorphic_ctx (names, required) =>
      forallb (fun l => LevelSet.subset (Universe.levels l) levels) u &&
      Nat.eqb #|u| #|names| &&
      (if check_constraints (subst_instance_cstrs u required)
       then true else false)
  end.

Definition direct_instanceb levels constraints :=
  direct_prepared_instanceb levels (prepare_universes constraints).

Lemma direct_instanceb_spec {cf : checker_flags} levels constraints univs u :
  direct_instanceb levels constraints univs u = true <->
    @consistent_instance cf levels constraints univs u.
Proof.
  unfold direct_instanceb, direct_prepared_instanceb, consistent_instance. destruct univs as [|[names required]].
  - apply Nat.eqb_eq.
  - rw !Bool.andb_true_iff Nat.eqb_eq.
    destruct (prepared_constraints_dec (prepare_universes constraints) (subst_instance_cstrs u required));
      cbn; intuition congruence.
Qed.

Definition direct_constant declarations
    (valid_instance : universes_decl -> Instance.t -> bool) kn inst : partial (option T.term) :=
  p_ret (match template_lookup declarations kn with
  | Some (E.ConstantDecl cb) =>
      if valid_instance cb.(E.cst_universes) inst
      then Some (subst_instance inst cb.(E.cst_type)) else None
  | _ => None
  end).

Definition direct_sort declarations universes
    `{backend : template_split_backend declarations universes} Γ (inferred : partial (option T.term)) :
    partial (option sort) :=
  let* A := inferred in
  let* H := direct_head declarations universes Γ A in
  p_ret (match H with T.tSort s => Some s | _ => None end).

Definition direct_check declarations universes
    `{backend : template_split_backend declarations universes} Γ
    (inferred : partial (option T.term)) A : partial (option unit) :=
  let* B := inferred in
  let* HB := direct_head declarations universes Γ B in
  let* HA := direct_head declarations universes Γ A in
  match HB, HA with
  | T.tSort b, T.tSort a =>
      (** Two sorts compare at Cumul: the checked term is lifted (note 26). *)
      p_ret (match universes.(template_sort_leq) b a with Some true => Some tt | _ => None end)
  | _, _ =>
      let* answer := infer_template_backend_conversion declarations universes Γ B A in
      p_ret (if answer then Some tt else None)
  end.

Definition direct_product declarations universes
    `{backend : template_split_backend declarations universes} Γ na A
    (domain : partial (option T.term))
    (codomain : unit -> partial (option T.term)) : partial (option T.term) :=
  let* sa := direct_sort declarations universes Γ domain in
  if eqb (relevance_of_sort sa) na.(binder_relevance) then
    let* sb := direct_sort declarations universes (E.vass na A :: Γ) (codomain tt) in
    p_ret (Some (T.tSort (Sort.sort_of_product sa sb)))
  else p_ret None.

Definition direct_application declarations universes
    `{backend : template_split_backend declarations universes} Γ
    (function_type : partial (option T.term))
    (argument : T.term -> partial (option unit)) : partial (option T.term) :=
  let* F := function_type in
  let* H := direct_head declarations universes Γ F in
  match H with
  | T.tProd _ A B =>
      let* _ := argument A in
      (** The argument itself is needed for dependent substitution, so the
          spine worker below supplies it after the premise has been checked. *)
      p_ret (Some B)
  | _ => p_ret None
  end.

Definition direct_lambda declarations universes
    `{backend : template_split_backend declarations universes} Γ na A
    (domain : partial (option T.term))
    (body : unit -> partial (option T.term)) : partial (option T.term) :=
  let* sa := direct_sort declarations universes Γ domain in
  if eqb (relevance_of_sort sa) na.(binder_relevance) then
    let* B := body tt in p_ret (Some (T.tProd na A B))
  else p_ret None.

Definition direct_let declarations universes
    `{backend : template_split_backend declarations universes} Γ (na : aname) b A
    (declared_type : partial (option T.term))
    (bound : T.term -> partial (option unit))
    (body : unit -> partial (option T.term)) : partial (option T.term) :=
  let* s := direct_sort declarations universes Γ declared_type in
  if eqb (relevance_of_sort s) na.(binder_relevance) then
    let* _ := bound A in
    let* B := body tt in p_ret (Some (T.subst0 [b] B))
  else p_ret None.

Definition direct_apply declarations universes
    `{backend : template_split_backend declarations universes} Γ a
    (function_type : partial (option T.term))
    (argument : T.term -> partial (option unit)) : partial (option T.term) :=
  let* B := direct_application declarations universes Γ function_type argument in
  p_ret (Some (T.subst0 [a] B)).

Fixpoint direct_spine declarations universes
    `{backend : template_split_backend declarations universes} Γ
    (arguments : list (T.term * (T.term -> partial (option unit))))
    (function_type : partial (option T.term)) : partial (option T.term) :=
  match arguments with
  | [] => function_type
  | (a, inferred) :: rest =>
      direct_spine declarations universes Γ rest
        (direct_apply declarations universes Γ a function_type inferred)
  end.

(** Term directed checks (TO_REVIEW note 63). A checked abstraction
    exposes the head of the expected type; at a product it converts its
    annotation with the domain and checks its body against the codomain,
    otherwise it falls back. A checked let checks its bound term against its
    annotation and its body against the weakened expected type. Neither
    ever eta expands. *)
Definition direct_check_lambda declarations universes
    `{backend : template_split_backend declarations universes} Γ (na : aname) D
    (domain : partial (option T.term))
    (body : T.Env.context -> T.term -> partial (option unit))
    (fallback : T.term -> partial (option unit)) (A : T.term) : partial (option unit) :=
  let* H := direct_head declarations universes Γ A in
  match H with
  | T.tProd _ E B =>
      let* s := direct_sort declarations universes Γ domain in
      if eqb (relevance_of_sort s) na.(binder_relevance) then
        let* same := infer_template_backend_conversion declarations universes Γ D E in
        if same then body (T.Env.vass na D :: Γ) B else p_ret None
      else p_ret None
  | _ => fallback A
  end.

Definition direct_check_let declarations universes
    `{backend : template_split_backend declarations universes} Γ (na : aname) b D
    (declared_type : partial (option T.term))
    (bound : T.term -> partial (option unit))
    (body : T.Env.context -> T.term -> partial (option unit)) (A : T.term) : partial (option unit) :=
  let* s := direct_sort declarations universes Γ declared_type in
  if eqb (relevance_of_sort s) na.(binder_relevance) then
    let* _ := bound D in body (T.Env.vdef na b D :: Γ) (T.lift0 1 A)
  else p_ret None.

Section Algorithm.
Context (declarations : E.global_declarations) (universes : template_universe_comparison)
    (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool).

Context `{backend : template_split_backend declarations universes}.

(** Primitive literals.  A scalar literal has the type registered in the
    retroknowledge; an array literal additionally checks its universe, its
    element type, its default and its values. *)
Definition direct_scalar_literal (registered : option kername) : partial (option T.term) :=
  p_ret (match registered with
    | Some c => match template_lookup declarations c with
        | Some (E.ConstantDecl _) => Some (T.tConst c [])
        | _ => None end
    | None => None end).

Fixpoint direct_check_all (values : list (T.term -> partial (option unit))) (A : T.term) :
    partial (option unit) :=
  match values with
  | [] => p_ret (Some tt)
  | v :: vs => direct_bind (v A) (fun _ => direct_check_all vs A)
  end.

Definition direct_array_literal (u : Universe.t) (A : T.term)
    (typeof : T.term -> partial (option unit)) (default : T.term -> partial (option unit))
    (values : list (T.term -> partial (option unit))) : partial (option T.term) :=
  match universes.(template_retroknowledge).(MetaRocq.Common.Environment.Retroknowledge.retro_array) with
  | None => p_ret None
  | Some c =>
      match template_lookup declarations c with
      | Some (E.ConstantDecl _) =>
      if valid_sort (sType u) then
        direct_bind (typeof (T.tSort (sType u))) (fun _ =>
        direct_bind (default A) (fun _ =>
        direct_bind (direct_check_all values A) (fun _ =>
        p_ret (Some (T.mkApps (T.tConst c [u]) [A])))))
      else p_ret None
      | _ => p_ret None
      end
  end.

Fixpoint template_direct_infer (raw : T.term) (Γ : E.context) : partial (option T.term) :=
  match raw with
  | T.tRel n => p_ret (option_map (fun d => T.lift0 (S n) d.(TB.decl_type)) (nth_error Γ n))
  | T.tSort s => p_ret (if valid_sort s then Some (T.tSort (Sort.super s)) else None)
  | T.tProd na A B =>
      direct_product declarations universes Γ na A (template_direct_infer A Γ)
        (fun _ => template_direct_infer B (E.vass na A :: Γ))
  | T.tLambda na A b =>
      direct_lambda declarations universes Γ na A (template_direct_infer A Γ)
        (fun _ => template_direct_infer b (E.vass na A :: Γ))
  | T.tLetIn na b A t =>
      direct_let declarations universes Γ na b A (template_direct_infer A Γ)
        (direct_check declarations universes Γ (template_direct_infer b Γ))
        (fun _ => template_direct_infer t (E.vdef na b A :: Γ))
  | T.tConst kn inst => direct_constant declarations valid_instance kn inst
  | T.tApp f args =>
      (** Erasures use nonempty, flattened applications. *)
      if T.isApp f then p_ret None else
      match args with
      | [] => p_ret None
      | _ :: _ => direct_spine declarations universes Γ
          (map (fun a => (a, direct_check declarations universes Γ (template_direct_infer a Γ))) args)
          (template_direct_infer f Γ)
      end
  | T.tInt _ => direct_scalar_literal universes.(template_retroknowledge).(MetaRocq.Common.Environment.Retroknowledge.retro_int63)
  | T.tFloat _ => direct_scalar_literal universes.(template_retroknowledge).(MetaRocq.Common.Environment.Retroknowledge.retro_float64)
  | T.tString _ => direct_scalar_literal universes.(template_retroknowledge).(MetaRocq.Common.Environment.Retroknowledge.retro_string)
  | T.tArray u xs d A =>
      direct_array_literal u A (direct_check declarations universes Γ (template_direct_infer A Γ))
        (direct_check declarations universes Γ (template_direct_infer d Γ))
        (map (fun x => direct_check declarations universes Γ (template_direct_infer x Γ)) xs)
  | _ => p_ret None
  end.
End Algorithm.

(** Generic execution facts keep proofs independent of partial-value
    implementation details. *)
Lemma direct_hasdef_unique {X} (p : partial X) x y : p ↦ x -> p ↦ y -> x = y.
Proof. intros [h hx] [_ hy]. rw -(hx h). exact (hy h). Qed.

Lemma direct_bind_some {X Y} (p : partial (option X)) k x (y : option Y) :
  p ↦ Some x -> k x ↦ y -> direct_bind p k ↦ y.
Proof. intros hp hk. exact (hasdef_bind _ _ _ _ _ _ hp hk). Qed.

Lemma direct_bind_none {X Y} (p : partial (option X)) (k : X -> partial (option Y)) :
  p ↦ None -> direct_bind p k ↦ None.
Proof. intro hp. unfold direct_bind. eapply hasdef_bind; [exact hp|apply hasdef_ret]. Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
    (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ)
    {declarations : E.global_declarations}
    `{signatures : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    (translated : direct_environment_contract Σ declarations signatures)
    (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation head := (direct_head declarations universes).
Local Abbreviation sort_of := (direct_sort declarations universes).
Local Abbreviation check := (direct_check declarations universes).

(** Certificates are squashed, including the annotated witnesses. No
    annotated term is part of an inference result. *)
Definition direct_inference_spec Γ raw result : Prop :=
  match result with
  | None => True
  | Some A => ∥ ∑ t T, typing Σ Γ t T * (trans t = raw) * (trans T = A) ∥
  end.

Definition direct_inference_correct Γ raw (inferred : partial (option T.term)) : Prop :=
  exists result, inferred ↦ result /\ direct_inference_spec Γ raw result.

(** The existing head totality theorem applies to every call made by the
    new checker once its preceding inference has succeeded. *)
Lemma direct_head_total Γ A s (sorted : typing Σ Γ A (tSort s)) :
  exists H, head (trans_local Γ) (trans A) ↦ Some (trans H) /\
    ∥ typing Σ Γ H (tSort s) * cumulSpec0 typing Σ Γ Conv A H (tSort s) ∥.
Proof using wfΣ hInj hNorm hComparison translated signatures backend conversion gc pc pst.
  exact (@direct_model_head_total cf gc pc pst Σ declarations backend conversion Γ A s sorted).
Qed.

Lemma direct_sort_correct Γ raw inferred
    (correct : direct_inference_correct Γ raw inferred) :
  exists result, sort_of (trans_local Γ) inferred ↦ result /\
    match result with
    | None => True
    | Some s => ∥ ∑ A, typing Σ Γ A (tSort s) * (trans A = raw) ∥
    end.
Proof.
  destruct correct as [[A|] [computed sound]].
  - destruct sound as [[t [X [[typed erased] type_erased]]]]. subst A raw.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
    destruct (direct_head_total _ _ _ sorted) as [H [exposed [[typedH converted]]]].
    destruct (trans H) eqn:shape;
      try solve [exists None; split; [eapply direct_bind_some; [exact computed|];
        eapply direct_bind_some; [exact exposed|apply hasdef_ret]|exact I]].
    apply template_trans_sort_inv in shape.
    exists (Some s0). split.
    + eapply direct_bind_some; [exact computed|].
      eapply direct_bind_some; [exact exposed|apply hasdef_ret].
    + apply sq. exists t. split; [|reflexivity]. rewrite -shape.
      eapply typing_source_surface_core; [|exact typedH].
      eapply type_Conv; [exact typed|exact typedH|exact converted].
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma direct_chain_surface_core Γ H s : typing Σ Γ H (tSort s) -> Chain Σ Γ H (source_surface_core H).
Proof.
  revert s. induction H; intros s0 h; try apply chain_nil.
  cbn [source_surface_core].
  destruct (PCUICConversionBoundary.inversion_tUp h) as [inner _].
  exact (chain_trans (PCUICRaiseJoin.lift_core_chain h) (IHterm _ inner)).
Qed.

Lemma direct_check_correct Γ raw inferred A s
    (sorted : typing Σ Γ A (tSort s))
    (correct : direct_inference_correct Γ raw inferred) :
  exists result, check (trans_local Γ) inferred (trans A) ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ t, typing Σ Γ t A * (trans t = raw) ∥
    end.
Proof using wfΣ hInj hNorm hComparison translated signatures backend conversion gc pc pst gcc.
  destruct correct as [[B|] [computed sound]].
  - destruct sound as [[t [X [[typed erased] type_erased]]]]. subst B raw.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sx sortedX].
    destruct (direct_head_total _ _ _ sortedX) as [HX [exposedX [[typedHX convX]]]].
    destruct (direct_head_total _ _ _ sorted) as [HA [exposedA [[typedHA convA]]]].
    assert (sorts : forall b a, trans HX = T.tSort b -> trans HA = T.tSort a ->
      exists result, check (trans_local Γ) inferred (trans A) ↦ result /\
        match result with None => True | Some _ => ∥ ∑ u, typing Σ Γ u A * (trans u = trans t) ∥ end).
    { intros b a eb ea.
      exists (match universes.(template_sort_leq) b a with Some true => Some tt | _ => None end). split.
      - eapply direct_bind_some; [exact computed|].
        eapply direct_bind_some; [exact exposedX|].
        eapply direct_bind_some; [exact exposedA|]. rewrite eb ea. apply hasdef_ret.
      - destruct (template_sort_leq _ b a) as [[]|] eqn:leq; try exact I.
        apply TemplateConversionCumulSound.template_sort_leq_sound in leq.
        apply template_trans_sort_inv in eb, ea.
        pose proof (typing_source_surface_core (PCUICChainCollapse.chain_retype wfΣ (chain_cons (sx; convX) (chain_nil Σ Γ HX)) typed) typedHX) as tb.
        rewrite eb in tb.
        destruct (source_surface_core_typing_sort typedHA) as [sa' ha]. rewrite ea in ha.
        pose proof (type_Up Σ Γ t b a tb (typing_sort_wf wfΣ ha) leq) as lifted.
        pose proof (chain_trans (chain_cons (s; convA) (chain_nil Σ Γ HA))
          (direct_chain_surface_core Γ HA s typedHA)) as cA.
        rewrite ea in cA.
        apply sq. exists (tUp b a t). split; [|reflexivity].
        exact (PCUICChainCollapse.chain_retype wfΣ (chain_sym cA) lifted). }
    destruct (@direct_model_types_total cf gc pc pst Σ declarations backend conversion _ _ _ _ _
      sortedX sorted) as [answer [compared agrees]].
    assert (other : forall HB HA', head (trans_local Γ) (trans X) ↦ Some HB ->
      head (trans_local Γ) (trans A) ↦ Some HA' ->
      (exists result, (let* answer := infer_template_backend_conversion declarations universes
          (trans_local Γ) (trans X) (trans A) in p_ret (if answer then Some tt else None)) ↦ result /\
        match result with None => True | Some _ => ∥ ∑ u, typing Σ Γ u A * (trans u = trans t) ∥ end)).
    { intros HB HA' _ _. destruct answer.
      + exists (Some tt). split.
        * eapply direct_bind_some; [exact compared|apply hasdef_ret].
        * destruct (proj1 agrees eq_refl) as [converted].
          apply sq. exists t. split; [|reflexivity].
          exact (PCUICChainCollapse.chain_retype wfΣ converted typed).
      + exists None. split; [eapply direct_bind_some; [exact compared|apply hasdef_ret]|exact I]. }
    destruct (other _ _ exposedX exposedA) as [result [run spec]].
    assert (generic : (forall b a, trans HX = T.tSort b -> trans HA = T.tSort a -> False) ->
      exists result, check (trans_local Γ) inferred (trans A) ↦ result /\
        match result with None => True | Some _ => ∥ ∑ u, typing Σ Γ u A * (trans u = trans t) ∥ end).
    { intros notsorts. exists result. split; [|exact spec].
      eapply direct_bind_some; [exact computed|].
      eapply direct_bind_some; [exact exposedX|].
      eapply direct_bind_some; [exact exposedA|].
      destruct (trans HX) eqn:eb; try exact run.
      destruct (trans HA) eqn:ea; try exact run.
      exfalso. exact (notsorts _ _ eq_refl eq_refl). }
    destruct (trans HX) eqn:eb; try (apply generic; intros ? ? e; discriminate e).
    destruct (trans HA) eqn:ea; try (apply generic; intros ? ? ? e; discriminate e).
    exact (sorts _ _ eq_refl eq_refl).
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

(** A checker at a checked position: for every sorted expected type, the
    run terminates, and acceptance yields an annotated term of that type
    erasing to the checked raw term. *)
Definition direct_check_contract Γ raw (checker : T.term -> partial (option unit)) : Prop :=
  forall A s, typing Σ Γ A (tSort s) ->
    exists result, checker (trans A) ↦ result /\
      match result with
      | None => True
      | Some _ => ∥ ∑ t, typing Σ Γ t A * (trans t = raw) ∥
      end.

Lemma direct_check_contract_of Γ raw inferred
    (correct : direct_inference_correct Γ raw inferred) :
  direct_check_contract Γ raw (check (trans_local Γ) inferred).
Proof using wfΣ hInj hNorm hComparison translated signatures backend conversion gc pc pst gcc.
  intros A s sorted. exact (direct_check_correct Γ raw inferred A s sorted correct).
Qed.

Lemma direct_check_lambda_correct Γ (wfΓ : wf_local Σ Γ) na rawD rawb domain body fallback
    (domain_correct : direct_inference_correct Γ rawD domain)
    (body_correct : forall s D, typing Σ Γ D (tSort s) -> trans D = rawD ->
      isSortRel s na.(binder_relevance) ->
      direct_check_contract (Γ ,, vass na s D) rawb (body (trans_local (Γ ,, vass na s D))))
    (fallback_correct : direct_check_contract Γ (T.tLambda na rawD rawb) fallback) :
  direct_check_contract Γ (T.tLambda na rawD rawb)
    (direct_check_lambda declarations universes (trans_local Γ) na rawD domain body fallback).
Proof using wfΣ hInj hNorm hComparison translated signatures backend conversion gc pc pst gcc.
  intros A s sorted.
  destruct (direct_head_total _ _ _ sorted) as [H [exposed [[typedH convH]]]].
  unfold direct_check_lambda.
  destruct (trans H) eqn:shape;
    try solve [destruct (fallback_correct _ _ sorted) as [r [run spec]];
      exists r; split; [eapply direct_bind_some; [exact exposed|exact run]|exact spec]].
  destruct (template_trans_product_inv _ _ _ _ shape) as [sa [sb [Dp [Bp [[shapeH erasedE] erasedB]]]]].
  subst t1 t2.
  pose proof (cA := chain_trans (chain_cons (s; convH) (chain_nil Σ Γ H))
    (direct_chain_surface_core Γ H s typedH)).
  rewrite shapeH in cA.
  destruct (source_surface_core_typing_sort typedH) as [sc typedP]. rewrite shapeH in typedP.
  destruct (inversion_tProd (wfΣ := wfΣ) typedP) as [domainP sortedBp].
  pose proof (typedDp := unlift_TypUniv domainP).
  destruct (direct_sort_correct _ _ _ domain_correct) as [[s0|] [sortedD soundD]].
  2: { exists None. split; [|exact I]. eapply direct_bind_some; [exact exposed|].
       now apply direct_bind_none. }
  destruct soundD as [[D [typedD erasedD]]]. subst rawD.
  destruct (eqb (relevance_of_sort s0) na.(binder_relevance)) eqn:relevant.
  2: { exists None. split; [|exact I]. eapply direct_bind_some; [exact exposed|].
       eapply direct_bind_some; [exact sortedD|]. rw relevant. apply hasdef_ret. }
  pose proof (rel := eqb_eq _ _ relevant).
  destruct (@direct_model_types_total cf gc pc pst Σ declarations backend conversion _ _ _ _ _
    typedD typedDp) as [answer [compared agrees]].
  destruct answer.
  2: { exists None. split; [|exact I]. eapply direct_bind_some; [exact exposed|].
       eapply direct_bind_some; [exact sortedD|]. rw relevant.
       eapply direct_bind_some; [exact compared|]. apply hasdef_ret. }
  destruct (proj1 agrees eq_refl) as [chD].
  assert (wfD : wf_local Σ (Γ ,, vass na s0 D)).
  { apply All_local_env_snoc; [exact wfΓ|].
    split; [exact tt|]. exists s0. split; [exact typedD|].
    constructor; split; [reflexivity|exact rel]. }
  assert (wfDp : wf_local Σ (Γ ,, vass na0 sa Dp)).
  { apply All_local_env_snoc; [exact wfΓ|exact domainP]. }
  pose proof (moves := PCUICSafeConversionElChains.ctx_moves_vass_chain wfΣ
    (PCUICSafeConversionElChains.ctx_moves_refl wfΓ) wfD wfDp chD).
  pose proof (sortedB := PCUICSafeConversionElChains.ctx_moves_typing wfΣ moves sortedBp).
  destruct (body_correct s0 D typedD eq_refl rel _ _ sortedB) as [[[]|] [checked soundb]].
  2: { exists None. split; [|exact I]. eapply direct_bind_some; [exact exposed|].
       eapply direct_bind_some; [exact sortedD|]. rw relevant.
       eapply direct_bind_some; [exact compared|]. exact checked. }
  destruct soundb as [[bt [typedb erasedb]]].
  exists (Some tt). split.
  { eapply direct_bind_some; [exact exposed|].
    eapply direct_bind_some; [exact sortedD|]. rw relevant.
    eapply direct_bind_some; [exact compared|]. exact checked. }
  assert (lamD : lift_typing typing Σ Γ (j_vass_s na D s0)).
  { split; [exact tt|]. exists s0. split; [exact typedD|].
    constructor; split; [reflexivity|exact rel]. }
  pose proof (typedL := type_Lambda _ _ _ _ _ _ _ _ lamD sortedB typedb).
  pose proof (typedPD := type_Prod _ _ _ _ _ _ _ lamD sortedB).
  pose proof (chP := PCUICSafeConversionElChains.product_chain_lifted wfΣ hNorm hInj hComparison
    typedPD typedP (PCUICRaiseJoin.prod_chain_relevance wfΣ hNorm hInj typedPD typedP chD)
    chD sortedB (chain_nil _ _ _)).
  apply sq. exists (tLambda na s0 sb D Bp bt). split.
  - exact (PCUICChainCollapse.chain_retype wfΣ (chain_trans chP (chain_sym cA)) typedL).
  - cbn [trans]. now rw erasedb.
Qed.

Lemma direct_check_let_correct Γ (wfΓ : wf_local Σ Γ) na rawb rawD rawt declared_type bound body
    (type_correct : direct_inference_correct Γ rawD declared_type)
    (bound_correct : direct_check_contract Γ rawb bound)
    (body_correct : forall s b D,
      typing Σ Γ D (tSort s) -> typing Σ Γ b D ->
      trans D = rawD -> trans b = rawb -> isSortRel s na.(binder_relevance) ->
      direct_check_contract (Γ ,, vdef na s b D) rawt (body (trans_local (Γ ,, vdef na s b D)))) :
  direct_check_contract Γ (T.tLetIn na rawb rawD rawt)
    (direct_check_let declarations universes (trans_local Γ) na rawb rawD declared_type bound body).
Proof using wfΣ hInj hNorm hComparison translated signatures backend conversion gc pc pst gcc.
  intros A sA sorted. unfold direct_check_let.
  destruct (direct_sort_correct _ _ _ type_correct) as [[s|] [sortedD soundD]].
  2: { exists None. split; [now apply direct_bind_none|exact I]. }
  destruct soundD as [[D [typedD erasedD]]]. subst rawD.
  destruct (eqb (relevance_of_sort s) na.(binder_relevance)) eqn:relevant.
  2: { exists None. split; [|exact I]. eapply direct_bind_some; [exact sortedD|]. rw relevant.
       apply hasdef_ret. }
  pose proof (rel := eqb_eq _ _ relevant).
  destruct (bound_correct _ _ typedD) as [[[]|] [checkedb soundb]].
  2: { exists None. split; [|exact I]. eapply direct_bind_some; [exact sortedD|]. rw relevant.
       now apply direct_bind_none. }
  destruct soundb as [[b [typedb erasedb]]]. subst rawb.
  assert (wfE : wf_local Σ (Γ ,, vdef na s b D)).
  { apply All_local_env_snoc; [exact wfΓ|].
    split; [exact typedb|]. exists s. split; [exact typedD|].
    constructor; split; [reflexivity|exact rel]. }
  pose proof (sortedA := PCUICWeakeningTyp.weakening Σ Γ [vdef na s b D] A (tSort sA) wfΣ wfE sorted).
  cbn [lift List.length] in sortedA.
  destruct (body_correct s b D typedD typedb eq_refl eq_refl rel _ _ sortedA) as [[[]|] [checkedt soundt]].
  2: { exists None. split; [|exact I]. eapply direct_bind_some; [exact sortedD|]. rw relevant.
       eapply direct_bind_some; [exact checkedb|]. rw trans_lift in checkedt. exact checkedt. }
  destruct soundt as [[t [typedt erasedt]]].
  exists (Some tt). split.
  { eapply direct_bind_some; [exact sortedD|]. rw relevant.
    eapply direct_bind_some; [exact checkedb|]. rw trans_lift in checkedt. exact checkedt. }
  apply sq. exists (tLetIn na s b D t (lift0 1 A)). split.
  - assert (typedL : typing Σ Γ (tLetIn na s b D t (lift0 1 A)) (subst0 [b] (lift0 1 A))).
    { eapply type_LetIn; [|exact sortedA|exact typedt].
      split; [exact typedb|]. exists s. split; [exact typedD|].
      constructor; split; [reflexivity|exact rel]. }
    rewrite (PCUICLiftSubst.simpl_subst' [b] A 0 0 1 eq_refl (Nat.le_refl 0)) PCUICLiftSubst.lift0_id in typedL. exact typedL.
  - cbn [trans]. now rw erasedt.
Qed.

Lemma direct_product_correct Γ na rawA rawB domain codomain
    (domain_correct : direct_inference_correct Γ rawA domain)
    (codomain_correct : forall sa A,
      typing Σ Γ A (tSort sa) -> trans A = rawA ->
      isSortRel sa na.(binder_relevance) ->
      direct_inference_correct (Γ ,, vass na sa A) rawB (codomain tt)) :
  direct_inference_correct Γ (T.tProd na rawA rawB)
    (direct_product declarations universes (trans_local Γ) na rawA domain codomain).
Proof.
  destruct (direct_sort_correct _ _ _ domain_correct) as [[sa|] [sortedA soundA]].
  - destruct soundA as [[A [typedA erasedA]]].
    destruct (eqb (relevance_of_sort sa) na.(binder_relevance)) eqn:relevant.
    + pose proof (rel := eqb_eq _ _ relevant).
      destruct (direct_sort_correct _ _ _ (codomain_correct sa A typedA erasedA rel))
        as [[sb|] [sortedB soundB]].
      * destruct soundB as [[B [typedB erasedB]]].
        exists (Some (T.tSort (Sort.sort_of_product sa sb))). split.
        -- unfold direct_product. eapply direct_bind_some; [exact sortedA|].
           rw relevant. eapply direct_bind_some; [|apply hasdef_ret].
           now rw trans_local_assumption erasedA in sortedB.
        -- apply sq. exists (tProd na sa sb A B), (tSort (Sort.sort_of_product sa sb)).
           repeat split; try now cbn; rw ?erasedA ?erasedB.
           apply type_Prod; [|exact typedB].
           split; [exact tt|]. exists sa. split; [exact typedA|].
           constructor; split; [reflexivity|exact rel].
      * exists None. split; [|exact I].
        unfold direct_product. eapply direct_bind_some; [exact sortedA|].
        rw relevant. apply direct_bind_none.
        now rw trans_local_assumption erasedA in sortedB.
    + exists None. split; [|exact I]. unfold direct_product.
      eapply direct_bind_some; [exact sortedA|]. rw relevant. apply hasdef_ret.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

(** The inferred body type is already sorted by the typing boundary. Its
    sort is used only by the proof, so neither binder needs a runtime query
    for it. *)
Lemma direct_lambda_correct Γ na rawA rawb domain body
    (domain_correct : direct_inference_correct Γ rawA domain)
    (body_correct : forall sa A,
      typing Σ Γ A (tSort sa) -> trans A = rawA ->
      isSortRel sa na.(binder_relevance) ->
      direct_inference_correct (Γ ,, vass na sa A) rawb (body tt)) :
  direct_inference_correct Γ (T.tLambda na rawA rawb)
    (direct_lambda declarations universes (trans_local Γ) na rawA domain body).
Proof.
  destruct (direct_sort_correct _ _ _ domain_correct) as [[sa|] [sortedA soundA]].
  - destruct soundA as [[A [typedA erasedA]]].
    destruct (eqb (relevance_of_sort sa) na.(binder_relevance)) eqn:relevant.
    + pose proof (rel := eqb_eq _ _ relevant).
      destruct (body_correct sa A typedA erasedA rel) as [[rawB|] [inferred soundb]].
      * destruct soundb as [[b [B [[typedb erasedb] erasedB]]]].
        destruct (annotated_typing_boundary (wfΣ := wfΣ) typedb) as [sb sortedB].
        exists (Some (T.tProd na rawA rawB)). split.
        -- unfold direct_lambda. eapply direct_bind_some; [exact sortedA|].
           rw relevant. eapply direct_bind_some; [exact inferred|apply hasdef_ret].
        -- apply sq. exists (tLambda na sa sb A B b), (tProd na sa sb A B).
           split; [split|]; try now cbn; rw ?erasedA ?erasedb ?erasedB.
           apply type_Lambda; [|exact sortedB|exact typedb].
           split; [exact tt|]. exists sa. split; [exact typedA|].
           constructor; split; [reflexivity|exact rel].
      * exists None. split; [|exact I]. unfold direct_lambda.
        eapply direct_bind_some; [exact sortedA|]. rw relevant.
        now apply direct_bind_none.
    + exists None. split; [|exact I]. unfold direct_lambda.
      eapply direct_bind_some; [exact sortedA|]. rw relevant. apply hasdef_ret.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma direct_let_correct Γ na rawb rawA rawt declared_type bound body
    (type_correct : direct_inference_correct Γ rawA declared_type)
    (bound_correct : direct_check_contract Γ rawb bound)
    (body_correct : forall s b A,
      typing Σ Γ A (tSort s) -> typing Σ Γ b A ->
      trans A = rawA -> trans b = rawb -> isSortRel s na.(binder_relevance) ->
      direct_inference_correct (Γ ,, vdef na s b A) rawt (body tt)) :
  direct_inference_correct Γ (T.tLetIn na rawb rawA rawt)
    (direct_let declarations universes (trans_local Γ) na rawb rawA declared_type bound body).
Proof.
  destruct (direct_sort_correct _ _ _ type_correct) as [[s|] [sortedA soundA]].
  - destruct soundA as [[A [typedA erasedA]]].
    destruct (eqb (relevance_of_sort s) na.(binder_relevance)) eqn:relevant.
    + pose proof (rel := eqb_eq _ _ relevant).
      destruct (bound_correct _ _ typedA)
        as [[[]|] [checked soundb]].
      * destruct soundb as [[b [typedb erasedb]]].
        destruct (body_correct s b A typedA typedb erasedA erasedb rel)
          as [[rawB|] [inferred soundt]].
        -- destruct soundt as [[t [B [[typedt erasedt] erasedB]]]].
           destruct (annotated_typing_boundary (wfΣ := wfΣ) typedt) as [sb sortedB].
           exists (Some (T.subst0 [rawb] rawB)). split.
           ++ unfold direct_let. eapply direct_bind_some; [exact sortedA|].
              rw relevant -erasedA. eapply direct_bind_some; [exact checked|].
              eapply direct_bind_some; [exact inferred|apply hasdef_ret].
           ++ apply sq. exists (tLetIn na s b A t B), (subst0 [b] B).
              split; [split|].
              ** eapply type_LetIn; [|exact sortedB|exact typedt].
                 split; [exact typedb|]. exists s. split; [exact typedA|].
                 constructor; split; [reflexivity|exact rel].
              ** cbn [trans]. now rw erasedb erasedA erasedt.
              ** rw trans_subst. cbn. now rw erasedb erasedB.
        -- exists None. split; [|exact I]. unfold direct_let.
           eapply direct_bind_some; [exact sortedA|]. rw relevant -erasedA.
           eapply direct_bind_some; [exact checked|]. now apply direct_bind_none.
      * exists None. split; [|exact I]. unfold direct_let.
        eapply direct_bind_some; [exact sortedA|]. rw relevant -erasedA.
        now apply direct_bind_none.
    + exists None. split; [|exact I]. unfold direct_let.
      eapply direct_bind_some; [exact sortedA|]. rw relevant. apply hasdef_ret.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma direct_apply_correct Γ rawf rawa function_type argument
    (function_correct : direct_inference_correct Γ rawf function_type)
    (argument_correct : direct_check_contract Γ rawa argument) :
  direct_inference_correct Γ (T.mkApps rawf [rawa])
    (direct_apply declarations universes (trans_local Γ) rawa function_type argument).
Proof.
  destruct function_correct as [[F|] [computed sound]].
  - destruct sound as [[f [X [[typed erased] type_erased]]]]. subst F rawf.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sx sortedX].
    destruct (direct_head_total _ _ _ sortedX) as [H [exposed [[typedH converted]]]].
    destruct (trans H) eqn:shape;
      try solve [exists None; split; [unfold direct_apply; apply direct_bind_none;
        unfold direct_application; eapply direct_bind_some; [exact computed|];
        eapply direct_bind_some; [exact exposed|apply hasdef_ret]|exact I]].
    destruct (template_trans_product_inv _ _ _ _ shape)
      as [sa [sb [A [B [[shapeH erasedA] erasedB]]]]].
    assert (typedf : typing Σ Γ f (tProd na sa sb A B)).
    { rewrite -shapeH. eapply typing_source_surface_core; [|exact typedH].
      eapply type_Conv; [exact typed|exact typedH|exact converted]. }
    destruct (source_surface_core_typing_sort typedH) as [sc typedC]. rewrite shapeH in typedC.
    destruct (inversion_tProd (wfΣ := wfΣ) typedC) as [domain sortedB].
    destruct (argument_correct _ _ (unlift_TypUniv domain))
      as [[[]|] [checked sounda]].
    + destruct sounda as [[a [typeda eraseda]]].
      exists (Some (T.subst0 [rawa] (trans B))). split.
      * unfold direct_apply. eapply direct_bind_some; [|apply hasdef_ret].
        unfold direct_application. eapply direct_bind_some; [exact computed|].
        eapply direct_bind_some; [exact exposed|].
        rw -erasedA -erasedB.
        eapply direct_bind_some; [exact checked|apply hasdef_ret].
      * apply sq.
        eexists (tApp _ sa sb A B f a), (subst0 [a] B).
        split; [split|].
        -- eapply type_App; [exact domain|exact sortedB|exact typedf|exact typeda].
        -- cbn [trans]. now rw eraseda.
        -- rw trans_subst. cbn. now rw eraseda.
    + exists None. split; [|exact I].
      unfold direct_apply. apply direct_bind_none.
      unfold direct_application. eapply direct_bind_some; [exact computed|].
      eapply direct_bind_some; [exact exposed|]. rw -erasedA.
      now apply direct_bind_none.
  - exists None. split; [|exact I]. unfold direct_apply. apply direct_bind_none.
    unfold direct_application. now apply direct_bind_none.
Qed.

Lemma direct_spine_correct Γ rawf arguments function_type
    (function_correct : direct_inference_correct Γ rawf function_type)
    (arguments_correct : All (fun a =>
      direct_check_contract Γ a.1 a.2) arguments) :
  direct_inference_correct Γ (T.mkApps rawf (map fst arguments))
    (direct_spine declarations universes (trans_local Γ) arguments function_type).
Proof.
  induction arguments as [|[a inferred] rest ih] in rawf, function_type,
      function_correct, arguments_correct |- *.
  - exact function_correct.
  - depelim arguments_correct. cbn [direct_spine map fst snd] in *.
    rw -(AstUtils.mkApps_app rawf [a] (map fst rest)).
    apply ih; [now apply direct_apply_correct|assumption].
Qed.

Context (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).

Lemma direct_Int_literal_correct Γ (wfΓ : wf_local Σ Γ) x :
  direct_inference_correct Γ (T.tInt x) (direct_scalar_literal declarations (primitive_constant Σ primInt)).
Proof.
  unfold direct_scalar_literal.
  destruct (primitive_constant Σ primInt) as [c|] eqn:hc; [|exists None; split; [apply hasdef_ret|exact I]].
  destruct (template_lookup declarations c) as [[raw|raw]|] eqn:found;
    [|exists None; split; [apply hasdef_ret|exact I]|exists None; split; [apply hasdef_ret|exact I]].
  destruct (direct_global_lookup translated c (E.ConstantDecl raw) found) as [[cd|md] [declared' erased]];
    [|cbn [trans_global_decl] in erased; destruct (trans_minductive_body c md); discriminate].
  pose proof (declared := declared_constant_from_gen (Σ := Σ) declared').
  pose proof (inv := proj1 (retro _ _ _ hc declared)).
  eexists (Some _). split; [apply hasdef_ret|]. apply sq.
  exists (tPrim (primInt; primIntModel x)), (prim_type (primInt; primIntModel x) c).
  split; [split; [|reflexivity]|].
  - exact (type_Prim _ _ (primInt; primIntModel x) _ _ wfΓ hc declared inv ltac:(constructor)).
  - rewrite prim_type_equation_1. reflexivity.
Qed.

Lemma direct_Float_literal_correct Γ (wfΓ : wf_local Σ Γ) x :
  direct_inference_correct Γ (T.tFloat x) (direct_scalar_literal declarations (primitive_constant Σ primFloat)).
Proof.
  unfold direct_scalar_literal.
  destruct (primitive_constant Σ primFloat) as [c|] eqn:hc; [|exists None; split; [apply hasdef_ret|exact I]].
  destruct (template_lookup declarations c) as [[raw|raw]|] eqn:found;
    [|exists None; split; [apply hasdef_ret|exact I]|exists None; split; [apply hasdef_ret|exact I]].
  destruct (direct_global_lookup translated c (E.ConstantDecl raw) found) as [[cd|md] [declared' erased]];
    [|cbn [trans_global_decl] in erased; destruct (trans_minductive_body c md); discriminate].
  pose proof (declared := declared_constant_from_gen (Σ := Σ) declared').
  pose proof (inv := proj1 (retro _ _ _ hc declared)).
  eexists (Some _). split; [apply hasdef_ret|]. apply sq.
  exists (tPrim (primFloat; primFloatModel x)), (prim_type (primFloat; primFloatModel x) c).
  split; [split; [|reflexivity]|].
  - exact (type_Prim _ _ (primFloat; primFloatModel x) _ _ wfΓ hc declared inv ltac:(constructor)).
  - rewrite prim_type_equation_2. reflexivity.
Qed.

Lemma direct_String_literal_correct Γ (wfΓ : wf_local Σ Γ) x :
  direct_inference_correct Γ (T.tString x) (direct_scalar_literal declarations (primitive_constant Σ primString)).
Proof.
  unfold direct_scalar_literal.
  destruct (primitive_constant Σ primString) as [c|] eqn:hc; [|exists None; split; [apply hasdef_ret|exact I]].
  destruct (template_lookup declarations c) as [[raw|raw]|] eqn:found;
    [|exists None; split; [apply hasdef_ret|exact I]|exists None; split; [apply hasdef_ret|exact I]].
  destruct (direct_global_lookup translated c (E.ConstantDecl raw) found) as [[cd|md] [declared' erased]];
    [|cbn [trans_global_decl] in erased; destruct (trans_minductive_body c md); discriminate].
  pose proof (declared := declared_constant_from_gen (Σ := Σ) declared').
  pose proof (inv := proj1 (retro _ _ _ hc declared)).
  eexists (Some _). split; [apply hasdef_ret|]. apply sq.
  exists (tPrim (primString; primStringModel x)), (prim_type (primString; primStringModel x) c).
  split; [split; [|reflexivity]|].
  - exact (type_Prim _ _ (primString; primStringModel x) _ _ wfΓ hc declared inv ltac:(constructor)).
  - rewrite prim_type_equation_3. reflexivity.
Qed.

Lemma direct_check_all_correct Γ A s (sorted : typing Σ Γ A (tSort s)) :
  forall xs values, All2 (fun x v => direct_check_contract Γ x v) xs values ->
  exists result, direct_check_all values (trans A) ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ xs', All (fun x => typing Σ Γ x A) xs' * (map trans xs' = xs) ∥
    end.
Proof.
  intros xs values walk. induction walk as [|x v xs values correct _ IH].
  - exists (Some tt). split; [apply hasdef_ret|]. apply sq. exists []. split; constructor.
  - destruct (correct A s sorted) as [[r|] [hv specv]].
    + destruct IH as [[rest|] [hrest specrest]].
      * eexists (Some _). split; [exact (direct_bind_some _ _ _ _ hv hrest)|].
        destruct specv as [[x' [typedx erasedx]]]. destruct specrest as [[xs' [typedxs erasedxs]]].
        apply sq. exists (x' :: xs'). split; [constructor; assumption|]. cbn [map]. congruence.
      * exists None. split; [exact (direct_bind_some _ _ _ _ hv hrest)|exact I].
    + exists None. split; [cbn [direct_check_all]; exact (direct_bind_none _ _ hv)|exact I].
Qed.

Lemma direct_array_literal_correct Γ (wfΓ : wf_local Σ Γ) u A d xs typeof default values
    (typeC : direct_check_contract Γ A typeof)
    (defaultC : direct_check_contract Γ d default)
    (valuesC : All2 (fun x v => direct_check_contract Γ x v) xs values) :
  direct_inference_correct Γ (T.tArray u xs d A) (direct_array_literal declarations universes valid_sort u A typeof default values).
Proof.
  unfold direct_array_literal.
  change (universes.(template_retroknowledge).(MetaRocq.Common.Environment.Retroknowledge.retro_array))
    with (primitive_constant Σ primArray).
  destruct (primitive_constant Σ primArray) as [c|] eqn:hc; [|exists None; split; [apply hasdef_ret|exact I]].
  destruct (template_lookup declarations c) as [[raw|raw]|] eqn:found;
    [|exists None; split; [apply hasdef_ret|exact I]|exists None; split; [apply hasdef_ret|exact I]].
  destruct (direct_global_lookup translated c (E.ConstantDecl raw) found) as [[cd|md] [declared' erased]];
    [|cbn [trans_global_decl] in erased; destruct (trans_minductive_body c md); discriminate].
  pose proof (declared := declared_constant_from_gen (Σ := Σ) declared').
  pose proof (inv := proj1 (retro _ _ _ hc declared)).
  destruct (valid_sort (sType u)) eqn:valid; [|exists None; split; [apply hasdef_ret|exact I]].
  pose proof (wfu := proj1 (valid_sort_spec _) valid).
  pose proof (sortedU := type_Sort _ _ _ wfΓ wfu).
  destruct (typeC (tSort (sType u)) _ sortedU) as [[r1|] [h1 spec1]];
    [|exists None; split; [exact (direct_bind_none _ _ h1)|exact I]].
  destruct spec1 as [[A' [typedA erasedA]]].
  pose proof (C2 := defaultC A' (sType u) typedA).
  destruct C2 as [[r2|] [h2 spec2]];
    [|exists None; split; [rewrite <- erasedA; eapply direct_bind_some; [exact h1|exact (direct_bind_none _ _ h2)]|exact I]].
  destruct spec2 as [[d' [typedd erasedd]]].
  pose proof (C3 := direct_check_all_correct Γ A' (sType u) typedA xs values valuesC).
  destruct C3 as [[r3|] [h3 spec3]];
    [|exists None; split; [rewrite <- erasedA; eapply direct_bind_some; [exact h1|eapply direct_bind_some; [exact h2|exact (direct_bind_none _ _ h3)]]|exact I]].
  destruct spec3 as [[xs' [typedxs erasedxs]]].
  eexists (Some _). split.
  { rewrite <- erasedA. eapply direct_bind_some; [exact h1|eapply direct_bind_some; [exact h2|eapply direct_bind_some; [exact h3|apply hasdef_ret]]]. }
  apply sq.
  set (a := {| array_universe := u; array_type := A'; array_default := d'; array_value := xs' |}).
  exists (tPrim (primArray; primArrayModel a)), (prim_type (primArray; primArrayModel a) c).
  split; [split|].
  - exact (type_Prim _ _ (primArray; primArrayModel a) _ _ wfΓ hc declared inv (prim_array_hyps _ _ _ a wfu typedA typedd typedxs)).
  - change (trans (tPrim (primArray; primArrayModel a))) with
      (T.tArray a.(array_universe) (List.map trans a.(array_value)) (trans a.(array_default)) (trans a.(array_type))).
    unfold a. cbn [array_universe array_type array_default array_value]. congruence.
  - rewrite prim_type_equation_4. cbn zeta. unfold a. cbn [trans array_type array_universe]. try rewrite erasedA. reflexivity.
Qed.

Lemma direct_constant_correct Γ kn inst (wfΓ : wf_local Σ Γ) :
  direct_inference_correct Γ (T.tConst kn inst)
    (direct_constant declarations valid_instance kn inst).
Proof.
  unfold direct_constant.
  destruct (template_lookup declarations kn) as [[raw|raw]|] eqn:found.
  - destruct (direct_global_lookup translated kn (E.ConstantDecl raw) found)
      as [[cb|md] [declared erased]].
    + cbn [trans_global_decl] in erased.
      injection erased as <-.
      cbn [trans_constant_body E.cst_universes E.cst_type].
      destruct (valid_instance cb.(cst_universes) inst) eqn:valid.
      * eexists (Some _). split; [apply hasdef_ret|]. apply sq.
        exists (tConst kn inst), (subst_instance inst cb.(cst_type)).
        split; [split; [|reflexivity]|apply trans_subst_instance].
        eapply type_Const; [exact wfΓ| |now apply (proj1 (valid_instance_spec _ _))].
        apply declared_constant_from_gen. exact declared.
      * exists None. split; [apply hasdef_ret|exact I].
    + cbn [trans_global_decl] in erased.
      destruct (trans_minductive_body kn md); discriminate.
  - exists None. split; [apply hasdef_ret|exact I].
  - exists None. split; [apply hasdef_ret|exact I].
Qed.


Lemma direct_constant_complete kn inst cb
    (declared : declared_constant Σ kn cb)
    (consistent : consistent_instance_ext Σ cb.(cst_universes) inst) :
  direct_constant declarations valid_instance kn inst ↦
    Some (trans (subst_instance inst cb.(cst_type))).
Proof.
  unfold direct_constant. rw (template_view_constant _ _ (@direct_environment_view cf Σ declarations signatures translated) _ _ declared).
  cbn [trans_constant_body E.cst_universes E.cst_type].
  rw (proj2 (valid_instance_spec _ _) consistent) trans_subst_instance. apply hasdef_ret.
Qed.

Corollary template_direct_constant_complete Γ kn inst cb
    (declared : declared_constant Σ kn cb)
    (consistent : consistent_instance_ext Σ cb.(cst_universes) inst) :
  template_direct_infer declarations universes valid_sort valid_instance
    (Ast.tConst kn inst) Γ ↦ Some (trans (subst_instance inst cb.(cst_type))).
Proof. now apply direct_constant_complete. Qed.


(** Keep the application-shape split separate from the recursive correctness
    proof: splitting here would copy its induction hypothesis and witnesses. *)
Local Lemma direct_mkApps_nonapp f a args :
  T.isApp f = false -> T.mkApps f (a :: args) = T.tApp f (a :: args).
Proof. destruct f; cbn; intros; congruence. Qed.

(** One induction proves both definedness on arbitrary raw input and
    soundness of success. The context is certified, but the input term is not. *)
Theorem template_direct_infer_correct raw : forall Γ,
    wf_local Σ Γ ->
    direct_inference_correct Γ raw
      (template_direct_infer declarations universes valid_sort valid_instance raw (trans_local Γ)).
Proof.
  revert raw. fix ih 1. intros raw Γ wfΓ. destruct raw;
    cbn [template_direct_infer];
    try solve [exists None; split; [apply hasdef_ret|exact I]].
  - rw /trans_local nth_error_map.
    destruct (nth_error Γ n) as [d|] eqn:found.
    + exists (Some (T.lift0 (S n) (trans d.(decl_type)))). split; [apply hasdef_ret|].
      apply sq. exists (tRel n), (lift0 (S n) d.(decl_type)).
      split; [split; [eapply type_Rel; eassumption|reflexivity]|].
      apply trans_lift.
    + exists None. split; [apply hasdef_ret|exact I].
  - destruct (valid_sort s) eqn:valid.
    + exists (Some (T.tSort (Sort.super s))). split; [apply hasdef_ret|].
      apply sq. exists (tSort s), (tSort (Sort.super s)).
      repeat split. apply type_Sort; [exact wfΓ|].
      now apply (proj1 (valid_sort_spec s)).
    + exists None. split; [apply hasdef_ret|exact I].
  - apply direct_product_correct; [now apply ih|].
    intros sa A typedA erasedA rel.
    rw -erasedA -(trans_local_assumption na sa A Γ).
    apply ih. apply All_local_env_snoc; [exact wfΓ|].
    split; [exact tt|]. exists sa. split; [exact typedA|].
    constructor; split; [reflexivity|exact rel].
  - apply direct_lambda_correct; [now apply ih|].
    intros sa A typedA erasedA rel.
    rw -erasedA -(trans_local_assumption na sa A Γ).
    apply ih. apply All_local_env_snoc; [exact wfΓ|].
    split; [exact tt|]. exists sa. split; [exact typedA|].
    constructor; split; [reflexivity|exact rel].
  - apply direct_let_correct; [now apply ih|apply direct_check_contract_of; now apply ih|].
    intros s b A typedA typedb erasedA erasedb rel.
    rw -erasedA -erasedb -(trans_local_definition na s b A Γ).
    apply ih. apply All_local_env_snoc; [exact wfΓ|].
    split; [exact typedb|]. exists s. split; [exact typedA|].
    constructor; split; [reflexivity|exact rel].
  - destruct (T.isApp raw) eqn:canonical;
      [exists None; split; [apply hasdef_ret|exact I]|].
    destruct args as [|a args]; [exists None; split; [apply hasdef_ret|exact I]|].
    assert (arguments_correct : All (fun a => direct_check_contract Γ a.1 a.2)
      (map (fun a => (a, check (trans_local Γ)
        (template_direct_infer declarations universes valid_sort valid_instance a (trans_local Γ)))) (a :: args))).
    { apply All_map. induction (a :: args) as [|arg rest restIH]; constructor.
      - apply direct_check_contract_of. now apply ih.
      - exact restIH. }
    pose proof (complete := direct_spine_correct Γ raw _ _ (ih raw Γ wfΓ) arguments_correct).
    cbn [map fst] in complete. rw map_map in complete. cbn in complete.
    rw map_id in complete.
    rw -(direct_mkApps_nonapp raw a args canonical). exact complete.
  - now apply direct_constant_correct.
  - exact (direct_Int_literal_correct Γ wfΓ _).
  - exact (direct_Float_literal_correct Γ wfΓ _).
  - exact (direct_String_literal_correct Γ wfΓ _).
  - apply direct_array_literal_correct; [exact wfΓ|apply direct_check_contract_of; now apply ih|apply direct_check_contract_of; now apply ih|].
    match goal with |- All2 _ ?l _ => induction l as [|x xs xsIH] end; cbn [map]; constructor; [apply direct_check_contract_of; now apply ih|exact xsIH].
Qed.

Corollary template_direct_infer_total raw Γ (wfΓ : wf_local Σ Γ) :
  defined (template_direct_infer declarations universes valid_sort valid_instance raw (trans_local Γ)).
Proof.
  destruct (template_direct_infer_correct raw Γ wfΓ) as [result [[terminates value] sound]].
  exact terminates.
Qed.

Corollary template_direct_infer_sound raw Γ A (wfΓ : wf_local Σ Γ) :
  template_direct_infer declarations universes valid_sort valid_instance raw (trans_local Γ) ↦ Some A ->
  ∥ ∑ t T, typing Σ Γ t T * (trans t = raw) * (trans T = A) ∥.
Proof.
  intro accepted. destruct (template_direct_infer_correct raw Γ wfΓ) as [result [computed sound]].
  pose proof (same := direct_hasdef_unique _ _ _ computed accepted).
  subst result. exact sound.
Qed.

End Correctness.

(** A plain option-valued entry point. The environment and local-context
    certificates, the three theory assumptions and their annotated witnesses
    occur only in Prop. Its executable inputs are Template syntax and universe
    metadata. *)
Section TotalInterface.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (declarations : E.global_declarations) (levels : LevelSet.t) (constraints : UnivConstraintSet.t) (retro : MetaRocq.Common.Environment.Retroknowledge.t)
    (valid_sort : sort -> bool)
    (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hretroW : ∥ RetroknowledgeWellformed Σ ∥)
    (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
    (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
    (translated : ∥ trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations ∥)
    (levels_agree : levels = global_ext_levels Σ)
    (constraints_agree : constraints = Σ)
    (retro_agree : retro = Σ.1.(PCUICEnvironment.retroknowledge))
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s).

Definition template_direct_infer_domain raw Γ
    (context_certificate : ∥ ∑ Δ, wf_local Σ Δ * (trans_local Δ = Γ) ∥) :
    defined (template_direct_infer declarations (template_environment_universes constraints retro (template_quot_names_of declarations))
      valid_sort (direct_instanceb levels constraints) raw Γ).
Proof.
  destruct wfΣ as [wfΣ0], hInj as [hInj0], hHeads as [hQuot0], hretroW as [retro0], hNorm as [hNorm0],
    hComparison as [hComparison0], translated as [translated0],
    context_certificate as [[Δ [wfΔ erased]]].
  subst Γ levels constraints retro.
  try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated0).
  exact (template_direct_infer_total wfΣ0 hInj0 hNorm0 hComparison0
    (completed_direct_environment_contract wfΣ0 declarations translated0)
    (completed_direct_conversion_contract wfΣ0 hInj0 hQuot0 hNorm0 hComparison0 declarations translated0)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) valid_sort_spec
    (direct_instanceb_spec _ _ ) raw Δ wfΔ).
Qed.

End TotalInterface.

(** Packing the logical environment into Prop also removes its unused
    annotated environment and flag indices from the extracted signature. *)
Inductive direct_checking_certificate {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (declarations : E.global_declarations)
    (levels : LevelSet.t) (constraints : UnivConstraintSet.t) (retro : MetaRocq.Common.Environment.Retroknowledge.t)
    (valid_sort : sort -> bool) (Γ : E.context) : Prop :=
| certify_direct_context {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} :
    ∥ wf Σ ∥ -> ∥ Property1 Σ ∥ -> ∥ DeclarativeNeutralInjectivity Σ ∥ -> ∥ RetroknowledgeWellformed Σ ∥ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥ ->
    ∥ DeclarativeComparisonInjectivity Σ ∥ ->
    ∥ trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations ∥ ->
    levels = global_ext_levels Σ -> constraints = Σ -> retro = Σ.1.(PCUICEnvironment.retroknowledge) ->
    (forall s, valid_sort s = true <-> wf_sort Σ s) ->
    ∥ ∑ Δ, wf_local Σ Δ * (trans_local Δ = Γ) ∥ ->
    direct_checking_certificate declarations levels constraints retro valid_sort Γ.

Definition direct_certificate_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort raw Γ
    (certificate : direct_checking_certificate declarations levels constraints retro valid_sort Γ) :
    defined (template_direct_infer declarations (template_environment_universes constraints retro (template_quot_names_of declarations))
      valid_sort (direct_instanceb levels constraints) raw Γ).
Proof.
  destruct certificate as [cf gcc Σ wfΣ hInj hHeads hretroW hNorm hComparison translated lvs agrees retroEq sorts context].
  exact (template_direct_infer_domain declarations levels constraints retro valid_sort wfΣ hInj hHeads hretroW hNorm
    hComparison translated lvs agrees retroEq sorts raw Γ context).
Qed.

Definition infer_template_direct {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort raw Γ
    (certificate : direct_checking_certificate declarations levels constraints retro valid_sort Γ) : option T.term :=
  value (template_direct_infer declarations (template_environment_universes constraints retro (template_quot_names_of declarations))
    valid_sort (direct_instanceb levels constraints) raw Γ)
    (direct_certificate_domain declarations levels constraints retro valid_sort raw Γ certificate).

Theorem infer_template_direct_sound {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort raw Γ certificate A :
  infer_template_direct declarations levels constraints retro valid_sort raw Γ certificate = Some A ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) Δ t T,
      All_local_env (lift_typing1 (@typing cf gc Σ)) Δ * (trans_local Δ = Γ) * @typing cf gc Σ Δ t T *
      (trans t = raw) * (trans T = A) ∥.
Proof.
  intro accepted.
  pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted). clear accepted.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints retro.
  revert computed. try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). intro computed.
  destruct (template_direct_infer_sound wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract wfΣ declarations translated)
    (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) raw Δ A wfΔ computed) as [[t [T [[typed erasedt] erasedT]]]].
  apply sq. exists cf, Σ, Δ, t, T. repeat split; assumption || reflexivity.
Qed.
