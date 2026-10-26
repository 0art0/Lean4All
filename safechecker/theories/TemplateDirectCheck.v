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
  let* answer := infer_template_backend_conversion declarations universes Γ B A in
  p_ret (if answer then Some tt else None).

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
    (argument : unit -> partial (option T.term)) : partial (option T.term) :=
  let* F := function_type in
  let* H := direct_head declarations universes Γ F in
  match H with
  | T.tProd _ A B =>
      let* _ := direct_check declarations universes Γ (argument tt) A in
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
    (bound : unit -> partial (option T.term))
    (body : unit -> partial (option T.term)) : partial (option T.term) :=
  let* s := direct_sort declarations universes Γ declared_type in
  if eqb (relevance_of_sort s) na.(binder_relevance) then
    let* _ := direct_check declarations universes Γ (bound tt) A in
    let* B := body tt in p_ret (Some (T.subst0 [b] B))
  else p_ret None.

Definition direct_apply declarations universes
    `{backend : template_split_backend declarations universes} Γ a
    (function_type : partial (option T.term))
    (argument : unit -> partial (option T.term)) : partial (option T.term) :=
  let* B := direct_application declarations universes Γ function_type argument in
  p_ret (Some (T.subst0 [a] B)).

Fixpoint direct_spine declarations universes
    `{backend : template_split_backend declarations universes} Γ
    (arguments : list (T.term * (unit -> partial (option T.term))))
    (function_type : partial (option T.term)) : partial (option T.term) :=
  match arguments with
  | [] => function_type
  | (a, inferred) :: rest =>
      direct_spine declarations universes Γ rest
        (direct_apply declarations universes Γ a function_type inferred)
  end.

Section Algorithm.
Context (declarations : E.global_declarations) (universes : template_universe_comparison)
    (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool).

Context `{backend : template_split_backend declarations universes}.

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
        (fun _ => template_direct_infer b Γ)
        (fun _ => template_direct_infer t (E.vdef na b A :: Γ))
  | T.tConst kn inst => direct_constant declarations valid_instance kn inst
  | T.tApp f args =>
      (** Erasures use nonempty, flattened applications. *)
      if T.isApp f then p_ret None else
      match args with
      | [] => p_ret None
      | _ :: _ => direct_spine declarations universes Γ
          (map (fun a => (a, fun _ : unit => template_direct_infer a Γ)) args)
          (template_direct_infer f Γ)
      end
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
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {hfree : PrimitiveFree Σ}
    (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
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
Proof using wfΣ hInj hNorm hComparison translated signatures backend conversion gc.
  exact (@direct_model_head_total cf gc Σ declarations backend conversion Γ A s sorted).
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
    apply template_trans_sort_inv in shape. subst H.
    exists (Some s0). split.
    + eapply direct_bind_some; [exact computed|].
      eapply direct_bind_some; [exact exposed|apply hasdef_ret].
    + apply sq. exists t. split; [|reflexivity].
      eapply type_Cumul; [exact typed|exact typedH|exact converted].
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma direct_check_correct Γ raw inferred A s
    (sorted : typing Σ Γ A (tSort s))
    (correct : direct_inference_correct Γ raw inferred) :
  exists result, check (trans_local Γ) inferred (trans A) ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ t, typing Σ Γ t A * (trans t = raw) ∥
    end.
Proof using wfΣ hInj hNorm hComparison translated signatures backend conversion gc gcc.
  destruct correct as [[B|] [computed sound]].
  - destruct sound as [[t [X [[typed erased] type_erased]]]]. subst B raw.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sx sortedX].
    destruct (annotated_typing_boundary (wfΣ := wfΣ) sortedX) as [ss sortedsX].
    destruct (@direct_model_conversion_total cf gc Σ declarations backend conversion _ _ _ _ _ _
      (sq sortedX) (sq sorted) (sq sortedsX)) as [answer [compared agrees]].
    destruct answer.
    + exists (Some tt). split.
      * eapply direct_bind_some; [exact computed|].
        eapply direct_bind_some; [exact compared|apply hasdef_ret].
      * destruct (proj1 agrees eq_refl) as [converted].
        apply sq. exists t. split; [|reflexivity].
        eapply type_Cumul; [exact typed|exact sorted|].
        apply cumul_Sym.
        exact (conv_retarget (wfΣ := wfΣ)
          (cumul_Sym typing Σ Γ Conv _ _ _ converted) sorted).
    + exists None. split.
      * eapply direct_bind_some; [exact computed|].
        eapply direct_bind_some; [exact compared|apply hasdef_ret].
      * exact I.
  - exists None. split; [now apply direct_bind_none|exact I].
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
           split; [reflexivity|exact rel].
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
           split; [reflexivity|exact rel].
      * exists None. split; [|exact I]. unfold direct_lambda.
        eapply direct_bind_some; [exact sortedA|]. rw relevant.
        now apply direct_bind_none.
    + exists None. split; [|exact I]. unfold direct_lambda.
      eapply direct_bind_some; [exact sortedA|]. rw relevant. apply hasdef_ret.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma direct_let_correct Γ na rawb rawA rawt declared_type bound body
    (type_correct : direct_inference_correct Γ rawA declared_type)
    (bound_correct : direct_inference_correct Γ rawb (bound tt))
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
      destruct (direct_check_correct _ _ _ _ _ typedA bound_correct)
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
                 split; [reflexivity|exact rel].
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
    (argument_correct : direct_inference_correct Γ rawa (argument tt)) :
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
      as [sa [sb [A [B [[shapeH erasedA] erasedB]]]]]. subst H.
    destruct (inversion_tProd (wfΣ := wfΣ) typedH) as [domain sortedB].
    destruct (direct_check_correct _ _ _ _ _ (unlift_TypUniv domain) argument_correct)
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
        -- eapply type_App; [exact domain|exact sortedB| |exact typeda].
           eapply type_Cumul; [exact typed|exact typedH|exact converted].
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
      direct_inference_correct Γ a.1 (a.2 tt)) arguments) :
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

Lemma direct_constant_correct Γ kn inst (wfΓ : wf_local Σ Γ) :
  direct_inference_correct Γ (T.tConst kn inst)
    (direct_constant declarations valid_instance kn inst).
Proof.
  unfold direct_constant.
  destruct (template_lookup declarations kn) as [[raw|raw]|] eqn:found.
  - destruct (direct_global_lookup translated kn (E.ConstantDecl raw) found)
      as [[cb|md] [declared erased]].
    + cbn [trans_global_decl] in erased. injection erased as <-.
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
    split; [reflexivity|exact rel].
  - apply direct_lambda_correct; [now apply ih|].
    intros sa A typedA erasedA rel.
    rw -erasedA -(trans_local_assumption na sa A Γ).
    apply ih. apply All_local_env_snoc; [exact wfΓ|].
    split; [exact tt|]. exists sa. split; [exact typedA|].
    split; [reflexivity|exact rel].
  - apply direct_let_correct; [now apply ih|now apply ih|].
    intros s b A typedA typedb erasedA erasedb rel.
    rw -erasedA -erasedb -(trans_local_definition na s b A Γ).
    apply ih. apply All_local_env_snoc; [exact wfΓ|].
    split; [exact typedb|]. exists s. split; [exact typedA|].
    split; [reflexivity|exact rel].
  - destruct (T.isApp raw) eqn:canonical;
      [exists None; split; [apply hasdef_ret|exact I]|].
    destruct args as [|a args]; [exists None; split; [apply hasdef_ret|exact I]|].
    assert (arguments_correct : All (fun a => direct_inference_correct Γ a.1 (a.2 tt))
      (map (fun a => (a, fun _ : unit =>
        template_direct_infer declarations universes valid_sort valid_instance a (trans_local Γ))) (a :: args))).
    { apply All_map. induction (a :: args) as [|arg rest restIH]; constructor.
      - now apply ih.
      - exact restIH. }
    pose proof (complete := direct_spine_correct Γ raw _ _ (ih raw Γ wfΓ) arguments_correct).
    cbn [map fst] in complete. rw map_map in complete. cbn in complete.
    rw map_id in complete.
    rw -(direct_mkApps_nonapp raw a args canonical). exact complete.
  - now apply direct_constant_correct.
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
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (declarations : E.global_declarations) (levels : LevelSet.t) (constraints : UnivConstraintSet.t) (retro : MetaRocq.Common.Environment.Retroknowledge.t)
    (valid_sort : sort -> bool)
    (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥) (hfree : ∥ PrimitiveFree Σ ∥)
    (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
    (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
    (translated : ∥ trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations ∥)
    (levels_agree : levels = global_ext_levels Σ)
    (constraints_agree : constraints = Σ)
    (retro_agree : retro = Σ.1.(PCUICEnvironment.retroknowledge))
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s).

Definition template_direct_infer_domain raw Γ
    (context_certificate : ∥ ∑ Δ, wf_local Σ Δ * (trans_local Δ = Γ) ∥) :
    defined (template_direct_infer declarations (template_environment_universes constraints retro)
      valid_sort (direct_instanceb levels constraints) raw Γ).
Proof.
  destruct wfΣ as [wfΣ0], hInj as [hInj0], hfree as [hfree0], hNorm as [hNorm0],
    hComparison as [hComparison0], translated as [translated0],
    context_certificate as [[Δ [wfΔ erased]]].
  subst Γ levels constraints retro.
  exact (template_direct_infer_total wfΣ0 hInj0 hNorm0 hComparison0
    (completed_direct_environment_contract wfΣ0 declarations translated0)
    (completed_direct_conversion_contract wfΣ0 hInj0 hNorm0 hComparison0 declarations translated0)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) valid_sort_spec
    (direct_instanceb_spec _ _ ) raw Δ wfΔ).
Qed.

End TotalInterface.

(** Packing the logical environment into Prop also removes its unused
    annotated environment and flag indices from the extracted signature. *)
Inductive direct_checking_certificate {gc : GuardChecker} (declarations : E.global_declarations)
    (levels : LevelSet.t) (constraints : UnivConstraintSet.t) (retro : MetaRocq.Common.Environment.Retroknowledge.t)
    (valid_sort : sort -> bool) (Γ : E.context) : Prop :=
| certify_direct_context {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} :
    ∥ wf Σ ∥ -> ∥ Property1 Σ ∥ -> ∥ PrimitiveFree Σ ∥ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥ ->
    ∥ DeclarativeComparisonInjectivity Σ ∥ ->
    ∥ trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations ∥ ->
    levels = global_ext_levels Σ -> constraints = Σ -> retro = Σ.1.(PCUICEnvironment.retroknowledge) ->
    (forall s, valid_sort s = true <-> wf_sort Σ s) ->
    ∥ ∑ Δ, wf_local Σ Δ * (trans_local Δ = Γ) ∥ ->
    direct_checking_certificate declarations levels constraints retro valid_sort Γ.

Definition direct_certificate_domain {gc : GuardChecker} declarations levels constraints retro valid_sort raw Γ
    (certificate : direct_checking_certificate declarations levels constraints retro valid_sort Γ) :
    defined (template_direct_infer declarations (template_environment_universes constraints retro)
      valid_sort (direct_instanceb levels constraints) raw Γ).
Proof.
  destruct certificate as [cf gcc Σ wfΣ hInj hfree hNorm hComparison translated lvs agrees retroEq sorts context].
  exact (template_direct_infer_domain declarations levels constraints retro valid_sort wfΣ hInj hfree hNorm
    hComparison translated lvs agrees retroEq sorts raw Γ context).
Qed.

Definition infer_template_direct {gc : GuardChecker} declarations levels constraints retro valid_sort raw Γ
    (certificate : direct_checking_certificate declarations levels constraints retro valid_sort Γ) : option T.term :=
  value (template_direct_infer declarations (template_environment_universes constraints retro)
    valid_sort (direct_instanceb levels constraints) raw Γ)
    (direct_certificate_domain declarations levels constraints retro valid_sort raw Γ certificate).

Theorem infer_template_direct_sound {gc : GuardChecker} declarations levels constraints retro valid_sort raw Γ certificate A :
  infer_template_direct declarations levels constraints retro valid_sort raw Γ certificate = Some A ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) Δ t T,
      All_local_env (lift_typing1 (@typing cf gc Σ)) Δ * (trans_local Δ = Γ) * @typing cf gc Σ Δ t T *
      (trans t = raw) * (trans T = A) ∥.
Proof.
  intro accepted.
  pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted). clear accepted.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hfree] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints retro.
  destruct (template_direct_infer_sound wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract wfΣ declarations translated)
    (completed_direct_conversion_contract wfΣ hInj hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) raw Δ A wfΔ computed) as [[t [T [[typed erasedt] erasedT]]]].
  apply sq. exists cf, Σ, Δ, t, T. repeat split; assumption || reflexivity.
Qed.
