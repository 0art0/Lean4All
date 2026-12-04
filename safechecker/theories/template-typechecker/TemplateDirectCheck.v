From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC Require PCUICPrimitiveFree PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICWfUniverses PCUICAnnotatedSpine PCUICConversionBoundary.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst UniversesDec Universes Reflect.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICContextSelfInstantiation PCUICUnivSubstitutionConv.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionSimulations TemplateConversionSplitTotality TemplateAnnotationSearch TemplateDirectConversionModel TemplateConversionBackend TemplateConversionEnvironmentModel TemplateConversionAgreements TemplateBidirectional TemplateBlockReadback TemplateStaged.
From Partial Require Util Partial.
From Equations Require Equations.
From Stdlib Require ssreflect ssrbool.

From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralInference TemplateNatLiteralRule PCUICNatLiteralViewBridge.
From MetaRocq.Template Require Import TemplateNatRegistration.
From MetaRocq.PCUIC Require Import PCUICNatLiteralShape.
(** * TemplateDirectCheck *)
(** * Structural checking of Template syntax

    The core checks variables, sorts, products, lambdas, let-bindings,
    constants and application spines. All computational terms are Template
    terms. PCUIC witnesses are
    used only in propositions proving soundness and definedness.

    A successful recursive inference precedes every head exposure. Argument
    conversion compares an inferred type with an already sorted domain.
    Unsupported constructors are rejected by this fragment; this is not yet
    the replacement for the environment checker. *)
Import PCUICPrimitiveFree.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst UniversesDec Universes Reflect.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICWfUniverses.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionSimulations TemplateConversionSplitTotality TemplateAnnotationSearch TemplateDirectConversionModel TemplateConversionBackend TemplateConversionEnvironmentModel.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
From MetaRocq.SafeChecker Require TemplateConversionCumul TemplateConversionCumulSound PCUICRaiseLift.
From MetaRocq.PCUIC Require Import PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require PCUICChainCollapse PCUICRaiseJoin.
From MetaRocq.PCUIC.Syntax Require PCUICLiftSubst.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningTyp.
From MetaRocq.PCUIC Require PCUICSubstitution.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.
Module T := Ast.
Module E := Ast.Env.
Module TB := TemplateBasicAst.

(** The outer recursion is structural and has no budget. With certified
    metadata, [None] rejects this fragment, including unsupported syntax.
    Partiality in the generic interface belongs to the imported operations. *)
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Definition direct_bind {X Y} (p : partial (option X))
    (k : X -> partial (option Y)) : partial (option Y) :=
  p_bind p (fun answer => match answer with Some x => k x | None => p_ret None end).
Local Notation "'let*' x ':=' p 'in' q" :=
  (direct_bind p (fun x => q)) (at level 10, x pattern, p at level 100, q at level 200).

Definition direct_head declarations universes
    `{backend : template_split_driver declarations universes} Γ A :=
  template_backend_run declarations universes (split_local (request_whnf Γ A)).

(** Instance checking consumes universe metadata only. The graph decision
    already used by annotation search is independent of recovery and returns
    a definite answer, including for inconsistent ambient constraints. *)
Definition direct_prepared_instanceb_reference (levels : LevelSet.t) (prepared : prepared_universes)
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

(** A declaration without universe constraints asks nothing of the ambient
    constraints: the instantiated requirement is the empty set, which every
    valuation satisfies. The constraint decision is then skipped. It is also
    skipped when every instantiated requirement is literally one of the ambient
    constraints, the common case of a declaration used at its own universe
    variables: a valuation satisfying the ambient constraints satisfies each
    of them. *)
Definition direct_prepared_instanceb (levels : LevelSet.t) (prepared : prepared_universes)
    : universes_decl -> Instance.t -> bool :=
  let check_constraints := prepared_constraints_dec prepared in
  fun univs u => match univs with
  | Monomorphic_ctx => Nat.eqb #|u| 0
  | Polymorphic_ctx (names, required) =>
      forallb (fun l => LevelSet.subset (Universe.levels l) levels) u &&
      Nat.eqb #|u| #|names| &&
      (if UnivConstraintSet.is_empty required then true
       else
         let instantiated := subst_instance_cstrs u required in
         if UnivConstraintSet.subset instantiated (prepared_constraints prepared)
         then true
         else if check_constraints instantiated then true else false)
  end.

Lemma subst_instance_cstrs_is_empty u required :
  UnivConstraintSet.is_empty required = true ->
  UnivConstraintSet.Empty (subst_instance_cstrs u required).
Proof.
  intro empty. apply UnivConstraintSet.is_empty_spec in empty.
  apply UnivConstraintSetProp.elements_Empty in empty.
  unfold subst_instance_cstrs. rw UnivConstraintSet.fold_spec empty. cbn.
  apply UnivConstraintSet.empty_spec.
Qed.

Lemma direct_prepared_instanceb_exact levels prepared univs u :
  direct_prepared_instanceb levels prepared univs u =
  direct_prepared_instanceb_reference levels prepared univs u.
Proof.
  unfold direct_prepared_instanceb, direct_prepared_instanceb_reference.
  destruct univs as [|[names required]]; [reflexivity|].
  destruct (UnivConstraintSet.is_empty required) eqn:empty.
  - destruct (prepared_constraints_dec prepared (subst_instance_cstrs u required)) as [|invalid];
      [reflexivity|].
    exfalso. apply invalid. intros v sat c member.
    now apply (subst_instance_cstrs_is_empty u required empty) in member.
  - cbv zeta.
    destruct (UnivConstraintSet.subset (subst_instance_cstrs u required)
      (prepared_constraints prepared)) eqn:included; [|reflexivity].
    destruct (prepared_constraints_dec prepared (subst_instance_cstrs u required)) as [|invalid];
      [reflexivity|].
    exfalso. apply invalid. intros v sat c member.
    apply sat. now apply (proj1 (UnivConstraintSet.subset_spec _ _) included).
Qed.

Definition direct_instanceb levels constraints :=
  direct_prepared_instanceb levels (prepare_universes constraints).

Lemma direct_instanceb_spec {cf : checker_flags} levels constraints univs u :
  direct_instanceb levels constraints univs u = true <->
    @consistent_instance cf levels constraints univs u.
Proof.
  unfold direct_instanceb. rw direct_prepared_instanceb_exact.
  unfold direct_prepared_instanceb_reference, consistent_instance. destruct univs as [|[names required]].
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
    `{backend : template_split_driver declarations universes} Γ (inferred : partial (option T.term)) :
    partial (option sort) :=
  let* A := inferred in
  let* H := direct_head declarations universes Γ A in
  p_ret (match H with T.tSort s => Some s | _ => None end).

(** A check is an inference followed by the comparison of the inferred type
    with the expected one at Cumul (note 105): the checked term is lifted, by
    a sort lift or by an arity lift, and Template shows neither. *)
Definition direct_check declarations universes
    `{backend : template_split_driver declarations universes} Γ
    (inferred : partial (option T.term)) A : partial (option unit) :=
  let* B := inferred in
  let* plan := direct_backend_cumul declarations universes Γ B A in
  p_ret (match plan with Some _ => Some tt | None => None end).

Definition direct_product declarations universes
    `{backend : template_split_driver declarations universes} Γ na A
    (domain : partial (option T.term))
    (codomain : unit -> partial (option T.term)) : partial (option T.term) :=
  let* sa := direct_sort declarations universes Γ domain in
  if eqb (relevance_of_sort sa) na.(binder_relevance) then
    let* sb := direct_sort declarations universes (E.vass na A :: Γ) (codomain tt) in
    p_ret (Some (T.tSort (Sort.sort_of_product sa sb)))
  else p_ret None.

(** The product view of a function type: a syntactic product is used as
    is, otherwise its weak head normal form.  Inferred types keep their raised
    products syntactically (note 65), so the codomain of a raised product is
    the one the inference built. *)
Definition direct_product_view declarations universes
    `{backend : template_split_driver declarations universes} Γ F : partial (option T.term) :=
  match F with
  | T.tProd _ _ _ => p_ret (Some F)
  | _ => direct_head declarations universes Γ F
  end.

Definition direct_application declarations universes
    `{backend : template_split_driver declarations universes} Γ
    (function_type : partial (option T.term))
    (argument : T.term -> partial (option unit)) : partial (option T.term) :=
  let* F := function_type in
  let* H := direct_product_view declarations universes Γ F in
  match H with
  | T.tProd _ A B =>
      let* _ := argument A in
      (** The argument itself is needed for dependent substitution, so the
          spine worker below supplies it after the premise has been checked. *)
      p_ret (Some B)
  | _ => p_ret None
  end.

Definition direct_lambda declarations universes
    `{backend : template_split_driver declarations universes} Γ na A
    (domain : partial (option T.term))
    (body : unit -> partial (option T.term)) : partial (option T.term) :=
  let* sa := direct_sort declarations universes Γ domain in
  if eqb (relevance_of_sort sa) na.(binder_relevance) then
    let* B := body tt in p_ret (Some (T.tProd na A B))
  else p_ret None.

Definition direct_let declarations universes
    `{backend : template_split_driver declarations universes} Γ (na : aname) b A
    (declared_type : partial (option T.term))
    (bound : T.term -> partial (option unit))
    (body : unit -> partial (option T.term)) : partial (option T.term) :=
  let* s := direct_sort declarations universes Γ declared_type in
  if eqb (relevance_of_sort s) na.(binder_relevance) then
    let* _ := bound A in
    let* B := body tt in p_ret (Some (TemplateSyntaxSharing.shared_subst0 [b] B))
  else p_ret None.

Definition direct_apply declarations universes
    `{backend : template_split_driver declarations universes} Γ a
    (function_type : partial (option T.term))
    (argument : T.term -> partial (option unit)) : partial (option T.term) :=
  let* B := direct_application declarations universes Γ function_type argument in
  p_ret (Some (TemplateSyntaxSharing.shared_subst0 [a] B)).

Fixpoint direct_spine declarations universes
    `{backend : template_split_driver declarations universes} Γ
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
    `{backend : template_split_driver declarations universes} Γ (na : aname) D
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
    `{backend : template_split_driver declarations universes} Γ (na : aname) b D
    (declared_type : partial (option T.term))
    (bound : T.term -> partial (option unit))
    (body : T.Env.context -> T.term -> partial (option unit)) (A : T.term) : partial (option unit) :=
  let* s := direct_sort declarations universes Γ declared_type in
  if eqb (relevance_of_sort s) na.(binder_relevance) then
    let* _ := bound D in body (T.Env.vdef na b D :: Γ) (TemplateSyntaxSharing.shared_lift0 1 A)
  else p_ret None.

(** * Redex heads (notes 62 and 65)

    [direct_interpolate Γc Γq C Q] walks the syntactic products of the
    inferred type [C] of a redex body (under the redex binder, context [Γc])
    along the weak head products of the expected type [Q] of its instance
    (context [Γq]), keeps the domains of [C] and replaces a final sort by the
    expected sort.  The result is checked against [Q] by the caller after
    instantiation. *)
Fixpoint direct_interpolate declarations universes
    `{backend : template_split_driver declarations universes}
    (Γc Γq : T.Env.context) (C Q : T.term) {struct C} : partial (option T.term) :=
  match C with
  | T.tProd na D C' =>
      let* HQ := direct_head declarations universes Γq Q in
      match HQ with
      | T.tProd na' E Q' =>
          let* P := direct_interpolate declarations universes
            (T.Env.vass na D :: Γc) (T.Env.vass na' E :: Γq) C' Q' in
          p_ret (Some (T.tProd na D P))
      | _ => p_ret (Some C)
      end
  | _ =>
      let* HC := direct_head declarations universes Γc C in
      let* HQ := direct_head declarations universes Γq Q in
      match HC, HQ with
      | T.tSort _, T.tSort b => p_ret (Some (T.tSort b))
      | _, _ => p_ret (Some C)
      end
  end.

(** The type at which the head of a spine is checked so that the spine
    has type [A]: walking the arguments, each is checked against the domain
    of the head type [X] inferred so far, and the codomain is interpolated
    against the type the rest of the spine requires. *)
Fixpoint direct_spine_interpolant declarations universes
    `{backend : template_split_driver declarations universes} Γ
    (X : T.term) (arguments : list (T.term * (T.term -> partial (option unit))))
    (A : T.term) {struct arguments} : partial (option T.term) :=
  match arguments with
  | [] =>
      (** A saturated spine at a sort is lifted outside the head (note 66). *)
      let* HX := direct_head declarations universes Γ X in
      let* HA := direct_head declarations universes Γ A in
      p_ret (match HX, HA with
        | T.tSort x, T.tSort a =>
            match universes.(template_sort_leq) x a with Some true => Some X | _ => Some A end
        | _, _ => Some A
        end)
  | (a, argument) :: rest =>
      let* H := direct_product_view declarations universes Γ X in
      match H with
      | T.tProd na E C =>
          let* _ := argument E in
          let* Q := direct_spine_interpolant declarations universes Γ (TemplateSyntaxSharing.shared_subst0 [a] C) rest A in
          let* P := direct_interpolate declarations universes (T.Env.vass na E :: Γ) Γ C Q in
          let* answer := infer_template_backend_conversion declarations universes Γ
            (TemplateSyntaxSharing.shared_subst0 [a] P) Q in
          p_ret (if answer then Some (T.tProd na E P) else None)
      | _ => p_ret None
      end
  end.

(** A spine whose head is checked against its interpolant. *)
Definition direct_check_spine declarations universes
    `{backend : template_split_driver declarations universes} Γ
    (head_type : partial (option T.term))
    (arguments : list (T.term * (T.term -> partial (option unit))))
    (head : T.term -> partial (option unit)) A : partial (option unit) :=
  let* X := head_type in
  let* P := direct_spine_interpolant declarations universes Γ X arguments A in
  head P.

Section Algorithm.
Context (declarations : E.global_declarations) (universes : template_universe_comparison)
    (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool).

Context `{backend : template_split_driver declarations universes}.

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

(** A string literal carries its expansion. It is accepted when that is the
    canonical expansion of its payload, its [List] instance is closed, and the
    expansion infers [String] itself. *)
Definition direct_string_literal (n : string_names) (p : string_payload) (x : T.term)
    (known : inductive -> bool) (inferred : partial (option T.term)) : partial (option T.term) :=
  if TemplateSyntaxEquality.eqb_template_term x (T.string_expansion n p) && closedu_string 0 n &&
     forallb known (string_names_inductives n) then
    direct_bind inferred (fun A =>
      p_ret (if TemplateSyntaxEquality.eqb_template_term A (T.tInd n.(sn_string) [])
             then Some (T.tInd n.(sn_string) []) else None))
  else p_ret None.

Fixpoint template_direct_infer (raw : T.term) (Γ : E.context) : partial (option T.term) :=
  match raw with
  | T.tRel n => p_ret (option_map (fun d => TemplateSyntaxSharing.shared_lift0 (S n) d.(TB.decl_type)) (nth_error Γ n))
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
  | T.tNat ind value => p_ret (template_nat_literal_type declarations ind)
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

Lemma direct_literal_lookup declarations key :
 literal_lookup declarations key = template_lookup declarations key.
Proof.
 change (literal_lookup declarations key = template_lookup_list declarations key).
 induction declarations as [|[name d] rest ih];cbn;[reflexivity|].
 destruct (eqb_spec key name), (eqb_spec name key);congruence.
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
    (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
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
  | Some A => ∥ ∑ t T, (Σ ⨾ Γ ⊢ t : T) * (trans t = raw) * (trans T = A) ∥
  end.

Definition direct_inference_correct Γ raw (inferred : partial (option T.term)) : Prop :=
  exists result, inferred ↦ result /\ direct_inference_spec Γ raw result.

(** The existing head totality theorem applies to every call made by the
    new checker once its preceding inference has succeeded. *)
Lemma direct_head_total Γ A s (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
  exists H, head (trans_local Γ) (trans A) ↦ Some (trans H) /\
    ∥ (Σ ⨾ Γ ⊢ H : tSort s) * (Σ ⨾ Γ ⊢ A ≡ H : tSort s) ∥.
Proof using wfΣ hInj hNorm hComparison translated signatures backend conversion gc pc pst.
  exact (@direct_model_head_total cf gc pc pst Σ declarations backend conversion Γ A s sorted).
Qed.

Lemma direct_product_view_total Γ A s (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
  exists H, direct_product_view declarations universes (trans_local Γ) (trans A) ↦ Some (trans H) /\
    ∥ (Σ ⨾ Γ ⊢ H : tSort s) * (Σ ⨾ Γ ⊢ A ≡ H : tSort s) ∥.
Proof using wfΣ hInj hNorm hComparison translated signatures backend conversion gc pc pst.
  destruct (direct_head_total _ _ _ sorted) as [H [run rest]].
  unfold direct_product_view. revert run. destruct (trans A) eqn:shape; intros run;
    try solve [exists H; split; [exact run|exact rest]].
  exists A. rw shape. split; [apply hasdef_ret|].
  apply sq. split; [exact sorted|]. now apply conv_Refl.
Qed.

Lemma direct_sort_correct Γ raw inferred
    (correct : direct_inference_correct Γ raw inferred) :
  exists result, sort_of (trans_local Γ) inferred ↦ result /\
    match result with
    | None => True
    | Some s => ∥ ∑ A, (Σ ⨾ Γ ⊢ A : tSort s) * (trans A = raw) ∥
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
    + apply sq. exists t. split; [|reflexivity]. rw -shape.
      eapply (typing_source_surface_core wfΣ hInj hNorm); [|exact typedH].
      eapply type_Conv; [exact typed|exact typedH|exact converted].
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma direct_chain_surface_core Γ H s : Σ ⨾ Γ ⊢ H : tSort s -> Chain Σ Γ H (source_surface_core H).
Proof.
  revert s. induction H; intros s0 h; try apply chain_nil.
  - cbn [source_surface_core].
    destruct (PCUICConversionBoundary.inversion_tUp h) as [inner _].
    exact (chain_trans (PCUICRaiseJoin.lift_core_chain h) (IHterm _ inner)).
  - exfalso. exact (arity_lift_not_sorted wfΣ hInj hNorm h).
Qed.

Lemma direct_check_correct Γ raw inferred A s
    (sorted : Σ ⨾ Γ ⊢ A : tSort s)
    (correct : direct_inference_correct Γ raw inferred) :
  exists result, check (trans_local Γ) inferred (trans A) ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ t, (Σ ⨾ Γ ⊢ t : A) * (trans t = raw) ∥
    end.
Proof using wfΣ hInj hNorm hComparison translated signatures backend conversion gc pc pst gcc.
  destruct correct as [[B|] [computed sound]].
  - destruct sound as [[t [X [[typed erased] type_erased]]]]. subst B raw.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sx sortedX].
    destruct (@direct_model_conv_total cf gc pc pst Σ declarations backend conversion _ _ _ _ _
      sortedX sorted) as [[plan|] compared].
    + exists (Some tt). split.
      * eapply direct_bind_some; [exact computed|].
        eapply direct_bind_some; [exact compared|apply hasdef_ret].
      * destruct (@direct_model_conv_sound cf gc pc pst Σ declarations backend conversion _ _ _ _ _ _
          sortedX sorted compared) as [_ [raised]].
        destruct (PCUICRaiseLift.raise_lift wfΣ hNorm hInj hComparison typed sorted raised)
          as [t' [typed' shape]].
        apply sq. exists t'. split; [exact typed'|].
        destruct shape as [->|[P [b ->]]]; [reflexivity|apply TemplateConversionSimulations.TemplateConversionReduction.trans_up_at].
    + exists None. split; [|exact I].
      eapply direct_bind_some; [exact computed|].
      eapply direct_bind_some; [exact compared|apply hasdef_ret].
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

(** A checker at a checked position: for every sorted expected type, the
    run terminates, and acceptance yields an annotated term of that type
    erasing to the checked raw term. *)
Definition direct_check_contract Γ raw (checker : T.term -> partial (option unit)) : Prop :=
  forall A s, Σ ⨾ Γ ⊢ A : tSort s ->
    exists result, checker (trans A) ↦ result /\
      match result with
      | None => True
      | Some _ => ∥ ∑ t, (Σ ⨾ Γ ⊢ t : A) * (trans t = raw) ∥
      end.

Lemma direct_check_contract_of Γ raw inferred
    (correct : direct_inference_correct Γ raw inferred) :
  direct_check_contract Γ raw (check (trans_local Γ) inferred).
Proof using wfΣ hInj hNorm hComparison translated signatures backend conversion gc pc pst gcc.
  intros A s sorted. exact (direct_check_correct Γ raw inferred A s sorted correct).
Qed.

Lemma direct_check_lambda_correct Γ (wfΓ : wf_local Σ Γ) na rawD rawb domain body fallback
    (domain_correct : direct_inference_correct Γ rawD domain)
    (body_correct : forall s D, Σ ⨾ Γ ⊢ D : tSort s -> trans D = rawD ->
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
  rw shapeH in cA.
  destruct (source_surface_core_typing_sort wfΣ hInj hNorm typedH) as [sc typedP]. rw shapeH in typedP.
  destruct (inversion_tProd typedP) as [domainP sortedBp].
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
      Σ ⨾ Γ ⊢ D : tSort s -> Σ ⨾ Γ ⊢ b : D ->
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
    rw (PCUICLiftSubst.simpl_subst' [b] A 0 0 1 eq_refl (Nat.le_refl 0)) PCUICLiftSubst.lift0_id in typedL. exact typedL.
  - cbn [trans]. now rw erasedt.
Qed.

Lemma direct_product_correct Γ na rawA rawB domain codomain
    (domain_correct : direct_inference_correct Γ rawA domain)
    (codomain_correct : forall sa A,
      Σ ⨾ Γ ⊢ A : tSort sa -> trans A = rawA ->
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
      Σ ⨾ Γ ⊢ A : tSort sa -> trans A = rawA ->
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
      Σ ⨾ Γ ⊢ A : tSort s -> Σ ⨾ Γ ⊢ b : A ->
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
    destruct (direct_product_view_total _ _ _ sortedX) as [H [exposed [[typedH converted]]]].
    destruct (trans H) eqn:shape;
      try solve [exists None; split; [unfold direct_apply; apply direct_bind_none;
        unfold direct_application; eapply direct_bind_some; [exact computed|];
        eapply direct_bind_some; [exact exposed|apply hasdef_ret]|exact I]].
    destruct (template_trans_product_inv _ _ _ _ shape)
      as [sa [sb [A [B [[shapeH erasedA] erasedB]]]]].
    assert (typedf : typing Σ Γ f (tProd na sa sb A B)).
    { rw -shapeH. eapply (typing_source_surface_core wfΣ hInj hNorm); [|exact typedH].
      eapply type_Conv; [exact typed|exact typedH|exact converted]. }
    destruct (source_surface_core_typing_sort wfΣ hInj hNorm typedH) as [sc typedC]. rw shapeH in typedC.
    (* MERGE-CHECK: theirs (16ba0db1b) made inversion_tProd independent of wfΣ, so the (wfΣ := wfΣ) argument was dropped here and at the other inversion_tProd calls of this file *)
    destruct (inversion_tProd typedC) as [domain sortedB].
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

Definition direct_typed_preimage Γ (result : option T.term) : Prop :=
  match result with
  | None => True
  | Some P => ∥ ∑ Pp sP, (Σ ⨾ Γ ⊢ Pp : tSort sP) * (trans Pp = P) ∥
  end.

Lemma direct_interpolate_leaf Γc Γq Cp sC Qp sQ
    (hC : Σ ⨾ Γc ⊢ Cp : tSort sC) (hQ : Σ ⨾ Γq ⊢ Qp : tSort sQ) :
  exists result,
    (let* HC := head (trans_local Γc) (trans Cp) in
     let* HQ := head (trans_local Γq) (trans Qp) in
     match HC, HQ with
     | T.tSort _, T.tSort b => p_ret (Some (T.tSort b))
     | _, _ => p_ret (Some (trans Cp))
     end) ↦ result /\ direct_typed_preimage Γc result.
Proof using wfΣ hInj hNorm hComparison translated signatures backend conversion gc pc pst gcc.
  destruct (direct_head_total _ _ _ hC) as [HC [runC _]].
  destruct (direct_head_total _ _ _ hQ) as [HQ [runQ [[typedHQ _]]]].
  revert runC runQ. destruct (trans HC) eqn:shapeC; intros runC runQ;
    destruct (trans HQ) eqn:shapeQ; intros;
    try solve [eexists; split;
      [eapply direct_bind_some; [exact runC|]; eapply direct_bind_some; [exact runQ|]; apply hasdef_ret
      |cbn; apply sq; exists Cp, sC; split; [exact hC|reflexivity]]].
  eexists; split.
  - eapply direct_bind_some; [exact runC|]. eapply direct_bind_some; [exact runQ|]. apply hasdef_ret.
  - cbn. apply template_trans_sort_inv in shapeQ.
    destruct (source_surface_core_typing_sort wfΣ hInj hNorm typedHQ) as [sq' hs]. rw shapeQ in hs.
    apply sq. exists (tSort s0), (Sort.super s0). split; [|reflexivity].
    exact (type_Sort _ _ _ (typing_wf_local hC) (typing_sort_wf wfΣ hs)).
Qed.

Lemma direct_interpolate_correct C : forall Γc Γq Cp sC Qp sQ,
  Σ ⨾ Γc ⊢ Cp : tSort sC -> Σ ⨾ Γq ⊢ Qp : tSort sQ -> trans Cp = C ->
  exists result, direct_interpolate declarations universes (trans_local Γc) (trans_local Γq) C (trans Qp)
    ↦ result /\ direct_typed_preimage Γc result.
Proof using wfΣ hInj hNorm hComparison translated signatures backend conversion gc pc pst gcc.
  induction C; intros Γc Γq Cp sC Qp sQ hC hQ eC;
    try solve [cbn [direct_interpolate]; rw -eC; exact (direct_interpolate_leaf _ _ _ _ _ _ hC hQ)].
  cbn [direct_interpolate].
  destruct (direct_head_total _ _ _ hQ) as [HQ [runQ [[typedHQ _]]]].
  revert runQ. destruct (trans HQ) eqn:shapeQ; intros runQ;
    try solve [eexists; split; [eapply direct_bind_some; [exact runQ|]; apply hasdef_ret
      |cbn; apply sq; exists Cp, sC; split; [exact hC|exact eC]]].
  destruct (template_trans_product_inv _ _ _ _ shapeQ) as [sE [sQ' [E [Q' [[coreQ eE] eQ']]]]].
  destruct (source_surface_core_typing_sort wfΣ hInj hNorm typedHQ) as [sq' hcQ]. rw coreQ in hcQ.
  destruct (inversion_tProd hcQ) as [domQ sortedQ'].
  destruct (template_trans_product_inv _ _ _ _ eC) as [sa [sb [D [C' [[coreC eD] eC']]]]].
  destruct (source_surface_core_typing_sort wfΣ hInj hNorm hC) as [sc hcC]. rw coreC in hcC.
  destruct (inversion_tProd hcC) as [domC sortedC'].
  destruct (IHC2 (Γc ,, vass na sa D) (Γq ,, vass na0 sE E) C' sb Q' sQ' sortedC' sortedQ' eC')
    as [[P|] [runP specP]].
  - exists (Some (Ast.tProd na C1 P)); split.
    + eapply direct_bind_some; [exact runQ|]. cbv beta iota. rw -eD -eE -eQ'.
      eapply direct_bind_some; [exact runP|]. apply hasdef_ret.
    + destruct specP as [[Pp [sP [hP eP]]]].
      apply sq. exists (tProd na sa sP D Pp), (Sort.sort_of_product sa sP). split.
      * now apply type_Prod.
      * cbn [trans]. now rw eD eP.
  - exists None. split; [|exact I].
    eapply direct_bind_some; [exact runQ|]. cbv beta iota. rw -eD -eE -eQ'.
    now apply direct_bind_none.
Qed.

Definition direct_spine_target Γ Ap (arguments : list (T.term * (T.term -> partial (option unit))))
    (result : option T.term) : Prop :=
  match result with
  | None => True
  | Some P => ∥ ∑ Pp sP, (Σ ⨾ Γ ⊢ Pp : tSort sP) * (trans Pp = P) *
      (forall h, Σ ⨾ Γ ⊢ h : Pp ->
        ∥ ∑ t, (Σ ⨾ Γ ⊢ t : Ap) * (trans t = T.mkApps (trans h) (map fst arguments)) ∥) ∥
  end.

Lemma direct_spine_interpolant_correct Γ Ap sA (sortedA : Σ ⨾ Γ ⊢ Ap : tSort sA) arguments :
  All (fun a => direct_check_contract Γ a.1 a.2) arguments ->
  forall Xp sX, Σ ⨾ Γ ⊢ Xp : tSort sX ->
  exists result, direct_spine_interpolant declarations universes (trans_local Γ) (trans Xp) arguments (trans Ap)
    ↦ result /\ direct_spine_target Γ Ap arguments result.
Proof using wfΣ hInj hNorm hComparison translated signatures backend conversion gc pc pst gcc.
  intros correct. induction correct as [|[a argument] rest d rest_correct ih]; intros Xp sX hX.
  { destruct (direct_head_total _ _ _ hX) as [HX [exposedX [[typedHX convX]]]].
    destruct (direct_head_total _ _ _ sortedA) as [HA [exposedA [[typedHA convA]]]].
    assert (target : direct_spine_target Γ Ap [] (Some (trans Ap))).
    { apply sq. exists Ap, sA. split; [split; [exact sortedA|reflexivity]|].
      intros h typedh. apply sq. exists h. split; [exact typedh|reflexivity]. }
    eexists. split.
    { cbn [direct_spine_interpolant]. eapply direct_bind_some; [exact exposedX|].
      eapply direct_bind_some; [exact exposedA|]. apply hasdef_ret. }
    cbv beta iota.
    destruct (trans HX) eqn:eX; try exact target; destruct (trans HA) eqn:eA; try exact target.
    lazymatch goal with
    | eX : trans HX = T.tSort ?x, eA : trans HA = T.tSort ?a |- _ =>
      destruct (template_sort_leq _ x a) as [[]|] eqn:leq; try exact target;
      apply TemplateConversionCumulSound.template_sort_leq_sound in leq;
      apply template_trans_sort_inv in eX, eA;
      apply sq; exists Xp, sX; split; [split; [exact hX|reflexivity]|];
      intros h typedh;
      pose proof (typing_source_surface_core wfΣ hInj hNorm (PCUICChainCollapse.chain_retype wfΣ
        (chain_cons (sX; convX) (chain_nil Σ Γ HX)) typedh) typedHX) as tb;
      rw eX in tb;
      destruct (source_surface_core_typing_sort wfΣ hInj hNorm typedHA) as [sa' ha]; rw eA in ha;
      pose proof (type_Up Σ Γ h x a tb (typing_sort_wf wfΣ ha) leq) as lifted;
      pose proof (chain_trans (chain_cons (sA; convA) (chain_nil Σ Γ HA))
        (direct_chain_surface_core Γ HA sA typedHA)) as cA;
      rw eA in cA;
      apply sq; exists (tUp x a h); split; [|reflexivity];
      exact (PCUICChainCollapse.chain_retype wfΣ (chain_sym cA) lifted)
    end. }
  cbn [direct_spine_interpolant fst snd] in *.
  destruct (direct_product_view_total _ _ _ hX) as [H [runH [[typedH _]]]].
  revert runH. destruct (trans H) eqn:shape; intros runH;
    try solve [exists None; split; [eapply direct_bind_some; [exact runH|]; apply hasdef_ret|exact I]].
  destruct (template_trans_product_inv _ _ _ _ shape) as [sa [sb [E [C [[coreH eE] eC]]]]].
  subst t1 t2.
  destruct (source_surface_core_typing_sort wfΣ hInj hNorm typedH) as [sc hcore]. rw coreH in hcore.
  destruct (inversion_tProd hcore) as [domain sortedC].
  destruct (d _ _ (unlift_TypUniv domain)) as [[[]|] [checked sounda]];
    idtac.
  2:{ exists None. split; [|exact I]. eapply direct_bind_some; [exact runH|].
      now apply direct_bind_none. }
  destruct sounda as [[ap [typeda eraseda]]].
  pose proof (sortedX' := PCUICSubstitution.substitution0 (wfΣ := wfΣ) sortedC typeda).
  cbn in sortedX'.
  destruct (ih _ _ sortedX') as [[Q|] [runQ specQ]];
    rw trans_subst in runQ; cbn [map trans] in runQ; rw eraseda in runQ.
  2:{ exists None. split; [|exact I]. eapply direct_bind_some; [exact runH|].
      eapply direct_bind_some; [exact checked|]. now apply direct_bind_none. }
  destruct specQ as [[Qp [sQ [[hQ eQ] hk]]]]. subst Q.
  destruct (direct_interpolate_correct (trans C) (Γ ,, vass na sa E) Γ C sb Qp sQ sortedC hQ eq_refl)
    as [[P|] [runP specP]].
  2:{ exists None. split; [|exact I]. eapply direct_bind_some; [exact runH|].
      eapply direct_bind_some; [exact checked|]. eapply direct_bind_some; [exact runQ|].
      now apply direct_bind_none. }
  destruct specP as [[Pp [sP [hP eP]]]]. subst P.
  pose proof (sortedI := PCUICSubstitution.substitution0 (wfΣ := wfΣ) hP typeda). cbn in sortedI.
  destruct (@direct_model_types_total cf gc pc pst Σ declarations backend conversion _ _ _ _ _
    sortedI hQ) as [answer [compared agrees]].
  rw trans_subst in compared. cbn [map trans] in compared. rw eraseda in compared.
  exists (if answer then Some (Ast.tProd na (trans E) (trans Pp)) else None). split.
  { eapply direct_bind_some; [exact runH|]. eapply direct_bind_some; [exact checked|].
    eapply direct_bind_some; [exact runQ|]. eapply direct_bind_some; [exact runP|].
    eapply direct_bind_some; [exact compared|]. apply hasdef_ret. }
  destruct answer; [|exact I].
  destruct (proj1 agrees eq_refl) as [chained].
  apply sq. exists (tProd na sa sP E Pp), (Sort.sort_of_product sa sP). split; [split|].
  - now apply type_Prod.
  - reflexivity.
  - intros h typedh.
    pose proof (applied := type_App Σ Γ h na E Pp sa sP ap domain hP typedh typeda).
    destruct (hk _ (PCUICChainCollapse.chain_retype wfΣ chained applied)) as [[t [typedt erasedt]]].
    apply sq. exists t. split; [exact typedt|]. rw erasedt.
    cbn [trans map fst]. rw eraseda.
    now rw -(AstUtils.mkApps_app (trans h) [a] (map fst rest)).
Qed.

Lemma direct_check_spine_correct Γ rawf arguments head_type head
    (type_correct : direct_inference_correct Γ rawf head_type)
    (arguments_correct : All (fun a => direct_check_contract Γ a.1 a.2) arguments)
    (head_correct : direct_check_contract Γ rawf head) :
  direct_check_contract Γ (T.mkApps rawf (map fst arguments))
    (direct_check_spine declarations universes (trans_local Γ) head_type arguments head).
Proof using wfΣ hInj hNorm hComparison translated signatures backend conversion gc pc pst gcc.
  intros A s sorted. unfold direct_check_spine.
  destruct type_correct as [[X|] [computed sound]].
  2:{ exists None. split; [now apply direct_bind_none|exact I]. }
  destruct sound as [[f [Xp [[typedf _] erasedX]]]]. subst X.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typedf) as [sx sortedX].
  destruct (direct_spine_interpolant_correct Γ A s sorted arguments arguments_correct Xp sx sortedX)
    as [[P|] [runP specP]].
  2:{ exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|].
      now apply direct_bind_none. }
  destruct specP as [[Pp [sP [[hP eP] hk]]]]. subst P.
  destruct (head_correct _ _ hP) as [[[]|] [checked soundh]].
  2:{ exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|].
      eapply direct_bind_some; [exact runP|exact checked]. }
  exists (Some tt). split.
  - eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact runP|exact checked].
  - destruct soundh as [[h [typedh erasedh]]].
    destruct (hk _ typedh) as [[t [typedt erasedt]]].
    apply sq. exists t. split; [exact typedt|]. now rw erasedt erasedh.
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
  - rw prim_type_equation_1. reflexivity.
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
  - rw prim_type_equation_2. reflexivity.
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
  - rw prim_type_equation_3. reflexivity.
Qed.

Lemma direct_check_all_correct Γ A s (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
  forall xs values, All2 (fun x v => direct_check_contract Γ x v) xs values ->
  exists result, direct_check_all values (trans A) ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ xs', All (fun x => Σ ⨾ Γ ⊢ x : A) xs' * (map trans xs' = xs) ∥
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
  - rw prim_type_equation_4. cbn zeta. unfold a. cbn [trans array_type array_universe]. try rw erasedA. reflexivity.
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
    Some (trans cb.(cst_type)@[inst]).
Proof.
  unfold direct_constant. rw (template_view_constant _ _ (@direct_environment_view cf Σ declarations signatures translated) _ _ declared).
  cbn [trans_constant_body E.cst_universes E.cst_type].
  rw (proj2 (valid_instance_spec _ _) consistent) trans_subst_instance. apply hasdef_ret.
Qed.

Corollary template_direct_constant_complete Γ kn inst cb
    (declared : declared_constant Σ kn cb)
    (consistent : consistent_instance_ext Σ cb.(cst_universes) inst) :
  template_direct_infer declarations universes valid_sort valid_instance
    (Ast.tConst kn inst) Γ ↦ Some (trans cb.(cst_type)@[inst]).
Proof. now apply direct_constant_complete. Qed.


(** Keep the application-shape split separate from the recursive correctness
    proof: splitting here would copy its induction hypothesis and witnesses. *)
Local Lemma direct_mkApps_nonapp f a args :
  T.isApp f = false -> T.mkApps f (a :: args) = T.tApp f (a :: args).
Proof. destruct f; cbn; intros; congruence. Qed.

(** One induction proves both definedness on arbitrary raw input and
    soundness of success. The context is certified, but the input term is not. *)
Lemma direct_nat_literal_correct Γ ind value (wfΓ : wf_local Σ Γ) :
 direct_inference_correct Γ (T.tNat ind value)
   (p_ret (template_nat_literal_type declarations ind)).
Proof.
 destruct ind as [key member]. unfold template_nat_literal_type;cbn [inductive_ind inductive_mind].
 destruct (Nat.eqb member 0) eqn:index;
   [apply Nat.eqb_eq in index;subst member|exists None;split;[apply hasdef_ret|exact I]].
 rw direct_literal_lookup.
 destruct (template_lookup declarations key) as [[cb|raw]|] eqn:found;
   try solve [exists None;split;[apply hasdef_ret|exact I]].
 destruct (template_nat_rule_shapeb raw) eqn:valid;
   [|exists None;split;[apply hasdef_ret|exact I]].
 destruct (direct_global_lookup translated key (E.InductiveDecl raw) found)
   as [[cb|md] [declared erased]];cbn [trans_global_decl] in erased;[discriminate|].
 assert (block : trans_minductive_body key md = Some raw).
 { destruct (trans_minductive_body key md);cbn in erased;[|discriminate].
   now injection erased as <-. }
 exists (Some (T.tInd (mkInd key 0) [])). split;[apply hasdef_ret|].
 apply sq. exists (tNat (mkInd key 0) value),(tInd (mkInd key 0) [] []).
 split;[split;[|reflexivity]|reflexivity].
 eapply type_Nat with (view := literal_rule_view_recover key md raw
   (PCUICNatLiteralViewBridge.literal_recovery_guard_typed wfΣ hNorm hInj key md declared) block valid);
   first [eassumption|now apply wf_local_c_of_wf_local].
Qed.

Lemma direct_string_literal_correct Γ n p x known inferred (wfΓ : wf_local Σ Γ)
    (known_sound : forall ind, known ind = true -> registered_inductive Σ.1 ind = true)
    (correct : direct_inference_correct Γ x inferred) :
  direct_inference_correct Γ (T.tStr n p x) (direct_string_literal n p x known inferred).
Proof.
  unfold direct_string_literal.
  destruct (TemplateSyntaxEquality.eqb_template_term_spec x (T.string_expansion n p)) as [hx|];
    [|exists None; split; [apply hasdef_ret|exact I]].
  destruct (closedu_string 0 n) eqn:hu; [|exists None; split; [apply hasdef_ret|exact I]].
  destruct (forallb known (string_names_inductives n)) eqn:hb;
    [|exists None; split; [apply hasdef_ret|exact I]].
  cbn [andb].
  assert (registered : string_registered Σ.1 n).
  { unfold string_registered. rw hu. cbn [andb].
    eapply forallb_impl; [|exact hb]. intros ind _ hk. exact (known_sound ind hk). }
  destruct correct as [[A|] [computed sound]];
    [|exists None; split; [apply direct_bind_none; exact computed|exact I]].
  destruct (TemplateSyntaxEquality.eqb_template_term A (T.tInd n.(sn_string) [])) eqn:hA0.
  2:{ exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|].
      cbv beta. rw hA0. apply hasdef_ret. }
  exists (Some (T.tInd n.(sn_string) [])). split.
  { eapply direct_bind_some; [exact computed|]. cbv beta. rw hA0. apply hasdef_ret. }
  destruct (TemplateSyntaxEquality.eqb_template_term_spec A (T.tInd n.(sn_string) [])) as [hA|];
    [|discriminate hA0].
  destruct sound as [[t [T0 [[typed erased] type_erased]]]]. rw hA in type_erased.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
  assert (decomposed : AstUtils.decompose_app (trans T0) = (T.tInd n.(sn_string) [], [])).
  { rw type_erased. reflexivity. }
  destruct (TemplateConversionSimulation.template_trans_inductive_typed wfΣ hInj hNorm typed sorted decomposed)
    as [args [s' [[ea ty] _]]].
  destruct args; [|discriminate]. apply sq.
  exists (tStr n p t), (PCUICEraseAnnotations.string_type n).
  split; [split|reflexivity].
  - eapply type_Str; [exact ty|exact registered|].
    apply trans_string_shape_inv. rw erased. exact hx.
  - cbn [trans]. rw erased. reflexivity.
Qed.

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
      split; [split; [eapply type_Rel; [exact wfΓ|eassumption]|reflexivity]|].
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
  - now apply direct_nat_literal_correct.
Qed.

Corollary template_direct_infer_total raw Γ (wfΓ : wf_local Σ Γ) :
  defined (template_direct_infer declarations universes valid_sort valid_instance raw (trans_local Γ)).
Proof.
  destruct (template_direct_infer_correct raw Γ wfΓ) as [result [[terminates value] sound]].
  exact terminates.
Qed.

Corollary template_direct_infer_sound raw Γ A (wfΓ : wf_local Σ Γ) :
  template_direct_infer declarations universes valid_sort valid_instance raw (trans_local Γ) ↦ Some A ->
  ∥ ∑ t T, (Σ ⨾ Γ ⊢ t : T) * (trans t = raw) * (trans T = A) ∥.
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
    (wfΣ : ∥ wf Σ ∥) (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hretroW : ∥ RetroknowledgeWellformed Σ ∥)
    (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
    (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
    (translated : ∥ trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations ∥)
    (levels_agree : levels = global_ext_levels Σ)
    (constraints_agree : constraints = Σ)
    (retro_agree : retro = Σ.1.(PCUICEnvironment.retroknowledge))
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s).

Definition template_direct_infer_domain raw Γ
    (context_certificate : ∥ ∑ Δ, wf_local Σ Δ * (trans_local Δ = Γ) ∥) :
    defined (template_direct_infer declarations (template_environment_universes constraints retro (template_summary_of declarations))
      valid_sort (direct_instanceb levels constraints) raw Γ).
Proof.
  destruct wfΣ as [wfΣ0], hInj as [hInj0], hHeads as [hQuot0], hretroW as [retro0], hNorm as [hNorm0],
    hComparison as [hComparison0], translated as [translated0],
    context_certificate as [[Δ [wfΔ erased]]].
  subst Γ levels constraints retro.
  try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated0).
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
    ∥ wf Σ ∥ -> ∥ DeepTypeCtorInjStatement Σ ∥ -> ∥ DeclarativeNeutralInjectivity Σ ∥ -> ∥ RetroknowledgeWellformed Σ ∥ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥ ->
    ∥ DeclarativeComparisonInjectivity Σ ∥ ->
    ∥ trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations ∥ ->
    levels = global_ext_levels Σ -> constraints = Σ -> retro = Σ.1.(PCUICEnvironment.retroknowledge) ->
    (forall s, valid_sort s = true <-> wf_sort Σ s) ->
    ∥ ∑ Δ, wf_local Σ Δ * (trans_local Δ = Γ) ∥ ->
    direct_checking_certificate declarations levels constraints retro valid_sort Γ.

Definition direct_certificate_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort raw Γ
    (certificate : direct_checking_certificate declarations levels constraints retro valid_sort Γ) :
    defined (template_direct_infer declarations (template_environment_universes constraints retro (template_summary_of declarations))
      valid_sort (direct_instanceb levels constraints) raw Γ).
Proof.
  destruct certificate as [cf gcc Σ wfΣ hInj hHeads hretroW hNorm hComparison translated lvs agrees retroEq sorts context].
  exact (template_direct_infer_domain declarations levels constraints retro valid_sort wfΣ hInj hHeads hretroW hNorm
    hComparison translated lvs agrees retroEq sorts raw Γ context).
Qed.

Definition infer_template_direct {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort raw Γ
    (certificate : direct_checking_certificate declarations levels constraints retro valid_sort Γ) : option T.term :=
  value (template_direct_infer declarations (template_environment_universes constraints retro (template_summary_of declarations))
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
  revert computed. try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated). intro computed.
  destruct (template_direct_infer_sound wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract wfΣ declarations translated)
    (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) raw Δ A wfΔ computed) as [[t [T [[typed erasedt] erasedT]]]].
  apply sq. exists cf, Σ, Δ, t, T. repeat split; assumption || reflexivity.
Qed.

(** * TemplateDirectCheckHeads *)
Set Default Goal Selector "1".
(** * Direct checking of bare global heads

    Declaration telescopes determine both the inferred type and a Template
    view of a bare head. Annotated eta expansions occur only in the proof.
    The view is needed when a checked head enters a dependent type or context.
    There is no search, reduction, or annotation recovery in these workers. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary PCUICConversionBoundary.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICContextSelfInstantiation PCUICUnivSubstitutionConv.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionFoundations TemplateConversionAgreements TemplateBlockReadback TemplateBidirectional TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateStaged.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

(** A lambda telescope's type substitutes local definitions, as does the
    typing rule for let expressions. This is a structural Template operation. *)
Fixpoint direct_abstract_type (Δ : Ast.Env.context) (A : Ast.term) : Ast.term :=
  match Δ with
  | [] => A
  | d :: Δ => direct_abstract_type Δ
      (match d.(TemplateBasicAst.decl_body) with
       | None => Ast.tProd d.(TemplateBasicAst.decl_name) d.(TemplateBasicAst.decl_type) A
       | Some b => TemplateSyntaxSharing.shared_subst0 [b] A
       end)
  end.

Definition direct_inductive_head md id ind inst : Ast.term * Ast.term :=
  let Δ := List.rev (template_inductive_telescope inst md id) in
  let args := template_context_arguments Δ 0 in
  (template_abstract Δ (Ast.mkApps (Ast.tInd ind inst) args),
   direct_abstract_type Δ (Ast.tSort (subst_instance inst id.(Ast.Env.ind_sort)))).

Definition direct_constructor_result ind inst md cd Δ args : Ast.term :=
  let indices := map (fun t =>
    TemplateSyntaxSharing.shared_subst0 (List.rev args) (template_expand_lets Δ
      (TemplateSyntaxSharing.shared_subst (template_inductive_subst ind inst md)
        (#|md.(Ast.Env.ind_params)| + #|cd.(Ast.Env.cstr_args)|)
        (subst_instance inst t)))) cd.(Ast.Env.cstr_indices) in
  Ast.mkApps (Ast.tInd ind inst)
    (firstn (template_assumptions md.(Ast.Env.ind_params)) args ++ indices).

Definition direct_constructor_head md cd ind k inst : Ast.term * Ast.term :=
  let Δ := List.rev (template_constructor_telescope ind inst md cd) in
  let args := template_context_arguments Δ 0 in
  (template_abstract Δ (Ast.mkApps (Ast.tConstruct ind k inst) args),
   direct_abstract_type Δ (direct_constructor_result ind inst md cd Δ args)).

Definition direct_signature_context inst md id : Ast.Env.context :=
  TemplateBasicAst.map_context (subst_instance inst) (id.(signature_indices) ++ md.(signature_params)).
Definition direct_signature_head md id ind inst : Ast.term * Ast.term :=
  let Δ := direct_signature_context inst md id in
  (template_abstract Δ (Ast.mkApps (Ast.tInd ind inst) (template_context_arguments Δ 0)),
   direct_abstract_type Δ (Ast.tSort (subst_instance inst id.(signature_sort)))).

Definition direct_global_head declarations
    `{signatures : direct_signature_backend declarations}
    (valid_instance : universes_decl -> Instance.t -> bool) raw : option (Ast.term * Ast.term) :=
  match raw with
  | Ast.tInd ind inst =>
      match @direct_signature_lookup declarations signatures ind with
      | Some (md, id) => if valid_instance md.(signature_universes) inst
          then Some (direct_signature_head md id ind inst) else None
      | None => None
      end
  | Ast.tConstruct ind k inst =>
      match template_constructor declarations ind k with
      | Some (md, cd) => if valid_instance md.(Ast.Env.ind_universes) inst
          then Some (direct_constructor_head md cd ind k inst) else None
      | None => None
      end
  | _ => None
  end.

Lemma direct_abstract_type_trans Δ A s :
  direct_abstract_type (trans_local Δ) (trans A) =
    trans (it_type_of_lambda_or_LetIn Δ (A, s)).1.
Proof.
  induction Δ as [|[na [b|] T sd] Δ ih] in A, s |- *; [reflexivity| |].
  - cbn [trans_local map trans_decl direct_abstract_type].
    change (direct_abstract_type (trans_local Δ) (Ast.subst [trans b] 0 (trans A)) =
      trans (it_type_of_lambda_or_LetIn Δ (subst0 [b] A, s)).1).
    pose proof (eq := trans_subst A [b] 0). cbn [map] in eq.
    rw -eq. exact (ih (subst0 [b] A) s).
  - cbn [trans_local map trans_decl direct_abstract_type].
    exact (ih (tProd na sd s T A) (Sort.sort_of_product sd s)).
Qed.

Lemma direct_telescope_trans Δ :
  List.rev (trans_local (List.rev Δ)) = trans_local Δ.
Proof. unfold trans_local. now rw -map_rev List.rev_involutive. Qed.

Lemma direct_translated_universes kn md raw :
  trans_minductive_body kn md = Some raw -> raw.(Ast.Env.ind_universes) = md.(ind_universes).
Proof.
  unfold trans_minductive_body. destruct (map_option_out _); [|discriminate].
  intro eq. inversion eq. reflexivity.
Qed.

Lemma direct_inductive_head_trans kn md id rmd rid ind inst s
    (block : trans_minductive_body kn md = Some rmd)
    (body : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) :
  direct_inductive_head rmd rid ind inst =
    (trans (it_mkLambda_or_LetIn (ind_telescope md id inst) (tSort id.(ind_sort)@[inst]) s
      (tInd ind inst (to_extended_list (ind_telescope md id inst)))),
     trans (it_type_of_lambda_or_LetIn (ind_telescope md id inst)
       (tSort id.(ind_sort)@[inst], s)).1).
Proof.
  unfold direct_inductive_head.
  rw (template_inductive_telescope_trans _ _ _ _ _ _ block body) direct_telescope_trans.
  rw (template_translated_sort _ _ _ _ _ _ body) template_context_arguments_trans.
  rw trans_it_mkLambda_or_LetIn. f_equal.
  exact (direct_abstract_type_trans _ (tSort id.(ind_sort)@[inst]) s).
Qed.

Lemma direct_signature_context_trans md id inst :
  direct_signature_context inst (trans_mutual_signature md) (trans_inductive_signature id) =
    trans_local (ind_telescope md id inst).
Proof.
  unfold direct_signature_context, ind_telescope.
  cbn [trans_mutual_signature trans_inductive_signature signature_indices signature_params].
  rw trans_local_subst_instance. unfold app_context, trans_local. now rw map_app.
Qed.
Lemma direct_signature_head_trans md id ind inst s :
  direct_signature_head (trans_mutual_signature md) (trans_inductive_signature id) ind inst =
    (trans (it_mkLambda_or_LetIn (ind_telescope md id inst) (tSort id.(ind_sort)@[inst]) s
      (tInd ind inst (to_extended_list (ind_telescope md id inst)))),
     trans (it_type_of_lambda_or_LetIn (ind_telescope md id inst)
       (tSort id.(ind_sort)@[inst], s)).1).
Proof.
  unfold direct_signature_head. rw direct_signature_context_trans.
  cbn [trans_inductive_signature signature_sort].
  rw template_context_arguments_trans trans_it_mkLambda_or_LetIn. f_equal.
  exact (direct_abstract_type_trans _ (tSort id.(ind_sort)@[inst]) s).
Qed.

Lemma direct_constructor_result_trans {cf : checker_flags} {Σ : global_env_ext}
    ind inst md rmd cd args
    (block : trans_minductive_body ind.(inductive_mind) md = Some rmd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  direct_constructor_result ind inst rmd
    (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
    (trans_local (cstr_telescope ind md cd inst)) (map trans args) =
  trans (cstr_node_type ind md cd inst args).
Proof.
  unfold direct_constructor_result, cstr_node_type, cstr_node_indices.
  rw (template_translated_parameters _ _ _ block) trans_local_length trans_context_assumptions.
  cbn [trans_constructor_body Ast.Env.cstr_args Ast.Env.cstr_indices].
  unfold abstract_block_context. rw mapi_length trans_local_length.
  cbn [trans]. rw map_app firstn_map. f_equal. f_equal.
  rw !map_map. apply map_ext. intro t.
  assert (restored : forall k,
    Ast.subst (template_inductive_subst ind inst rmd) k
      (subst_instance inst (abstract_inductive_block ind.(inductive_mind) #|md.(ind_bodies)| k
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) (trans t))) =
    subst_instance inst (trans t)).
  { intro k. unfold template_inductive_subst.
    fold (template_block_values ind.(inductive_mind) inst rmd.(Ast.Env.ind_bodies)).
    rw template_subst_block (template_translated_block_length _ _ _ block).
    pose proof (identity := subst_instance_id_mdecl Σ inst md consistent).
    rw -{1}identity -template_name_block_instance.
    now rw (name_abstract_trans _ _ _ t). }
  unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal.
  rw restored -trans_subst_instance -trans_expand_lets trans_subst map_rev. reflexivity.
Qed.

Lemma direct_constructor_head_trans {cf : checker_flags} {Σ : global_env_ext}
    ind k inst md rmd cd s
    (block : trans_minductive_body ind.(inductive_mind) md = Some rmd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  let Δ := cstr_telescope ind md cd inst in
  let A := cstr_node_type ind md cd inst (to_extended_list Δ) in
  direct_constructor_head rmd
    (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) ind k inst =
    (trans (it_mkLambda_or_LetIn Δ A s (tConstruct ind k inst (to_extended_list Δ))),
     trans (it_type_of_lambda_or_LetIn Δ (A, s)).1).
Proof.
  intros Δ A. unfold direct_constructor_head.
  rw (template_constructor_telescope_trans ind md cd rmd inst block consistent) direct_telescope_trans.
  rw template_context_arguments_trans (direct_constructor_result_trans _ _ _ _ _ _ block consistent).
  rw trans_it_mkLambda_or_LetIn. f_equal.
  exact (direct_abstract_type_trans Δ A s).
Qed.

(** Successful translated lookups reflect declared PCUIC heads. *)
Lemma direct_translated_nth_inv {X Y : Type} (f : X -> option Y) xs ys i y :
  map_option_out (map f xs) = Some ys -> nth_error ys i = Some y ->
  {x : X | (nth_error xs i = Some x) /\ (f x = Some y)}.
Proof.
  induction xs as [|x xs ih] in ys, i |- *.
  - cbn. intros same. inversion same; subst ys. destruct i; discriminate.
  - cbn [map map_option_out]. destruct (f x) as [a|] eqn:first; [|discriminate].
    destruct (map_option_out _) as [rest|] eqn:tail; [|discriminate].
    intro same. inversion same; subst ys. destruct i as [|i]; cbn [nth_error].
    + intro found. inversion found; subst a. exists x. now split.
    + intro found. destruct (ih rest i eq_refl found) as [z [position translated]].
      exists z. now split.
Qed.

Section Lookup.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    {declarations : Ast.Env.global_declarations}
    `{signatures : direct_signature_backend declarations}
    (translated : direct_environment_contract Σ declarations signatures).

Lemma direct_inductive_lookup ind rmd rid :
  template_inductive declarations ind = Some (rmd, rid) ->
  ∑ md, {id | (declared_inductive Σ ind md id /\
    (trans_minductive_body ind.(inductive_mind) md = Some rmd)) /\
    (trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid)}.
Proof.
  unfold template_inductive.
  destruct (template_lookup declarations ind.(inductive_mind)) as [[rawcb|rawmd]|] eqn:lookup;
    try discriminate.
  destruct (direct_global_lookup translated _ _ lookup) as [[cb|md] [found erased]].
  - discriminate erased.
  - cbn [trans_global_decl] in erased.
    destruct (trans_minductive_body ind.(inductive_mind) md) as [raw|] eqn:block;
      [|discriminate].
    injection erased as <-.
  cbn [option_map]. destruct (nth_error raw.(Ast.Env.ind_bodies) ind.(inductive_ind))
    as [one|] eqn:selected; [|discriminate].
  intro same. inversion same; subst raw one.
  pose proof (body := block). unfold trans_minductive_body in body.
  destruct (map_option_out _) as [bodies|] eqn:bodies_eq; [|discriminate].
  inversion body; subst rmd. cbn in selected.
  destruct (direct_translated_nth_inv _ _ _ _ _ bodies_eq selected) as [id [nth transid]].
  exists md, id. split; [split; [|exact block]|exact transid].
  apply declared_inductive_from_gen. now split.
Qed.

Lemma direct_constructor_lookup ind k rmd rcd :
  template_constructor declarations ind k = Some (rmd, rcd) ->
  ∑ md id, {cd | (declared_constructor Σ (ind, k) md id cd /\
    (trans_minductive_body ind.(inductive_mind) md = Some rmd)) /\
    (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd = rcd)}.
Proof.
  unfold template_constructor. destruct (template_inductive declarations ind)
    as [[raw one]|] eqn:lookup; [|discriminate].
  destruct (direct_inductive_lookup _ _ _ lookup) as [md [id [[declared block] body]]].
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map.
  destruct (nth_error id.(ind_ctors) k) as [cd|] eqn:selected; [|discriminate].
  cbn [option_map]. intro same. inversion same; subst rmd rcd.
  exists md, id, cd. split; [split; [now split|exact block]|reflexivity].
Qed.
Lemma direct_declared_constructor ind k md id cd
    (declared : declared_constructor Σ (ind, k) md id cd) :
  exists rmd, trans_minductive_body ind.(inductive_mind) md = Some rmd /\
    template_constructor declarations ind k = Some (rmd,
      trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd).
Proof.
  destruct (template_view_constructor _ _
    (@direct_environment_view cf Σ declarations signatures translated) _ _ _ _ _ declared)
    as [rmd [rid [[block body] lookup]]].
  exists rmd. split; [exact block|]. unfold template_constructor. rw lookup.
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map (proj2 declared).
  reflexivity.
Qed.

Lemma direct_signature_source (wfΣ : wf Σ) ind sm sb
    (found : @direct_signature_lookup declarations signatures ind = Some (sm, sb)) :
  ∑ md, {id | (declared_inductive Σ ind md id /\
    (sm = trans_mutual_signature md)) /\ (sb = trans_inductive_signature id)}.
Proof.
  assert (resolved : exists md id,
    lookup_global Σ.1.(PCUICEnvironment.declarations) ind.(inductive_mind) = Some (InductiveDecl md) /\
    nth_error md.(ind_bodies) ind.(inductive_ind) = Some id /\
    sm = trans_mutual_signature md /\ sb = trans_inductive_signature id).
  { destruct (@direct_signature_reflection cf Σ declarations signatures translated _ _ _ found)
      as [md [id [declared [block one]]]].
    destruct (declared_inductive_to_gen (wfΣ := wfΣ) declared) as [global position].
    exists md, id. repeat split; assumption. }
  destruct (lookup_global Σ.1.(PCUICEnvironment.declarations) ind.(inductive_mind))
    as [[cb|md]|] eqn:global.
  - exfalso. destruct resolved as [md [id [same rest]]]. discriminate same.
  - destruct (nth_error md.(ind_bodies) ind.(inductive_ind)) as [id|] eqn:position.
    + exists md, id. split; [split|].
      * apply declared_inductive_from_gen. now split.
      * destruct resolved as [md' [id' [same [selected [block one]]]]]. congruence.
      * destruct resolved as [md' [id' [same [selected [block one]]]]]. congruence.
    + exfalso. destruct resolved as [md' [id' [same [selected rest]]]]. congruence.
  - exfalso. destruct resolved as [md [id [same rest]]]. discriminate same.
Qed.

End Lookup.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    {declarations : Ast.Env.global_declarations}
    `{signatures : direct_signature_backend declarations}
    (translated : direct_environment_contract Σ declarations signatures)
    (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).

Lemma direct_inductive_head_sound Γ ind inst md id rmd rid
    (wfΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
    (block : trans_minductive_body ind.(inductive_mind) md = Some rmd)
    (body : trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) :
  let result := direct_inductive_head rmd rid ind inst in
  ∥ ∑ t A, (Σ ⨾ Γ ⊢ t : A) * template_adaptation (Ast.tInd ind inst) (trans t) *
      (trans t = result.1) * (trans A = result.2) ∥.
Proof.
  pose (Δ := ind_telescope md id inst).
  pose proof (boundary := conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared consistent).
  pose proof (closed := conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := [])
    localenv_nil declared consistent).
  rw app_context_nil_l in closed.
  pose proof (args := ctx_inst_closed_self (wfΣ := wfΣ) closed.1 wfΓ).
  pose (s := Sort.super id.(ind_sort)@[inst]).
  rw (direct_inductive_head_trans _ _ _ _ _ _ _ s block body). cbn [fst snd].
  apply sq. eexists; eexists. repeat split; try reflexivity.
  - apply (type_annotated_lambda (wfΣ := wfΣ)).
    + eapply type_Ind; [exact boundary.1|exact declared|exact consistent|exact args].
    + apply type_Sort; exact boundary.1 || exact boundary.2.
  - apply adapt_ind_eta. exact (declared_inductive_telescope_closed wfΣ ind md id inst declared).
Qed.

Lemma direct_constructor_head_sound Γ ind k inst md id cd rmd
    (wfΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
    (block : trans_minductive_body ind.(inductive_mind) md = Some rmd) :
  let result := direct_constructor_head rmd
    (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) ind k inst in
  ∥ ∑ t A, (Σ ⨾ Γ ⊢ t : A) * template_adaptation (Ast.tConstruct ind k inst) (trans t) *
      (trans t = result.1) * (trans A = result.2) ∥.
Proof.
  pose proof (boundary := conv_boundary_cstr_telescope (wfΣ := wfΣ) wfΓ declared consistent).
  pose proof (closed := conv_boundary_cstr_telescope (wfΣ := wfΣ) (Γ := [])
    localenv_nil declared consistent).
  rw app_context_nil_l in closed.
  pose proof (args := ctx_inst_closed_self (wfΣ := wfΣ) closed wfΓ).
  pose proof (sorted := conv_boundary_cstr_type_sorting (wfΣ := wfΣ) boundary declared consistent args).
  rw (direct_constructor_head_trans _ _ _ _ _ _ id.(ind_sort)@[inst] block consistent).
  cbn [fst snd]. apply sq. eexists; eexists. repeat split; try reflexivity.
  - apply (type_annotated_lambda (wfΣ := wfΣ)); [|exact sorted].
    eapply type_Construct; [exact boundary|..]; eassumption.
  - apply adapt_construct_eta. exact (declared_constructor_telescope_closed wfΣ ind k md id cd inst declared).
Qed.

Lemma direct_signature_head_sound Γ ind inst md id
    (wfΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  let result := direct_signature_head (trans_mutual_signature md) (trans_inductive_signature id) ind inst in
  ∥ ∑ t A, (Σ ⨾ Γ ⊢ t : A) * template_adaptation (Ast.tInd ind inst) (trans t) *
      (trans t = result.1) * (trans A = result.2) ∥.
Proof.
  pose (Δ := ind_telescope md id inst).
  pose proof (boundary := conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared consistent).
  pose proof (closed := conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := []) localenv_nil declared consistent).
  rw app_context_nil_l in closed.
  pose proof (args := ctx_inst_closed_self (wfΣ := wfΣ) closed.1 wfΓ).
  pose (s := Sort.super id.(ind_sort)@[inst]).
  rw (direct_signature_head_trans _ _ _ _ s). cbn [fst snd].
  apply sq. eexists; eexists. repeat split; try reflexivity.
  - apply (type_annotated_lambda (wfΣ := wfΣ)).
    + eapply type_Ind; [exact boundary.1|exact declared|exact consistent|exact args].
    + apply type_Sort; exact boundary.1 || exact boundary.2.
  - apply adapt_ind_eta. exact (declared_inductive_telescope_closed wfΣ ind md id inst declared).
Qed.


Theorem direct_global_head_sound Γ raw view A (wfΓ : wf_local Σ Γ) :
  direct_global_head declarations valid_instance raw = Some (view, A) ->
  ∥ ∑ t T, (Σ ⨾ Γ ⊢ t : T) * template_adaptation raw (trans t) *
      (trans t = view) * (trans T = A) ∥.
Proof.
  destruct raw; cbn [direct_global_head]; try discriminate.
  - destruct (@direct_signature_lookup declarations signatures ind) as [[sm sb]|] eqn:lookup;
      [|discriminate].
    destruct (valid_instance sm.(signature_universes) u) eqn:valid; [|discriminate].
    intro accepted. inversion accepted; subst view A.
    destruct (@direct_signature_reflection cf Σ declarations signatures translated _ _ _ lookup)
      as [md [id [declared [-> ->]]]].
    exact (direct_signature_head_sound _ _ _ _ _ wfΓ declared
      (proj1 (valid_instance_spec _ _) valid)).
  - destruct (template_constructor declarations ind idx) as [[md cd]|] eqn:lookup; [|discriminate].
    destruct (valid_instance md.(Ast.Env.ind_universes) u) eqn:valid; [|discriminate].
    intro accepted. inversion accepted; subst view A.
    destruct (direct_constructor_lookup translated _ _ _ _ lookup)
      as [md' [id' [cd' [[declared block] body]]]].
    rw (direct_translated_universes _ _ _ block) in valid. rw -body.
    exact (direct_constructor_head_sound _ _ _ _ _ _ _ _ wfΓ declared
      (proj1 (valid_instance_spec _ _) valid) block).
Qed.
End Correctness.

Definition direct_global_view declarations
    `{signatures : direct_signature_backend declarations} valid_instance raw : Ast.term :=
  match direct_global_head declarations valid_instance raw with
  | Some (view, _) => view
  | None => raw
  end.

Section Interface.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    {declarations : Ast.Env.global_declarations}
    `{signatures : direct_signature_backend declarations}
    (translated : direct_environment_contract Σ declarations signatures)
    (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).

Lemma direct_global_head_adaptation raw result :
  direct_global_head declarations valid_instance raw = Some result ->
  template_adaptation raw result.1.
Proof.
  destruct raw; cbn [direct_global_head]; try discriminate.
  - destruct (@direct_signature_lookup declarations signatures ind) as [[sm sb]|] eqn:lookup;
      [|discriminate].
    destruct (valid_instance sm.(signature_universes) u) eqn:valid; [|discriminate].
    intro accepted. inversion accepted; subst result.
    destruct (direct_signature_source translated wfΣ _ _ _ lookup)
      as [md [id [[declared ->] ->]]].
    rw (direct_signature_head_trans _ _ _ _ Sort.type0). cbn [fst].
    apply adapt_ind_eta. exact (declared_inductive_telescope_closed wfΣ ind md id u declared).
  - destruct (template_constructor declarations ind idx) as [[rmd rcd]|] eqn:lookup; [|discriminate].
    destruct (valid_instance rmd.(Ast.Env.ind_universes) u) eqn:valid; [|discriminate].
    intro accepted. inversion accepted; subst result.
    destruct (direct_constructor_lookup translated _ _ _ _ lookup)
      as [md [id [cd [[declared block] body]]]].
    rw (direct_translated_universes _ _ _ block) in valid. rw -body.
    rw (direct_constructor_head_trans _ _ _ _ _ _ Sort.type0 block
      (proj1 (valid_instance_spec _ _) valid)). cbn [fst].
    apply adapt_construct_eta. exact (declared_constructor_telescope_closed wfΣ ind idx md id cd u declared).
Qed.

Lemma direct_global_view_adaptation raw :
  template_adaptation raw (direct_global_view declarations valid_instance raw).
Proof.
  unfold direct_global_view. destruct (direct_global_head _ _ raw) as [[view A]|] eqn:computed;
    [|apply adapt_refl].
  exact (direct_global_head_adaptation raw (view, A) computed).
Qed.

Lemma direct_global_head_correct Γ raw (wfΓ : wf_local Σ Γ) :
  direct_inference_correct (Σ := Σ) Γ (direct_global_view declarations valid_instance raw)
    (p_ret (option_map snd (direct_global_head declarations valid_instance raw))).
Proof.
  unfold direct_global_view. destruct (direct_global_head _ _ raw) as [[view A]|] eqn:computed.
  - exists (Some A). split; [apply hasdef_ret|].
    destruct (direct_global_head_sound wfΣ translated valid_instance valid_instance_spec
      Γ raw view A wfΓ computed) as [[t [T [[[typed adapted] erased] erasedT]]]].
    apply sq. exists t, T. now split; [split|].
  - exists None. split; [apply hasdef_ret|exact I].
Qed.

Lemma direct_global_inductive_complete ind inst md id
    (declared : declared_inductive Σ ind md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  exists result, direct_global_head declarations valid_instance (Ast.tInd ind inst) = Some result.
Proof.
  cbn [direct_global_head].
  rw (@direct_signature_forward cf Σ declarations signatures translated _ _ _ declared).
  cbn [trans_mutual_signature signature_universes].
  rw (proj2 (valid_instance_spec _ _) consistent). eexists. reflexivity.
Qed.

Lemma direct_global_constructor_complete ind k inst md id cd
    (declared : declared_constructor Σ (ind, k) md id cd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  exists result, direct_global_head declarations valid_instance (Ast.tConstruct ind k inst) = Some result.
Proof.
  destruct (direct_declared_constructor translated _ _ _ _ _ declared) as [rmd [block lookup]].
  cbn [direct_global_head]. rw lookup (direct_translated_universes _ _ _ block).
  rw (proj2 (valid_instance_spec _ _) consistent). eexists. reflexivity.
Qed.
End Interface.
