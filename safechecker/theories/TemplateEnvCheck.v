(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * The Template environment checker

    [TemplateEnvWalk] walks a Template environment declaration by declaration
    and asks a checker for each one.  This file supplies the checker for
    CONSTANTS, by elaboration: the annotation search of
    [TemplateAnnotationSearch] turns the input's unannotated type into an
    annotated one, [expose_sort] reads a sort off it, and the body is checked
    against that type.  The sort is the elaborator's: a Template declaration
    carries none.

    It also supplies the walk over a Template CONTEXT, which a block's
    parameters, its indices and a constructor's arguments all need, and which
    is what an inductive declaration checker will be built on.

    The elaborator's assumptions are collected in [elaboration_resources].
    They are stated for EVERY well-formed environment, because the walk
    instantiates the elaborator afresh at each prefix of the declarations. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICLiftSubst PCUICContextSubst PCUICSubslet.
(** [PCUICCtxInst] is NOT imported: it has a lemma named [ctx_inst_def] that
    would shadow the constructor of the same name. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion PCUICNormalization
  PCUICCertifiedNormalizationFuel TemplateBidirectional TemplateAnnotationSearch
  TemplateEnvUniverses TemplateEnvWalk PCUICTelescopeType.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** One environment's elaborator

    Everything in this section is at a fixed environment: the walk supplies a
    different one for every declaration. *)
Section Elaborate.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ Property1 Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (conversion_budget head_fuel : nat).

Local Definition normalize : annotation_normalization_function (Σ := Σ) :=
  normalization_from_deep_normalization wfΣ hNorm hInj hComparison guards.

(** *** Contexts

    A context is stored with its last declaration first, so the tail is
    elaborated before the declaration that depends on it.  An annotated
    declaration RECORDS the sort of its type, which is what [expose_sort]
    supplies here and what [sorts_local_ctx] reads later.

    The context the checker returns is data; that it is well formed, and that
    it reads back to the input, are propositions, so neither survives
    extraction. *)
Definition checked_context_rel (Γ : context) (raw : Ast.Env.context) : Type :=
  ∑ Δ : context, ∥ wf_local Σ (Γ ,,, Δ) *
    context_adaptation template_adaptation raw (trans_local Δ) ∥.

Fixpoint check_context_rel (fuel : nat) (Γ : context) (hwΓ : ∥ wf_local Σ Γ ∥)
    (raw : Ast.Env.context) : option (checked_context_rel Γ raw).
Proof.
  destruct raw as [|rd rest].
  - exact (Some (existT _ [] (map_squash (fun h => (h, All2_nil)) hwΓ))).
  - destruct (check_context_rel fuel Γ hwΓ rest) as [[Δ hΔ]|];
      [|exact None].
    destruct (infer_template wfΣ hInj hNorm hComparison normalize conversion_budget
      head_fuel guards fuel (Γ ,,, Δ) (map_squash fst hΔ)
      rd.(TemplateBasicAst.decl_type)) as [inferred|]; [|exact None].
    destruct (expose_sort wfΣ hInj normalize head_fuel inferred)
      as [[A [s hA]]|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort s)
      rd.(TemplateBasicAst.decl_name).(binder_relevance)) as [erel|_];
      [|exact None].
    destruct rd.(TemplateBasicAst.decl_body) as [rawb|] eqn:ebody.
    + destruct (check_template wfΣ hInj hNorm hComparison normalize conversion_budget
        head_fuel guards fuel (map_squash fst hΔ) rawb (map_squash fst hA))
        as [[b hb]|]; [|exact None].
      refine (Some (existT _
        (vdef rd.(TemplateBasicAst.decl_name) s b A :: Δ) _)).
      destruct hΔ as [[hwΔ readΔ]]. destruct hA as [[hA0 readA]].
      destruct hb as [[hb0 readb]]. apply sq. split.
      * apply localenv_cons_def; [exact hwΔ|].
        split; [exact hb0|]. exists s.
        split; [exact hA0|]. split; [reflexivity|exact erel].
      * constructor; [|exact readΔ]. cbn.
        split; [reflexivity|]. split; [rw ebody; exact readb|exact readA].
    + refine (Some (existT _
        (vass rd.(TemplateBasicAst.decl_name) s A :: Δ) _)).
      destruct hΔ as [[hwΔ readΔ]]. destruct hA as [[hA0 readA]].
      apply sq. split.
      * apply localenv_cons_abs; [exact hwΔ|].
        split; [exact tt|]. exists s.
        split; [exact hA0|]. split; [reflexivity|exact erel].
      * constructor; [|exact readΔ]. cbn.
        split; [reflexivity|]. split; [rw ebody; exact tt|exact readA].
Defined.

(** A block's parameters are elaborated in the empty context, which is what
    [onParams] asks for. *)
Definition check_context (fuel : nat) (raw : Ast.Env.context) :
  option (∑ Δ : context, ∥ on_context (lift_typing typing) Σ Δ *
    context_adaptation template_adaptation raw (trans_local Δ) ∥).
Proof.
  destruct (check_context_rel fuel [] (sq localenv_nil) raw) as [[Δ hΔ]|];
    [|exact None].
  refine (Some (existT _ Δ _)).
  destruct hΔ as [[hw hread]]. apply sq. split; [|exact hread].
  unfold on_context. unfold app_context in hw. rw app_nil_r in hw. exact hw.
Defined.

(** *** Instances of a telescope

    [on_cindices] of a constructor is a [ctx_inst]: a list of terms consumed
    against a telescope, each at the head declaration's type, with the rest of
    the telescope substituted.  The walk keeps the telescope UNSUBSTITUTED,
    together with the substitution that produced the one it runs over, so that
    [wf_tele] never has to be substituted either; what gets substituted is the
    head declaration alone, which [on_local_decl_subst] does, and the two
    views of the telescope are reconciled by [subst_telescope_cons_subst].

    The sort each argument is checked at is READ from the declaration, which
    stores it, rather than taken out of the telescope's certificate:
    [unlift_TypUniv] is what connects the two. *)
Fixpoint check_ctx_inst (fuel : nat) (Γ : context) (hwΓ : ∥ wf_local Σ Γ ∥)
    (Δ0 : context) (ss : list term) (hss : ∥ subslet Σ Γ ss Δ0 ∥)
    (Ξ : context) (hΞ : ∥ wf_tele (Σ := Σ) (Γ ,,, Δ0) Ξ ∥) (raws : list Ast.term) :
  option (∑ args, ∥ ctx_inst (fun Δ t T => lift_typing typing Σ Δ (TermTyp t T))
      Γ args (subst_telescope ss 0 Ξ) *
    All2 (fun r a => template_adaptation r (trans a)) raws args ∥).
Proof.
  destruct Ξ as [|d Ξ].
  - (* the telescope is exhausted, so the arguments must be *)
    destruct raws as [|r rest]; [|exact None].
    refine (Some (existT _ [] _)).
    exact (sq (ctx_inst_nil _ Γ, All2_nil)).
  - pose proof (tip := map_squash wf_tele_tip hΞ).
    pose proof (hd' := sq3 (fun w h g => on_local_decl_subst (Σ := Σ) w h g)
      wfΣ hss (map_squash fst tip)).
    destruct d as [na [b|] A dsort].
  (* a let consumes no argument *)
  + destruct (check_ctx_inst fuel Γ hwΓ (Δ0 ,, vdef na dsort b A)
      (subst0 ss b :: ss)
      (sq2 (fun h g => cons_let_def Σ Γ Δ0 ss na dsort b A h
        (unlift_TermTyp g)) hss hd')
      Ξ (map_squash snd tip) raws) as [[args hargs]|];
      [|exact None].
    refine (Some (existT _ args _)).
    destruct hargs as [[hinst hread]]. apply sq. split; [|exact hread].
    rw subst_telescope_cons.
    cbn. refine (ctx_inst_def _ Γ na dsort (subst0 ss b)
      (subst0 ss A) args (subst_telescope ss 1 Ξ) _).
    rw subst_telescope_cons_subst. exact hinst.
  (* an assumption consumes the head of the list *)
  + destruct raws as [|r rest]; [exact None|].
    destruct (check_template wfΣ hInj hNorm hComparison normalize conversion_budget
      head_fuel guards fuel hwΓ r (map_squash unlift_TypUniv hd'))
      as [[a ha]|]; [|exact None].
    destruct (check_ctx_inst fuel Γ hwΓ (Δ0 ,, vass na dsort A)
      (a :: ss)
      (sq2 (fun h g => cons_let_ass Σ Γ Δ0 ss na dsort a A h g.1)
        hss ha)
      Ξ (map_squash snd tip) rest) as [[args hargs]|]; [|exact None].
    refine (Some (existT _ (a :: args) _)).
    destruct hargs as [[hinst hread]]. destruct ha as [[ha0 reada]].
    destruct hd' as [hd0]. apply sq. split.
    * rw subst_telescope_cons.
      cbn. refine (ctx_inst_ass _ Γ na dsort (subst0 ss A) a args
        (subst_telescope ss 1 Ξ) _ _).
      { (* the argument's typing, and its type's sorting, which the
             declaration's stored sort supplies *)
        split; [exact ha0|]. exists dsort.
        split; [exact (unlift_TypUniv hd0)|]. split; exact Logic.I. }
      rw subst_telescope_cons_subst. exact hinst.
    * constructor; [exact reada|exact hread].
Defined.

(** *** Constants *)
Definition checked_constant (raw : Ast.Env.constant_body) : Type :=
  ∑ d : constant_body,
    ∥ on_constant_decl (lift_typing typing) Σ d *
    constant_adaptation template_adaptation raw (trans_constant_body d) ∥.

Definition check_constant (fuel : nat) (raw : Ast.Env.constant_body) :
  option (checked_constant raw).
Proof.
  destruct (infer_template wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel
    guards fuel [] (sq localenv_nil) raw.(Ast.Env.cst_type)) as [inferredT|];
    [|exact None].
  destruct (expose_sort wfΣ hInj normalize head_fuel inferredT)
    as [[A [s hA]]|]; [|exact None].
  destruct (Classes.eq_dec (relevance_of_sort s) raw.(Ast.Env.cst_relevance))
    as [erel|_]; [|exact None].
  destruct raw.(Ast.Env.cst_body) as [rawb|] eqn:ebody.
  - destruct (check_template wfΣ hInj hNorm hComparison normalize conversion_budget
      head_fuel guards fuel (sq localenv_nil) rawb (map_squash fst hA))
      as [[b hb]|]; [|exact None].
    refine (Some (existT _ {| cst_type := A; cst_body := Some b;
      cst_universes := raw.(Ast.Env.cst_universes);
      cst_relevance := raw.(Ast.Env.cst_relevance) |} _)); cbn.
    destruct hA as [[hA0 readA]]. destruct hb as [[hb0 readb]].
    apply sq. split; cbn.
    + split; [exact hb0|]. exists s.
      split; [exact hA0|]. split; [exact Logic.I|exact erel].
    + split; [exact readA|]. split; [|split; reflexivity].
      rw ebody. exact readb.
  - refine (Some (existT _ {| cst_type := A; cst_body := None;
      cst_universes := raw.(Ast.Env.cst_universes);
      cst_relevance := raw.(Ast.Env.cst_relevance) |} _)); cbn.
    destruct hA as [[hA0 readA]].
    apply sq. split; cbn.
    + split; [exact tt|]. exists s.
      split; [exact hA0|]. split; [exact Logic.I|exact erel].
    + split; [exact readA|]. split; [|split; reflexivity].
      rw ebody. exact tt.
Defined.

End Elaborate.

(** ** The elaborator's assumptions, for every environment

    [res_guard] is the kernel's guard decision: [guard] is an axiom, so a
    decision procedure for it is an input until a concrete recursion checker
    exists. The remaining resources provide normalization, type injectivity,
    and declarative comparison injectivity. Certified comparison completeness
    follows from these through [joint_steps_certified_neutral_app]. *)
Record elaboration_resources {cf : checker_flags} := {
  res_inj : forall Σ : global_env_ext, ∥ wf Σ ∥ -> ∥ Property1 Σ ∥;
  res_norm : forall Σ : global_env_ext, ∥ wf Σ ∥ ->
    ∥ TypingCertificates.DeepNormalizationIn Σ ∥;
  res_comparison_injectivity : forall Σ : global_env_ext, ∥ wf Σ ∥ -> ∥ DeclarativeComparisonInjectivity Σ ∥;
  res_guard : forall (Σ : global_env_ext) kind Γ ds,
    {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds};
  res_budget : nat;
  res_head : nat;
  res_fuel : nat;
}.
Arguments elaboration_resources : clear implicits.

(** The constant checker the walk asks for. *)
Definition template_constant_checker {cf : checker_flags}
    (res : elaboration_resources cf) : constant_checker template_adaptation :=
  fun Σ wfΣ raw =>
    check_constant wfΣ (res_inj res Σ wfΣ) (res_norm res Σ wfΣ)
      (res_comparison_injectivity res Σ wfΣ) (res_guard res Σ) (res_budget res) (res_head res)
      (res_fuel res) raw.

(** ** The checker

    Everything but the inductive declarations: the walk, the name clashes and
    the universe conditions are discharged here, constants are checked by
    elaboration, and a checker for inductive blocks is still an argument. *)
Definition check_template_env {cf : checker_flags}
    (res : elaboration_resources cf) {ind_read : inductive_readback}
    (ind_read_universes : forall kn a b, ind_read kn a b ->
       b.(ind_universes) = a.(Ast.Env.ind_universes))
    (check_ind : inductive_checker ind_read)
    (raw : Ast.Env.global_env) :
    option (checked_global_env template_adaptation ind_read raw) :=
  check_global_env ind_read_universes (template_constant_checker res)
    check_ind raw.

(** What success gives: the environment is well formed, which is what every
    consumer of the elaborator and the conversion checker asks for. *)
Theorem check_template_env_sound {cf : checker_flags}
    (res : elaboration_resources cf) {ind_read : inductive_readback}
    (ind_read_universes : forall kn a b, ind_read kn a b ->
       b.(ind_universes) = a.(Ast.Env.ind_universes))
    (check_ind : inductive_checker ind_read) (raw : Ast.Env.global_env)
    (result : checked_global_env template_adaptation ind_read raw) :
  check_template_env res ind_read_universes check_ind raw = Some result ->
  ∥ wf result.π1 ∥.
Proof. intros _. exact (fst (fst (fst result.π2))). Qed.
