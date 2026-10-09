(* Distributed under the terms of the MIT license. *)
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
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (conversion_budget head_fuel : nat).

Local Definition normalize : normalization_function (Σ := Σ) :=
  normalization_from_deep_normalization wfΣ hNorm hInj hApp guards.

(** *** Contexts

    A context is stored with its last declaration first, so the tail is
    elaborated before the declaration that depends on it.  An annotated
    declaration RECORDS the sort of its type, which is what [expose_sort]
    supplies here and what [sorts_local_ctx] reads later. *)
Definition checked_context_rel (Γ : context) (raw : Ast.Env.context) : Type :=
  ∑ Δ : context, wf_local Σ (Γ ,,, Δ) *
    context_adaptation template_adaptation raw (trans_local Δ).

Fixpoint check_context_rel (fuel : nat) (Γ : context) (hwΓ : wf_local Σ Γ)
    (raw : Ast.Env.context) : option (checked_context_rel Γ raw).
Proof.
  destruct raw as [|rd rest].
  - exact (Some (existT _ [] (hwΓ, All2_nil))).
  - destruct (check_context_rel fuel Γ hwΓ rest) as [[Δ [hwΔ readΔ]]|];
      [|exact None].
    destruct (infer_template wfΣ hInj hNorm hApp normalize conversion_budget
      head_fuel guards fuel (Γ ,,, Δ) hwΔ rd.(TemplateBasicAst.decl_type))
      as [inferred|]; [|exact None].
    destruct (expose_sort wfΣ hInj normalize head_fuel inferred)
      as [[A [s [hA readA]]]|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort s)
      rd.(TemplateBasicAst.decl_name).(binder_relevance)) as [erel|_];
      [|exact None].
    destruct rd.(TemplateBasicAst.decl_body) as [rawb|] eqn:ebody.
    + destruct (check_template wfΣ hInj hNorm hApp normalize conversion_budget
        head_fuel guards fuel hwΔ rawb hA) as [[b [hb readb]]|]; [|exact None].
      refine (Some (existT _
        (vdef rd.(TemplateBasicAst.decl_name) s b A :: Δ) (_, _))).
      * apply localenv_cons_def; [exact hwΔ|].
        split; [exact hb|]. exists s.
        split; [exact hA|]. split; [reflexivity|exact erel].
      * constructor; [|exact readΔ]. cbn.
        split; [reflexivity|]. split; [rw ebody; exact readb|exact readA].
    + refine (Some (existT _
        (vass rd.(TemplateBasicAst.decl_name) s A :: Δ) (_, _))).
      * apply localenv_cons_abs; [exact hwΔ|].
        split; [exact tt|]. exists s.
        split; [exact hA|]. split; [reflexivity|exact erel].
      * constructor; [|exact readΔ]. cbn.
        split; [reflexivity|]. split; [rw ebody; exact tt|exact readA].
Defined.

(** A block's parameters are elaborated in the empty context, which is what
    [onParams] asks for. *)
Definition check_context (fuel : nat) (raw : Ast.Env.context) :
  option (∑ Δ : context, on_context (lift_typing typing) Σ Δ *
    context_adaptation template_adaptation raw (trans_local Δ)).
Proof.
  destruct (check_context_rel fuel [] localenv_nil raw) as [[Δ [hw hread]]|];
    [|exact None].
  refine (Some (existT _ Δ (_, hread))).
  unfold on_context. unfold app_context in hw. rw app_nil_r in hw. exact hw.
Defined.

(** *** Instances of a telescope

    [on_cindices] of a constructor is a [ctx_inst]: a list of terms consumed
    against a telescope, each at the head declaration's type, with the rest of
    the telescope substituted.  The walk keeps the telescope UNSUBSTITUTED,
    together with the substitution that produced the one it runs over, so that
    [wf_tele] never has to be substituted either; what gets substituted is the
    head declaration alone, which [on_local_decl_subst] does, and the two
    views of the telescope are reconciled by [subst_telescope_cons_subst]. *)
Fixpoint check_ctx_inst (fuel : nat) (Γ : context) (hwΓ : wf_local Σ Γ)
    (Δ0 : context) (ss : list term) (hss : subslet Σ Γ ss Δ0)
    (Ξ : context) (hΞ : wf_tele (Σ := Σ) (Γ ,,, Δ0) Ξ) (raws : list Ast.term) :
  option (∑ args, ctx_inst (fun Δ t T => lift_typing typing Σ Δ (TermTyp t T))
      Γ args (subst_telescope ss 0 Ξ) *
    All2 (fun r a => template_adaptation r (trans a)) raws args).
Proof.
  destruct Ξ as [|d Ξ].
  - (* the telescope is exhausted, so the arguments must be *)
    destruct raws as [|r rest]; [|exact None].
    refine (Some (existT _ [] (_, All2_nil))).
    exact (ctx_inst_nil _ Γ).
  - destruct (wf_tele_tip hΞ) as [hd hΞ'].
    pose proof (hd' := on_local_decl_subst wfΣ hss hd).
    rw subst_telescope_cons.
    destruct d as [na [b|] A dsort].
  (* a let consumes no argument *)
  + destruct hd' as [hb [s' [hA [esort hrel]]]].
    pose proof (hss' := cons_let_def Σ Γ Δ0 ss na dsort b A hss hb).
    destruct (check_ctx_inst fuel Γ hwΓ (Δ0 ,, vdef na dsort b A)
      (subst0 ss b :: ss) hss' Ξ hΞ' raws) as [[args [hinst hread]]|];
      [|exact None].
    refine (Some (existT _ args (_, hread))).
    cbn. refine (ctx_inst_def _ Γ na dsort (subst0 ss b)
      (subst0 ss A) args (subst_telescope ss 1 Ξ) _).
    rw subst_telescope_cons_subst. exact hinst.
  (* an assumption consumes the head of the list *)
  + destruct raws as [|r rest]; [exact None|].
    destruct hd' as [_ [s' [hA [esort hrel]]]].
    destruct (check_template wfΣ hInj hNorm hApp normalize conversion_budget
      head_fuel guards fuel hwΓ r hA) as [[a [ha reada]]|]; [|exact None].
    pose proof (hss' := cons_let_ass Σ Γ Δ0 ss na dsort a A hss ha).
    destruct (check_ctx_inst fuel Γ hwΓ (Δ0 ,, vass na dsort A)
      (a :: ss) hss' Ξ hΞ' rest) as [[args [hinst hread]]|]; [|exact None].
    refine (Some (existT _ (a :: args) (_, _))).
    * cbn. refine (ctx_inst_ass _ Γ na dsort (subst0 ss A) a args
        (subst_telescope ss 1 Ξ) _ _).
      { (* the argument's typing, and its type's sorting, which the walk's
           own invariant supplies *)
        split; [exact ha|]. exists s'. split; [exact hA|]. split; exact Logic.I. }
      rw subst_telescope_cons_subst. exact hinst.
    * constructor; [exact reada|exact hread].
Defined.

(** *** Constants *)
Definition checked_constant (raw : Ast.Env.constant_body) : Type :=
  ∑ d : constant_body,
    on_constant_decl (lift_typing typing) Σ d *
    constant_adaptation template_adaptation raw (trans_constant_body d).

Definition check_constant (fuel : nat) (raw : Ast.Env.constant_body) :
  option (checked_constant raw).
Proof.
  destruct (infer_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    guards fuel [] localenv_nil raw.(Ast.Env.cst_type)) as [inferredT|];
    [|exact None].
  destruct (expose_sort wfΣ hInj normalize head_fuel inferredT)
    as [[A [s [hA readA]]]|]; [|exact None].
  destruct (Classes.eq_dec (relevance_of_sort s) raw.(Ast.Env.cst_relevance))
    as [erel|_]; [|exact None].
  destruct raw.(Ast.Env.cst_body) as [rawb|] eqn:ebody.
  - destruct (check_template wfΣ hInj hNorm hApp normalize conversion_budget
      head_fuel guards fuel localenv_nil rawb hA) as [[b [hb readb]]|];
      [|exact None].
    refine (Some (existT _ {| cst_type := A; cst_body := Some b;
      cst_universes := raw.(Ast.Env.cst_universes);
      cst_relevance := raw.(Ast.Env.cst_relevance) |} (_, _))); cbn.
    + split; [exact hb|]. exists s.
      split; [exact hA|]. split; [exact Logic.I|exact erel].
    + split; [exact readA|]. split; [|split; reflexivity].
      rw ebody. exact readb.
  - refine (Some (existT _ {| cst_type := A; cst_body := None;
      cst_universes := raw.(Ast.Env.cst_universes);
      cst_relevance := raw.(Ast.Env.cst_relevance) |} (_, _))); cbn.
    + split; [exact tt|]. exists s.
      split; [exact hA|]. split; [exact Logic.I|exact erel].
    + split; [exact readA|]. split; [|split; reflexivity].
      rw ebody. exact tt.
Defined.

End Elaborate.

(** ** The elaborator's assumptions, for every environment

    [res_guard] is the kernel's guard decision: [guard] is an axiom, so a
    decision procedure for it is an input until a concrete recursion checker
    exists.  The other three are the completeness development's standing
    assumptions, and [res_app] is the one that is equivalent to general
    comparison completeness. *)
Record elaboration_resources {cf : checker_flags} := {
  res_inj : forall Σ : global_env_ext, wf Σ -> Property1 Σ;
  res_norm : forall Σ : global_env_ext, wf Σ ->
    TypingCertificates.DeepNormalizationIn Σ;
  res_app : forall Σ : global_env_ext, wf Σ -> CertifiedNeutralAppComparison Σ;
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
      (res_app res Σ wfΣ) (res_guard res Σ) (res_budget res) (res_head res)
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
  wf result.π1.
Proof. intros _. exact (fst (fst (fst result.π2))). Qed.
