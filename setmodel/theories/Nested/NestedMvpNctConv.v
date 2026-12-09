(* Distributed under the terms of the MIT license. *)
(** * Transport of [nested_constructor_typed] along convertible field targets
    (run 16, Decision 3)

    Two constructor views related by [ncv_rel] have the same shape, names,
    sorts and result; each field target of the right view is convertible
    to the one of the left view in any context where the left one is typed.
    Typing of the left view in [Γ] gives typing of the right view in any
    well formed [Γ'] convertible to [Γ]; the field telescopes are related by
    [nconv_ctx], hence convertible as contexts ([nconv_wf]).  This is how
    the copy-field certificate table of the compiler (a reduction replayed
    on the field target) is transported from the frozen run 15 compiler. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICPositivityDefault PCUICConversionBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualDeclarations NestedMutualChecking
  NestedMvpNorm NestedMvpNormPass NestedMvpCompile.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
Set Default Goal Selector "!".

Section NctConv.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ) (target : kername) (u : Instance.t) (o : nat).

Definition nfv_conv (f f' : nested_field_view) : Type :=
  forall Γ s, Σ ;;; Γ |- nested_field_target target u o f : tSort s ->
    convSpec0 typing Σ Γ (nested_field_target target u o f) (nested_field_target target u o f') (tSort s).

Inductive ncv_rel : nested_constructor_view -> nested_constructor_view -> Type :=
| ncr_result args : ncv_rel (ncv_result args) (ncv_result args)
| ncr_argument na sA sB f f' r r' : nfv_conv f f' -> ncv_rel r r' ->
    ncv_rel (ncv_argument na sA sB f r) (ncv_argument na sA sB f' r').

Lemma nfv_conv_refl f : nfv_conv f f.
Proof. intros Γ s ht. exact (mvp_nc_refl Σ ht). Qed.

Lemma ncv_rel_refl v : ncv_rel v v.
Proof. induction v; constructor; [exact (nfv_conv_refl _)|assumption]. Qed.

Lemma ncv_rel_result v v' : ncv_rel v v' -> nested_constructor_result v' = nested_constructor_result v.
Proof. induction 1; cbn; [reflexivity|assumption]. Qed.

Lemma ncv_rel_universes v v' : ncv_rel v v' -> nested_constructor_universes v' = nested_constructor_universes v.
Proof. induction 1; cbn; [reflexivity|now f_equal]. Qed.

Lemma ncv_rel_fields_length v v' : ncv_rel v v' ->
  #|nested_constructor_fields target u o v'| = #|nested_constructor_fields target u o v|.
Proof. induction 1; cbn; [reflexivity|now f_equal]. Qed.

Lemma ncv_rel_prepend bs v v' : ncv_rel v v' ->
  ncv_rel (nested_parameters_prepend bs v) (nested_parameters_prepend bs v').
Proof. intros h. induction bs; cbn; [exact h|]. constructor; [exact (nfv_conv_refl _)|exact IHbs]. Qed.

Lemma ncv_rel_mvp_fields F F' (hF : forall q t, nfv_conv (F q t) (F' q t)) q T res :
  ncv_rel (mvp_fields F q T res) (mvp_fields F' q T res).
Proof. induction T in q |- *; cbn; constructor; [exact (hF _ _)|apply IHT]. Qed.

Theorem nct_conv ri s Γ v : nested_constructor_typed Σ target u o ri s Γ v ->
  forall v' Γ', ncv_rel v v' -> wf_local Σ Γ' -> PCUICContextConversionTyp.conv_ctx Σ Γ' Γ ->
  nested_constructor_typed Σ target u o ri s Γ' v'.
Proof.
  induction 1 as [Γ args ht|Γ na sA sB f r hl hr IH]; intros v' Γ' hrel hw hcc; inversion hrel; subst.
  - constructor. exact (PCUICContextConversionTyp.context_conversion_typing (wfΣ := wfΣ) hcc hw ht).
  - rename X into hf, X0 into hrr.
    pose proof (hT := unlift_TypUniv hl). cbn in hT.
    pose proof (hc := hf Γ sA hT).
    destruct (conv_typing wfΣ _ _ _ _ hc) as [_ hT'].
    pose proof (hl1 := conv_boundary_vass_sort (na' := na) (s' := sA) eq_refl ltac:(reflexivity) hl hT').
    have hl' : lift_typing typing Σ Γ' (j_vass_s na (nested_field_target target u o f') sA).
    { destruct hl1 as [_ [s0 [ht0 he]]]. split; [exact tt|]. exists s0. split; [|exact he].
      exact (PCUICContextConversionTyp.context_conversion_typing (wfΣ := wfΣ) hcc hw ht0). }
    constructor; [exact hl'|].
    apply IH; [exact hrr|exact (localenv_cons_abs hw hl')|].
    refine (All2_fold_cons _ hcc _).
    refine (all_decls_alpha_vass _ _ _); [reflexivity|reflexivity|].
    pose proof (hc' := PCUICContextConversionTyp.context_conversion_convSpec0 (wfΣ := wfΣ) hcc hw hc).
    destruct (conv_typing wfΣ _ _ _ _ hc') as [hA1 hA2].
    split; [exact (conv_Sym _ _ _ _ _ _ hc')|exact hA1].
Qed.

(** The (reversed) field telescopes of related views are [nconv_ctx]
    related. *)
Lemma ncv_rel_nconv_app Γ v v' : ncv_rel v v' -> forall Δ Δ', nconv_ctx Σ Γ Δ Δ' ->
  nconv_ctx Σ Γ (List.rev (nested_constructor_fields target u o v) ++ Δ)
    (List.rev (nested_constructor_fields target u o v') ++ Δ').
Proof.
  induction 1 as [args|na sA sB f f' r r' hf hr IH]; intros Δ Δ' hc; cbn; [exact hc|].
  rw -!app_assoc. apply IH. cbn. constructor; [exact hc|]. intros ht. exact (hf _ _ ht).
Qed.

Lemma ncv_rel_nconv Γ v v' : ncv_rel v v' ->
  nconv_ctx Σ Γ (List.rev (nested_constructor_fields target u o v)) (List.rev (nested_constructor_fields target u o v')).
Proof. intros h. have := ncv_rel_nconv_app Γ v v' h [] [] (nconv_nil _ _). by rw !app_nil_r. Qed.

End NctConv.
