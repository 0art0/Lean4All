(* Distributed under the terms of the MIT license. *)
(** Certified reduction inside hidden application and result-type caches. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICAnnotatedSpine PCUICConversionBoundary
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionChain
  PCUICWfUniverses PCUICCtxInst PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity
  PCUICComputationalNormalComparison.
From MetaRocq.SafeChecker Require Import TemplateBidirectional PCUICCaseParameters.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section CacheArguments.
Context {cf : checker_flags} {Σ : global_env_ext}.
Context (reduce : forall Γ t, {u : term & whred Σ Γ t u}).

(** Traverse the children stored in the cache nodes handled by this pass. *)
Definition map_cache_children (transform : context -> term -> term) Γ u :=
  match u with
  | tProd na sA sB A B => tProd na sA sB
      (transform Γ A) (transform (Γ ,, vass na sA A) B)
  | tApp na sA sB A B f a => tApp na sA sB
      (transform Γ A) (transform (Γ ,, vass na sA A) B)
      (transform Γ f) (transform Γ a)
  | tInd ind inst args => tInd ind inst (map (transform Γ) args)
  | tConstruct ind k inst args => tConstruct ind k inst (map (transform Γ) args)
  | _ => u
  end.

(** Evaluation is independent of typing certificates. The depth bounds descent
    through products and saturated heads; [reduce] controls head evaluation. *)
Fixpoint reduce_cache_argument (depth : nat) (Γ : context) (t : term) : term :=
  let u := (reduce Γ t).π1 in
  match depth with
  | 0 => u
  | S depth => map_cache_children (reduce_cache_argument depth) Γ u
  end.

Lemma typed_ind_arguments Γ ind inst args T (typed : typing Σ Γ (tInd ind inst args) T) :
  ∑ md id, declared_inductive Σ ind md id *
    (consistent_instance_ext Σ md.(ind_universes) inst *
     ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id inst))).
Proof.
  clear reduce. depind typed.
  - exists mdecl, idecl. split; [assumption|]. split; assumption.
  - now apply IHtyped1.
Qed.

Lemma typed_constructor_arguments Γ ind k inst args T
    (typed : typing Σ Γ (tConstruct ind k inst args) T) :
  ∑ md id cd, declared_constructor Σ (ind, k) md id cd *
    (consistent_instance_ext Σ md.(ind_universes) inst *
     ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd inst))).
Proof.
  clear reduce. depind typed.
  - exists mdecl, idecl, cdecl. split; [assumption|]. split; assumption.
  - now apply IHtyped1.
Qed.

Context (w : wf Σ) (inj : Property1 Σ).

Theorem reduce_cache_argument_sound depth :
  forall Γ t T, typing Σ Γ t T ->
  typing Σ Γ (reduce_cache_argument depth Γ t) T *
    cumulSpec0 typing Σ Γ Conv t (reduce_cache_argument depth Γ t) T.
Proof.
  induction depth as [|depth ih]; intros Γ t T typed;
    cbn [reduce_cache_argument]; destruct (reduce Γ t) as [u red]; cbn.
  - exact (ComputationalComparison.comp_whred_comparison_sound w inj red typed).
  - destruct (ComputationalComparison.comp_whred_comparison_sound w inj red typed)
      as [headed head_conversion].
    assert (spines : forall args Δ, ctx_inst (typing Σ) Γ args Δ ->
      cumul_ctx_inst (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A) Γ args
        (map (reduce_cache_argument depth Γ) args) Δ).
    { intros args Δ inputs. induction inputs; cbn; constructor; eauto.
      match goal with h : typing Σ Γ _ _ |- _ => exact (ih Γ _ _ h).2 end. }
    assert (rebuilt : cumulSpec0 typing Σ Γ Conv u
      (match u with
       | tProd na sA sB A B => tProd na sA sB
           (reduce_cache_argument depth Γ A)
           (reduce_cache_argument depth (Γ ,, vass na sA A) B)
       | tApp na sA sB A B f a => tApp na sA sB
           (reduce_cache_argument depth Γ A)
           (reduce_cache_argument depth (Γ ,, vass na sA A) B)
           (reduce_cache_argument depth Γ f) (reduce_cache_argument depth Γ a)
       | tInd ind inst args => tInd ind inst (map (reduce_cache_argument depth Γ) args)
       | tConstruct ind k inst args =>
           tConstruct ind k inst (map (reduce_cache_argument depth Γ) args)
       | _ => u end) T).
    { destruct u; try (now apply cumul_Refl).
      - pose proof (decl := annotated_prod_decl headed).
        pose proof (codomain := recovered_product_codom headed).
        pose proof (domains := (ih Γ _ _ (unlift_TypUniv decl)).2).
        pose proof (codomains := (ih _ _ _ codomain).2).
        pose proof (natural := type_Prod Σ Γ _ _ _ _ _ decl codomain).
        eapply conversion_along_cumul_path;
          [exact (typing_unique_path w Γ _ _ _ natural headed)|].
        eapply cumul_Prod; try reflexivity; try eassumption.
        + exact (typing_wf_sort w (unlift_TypUniv decl)).
        + exact (typing_wf_sort w codomain).
      - pose proof (function := annotated_app_head headed).
        pose proof (argument := annotated_app_argument headed).
        destruct (annotated_typing_boundary (wfΣ := w) function) as [sort product_typed].
        pose proof (decl := annotated_prod_decl product_typed).
        pose proof (codomain := recovered_product_codom product_typed).
        pose proof (natural := type_App Σ Γ _ _ _ _ _ _ _ decl codomain function argument).
        eapply conversion_along_cumul_path;
          [exact (typing_unique_path w Γ _ _ _ natural headed)|].
        eapply cumul_App; try reflexivity; try eassumption.
        + exact (typing_wf_sort w (unlift_TypUniv decl)).
        + exact (typing_wf_sort w codomain).
        + exact (ih _ _ _ (unlift_TypUniv decl)).2.
        + exact (ih _ _ _ codomain).2.
        + exact (ih _ _ _ function).2.
        + exact (ih _ _ _ argument).2.
      - destruct (typed_ind_arguments _ _ _ _ _ headed) as [md [id [declared [instance inputs]]]].
        pose proof (natural := type_Ind Σ Γ _ _ _ md id (typing_wf_local headed) declared instance inputs).
        eapply conversion_along_cumul_path;
          [exact (typing_unique_path w Γ _ _ _ natural headed)|].
        eapply cumul_Ind; try eassumption; try reflexivity.
        + exact (typing_wf_local headed).
        + exact (spines _ _ inputs).
      - destruct (typed_constructor_arguments _ _ _ _ _ _ headed)
          as [md [id [cd [declared [instance inputs]]]]].
        pose proof (natural := type_Construct Σ Γ _ _ _ _ md id cd (typing_wf_local headed) declared instance inputs).
        eapply conversion_along_cumul_path;
          [exact (typing_unique_path w Γ _ _ _ natural headed)|].
        eapply cumul_Construct; try eassumption; try reflexivity.
        + exact (typing_wf_local headed).
        + exact (spines _ _ inputs). }
    split; [exact (cumul_typing w Γ Conv _ _ _ rebuilt).2|].
    eapply cumul_Trans; [|exact head_conversion|exact rebuilt].
    exact (wf_local_closed_context (wfΣ := w) (typing_wf_local typed)).
Qed.
Lemma reduce_cache_arguments_sound depth Γ args Δ
    (inputs : ctx_inst (typing Σ) Γ args Δ) :
  cumul_ctx_inst (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A) Γ args
    (map (reduce_cache_argument depth Γ) args) Δ.
Proof.
  induction inputs; cbn; constructor; eauto.
  match goal with h : typing Σ Γ _ _ |- _ =>
    exact (reduce_cache_argument_sound depth Γ _ _ h).2 end.
Qed.
End CacheArguments.
