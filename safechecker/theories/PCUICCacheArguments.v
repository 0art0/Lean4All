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
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}.

Lemma typed_ind_arguments Γ ind inst args T (typed : typing Σ Γ (tInd ind inst args) T) :
  ∑ md id, declared_inductive Σ ind md id *
    (consistent_instance_ext Σ md.(ind_universes) inst *
     ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id inst))).
Proof.
  depind typed.
  - exists mdecl, idecl. split; [assumption|]. split; assumption.
  - now apply IHtyped1.
Qed.

Lemma typed_constructor_arguments Γ ind k inst args T
    (typed : typing Σ Γ (tConstruct ind k inst args) T) :
  ∑ md id cd, declared_constructor Σ (ind, k) md id cd *
    (consistent_instance_ext Σ md.(ind_universes) inst *
     ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd inst))).
Proof.
  depind typed.
  - exists mdecl, idecl, cdecl. split; [assumption|]. split; assumption.
  - now apply IHtyped1.
Qed.

(** The pass runs on terms that have SOME type. The type is never computed
    here: the hypothesis only justifies the reducer's termination. *)
Definition typed_term Γ t : Prop := ∥ ∑ T, typing Σ Γ t T ∥.

Lemma ctx_inst_member_typed {Γ args Δ} (inputs : ctx_inst (typing Σ) Γ args Δ) a :
  In a args -> typed_term Γ a.
Proof.
  induction inputs; cbn; [intros []|intros [<-|member]|].
  - apply sq; eexists; exact t0.
  - exact (IHinputs member).
  - exact IHinputs.
Qed.

Context (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥).

Lemma typed_reduct {Γ t u} (typed : typed_term Γ t) (red : whred Σ Γ t u) : typed_term Γ u.
Proof.
  destruct wfΣ as [w]. destruct hInj as [inj]. destruct typed as [[T h]].
  apply sq; exists T; exact (ComputationalComparison.comp_whred_comparison_sound w inj red h).1.
Qed.

Lemma typed_prod_domain {Γ na sA sB A B} :
  typed_term Γ (tProd na sA sB A B) -> typed_term Γ A.
Proof. intros [[T h]]. apply sq; eexists; exact (unlift_TypUniv (annotated_prod_decl h)). Qed.

Lemma typed_prod_codomain {Γ na sA sB A B} :
  typed_term Γ (tProd na sA sB A B) -> typed_term (Γ ,, vass na sA A) B.
Proof. intros [[T h]]. apply sq; eexists; exact (recovered_product_codom h). Qed.

Lemma typed_app_function {Γ na sA sB A B f a} :
  typed_term Γ (tApp na sA sB A B f a) -> typed_term Γ f.
Proof. intros [[T h]]. apply sq; eexists; exact (annotated_app_head h). Qed.

Lemma typed_app_argument {Γ na sA sB A B f a} :
  typed_term Γ (tApp na sA sB A B f a) -> typed_term Γ a.
Proof. intros [[T h]]. apply sq; eexists; exact (annotated_app_argument h). Qed.

Lemma typed_app_product {Γ na sA sB A B f a} :
  typed_term Γ (tApp na sA sB A B f a) -> typed_term Γ (tProd na sA sB A B).
Proof.
  intros [[T h]]. destruct wfΣ as [w].
  destruct (annotated_typing_boundary (wfΣ := w) (annotated_app_head h)) as [s hp].
  apply sq; eexists; exact hp.
Qed.

Lemma typed_ind_members {Γ ind inst args} :
  typed_term Γ (tInd ind inst args) -> forall a, In a args -> typed_term Γ a.
Proof.
  intros [[T h]] a member.
  destruct (typed_ind_arguments _ _ _ _ _ h) as [md [id [_ [_ inputs]]]].
  exact (ctx_inst_member_typed inputs a member).
Qed.

Lemma typed_construct_members {Γ ind k inst args} :
  typed_term Γ (tConstruct ind k inst args) -> forall a, In a args -> typed_term Γ a.
Proof.
  intros [[T h]] a member.
  destruct (typed_constructor_arguments _ _ _ _ _ _ h) as [md [id [cd [_ [_ inputs]]]]].
  exact (ctx_inst_member_typed inputs a member).
Qed.

(** [map], passing each element the evidence that it is typed. *)
Fixpoint map_typed Γ (transform : forall t, typed_term Γ t -> term) (args : list term) :
    (forall a, In a args -> typed_term Γ a) -> list term :=
  match args with
  | [] => fun _ => []
  | a :: rest => fun typed => transform a (typed a (or_introl eq_refl)) ::
      map_typed Γ transform rest (fun b member => typed b (or_intror member))
  end.

Lemma map_typed_length Γ transform args typed :
  #|map_typed Γ transform args typed| = #|args|.
Proof. induction args; cbn; [reflexivity|now rw IHargs]. Qed.

(** Traverse the children stored in the cache nodes handled by this pass. *)
Definition map_cache_children (transform : forall Γ t, typed_term Γ t -> term) Γ u :
    typed_term Γ u -> term :=
  match u as u0 return typed_term Γ u0 -> term with
  | tProd na sA sB A B => fun typed => tProd na sA sB
      (transform Γ A (typed_prod_domain typed))
      (transform (Γ ,, vass na sA A) B (typed_prod_codomain typed))
  | tApp na sA sB A B f a => fun typed => tApp na sA sB
      (transform Γ A (typed_prod_domain (typed_app_product typed)))
      (transform (Γ ,, vass na sA A) B (typed_prod_codomain (typed_app_product typed)))
      (transform Γ f (typed_app_function typed)) (transform Γ a (typed_app_argument typed))
  | tInd ind inst args => fun typed =>
      tInd ind inst (map_typed Γ (transform Γ) args (typed_ind_members typed))
  | tConstruct ind k inst args => fun typed =>
      tConstruct ind k inst (map_typed Γ (transform Γ) args (typed_construct_members typed))
  | u => fun _ => u
  end.

(** The head reducer receives the typing evidence, which is what lets it
    run without a bound. *)
Context (reduce : forall Γ t, typed_term Γ t -> {u : term & whred Σ Γ t u}).

Fixpoint reduce_cache_argument (depth : nat) (Γ : context) (t : term)
    (typed : typed_term Γ t) {struct depth} : term :=
  let head := reduce Γ t typed in
  match depth with
  | 0 => head.π1
  | S depth => map_cache_children (reduce_cache_argument depth) Γ head.π1
      (typed_reduct typed head.π2)
  end.

(** Evaluation is independent of typing certificates. The depth bounds descent
    through products and saturated heads; [reduce] controls head evaluation. *)
Context (w : wf Σ) (inj : Property1 Σ).

Lemma map_typed_spines depth Γ args Δ (inputs : ctx_inst (typing Σ) Γ args Δ)
    (ih : forall t typed T, typing Σ Γ t T ->
      cumulSpec0 typing Σ Γ Conv t (reduce_cache_argument depth Γ t typed) T) :
  forall hargs,
  cumul_ctx_inst (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A) Γ args
    (map_typed Γ (reduce_cache_argument depth Γ) args hargs) Δ.
Proof.
  induction inputs; intro hargs; cbn; constructor; eauto.
Qed.

Theorem reduce_cache_argument_sound depth :
  forall Γ t typed T, typing Σ Γ t T ->
  typing Σ Γ (reduce_cache_argument depth Γ t typed) T *
    cumulSpec0 typing Σ Γ Conv t (reduce_cache_argument depth Γ t typed) T.
Proof.
  induction depth as [|depth ih]; intros Γ t typed T ht;
    cbn [reduce_cache_argument]; destruct (reduce Γ t typed) as [u red]; cbn.
  - exact (ComputationalComparison.comp_whred_comparison_sound w inj red ht).
  - destruct (ComputationalComparison.comp_whred_comparison_sound w inj red ht)
      as [headed head_conversion].
    assert (rebuilt : forall hu, cumulSpec0 typing Σ Γ Conv u
      (map_cache_children (reduce_cache_argument depth) Γ u hu) T).
    { intro hu. destruct u; cbn [map_cache_children]; try (now apply cumul_Refl).
      - pose proof (decl := annotated_prod_decl headed).
        pose proof (domain := unlift_TypUniv decl).
        pose proof (codomain := recovered_product_codom headed).
        pose proof (natural := type_Prod Σ Γ _ _ _ _ _ decl codomain).
        eapply conversion_along_cumul_path;
          [exact (typing_unique_path w Γ _ _ _ natural headed)|].
        eapply cumul_Prod; try reflexivity; try eassumption.
        + exact (typing_wf_sort w domain).
        + exact (typing_wf_sort w codomain).
        + exact (ih _ _ _ _ domain).2.
        + exact (ih _ _ _ _ codomain).2.
      - pose proof (function := annotated_app_head headed).
        pose proof (argument := annotated_app_argument headed).
        destruct (annotated_typing_boundary (wfΣ := w) function) as [sort product_typed].
        pose proof (decl := annotated_prod_decl product_typed).
        pose proof (domain := unlift_TypUniv decl).
        pose proof (codomain := recovered_product_codom product_typed).
        pose proof (natural := type_App Σ Γ _ _ _ _ _ _ _ decl codomain function argument).
        eapply conversion_along_cumul_path;
          [exact (typing_unique_path w Γ _ _ _ natural headed)|].
        eapply cumul_App; try reflexivity; try eassumption.
        + exact (typing_wf_sort w domain).
        + exact (typing_wf_sort w codomain).
        + exact (ih _ _ _ _ domain).2.
        + exact (ih _ _ _ _ codomain).2.
        + exact (ih _ _ _ _ function).2.
        + exact (ih _ _ _ _ argument).2.
      - destruct (typed_ind_arguments _ _ _ _ _ headed) as [md [id [declared [instance inputs]]]].
        pose proof (natural := type_Ind Σ Γ _ _ _ md id (typing_wf_local headed) declared instance inputs).
        eapply conversion_along_cumul_path;
          [exact (typing_unique_path w Γ _ _ _ natural headed)|].
        eapply cumul_Ind; try eassumption; try reflexivity.
        + exact (typing_wf_local headed).
        + apply (map_typed_spines depth Γ _ _ inputs).
          intros t' typed' T' h'. exact (ih _ _ _ _ h').2.
      - destruct (typed_constructor_arguments _ _ _ _ _ _ headed)
          as [md [id [cd [declared [instance inputs]]]]].
        pose proof (natural := type_Construct Σ Γ _ _ _ _ md id cd (typing_wf_local headed) declared instance inputs).
        eapply conversion_along_cumul_path;
          [exact (typing_unique_path w Γ _ _ _ natural headed)|].
        eapply cumul_Construct; try eassumption; try reflexivity.
        + exact (typing_wf_local headed).
        + apply (map_typed_spines depth Γ _ _ inputs).
          intros t' typed' T' h'. exact (ih _ _ _ _ h').2. }
    pose proof (rebuilt (typed_reduct typed red)) as rebuilt'.
    split; [exact (cumul_typing w Γ Conv _ _ _ rebuilt').2|].
    eapply cumul_Trans; [|exact head_conversion|exact rebuilt'].
    exact (wf_local_closed_context (wfΣ := w) (typing_wf_local ht)).
Qed.
End CacheArguments.
