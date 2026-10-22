(* Distributed under the terms of the MIT license. *)
(** Typing helpers and structural maps for cached application arguments. *)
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
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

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

End CacheArguments.
