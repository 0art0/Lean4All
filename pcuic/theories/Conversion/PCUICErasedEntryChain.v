(* Distributed under the terms of the MIT license. *)
(** * The entry relation read on the erasure (TO_REVIEW note 152)

    [entry_chain] is the relation between the arguments of two nodes of a
    movable block at one entry of the declared telescope.  The entry is
    classified by its shape under the lifts [tUp] at the root, at the domain
    and at the codomain, which is the shape the erased test of movability
    accepts on a typed entry.  Its clauses are guarded by typing, so that it is transitive without any movability hypothesis and
    before the collapse of chains.  Developed beside
    [PCUICNormalInjectivity.entry_chain], which it is to replace. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICOnFreeVars PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst PCUICEraseAnnotations
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICLiftTower.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

Definition entry_chain {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context)
    (u u' : Instance.t) (s s' : list term) (ty : term) (a a' : term) : Type :=
  match up_core ty with
  | tSort _ => forall S, typing Σ Γ a (tSort S) -> Chain Σ Γ a a'
  | tProd na sA sB D C =>
      match up_core D with
      | tRel _ =>
          match up_core C with
          | tSort _ =>
              forall x S,
                typing Σ Γ
                  (tApp na (subst_instance_sort u sA) (subst_instance_sort u sB)
                     (subst0 s D@[u]) (subst s 1 C@[u]) a x) (tSort S) ->
                Chain Σ Γ
                  (tApp na (subst_instance_sort u sA) (subst_instance_sort u sB)
                     (subst0 s D@[u]) (subst s 1 C@[u]) a x)
                  (tApp na (subst_instance_sort u' sA) (subst_instance_sort u' sB)
                     (subst0 s' D@[u']) (subst s' 1 C@[u']) a' x)
          | _ => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a a' T
          end
      | _ => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a a' T
      end
  | _ => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a a' T
  end.

Inductive args_chain {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context)
    (u u' : Instance.t) : list term -> list term -> context -> list term -> list term -> Type :=
| args_chain_nil s s' : args_chain Σ Γ u u' s s' [] [] []
| args_chain_cons s s' d tel a a' args args' :
    entry_chain Σ Γ u u' s s' d.(decl_type) a a' ->
    args_chain Σ Γ u u' (a :: s) (a' :: s') tel args args' ->
    args_chain Σ Γ u u' s s' (d :: tel) (a :: args) (a' :: args').
Derive Signature for args_chain.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Section ErasedEntryChain.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Local Notation conv Γ t u A := (convSpec0 typing Σ Γ t u A).

(** The target of a chain from a sorted type is sorted. *)
Lemma chain_target_sorted {Γ X Y} (ch : Chain Σ Γ X Y) :
  forall s, typing Σ Γ X (tSort s) -> ∑ s', typing Σ Γ Y (tSort s').
Proof.
  induction ch as [X|X Y Z [s0 st] ch IH|X s0 s1 Z h w l ch IH|X s0 s1 Z h w l ch IH]; intros s hX.
  - exists s. exact hX.
  - exact (IH _ (conv_typing wfΣ _ _ _ _ st).2).
  - exact (IH _ (type_Up _ _ _ _ _ h w l)).
  - exact (IH _ h).
Qed.

Lemma entry_chain_trans {Γ u u' u'' s s' s'' ty a a' a''} :
  is_closed_context Γ ->
  entry_chain Σ Γ u u' s s' ty a a' ->
  entry_chain Σ Γ u' u'' s' s'' ty a' a'' ->
  entry_chain Σ Γ u u'' s s'' ty a a''.
Proof.
  intro hcl. unfold entry_chain.
  assert (hconv : (forall T, typing Σ Γ a T -> conv Γ a a' T) ->
                  (forall T, typing Σ Γ a' T -> conv Γ a' a'' T) ->
                  forall T, typing Σ Γ a T -> conv Γ a a'' T).
  { intros h1 h2 T hT.
    refine (conv_Trans typing Σ Γ _ _ _ _ hcl (h1 T hT) (h2 T _)).
    exact (conv_typing wfΣ _ _ _ _ (h1 T hT)).2. }
  destruct (up_core ty) as [] eqn:E; try exact hconv.
  - intros h1 h2 S hS.
    refine (chain_trans (h1 S hS) _).
    destruct (chain_target_sorted (h1 S hS) _ hS) as [S' hS'].
    exact (h2 S' hS').
  - repeat match goal with
      | |- (forall T, typing _ _ _ T -> _) -> _ => exact hconv
      | |- context [match ?d with _ => _ end] => destruct d
      end.
    intros h1 h2 x S hS.
    refine (chain_trans (h1 x S hS) _).
    destruct (chain_target_sorted (h1 x S hS) _ hS) as [S' hS'].
    exact (h2 x S' hS').
Qed.

Lemma args_chain_trans {Γ} u u' u'' tel : forall s s' s'' args args' args'',
  is_closed_context Γ ->
  args_chain Σ Γ u u' s s' tel args args' ->
  args_chain Σ Γ u' u'' s' s'' tel args' args'' ->
  args_chain Σ Γ u u'' s s'' tel args args''.
Proof.
  induction tel as [|d tel ih]; intros s s' s'' args args' args'' hcl h1 h2.
  - depelim h1. depelim h2. constructor.
  - depelim h1. depelim h2. constructor.
    + eapply entry_chain_trans; eassumption.
    + eapply ih; eassumption.
Qed.

End ErasedEntryChain.
End AbstractPositivity.
