(* Distributed under the terms of the MIT license. *)
(** Translate symbolic arity heads, including occurrences inside annotations.
    Inserted prefixes are already target terms at the indicated binder depth.
    Constructor/case/projection metadata and their closed declaration contexts
    are unchanged: symbolic arity heads do not declare these operations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
 PCUICOnFreeVars PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Record nested_head_target := {
 nht_inductive : inductive;
 nht_instance : Instance.t;
 nht_prefix : list term
}.
Definition nested_head_translation := nat -> inductive -> Instance.t -> option nested_head_target.
Fixpoint nested_translate_heads (ρ : nested_head_translation) k (t : term) : term :=
 match t with
 | tRel n => tRel n | tVar n => tVar n
 | tEvar n args => tEvar n (map (nested_translate_heads ρ k) args)
 | tSort s => tSort s
 | tUp s s' A => tUp s s' (nested_translate_heads ρ k A)
 | tUpA T s' f => tUpA (nested_translate_heads ρ k T) s' (nested_translate_heads ρ k f)
 | tProd na sa sb A B => tProd na sa sb (nested_translate_heads ρ k A) (nested_translate_heads ρ (S k) B)
 | tLambda na sa sb A B t => tLambda na sa sb (nested_translate_heads ρ k A)
     (nested_translate_heads ρ (S k) B) (nested_translate_heads ρ (S k) t)
 | tLetIn na s v A t B => tLetIn na s (nested_translate_heads ρ k v) (nested_translate_heads ρ k A)
     (nested_translate_heads ρ (S k) t) (nested_translate_heads ρ (S k) B)
 | tApp na sa sb A B t a => tApp na sa sb (nested_translate_heads ρ k A)
     (nested_translate_heads ρ (S k) B) (nested_translate_heads ρ k t) (nested_translate_heads ρ k a)
 | tConst name u => tConst name u
 | tNat ind value => tNat ind value
 | tStr n p e => tStr n p (nested_translate_heads ρ k e)
 | tInd ind u args =>
   let args' := map (nested_translate_heads ρ k) args in
   match ρ k ind u with
   | Some target => tInd target.(nht_inductive) target.(nht_instance) (target.(nht_prefix) ++ args')
   | None => tInd ind u args'
   end
 | tConstruct ind c u args => tConstruct ind c u (map (nested_translate_heads ρ k) args)
 | tCase ci p t branches => tCase ci (map_predicate_k id (nested_translate_heads ρ) k p)
     (nested_translate_heads ρ k t) (map_branches_k (nested_translate_heads ρ) id k branches)
 | tProj p u args s t => tProj p u (map (nested_translate_heads ρ k) args) s (nested_translate_heads ρ k t)
 | tFix ds i => tFix (map (map_def (nested_translate_heads ρ k) (nested_translate_heads ρ (#|ds|+k))) ds) i
 | tCoFix ds i => tCoFix (map (map_def (nested_translate_heads ρ k) (nested_translate_heads ρ (#|ds|+k))) ds) i
 | tPrim p => tPrim (map_prim (nested_translate_heads ρ k) p)
 end.
Definition nested_lift_head_target k target :=
 {| nht_inductive := target.(nht_inductive); nht_instance := target.(nht_instance);
    nht_prefix := map (lift0 k) target.(nht_prefix) |}.
Definition nested_lift_head_translation (ρ : inductive -> Instance.t -> option nested_head_target) : nested_head_translation :=
 fun k ind u => option_map (nested_lift_head_target k) (ρ ind u).

Lemma nested_translate_heads_identity t k :
 nested_translate_heads (fun _ _ _ => None) k t = t.
Proof.
 induction t in k |- * using term_forall_list_ind; cbn in *;
   unfold map_def, map_predicate_k, map_branch_k in *; cbn in *;
   autorewrite with map; solve_all; try easy;
   repeat progress (f_equal; solve_all).
Qed.

Lemma nested_head_prefix_lift_supported P k prefix :
 forallb (on_free_vars P) prefix ->
 forallb (on_free_vars (shiftnP k P)) (map (lift0 k) prefix).
Proof.
 intro support. apply All_forallb, All_map. eapply All_impl; [now apply forallb_All|].
 intros t ht. apply on_free_vars_lift0.
 eapply on_free_vars_impl; [|exact ht].
 intros i hi. unfold addnP, shiftnP. replace (k + i - k) with i by lia.
 apply/orP. right. exact hi.
Qed.

Theorem nested_translate_heads_supported t : forall ρ P k,
 (forall depth ind u target, ρ depth ind u = Some target ->
    forallb (on_free_vars (shiftnP depth P)) target.(nht_prefix)) ->
 on_free_vars (shiftnP k P) t ->
 on_free_vars (shiftnP k P) (nested_translate_heads ρ k t).
Proof.
 induction t using term_forall_list_ind; simpl => //;
   unfold map_def, map_predicate_k, map_branch_k in *; cbn in *;
   try setoid_rewrite shiftnP_add.
 all: repeat match goal with h : _ |- _ => progress (setoid_rewrite shiftnP_add in h) end.
 all: solve_all.
 all: try (unfold test_def in *; rtoProp; eauto with all).
 all: try (destruct a as [hd [hc ha]]; eauto with all).
 { have arguments : forallb (on_free_vars (shiftnP k P)) (map (nested_translate_heads ρ k) args).
   { apply All_forallb, All_map. eapply All_impl; [exact H0|].
     intros x [ih supported]. exact (ih ρ P k H supported). }
   destruct (ρ k i u) eqn:found; cbn; [|exact arguments].
   rw forallb_app arguments andb_true_r. now eapply H. }
 all: cbn in *; setoid_rewrite shiftnP_add.
 all: repeat match goal with h : _ |- _ => progress (setoid_rewrite shiftnP_add in h) end.
 all: split; eauto with all.
Qed.

Corollary nested_translate_lifted_heads_supported ρ P k t :
 (forall ind u target, ρ ind u = Some target -> forallb (on_free_vars P) target.(nht_prefix)) ->
 on_free_vars (shiftnP k P) t ->
 on_free_vars (shiftnP k P) (nested_translate_heads (nested_lift_head_translation ρ) k t).
Proof.
 intros prefixes. apply nested_translate_heads_supported.
 intros depth ind u target. unfold nested_lift_head_translation.
 destruct (ρ ind u) as [original|] eqn:found; cbn; [|discriminate].
 intro equal. inversion equal; subst. cbn.
 apply nested_head_prefix_lift_supported. now eapply prefixes.
Qed.
