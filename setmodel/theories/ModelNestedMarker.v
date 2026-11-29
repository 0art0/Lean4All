(* Distributed under the terms of the MIT license. *)
(** A fresh symbolic recursive head denotes the original family with its
    fixed prefix restored. This proves the recursive abstraction case; it
    does not posit interpretation preservation of a whole abstraction tree. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedTypedReduction.
From Stdlib Require Import ssreflect ssrbool.
Module ModelNestedMarker (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTypedReduction.ModelNestedTypedReduction Z C.
Import L.
Set Default Goal Selector "!".
Definition nested_marker_env (g : genv) marker owner u formal E : genv :=
 {| g_const := g.(g_const);
    g_ind := fun ind ui v args =>
      if (ind == marker) && (ui == u)
      then g.(g_ind) owner u v (map (interp g v E) formal ++ args)
      else g.(g_ind) ind ui v args;
    g_ctor := g.(g_ctor); g_branch := g.(g_branch) |}.
Lemma nested_marker_env_agrees g marker owner u formal E :
 genv_agree (fun kn => negb (marker.(inductive_mind) == kn)) g
   (nested_marker_env g marker owner u formal E).
Proof.
 split; [intros; reflexivity|]. split; [|split; intros; reflexivity].
 intros ind ui v args away. cbn [nested_marker_env g_ind].
 destruct (ind == marker) eqn:same; [|reflexivity].
 apply eqb_eq in same. subst ind. rw eqb_refl in away. discriminate.
Qed.
Lemma nested_marker_arguments g marker owner u formal E v args :
 forallb (no_ind_occ marker.(inductive_mind)) args ->
 map (interp g v E) args ≡ map (interp (nested_marker_env g marker owner u formal E) v E) args.
Proof.
 induction args as [|x xs ih]; cbn; intro fresh; [reflexivity|].
 apply andb_prop in fresh as [head tail]. apply fequal2; [|exact (ih tail)].
 apply (interp_genv_noocc g (nested_marker_env g marker owner u formal E) v x E marker.(inductive_mind));
 [intros; reflexivity|apply nested_marker_env_agrees|exact head].
Qed.
Lemma nested_marker_recursive_semantics g marker owner u formal E v nrec args :
 forallb (no_ind_occ marker.(inductive_mind)) args ->
 map (interp g v E) (firstn nrec args) ≡ map (interp g v E) formal ->
 interp g v E (tInd owner u args) ≡
 interp (nested_marker_env g marker owner u formal E) v E (tInd marker u (skipn nrec args)).
Proof.
 intros fresh prefix. cbn [interp nested_marker_env g_ind]. rw !eqb_refl. cbn.
 apply fequal.
 transitivity (map (interp g v E) (firstn nrec args) ++ map (interp g v E) (skipn nrec args)).
 - rw -map_app firstn_skipn. reflexivity.
 - apply fequal2; [exact prefix|]. apply nested_marker_arguments, forallb_skipn, fresh.
Qed.
Theorem nested_typed_recursive_abstraction {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ} g
 (conversion_sound : forall Γ  t u A, Σ ⨾ Γ ⊢ t ≡ u : A -> Pcm Σ g Γ  t u A)
 Γ marker owner u formal E v nrec args :
 forallb (no_ind_occ marker.(inductive_mind)) args ->
 All2 (fun arg parameter => ∑ r, up_reduct Σ Γ arg r * up_of parameter r) (firstn nrec args) formal ->
 All (fun t => ∑ A, Σ ⨾ Γ ⊢ t : A) (firstn nrec args) ->
 satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 interp g v E (tInd owner u args) ≡
 interp (nested_marker_env g marker owner u formal E) v E (tInd marker u (skipn nrec args)).
Proof.
 intros fresh reduces typed hv hE. apply nested_marker_recursive_semantics; [exact fresh|].
 exact (nested_uniform_prefix_interpretation wfΣ hInj hHeads g conversion_sound
   Γ (firstn nrec args) formal reduces typed v E hv hE).
Qed.
Lemma nested_marker_lifted_prefix g v formal k E E' :
 (forall i, E' (k+i) ≡ E i) ->
 map (interp g v E') (map (lift0 k) formal) ≡ map (interp g v E) formal.
Proof.
 intro outer. induction formal as [|t ts IH]; cbn; [reflexivity|].
 apply fequal2; [|exact IH].
 exact (trans (interp_lift0 g v k t E') (interp_ext g v t _ E outer)).
Qed.
Lemma nested_marker_under_binders g marker owner u formal k E E' :
 (forall i, E' (k+i) ≡ E i) ->
 genv_eq (nested_marker_env g marker owner u (map (lift0 k) formal) E')
   (nested_marker_env g marker owner u formal E).
Proof.
 intro outer. split; [intros; reflexivity|]. split; [|split; intros; reflexivity].
 intros ind ui v args. cbn [nested_marker_env g_ind].
 destruct ((ind == marker) && (ui == u)); [|reflexivity]. apply fequal.
 apply fequal2; [exact (nested_marker_lifted_prefix g v formal k E E' outer)|reflexivity].
Qed.
Theorem nested_marker_under_binders_interpretation g marker owner u formal k E E' v local t :
 (forall i, E' (k+i) ≡ E i) ->
 interp (nested_marker_env g marker owner u (map (lift0 k) formal) E') v local t ≡
 interp (nested_marker_env g marker owner u formal E) v local t.
Proof.
 intro outer. destruct (interp_genv_eq_box _ _ v t
   (nested_marker_under_binders g marker owner u formal k E E' outer)) as [same]. apply same.
Qed.
Lemma nested_marker_substitution_environment g marker owner u formal root v s E :
 All (no_ind_occ marker.(inductive_mind)) s -> forall i,
 subst_env g v s 0 E i ≡
 subst_env (nested_marker_env g marker owner u formal root) v s 0 E i.
Proof.
 intros absent i. unfold subst_env. cbn. rw Nat.sub_0_r.
 destruct (Nat.ltb_spec i #|s|) as [inside|outside]; [|reflexivity].
 apply (interp_genv_noocc g (nested_marker_env g marker owner u formal root) v _ E marker.(inductive_mind));
 [intros; reflexivity|apply nested_marker_env_agrees|].
 have every := All_forallb _ _ absent.
 apply (proj1 (forallb_forall _ _) every). apply nth_In. exact inside.
Qed.
End ModelNestedMarker.
