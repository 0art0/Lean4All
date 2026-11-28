(** * Run 131: the arities environment of the regrouped block (A3)

    [md' := mvp_np_md md] declares the same inductive types as [md] with
    the [k] innermost parameters moved to leading indices.  Its arities
    declaration is well formed whenever [md] is ([mvp_np_on_inductive_arities],
    [mvp_np_wf_arities_env]): the arity of every body is unchanged and the
    kept parameters are a prefix of the old ones.  The constructor data of
    [md'] are then re-checked by [mvp_np_recheckb] (NestedMvpNonUniformCheck)
    in that environment; see the header of that file for why they cannot be
    transported from [arities_env Σ kn md]. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping.
From MetaRocq.SetModel Require Import NestedMvpNonUniform.

Section NpArities.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}.

Lemma mvp_np_arity_eq (params gs indices : context) (s : Sort.t) :
  it_mkProd_or_LetIn (params ,,, gs) (it_sort_of_prod indices (Sort.super s))
    (it_mkProd_or_LetIn indices (Sort.super s) (tSort s)) =
  it_mkProd_or_LetIn params (it_sort_of_prod (indices ++ gs) (Sort.super s))
    (it_mkProd_or_LetIn (indices ++ gs) (Sort.super s) (tSort s)).
Proof. rw /app_context !it_mkProd_or_LetIn_app !it_sort_of_prod_app. reflexivity. Qed.

Lemma mvp_np_sort_eq (params gs indices : context) (s : Sort.t) :
  it_sort_of_prod (params ,,, gs) (it_sort_of_prod indices (Sort.super s)) =
  it_sort_of_prod params (it_sort_of_prod (indices ++ gs) (Sort.super s)).
Proof. rw /app_context !it_sort_of_prod_app. reflexivity. Qed.

Lemma mvp_np_on_ind_body_arities Σ kn md i b : mvp_np_okbw md = true ->
  on_ind_body (lift_typing typing) Σ kn md i b ->
  on_ind_body (lift_typing typing) Σ kn (arities_decl (mvp_np_md md)) i (arities_body (mvp_np_body (mvp_np_gs md) b)).
Proof.
  intros hok X.
  have ep : (arities_decl (mvp_np_md md)).(ind_params) = mvp_np_params md by rw /= (mvp_np_md_params_w md hok).
  refine {| ind_cunivs := [] |}.
  - rw ep /=. rw X.(ind_arity_eq) -(mvp_np_params_split md). apply mvp_np_arity_eq.
  - rw ep /=. rw X.(ind_type_sort_eq) -(mvp_np_params_split md). apply mvp_np_sort_eq.
  - exact X.(onArity).
  - constructor.
  - exact tt.
  - unfold check_ind_sorts. cbn.
    split; [constructor; right; split; reflexivity|].
    constructor. destruct Sort.to_family; constructor.
  - exact X.(ind_relevance_compat).
Qed.

(** The arities declaration of the regrouped block is well formed. *)
Lemma mvp_np_on_inductive_arities Σ kn md :
  on_inductive (lift_typing typing) Σ kn md ->
  on_inductive (lift_typing typing) Σ kn (arities_decl (mvp_np_md md)).
Proof.
  destruct (mvp_np_okb md) eqn:hok0; [have hok := mvp_np_okbw_of md hok0|rw (mvp_np_md_id md hok0); exact on_inductive_arities].
  intros [onI onP onN onV onNR].
  have hsplit := mvp_np_params_split md.
  constructor.
  - rw /= (mvp_np_md_bodies_w md hok) map_map. apply forall_nth_error_Alli. intros i x hx.
    rw nth_error_map in hx.
    destruct (nth_error md.(ind_bodies) i) as [b|] eqn:e; cbn in hx; [|discriminate hx].
    injection hx as <-.
    exact (mvp_np_on_ind_body_arities _ _ _ _ _ hok (Alli_nth_error _ _ _ _ _ _ onI e)).
  - rw /= (mvp_np_md_params_w md hok). move: onP. rw /on_context -hsplit.
    intros h. exact (All_local_env_app_inv h).1.
  - rw /= (mvp_np_md_params_w md hok) (mvp_np_md_npars_w md hok).
    have ha := mvp_np_gs_assumptions_w md hok.
    move: onN. rw -hsplit context_assumptions_app ha /mvp_np_k. lia.
  - reflexivity.
  - cbn. rw (mvp_np_md_npars_w md hok) (mvp_np_md_npars_rec md). lia.
  - left. apply arities_decl_idempotent.
Qed.

Lemma mvp_np_wf_arities_env {univs retro Σdecls kn md} :
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro Σdecls ->
  fresh_global kn Σdecls ->
  on_udecl univs (ind_universes md) ->
  on_inductive (lift_typing typing) (mk_global_env univs Σdecls retro, ind_universes md) kn md ->
  wf (arities_env (mk_global_env univs Σdecls retro, ind_universes md) kn (mvp_np_md md)).1.
Proof.
  intros hu hd hfresh hudecl X.
  split; [exact (box hu)|]. cbn. constructor; [exact hd|]. constructor.
  - exact hfresh.
  - cbn. rw mvp_np_md_universes. exact hudecl.
  - have h := mvp_np_on_inductive_arities _ _ _ X.
    cbn. rw mvp_np_md_universes. exact h.
Qed.
End NpArities.
