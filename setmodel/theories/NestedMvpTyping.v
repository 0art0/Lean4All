(* Distributed under the terms of the MIT license. *)
(** * Typing side of the MVP compiler (route (b), step (b2))

    Environment-level facts needed to transport the source constructor
    typing to the compiled block [mvp_compile] by [typing_rename_inductives]:
    the recursivity checks of the arities environments agree even though the
    compiled block carries trailing copy bodies ([rename_rec_agree_arities]),
    and a well-formed base environment agrees with itself under any renaming
    fixing its declared names ([rename_rec_agree_fixed]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import NestedInductiveRenaming NestedInductiveRenamingTyping
  FreshNameInvariance.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** The recursivity checks of an arities block do not depend on how many
    bodies it has, as long as it has some: every body of [arities_decl m]
    has no eliminator, no constructors and no projections. *)
Lemma forallb_arities_const (g : one_inductive_body -> bool) l l' :
  (forall b b', g (arities_body b) = g (arities_body b')) ->
  (l = [] -> l' = []) ->
  forallb g (map arities_body l) -> forallb g (map arities_body l').
Proof.
  intros hg hl. destruct l as [|b l].
  - now rewrite (hl eq_refl).
  - cbn. move/andP=> [hb _]. apply forallb_forall. intros x hx.
    apply in_map_iff in hx as [b' [<- _]]. now rewrite (hg b' b).
Qed.

Lemma rename_rec_agree_add f Σ Σ' src tgt m m' :
  rename_rec_agree f Σ Σ' -> f src = tgt -> (forall kn, f kn = tgt -> kn = src) ->
  (ind_bodies m = [] -> ind_bodies m' = []) -> ind_finite m' = ind_finite m ->
  rename_rec_agree f (add_global_decl Σ (src, InductiveDecl (arities_decl m)))
    (add_global_decl Σ' (tgt, InductiveDecl (arities_decl m'))).
Proof.
  intros [hk hp] hsrc htgt hl hfin. split.
  - intros kn r. rewrite /check_recursivity_kind /lookup_env /=.
    case: (eqb_spec kn src) => [->|ne].
    + rewrite hsrc eqb_refl /= hfin. move/andP=> [-> h] /=.
      move: h; apply forallb_arities_const; [reflexivity|exact hl].
    + case: (eqb_spec (f kn) tgt) => [e|_]; [now elim ne; apply htgt|]. apply hk.
  - intros kn. rewrite /check_no_projections /lookup_env /=.
    case: (eqb_spec kn src) => [->|ne].
    + rewrite hsrc eqb_refl /=. intros h.
      move: h; apply forallb_arities_const; [reflexivity|exact hl].
    + case: (eqb_spec (f kn) tgt) => [e|_]; [now elim ne; apply htgt|]. apply hp.
Qed.

(** The base environment: [f] fixes every declared name, so the lookups are
    the same. *)
Lemma rename_rec_agree_fixed f (Σ : global_env) : fixes_names Σ f -> rename_rec_agree f Σ Σ.
Proof.
  intros hf. split.
  - intros kn r. rewrite /check_recursivity_kind.
    destruct (lookup_env Σ kn) eqn:e => //. now rewrite (fixes_names_lookup _ _ _ _ hf e) e.
  - intros kn. rewrite /check_no_projections.
    destruct (lookup_env Σ kn) eqn:e => //. now rewrite (fixes_names_lookup _ _ _ _ hf e) e.
Qed.

(** Both together: the arities environments of a source block and of a block
    with the same finiteness and (at least as many, possibly trailing copy)
    bodies, the renaming fixing the base environment. *)
Theorem rename_rec_agree_arities f (Σ : global_env) src tgt m m' :
  fixes_names Σ f -> f src = tgt -> (forall kn, f kn = tgt -> kn = src) ->
  (ind_bodies m = [] -> ind_bodies m' = []) -> ind_finite m' = ind_finite m ->
  rename_rec_agree f (add_global_decl Σ (src, InductiveDecl (arities_decl m)))
    (add_global_decl Σ (tgt, InductiveDecl (arities_decl m'))).
Proof. intros hf; apply rename_rec_agree_add, rename_rec_agree_fixed, hf. Qed.
