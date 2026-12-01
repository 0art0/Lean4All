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
  - now rw (hl eq_refl).
  - cbn. move/andP=> [hb _]. apply forallb_forall. intros x hx.
    apply in_map_iff in hx as [b' [<- _]]. now rw (hg b' b).
Qed.

Lemma rename_rec_agree_add f Σ Σ' src tgt m m' :
  rename_rec_agree f Σ Σ' -> f src = tgt -> (forall kn, f kn = tgt -> kn = src) ->
  (ind_bodies m = [] -> ind_bodies m' = []) -> ind_finite m' = ind_finite m ->
  rename_rec_agree f (add_global_decl Σ (src, InductiveDecl (arities_decl m)))
    (add_global_decl Σ' (tgt, InductiveDecl (arities_decl m'))).
Proof.
  intros [hk hp] hsrc htgt hl hfin. split.
  - intros kn r. rw /check_recursivity_kind /lookup_env /=.
    case: (eqb_spec kn src) => [->|ne].
    + rw hsrc eqb_refl /= hfin. move/andP=> [-> h] /=.
      move: h; apply forallb_arities_const; [reflexivity|exact hl].
    + case: (eqb_spec (f kn) tgt) => [e|_]; [now elim ne; apply htgt|]. apply hk.
  - intros kn. rw /check_no_projections /lookup_env /=.
    case: (eqb_spec kn src) => [->|ne].
    + rw hsrc eqb_refl /=. intros h.
      move: h; apply forallb_arities_const; [reflexivity|exact hl].
    + case: (eqb_spec (f kn) tgt) => [e|_]; [now elim ne; apply htgt|]. apply hp.
Qed.

(** The base environment: [f] fixes every declared name, so the lookups are
    the same. *)
Lemma rename_rec_agree_fixed f (Σ : global_env) : fixes_names Σ f -> rename_rec_agree f Σ Σ.
Proof.
  intros hf. split.
  - intros kn r. rw /check_recursivity_kind.
    destruct (lookup_env Σ kn) eqn:e => //. now rw (fixes_names_lookup _ _ _ _ hf e) e.
  - intros kn. rw /check_no_projections.
    destruct (lookup_env Σ kn) eqn:e => //. now rw (fixes_names_lookup _ _ _ _ hf e) e.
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

(** ** Composing inductive renamings

    Used to relate the injective swap [kn <-> target] (which the typing
    transport needs) and [mvp_rename] on terms that do not mention
    [target] ([fixed_env_prop] with [target ↦ kn]). *)
From MetaRocq.PCUIC Require Import PCUICInduction.

Lemma nested_map_string_names_compose g h gh n :
  (forall k, g (h k) = gh k) ->
  nested_map_string_names g (nested_map_string_names h n) = nested_map_string_names gh n.
Proof.
  intros e. destruct n as [[? ?] [? ?] [? ?] ? ? ? ?].
  cbv [nested_map_string_names nested_map_inductive]; cbn. rw !e. reflexivity.
Qed.

Lemma nested_map_names_compose g h gh t :
  (forall k, g (h k) = gh k) ->
  nested_map_names g (nested_map_names h t) = nested_map_names gh t.
Proof.
  intros e.
  induction t using term_forall_list_ind; cbn; rw ?(nested_map_string_names_compose g h gh _ e); f_equal; rw ?map_map;
    unfold map_def, map_predicate, map_branch, map_decl, nested_map_inductive in *; cbn in *;
    rw ?e; solve_all.
  all: try (destruct p; cbn in *; f_equal; solve_all).
  all: try (destruct x; cbn in *; f_equal; solve_all).
  all: try (destruct x; cbn in *; f_equal; solve_all).
  all: try (match goal with X : ondecl _ _ |- _ => destruct X as [h1 h2] end;
            unfold option_default in *; cbn in *;
            first [exact h1 | exact h2 | destruct decl_body; cbn in *; [f_equal; first [exact h1|exact h2]|reflexivity]]).
Qed.

From MetaRocq.SetModel Require Import NestedMvpCompile.

(** The injective swap of [kn] and [target]. *)
Definition mvp_swap (kn target k : kername) : kername :=
  if k == kn then target else if k == target then kn else k.

Lemma mvp_swap_injective kn target x y : mvp_swap kn target x = mvp_swap kn target y -> x = y.
Proof.
  rw /mvp_swap.
  destruct (eqb_spec x kn), (eqb_spec y kn), (eqb_spec x target), (eqb_spec y target);
    intros; subst; congruence.
Qed.

(** On a term not mentioning [target] (i.e. fixed by [target ↦ kn], e.g.
    by [fixed_env_prop] when [target] is undeclared), the swap and
    [mvp_rename] agree. *)
Lemma mvp_swap_rename kn target t :
  nested_map_names (fun k => if k == target then kn else k) t = t ->
  nested_map_names (mvp_swap kn target) t = nested_map_names (mvp_rename kn target) t.
Proof.
  intros e. rw -{1}e. apply nested_map_names_compose. intros k.
  rw /mvp_swap /mvp_rename.
  destruct (eqb_spec k target) as [->|ne].
  - rw eqb_refl. destruct (eqb_spec kn kn) as [_|n]; [|congruence].
    destruct (eqb_spec target kn); [subst; reflexivity|reflexivity].
  - destruct (eqb_spec k kn); [reflexivity|]. destruct (eqb_spec k target); [congruence|reflexivity].
Qed.
