(** * Run 126: a level-set universe test over all terms

    [wf_universes Σ t] is [on_universes (wf_universeb Σ) closedu t]; the
    traversal [on_universes] does not read [Σ].  [mvp_lv_univb L t] is the
    same traversal with the level test against a level set [L]; when [L] is
    included in the levels of [Σ] it implies [wf_universes Σ t]
    ([mvp_lv_univb_wf]).  Unlike [mvp_levels_okb] (NestedMvpInfer.v) it
    covers every term former (applications, abstractions, ...). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICWfUniverses.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition mvp_univ_inb (L : LevelSet.t) (u : Universe.t) : bool :=
  LevelExprSet.for_all (fun l => LevelSet.mem (LevelExpr.get_level l) L) u.

Definition mvp_lv_univb {cf : checker_flags} (L : LevelSet.t) (t : term) : bool :=
  on_universes (mvp_univ_inb L) closedu t.

Section Impl.
Context {cf : checker_flags}.

Lemma on_universes_impl (fu fu' : Universe.t -> bool) fc t :
  (forall u, fu u -> fu' u) -> on_universes fu fc t -> on_universes fu' fc t.
Proof.
  intros hu.
  assert (hsort : forall s, on_sortb fu s -> on_sortb fu' s).
  { intros [| |u]; cbn; auto. }
  assert (hinst : forall v, forallb fu v -> forallb fu' v).
  { intros v hv. eapply forallb_impl; tea. intros x _; apply hu. }
  induction t using term_forall_list_ind; cbn in *; auto.
  all: try solve [move=> /andP[] *; rtoProp; repeat split; eauto].
  1:{ move=> h. solve_all. }
  1-2: move=> /andP[] hu0 hargs; apply/andP; split; [now apply hinst|solve_all].
  2:{ move=> /and4P[] h1 h2 h3 h4. apply/and4P; split; eauto. solve_all. }
  2-3: move=> h; solve_all; rtoProp; repeat split; eauto.
  1:{ destruct X as (hpar & hind & hctx & hret).
      move=> h; rtoProp. repeat split; eauto; solve_all.
      rw /test_branch in b |- *.
      move: b => /andP[] hb1 hb2.
      apply/andP; split; eauto. }
  intro h.
  eapply test_primu_test_primu_tPrimProp; tea; cbn; eauto.
Qed.

Lemma mvp_univ_inb_wf (Σ : global_env_ext) L u :
  LevelSet.Subset L (global_ext_levels Σ) -> mvp_univ_inb L u -> wf_universeb Σ u.
Proof.
  intros hL h. rw /wf_universeb.
  apply LevelExprSet.for_all_spec; [intros x y ->; reflexivity|].
  apply LevelExprSet.for_all_spec in h; [|intros x y ->; reflexivity].
  intros e he. specialize (h e he). cbn in h.
  apply LevelSet.mem_spec. apply hL. now apply LevelSet.mem_spec.
Qed.

Lemma mvp_lv_univb_wf (Σ : global_env_ext) L t :
  LevelSet.Subset L (global_ext_levels Σ) -> mvp_lv_univb L t -> wf_universes Σ t.
Proof.
  intros hL. apply on_universes_impl. intros u. exact (mvp_univ_inb_wf Σ L u hL).
Qed.
End Impl.
