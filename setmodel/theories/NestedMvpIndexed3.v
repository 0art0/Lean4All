(** * Run 135 (D134-1): the indexed check at the late oracle [mvp_late_cv3]

    [mvp_indexed_capb] reads the late oracle [mvp_late_cve] for the
    instance check of the result indices.  On convSpec0 under A' it refuses
    at the constructors [conv_Fix] and [conv_CoFix] (run 134 T3), where the
    delta arm [mvp_cv_d11] of [mvp_late_cv3] (run 129) is needed.  The twin
    [mvp_indexed_capb3] reads [mvp_late_cv3]; it is implied by the old check
    ([mvp_indexed_capb3_of_capb]) and gives the same facts, the instance
    part at [mvp_late_cv3] ([mvp_indexed_capb3_spec],
    [mvp_indexed_capb3_assumptions]).  Not read by the gate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpIContainer NestedMvpTarget NestedMvpBornGxS NestedMvpBornOrigCv NestedMvpCtorTyping.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section Indexed3.
Context {orc : mvp_orc} {hxf : mvp_hxf}.

Definition mvp_indexed_capb3 (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : bool :=
  mvp_indexed_cvb (mvp_late_cv3 Σ kn md) Σ kn target md.

Lemma mvp_late_cv3_of_late Σ kn md Γ s T B : mvp_late_cve mvp_ex Σ kn md Γ s T B -> mvp_late_cv3 Σ kn md Γ s T B.
Proof. exact (mvp_cv_or_l _ _ Γ s T B). Qed.

Lemma mvp_indexed_capb3_of_capb Σ kn target md : mvp_indexed_capb Σ kn target md -> mvp_indexed_capb3 Σ kn target md.
Proof.
  intros h. exact (mvp_indexed_cvb_mono _ _ (mvp_late_cv3_of_late Σ kn md) _ _ _ _ (mvp_indexed_capb_late _ _ _ _ h)).
Qed.

Lemma mvp_indexed_capb3_spec Σ kn target md : mvp_indexed_capb3 Σ kn target md -> forall b, In b md.(ind_bodies) ->
  (forall d, In d b.(ind_indices) -> d.(decl_body) = None) /\
  (forall c t, In c b.(ind_ctors) -> In t c.(cstr_indices) ->
     closedn (#|md.(ind_params)| + #|c.(cstr_args)|) t /\ no_ind_occ kn t /\ no_ind_occ target t) /\
  (b.(ind_indices) = [] \/
   forall c, In c b.(ind_ctors) -> #|c.(cstr_args)| <= mvp_first_occ Σ kn (List.rev c.(cstr_args)) \/
     mvp_res_inst_cvib (mvp_late_cv3 Σ kn md) Σ kn md b c).
Proof.
  rewrite /mvp_indexed_capb3. move=> /forallb_forall h b hb.
  move: (h b hb) => /andP [/andP [/forallb_forall ha /forallb_forall hr] hn].
  split; [|split].
  - intros d hd. move: (ha d hd). rewrite /is_assumption. now destruct (decl_body d).
  - intros c t hc ht. move: (hr c hc) => /forallb_forall /(_ t ht) /andP [/andP [h1 h2] h3]. easy.
  - move/orP: hn => [hn|/forallb_forall hc]; [left; now destruct (ind_indices b)|right].
    intros c hc'. move: (hc c hc') => /orP [hle|hr']; [left; now apply Nat.leb_le|right; exact hr'].
Qed.

Lemma mvp_indexed_capb3_assumptions Σ kn target md : mvp_indexed_capb3 Σ kn target md -> forall b, In b md.(ind_bodies) ->
  forallb is_assumption b.(ind_indices).
Proof. rewrite /mvp_indexed_capb3. move=> /forallb_forall h b hb. by move: (h b hb) => /andP [/andP [-> _] _]. Qed.

Lemma mvp_indexed_capb3_asmb Σ kn target md : mvp_indexed_capb3 Σ kn target md -> mvp_indexed_asmb orc hxf md.
Proof. intros h. apply/forallb_forall => b hb. exact (mvp_indexed_capb3_assumptions _ _ _ _ h b hb). Qed.
End Indexed3.
