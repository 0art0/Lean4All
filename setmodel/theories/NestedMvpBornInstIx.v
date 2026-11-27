(** * Run 137, L6 item 7 (syntactic half): the block equations of the
    emitted ix born block [bsh_mt (mvp_bshare_bixk_n3_ix ..)], restated on
    the born table (decision D123-4 = (b), design/R137-L6.md §2).
    - [bix_mt_params], [bix_mt_npars], [bix_mt_univ]: as for the old block;
    - [bix_mt_orig]: the original bodies are the ix originals
      [mvp_original_body_sh_ix] (ix keys, ix occurrences), not the flat
      [mvp_original_body];
    - [bix_mt_copy]: the copy of body [b0] of a born key [k] sits at
      [#|md| + mvp_base_in Σ (mvp_bkeys T) k + b0], is the born copy body
      [mvp_copy_body_bixk_n2] over the table captures [mvp_bcaps T k], and
      its indices are the table captures followed by the copy indices.
    These are the [mt_orig] / [mt_copy] premises of [NewIndG] read on the
    born table; the semantic half (keys, copies, [adm], [Kf] of
    [born_blocks_corr_r]) is item 7 proper (R137-L6.md §3). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpInfer NestedMvpTarget NestedMvpShare NestedMvpBorn NestedMvpBornNu NestedMvpBornCtorN2
  NestedMvpIContainer NestedMvpBornChecks NestedMvpBornBeta2 NestedMvpShareIx.

Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BornInstIx.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (sb : bool) (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).

Let b := mvp_bshare_bixk_n3_ix sb Σ kn tg md.
Let sh := b.(bsh_sh).
Let T := b.(bsh_T).
Let mt := b.(bsh_mt).

Lemma bix_mt_params : mt.(ind_params) = nested_binders_context (mvp_params md).
Proof. reflexivity. Qed.

Lemma bix_mt_npars : mt.(ind_npars) = #|md.(ind_params)|.
Proof. by rewrite /mt /b /mvp_bshare_bixk_n3_ix /= /mvp_params List.length_rev length_map. Qed.

Lemma bix_mt_univ : mt.(ind_universes) = md.(ind_universes).
Proof. reflexivity. Qed.

Lemma bix_origs_length : #|sh.(msh_origs)| = #|md.(ind_bodies)|.
Proof. by rewrite /sh /b /mvp_bshare_bixk_n3_ix /= /mvp_originals_sh_ix length_map. Qed.

Lemma bix_mt_orig j bo : nth_error md.(ind_bodies) j = Some bo ->
  nth_error mt.(ind_bodies) j = Some (nested_declaration_body tg (mvp_instance md) #|sh.(msh_origs)|
    (mvp_params md) j (mvp_original_body_sh_ix Σ kn tg md sh.(msh_ik) sh.(msh_keys) sh.(msh_tbl) bo)).
Proof.
  intros hb. cbn [mt b mvp_bshare_bixk_n3_ix nested_declaration_block ind_bodies].
  rewrite nth_error_mapi nth_error_app_lt.
  { cbn. rewrite /mvp_originals_sh_ix length_map. now apply nth_error_Some_length in hb. }
  cbn. rewrite /mvp_originals_sh_ix nth_error_map hb. reflexivity.
Qed.

Lemma bix_mt_copy k cmd b0 bc : In k (mvp_bkeys T) -> mvp_container Σ k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  nth_error mt.(ind_bodies) (#|md.(ind_bodies)| + (mvp_base_in Σ (mvp_bkeys T) k + b0)) =
    Some (nested_declaration_body tg (mvp_instance md) #|sh.(msh_origs)| (mvp_params md)
      (#|md.(ind_bodies)| + (mvp_base_in Σ (mvp_bkeys T) k + b0))
      (mvp_copy_body_bixk_n2 sb Σ tg md sh.(msh_ik) sh.(msh_keys) T k.1.1 cmd k (mvp_bcaps T k) bc)).
Proof.
  intros hin hc hb. cbn [mt b mvp_bshare_bixk_n3_ix nested_declaration_block ind_bodies].
  rewrite nth_error_mapi nth_error_app_ge.
  { cbn. rewrite /mvp_originals_sh_ix length_map. lia. }
  cbn [bsh_sh msh_origs mvp_share_ix]. rewrite /mvp_originals_sh_ix length_map.
  replace (#|md.(ind_bodies)| + _ - #|md.(ind_bodies)|) with (mvp_base_in Σ (mvp_bkeys T) k + b0) by lia.
  rewrite (mvp_copies_T_bixk_n2_nth sb Σ tg md _ _ T k cmd b0 bc hin hc hb). reflexivity.
Qed.

(** The copy indices, as [mt_copy] reads them: table captures, then the
    copy indices of the container body. *)
Lemma bix_copy_indices k cmd bc :
  (mvp_copy_body_bixk_n2 sb Σ tg md sh.(msh_ik) sh.(msh_keys) T k.1.1 cmd k (mvp_bcaps T k) bc).(nbv_captures) = mvp_bcaps T k /\
  (mvp_copy_body_bixk_n2 sb Σ tg md sh.(msh_ik) sh.(msh_keys) T k.1.1 cmd k (mvp_bcaps T k) bc).(nbv_indices) = mvp_copy_indices k bc.
Proof. split; reflexivity. Qed.

End BornInstIx.
