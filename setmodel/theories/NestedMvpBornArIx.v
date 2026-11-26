(** * Run 134 (T1, D133-1 (c), layer 2a): the G2 block has the arities of
    the old originals over the G2 copies

    The G2 share [mvp_share_ix] differs from the old one in its keys (hence
    its copies) and in the constructors of its originals; the originals
    themselves have the old name, captures, indices, sort, elimination and
    relevance.  So the declaration block of the G2 share has the same
    [arities_decl] (hence the same [arities_env]) and the same source block
    [mvp_src_block] as the block of the OLD originals over the G2 copies.
    This is the part of the per-field hybrid that transfers the arity level
    (the typing environment [Σt] of every old copy/original lemma) for free.
    Additive. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMvpCompile NestedMvpShare
  NestedMvpSrcArity NestedMvpCompileIx NestedMvpShareIx NestedMvpInfer NestedMvpIContainer NestedMvpBornBeta2 NestedMvpBornChecks NestedMvpBornNu.
Set Default Goal Selector "!".

(** The arity projection of a body view. *)
Definition nbv_arity (v : nested_body_view) :=
  (v.(nbv_name), v.(nbv_captures), v.(nbv_indices), v.(nbv_sort), v.(nbv_elimination), v.(nbv_relevance)).

Section Generic.
Context (target : kername) (univs : universes_decl) (params : list nested_binder).

Lemma nested_declaration_body_arities u n r v1 v2 : nbv_arity v1 = nbv_arity v2 ->
  arities_body (nested_declaration_body target u n params r v1) =
  arities_body (nested_declaration_body target u n params r v2).
Proof.
  destruct v1, v2; cbn. intros h. injection h as -> -> -> -> -> ->. reflexivity.
Qed.

Lemma mapi_rec_arities_eq u n (o1 o2 : list nested_body_view) k :
  map nbv_arity o1 = map nbv_arity o2 ->
  map arities_body (mapi_rec (nested_declaration_body target u n params) o1 k) =
  map arities_body (mapi_rec (nested_declaration_body target u n params) o2 k).
Proof.
  induction o1 as [|v1 o1 IH] in o2, k |- *; destruct o2 as [|v2 o2]; cbn; try discriminate; [reflexivity|].
  intros h. cbn in h. assert (h1 : nbv_arity v1 = nbv_arity v2) by congruence. assert (h2 : map nbv_arity o1 = map nbv_arity o2) by congruence.
  rewrite (nested_declaration_body_arities _ _ k v1 v2 h1). rewrite (IH _ _ h2). reflexivity.
Qed.

Lemma nested_declaration_block_arities (o1 o2 cps : list nested_body_view) :
  map nbv_arity o1 = map nbv_arity o2 ->
  arities_decl (nested_declaration_block target univs params o1 cps) =
  arities_decl (nested_declaration_block target univs params o2 cps).
Proof.
  intros h.
  assert (hl : #|o1| = #|o2|) by (rewrite <- (length_map nbv_arity o1), h, length_map; reflexivity).
  unfold arities_decl, nested_declaration_block, mapi; cbn. rewrite hl.
  f_equal. rewrite !mapi_rec_app, !map_app. f_equal.
  - now apply mapi_rec_arities_eq.
  - rewrite hl. reflexivity.
Qed.

(** The copy bodies of the two blocks are syntactically equal. *)
Lemma nested_declaration_block_skipn (o1 o2 cps : list nested_body_view) : #|o1| = #|o2| ->
  skipn #|o1| (nested_declaration_block target univs params o1 cps).(ind_bodies) =
  skipn #|o2| (nested_declaration_block target univs params o2 cps).(ind_bodies).
Proof.
  intros hl. unfold nested_declaration_block, mapi; cbn. rewrite !mapi_rec_app.
  rewrite !skipn_all_app_eq; [|now rewrite mapi_rec_length..]. rewrite hl. reflexivity.
Qed.

End Generic.

(** ** The G2 instance *)
Section Ix.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (sb : bool) (D : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Lemma mvp_originals_sh_ix_arity ik keys tbl :
  map nbv_arity (mvp_originals_sh_ix D kn target md ik keys tbl) = map nbv_arity (mvp_originals D kn target md).
Proof.
  unfold mvp_originals_sh_ix, mvp_originals. rewrite !map_map. apply map_ext. intros b. reflexivity.
Qed.

Lemma mvp_originals_sh_ix_length ik keys tbl :
  #|mvp_originals_sh_ix D kn target md ik keys tbl| = #|mvp_originals D kn target md|.
Proof. unfold mvp_originals_sh_ix, mvp_originals. now rewrite !length_map. Qed.

Let b := mvp_bshare_bixk_n3_ix sb D kn target md.
(** The block of the OLD originals over the G2 copies. *)
Definition mvp_bix_mt_old : mutual_inductive_body :=
  nested_declaration_block target md.(ind_universes) (mvp_params md) (mvp_originals D kn target md) b.(bsh_cps).

Lemma mvp_bshare_ix_origs_length : #|b.(bsh_sh).(msh_origs)| = #|mvp_originals D kn target md|.
Proof. apply mvp_originals_sh_ix_length. Qed.

Theorem mvp_bshare_ix_arities : arities_decl b.(bsh_mt) = arities_decl mvp_bix_mt_old.
Proof. apply nested_declaration_block_arities, mvp_originals_sh_ix_arity. Qed.

Theorem mvp_bshare_ix_arities_env (Σ : global_env_ext) :
  arities_env Σ target b.(bsh_mt) = arities_env Σ target mvp_bix_mt_old.
Proof. unfold arities_env. now rewrite mvp_bshare_ix_arities. Qed.

Theorem mvp_bshare_ix_src_block :
  mvp_src_block kn target md b.(bsh_mt) = mvp_src_block kn target md mvp_bix_mt_old.
Proof.
  assert (ho : #|mvp_originals D kn target md| = #|md.(ind_bodies)|) by (unfold mvp_originals; now rewrite length_map).
  unfold mvp_src_block. f_equal. f_equal. f_equal.
  rewrite <- ho. rewrite <- mvp_bshare_ix_origs_length at 1.
  apply nested_declaration_block_skipn, mvp_bshare_ix_origs_length.
Qed.

(** The G2 block and the old-originals block have the same bodies at every
    copy position. *)
Theorem mvp_bshare_ix_nth_copy i : #|md.(ind_bodies)| <= i ->
  nth_error b.(bsh_mt).(ind_bodies) i = nth_error mvp_bix_mt_old.(ind_bodies) i.
Proof.
  intros hi.
  assert (ho : #|mvp_originals D kn target md| = #|md.(ind_bodies)|) by (unfold mvp_originals; now rewrite length_map).
  pose proof (nested_declaration_block_skipn target md.(ind_universes) (mvp_params md) _ _ b.(bsh_cps)
    mvp_bshare_ix_origs_length) as hs.
  rewrite mvp_bshare_ix_origs_length, ho in hs.
  assert (e1 : b.(bsh_mt) = nested_declaration_block target md.(ind_universes) (mvp_params md)
    b.(bsh_sh).(msh_origs) b.(bsh_cps)) by reflexivity.
  rewrite e1. unfold mvp_bix_mt_old.
  replace i with (#|md.(ind_bodies)| + (i - #|md.(ind_bodies)|)) by lia.
  rewrite <- !(nth_error_skipn _ _ (_ - _)). now rewrite hs.
Qed.

(** At the arity level the two blocks agree everywhere. *)
Theorem mvp_bshare_ix_nth_arity i :
  option_map arities_body (nth_error b.(bsh_mt).(ind_bodies) i) =
  option_map arities_body (nth_error mvp_bix_mt_old.(ind_bodies) i).
Proof.
  rewrite <- !nth_error_map.
  exact (f_equal (fun l => nth_error l i) (f_equal ind_bodies mvp_bshare_ix_arities)).
Qed.

End Ix.
