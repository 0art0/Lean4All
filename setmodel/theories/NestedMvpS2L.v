(** * Run 151: the per-key lifted-reference check with a late sort check

    [mvp_s2_key_okb] (NestedMvpTarget.v) reads the late fixed fields of a
    container with lifted references through the strict check of the gate,
    [mvp_copy_late_fieldb] (empty instance).  Here the same check with the
    late conjunct read through a sort check [lsc]
    ([mvp_late_fieldb_g lsc], NestedMvpLateG.v), so that the born route can
    use the polymorphic-instance check [mvp_lsc_p] (NestedMvpBornLp.v).

    - [mvp_s2_key_okb_l lsc]: the check; [mvp_s2_key_okb_l_of]: the strict
      check implies it for every [lsc] above the strict sort check;
    - [mvp_s2_key_okb_l_up], [mvp_s2_key_okb_l_spec]: the two facts the
      constructor typing uses, as for the strict check. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpIContainer NestedMvpTarget NestedMvpLateG.
Set Default Goal Selector "!".

Section S2L.
Context {orc : mvp_orc}.
Context (lsc : context -> term -> Sort.t -> bool) (target : kername).

Fixpoint mvp_s2_fieldsb_l (b : bool) (k : mvp_key) (cmd : mutual_inductive_body) (seen : bool) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | dc :: T =>
    (if mvp_s2_fb target b k q dc then mvp_s2_relb (mvp_beta_spec k q dc.(decl_type)) dc else true) &&
    (if seen then
       (if no_ind_occ k.1.1 dc.(decl_type) then
          (if mvp_is_betab target k q dc then true else mvp_late_fieldb_g lsc cmd q dc)
        else true)
     else true) &&
    mvp_s2_fieldsb_l b k cmd (if seen then true else mvp_s2_fb target b k q dc) (S q) T
  end.

Definition mvp_s2_key_okb_l (b : bool) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  if b then
    (if mvp_ctors_allb cmd (mvp_s2_sortsb target b k 0) then
       (if mvp_ctors_allb cmd (mvp_no_s2b target b k 0) then true
        else if mvp_cmd_index_freeb cmd then mvp_ctors_allb cmd (mvp_s2_fieldsb_l b k cmd false 0) else false)
     else false)
  else true.

(** The strict check is an instance. *)
Lemma mvp_s2_fieldsb_l_of (Σ : global_declarations) (hle : mvp_lsc_le Σ lsc) b k cmd T :
  forall seen q, mvp_s2_fieldsb Σ target b k cmd seen q T -> mvp_s2_fieldsb_l b k cmd seen q T.
Proof.
  induction T as [|dc T IH]; intros seen q; [reflexivity|].
  cbn [mvp_s2_fieldsb mvp_s2_fieldsb_l]. move/andP => [/andP [h0 h1] h2].
  rw h0 (IH _ _ h2) andbT /=.
  destruct seen; [|reflexivity]. destruct (no_ind_occ _ _); [|reflexivity].
  destruct (mvp_is_betab target k q dc); [reflexivity|].
  exact (mvp_late_fieldb_g_of Σ lsc hle cmd q dc h1).
Qed.

Lemma mvp_s2_key_okb_l_of (Σ : global_declarations) (hle : mvp_lsc_le Σ lsc) b k cmd :
  mvp_s2_key_okb Σ target b k cmd = true -> mvp_s2_key_okb_l b k cmd = true.
Proof.
  rw /mvp_s2_key_okb /mvp_s2_key_okb_l. destruct b; [|done].
  destruct (mvp_ctors_allb cmd (mvp_s2_sortsb target true k 0)); [|done].
  destruct (mvp_ctors_allb cmd (mvp_no_s2b target true k 0)); [done|].
  destruct (mvp_cmd_index_freeb cmd); [|done].
  move/mvp_ctors_allb_spec => h. apply/mvp_ctors_allb_spec => bd c hbd hc.
  exact (mvp_s2_fieldsb_l_of Σ hle _ _ _ _ _ _ (h bd c hbd hc)).
Qed.

Lemma mvp_s2_key_okb_l_up b k cmd : mvp_s2_key_okb_l b k cmd = true ->
  forall bd c i d s0, In bd cmd.(ind_bodies) -> In c bd.(ind_ctors) ->
  nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_s2b target b (mvp_beta_spec k i d.(decl_type)) = true ->
  mvp_up_src (mvp_beta_spec k i d.(decl_type)) = Some s0 -> mvp_up_chain s0 d.(decl_sort)@[k.1.2].
Proof.
  rw /mvp_s2_key_okb_l. intros h bd c i d s0 hbd hc hn hs he.
  destruct b; [|discriminate hs].
  destruct (mvp_ctors_allb cmd (mvp_s2_sortsb target true k 0)) eqn:hso; [|discriminate h].
  have hf := proj1 (mvp_ctors_allb_spec cmd _) hso bd c hbd hc.
  exact (mvp_up_chainb_spec _ _ _ (mvp_s2_sortsb_spec target _ _ _ 0 hf i d hn hs) he).
Qed.

Lemma mvp_s2_fieldsb_l_spec b k cmd T : forall seen q, mvp_s2_fieldsb_l b k cmd seen q T ->
  forall Ξ1 dc Ξ2, T = Ξ1 ++ dc :: Ξ2 ->
  (mvp_s2_fb target b k (q + #|Ξ1|) dc -> mvp_s2_relb (mvp_beta_spec k (q + #|Ξ1|) dc.(decl_type)) dc) /\
  (no_ind_occ k.1.1 dc.(decl_type) -> mvp_is_betab target k (q + #|Ξ1|) dc = false ->
   seen || negb (mvp_no_s2b target b k q Ξ1) -> mvp_late_fieldb_g lsc cmd (q + #|Ξ1|) dc).
Proof.
  induction T as [|d0 T IH]; intros seen q h Ξ1 dc Ξ2 e; [destruct Ξ1; discriminate|].
  cbn [mvp_s2_fieldsb_l] in h. move/andP: h => [/andP [hf h0] h1]. destruct Ξ1 as [|e0 Ξ1]; cbn in e.
  - injection e as -> ->. rewrite Nat.add_0_r. split.
    + intros hs. move: hf. by rewrite hs.
    + intros hno hb hs. cbn in hs. rewrite orb_false_r in hs. move: h0. by rewrite hs hno hb.
  - injection e as -> e. cbn [length]. rewrite -Nat.add_succ_comm.
    destruct (IH _ _ h1 Ξ1 dc Ξ2 e) as [IH1 IH2]. split; [exact IH1|].
    intros hno hb hs. apply (IH2 hno hb). move: hs. cbn [mvp_no_s2b].
    destruct seen, (mvp_s2_fb target b k q e0); cbn; auto.
Qed.

Lemma mvp_s2_key_okb_l_spec b k cmd : mvp_s2_key_okb_l b k cmd = true ->
  forall bd c, In bd cmd.(ind_bodies) -> In c bd.(ind_ctors) ->
  (mvp_cmd_index_freeb cmd = true \/
   mvp_slead target b k 0 (List.rev c.(cstr_args)) = mvp_blead target k 0 (List.rev c.(cstr_args))) /\
  forall Ξ1 dc Ξ2, List.rev c.(cstr_args) = Ξ1 ++ dc :: Ξ2 ->
  (mvp_s2_fb target b k #|Ξ1| dc = true -> mvp_s2_relb (mvp_beta_spec k #|Ξ1| dc.(decl_type)) dc = true) /\
  (no_ind_occ k.1.1 dc.(decl_type) = true -> mvp_is_betab target k #|Ξ1| dc = false ->
   mvp_no_s2b target b k 0 Ξ1 = false -> mvp_late_fieldb_g lsc cmd #|Ξ1| dc = true).
Proof.
  rw /mvp_s2_key_okb_l. intros h0 bd c hbd hc.
  have h : (if b then (if mvp_ctors_allb cmd (mvp_no_s2b target b k 0) then true
     else if mvp_cmd_index_freeb cmd then mvp_ctors_allb cmd (mvp_s2_fieldsb_l b k cmd false 0) else false)
    else true) = true.
  { destruct b; [|reflexivity]. destruct (mvp_ctors_allb cmd (mvp_s2_sortsb target true k 0)); [exact h0|discriminate h0]. }
  clear h0.
  have [hno|[eb hno]] : mvp_ctors_allb cmd (mvp_no_s2b target b k 0) = true \/
    (b = true /\ mvp_ctors_allb cmd (mvp_no_s2b target b k 0) = false).
  { destruct b.
    - destruct (mvp_ctors_allb _ _); [now left|now right].
    - left. apply (proj2 (mvp_ctors_allb_spec cmd _)). intros b0 c0 _ _. apply mvp_no_s2b_false. }
  - have hn := proj1 (mvp_ctors_allb_spec cmd _) hno bd c hbd hc. split.
    + right. exact (mvp_slead_no_s2 target _ _ _ _ hn).
    + intros Ξ1 dc Ξ2 e. destruct (mvp_no_s2b_spec target _ _ _ _ hn Ξ1 dc Ξ2 e) as [h1 h2]. cbn in h1. split.
      * rewrite h1. discriminate.
      * intros _ _ h3. rewrite h2 in h3. discriminate.
  - subst b. rewrite hno in h. destruct (mvp_cmd_index_freeb cmd) eqn:hfr; [|discriminate]. split; [now left|].
    have hf := proj1 (mvp_ctors_allb_spec cmd _) h bd c hbd hc.
    intros Ξ1 dc Ξ2 e. destruct (mvp_s2_fieldsb_l_spec _ _ _ _ _ _ hf Ξ1 dc Ξ2 e) as [h1 h2]. cbn in h1, h2. split.
    + exact h1.
    + intros a1 a2 a3. apply (h2 a1 a2). by rewrite a3.
Qed.
End S2L.
