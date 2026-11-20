(** * Run 94: the born checks of the n3 route

    The born acceptance [mvp_born_okb_bsh] reads the born table through the
    run 63 walk [mvp_born_at] (old [ft] reducer, index-free born
    containers) and the uniform container check [mvp_icontainer].  The n3
    route ([mvp_bshare_bixk_n3], run 92) builds its table with
    [mvp_bixk_at_n2] (ft2 certificates replayed by [mvp_hit_b2], indexed
    born containers, nonuniform data arguments moved by [mvp_bixn_key]) and
    its copies read [mvp_red_sw_b2].  This file gives the checks of the
    n3 route.

    - The lead, reduct and recursive-field checks are stated once over an
      arbitrary born walk [bat] and reduct [bred] ([_g]); the old checks
      are their instances at [mvp_born_at]/[mvp_born_red]
      ([mvp_born_leadb_g_old], [mvp_born_redb_g_old],
      [mvp_rec_fields_okb_b_g]), the n3 checks their instances at
      [mvp_bixk_at_n2]/[mvp_born_red_b2] ([_n3]).
    - The born field check of the n3 table is the run 85 indexed one
      ([mvp_born_fieldb_cv]) over the n3 walk, reduct, sort and copy field.
    - The key check reads [mvp_icontainer_nu].
    Nothing upstream changes; the old statements are untouched. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst PCUICTyping
  PCUICCumulativitySpec PCUICGuardSpecification PCUICAnnotatedCumulTyping.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn NestedMvpBornIx
  NestedMvpBornChecks NestedMvpBornIxK NestedMvpBornIxC NestedMvpBornIxW NestedMvpNorm NestedMvpNormGen
  NestedMvpBornStrip NestedMvpBornStripC NestedMvpInfer NestedMvpNorm2 NestedMvpBornBeta2 NestedMvpBornNu
  NestedMvpCvLead NestedMvpCtorTyping NestedMvpBornTyping NestedMvpShareChecks.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Import PCUICEnvironment.

Local Abbreviation bres := (option (mvp_btab * inductive * mvp_key * list term)).

(** ** The lead, reduct and recursive-field checks over a born walk *)
Section BornG.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (Σ : global_declarations) (target : kername).
Context (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (Tc : context).
Context (bat : nat -> term -> bres) (bred : nat -> term -> term).

Fixpoint mvp_born_first_g (q : nat) (F : context) : nat :=
  match F with
  | [] => 0
  | d :: F => match bat q d.(decl_type) with Some _ => 0 | None => S (mvp_born_first_g (S q) F) end
  end.

Definition mvp_born_leadb_g (bc : one_inductive_body) (c : constructor_body) : bool :=
  let gb := mvp_born_first_g 0 Tc in
  let g := mvp_slead target mvp_ssw k 0 Tc in
  let g1 := Nat.min (mvp_slead target true k 0 Tc) gb in
  alli (fun i d => (i <=? gb) || negb (mvp_born_betaf target k i d)) 0 Tc &&
  (if g <=? gb then true else
   (mvp_cmd_index_freeb cmd || mvp_lead_ctorb_at_g (mvp_lead_cvic (mvp_copy_cvy Σ) Σ) C cmd gb bc c) &&
   alli (fun i d => (i <=? gb) || negb (no_ind_occ C d.(decl_type)) || mvp_born_betaf target k i d ||
      isSome (bat i d.(decl_type)) ||
      mvp_copy_late_fieldb Σ cmd i d || mvp_copy_late_field1b Σ cmd (List.rev (firstn g1 Tc)) g1 i d) 0 Tc).

Definition mvp_born_redb_g (q : nat) (d : context_decl) : bool :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
  | mk_fixed =>
    match bat q d.(decl_type) with
    | Some _ => true
    | None => bred q d.(decl_type) ==
              mvp_beta_or_b target mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)))
    end
  | _ => true
  end.

(** A recursive field is old, or born (its born field check is the
    separate [mvp_born_allb_n3]). *)
Fixpoint mvp_rec_fields_okb_g (q : nat) (F : context) : bool :=
  match F with
  | [] => true
  | d :: F => (mvp_rec_field_oldb C cmd q d.(decl_type) || isSome (bat q d.(decl_type))) &&
              mvp_rec_fields_okb_g (S q) F
  end.

(** *** The facts the born typing lemmas read *)

Lemma mvp_born_first_g_none q F i d : i < mvp_born_first_g q F -> nth_error F i = Some d -> bat (q + i) d.(decl_type) = None.
Proof.
  induction F as [|d0 F IH] in q, i |- *; cbn; [lia|].
  destruct (bat q d0.(decl_type)) eqn:e; [lia|].
  destruct i as [|i]; cbn.
  - intros _ [= <-]. by rw Nat.add_0_r.
  - intros h hn. rw -Nat.add_succ_comm. apply IH; [lia|exact hn].
Qed.

Lemma mvp_born_first_g_some q F : mvp_born_first_g q F < #|F| ->
  ∑ d, (nth_error F (mvp_born_first_g q F) = Some d) × isSome (bat (q + mvp_born_first_g q F) d.(decl_type)).
Proof.
  induction F as [|d0 F IH] in q |- *; cbn; [lia|].
  destruct (bat q d0.(decl_type)) eqn:e.
  - intros _. exists d0. by rw Nat.add_0_r e.
  - intros h. destruct (IH (S q) ltac:(lia)) as [d [h1 h2]]. exists d. split; [exact h1|].
    by rw -Nat.add_succ_comm.
Qed.

Lemma mvp_rec_fields_okb_g_nth q F i d : mvp_rec_fields_okb_g q F -> nth_error F i = Some d ->
  mvp_rec_field_oldb C cmd (q + i) d.(decl_type) = false -> isSome (bat (q + i) d.(decl_type)).
Proof.
  induction F as [|d0 F IH] in q, i |- *; [by destruct i|]. cbn.
  move/andP => [h1 h2]. destruct i as [|i]; cbn.
  - move=> [= <-]. rw Nat.add_0_r. move=> h. by rw h in h1.
  - intros hn. rw -Nat.add_succ_comm. exact (IH _ _ h2 hn).
Qed.

Lemma mvp_born_redb_g_nth F i d : alli mvp_born_redb_g 0 F -> nth_error F i = Some d ->
  bat i d.(decl_type) = None ->
  mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) i d.(decl_type) = mk_fixed ->
  bred i d.(decl_type) = mvp_beta_or_b target mvp_ssw (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))).
Proof.
  intros ha hn hb hc.
  have h : forall n, alli mvp_born_redb_g n F -> forall j, nth_error F j = Some d -> mvp_born_redb_g (n + j) d.
  { clear. induction F as [|d0 F IH]; intros n ha j hn; [by destruct j|]. cbn in ha. move/andP: ha => [h1 h2].
    destruct j as [|j]; cbn in hn.
    - case: hn => <-. by rw Nat.add_0_r.
    - rw -Nat.add_succ_comm. exact (IH _ h2 _ hn). }
  have := h 0 ha i hn. rw /mvp_born_redb_g /= hc hb. by case: eqb_spec.
Qed.

(** The lead check, unfolded: no β-field after the first born field, and
    when the first born field is before the source lead, the container
    lead checks at it and the late-field check on the later non-born
    fixed fields. *)
Lemma mvp_born_leadb_g_spec bc c : mvp_born_leadb_g bc c ->
  let gb := mvp_born_first_g 0 Tc in
  let g := mvp_slead target mvp_ssw k 0 Tc in
  let g1 := Nat.min (mvp_slead target true k 0 Tc) gb in
  (forall i d, nth_error Tc i = Some d -> gb < i -> mvp_born_betaf target k i d = false) /\
  (gb < g ->
   (mvp_cmd_index_freeb cmd || mvp_lead_ctorb_at_g (mvp_lead_cvic (mvp_copy_cvy Σ) Σ) C cmd gb bc c) /\
   (forall i d, nth_error Tc i = Some d -> gb < i -> no_ind_occ C d.(decl_type) ->
      mvp_born_betaf target k i d = false -> bat i d.(decl_type) = None ->
      mvp_copy_late_fieldb Σ cmd i d || mvp_copy_late_field1b Σ cmd (List.rev (firstn g1 Tc)) g1 i d)).
Proof.
  rw /mvp_born_leadb_g. cbv zeta.
  set gb := mvp_born_first_g 0 Tc. set g := mvp_slead target mvp_ssw k 0 Tc.
  set g1 := Nat.min (mvp_slead target true k 0 Tc) gb.
  have nth : forall (f : nat -> context_decl -> bool) i d, alli f 0 Tc -> nth_error Tc i = Some d -> f i d.
  { intros f i d. have : forall n, alli f n Tc -> nth_error Tc i = Some d -> f (n + i) d; [|by move=> h /(h 0)].
    clear. induction Tc as [|d0 F IH] in i |- *; intros n ha hn; [by destruct i|]. cbn in ha. move/andP: ha => [h1 h2].
    destruct i as [|i]; cbn in hn.
    - case: hn => <-. by rw Nat.add_0_r.
    - rw -Nat.add_succ_comm. exact (IH _ _ h2 hn). }
  move/andP => [h1 h2]. split.
  - intros i d hn hlt. have := nth _ _ _ h1 hn. cbn. destruct (Nat.leb_spec i gb); [lia|]. cbn.
    by destruct mvp_born_betaf.
  - intros hlt. destruct (Nat.leb_spec g gb); [lia|]. move/andP: h2 => [h3 h4]. split; [exact h3|].
    intros i d hn hi ho hbf hb. have := nth _ _ _ h4 hn. cbn. destruct (Nat.leb_spec i gb); [lia|].
    by rw ho hbf hb.
Qed.
End BornG.

(** ** The old checks are the instances at the run 63 walk *)
Section BornGOld.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).
Context (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (Tc : context).

Lemma mvp_born_first_g_old q F :
  mvp_born_first_g (mvp_born_at Σ target md T C cmd k kc Tc) q F = mvp_born_first Σ target md T C cmd k kc Tc q F.
Proof. induction F as [|d F IH] in q |- *; cbn; [reflexivity|]. by rw IH. Qed.

Lemma mvp_born_leadb_g_old bc c :
  mvp_born_leadb_g Σ target C cmd k Tc (mvp_born_at Σ target md T C cmd k kc Tc) bc c =
  mvp_born_leadb Σ target md T C cmd k kc Tc bc c.
Proof. rw /mvp_born_leadb_g /mvp_born_leadb mvp_born_first_g_old. reflexivity. Qed.

Lemma mvp_born_redb_g_old q d :
  mvp_born_redb_g target C cmd k (mvp_born_at Σ target md T C cmd k kc Tc) (mvp_born_red Σ target k) q d =
  mvp_born_redb Σ target md T C cmd k kc Tc q d.
Proof. reflexivity. Qed.

Lemma mvp_rec_fields_okb_b_g q F : mvp_rec_fields_okb_b Σ target md T C cmd k kc Tc q F ->
  mvp_rec_fields_okb_g C cmd (mvp_born_at Σ target md T C cmd k kc Tc) q F.
Proof.
  induction F as [|d F IH] in q |- *; cbn; [done|]. move/andP => [h1 h2]. rw (IH _ h2) andbT.
  destruct mvp_rec_field_oldb; [done|]. move: h1. rw /mvp_born_fieldb.
  destruct mvp_born_at; [done|]. by rw andbF.
Qed.
End BornGOld.

(** ** The n3 instances *)
Section BornN3.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

(** A fixed field whose reduct is certified: either the ft2 table
    certifies it ([mvp_hit_b2], replayed by [mvp_nred2]) or the old table
    does ([mvp_ftcert], replayed by [mvp_nred]) at a non-β, non-lift field.
    Both reducts are typed conversions ([mvp_red_certb_typed]). *)
Definition mvp_red_ftcb (t : term) : bool :=
  negb (mvp_ssw && mvp_up_ref target t) &&
  match mvp_beta target t, mvp_beta_src target t, mvp_ftcert t with
  | None, None, Some c => isSome (mvp_nred (nfl := mvp_ft_nfl) (lookup_global Σ) c t)
  | _, _, _ => false
  end.

Definition mvp_red_certb (t : term) : bool := isSome (mvp_hit_b2 Σ target t) || mvp_red_ftcb t.

Section Key.
Context (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (Tc : context).

Definition mvp_born_leadb_n3 (bc : one_inductive_body) (c : constructor_body) : bool :=
  mvp_born_leadb_g Σ target C cmd k Tc (mvp_bixk_at_n2 sb Σ target md T C cmd k kc Tc) bc c.

Definition mvp_born_redb_n3 (q : nat) (d : context_decl) : bool :=
  mvp_born_redb_g target C cmd k (mvp_bixk_at_n2 sb Σ target md T C cmd k kc Tc) (mvp_born_red_b2 Σ target sb k) q d.

(** The reduct check, also accepting a certified reduct. *)
Definition mvp_born_redcb_n3 (q : nat) (d : context_decl) : bool :=
  mvp_born_redb_n3 q d || mvp_red_certb (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))).

(** What the typing chain consumes from [mvp_born_redcb_n3] at a non-born
    fixed field: the reduct is the generic one, or it is certified
    ([mvp_red_certb_typed]). *)
Lemma mvp_born_redcb_n3_nth F i d : alli mvp_born_redcb_n3 0 F -> nth_error F i = Some d ->
  mvp_bixk_at_n2 sb Σ target md T C cmd k kc Tc i d.(decl_type) = None ->
  mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) i d.(decl_type) = mk_fixed ->
  mvp_born_red_b2 Σ target sb k i d.(decl_type) =
    mvp_beta_or_b target mvp_ssw (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) \/
  mvp_red_certb (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))).
Proof.
  intros ha hn hb hc.
  have h : forall n F, alli mvp_born_redcb_n3 n F -> forall j, nth_error F j = Some d -> mvp_born_redcb_n3 (n + j) d.
  { clear. intros n F. induction F as [|d0 F IH] in n |- *; intros ha j hn; [by destruct j|]. cbn in ha. move/andP: ha => [h1 h2].
    destruct j as [|j]; cbn in hn.
    - case: hn => <-. by rw Nat.add_0_r.
    - rw -Nat.add_succ_comm. exact (IH _ h2 _ hn). }
  have := h 0 F ha i hn. rw /mvp_born_redcb_n3 /mvp_born_redb_n3 /mvp_born_redb_g /= hc hb.
  case: eqb_spec => [e|_] /=; [by left|by right].
Qed.

Definition mvp_rec_fields_okb_n3 (q : nat) (F : context) : bool :=
  mvp_rec_fields_okb_g C cmd (mvp_bixk_at_n2 sb Σ target md T C cmd k kc Tc) q F.
End Key.

Definition mvp_rec_ctors_okb_n3 (T : mvp_btab) (k : mvp_key) (kc : list nested_binder) (cmd : mutual_inductive_body) : bool :=
  mvp_ctors_allb cmd (fun Tc => mvp_rec_fields_okb_n3 T k.1.1 cmd k kc Tc 0 Tc).

(** The per-entry capture check of the n3 table: the old one with the
    n3 recursive-field check. *)
Definition mvp_container_capb_atl_n3 (T : mvp_btab) (ue : option LevelSet.t) (k : mvp_key)
  (cmd : mutual_inductive_body) (mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if closedu_instance 0 k.1.2 then
  if mvp_args_capb_mt ue Σ target md mt caps k cmd then
  if mvp_rec_ctors_okb_n3 T k caps cmd then
  if mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) then
  if mvp_lead_yb mvp_yx Σ k.1.1 cmd then
  if mvp_copy_indices_wb mvp_wx (mvp_copy_cv Σ) ue Σ k cmd then
    if mvp_beta_key_okb_y ue Σ target md mvp_yx (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd then true
    else if mvp_bx then
      mvp_beta_key_okb_wyl ue Σ target md mvp_yx (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
    else false
  else false else false else false else false else false else false.

Definition mvp_container_capb_n3 (T : mvp_btab) (k : mvp_key) (cmd mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if mvp_container_capb_atl_n3 T None k cmd mt caps then true
  else mvp_container_capb_atl_n3 T (Some (mvp_levels md cmd)) k cmd mt caps.

Definition mvp_copy_capb_n3 (b : mvp_bshared) : bool :=
  forallb (fun e : mvp_key * list nested_binder => match mvp_container Σ e.1 with
    | Some cmd => mvp_container_capb_n3 b.(bsh_T) e.1 cmd b.(bsh_mt) e.2
    | None => true end) b.(bsh_T) &&
  mvp_copies_recb_sh target md #|b.(bsh_sh).(msh_origs)| b.(bsh_cps) &&
  mvp_caps_closedb_k Σ kn target md b.(bsh_sh).(msh_ik).

Definition mvp_born_ctorsb_n3 (keys : list mvp_key) (T : mvp_btab) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in forallb (fun b => forallb (fun c =>
        let Tc := List.rev c.(cstr_args) in
        mvp_born_leadb_n3 T k.1.1 cmd k kc Tc b c &&
        (existsb (fun k0 => k == k0) keys || alli (mvp_born_redcb_n3 T k.1.1 cmd k kc Tc) 0 Tc))
        b.(ind_ctors)) cmd.(ind_bodies)
    | None => true end) (mvp_bkeys T).

Definition mvp_born_keyb_n3 (b : mvp_bshared) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => let caps := mvp_bcaps b.(bsh_T) k in
      let ue := if mvp_container_capb_atl_n3 b.(bsh_T) None k cmd b.(bsh_mt) caps then None else Some (mvp_levels md cmd) in
      if mvp_icontainer_nu cmd then if cmd.(ind_npars) =? #|k.2| then
      if mvp_copy_orderb Σ k.1.1 cmd then
      if mvp_s2_key_okb Σ target mvp_ssw k cmd then
        mvp_beta_key_okb_wyl ue Σ target md true (mvp_beta_alt ue Σ target md kn caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
      else false else false else false else false
    | None => true end) (mvp_bkeys b.(bsh_T)).

(** *** The born field check over the n3 table (run 85 shape) *)
Section Field.
Context (ik keys : list mvp_key) (mt : mutual_inductive_body) (norigs : nat).
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool)
  (cv : context -> Sort.t -> term -> term -> bool) (ue : option LevelSet.t).
Context (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (Tc : context).

Let bat := mvp_bixk_at_n2 sb Σ target md T C cmd k kc Tc.

Definition mvp_bixk_ftgt_n3 (q : nat) (tc : term) : term :=
  nested_field_target target (abstract_ind_instance mt) norigs (mvp_copy_field_bixk_n2 sb Σ target md ik keys T C cmd k kc Tc q tc).

Definition mvp_bixk_fctx_n3 (q : nat) : context :=
  md.(ind_params) ,,, nested_binders_context kc ,,,
  List.rev (mapi (fun q' d' => vass d'.(decl_name) d'.(decl_sort) (mvp_bixk_ftgt_n3 q' d'.(decl_type))) (firstn q Tc)).

Definition mvp_born_sortb_n3 (q : nat) (d : context_decl) (r : bres) : bool :=
  match r with
  | Some (_, ind', k', _) =>
    match mvp_bcontainer Σ ind' with
    | Some (c', b) =>
      let σ := mvp_copy_sort_sh_n2 sb Σ target C cmd k kc q (mvp_set_sort (subst_instance k.1.2 d.(decl_sort)) d) in
      (σ == mvp_cap_sort_u (mvp_bcaps T k') k'.1.2 c' (subst_instance k'.1.2 b.(ind_sort))) &&
      (relevance_of_sort σ == relevance_of_sort d.(decl_sort))
    | None => false
    end
  | None => false
  end.

Definition mvp_born_capb_n3 (q : nat) (idx : list term) : bool :=
  forallb (fun t => match t with
    | tRel i =>
      if i <? q then
        match nth_error Tc (q - 1 - i) with
        | Some dc => no_ind_occ C dc.(decl_type) &&
            match bat (q - 1 - i) dc.(decl_type) with None => true | Some _ => false end &&
            (mvp_born_red_b2 Σ target sb k (q - 1 - i) dc.(decl_type) ==
             mvp_beta_or_b target mvp_ssw (subst (List.rev k.2) (q - 1 - i) (subst_instance k.1.2 dc.(decl_type)))) &&
            closedn 0 (mvp_born_red_b2 Σ target sb k (q - 1 - i) dc.(decl_type))
        | None => false
        end
      else (i - q <? #|kc|) && match nth_error kc (#|kc| - 1 - (i - q)) with
        | Some b => closedn 0 b.(nb_type)
        | None => false
        end
    | _ => true
    end) idx.

Definition mvp_born_ixcv_at_n3 (q : nat) (r : bres) : bool :=
  match r with
  | Some (_, ind', k', idx) =>
    match mvp_bcontainer Σ ind' with
    | Some (_, b) => mvp_born_ixcvb lk oki cv ue (mvp_bixk_fctx_n3 q) T k' b idx
    | None => false
    end
  | None => false
  end.

Definition mvp_born_fieldb_n3 (q : nat) (d : context_decl) : bool :=
  let r := bat q d.(decl_type) in
  mvp_born_ixcv_at_n3 q r && mvp_born_sortb_n3 q d r &&
  match r with Some (_, _, _, idx) => mvp_born_capb_n3 q idx | None => false end.

Fixpoint mvp_born_fields_okb_n3 (q : nat) (F : context) : bool :=
  match F with
  | [] => true
  | d :: F =>
    match bat q d.(decl_type) with
    | Some _ => mvp_born_fieldb_n3 q d
    | None => true
    end && mvp_born_fields_okb_n3 (S q) F
  end.

Lemma mvp_born_fieldb_n3_inst q d : mvp_born_fieldb_n3 q d ->
  ∑ T' ind' k' idx c' b, (bat q d.(decl_type) = Some (T', ind', k', idx)) ×
    (mvp_bcontainer Σ ind' = Some (c', b)) × mvp_born_ixcvb lk oki cv ue (mvp_bixk_fctx_n3 q) T k' b idx.
Proof.
  rw /mvp_born_fieldb_n3 /mvp_born_ixcv_at_n3.
  destruct (bat q d.(decl_type)) as [[[[T' ind'] k'] idx]|]; [|move=> /=; rw ?andbF ?andFb //].
  destruct (mvp_bcontainer Σ ind') as [[c' b]|] eqn:e; [|move=> /=; rw ?andbF ?andFb //].
  move=> /andP [/andP [h _] _]. by exists T', ind', k', idx, c', b.
Qed.

Lemma mvp_born_fields_okb_n3_nth q F i d : mvp_born_fields_okb_n3 q F -> nth_error F i = Some d ->
  isSome (bat (q + i) d.(decl_type)) -> mvp_born_fieldb_n3 (q + i) d.
Proof.
  induction F as [|d0 F IH] in q, i |- *; [by destruct i|]. cbn.
  move/andP => [h1 h2]. destruct i as [|i]; cbn.
  - move=> [= <-]. rw Nat.add_0_r. by destruct bat.
  - intros hn. rw -Nat.add_succ_comm. exact (IH _ _ h2 hn).
Qed.
End Field.

Definition mvp_born_allb_n3_k (ik keys : list mvp_key) (mt : mutual_inductive_body) (norigs : nat)
  lk oki cv ue (T : mvp_btab) (k : mvp_key) : bool :=
  match mvp_container Σ k with
  | Some cmd => let kc := mvp_bcaps T k in
    forallb (fun b => forallb (fun c => let Tc := List.rev c.(cstr_args) in
      mvp_born_fields_okb_n3 ik keys mt norigs lk oki cv ue T k.1.1 cmd k kc Tc 0 Tc) b.(ind_ctors)) cmd.(ind_bodies)
  | None => true
  end.

Definition mvp_born_allb_n3 lk oki cv ue (b : mvp_bshared) : bool :=
  forallb (mvp_born_allb_n3_k b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) b.(bsh_mt) #|b.(bsh_sh).(msh_origs)|
    lk oki cv ue b.(bsh_T)) (mvp_bkeys b.(bsh_T)).

(** The born acceptance of the n3 route: [mvp_born_okb_bsh] with the n3
    table closure, born field, lead/reduct, key and capture checks. *)
Definition mvp_born_okb_n3 lk oki cv ue (b : mvp_bshared) : bool :=
  if mvp_bixk_closedb_n2 sb Σ target md b.(bsh_T) then
  if mvp_born_allb_n3 lk oki cv ue b then
  if mvp_born_ctorsb_n3 b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_consb Σ md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_keyb_n3 b then
  if mvp_copies_validb_bsh Σ kn target md b then
  if mvp_copy_capb_n3 b then mvp_origs_validb_bsh kn target md b
  else false else false else false else false else false else false else false.

(** *** Soundness facts *)

(** The n3 key check gives the relaxed container shape. *)
Lemma mvp_born_keyb_n3_spec b k cmd : mvp_born_keyb_n3 b -> In k (mvp_bkeys b.(bsh_T)) ->
  mvp_container Σ k = Some cmd ->
  icontainer_nu_spec cmd /\ cmd.(ind_npars) = #|k.2| /\ mvp_copy_orderb Σ k.1.1 cmd /\
  mvp_s2_key_okb Σ target mvp_ssw k cmd.
Proof.
  rw /mvp_born_keyb_n3. move/forallb_forall => h hin hc. move: (h k hin). rw hc.
  destruct (mvp_icontainer_nu cmd) eqn:e1; [|done]. destruct (Nat.eqb_spec cmd.(ind_npars) #|k.2|); [|done].
  destruct mvp_copy_orderb; [|done]. destruct mvp_s2_key_okb; [|done]. intros _.
  by split; [apply/mvp_icontainer_nu_spec|].
Qed.

(** The lead and (new key) reduct checks of one constructor. *)
Lemma mvp_born_ctorsb_n3_at keys T k cmd bc c : mvp_born_ctorsb_n3 keys T -> In k (mvp_bkeys T) ->
  mvp_container Σ k = Some cmd -> In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) ->
  mvp_born_leadb_n3 T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args)) bc c /\
  (existsb (fun k0 => k == k0) keys = false ->
   alli (mvp_born_redcb_n3 T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args))).
Proof.
  rw /mvp_born_ctorsb_n3. move/forallb_forall => h hin hc hb hcc. move: (h k hin). rw hc.
  move/forallb_forall/(_ bc hb)/forallb_forall/(_ c hcc)/andP => [h1 h2]. split; [exact h1|].
  intros hn. by rw hn in h2.
Qed.
End BornN3.

(** ** The copy field of a new key of the n3 table is the generic field *)
Section FieldGb.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).
Context (ik keys : list mvp_key) (T : mvp_btab).

Definition mvp_born_fb_n3 C cmd k (kc : list nested_binder) (Tc : context) (q : nat) (tc : term) : option nested_field_view :=
  match mvp_bixk_at_n2 sb Σ target md T C cmd k kc Tc q tc with
  | Some (_, ind', k', idx) =>
    Some (nfv_container ind' k'.1.2 k'.2 (mvp_params_at (mvp_npars md) (#|kc| + q)) idx
      (mvp_base_in Σ (mvp_bkeys T) k' + ind'.(inductive_ind)))
  | None => None
  end.

Lemma mvp_copy_field_K_n2_g C cmd k kc q tc
  (hred : mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc = mk_fixed ->
     mvp_born_red_b2 Σ target sb k q tc = mvp_beta_or_b target mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 tc))) :
  mvp_copy_field_K_n2 sb Σ target md T C cmd k kc #|kc| q tc =
  mvp_copy_field_g target md kc (mvp_base_in Σ (mvp_bkeys T) k) (mvp_view_ccK Σ md (mvp_bkeys T)) C cmd k q tc.
Proof.
  rw /mvp_copy_field_K_n2 /mvp_copy_field_g.
  destruct (mvp_classify _ _ _ _ _ _) eqn:hc; try reflexivity.
  move: (hred eq_refl). rw /mvp_born_red_b2 => ->. reflexivity.
Qed.

(** The n3 analogue of [mvp_copy_field_b_gb']: the reduct condition is
    what [mvp_born_redb_n3] checks ([mvp_born_redb_g_nth]). *)
Lemma mvp_copy_field_bixk_n2_gb C cmd k kc Tc q tc
  (hnew : existsb (fun k0 => k == k0) keys = false)
  (hred : mvp_bixk_at_n2 sb Σ target md T C cmd k kc Tc q tc = None ->
     mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc = mk_fixed ->
     mvp_born_red_b2 Σ target sb k q tc = mvp_beta_or_b target mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 tc))) :
  mvp_copy_field_bixk_n2 sb Σ target md ik keys T C cmd k kc Tc q tc =
  mvp_copy_field_gb target md kc (mvp_base_in Σ (mvp_bkeys T) k) (mvp_view_ccK Σ md (mvp_bkeys T))
    (mvp_born_fb_n3 C cmd k kc Tc) C cmd k q tc.
Proof.
  rw /mvp_copy_field_bixk_n2 /mvp_copy_field_gb /mvp_born_fb_n3.
  destruct (mvp_bixk_at_n2 _ _ _ _ _ _ _ _ _ _ _ _) as [[[[T' ind'] k'] idx]|] eqn:e; [reflexivity|].
  rw hnew. exact (mvp_copy_field_K_n2_g C cmd k kc q tc (hred eq_refl)).
Qed.
End FieldGb.

(** ** The switched reduct of a certificate hit is typed *)
Section HitSw.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σt : global_env_ext) (wfΣ : wf Σt).
Context {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}
  {hs : mvp_up_sound (global_ext_constraints Σt)}.
Context (Σ : global_declarations) (target : kername)
  (hlk : forall k d, lookup_global Σ k = Some d -> lookup_env Σt.1 k = Some d).

(** [mvp_strip_typed_g]/[mvp_raise_typed_g] at an arbitrary guard checker. *)
Lemma mvp_strip_typed_gc Γ X : forall T s0, Σt ;;; Γ |- X : T -> mvp_up_src X = Some s0 ->
  Σt ;;; Γ |- mvp_strip_up X : tSort s0.
Proof.
  induction X; intros T s0 hX hu; try discriminate.
  cbn [mvp_up_src] in hu. cbn [mvp_strip_up].
  destruct (PCUICConversionBoundary.inversion_tUp hX) as [hA _].
  destruct (mvp_up_src X) as [s1|] eqn:e.
  - injection hu as <-. exact (IHX _ _ hA eq_refl).
  - injection hu as <-. rw (mvp_up_src_none _ e). exact hA.
Qed.

Lemma mvp_raise_typed_gc Γ X : forall T t, Σt ;;; Γ |- X : T -> Σt ;;; Γ |- t : mvp_strip_up X -> Σt ;;; Γ |- t : X.
Proof.
  induction X; intros T t hX ht; try exact ht.
  cbn [mvp_strip_up] in ht.
  destruct (PCUICConversionBoundary.inversion_tUp hX) as [hA [hwf hle]].
  eapply type_Raise; [exact (IHX _ _ hA ht)|exact hA|exact hwf|exact hle].
Qed.

(** The strip step over a typed [mvp_ored_b2]: same shape as
    [mvp_red_sw2_typed]. *)
Lemma mvp_red_sw_b2_of_ored sb Γ t s :
  (Σt ;;; Γ |- mvp_ored_b2 Σ target t : tSort (mvp_osrc_b2 Σ target t s)) ->
  (forall x, Σt ;;; Γ |- x : mvp_ored_b2 Σ target t -> Σt ;;; Γ |- x : t) ->
  (Σt ;;; Γ |- mvp_red_sw_b2 Σ target sb t : tSort (mvp_src_sw_b2 Σ target sb t s)) ×
  (forall x, Σt ;;; Γ |- x : mvp_red_sw_b2 Σ target sb t -> Σt ;;; Γ |- x : t).
Proof.
  intros hr hx.
  rw /mvp_red_sw_b2 /mvp_src_sw_b2.
  destruct (sb && mvp_up_occ target (mvp_ored_b2 Σ target t)) eqn:e; [|split; [exact hr|exact hx]].
  move/andP: e => [_ e].
  destruct (mvp_up_src (mvp_ored_b2 Σ target t)) as [s0|] eqn:hsrc; last first.
  { exfalso. by destruct (mvp_noup_up_src _ (mvp_up_occ_noup target _ e)) as [? h]; rw hsrc in h. }
  split.
  - exact (mvp_strip_typed_gc Γ _ _ s0 hr hsrc).
  - intros x hx'. apply hx. exact (mvp_raise_typed_gc Γ _ _ x hr hx').
Qed.

(** For a field whose ft2 certificate is replayed: the copy field type
    [mvp_red_sw_b2] is typed at the copy sort [mvp_src_sw_b2] and its
    inhabitants are inhabitants of the source field type. *)
Lemma mvp_red_sw_b2_hit_typed sb Γ t s :
  Σt ;;; Γ |- t : tSort s -> isSome (mvp_hit_b2 Σ target t) ->
  (Σt ;;; Γ |- mvp_red_sw_b2 Σ target sb t : tSort (mvp_src_sw_b2 Σ target sb t s)) ×
  (forall x, Σt ;;; Γ |- x : mvp_red_sw_b2 Σ target sb t -> Σt ;;; Γ |- x : t).
Proof.
  intros ht hh.
  destruct (mvp_ored_b2_hit_typed Σt wfΣ Σ target hlk Γ t s ht hh) as [hr hx].
  exact (mvp_red_sw_b2_of_ored sb Γ t s hr hx).
Qed.

(** The old-table certificate: the old reduct [mvp_ored] is the replayed
    [mvp_nred], a typed conversion ([mvp_nred_sound]), at the field sort. *)
Lemma mvp_red_ftcb_typed Γ t s :
  Σt ;;; Γ |- t : tSort s -> mvp_red_ftcb Σ target t ->
  (Σt ;;; Γ |- mvp_ored Σ target t : tSort (mvp_osrc target t s)) ×
  (forall x, Σt ;;; Γ |- x : mvp_ored Σ target t -> Σt ;;; Γ |- x : t).
Proof.
  intros ht. rw /mvp_red_ftcb. move/andP => [h1 h2].
  rw /mvp_ored /mvp_osrc /mvp_fix_red_b /mvp_beta_src_b /mvp_fix_red.
  destruct mvp_ssw; [destruct (mvp_up_ref target t); [done|]|]; cbn -[mvp_beta mvp_beta_src mvp_nred].
  all: destruct (mvp_beta target t); [done|]; destruct (mvp_beta_src target t); [done|].
  all: destruct (mvp_ftcert t) as [c|]; [|done]; destruct (mvp_nred _ c t) as [t'|] eqn:hr; [|done].
  all: have hc := mvp_nred_sound (lookup_global Σ) (nfl := mvp_ft_nfl) (pc := pc) (pst := pst) (gcc := gcc) Σt wfΣ hlk c Γ t t' _ ht hr.
  all: pose proof (snd (conv_typing wfΣ Γ t t' _ hc)) as ht'.
  all: split; [exact ht'|].
  all: intros x hx; exact (type_Conv Σt Γ x t' t s hx ht (conv_Sym typing Σt Γ t t' (tSort s) hc)).
Qed.

(** A certified fixed field: the switched reduct is typed at the copy sort
    and its inhabitants are inhabitants of the source field type. *)
Lemma mvp_red_certb_typed sb Γ t s :
  Σt ;;; Γ |- t : tSort s -> mvp_red_certb Σ target t ->
  (Σt ;;; Γ |- mvp_red_sw_b2 Σ target sb t : tSort (mvp_src_sw_b2 Σ target sb t s)) ×
  (forall x, Σt ;;; Γ |- x : mvp_red_sw_b2 Σ target sb t -> Σt ;;; Γ |- x : t).
Proof.
  intros ht. rw /mvp_red_certb.
  destruct (mvp_hit_b2 Σ target t) as [t'|] eqn:eh; cbn [isSome orb].
  - intros _. apply (mvp_red_sw_b2_hit_typed sb Γ t s ht). by rw eh.
  - intros hf. destruct (mvp_red_ftcb_typed Γ t s ht hf) as [hr hx].
    apply (mvp_red_sw_b2_of_ored sb Γ t s).
    + rw /mvp_ored_b2 /mvp_osrc_b2 eh. exact hr.
    + rw /mvp_ored_b2 eh. exact hx.
Qed.
End HitSw.
