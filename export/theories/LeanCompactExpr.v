(* Distributed under the terms of the MIT license. *)
(** The fused step of the compact Lean reader on an expression line.

    The reference ([LeanCompactReference.compact_items]) runs three passes
    over an expression line: [LeanAst.line_wf] on the set of defined ids,
    [LeanStream.resolve_next] on the table of resolved expressions and
    [LeanTranslate.sk_line] on the table of skeletons.  [cx_step] does the
    three in one pass over a single array table ([LeanCompactTable.tbl])
    whose entry for an id is the pair of its resolved expression and its
    skeleton: presence in the table is membership, and each child is looked
    up once.

    [cx_step_sim] is the simulation: under the invariant [cinv] relating
    the compact state to the three reference states, [cx_step] refuses
    exactly the lines [line_wf] refuses and otherwise re-establishes [cinv]
    with the three reference states after the line.  All eleven expression
    records are covered. *)
From Stdlib Require Import List NArith Bool Lia MSetPositive.
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanStream LeanCompactTable
  LeanCompactReference.
Import ListNotations.
Local Open Scope ires_scope.
Set Default Goal Selector "!".

(** ** The compact state *)

(** A resolved expression with its skeleton. *)
Definition centry : Type := xexpr * xsk.
Definition cdummy : centry := (XBVar 0, SkNone).

(** [cs_wf] holds the name and level ids (its [ws_exprs] is not used);
    [cs_pending] is the pending resolution with an empty [rs_exprs];
    [cs_tbl] holds the expressions; [cs_next] is the next stamp. *)
Record cstate := {
  cs_wf : wf_state;
  cs_pending : pending_state;
  cs_tbl : tbl centry;
  cs_next : positive }.

Definition cs_init : cstate := {|
  cs_wf := wf_init; cs_pending := IOk (rs_init, []); cs_tbl := tbl_empty cdummy; cs_next := 1 |}.

Definition cs_start m : cstate := {|
  cs_wf := wf_init; cs_pending := IOk (rs_start m, []); cs_tbl := tbl_empty cdummy; cs_next := 1 |}.

Definition present {A} (o : option A) : bool := match o with Some _ => true | None => false end.

(** ** The step *)

(** A resolution under the pending state: a failure becomes the pending
    state, and nothing is computed once the resolution has failed. *)
Definition settle {A} (pending : pending_state) (d : A) (f : rstate -> ires A) : pending_state * A :=
  match pending with
  | IOk (st, _) =>
    match f st with
    | IOk x => (pending, x)
    | IReject m => (IReject m, d)
    | IDecline m => (IDecline m, d)
    end
  | _ => (pending, d)
  end.

(** Well-formedness, value and skeleton of a record: [None] when the record
    is ill-formed, otherwise the pending resolution after it, its value and
    its skeleton.  The value is meaningless once the resolution has
    failed. *)
Definition cx_rec (wf : wf_state) (pending : pending_state) (t : tbl centry) (s : positive)
  (r : lexpr_rec) : option (pending_state * xexpr * xsk) :=
  match r with
  | LEApp f a =>
    match tbl_find t f, tbl_find t a with
    | Some (vf, kf), Some (va, ka) => Some (pending, XApp vf va, SkApp s kf ka)
    | _, _ => None
    end
  | LELam n ty body _ =>
    if name_ok wf n then
      match tbl_find t ty, tbl_find t body with
      | Some (vt, kt), Some (vb, kb) =>
        let '(p, x) := settle pending [] (fun st => r_name st n) in
        Some (p, XLam x vt vb, SkBind s kt kb)
      | _, _ => None
      end
    else None
  | LEPi n ty body _ =>
    if name_ok wf n then
      match tbl_find t ty, tbl_find t body with
      | Some (vt, kt), Some (vb, kb) =>
        let '(p, x) := settle pending [] (fun st => r_name st n) in
        Some (p, XPi x vt vb, SkBind s kt kb)
      | _, _ => None
      end
    else None
  | LELet n ty val body _ =>
    if name_ok wf n then
      match tbl_find t ty, tbl_find t val, tbl_find t body with
      | Some (vt, kt), Some (vv, kv), Some (vb, kb) =>
        let '(p, x) := settle pending [] (fun st => r_name st n) in
        Some (p, XLet x vt vv vb, SkLet s kt kv kb)
      | _, _, _ => None
      end
    else None
  | LEProj tn idx e =>
    if name_ok wf tn then
      match tbl_find t e with
      | Some (ve, ke) =>
        let '(p, x) := settle pending [] (fun st => r_name st tn) in
        Some (p, XProj x idx ve, SkProj s ke)
      | None => None
      end
    else None
  | LEMData _ e =>
    match tbl_find t e with
    | Some (ve, ke) => Some (pending, ve, ke)
    | None => None
    end
  | LEBVar _ | LESort _ | LEConst _ _ | LENat _ | LEStr _ =>
    if expr_rec_wf wf r then
      let '(p, v) := settle pending (XBVar 0) (fun st => r_expr_rec st r) in
      Some (p, v, SkLeaf s)
    else None
  end.

(** One expression line: [None] is a parse or reference error. *)
Definition cx_step (c : cstate) (id : N) (r : lexpr_rec) : option cstate :=
  match tbl_find (cs_tbl c) id with
  | Some _ => None
  | None =>
    match cx_rec (cs_wf c) (cs_pending c) (cs_tbl c) (cs_next c) r with
    | Some (p, v, k) =>
      Some {| cs_wf := cs_wf c; cs_pending := p; cs_tbl := tbl_set (cs_tbl c) id (v, k);
              cs_next := Pos.succ (cs_next c) |}
    | None => None
    end
  end.

(** ** Machine integer ids

    The same step for a record whose ids are machine integers
    ([LeanCompactMatcher.irec]): the table is indexed with the integers
    themselves, and the [N] ids are built only when the id is not the
    next dense one. *)

Definition cx_rec_int (wf : wf_state) (pending : pending_state) (t : tbl centry) (s : positive)
  (r : LeanCompactMatcher.irec) : option (pending_state * xexpr * xsk) :=
  match r with
  | LeanCompactMatcher.IApp f a =>
    match tbl_find_int t f, tbl_find_int t a with
    | Some (vf, kf), Some (va, ka) => Some (pending, XApp vf va, SkApp s kf ka)
    | _, _ => None
    end
  | LeanCompactMatcher.ILam n ty body _ =>
    if name_ok wf n then
      match tbl_find_int t ty, tbl_find_int t body with
      | Some (vt, kt), Some (vb, kb) =>
        let '(p, x) := settle pending [] (fun st => r_name st n) in
        Some (p, XLam x vt vb, SkBind s kt kb)
      | _, _ => None
      end
    else None
  | LeanCompactMatcher.IPi n ty body _ =>
    if name_ok wf n then
      match tbl_find_int t ty, tbl_find_int t body with
      | Some (vt, kt), Some (vb, kb) =>
        let '(p, x) := settle pending [] (fun st => r_name st n) in
        Some (p, XPi x vt vb, SkBind s kt kb)
      | _, _ => None
      end
    else None
  | LeanCompactMatcher.IOther r => cx_rec wf pending t s r
  end.

Lemma cx_rec_int_spec wf pending t s r :
  twf t ->
  cx_rec_int wf pending t s r = cx_rec wf pending t s (LeanCompactMatcher.irec_lexpr r).
Proof.
  intros w. destruct r; cbn [cx_rec_int cx_rec LeanCompactMatcher.irec_lexpr];
    rewrite ?(tbl_find_int_spec t _ w); reflexivity.
Qed.

Definition cx_step_int (c : cstate) (k : Uint63.int) (r : LeanCompactMatcher.irec) :
  option cstate :=
  if tbl_fresh (cs_tbl c) k then
    match cx_rec_int (cs_wf c) (cs_pending c) (cs_tbl c) (cs_next c) r with
    | Some (p, v, sk) =>
      Some {| cs_wf := cs_wf c; cs_pending := p; cs_tbl := tbl_set_int (cs_tbl c) k (v, sk);
              cs_next := Pos.succ (cs_next c) |}
    | None => None
    end
  else cx_step c (LeanCompactMatcher.n_of_int k) (LeanCompactMatcher.irec_lexpr r).

(** The integer step is the step on the corresponding [N] ids. *)
Lemma cx_step_int_spec c k r :
  twf (cs_tbl c) ->
  cx_step_int c k r = cx_step c (LeanCompactMatcher.n_of_int k) (LeanCompactMatcher.irec_lexpr r).
Proof.
  intros w. unfold cx_step_int, cx_step.
  destruct (tbl_fresh (cs_tbl c) k) eqn:e; [|reflexivity].
  rewrite (tbl_fresh_spec _ _ w e), (cx_rec_int_spec _ _ _ _ _ w).
  destruct (cx_rec _ _ _ _ _) as [[[p v] sk]|]; [|reflexivity].
  now rewrite (tbl_set_int_spec _ _ _ w).
Qed.

(** ** The invariant *)

(** The resolver state without its expressions. *)
Definition rs_strip (st : rstate) : rstate :=
  {| rs_names := rs_names st; rs_levels := rs_levels st; rs_exprs := ParseTable.empty _;
     rs_reserved := rs_reserved st; rs_decls := rs_decls st |}.

(** The compact pending state is the reference one without its expressions,
    which are the first components of the table; failures are equal. *)
Definition pending_rel (pending pc : pending_state) (t : tbl centry) : Prop :=
  match pending with
  | IOk (st, groups) =>
    pc = IOk (rs_strip st, groups) /\
    forall id, ParseTable.find (N.succ_pos id) (rs_exprs st) = option_map fst (tbl_find t id)
  | IReject m => pc = IReject m
  | IDecline m => pc = IDecline m
  end.

(** [ws], [pending] and [sk] are the three reference states. *)
Record cinv (ws : wf_state) (pending : pending_state) (sk : skstate) (c : cstate) : Prop := {
  ci_twf : twf (cs_tbl c);
  ci_names : ws_names (cs_wf c) = ws_names ws;
  ci_levels : ws_levels (cs_wf c) = ws_levels ws;
  ci_mem : forall id, id_mem id (ws_exprs ws) = present (tbl_find (cs_tbl c) id);
  ci_next : cs_next c = sk_next sk;
  ci_sk : forall id,
    ParseTable.find (N.succ_pos id) (sk_exprs sk) = option_map snd (tbl_find (cs_tbl c) id);
  ci_pending : pending_rel pending (cs_pending c) (cs_tbl c) }.

Lemma cinv_init : cinv wf_init (IOk (rs_init, [])) sk_init cs_init.
Proof.
  split; cbn [cs_init cs_tbl cs_wf cs_next cs_pending sk_init sk_next sk_exprs wf_init ws_exprs];
    try reflexivity.
  - apply twf_empty.
  - intros id. now rewrite tbl_find_empty.
  - intros id. now rewrite tbl_find_empty.
  - split; [reflexivity|]. intros id. now rewrite tbl_find_empty.
Qed.
Lemma cinv_start m : cinv wf_init (IOk (rs_start m, [])) sk_init (cs_start m).
Proof.
  unfold cs_start, rs_start. destruct (ExportMeta.meta_format m) as [fmt|]; [destruct (ExportMeta.format_version fmt) as [v|]; [destruct (String.eqb v "3.2.0")|]|]; try solve [apply cinv_init].
  all: split; cbn [cs_tbl cs_wf cs_next cs_pending sk_init sk_next sk_exprs wf_init ws_exprs]; try reflexivity; try apply twf_empty; try solve [intros id; now rewrite tbl_find_empty]; split; [reflexivity|intros id; now rewrite tbl_find_empty].
Qed.

(** ** Lookups *)

Lemma id_mem_add i n s : id_mem i (id_add n s) = N.eqb i n || id_mem i s.
Proof.
  unfold id_mem, id_add. apply Bool.eq_iff_eq_true.
  rewrite Bool.orb_true_iff, !PositiveSet.mem_spec, PositiveSet.add_spec, N.eqb_eq.
  split; (intros [h|h]; [left|right; exact h]).
  - apply (f_equal Npos) in h. rewrite !N.succ_pos_spec in h. lia.
  - now subst.
Qed.

Lemma succ_pos_neq i n : i <> n -> N.succ_pos i <> N.succ_pos n.
Proof. intros ne e. apply ne. apply N.succ_inj. rewrite <- !N.succ_pos_spec. now f_equal. Qed.

Section Lookups.
  Context (ws : wf_state) (pending : pending_state) (sk : skstate) (c : cstate).
  Context (inv : cinv ws pending sk c).

  Lemma find_some i v k :
    tbl_find (cs_tbl c) i = Some (v, k) ->
    expr_ok ws i = true /\ sk_find sk i = k /\
    forall st groups, pending = IOk (st, groups) -> r_expr st i = IOk v.
  Proof.
    intros e. split; [|split].
    - unfold expr_ok. now rewrite (ci_mem _ _ _ _ inv), e.
    - unfold sk_find. now rewrite (ci_sk _ _ _ _ inv), e.
    - intros st groups ->. destruct (ci_pending _ _ _ _ inv) as [_ h].
      unfold r_expr. now rewrite h, e.
  Qed.

  Lemma find_none i : tbl_find (cs_tbl c) i = None -> expr_ok ws i = false.
  Proof. intros e. unfold expr_ok. now rewrite (ci_mem _ _ _ _ inv), e. Qed.

  Lemma name_ok_inv n : name_ok (cs_wf c) n = name_ok ws n.
  Proof. unfold name_ok. now rewrite (ci_names _ _ _ _ inv). Qed.

  Lemma level_ok_inv l : level_ok (cs_wf c) l = level_ok ws l.
  Proof. unfold level_ok. now rewrite (ci_levels _ _ _ _ inv). Qed.

  (** What [settle] returns for a resolution that does not read the
      expressions. *)
  Lemma settle_spec {A} (d : A) (f : rstate -> ires A) :
    (forall st, f (rs_strip st) = f st) ->
    forall p x, settle (cs_pending c) d f = (p, x) ->
    match pending with
    | IOk (st, groups) =>
      match f st with
      | IOk y => p = cs_pending c /\ x = y
      | IReject m => p = IReject m
      | IDecline m => p = IDecline m
      end
    | IReject m => p = IReject m
    | IDecline m => p = IDecline m
    end.
  Proof.
    intros hf p x. pose proof (ci_pending _ _ _ _ inv) as h. unfold pending_rel in h.
    destruct pending as [[st groups]|m|m].
    - destruct h as [-> _]. cbn [settle]. rewrite hf.
      destruct (f st); intros [= <- <-]; auto.
    - rewrite h. now intros [= <- <-].
    - rewrite h. now intros [= <- <-].
  Qed.

  (** A pending state that the record leaves alone. *)
  Lemma keep_spec :
    match pending with
    | IOk _ => True
    | IReject m => cs_pending c = IReject m
    | IDecline m => cs_pending c = IDecline m
    end.
  Proof.
    pose proof (ci_pending _ _ _ _ inv) as h. unfold pending_rel in h.
    destruct pending as [[st groups]|m|m]; auto.
  Qed.
End Lookups.

(** ** The record *)

(** What [cx_rec] returns against the three reference functions. *)
Definition rec_rel (pending pc : pending_state) (sk : skstate) (r : lexpr_rec)
  (out : pending_state * xexpr * xsk) : Prop :=
  let '(p, v, k) := out in
  k = sk_expr_rec sk r /\
  match pending with
  | IOk (st, groups) =>
    match r_expr_rec st r with
    | IOk e => p = pc /\ v = e
    | IReject m => p = IReject m
    | IDecline m => p = IDecline m
    end
  | IReject m => p = IReject m
  | IDecline m => p = IDecline m
  end.

Lemma r_name_strip n st : r_name (rs_strip st) n = r_name st n.
Proof. reflexivity. Qed.

Lemma cx_rec_spec ws pending sk c r :
  cinv ws pending sk c ->
  match cx_rec (cs_wf c) (cs_pending c) (cs_tbl c) (cs_next c) r with
  | Some out => expr_rec_wf ws r = true /\ rec_rel pending (cs_pending c) sk r out
  | None => expr_rec_wf ws r = false
  end.
Proof.
  intros inv.
  pose proof (keep_spec _ _ _ _ inv) as keep.
  pose proof (ci_next _ _ _ _ inv) as nx.
  assert (leaf : forall r, (forall st, r_expr_rec (rs_strip st) r = r_expr_rec st r) ->
    expr_rec_wf (cs_wf c) r = expr_rec_wf ws r -> sk_expr_rec sk r = SkLeaf (sk_next sk) ->
    match (if expr_rec_wf (cs_wf c) r then
             let '(p, v) := settle (cs_pending c) (XBVar 0) (fun st => r_expr_rec st r) in
             Some (p, v, SkLeaf (cs_next c))
           else None) with
    | Some out => expr_rec_wf ws r = true /\ rec_rel pending (cs_pending c) sk r out
    | None => expr_rec_wf ws r = false
    end).
  { intros r0 hs hw hk. rewrite hw. destruct (expr_rec_wf ws r0); [|reflexivity].
    destruct (settle _ _ _) as [p v] eqn:es.
    split; [reflexivity|]. split; [now rewrite hk, nx|].
    exact (settle_spec _ _ _ _ inv _ _ hs _ _ es). }
  Ltac look inv i hv :=
    let e := fresh "e" in
    destruct (tbl_find _ i) as [[? ?]|] eqn:e;
    [ destruct (find_some _ _ _ _ inv _ _ _ e) as (? & ? & hv)
    | pose proof (find_none _ _ _ _ inv _ e) ].
  Ltac named inv es :=
    match goal with
    | |- context [settle ?pc ?d ?f] =>
      destruct (settle pc d f) as [? ?] eqn:es;
      apply (settle_spec _ _ _ _ inv d f (fun st => eq_refl)) in es
    end.
  destruct r as [n|l|n us|f a|n ty body bi|n ty body bi|n ty val body nd|tn idx e|s|s|m e];
    cbn [cx_rec].
  - apply (leaf (LEBVar n)); reflexivity.
  - apply (leaf (LESort l)); [reflexivity| |reflexivity].
    cbn [expr_rec_wf]. apply (level_ok_inv _ _ _ _ inv).
  - apply (leaf (LEConst n us)); [reflexivity| |reflexivity].
    cbn [expr_rec_wf]. rewrite (name_ok_inv _ _ _ _ inv). f_equal.
    apply forallb_ext. intros l. apply (level_ok_inv _ _ _ _ inv).
  - look inv f hf; try look inv a ha; cbn [expr_rec_wf andb];
      repeat match goal with h : expr_ok _ _ = _ |- _ => rewrite h end;
      try reflexivity; try (now rewrite andb_false_r).
    split; [reflexivity|]. cbn [rec_rel sk_expr_rec r_expr_rec]. subst. rewrite nx.
    split; [reflexivity|].
    destruct pending as [[st groups]|msg|msg]; try exact keep.
    rewrite (hf _ _ eq_refl), (ha _ _ eq_refl). cbn. auto.
  - rewrite (name_ok_inv _ _ _ _ inv). cbn [expr_rec_wf].
    destruct (name_ok ws n); [|reflexivity].
    look inv ty hty; try look inv body hbody; cbn [andb];
      repeat match goal with h : expr_ok _ _ = _ |- _ => rewrite h end;
      try reflexivity.
    named inv es. split; [reflexivity|]. cbn [rec_rel sk_expr_rec r_expr_rec]. subst. rewrite nx.
    split; [reflexivity|].
    destruct pending as [[st groups]|msg|msg]; try exact es.
    rewrite (hty _ _ eq_refl), (hbody _ _ eq_refl). destruct (r_name st n); cbn; intuition congruence.
  - rewrite (name_ok_inv _ _ _ _ inv). cbn [expr_rec_wf].
    destruct (name_ok ws n); [|reflexivity].
    look inv ty hty; try look inv body hbody; cbn [andb];
      repeat match goal with h : expr_ok _ _ = _ |- _ => rewrite h end;
      try reflexivity.
    named inv es. split; [reflexivity|]. cbn [rec_rel sk_expr_rec r_expr_rec]. subst. rewrite nx.
    split; [reflexivity|].
    destruct pending as [[st groups]|msg|msg]; try exact es.
    rewrite (hty _ _ eq_refl), (hbody _ _ eq_refl). destruct (r_name st n); cbn; intuition congruence.
  - rewrite (name_ok_inv _ _ _ _ inv). cbn [expr_rec_wf].
    destruct (name_ok ws n); [|reflexivity].
    look inv ty hty; try look inv val hval; try look inv body hbody; cbn [andb];
      repeat match goal with h : expr_ok _ _ = _ |- _ => rewrite h end;
      try reflexivity.
    named inv es. split; [reflexivity|]. cbn [rec_rel sk_expr_rec r_expr_rec]. subst. rewrite nx.
    split; [reflexivity|].
    destruct pending as [[st groups]|msg|msg]; try exact es.
    rewrite (hty _ _ eq_refl), (hval _ _ eq_refl), (hbody _ _ eq_refl).
    destruct (r_name st n); cbn; intuition congruence.
  - rewrite (name_ok_inv _ _ _ _ inv). cbn [expr_rec_wf].
    destruct (name_ok ws tn); [|reflexivity].
    look inv e he; cbn [andb];
      repeat match goal with h : expr_ok _ _ = _ |- _ => rewrite h end;
      try reflexivity.
    named inv es. split; [reflexivity|]. cbn [rec_rel sk_expr_rec r_expr_rec]. subst. rewrite nx.
    split; [reflexivity|].
    destruct pending as [[st groups]|msg|msg]; try exact es.
    rewrite (he _ _ eq_refl). destruct (r_name st tn); cbn; intuition congruence.
  - apply (leaf (LENat s)); reflexivity.
  - apply (leaf (LEStr s)); reflexivity.
  - look inv e he; cbn [expr_rec_wf]; [|assumption].
    split; [assumption|]. cbn [rec_rel sk_expr_rec r_expr_rec]. subst.
    split; [reflexivity|].
    destruct pending as [[st groups]|msg|msg]; try exact keep.
    rewrite (he _ _ eq_refl). auto.
Qed.

(** ** The simulation *)

(** [cx_step] refuses the lines [line_wf] refuses; on the others it yields
    the state related to the reference states after the line: the ids of
    [line_wf], the resolution of [resolve_next] and the skeletons of
    [sk_line]. *)
Theorem cx_step_sim ws pending sk c id r :
  cinv ws pending sk c ->
  match line_wf ws (LExpr id r) with
  | None => cx_step c id r = None
  | Some ws' =>
    exists c', cx_step c id r = Some c' /\
      cinv ws' (resolve_next pending (LExpr id r)) (sk_line (LExpr id r) sk) c'
  end.
Proof.
  intros inv. unfold cx_step. cbn [line_wf].
  rewrite (ci_mem _ _ _ _ inv).
  destruct (tbl_find (cs_tbl c) id) as [x|] eqn:absent; [reflexivity|]. cbn [present negb andb].
  pose proof (cx_rec_spec ws pending sk c r inv) as h.
  destruct (cx_rec _ _ _ _ r) as [[[p v] k]|]; [|now rewrite h].
  destruct h as [-> [hk hp]]. eexists. split; [reflexivity|].
  pose proof (ci_twf _ _ _ _ inv) as w.
  split; cbn [cs_tbl cs_wf cs_next cs_pending ws_names ws_levels ws_exprs sk_line sk_next sk_exprs].
  - now apply tbl_set_wf.
  - apply (ci_names _ _ _ _ inv).
  - apply (ci_levels _ _ _ _ inv).
  - intros j. rewrite id_mem_add, (tbl_find_set _ _ _ _ w absent), (ci_mem _ _ _ _ inv).
    destruct (N.eqb j id); reflexivity.
  - now rewrite (ci_next _ _ _ _ inv).
  - intros j. rewrite (tbl_find_set _ _ _ _ w absent).
    destruct (N.eqb_spec j id) as [->|ne].
    + rewrite ParseTable.gss. cbn. now rewrite hk.
    + rewrite ParseTable.gso by now apply succ_pos_neq. apply (ci_sk _ _ _ _ inv).
  - pose proof (ci_pending _ _ _ _ inv) as hr. unfold pending_rel in hr |- *.
    destruct pending as [[st groups]|msg|msg]; cbn [resolve_next]; [|now subst|now subst].
    cbn [r_line]. destruct (r_expr_rec st r) as [e|msg|msg]; cbn; [|exact hp|exact hp].
    destruct hp as [-> ->]. destruct hr as [hpc hx]. split; [exact hpc|].
    intros j. rewrite (tbl_find_set _ _ _ _ w absent).
    destruct (N.eqb_spec j id) as [->|ne].
    + now rewrite ParseTable.gss.
    + rewrite ParseTable.gso by now apply succ_pos_neq. apply hx.
Qed.

(** The same against one iteration of [compact_items] on an expression
    line: the states after the line are those of [sk_step]. *)
Corollary cx_step_items ws pending sk sks c id r :
  cinv ws pending sk c ->
  let l := LExpr id r in
  let pending' := resolve_next pending l in
  match line_wf ws l with
  | None => cx_step c id r = None
  | Some ws' =>
    exists c', cx_step c id r = Some c' /\
      cinv ws' pending' (fst (sk_step pending' l sk sks)) c' /\
      snd (sk_step pending' l sk sks) = sks
  end.
Proof.
  intros inv l pending'. pose proof (cx_step_sim ws pending sk c id r inv) as h.
  fold l in h. destruct (line_wf ws l) as [ws'|]; [|exact h].
  destruct h as [c' [e i]]. exists c'. subst l. cbn [sk_step fst snd]. now split.
Qed.

(** What the table of a related state holds: the lookups that the
    declaration lines make. *)
Lemma cinv_find ws pending sk c id :
  cinv ws pending sk c ->
  expr_ok ws id = present (tbl_find (cs_tbl c) id) /\
  sk_find sk id = match tbl_find (cs_tbl c) id with Some (_, k) => k | None => SkNone end /\
  forall st groups, pending = IOk (st, groups) ->
    ParseTable.find (N.succ_pos id) (rs_exprs st) = option_map fst (tbl_find (cs_tbl c) id).
Proof.
  intros inv. split; [|split].
  - apply (ci_mem _ _ _ _ inv).
  - unfold sk_find. rewrite (ci_sk _ _ _ _ inv). now destruct (tbl_find (cs_tbl c) id) as [[v k]|].
  - intros st groups ->. apply (ci_pending _ _ _ _ inv).
Qed.
