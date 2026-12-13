(* Distributed under the terms of the MIT license. *)
(** The whole-file compact Lean reader.

    [compact_parse] reads a file line by line.  A line is offered to the
    matcher of the common expression records
    ([LeanCompactMatcher.match_expr_line]) and, when the matcher declines,
    to the general decoder ([LeanCompactMatcher.reference_line]).  An
    expression line is one [LeanCompactExpr.cx_step] on the array table; a
    name or level line is [LeanAst.line_wf] and [LeanStream.resolve_next];
    a declaration line reads its roots from the array table into small
    tables and runs [LeanAst.decl_wf], [LeanStream.resolve_next] and
    [LeanTranslate.sk_decl] on those ([cd_step]).

    [compact_parse_reference]: [compact_parse] is
    [LeanCompactReference.compact_reference], on every input. *)
From Stdlib Require Import List NArith Bool Lia MSetPositive.
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Export Require Import ExportJson ExportMeta LeanAst LeanFormat LeanQuotient LeanTranslate
  LeanMutualTranslate LeanImport ImportUnified LeanStream LeanCompactTable LeanCompactReference
  LeanCompactMatcher LeanCompactExpr LeanCompactDecl.
Import ListNotations.
Local Open Scope ires_scope.
Set Default Goal Selector "!".

(** ** The roots of a declaration *)

(** The roots read so far: their ids, their values and their skeletons. *)
Definition roots_acc : Type := PositiveSet.t * ParseTable.t xexpr * ParseTable.t xsk.

(** [None] when a root is not in the table. *)
Fixpoint read_roots (t : tbl centry) (roots : list N) (acc : roots_acc) : option roots_acc :=
  match roots with
  | [] => Some acc
  | i :: roots =>
    match tbl_find t i with
    | None => None
    | Some (v, k) =>
      let '(seen, vs, ks) := acc in
      read_roots t roots
        (id_add i seen, ParseTable.add (N.succ_pos i) v vs, ParseTable.add (N.succ_pos i) k ks)
    end
  end.

(** The small tables hold what the array table holds at [i]. *)
Definition root_ok (t : tbl centry) (seen : PositiveSet.t) (vs : ParseTable.t xexpr)
  (ks : ParseTable.t xsk) (i : N) : Prop :=
  id_mem i seen = true /\ present (tbl_find t i) = true /\
  ParseTable.find (N.succ_pos i) vs = option_map fst (tbl_find t i) /\
  ParseTable.find (N.succ_pos i) ks = option_map snd (tbl_find t i).

Lemma read_roots_some t roots seen vs ks seen' vs' ks' :
  read_roots t roots (seen, vs, ks) = Some (seen', vs', ks') ->
  (forall i, root_ok t seen vs ks i -> root_ok t seen' vs' ks' i) /\
  (forall i, In i roots -> root_ok t seen' vs' ks' i).
Proof.
  induction roots as [|j roots ih] in seen, vs, ks |- *; cbn [read_roots].
  - intros [= <- <- <-]. split; [auto|intros i []].
  - destruct (tbl_find t j) as [[v k]|] eqn:e; [|discriminate].
    intros h. apply ih in h. destruct h as [keep new].
    assert (step : forall i, i = j \/ root_ok t seen vs ks i ->
      root_ok t (id_add j seen) (ParseTable.add (N.succ_pos j) v vs) (ParseTable.add (N.succ_pos j) k ks) i).
    { intros i hi. unfold root_ok. rewrite id_mem_add.
      destruct (N.eqb_spec i j) as [->|ne].
      - rewrite !ParseTable.gss, e. cbn. auto.
      - destruct hi as [hi|hi]; [contradiction|].
        rewrite !ParseTable.gso by now apply succ_pos_neq. exact hi. }
    split.
    + intros i hi. apply keep, step. now right.
    + intros i [hi|hi]; [apply keep, step; now left|now apply new].
Qed.

Lemma read_roots_none t roots acc :
  read_roots t roots acc = None -> exists i, In i roots /\ tbl_find t i = None.
Proof.
  induction roots as [|j roots ih] in acc |- *; cbn [read_roots]; [discriminate|].
  destruct (tbl_find t j) as [[v k]|] eqn:e.
  - destruct acc as [[seen vs] ks]. intros h. apply ih in h. destruct h as (i & hi & hn).
    exists i. split; [now right|exact hn].
  - intros _. exists j. split; [now left|exact e].
Qed.

(** ** Declaration lines *)

Definition wf_with (wf : wf_state) (seen : PositiveSet.t) : wf_state :=
  {| ws_names := ws_names wf; ws_levels := ws_levels wf; ws_exprs := seen |}.

Definition cs_with_pending (c : cstate) (p : pending_state) : cstate :=
  {| cs_wf := cs_wf c; cs_pending := p; cs_tbl := cs_tbl c; cs_next := cs_next c |}.

(** The resolution of a declaration on the values [vs] of its roots, and
    the skeleton table after it on the skeletons [ks] of its roots. *)
Definition cd_resolve (c : cstate) (d : ldecl) (vs : ParseTable.t xexpr) (ks : ParseTable.t xsk)
  (sks : sktable) : pending_state * sktable :=
  match cs_pending c with
  | IOk (st, groups) =>
    match resolve_next (IOk (set_exprs vs st, groups)) (LDecl d) with
    | IOk (st', groups') =>
      (IOk (rs_strip st', groups'),
       match rs_decls st', sk_decl {| sk_next := cs_next c; sk_exprs := ks |} d with
       | XDConst x :: _, Some k => KernameMap.add (name_key (xc_name x)) k sks
       | _, _ => sks
       end)
    | IReject m => (IReject m, sks)
    | IDecline m => (IDecline m, sks)
    end
  | failed => (failed, sks)
  end.

(** One declaration line: [None] is a reference error. *)
Definition cd_step (c : cstate) (d : ldecl) (sks : sktable) : option (cstate * sktable) :=
  match read_roots (cs_tbl c) (decl_roots d)
          (PositiveSet.empty, ParseTable.empty _, ParseTable.empty _) with
  | None => None
  | Some (seen, vs, ks) =>
    if decl_wf (wf_with (cs_wf c) seen) d then
      let '(p, sks) := cd_resolve c d vs ks sks in
      Some (cs_with_pending c p, sks)
    else None
  end.

Lemma cd_resolve_spec ws pending sk sks c d seen vs ks :
  cinv ws pending sk c ->
  (forall i, In i (decl_roots d) -> root_ok (cs_tbl c) seen vs ks i) ->
  let pending' := resolve_next pending (LDecl d) in
  snd (cd_resolve c d vs ks sks) = sk_record pending' d sk sks /\
  pending_rel pending' (fst (cd_resolve c d vs ks sks)) (cs_tbl c).
Proof.
  intros inv hroots pending'. subst pending'.
  pose proof (ci_pending _ _ _ _ inv) as hr. unfold pending_rel in hr. unfold cd_resolve.
  destruct pending as [[st groups]|m|m].
  - destruct hr as [hpc hx]. rewrite hpc.
    change (set_exprs vs (rs_strip st)) with (set_exprs vs st).
    rewrite resolve_next_decl_frame.
    2:{ intros i hi. destruct (hroots i hi) as (_ & _ & hv & _). now rewrite hv, hx. }
    destruct (resolve_next (IOk (st, groups)) (LDecl d)) as [[st' groups']|m|m] eqn:en;
      cbn [ifmap set1 fst snd]; [|split; reflexivity..].
    split.
    + unfold sk_record. cbn [set_exprs rs_decls].
      rewrite (sk_decl_frame {| sk_next := cs_next c; sk_exprs := ks |} sk d); [reflexivity|].
      intros i hi. unfold sk_find. cbn [sk_exprs].
      destruct (hroots i hi) as (_ & _ & _ & hk). now rewrite hk, (ci_sk _ _ _ _ inv).
    + unfold pending_rel. split; [reflexivity|].
      intros id. rewrite (resolve_next_decl_exprs _ _ _ _ _ en). apply hx.
  - rewrite hr. split; reflexivity.
  - rewrite hr. split; reflexivity.
Qed.

(** [cd_step] against one iteration of [compact_items] on a declaration
    line. *)
Theorem cd_step_sim ws pending sk sks c d :
  cinv ws pending sk c ->
  let l := LDecl d in
  let pending' := resolve_next pending l in
  match line_wf ws l with
  | None => cd_step c d sks = None
  | Some ws' =>
    exists c', cd_step c d sks = Some (c', snd (sk_step pending' l sk sks)) /\
      cinv ws' pending' (fst (sk_step pending' l sk sks)) c'
  end.
Proof.
  intros inv l pending'. subst l. cbn [line_wf sk_step fst snd]. unfold cd_step.
  destruct (read_roots _ _ _) as [[[seen vs] ks]|] eqn:er.
  2:{ apply read_roots_none in er. destruct er as (i & hi & hn).
      destruct (decl_wf ws d) eqn:ew; [|reflexivity].
      pose proof (decl_wf_roots ws d i ew hi) as ok.
      rewrite (find_none _ _ _ _ inv _ hn) in ok. discriminate. }
  apply read_roots_some in er. destruct er as [_ hroots].
  assert (hw : decl_wf (wf_with (cs_wf c) seen) d = decl_wf ws d).
  { apply decl_wf_frame. split; [exact (ci_names _ _ _ _ inv)|split; [exact (ci_levels _ _ _ _ inv)|]].
    intros i hi. destruct (hroots i hi) as (hs & hp & _). unfold expr_ok. cbn [wf_with ws_exprs].
    now rewrite hs, (ci_mem _ _ _ _ inv), hp. }
  rewrite hw. destruct (decl_wf ws d); [|reflexivity].
  destruct (cd_resolve_spec ws pending sk sks c d seen vs ks inv hroots) as [hk hp].
  destruct (cd_resolve c d vs ks sks) as [p sks']. cbn [fst snd] in hk, hp. subst sks'.
  eexists. split; [reflexivity|].
  destruct inv as [i1 i2 i3 i4 i5 i6 i7].
  split; cbn [cs_with_pending cs_tbl cs_wf cs_next cs_pending]; assumption.
Qed.

(** ** Name and level lines *)

Definition cn_step (c : cstate) (l : lline) : option cstate :=
  match line_wf (cs_wf c) l with
  | Some wf =>
    Some {| cs_wf := wf; cs_pending := resolve_next (cs_pending c) l; cs_tbl := cs_tbl c;
            cs_next := cs_next c |}
  | None => None
  end.

Definition name_or_level (l : lline) : Prop :=
  match l with LName _ _ | LLevel _ _ => True | _ => False end.

Lemma name_ok_names a b n : ws_names a = ws_names b -> name_ok a n = name_ok b n.
Proof. intros h. unfold name_ok. now rewrite h. Qed.

Lemma level_ok_levels a b n : ws_levels a = ws_levels b -> level_ok a n = level_ok b n.
Proof. intros h. unfold level_ok. now rewrite h. Qed.

Lemma name_rec_wf_names a b r : ws_names a = ws_names b -> name_rec_wf a r = name_rec_wf b r.
Proof. intros h. destruct r; cbn [name_rec_wf]; apply (name_ok_names _ _ _ h). Qed.

Lemma level_rec_wf_names a b r :
  ws_names a = ws_names b -> ws_levels a = ws_levels b -> level_rec_wf a r = level_rec_wf b r.
Proof.
  intros hn hl. destruct r; cbn [level_rec_wf];
    rewrite ?(level_ok_levels a b) by exact hl; rewrite ?(name_ok_names a b) by exact hn; reflexivity.
Qed.

Lemma resolve_next_strip pending pc t l :
  name_or_level l -> pending_rel pending pc t ->
  pending_rel (resolve_next pending l) (resolve_next pc l) t.
Proof.
  intros hl. destruct pending as [[st groups]|m|m]; cbn [pending_rel];
    [intros [-> hx]|intros ->; reflexivity..].
  destruct l as [id r|id r|id r|d]; try contradiction; cbn [resolve_next r_line].
  - change (r_name_rec (rs_strip st) r) with (r_name_rec st r).
    destruct (r_name_rec st r); cbn [ibind pending_rel]; [split; [reflexivity|exact hx]|reflexivity..].
  - change (r_level_rec (rs_strip st) r) with (r_level_rec st r).
    destruct (r_level_rec st r); cbn [ibind pending_rel]; [split; [reflexivity|exact hx]|reflexivity..].
Qed.

Theorem cn_step_sim ws pending sk c l :
  cinv ws pending sk c -> name_or_level l ->
  match line_wf ws l with
  | None => cn_step c l = None
  | Some ws' => exists c', cn_step c l = Some c' /\ cinv ws' (resolve_next pending l) sk c'
  end.
Proof.
  intros inv hl. pose proof (resolve_next_strip _ _ _ l hl (ci_pending _ _ _ _ inv)) as hp.
  destruct inv as [i1 i2 i3 i4 i5 i6 i7]. unfold cn_step.
  destruct l as [id r|id r|id r|d]; try contradiction; cbn [line_wf].
  - rewrite i2, (name_rec_wf_names _ ws r i2).
    destruct (_ && _); [|reflexivity]. eexists. split; [reflexivity|].
    split; cbn [cs_tbl cs_wf cs_next cs_pending ws_names ws_levels ws_exprs]; auto.
  - rewrite i3, (level_rec_wf_names _ ws r i2 i3).
    destruct (_ && _); [|reflexivity]. eexists. split; [reflexivity|].
    split; cbn [cs_tbl cs_wf cs_next cs_pending ws_names ws_levels ws_exprs]; auto.
Qed.

(** ** One line *)

Definition c_line (c : cstate) (l : lline) (sks : sktable) : option (cstate * sktable) :=
  match l with
  | LExpr id r => match cx_step c id r with Some c => Some (c, sks) | None => None end
  | LDecl d => cd_step c d sks
  | _ => match cn_step c l with Some c => Some (c, sks) | None => None end
  end.

(** [c_line] against one iteration of [compact_items]. *)
Theorem c_line_sim ws pending sk sks c l :
  cinv ws pending sk c ->
  match line_wf ws l with
  | None => c_line c l sks = None
  | Some ws' =>
    exists c', c_line c l sks = Some (c', snd (sk_step (resolve_next pending l) l sk sks)) /\
      cinv ws' (resolve_next pending l) (fst (sk_step (resolve_next pending l) l sk sks)) c'
  end.
Proof.
  intros inv. destruct l as [id r|id r|id r|d]; cbn [c_line].
  - pose proof (cn_step_sim ws pending sk c (LName id r) inv I) as h.
    destruct (line_wf ws (LName id r)); [|now rewrite h].
    destruct h as (c' & -> & hc). exists c'. split; [reflexivity|exact hc].
  - pose proof (cn_step_sim ws pending sk c (LLevel id r) inv I) as h.
    destruct (line_wf ws (LLevel id r)); [|now rewrite h].
    destruct h as (c' & -> & hc). exists c'. split; [reflexivity|exact hc].
  - pose proof (cx_step_items ws pending sk sks c id r inv) as h. cbv zeta in h.
    destruct (line_wf ws (LExpr id r)); [|now rewrite h].
    destruct h as (c' & -> & hc & hs). exists c'. split; [now rewrite hs|exact hc].
  - exact (cd_step_sim ws pending sk sks c d inv).
Qed.

(** ** The file *)

(** The matcher first, the general decoder when it declines. *)
Definition next_line (s : string) : option (lline * string) :=
  match match_expr_line s with
  | Some x => Some x
  | None => reference_line s
  end.

Lemma next_line_reference s : next_line s = reference_line s.
Proof.
  unfold next_line. destruct (match_expr_line s) as [[l rest]|] eqn:e; [|reflexivity].
  symmetry. now apply match_expr_line_reference.
Qed.

(** [LeanCompactReference.compact_result] with the linear reversal:
    [List.rev] is quadratic once extracted. *)
Definition cp_result (pending : pending_state) (sks : sktable) : ires compact_output :=
  match pending with
  | IOk (st, groups) => IOk (List.rev_append (rs_decls st) [], groups, sks)
  | IReject m => IReject m
  | IDecline m => IDecline m
  end.

Lemma cp_result_reference pending sks : cp_result pending sks = compact_result pending sks.
Proof.
  destruct pending as [[st groups]|m|m]; cbn [cp_result compact_result]; [|reflexivity..].
  now rewrite <- rev_alt.
Qed.

(** The loop of [compact_items] on the compact state.  The line is read
    from [skip_ws s] itself, not from a string rebuilt from its head and
    tail: the extracted reader then keeps working on a slice of the input.
    An expression line the matcher accepts goes to the table with its
    machine integer ids ([cx_step_int]); every other line is decoded by
    [reference_line] and handled by [c_line]. *)
Fixpoint cp_items (ticks s : string) (c : cstate) (sks : sktable) {struct ticks} :
  option (ires compact_output) :=
  let s := skip_ws s in
  match s with
  | String.EmptyString => Some (cp_result (resolve_tail (cs_pending c) []) sks)
  | String.String _ _ => match ticks with
    | String.EmptyString => None
    | String.String _ ticks => match match_expr_int s with
      | Some m => match cx_step_int c (il_id m) (il_rec m) with
        | Some c => cp_items ticks (il_rest m) c sks
        | None => None
        end
      | None => match reference_line s with
        | None => None
        | Some (l, rest) => match c_line c l sks with
          | None => None
          | Some (c, sks) => cp_items ticks rest c sks
          end
        end
      end
    end
  end.

(** One iteration of the loop is [next_line] then [c_line]. *)
Lemma cp_line_next (s : string) (c : cstate) (sks : sktable) (X : Type)
  (k : string -> cstate -> sktable -> option X) :
  twf (cs_tbl c) ->
  match match_expr_int s with
  | Some m => match cx_step_int c (il_id m) (il_rec m) with
    | Some c => k (il_rest m) c sks
    | None => None
    end
  | None => match reference_line s with
    | None => None
    | Some (l, rest) => match c_line c l sks with
      | None => None
      | Some (c, sks) => k rest c sks
      end
    end
  end =
  match next_line s with
  | None => None
  | Some (l, rest) => match c_line c l sks with
    | None => None
    | Some (c, sks) => k rest c sks
    end
  end.
Proof.
  intros w. unfold next_line. rewrite match_expr_int_line.
  destruct (match_expr_int s) as [m|]; cbn [of_iline iline_line]; [|reflexivity].
  cbn [c_line]. rewrite (cx_step_int_spec _ _ _ w).
  destruct (cx_step c _ _); reflexivity.
Qed.

Definition compact_parse (s : string) : option (ires compact_output) :=
  match parse_line s with
  | Some (j, rest) => match jdec_meta j with
    | Some m => if meta_wf m then cp_items rest rest (cs_start m) (KernameMap.empty _) else None
    | None => None end
  | None => None end.

Lemma compact_result_strip pending pc t sks :
  pending_rel pending pc t ->
  compact_result (resolve_tail pc []) sks = compact_result (resolve_tail pending []) sks.
Proof.
  destruct pending as [[st groups]|m|m]; cbn [pending_rel]; [intros [-> _]|intros ->..]; reflexivity.
Qed.

Lemma cp_items_sim ticks s ws pending sk sks c :
  cinv ws pending sk c ->
  cp_items ticks s c sks =
  option_map (fun x => compact_result (fst x) (snd x)) (compact_items ticks s ws pending sk sks).
Proof.
  induction ticks as [|b ticks ih] in s, ws, pending, sk, sks, c |- *; intros inv;
    cbn [cp_items compact_items]; cbv zeta; destruct (skip_ws s) as [|b' t];
    try (cbn [option_map fst snd]; f_equal; rewrite cp_result_reference; apply (compact_result_strip _ _ _ _ (ci_pending _ _ _ _ inv)));
    try reflexivity.
  rewrite (cp_line_next _ _ _ _ (fun rest c sks => cp_items ticks rest c sks) (ci_twf _ _ _ _ inv)).
  rewrite next_line_reference. unfold reference_line.
  destruct (parse_line (String.String b' t)) as [[j rest]|]; [|reflexivity].
  destruct (jdec_line j) as [l|]; [|reflexivity].
  pose proof (c_line_sim ws pending sk sks c l inv) as h.
  destruct (line_wf ws l) as [ws'|]; [|now rewrite h].
  destruct h as (c' & -> & hc). cbv zeta. revert hc.
  destruct (sk_step (resolve_next pending l) l sk sks) as [sk' sks']. cbn [fst snd].
  intros hc. apply ih, hc.
Qed.

(** The compact reader is the reference, on every input. *)
Theorem compact_parse_reference s : compact_parse s = compact_reference s.
Proof.
  unfold compact_parse, compact_reference.
  destruct (parse_line s) as [[j rest]|]; [|reflexivity].
  destruct (jdec_meta j) as [m|]; [|reflexivity].
  destruct (meta_wf m); [|reflexivity].
  rewrite (cp_items_sim rest rest _ _ _ _ _ (cinv_start m)).
  destruct (compact_items rest rest wf_init (IOk (rs_start m, [])) sk_init (KernameMap.empty _)) as [[p k]|];
    reflexivity.
Qed.
