(* Distributed under the terms of the MIT license. *)
(** Declaration lines of the compact Lean reader read the expressions only
    at their roots.

    The reference resolves, validates and gives skeletons to a declaration
    line against the full tables of the expression lines read so far.  The
    compact reader keeps the expressions in an array table and hands the
    reference functions small tables holding the roots of the declaration
    only ([decl_roots]).  The frame lemmas of this file justify that:
    [resolve_next_decl_frame] for the resolution ([LeanStream.resolve_next]),
    [decl_wf_frame] and [decl_wf_roots] for the well-formedness
    ([LeanAst.decl_wf]) and [sk_decl_frame] for the skeletons
    ([LeanTranslate.sk_decl]). *)
From Stdlib Require Import List NArith Bool Lia MSetPositive.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanMutualTranslate LeanStream.
Import ListNotations.
Local Open Scope ires_scope.
Set Default Goal Selector "!".

(** ** The resolution *)

(** A resolver reads the expression table only at the root ids of the
    declaration, and never writes it. *)
Definition set_exprs (e : ParseTable.t xexpr) (st : rstate) : rstate :=
  {| rs_names := rs_names st; rs_levels := rs_levels st; rs_exprs := e;
     rs_reserved := rs_reserved st; rs_decls := rs_decls st |}.

Definition set1 {A} (e : ParseTable.t xexpr) (p : rstate * A) : rstate * A := (set_exprs e (fst p), snd p).

Definition ifmap {A B} (f : A -> B) (m : ires A) : ires B :=
  match m with IOk a => IOk (f a) | IReject msg => IReject msg | IDecline msg => IDecline msg end.

(** [st] and the table [e] agree at the ids [roots]. *)
Definition agree (roots : list N) (st : rstate) (e : ParseTable.t xexpr) : Prop :=
  forall i, In i roots -> ParseTable.find (N.succ_pos i) (rs_exprs st) = ParseTable.find (N.succ_pos i) e.

Lemma agree_exprs roots st st' e : rs_exprs st' = rs_exprs st -> agree roots st e -> agree roots st' e.
Proof. intros h ha i hi. rewrite h. now apply ha. Qed.

Lemma agree_incl roots roots' st e : incl roots' roots -> agree roots st e -> agree roots' st e.
Proof. intros h ha i hi. apply ha, h, hi. Qed.

(** The roots, as [declaration_roots] of [pipeline/lean_compact.ml]. *)
Definition rec_roots (r : lrec_val) : list N := rv_type r :: map rr_rhs (rv_rules r).
Definition decl_roots (d : ldecl) : list N :=
  match d with
  | LAxiom a => [ax_type a]
  | LDef d => [def_type d; def_value d]
  | LThm t => [thm_type t; thm_value t]
  | LOpaque o => [op_type o; op_value o]
  | LQuot q => [q_type q]
  | LInductive types ctors recs => map iv_type types ++ map cv_type ctors ++ flat_map rec_roots recs
  end.

(** ** Leaves *)

Lemma r_expr_set st e i : agree [i] st e -> r_expr (set_exprs e st) i = r_expr st i.
Proof. intros h. unfold r_expr. cbn [set_exprs rs_exprs]. now rewrite (h i (or_introl eq_refl)). Qed.

Lemma reserve_set st e n : reserve (set_exprs e st) n = ifmap (set_exprs e) (reserve st n).
Proof. unfold reserve. cbn [set_exprs rs_reserved]. now match goal with |- context [if ?b then _ else _] => destruct b end. Qed.

Lemma reserve_exprs st n st' : reserve st n = IOk st' -> rs_exprs st' = rs_exprs st.
Proof. unfold reserve. match goal with |- context [if ?b then _ else _] => destruct b end; [discriminate|]. now intros [= <-]. Qed.

(** Scrutinees that do not read the expression table are convertible on the
    two sides. *)
Ltac same :=
  cbn [ibind ifmap];
  lazymatch goal with
  | |- ibind ?m _ = ifmap _ (ibind ?m' _) => change m with m'; destruct m' eqn:?; cbn [ibind ifmap]; try reflexivity
  | |- (if ?b then _ else _) = ifmap _ (if ?b' then _ else _) =>
    change b with b'; destruct b' eqn:?; cbn [ibind ifmap]; try reflexivity
  end.
Ltac res :=
  rewrite reserve_set;
  lazymatch goal with
  | |- ibind (ifmap _ ?m) _ = _ =>
    let h := fresh "hres" in destruct m eqn:h; cbn [ibind ifmap]; try reflexivity; apply reserve_exprs in h
  end.
Ltac expr ha :=
  rewrite r_expr_set by (eapply agree_exprs; [eassumption|]; eapply agree_incl; [|exact ha]; intros ? [<-|[]]; cbn; tauto);
  lazymatch goal with
  | |- ibind ?m _ = _ => destruct m eqn:?; cbn [ibind ifmap]; try reflexivity
  end.

(** Inversion of a successful run: one hypothesis per step. *)
Ltac inv_ok :=
  repeat (cbn [ibind];
    lazymatch goal with
    | |- ibind ?m _ = IOk _ -> _ => let h := fresh "h" in destruct m eqn:h; [|discriminate..]
    | |- (if ?b then _ else _) = IOk _ -> _ => destruct b; try discriminate
    | |- (let '(_, _) := ?p in _) = IOk _ -> _ => destruct p
    end).

(** ** Constants *)

Lemma r_constant_frame st e unsafe name params ty value theorem irreducible opaque hints :
  agree (ty :: match value with Some v => [v] | None => [] end) st e ->
  r_constant (set_exprs e st) unsafe name params ty value theorem irreducible opaque hints =
  ifmap (set_exprs e) (r_constant st unsafe name params ty value theorem irreducible opaque hints).
Proof.
  intros ha. unfold r_constant. same. same. res.
  destruct value as [v|]; cbn [ibind].
  - expr ha. expr ha. same.
  - expr ha. same.
Qed.

Lemma r_constant_exprs st unsafe name params ty value theorem irreducible opaque hints st' :
  r_constant st unsafe name params ty value theorem irreducible opaque hints = IOk st' ->
  rs_exprs st' = rs_exprs st.
Proof.
  unfold r_constant. inv_ok. intros [= <-]. cbn [push_decl rs_exprs]. eauto using reserve_exprs.
Qed.

(** The two-state form: two states that agree on everything [r_constant]
    reads give the same result, up to the expression table that each keeps. *)
Definition same_but_exprs (st1 st2 : rstate) : Prop :=
  rs_names st1 = rs_names st2 /\ rs_levels st1 = rs_levels st2 /\
  rs_reserved st1 = rs_reserved st2 /\ rs_decls st1 = rs_decls st2.

Lemma same_but_exprs_set st1 st2 : same_but_exprs st1 st2 -> st2 = set_exprs (rs_exprs st2) st1.
Proof. destruct st1, st2. unfold same_but_exprs, set_exprs. cbn. intros (-> & -> & -> & ->). reflexivity. Qed.

Theorem r_constant_frame2 st1 st2 unsafe name params ty value theorem irreducible opaque hints :
  same_but_exprs st1 st2 ->
  (forall i, In i (ty :: match value with Some v => [v] | None => [] end) ->
     r_expr st1 i = r_expr st2 i) ->
  match r_constant st1 unsafe name params ty value theorem irreducible opaque hints,
        r_constant st2 unsafe name params ty value theorem irreducible opaque hints with
  | IOk st1', IOk st2' =>
    same_but_exprs st1' st2' /\ rs_exprs st1' = rs_exprs st1 /\ rs_exprs st2' = rs_exprs st2
  | IReject m1, IReject m2 | IDecline m1, IDecline m2 => m1 = m2
  | _, _ => False
  end.
Proof.
  intros hs hr. rewrite (same_but_exprs_set _ _ hs).
  rewrite r_constant_frame.
  - destruct r_constant as [st1'|m|m] eqn:h; cbn [ifmap]; try reflexivity.
    apply r_constant_exprs in h. cbn [set_exprs rs_exprs]. repeat split. exact h.
  - intros i hi. specialize (hr i hi). rewrite (same_but_exprs_set _ _ hs) in hr at 1.
    unfold r_expr in hr. cbn [set_exprs rs_exprs] in hr.
    destruct (ParseTable.find _ (rs_exprs st1)), (ParseTable.find _ (rs_exprs st2)); congruence.
Qed.

(** ** The remaining declaration kinds *)

Ltac solve_agree ha :=
  let j := fresh "j" in let hj := fresh "hj" in
  intros j hj; repeat match goal with H : rs_exprs _ = _ |- _ => rewrite H; clear H end;
  apply ha; unfold rec_roots in hj |- *; 
  repeat first [ progress cbn [flat_map map app In] in hj |- * | rewrite in_app_iff | rewrite in_app_iff in hj ];
  tauto.
Ltac expr' ha :=
  rewrite r_expr_set by (solve_agree ha);
  lazymatch goal with
  | |- ibind ?m _ = _ => destruct m eqn:?; cbn [ibind ifmap]; try reflexivity
  end.

Lemma r_quot_frame st e q :
  agree [q_type q] st e -> r_quot (set_exprs e st) q = ifmap (set_exprs e) (r_quot st q).
Proof.
  intros ha. unfold r_quot. destruct (quot_shape (q_kind q)) as [suffix arity].
  same. same. same. same. res. expr' ha.
Qed.

Lemma r_ctor_frame iname i st acc e c idx :
  agree [cv_type c] st e ->
  r_ctor iname i (set_exprs e st, acc) c idx = ifmap (set1 e) (r_ctor iname i (st, acc) c idx).
Proof. intros ha. unfold r_ctor. same. same. same. same. res. expr' ha. Qed.

Lemma r_ctor_exprs iname i p c idx p' :
  r_ctor iname i p c idx = IOk p' -> rs_exprs (fst p') = rs_exprs (fst p).
Proof.
  unfold r_ctor. destruct p as [st acc]. inv_ok. intros [= <-]. cbn [fst]. eauto using reserve_exprs.
Qed.

Lemma r_ctors_frame iname i st acc e cs idx :
  agree (map cv_type cs) st e ->
  r_ctors iname i (set_exprs e st, acc) cs idx = ifmap (set1 e) (r_ctors iname i (st, acc) cs idx).
Proof.
  induction cs as [|c cs ih] in st, acc, idx |- *; intros ha; [reflexivity|]. cbn [r_ctors].
  rewrite r_ctor_frame by (solve_agree ha).
  destruct (r_ctor iname i (st, acc) c idx) as [[st' acc']|m|m] eqn:h; cbn [ibind ifmap set1 fst snd]; try reflexivity.
  apply r_ctor_exprs in h. cbn [fst] in h. apply ih. solve_agree ha.
Qed.

Lemma r_ctors_exprs iname i p cs idx p' :
  r_ctors iname i p cs idx = IOk p' -> rs_exprs (fst p') = rs_exprs (fst p).
Proof.
  induction cs as [|c cs ih] in p, idx |- *; cbn [r_ctors]; [now intros [= <-]|].
  destruct (r_ctor iname i p c idx) eqn:h; [|discriminate..]. cbn [ibind].
  intros h'. apply ih in h'. apply r_ctor_exprs in h. congruence.
Qed.

Lemma imap_ext {A B} (f g : A -> ires B) l : (forall x, In x l -> f x = g x) -> imap f l = imap g l.
Proof.
  induction l as [|x l ih]; intros h; [reflexivity|]. cbn [imap].
  rewrite (h x (or_introl eq_refl)), ih; [reflexivity|]. intros y hy. apply h. now right.
Qed.

Lemma r_rule_frame st e r : agree [rr_rhs r] st e -> r_rule (set_exprs e st) r = r_rule st r.
Proof. intros ha. unfold r_rule. change (r_name (set_exprs e st)) with (r_name st). now rewrite r_expr_set. Qed.

Lemma r_rules_frame st e rs :
  agree (map rr_rhs rs) st e -> imap (r_rule (set_exprs e st)) rs = imap (r_rule st) rs.
Proof.
  intros ha. apply imap_ext. intros r hr. apply r_rule_frame.
  intros j [<-|[]]. apply ha. now apply in_map.
Qed.

Ltac rules ha :=
  rewrite r_rules_frame by (solve_agree ha);
  lazymatch goal with
  | |- ibind ?m _ = _ => destruct m eqn:?; cbn [ibind ifmap]; try reflexivity
  end.

Lemma r_rec_frame iname st acc e r :
  agree (rec_roots r) st e ->
  r_rec iname (set_exprs e st, acc) r = ifmap (set1 e) (r_rec iname (st, acc) r).
Proof. intros ha. unfold rec_roots in ha. unfold r_rec. same. same. same. res. rules ha. expr' ha. same. Qed.

Lemma r_rec_exprs iname p r p' : r_rec iname p r = IOk p' -> rs_exprs (fst p') = rs_exprs (fst p).
Proof. unfold r_rec. destruct p as [st acc]. inv_ok. intros [= <-]. cbn [fst]. eauto using reserve_exprs. Qed.

Lemma r_nested_rec_frame st acc e r :
  agree (rec_roots r) st e ->
  r_nested_rec (set_exprs e st, acc) r = ifmap (set1 e) (r_nested_rec (st, acc) r).
Proof. intros ha. unfold rec_roots in ha. unfold r_nested_rec. same. same. res. rules ha. expr' ha. same. Qed.

Lemma r_nested_rec_exprs p r p' : r_nested_rec p r = IOk p' -> rs_exprs (fst p') = rs_exprs (fst p).
Proof. unfold r_nested_rec. destruct p as [st acc]. inv_ok. intros [= <-]. cbn [fst]. eauto using reserve_exprs. Qed.

Lemma r_recs_frame iname st acc e rs :
  agree (flat_map rec_roots rs) st e ->
  r_recs iname (set_exprs e st, acc) rs = ifmap (set1 e) (r_recs iname (st, acc) rs).
Proof.
  induction rs as [|r rs ih] in st, acc |- *; intros ha; [reflexivity|]. cbn [r_recs].
  cbn [flat_map] in ha. rewrite r_rec_frame by (solve_agree ha).
  destruct (r_rec iname (st, acc) r) as [[st' acc']|m|m] eqn:h; cbn [ibind ifmap set1 fst snd]; try reflexivity.
  apply r_rec_exprs in h. cbn [fst] in h. apply ih. solve_agree ha.
Qed.

Lemma r_recs_exprs iname p rs p' : r_recs iname p rs = IOk p' -> rs_exprs (fst p') = rs_exprs (fst p).
Proof.
  induction rs as [|r rs ih] in p |- *; cbn [r_recs]; [now intros [= <-]|].
  destruct (r_rec iname p r) eqn:h; [|discriminate..]. cbn [ibind].
  intros h'. apply ih in h'. apply r_rec_exprs in h. congruence.
Qed.

Lemma r_nested_recs_frame st acc e rs :
  agree (flat_map rec_roots rs) st e ->
  r_nested_recs (set_exprs e st, acc) rs = ifmap (set1 e) (r_nested_recs (st, acc) rs).
Proof.
  induction rs as [|r rs ih] in st, acc |- *; intros ha; [reflexivity|]. cbn [r_nested_recs].
  cbn [flat_map] in ha. rewrite r_nested_rec_frame by (solve_agree ha).
  destruct (r_nested_rec (st, acc) r) as [[st' acc']|m|m] eqn:h; cbn [ibind ifmap set1 fst snd]; try reflexivity.
  apply r_nested_rec_exprs in h. cbn [fst] in h. apply ih. solve_agree ha.
Qed.

Lemma r_nested_recs_exprs p rs p' : r_nested_recs p rs = IOk p' -> rs_exprs (fst p') = rs_exprs (fst p).
Proof.
  induction rs as [|r rs ih] in p |- *; cbn [r_nested_recs]; [now intros [= <-]|].
  destruct (r_nested_rec p r) eqn:h; [|discriminate..]. cbn [ibind].
  intros h'. apply ih in h'. apply r_nested_rec_exprs in h. congruence.
Qed.

(** A sub-run on a pair: rewrite by its frame lemma, split the result, and
    keep the fact that it left the expression table alone. *)
Ltac sub frame exprs ha :=
  rewrite frame by (solve_agree ha);
  lazymatch goal with
  | |- ibind (ifmap _ ?m) _ = _ =>
    let h := fresh "hsub" in
    destruct m as [[? ?]| |] eqn:h; cbn [ibind ifmap set1 fst snd]; try reflexivity;
    apply exprs in h; cbn [fst] in h
  end.

Lemma r_nested_inductive_frame st e i ctors recs :
  agree (iv_type i :: map cv_type ctors ++ flat_map rec_roots recs) st e ->
  r_nested_inductive (set_exprs e st) i ctors recs = ifmap (set_exprs e) (r_nested_inductive st i ctors recs).
Proof.
  intros ha. unfold r_nested_inductive. same. same. res.
  sub r_ctors_frame r_ctors_exprs ha. sub r_nested_recs_frame r_nested_recs_exprs ha.
  same. same. expr' ha. same.
Qed.

Lemma r_inductive_frame st e types ctors recs :
  agree (map iv_type types ++ map cv_type ctors ++ flat_map rec_roots recs) st e ->
  r_inductive (set_exprs e st) types ctors recs = ifmap (set_exprs e) (r_inductive st types ctors recs).
Proof.
  intros ha. unfold r_inductive.
  destruct types as [|i [|i' types]]; cbn [ibind]; try reflexivity. cbn [map app] in ha.
  same. same.
  { apply r_nested_inductive_frame. exact ha. }
  same. res.
  sub r_ctors_frame r_ctors_exprs ha. sub r_recs_frame r_recs_exprs ha.
  destruct recs as [|rc0 recs0]; cbn [ibind].
  - res. expr' ha. same.
  - expr' ha. same.
Qed.

(** ** One declaration *)

Theorem r_decl_frame st e d :
  agree (decl_roots d) st e -> r_decl (set_exprs e st) d = ifmap (set_exprs e) (r_decl st d).
Proof.
  intros ha. destruct d; cbn [r_decl decl_roots] in *.
  - apply r_constant_frame. exact ha.
  - apply r_constant_frame. exact ha.
  - apply r_constant_frame. exact ha.
  - apply r_constant_frame. exact ha.
  - apply r_quot_frame. exact ha.
  - apply r_inductive_frame. exact ha.
Qed.

(** ** Mutual blocks *)

Lemma mutual_resolve_members_frame st e types ctors :
  agree (map iv_type types ++ map cv_type ctors) st e ->
  mutual_resolve_members (set_exprs e st) types ctors = ifmap (set1 e) (mutual_resolve_members st types ctors).
Proof.
  induction types as [|i types ih] in st |- *; intros ha; [reflexivity|]. cbn [mutual_resolve_members].
  cbn [map app] in ha.
  same. same. res. same.
  assert (incl (map cv_type (filter (fun c => N.eqb (cv_induct c) (iv_name i)) ctors)) (map cv_type ctors)) as hi.
  { intros j hj. apply in_map_iff in hj. destruct hj as (c & <- & hc). apply filter_In in hc. now apply in_map. }
  rewrite r_ctors_frame
    by (intros j hj; apply hi in hj; revert j hj; refine (_ : agree (map cv_type ctors) _ e); solve_agree ha).
  lazymatch goal with
  | |- ibind (ifmap _ ?m) _ = _ =>
    destruct m as [[st2 cs]| |] eqn:hsub; cbn [ibind ifmap set1 fst snd]; try reflexivity;
    apply r_ctors_exprs in hsub; cbn [fst] in hsub
  end.
  expr' ha.
  same.
  rewrite ih by (solve_agree ha).
  destruct (mutual_resolve_members st2 types ctors) as [[st3 ms]| |]; reflexivity.
Qed.

Lemma mutual_resolve_members_exprs st types ctors p' :
  mutual_resolve_members st types ctors = IOk p' -> rs_exprs (fst p') = rs_exprs st.
Proof.
  induction types as [|i types ih] in st, p' |- *; cbn [mutual_resolve_members]; [now intros [= <-]|].
  destruct r_unsafe; [|discriminate..]. cbn [ibind].
  destruct r_name; [|discriminate..]. cbn [ibind].
  destruct reserve eqn:hr; [|discriminate..]. cbn [ibind]. apply reserve_exprs in hr.
  match goal with |- context [if ?b then _ else _] => destruct b; [discriminate|] end.
  destruct r_ctors as [[st2 cs]| |] eqn:hc; [|discriminate..]. cbn [ibind]. apply r_ctors_exprs in hc. cbn [fst] in hc.
  destruct r_expr; [|discriminate..]. cbn [ibind].
  destruct r_params; [|discriminate..]. cbn [ibind].
  destruct (mutual_resolve_members st2 types ctors) as [[st3 ms]| |] eqn:hm; [|discriminate..]. cbn [ibind].
  apply ih in hm. cbn [fst] in hm. intros [= <-]. cbn [fst]. congruence.
Qed.

Lemma fold_push_set e (ms : list xind) st :
  fold_left (fun st i => push_decl st (XDInd i)) ms (set_exprs e st) =
  set_exprs e (fold_left (fun st i => push_decl st (XDInd i)) ms st).
Proof. induction ms as [|m ms ih] in st |- *; [reflexivity|]. cbn [fold_left]. apply (ih (push_decl st (XDInd m))). Qed.

Theorem mutual_resolve_block_frame st e types ctors recs :
  agree (decl_roots (LInductive types ctors recs)) st e ->
  mutual_resolve_block (set_exprs e st) types ctors recs = ifmap (set1 e) (mutual_resolve_block st types ctors recs).
Proof.
  intros ha. cbn [decl_roots] in ha. unfold mutual_resolve_block. same. same.
  rewrite mutual_resolve_members_frame by (solve_agree ha).
  destruct (mutual_resolve_members st types ctors) as [[st1 ms]| |] eqn:hm; cbn [ibind ifmap set1 fst snd]; try reflexivity.
  apply mutual_resolve_members_exprs in hm. cbn [fst] in hm.
  rewrite r_nested_recs_frame by (solve_agree ha).
  destruct (r_nested_recs (st1, []) recs) as [[st2 rs]| |] eqn:hr; cbn [ibind ifmap set1 fst snd]; try reflexivity.
  same. same. cbv zeta. same. rewrite fold_push_set. reflexivity.
Qed.

(** ** The stream step, for a declaration line *)

Corollary resolve_next_decl_frame st groups e d :
  agree (decl_roots d) st e ->
  resolve_next (IOk (set_exprs e st, groups)) (LDecl d) = ifmap (set1 e) (resolve_next (IOk (st, groups)) (LDecl d)).
Proof.
  intros ha.
  assert (resolve_next (IOk (set_exprs e st, groups)) (LDecl d) =
          ifmap (set1 e) (ilet st' := r_decl st d in IOk (st', groups)) /\
          resolve_next (IOk (st, groups)) (LDecl d) = (ilet st' := r_decl st d in IOk (st', groups)) \/
          exists i j rest ctors recs, d = LInductive (i :: j :: rest) ctors recs) as [[h1 h2]|(i & j & rest & ctors & recs & ->)].
  { destruct d as [| | | | |[|i [|j rest]] ctors recs]; try (right; now eauto 10);
      (left; split; [|reflexivity]); cbn [resolve_next r_line]; rewrite r_decl_frame by exact ha;
      destruct r_decl; reflexivity. }
  - now rewrite h1, h2.
  - cbn [resolve_next]. rewrite mutual_resolve_block_frame by exact ha.
    destruct mutual_resolve_block as [[st' g]| |]; reflexivity.
Qed.

(** A declaration line leaves the expression table alone. *)
Lemma set_exprs_same st : set_exprs (rs_exprs st) st = st.
Proof. now destruct st. Qed.

Lemma agree_refl roots st : agree roots st (rs_exprs st).
Proof. intros i _. reflexivity. Qed.

Corollary resolve_next_decl_exprs st groups d st' groups' :
  resolve_next (IOk (st, groups)) (LDecl d) = IOk (st', groups') -> rs_exprs st' = rs_exprs st.
Proof.
  intros h. pose proof (resolve_next_decl_frame st groups (rs_exprs st) d (agree_refl _ _)) as f.
  rewrite set_exprs_same, h in f. cbn [ifmap set1 fst snd] in f. injection f as f. now rewrite f.
Qed.

(** ** The well-formedness *)

(** Two states with the same names and levels that agree on the roots. *)
Definition wf_agree (roots : list N) (a b : wf_state) : Prop :=
  ws_names a = ws_names b /\ ws_levels a = ws_levels b /\
  forall i, In i roots -> expr_ok a i = expr_ok b i.

Lemma wf_agree_incl roots roots' a b : incl roots' roots -> wf_agree roots a b -> wf_agree roots' a b.
Proof. intros h (hn & hl & he). repeat split; auto. Qed.

Lemma forallb_ext_in {A} (f g : A -> bool) l : (forall x, In x l -> f x = g x) -> forallb f l = forallb g l.
Proof.
  induction l as [|x l ih]; intros h; [reflexivity|]. cbn [forallb].
  rewrite (h x (or_introl eq_refl)), ih; [reflexivity|]. intros y hy. apply h. now right.
Qed.

Lemma name_ok_agree roots a b n : wf_agree roots a b -> name_ok a n = name_ok b n.
Proof. intros (hn & _). unfold name_ok. now rewrite hn. Qed.

Lemma names_ok_agree roots a b ns : wf_agree roots a b -> names_ok a ns = names_ok b ns.
Proof. intros h. unfold names_ok. apply forallb_ext_in. intros n _. apply (name_ok_agree _ _ _ _ h). Qed.

Ltac wf_rw h :=
  repeat first [ rewrite (name_ok_agree _ _ _ _ h) | rewrite (names_ok_agree _ _ _ _ h) ].

Lemma rec_val_wf_frame a b r : wf_agree (rec_roots r) a b -> rec_val_wf a r = rec_val_wf b r.
Proof.
  intros h. pose proof h as (_ & _ & he). unfold rec_val_wf. wf_rw h.
  rewrite (he (rv_type r)) by now left. f_equal.
  apply forallb_ext_in. intros x hx. unfold rec_rule_wf. wf_rw h.
  rewrite (he (rr_rhs x)); [reflexivity|]. right. now apply in_map.
Qed.

Theorem decl_wf_frame a b d : wf_agree (decl_roots d) a b -> decl_wf a d = decl_wf b d.
Proof.
  intros h. pose proof h as (_ & _ & he).
  destruct d as [x|x|x|x|x|types ctors recs]; cbn [decl_wf decl_roots] in *; wf_rw h;
    try (repeat (rewrite he by (cbn; tauto)); reflexivity).
  f_equal; [f_equal|].
  - apply forallb_ext_in. intros x hx. unfold inductive_val_wf. wf_rw h.
    rewrite (he (iv_type x)); [reflexivity|]. apply in_or_app. left. now apply in_map.
  - apply forallb_ext_in. intros x hx. unfold ctor_val_wf. wf_rw h.
    rewrite (he (cv_type x)); [reflexivity|]. apply in_or_app. right. apply in_or_app. left. now apply in_map.
  - apply forallb_ext_in. intros x hx. apply rec_val_wf_frame.
    eapply wf_agree_incl; [|exact h]. intros i hi. apply in_or_app. right. apply in_or_app. right.
    apply in_flat_map. now exists x.
Qed.

(** A well-formed declaration has all its roots. *)
Theorem decl_wf_roots ws d i : decl_wf ws d = true -> In i (decl_roots d) -> expr_ok ws i = true.
Proof.
  destruct d as [x|x|x|x|x|types ctors recs]; cbn [decl_wf decl_roots]; intros h hi;
    repeat (apply andb_prop in h; let h' := fresh "h" in destruct h as [h h']);
    try (cbn [In] in hi; intuition (subst; assumption)).
  rewrite forallb_forall in *. rewrite !in_app_iff, !in_map_iff, in_flat_map in hi.
  destruct hi as [(x & <- & hx)|[(x & <- & hx)|(x & hx & hr)]].
  - specialize (h x hx). unfold inductive_val_wf in h.
    repeat (apply andb_prop in h; let h' := fresh "h" in destruct h as [h h']). assumption.
  - specialize (h1 x hx). unfold ctor_val_wf in h1.
    repeat (apply andb_prop in h1; let h' := fresh "h" in destruct h1 as [h1 h']). assumption.
  - specialize (h0 x hx). unfold rec_val_wf in h0.
    repeat (apply andb_prop in h0; let h' := fresh "h" in destruct h0 as [h0 h']).
    destruct hr as [<-|hr]; [assumption|].
    apply in_map_iff in hr. destruct hr as (rule & <- & hrule).
    rewrite forallb_forall in *.
    match goal with H : forall x, In x (rv_rules _) -> _ |- _ => specialize (H rule hrule); unfold rec_rule_wf in H;
      apply andb_prop in H; apply H end.
Qed.

(** ** The skeletons *)

Theorem sk_decl_frame a b d :
  (forall i, In i (decl_roots d) -> sk_find a i = sk_find b i) -> sk_decl a d = sk_decl b d.
Proof.
  intros h. destruct d; cbn [sk_decl decl_roots] in *; try reflexivity;
    repeat (rewrite h by (cbn; tauto)); reflexivity.
Qed.
