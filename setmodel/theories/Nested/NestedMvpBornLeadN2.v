(** * Run 125 (L2d): the born lead check at the n2 lead

    The emitted copy of a fixed field reads the switched reduct
    [mvp_red_sw_b2], which may differ from the field even before the first
    born field (it strips an up marker).  The copy lead of the parametric
    constructor typing ([copy_ncc_typed_genlx_f], NestedMvpCtorTyping.v)
    then has to stop at the first field whose reduct changes, earlier than
    the lead of the born route ([mvp_born_first_g]).  Here:
    - [mvp_born_leadb_gy]: the born lead check [mvp_born_leadb_gx]
      (NestedMvpBornLeadGx.v) at an arbitrary lead [gb] (by conversion the
      former one at [gb := mvp_born_first_g bat 0 Tc], [mvp_born_leadb_gy_gx]),
      with its unfolding [mvp_born_leadb_gy_spec];
    - [mvp_born_first_n2 bat fxt fxs]: the first field that is born or whose
      reduct [fxt] or sort [fxs] changes; it is at most the born lead and every
      field before it is non-born with an unchanged reduct
      ([mvp_born_first_n2_le], [mvp_born_first_n2_lt]);
    - [mvp_born_leadb_n2]: the instance at [gb := mvp_born_first_n2]. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn NestedMvpBornIx
  NestedMvpBornChecks NestedMvpBornIxK NestedMvpInfer NestedMvpBornBeta2 NestedMvpBornNu
  NestedMvpCvLead NestedMvpLateG NestedMvpBornChecksN3 NestedMvpBornLeadGx.
Import MetaRocq.SetModel.Nested.NestedMvpBornChecks.NestedMvpBornLeadX.
Set Default Goal Selector "!".

Import PCUICEnvironment.

Local Abbreviation bres := (option (mvp_btab * inductive * mvp_key * list term)).

Section BornGY.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool).
Context (target : kername).
Context (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (Tc : context).
Context (bat : nat -> term -> bres).

Definition mvp_born_leadb_gy (gb : nat) (bc : one_inductive_body) (c : constructor_body) : bool :=
  let g := mvp_slead target mvp_ssw k 0 Tc in
  let g1 := Nat.min (mvp_slead target true k 0 Tc) gb in
  alli (fun i d => (i <=? gb) || negb (mvp_born_betaf target k i d)) 0 Tc &&
  (if g <=? gb then true else
   (mvp_cmd_index_freeb cmd || mvp_lead_ctorb_at_g lic C cmd gb bc c) &&
   alli (fun i d => (i <=? gb) || negb (no_ind_occ C d.(decl_type)) || mvp_born_betaf target k i d ||
      isSome (bat i d.(decl_type)) ||
      mvp_late_fieldb_g lsc cmd i d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 Tc)) g1 i d) 0 Tc).

Lemma mvp_born_leadb_gy_gx bc c :
  mvp_born_leadb_gy (mvp_born_first_g bat 0 Tc) bc c = mvp_born_leadb_gx lic lsc target C cmd k Tc bat bc c.
Proof. reflexivity. Qed.

Lemma mvp_born_leadb_gy_spec gb bc c : mvp_born_leadb_gy gb bc c ->
  let g := mvp_slead target mvp_ssw k 0 Tc in
  let g1 := Nat.min (mvp_slead target true k 0 Tc) gb in
  (forall i d, nth_error Tc i = Some d -> gb < i -> mvp_born_betaf target k i d = false) /\
  (gb < g ->
   (mvp_cmd_index_freeb cmd || mvp_lead_ctorb_at_g lic C cmd gb bc c) /\
   (forall i d, nth_error Tc i = Some d -> gb < i -> no_ind_occ C d.(decl_type) ->
      mvp_born_betaf target k i d = false -> bat i d.(decl_type) = None ->
      mvp_late_fieldb_g lsc cmd i d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 Tc)) g1 i d)).
Proof.
  rw /mvp_born_leadb_gy. cbv zeta.
  set g := mvp_slead target mvp_ssw k 0 Tc.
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

Context (fxt : term -> term) (fxs : term -> sort -> sort).

Definition mvp_born_xn2 (q : nat) (d : context_decl) : term :=
  subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)).

Fixpoint mvp_born_first_n2 (q : nat) (F : context) : nat :=
  match F with
  | [] => 0
  | d :: F => match bat q d.(decl_type) with
    | Some _ => 0
    | None => if (fxt (mvp_born_xn2 q d) == mvp_born_xn2 q d) &&
                 (fxs (mvp_born_xn2 q d) d.(decl_sort)@[k.1.2] == d.(decl_sort)@[k.1.2])
              then S (mvp_born_first_n2 (S q) F) else 0
    end
  end.

Lemma mvp_born_first_n2_le q F : mvp_born_first_n2 q F <= mvp_born_first_g bat q F.
Proof.
  induction F as [|d F IH] in q |- *; cbn; [lia|].
  destruct (bat q d.(decl_type)); [lia|]. destruct (_ && _); [|lia]. specialize (IH (S q)). lia.
Qed.

Lemma mvp_born_first_n2_lt q F i d : nth_error F i = Some d -> i < mvp_born_first_n2 q F ->
  bat (q + i) d.(decl_type) = None /\ fxt (mvp_born_xn2 (q + i) d) = mvp_born_xn2 (q + i) d /\
  fxs (mvp_born_xn2 (q + i) d) d.(decl_sort)@[k.1.2] = d.(decl_sort)@[k.1.2].
Proof.
  induction F as [|d0 F IH] in q, i |- *; [by destruct i|]. cbn.
  destruct (bat q d0.(decl_type)) eqn:hb; [lia|].
  destruct (fxt (mvp_born_xn2 q d0) == mvp_born_xn2 q d0) eqn:he; cbn; [|lia].
  destruct (fxs (mvp_born_xn2 q d0) _ == _) eqn:he2; cbn; [|lia].
  destruct i as [|i]; cbn.
  - intros [= <-] _. rw Nat.add_0_r. split; [exact hb|]. split; [exact (eqb_eq _ _ he)|exact (eqb_eq _ _ he2)].
  - intros hn hlt. rw -Nat.add_succ_comm. apply IH; [exact hn|lia].
Qed.

Definition mvp_born_leadb_n2 (bc : one_inductive_body) (c : constructor_body) : bool :=
  mvp_born_leadb_gy (mvp_born_first_n2 0 Tc) bc c.
End BornGY.
