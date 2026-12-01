(** * Run 119, D118-1 option A: a capture whose type is a sort counts at
    that sort in the sort of the copy

    Every capture of a copy is an index of the copy and an argument of each
    of its constructors, so at given indices it takes one value.  What the
    copy's fibre needs is that value in the universe of the copy
    ([ModelFibreSmall.tsmallF_forced]), not the type of the capture.  For a
    capture [c : A] with [A : s] the value is in the universe of [s], so
    nothing changes.  For a capture [X : Type@{l}], declared at sort
    [Type@{l+1}], the value is a type of [Type@{l}]: it counts at
    [Type@{l}].

    [mvp_cap_sort_a] is [mvp_cap_sort_u] with that count.  Nothing consumes
    it yet: the born compile and the acceptance still use [mvp_cap_sort_u],
    and the copy at [mvp_cap_sort_a] does not satisfy [check_ind_sorts] of
    PCUIC (design/D118-1-copy-sort.md).  The old definitions are kept
    byte-identical; the new tests answer the old ones first. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornTyping NestedMvpConv
  NestedMvpBornIxK NestedMvpBornIxC NestedMvpBornIxW.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section CapSortA.
Context {orc : mvp_orc}.

(** The sort a capture is, when its type is a sort. *)
Definition mvp_cap_vsort (nb : nested_binder) : option sort :=
  match nb.(nb_type) with tSort s => Some s | _ => None end.

(** The sort a capture counts at. *)
Definition mvp_cap_asort (nb : nested_binder) : sort :=
  match mvp_cap_vsort nb with Some s' => s' | None => nb.(nb_sort) end.

Definition mvp_cap_sort_okb_a (s : sort) (nb : nested_binder) : bool :=
  if mvp_cap_sort_okb_u s nb then true
  else match mvp_cap_vsort nb with
       | Some s' => Sort.is_propositional s' || (s' == s) || mvp_upb s' s
       | None => false
       end.

Definition mvp_cap_sorts_okb_a (caps : list nested_binder) (ui : Instance.t) (cmd : mutual_inductive_body) : bool :=
  if mvp_cap_sorts_okb_u caps ui cmd then true
  else forallb (fun bc => forallb (mvp_cap_sort_okb_a bc.(ind_sort)@[ui]) caps) cmd.(ind_bodies).

Definition mvp_sort_lift_a (caps : list nested_binder) (s : sort) : sort :=
  match s with
  | sType _ => fold_left (fun a nb => Sort.sup a (mvp_cap_asort nb)) caps s
  | _ => s
  end.

Definition mvp_cap_sort_a (caps : list nested_binder) (ui : Instance.t) (cmd : mutual_inductive_body) (s : sort) : sort :=
  if mvp_cap_sorts_okb_a caps ui cmd then s else mvp_sort_lift_a caps s.

(** *** The old tests imply the new ones *)

Lemma mvp_cap_sort_okb_a_old s nb : mvp_cap_sort_okb_u s nb -> mvp_cap_sort_okb_a s nb.
Proof. rw /mvp_cap_sort_okb_a. by move=> ->. Qed.

Lemma mvp_cap_sorts_okb_a_old caps ui cmd : mvp_cap_sorts_okb_u caps ui cmd -> mvp_cap_sorts_okb_a caps ui cmd.
Proof. rw /mvp_cap_sorts_okb_a. by move=> ->. Qed.

Lemma mvp_cap_sort_a_old caps ui cmd s :
  mvp_cap_sorts_okb_u caps ui cmd -> mvp_cap_sort_a caps ui cmd s = mvp_cap_sort_u caps ui cmd s.
Proof. intros h. by rw /mvp_cap_sort_a /mvp_cap_sort_u (mvp_cap_sorts_okb_a_old _ _ _ h) h. Qed.

Lemma mvp_cap_sort_a_id caps ui cmd s : mvp_cap_sorts_okb_a caps ui cmd -> mvp_cap_sort_a caps ui cmd s = s.
Proof. rw /mvp_cap_sort_a. now intros ->. Qed.

(** *** Without a capture whose type is a sort, nothing changes *)

Definition mvp_cap_nosortb (nb : nested_binder) : bool :=
  match mvp_cap_vsort nb with Some _ => false | None => true end.

Lemma mvp_cap_sort_okb_a_nosort s nb : mvp_cap_nosortb nb -> mvp_cap_sort_okb_a s nb = mvp_cap_sort_okb_u s nb.
Proof.
  rw /mvp_cap_nosortb /mvp_cap_sort_okb_a. destruct (mvp_cap_vsort nb); [done|].
  by destruct (mvp_cap_sort_okb_u s nb).
Qed.

Lemma mvp_forallb_ext_in {A} (f g : A -> bool) l : (forall x, In x l -> f x = g x) -> forallb f l = forallb g l.
Proof.
  induction l as [|a l IH]; cbn; [reflexivity|]. intros h.
  rw (h a (or_introl eq_refl)) IH; [|reflexivity]. intros x hx. exact (h x (or_intror hx)).
Qed.

Lemma mvp_cap_sorts_okb_a_nosort caps ui cmd :
  forallb mvp_cap_nosortb caps -> mvp_cap_sorts_okb_a caps ui cmd = mvp_cap_sorts_okb_u caps ui cmd.
Proof.
  move=> /forallb_forall h. rw /mvp_cap_sorts_okb_a.
  destruct (mvp_cap_sorts_okb_u caps ui cmd) eqn:e; [reflexivity|]. rw -e /mvp_cap_sorts_okb_u.
  apply forallb_ext => bc. apply mvp_forallb_ext_in => nb hnb.
  exact (mvp_cap_sort_okb_a_nosort _ _ (h nb hnb)).
Qed.

Lemma mvp_sort_lift_a_nosort caps s : forallb mvp_cap_nosortb caps -> mvp_sort_lift_a caps s = mvp_sort_lift caps s.
Proof.
  rw /mvp_sort_lift_a /mvp_sort_lift. destruct s as [| |u]; try reflexivity.
  generalize (sType u). induction caps as [|nb caps IH]; intros a; cbn; [reflexivity|].
  move=> /andP [hnb hc]. rw (IH _ hc). f_equal. f_equal.
  move: hnb. rw /mvp_cap_nosortb /mvp_cap_asort. by destruct (mvp_cap_vsort nb).
Qed.

Lemma mvp_cap_sort_a_nosort caps ui cmd s :
  forallb mvp_cap_nosortb caps -> mvp_cap_sort_a caps ui cmd s = mvp_cap_sort_u caps ui cmd s.
Proof.
  intros h. by rw /mvp_cap_sort_a /mvp_cap_sort_u (mvp_cap_sorts_okb_a_nosort _ _ _ h) (mvp_sort_lift_a_nosort _ _ h).
Qed.

(** *** What an accepted capture provides

    Either the old bound on the sort of the capture, or the capture is a
    sort that is a proposition's or lies below the copy sort: the level
    check on the value of the capture. *)
Lemma mvp_cap_sort_okb_a_spec {cf : checker_flags} φ {hup : mvp_up_sound φ} s nb :
  Sort.is_propositional s = false -> mvp_cap_sort_okb_a s nb ->
  constructor_arg_smaller φ nb.(nb_sort) s \/
  exists s', nb.(nb_type) = tSort s' /\ (Sort.is_propositional s' \/ leq_sort φ s' s).
Proof.
  intros hs. rw /mvp_cap_sort_okb_a.
  destruct (mvp_cap_sort_okb_u s nb) eqn:e.
  - intros _. left. exact (mvp_cap_sort_okb_u_smaller φ s nb hs e).
  - rw /mvp_cap_vsort. destruct (nb_type nb) as [| | | s' | | | | | | | | | | | | | |  | | ]; try discriminate.
    intros h. right. exists s'. split; [reflexivity|].
    move: h => /orP [/orP [h|h]|h].
    + left. exact h.
    + right. destruct (eqb_spec s' s) as [e'|]; [|discriminate]. rw e'. reflexivity.
    + right. exact (mvp_up_sound_prf _ _ h).
Qed.

End CapSortA.

(** With the oracle that accepts nothing and no capture whose type is a
    sort, the new sort is the oldest one. *)
Lemma mvp_cap_sort_a_none caps ui cmd s :
  forallb mvp_cap_nosortb caps -> @mvp_cap_sort_a mvp_orc_none caps ui cmd s = mvp_cap_sort caps ui cmd s.
Proof. intros h. by rw (mvp_cap_sort_a_nosort _ _ _ _ h) mvp_cap_sort_u_none. Qed.
