(** * G5 phase 2: the MVP indexed-container check

    [mvp_icontainer cdecl] admits containers with indices and with
    dependent (assumption) constructor fields; all parameters must be
    uniform ([ind_npars = ind_npars_rec = #|ind_params|], decision (a) of
    the G5 entry in NESTED_MODEL_HANDOFF.md: nonuniform container
    parameters are deferred).  A nested occurrence of such a container
    applies it to [ind_npars] key arguments followed by its indices.

    The historical [nested_container cdecl n] (index-free, nondependent
    fields, [n = ind_npars]) implies it ([nested_container_icontainer]). *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SupportedNestedSpec.
From Stdlib Require Import ssreflect ssrbool.

Definition mvp_icontainer (cdecl : mutual_inductive_body) : bool :=
  (cdecl.(ind_npars_rec) =? cdecl.(ind_npars)) &&
  (#|cdecl.(ind_params)| =? cdecl.(ind_npars)) && forallb is_assumption cdecl.(ind_params) &&
  forallb (fun idecl =>
    negb (Sort.is_propositional idecl.(ind_sort)) &&
    forallb (fun c => forallb is_assumption c.(cstr_args)) idecl.(ind_ctors))
    cdecl.(ind_bodies).

(** The specification. *)
Record icontainer_spec (cdecl : mutual_inductive_body) : Prop := {
  ics_uniform : cdecl.(ind_npars_rec) = cdecl.(ind_npars);
  ics_count : #|cdecl.(ind_params)| = cdecl.(ind_npars);
  ics_parameters : Forall (fun d => d.(decl_body) = None) cdecl.(ind_params);
  ics_bodies : Forall (fun idecl =>
    Sort.is_propositional idecl.(ind_sort) = false /\
    Forall (fun c => Forall (fun d => d.(decl_body) = None) c.(cstr_args)) idecl.(ind_ctors))
    cdecl.(ind_bodies) }.

Lemma is_assumption_spec d : is_assumption d <-> d.(decl_body) = None.
Proof. rw /is_assumption; destruct decl_body; split; easy. Qed.

Lemma forallb_assumption_spec l :
  forallb is_assumption l <-> Forall (fun d => d.(decl_body) = None) l.
Proof.
  induction l as [|d l IH]; cbn; [split; constructor|].
  split.
  - move/andP => [h1 h2]. constructor; [exact (proj1 (is_assumption_spec d) h1)|exact (proj1 IH h2)].
  - intros h; inversion h; subst. apply/andP; split; [exact (proj2 (is_assumption_spec d) H1)|exact (proj2 IH H2)].
Qed.

Lemma mvp_icontainer_spec cdecl : mvp_icontainer cdecl <-> icontainer_spec cdecl.
Proof.
  rw /mvp_icontainer. split.
  - move/andP => [/andP [/andP [/Nat.eqb_spec h1 /Nat.eqb_spec h2] h3] h4].
    constructor; [exact h1|exact h2|exact (proj1 (forallb_assumption_spec _) h3)|].
    apply forallb_Forall in h4. eapply Forall_impl; [exact h4|]. cbn.
    move=> idecl /andP [hp hc]. split; [destruct Sort.is_propositional; easy|].
    apply forallb_Forall in hc. eapply Forall_impl; [exact hc|]. cbn.
    move=> c h. exact (proj1 (forallb_assumption_spec _) h).
  - intros [h1 h2 h3 h4]. rw h1 h2 Nat.eqb_refl /=.
    apply/andP; split; [exact (proj2 (forallb_assumption_spec _) h3)|].
    apply Forall_forallb with (1 := h4). move=> idecl [hp hc]. rw hp /=.
    apply Forall_forallb with (1 := hc). move=> c h. exact (proj2 (forallb_assumption_spec _) h).
Qed.

Lemma nondep_fields_assumptions n A :
  nondep_fields n A -> Forall (fun d => d.(decl_body) = None) A.
Proof.
  induction A as [|d0 A IH] in n |- *; cbn; [constructor|].
  destruct (decl_body d0) eqn:e; [discriminate|]. move/andP => [_ h].
  constructor; [exact e|exact (IH _ h)].
Qed.

(** The historical check implies the new one. *)
Lemma nested_container_icontainer cdecl n :
  nested_container cdecl n -> mvp_icontainer cdecl /\ cdecl.(ind_npars) = n.
Proof.
  rw /nested_container /mvp_icontainer.
  move/andP => [/andP [/andP [/andP [/Nat.eqb_spec e1 /Nat.eqb_spec e2] /Nat.eqb_spec e3] hp] hb].
  split; [|exact e1]. rw e1 e2 e3 Nat.eqb_refl hp /=.
  move: hb. apply forallb_impl. move=> idecl _ /andP [/andP [_ hs] hc]. rw hs /=.
  move: hc. apply forallb_impl. move=> c _ /andP [_ hn].
  apply/forallb_assumption_spec. apply Forall_forall => d hd.
  apply (proj1 (Forall_forall _ _) (nondep_fields_assumptions _ _ hn)). now apply in_rev in hd.
Qed.

(** A nested occurrence of the block [kn] in an indexed container: the
    [ind_npars] key arguments are [mvp_key_arg]s (direct block references,
    lambda abstractions of direct references (G6), or
    closed block-free terms); the index arguments are block-free (they may
    mention earlier fields). *)
(** G6 (A): a lambda key argument [fun _ : A => t], [A] closed and
    block-free, [t] a direct block reference. *)
Definition lam_occ_arg (kn : kername) (a : term) : bool :=
  match a with
  | tLambda _ _ _ A _ t => no_ind_occ kn A && closedn 0 A && direct_occ kn t
  | _ => false
  end.

(** G6b: an open key argument: a bare variable, i.e. an earlier field of the
    constructor, captured by the copy (which field, and whether it is a fixed
    field, is checked by [mvp_occ_depsb]; [mvp_iocc] is a shape check). *)
Definition rel_occ_arg (a : term) : bool := match a with tRel _ => true | _ => false end.

Definition mvp_key_arg (kn : kername) (a : term) : bool := nested_arg kn a || lam_occ_arg kn a || rel_occ_arg a.

Definition mvp_iocc (Σ : global_declarations) (kn : kername) (t : term) : bool :=
  match t with
  | tInd ind _ args =>
    negb (ind.(inductive_mind) == kn) &&
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl cdecl) =>
      match nth_error cdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        mvp_icontainer cdecl &&
        (#|args| =? cdecl.(ind_npars) + #|idecl.(ind_indices)|) &&
        forallb (mvp_key_arg kn) (firstn cdecl.(ind_npars) args) &&
        forallb (no_ind_occ kn) (skipn cdecl.(ind_npars) args)
      | None => false
      end
    | _ => false
    end
  | _ => false
  end.

Lemma mvp_iocc_spec Σ kn t :
  mvp_iocc Σ kn t <->
  exists ind u args cdecl idecl,
    t = tInd ind u args /\ inductive_mind ind <> kn /\
    lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) /\
    nth_error cdecl.(ind_bodies) ind.(inductive_ind) = Some idecl /\
    icontainer_spec cdecl /\ #|args| = cdecl.(ind_npars) + #|idecl.(ind_indices)| /\
    forallb (mvp_key_arg kn) (firstn cdecl.(ind_npars) args) /\
    forallb (no_ind_occ kn) (skipn cdecl.(ind_npars) args).
Proof.
  split.
  - destruct t; cbn; try discriminate. move/andP => [hk h].
    destruct lookup_global as [[|cdecl]|] eqn:hl; try discriminate.
    destruct nth_error as [idecl|] eqn:hb; [|discriminate].
    move/andP: h => [/andP [/andP [hc /Nat.eqb_spec hn] ha] hi].
    lazymatch goal with |- exists _ _ _ _ _, tInd ?i ?v ?l = _ /\ _ => exists i, v, l, cdecl, idecl end.
    refine (conj eq_refl (conj _ (conj hl (conj hb (conj (proj1 (mvp_icontainer_spec _) hc) (conj hn (conj ha hi))))))).
    move=> e. move: hk. rw e eqb_refl. discriminate.
  - move=> [ind [u [args [cdecl [idecl [-> [hk [hl [hb [hc [hn [ha hi]]]]]]]]]]]]. cbn.
    rw hl hb hn Nat.eqb_refl ha hi (proj2 (mvp_icontainer_spec _) hc).
    destruct (eqb_spec (inductive_mind ind) kn); [contradiction|reflexivity].
Qed.

(** The historical occurrence check implies the indexed one. *)
Lemma nested_occ_iocc Σ kn t : nested_occ Σ kn t -> mvp_iocc Σ kn t.
Proof.
  destruct t; cbn; try discriminate. move/andP => [hk h]. rw hk /=.
  destruct lookup_global as [[|cdecl]|]; try discriminate.
  destruct nth_error as [idecl|] eqn:hb; [|discriminate].
  move/andP: h => [hc ha].
  have [hi e] := nested_container_icontainer _ _ hc.
  have hidx : ind_indices idecl = [].
  { move: hc. rw /nested_container. move/andP => [_ hbs]. apply forallb_Forall in hbs.
    apply nth_error_In in hb. have := proj1 (Forall_forall _ _) hbs _ hb.
    move/andP => [/andP [h0 _] _]. destruct (ind_indices idecl); [reflexivity|discriminate]. }
  rw hi hidx e /= Nat.add_0_r Nat.eqb_refl firstn_all skipn_all
    (forallb_impl _ _ _ (fun a _ h => orb_true_intro _ _ (or_introl (orb_true_intro _ _ (or_introl h)))) ha). reflexivity.
Qed.
