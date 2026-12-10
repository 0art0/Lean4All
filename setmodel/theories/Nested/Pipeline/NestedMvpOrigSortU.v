(** * Run 124 (T3, L2e): the sort of an original field pointing into a copy,
    up to the oracle

    [mvp_copy_sorts_okb] ([NestedMvpTarget.v]) asks the instantiated body
    sort of the copy to be LITERALLY the annotated sort of the original
    field.  On [PCUICTyping.typing] it fails: 24 original->copy references
    have syntactically different but constraint-equal sorts (10 pairs and
    their reverses, run 123 [design/upb-recorder/r123/cert/smm_pairs.txt]).

    This file gives the oracle version of the check and the sort step the
    original-field typing needs:

    - [mvp_occ_sorts_okb_u] / [mvp_copy_sorts_okb_u]: [eqb] replaced by the
      oracle comparison [mvp_seqb]; the syntactic check implies it
      ([mvp_copy_sorts_okb_u_of]);
    - [mvp_occ_sorts_u_nth]: the per-field fact (container, body, and the
      oracle equality);
    - [mvp_orig_sort_u_eq]: under [mvp_up_sound], the copy sort at a sound
      test that accepts ([mvp_cap_sort_t cso caps ui cmd bc@[ui] = bc@[ui]])
      EQUAL (under the constraints) to the sort the original field gets in
      the old compile ([mvp_cap_sort caps ui cmd d.(decl_sort)], i.e.
      [mvp_key_sort], even in its lift arm: the accepted captures are below
      the body sort) ([mvp_orig_sort_u_eq]); the typing has no
      cumulativity, so the occurrence typed by [orig_occ_typed_g_tb]
      ([NestedMvpCtorTyping.v]) is retyped at the field sort by the sort
      conversion [mvp_resort_ty] ([orig_occ_resort]).

    Nothing here is wired into the gate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification.
From MetaRocq.SetModel Require Import GuardInst.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMvpCompile NestedMvpInfer NestedMvpIContainer
  NestedMvpShare NestedMvpTarget NestedMvpBetaChain NestedMvpCtorTyping NestedMvpCapT NestedMvpBornIxW.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW.NestedMvpCapTSound.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section OrigSortU.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

Fixpoint mvp_occ_sorts_okb_u Σ kn target md (g q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match mvp_occurrence Σ kn target md g q d.(decl_type) with
    | Some (ind, k) =>
      match mvp_container Σ k with
      | Some cmd =>
        match nth_error cmd.(ind_bodies) ind.(inductive_ind) with
        | Some b => mvp_seqb (subst_instance k.1.2 b.(ind_sort)) d.(decl_sort)
        | None => false
        end
      | None => false
      end
    | None => true
    end && mvp_occ_sorts_okb_u Σ kn target md g (S q) T
  end.

Definition mvp_copy_sorts_okb_u Σ kn target md : bool :=
  forallb (fun b => forallb (fun c => mvp_occ_sorts_okb_u Σ kn target md (mvp_first_occ Σ kn (List.rev c.(cstr_args))) 0
    (List.rev c.(cstr_args)))
    b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_occ_sorts_okb_u_of Σ kn target md g q T :
  mvp_occ_sorts_okb Σ kn target md g q T -> mvp_occ_sorts_okb_u Σ kn target md g q T.
Proof.
  induction T as [|d T IH] in q |- *; cbn; [done|].
  move/andP => [h1 h2]. apply/andP; split; [|exact (IH _ h2)].
  move: h1. destruct mvp_occurrence as [[ind k]|]; [|done].
  destruct mvp_container as [cmd|]; [|done]. destruct nth_error as [b|]; [|done].
  rw /mvp_seqb. by move=> ->.
Qed.

Lemma mvp_copy_sorts_okb_u_of Σ kn target md :
  mvp_copy_sorts_okb Σ kn target md -> mvp_copy_sorts_okb_u Σ kn target md.
Proof.
  rw /mvp_copy_sorts_okb /mvp_copy_sorts_okb_u => /forallb_forall h.
  apply/forallb_forall => b hb. move: (h b hb) => /forallb_forall h'.
  apply/forallb_forall => c hc. exact (mvp_occ_sorts_okb_u_of _ _ _ _ _ _ _ (h' c hc)).
Qed.

Lemma mvp_occ_sorts_u_nth Σ kn target {md} g q Ξ1 d Ξ2 ind k :
  mvp_occ_sorts_okb_u Σ kn target md g q (Ξ1 ++ d :: Ξ2) ->
  mvp_occurrence Σ kn target md g (q + #|Ξ1|) d.(decl_type) = Some (ind, k) ->
  ∑ cmd bc, (mvp_container Σ k = Some cmd) × (nth_error cmd.(ind_bodies) ind.(inductive_ind) = Some bc) ×
    (mvp_seqb (subst_instance k.1.2 bc.(ind_sort)) d.(decl_sort)).
Proof.
  induction Ξ1 as [|x Ξ1 IH] in q |- *; cbn.
  - rw Nat.add_0_r => /andP [h _] ho. rw ho in h.
    destruct (mvp_container Σ k) as [cmd|] eqn:e1; [|discriminate].
    destruct (nth_error (ind_bodies cmd) (inductive_ind ind)) as [bc|] eqn:e2; [|discriminate].
    exists cmd, bc. split; [reflexivity|split; [exact e2|exact h]].
  - move/andP => [_ h] ho. apply (IH (S q) h). now rw Nat.add_succ_comm.
Qed.

Lemma mvp_occ_sorts_u_at Σ kn target md b c Ξ1 d Ξ2 ind k :
  mvp_copy_sorts_okb_u Σ kn target md -> In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
  mvp_occurrence Σ kn target md (mvp_first_occ Σ kn (List.rev c.(cstr_args))) #|Ξ1| d.(decl_type) = Some (ind, k) ->
  ∑ cmd bc, (mvp_container Σ k = Some cmd) × (nth_error cmd.(ind_bodies) ind.(inductive_ind) = Some bc) ×
    (mvp_seqb (subst_instance k.1.2 bc.(ind_sort)) d.(decl_sort)).
Proof.
  move=> /forallb_forall h hb hc eA ho. move: (h b hb) => /forallb_forall /(_ c hc) h1.
  rw eA in h1 ho. exact (mvp_occ_sorts_u_nth Σ kn target _ 0 Ξ1 d Ξ2 ind k h1 ho).
Qed.

(** The sort step. *)
Lemma mvp_seqb_leq {cf : checker_flags} φ {hup : mvp_up_sound φ} s s' : mvp_seqb s s' -> leq_sort φ s s'.
Proof.
  rw /mvp_seqb => /orP [h|/andP [h1 _]].
  - apply eqb_eq in h. subst s'. reflexivity.
  - exact (mvp_up_sound_prf _ _ h1).
Qed.

Lemma mvp_cap_sort_ge {cf : checker_flags} φ caps ui cmd s : leq_sort φ s (mvp_cap_sort caps ui cmd s).
Proof.
  rw /mvp_cap_sort. destruct mvp_cap_sorts_okb; [reflexivity|].
  destruct s as [| |u]; try reflexivity. apply mvp_sort_lift_le.
Qed.

Lemma mvp_orig_sort_u_eq {cf : checker_flags} φ {hup : mvp_up_sound φ} cso {hc : mvp_cso_sound φ cso} caps ui cmd
  (bc : one_inductive_body) s :
  mvp_cap_sorts_okb_t cso caps ui cmd -> In bc cmd.(ind_bodies) -> Sort.is_propositional bc.(ind_sort)@[ui] = false ->
  mvp_seqb bc.(ind_sort)@[ui] s ->
  eq_sort φ (mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui]) (mvp_cap_sort caps ui cmd s).
Proof.
  intros hok hb hp hsq. rw (mvp_cap_sort_t_id cso _ _ _ _ hok).
  have e := mvp_seqb_sound (ϕ := φ) (hs := hup) _ _ hsq.
  rw /mvp_cap_sort. destruct mvp_cap_sorts_okb; [exact e|].
  destruct s as [| |u]; try exact e.
  etransitivity; [exact e|]. apply mvp_leq_antisym; [apply mvp_sort_lift_le|].
  apply mvp_sort_lift_lub; [reflexivity|]. apply Forall_forall => nb hnb.
  destruct (mvp_cso_sound_caps φ cso caps ui cmd bc hok hb hp nb hnb) as [h|h]; [now left|right].
  etransitivity; [exact h|]. now apply eq_leq_sort.
Qed.

End OrigSortU.

(** The retyping of an occurrence: typed at the copy sort (accepting test),
    retyped at the old field sort, through [mvp_resort_ty]. *)
Lemma orig_occ_resort {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} {orc : mvp_orc} (Σ : global_env_ext) (wfΣ : wf Σ)
  {hup : mvp_up_sound (global_ext_constraints Σ)} cso {hc : mvp_cso_sound (global_ext_constraints Σ) cso}
  Γ t caps ui cmd (bc : one_inductive_body) s :
  mvp_cap_sorts_okb_t cso caps ui cmd -> In bc cmd.(ind_bodies) -> Sort.is_propositional bc.(ind_sort)@[ui] = false ->
  mvp_seqb bc.(ind_sort)@[ui] s -> wf_sort Σ (mvp_cap_sort caps ui cmd s) ->
  Σ ;;; Γ |- t : tSort (mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui]) ->
  Σ ;;; Γ |- t : tSort (mvp_cap_sort caps ui cmd s).
Proof.
  intros hok hb hp hs hwf ht.
  exact (mvp_resort_ty Σ wfΣ ht (mvp_orig_sort_u_eq _ _ _ _ _ _ _ hok hb hp hs) hwf).
Qed.
