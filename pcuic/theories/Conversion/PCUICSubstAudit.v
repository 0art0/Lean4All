(* Distributed under the terms of the MIT license. *)
(** * An audit of the four parked SUBSTITUTION residues.

    TO_REVIEW.md section 51 records two ways a parked hypothesis can be wrong
    without the build ever noticing: it can be FALSE ([hNoBlock], refuted in
    Conversion/PCUICNoBlock.v from the hypothesis alone), and it can be parked
    in a form that DISCARDS the induction hypothesis its case needs, so that
    discharging it proves the theorem from itself ([hFixSym] and [hCoFixSym],
    repaired in Conversion/PCUICAlgoConvSymFix.v).

    This file runs both tests against the four residues that are instances of
    congruence of SUBSTITUTION:

    - [hProjTypes] of Conversion/PCUICAlgoConvType.v, the (O4) residue at
      [cd_eta_record];
    - [hAppTy], [hProjTy] and [hEtaRecordSym] of
      Conversion/PCUICAlgoConvSym.v, the (O5) residues at [cn_App],
      [cn_Proj] and [cd_eta_record].

    ** Summary of the findings

    - [hProjTypes] is REFUTED, by [proj_types_refutes] below, and it ALSO
      discards its induction hypothesis.  Both defects have the same cause:
      the statement quantifies over [args'], [univ'] and the whole projection
      body [pd] with NO premise relating them to [args] and [univ], so it is
      not the motive at that premise (the motive carries the comparison of the
      two type indices) but an unconditional retyping.  Instantiated at
      [pd.(proj_type) := tRel 1], [args := [X]] and [args' := [tRel #|Γ|]] it
      moves any projection comparison to an index that is not even closed in
      its own context, which [conv_check]'s only rule contradicts.  So
      [hProjTypes] says that NO two projections of the same projection name
      are ever compared at the checking layer, and hence that no
      [cd_eta_record] derivation exists for a record with at least one
      projection ([proj_types_kills_eta_record]).

    - [hProjTy] is REFUTED, by [proj_ty_refutes], for the same reason at one
      remove: its projection body [pd] is universally quantified and appears
      in the CONCLUSION only, so [pd.(proj_type) := tRel (#|c :: rev args| + #|Γ|)]
      makes the conclusion compare a term that is not closed in [Γ].  Its two
      premises are jointly satisfiable in any environment with an inductive
      type and a variable, which is exactly the situation at [cn_Proj], and
      [proj_ty_refutes_from_data] builds them: a variable whose type has a
      weak head normal form gives the first and the inductive type itself
      gives the second.  So (O5) currently rests on a false hypothesis at that
      rule as well as at [hNoBlock].  Its CALL SITE, by contrast, is sound:
      [IHc] supplies the type comparison the hypothesis is applied to and
      nothing is dropped.  The defect is in the statement alone.

    - [hAppTy] is SOUND, and better: it is DERIVABLE.  [app_ty_derivable]
      proves it outright from [wf Σ], the validity residue, (O3) at the
      checking layer, (O8) restricted to types, and [no_sort_at_sProp].  It is
      therefore not an open statement at all, only an unstated appeal to
      [conv_check_subst0_sort] of Conversion/PCUICAlgoConvSubst.v.  Its call
      site discards no induction hypothesis: both [IHt] and [IHa] are used.

    - [hEtaRecordSym] is NOT refuted, and its call site does NOT discard an
      induction hypothesis (it is applied to [X eq_refl], the swapped
      comparison the induction hands over).  But it is not derivable as
      stated either: its two type indices differ by the head of a
      substitution, [t] against [u], and nothing in its premises relates [t]
      to [u].  What saves it from refutation is that both [t] and [u] occur in
      the SUBJECTS of its premise, so the premise cannot be met at an
      unrelated pair without inversion of typing; the missing link is smuggled
      in semantically rather than carried.  [eta_record_sym_usable] is the
      form that carries it: with [t ≤A[Conv] u] at the record type added as a
      premise, the statement follows from (O4), (O3) and (O8) restricted to
      types, and [eta_record_conv_check] shows that this premise is available
      at the call site, being [cd_eta_record] rebuilt from the case's own
      hypotheses.

    ** What each replacement costs

    Nothing that is not already recorded.  [app_ty_derivable] and
    [eta_record_sym_usable] rest on (O3), (O8) restricted to types and (O4);
    [alli_proj_types_move] is the [hProjTypes] case closed from its own
    induction hypothesis plus a comparison of the two type indices, which is
    (O15) of Conversion/PCUICAlgoConvSubst.v; and [proj_ty_safe_of_O15] shows
    the repaired [hProjTy] is (O15) followed by (O8) at a sort.  No new open
    statement is introduced by this file.

    ** On the transcriptions

    All four statements are copied from the [Context] declarations they audit,
    and all four of those declarations are now GONE: the rewire recorded in
    TO_REVIEW.md section 58 deleted them and put the repaired forms below in
    their place, so the statements here are kept as a record of what was
    assumed and refuted, not as live transcriptions.  Section 7 says what
    happened to the machine checked transcription check. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction
     PCUICClosed PCUICClosedTyp PCUICWfUniverses PCUICCumulTyping
     PCUICValidity PCUICSubslet PCUICSubstitution
     PCUICSortRelevance PCUICNormal PCUICAlgoConv PCUICAlgoConvProps
     PCUICAlgoConvSubst.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section SubstAudit.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
        {hrel : relevance_exclusive Σ}.

(* ========================================================================== *)
(** * 0.  What a [conv_check] derivation carries                              *)
(*                                                                            *)
(*  [cc_red] is the only rule, and it types its own index and both subjects.   *)
(*  That is all the refutations below need: no appeal to (O3), to validity or  *)
(*  to inversion of typing, only [subject_closed].                            *)
(* ========================================================================== *)

Lemma cc_index_typed {Γ pb t u A} :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> ∑ s, Σ ;;; Γ |- A : tSort s.
Proof using Type. intro h. depelim h. eexists. eassumption. Qed.

Lemma cc_left_typed {Γ pb t u A} :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> ∑ B, Σ ;;; Γ |- t : B.
Proof using Type.
  intro h. depelim h. eexists. eapply red_typed_source. eassumption.
Qed.

Lemma cc_index_closed {Γ pb t u A} :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> closedn #|Γ| A.
Proof using wfΣ.
  intro h. destruct (cc_index_typed h) as [s hs]. exact (subject_closed hs).
Qed.

Lemma cc_left_closed {Γ pb t u A} :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> closedn #|Γ| t.
Proof using wfΣ.
  intro h. destruct (cc_left_typed h) as [B hB]. exact (subject_closed hB).
Qed.

(** The one term that is never closed in its own context. *)
Lemma tRel_len_not_closed {Γ : context} : closedn #|Γ| (tRel #|Γ|) -> False.
Proof using Type. cbn. intro h. apply Nat.ltb_lt in h. lia. Qed.

(** A weak head normal form does not step, so a typed reduction out of one is
    reflexive.  [red_typed_whnf_refl] of Conversion/PCUICAlgoConvSym.v, repeated
    here so that this file does not depend on the file it audits. *)
Lemma red_typed_whnf_eq {Γ T t u} :
  whnf Σ Γ t -> red_typed typing Σ Γ T t u -> t = u.
Proof using wfΣ hrel.
  intros w h. depelim h; [reflexivity|].
  exfalso. eapply (whnf_whred1 (hrel := hrel)); eassumption.
Qed.

(** Two weak head normal forms compared at a weak head normal type are compared
    at the checking layer: all three reductions of [cc_red] are reflexive. *)
Lemma conv_check_of_whnf {Γ pb t u A s} :
  Σ ;;; Γ |- A : tSort s -> whnf Σ Γ A ->
  Σ ;;; Γ |- t : A -> whnf Σ Γ t ->
  Σ ;;; Γ |- u : A -> whnf Σ Γ u ->
  Σ ;;; Γ ⊢ t ≤D[pb] u : A ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A.
Proof using Type.
  intros hA wA ht wt hu wu hd.
  eapply cc_red;
    [exact hA|apply red_typed_refl; exact hA|exact wA
    |apply red_typed_refl; exact ht|exact wt
    |apply red_typed_refl; exact hu|exact wu|exact hd].
Qed.

(* ========================================================================== *)
(** * 1.  The instrument: an arbitrary projection body                        *)
(*                                                                            *)
(*  All three parked statements below quantify over the [projection_body]      *)
(*  with no [declared_projection] premise tying it to the projection name in   *)
(*  their subjects.  So the auditor may choose [proj_type], and a de Bruijn    *)
(*  index chooses which slot of the substitution the conclusion reads.         *)
(* ========================================================================== *)

Definition audit_body (T : term) : projection_body :=
  {| proj_name := ""%bs; proj_relevance := Relevant; proj_type := T |}.

Lemma audit_body_type {T} : (audit_body T).(proj_type) = T.
Proof using Type. reflexivity. Qed.

Lemma subst_instance_tRel {u : Instance.t} {n} : (tRel n)@[u] = tRel n.
Proof using Type. reflexivity. Qed.

(** Slot 1 of [a :: List.rev [b]] is [b]: the conclusion reads the single
    argument of the spine and nothing else. *)
Lemma subst0_rel1 {a b : term} : subst0 (a :: List.rev [b]) (tRel 1) = b.
Proof using Type. simpl. now rewrite lift0_id. Qed.

(** Past the end of the substitution the index is merely shifted down, so the
    conclusion can be made to name a variable of the ambient context. *)
Lemma subst0_rel_ge {s : list term} {n : nat} :
  subst0 s (tRel (#|s| + n)) = tRel n.
Proof using Type.
  cbn. rewrite Nat.sub_0_r.
  destruct (nth_error s (#|s| + n)) eqn:e.
  - exfalso. apply nth_error_Some_length in e. lia.
  - f_equal. lia.
Qed.

(* ========================================================================== *)
(** * 2.  [hProjTypes] is refutable                                           *)
(* ========================================================================== *)

(** The hypothesis, verbatim from Conversion/PCUICAlgoConvType.v. *)
Definition ProjTypesStatement :=
  forall Γ (i : inductive) univ univ' args args' nargs k
         (pd : projection_body) pb t u,
    Σ ;;; Γ ⊢ tProj (mkProjection i nargs k) t
         ≤A[pb] tProj (mkProjection i nargs k) u
         : subst0 (t :: List.rev args) pd.(proj_type)@[univ] ->
    Σ ;;; Γ ⊢ tProj (mkProjection i nargs k) t
         ≤A[pb] tProj (mkProjection i nargs k) u
         : subst0 (t :: List.rev args') pd.(proj_type)@[univ'].

(** **  The refutation

    Read with [pd.(proj_type) := tRel 1] the statement is: a comparison of two
    projections at ANY type index [X] is a comparison at ANY OTHER index [Y],
    since [X] is the single argument of the left spine and [Y] the single
    argument of the right one, and the two spines are unrelated.  Taking [Y]
    to be [tRel #|Γ|] contradicts [cc_red]'s own typing premise on the index.

    So [hProjTypes] entails that no two projections of the same projection name
    are ever compared at the checking layer, in any context and at any type.
    That is the exact analogue of [no_block_refutes_iota]: the hypothesis is
    not merely unproved, it makes its own case vacuous. *)
Lemma proj_types_refutes (h : ProjTypesStatement)
  {Γ i nargs k pb t u X} :
  Σ ;;; Γ ⊢ tProj (mkProjection i nargs k) t
       ≤A[pb] tProj (mkProjection i nargs k) u : X ->
  False.
Proof using wfΣ.
  intro hc.
  pose proof (h Γ i [] [] [X] [tRel #|Γ|] nargs k (audit_body (tRel 1)) pb t u)
    as h'.
  rewrite audit_body_type, subst_instance_tRel, !subst0_rel1 in h'.
  exact (tRel_len_not_closed (cc_index_closed (h' hc))).
Qed.

(** The consequence at the rule the hypothesis serves: the [Alli] premise of
    [cd_eta_record] cannot be met by a record with a projection, so under
    [hProjTypes] no such derivation exists and (O4)'s [cd_eta_record] case is
    vacuous. *)
Lemma proj_types_kills_eta_record (h : ProjTypesStatement)
  {Γ pb t u ind nargs univ args pd rest n} :
  Alli (fun i pd =>
          Σ ;;; Γ ⊢ tProj (mkProjection ind nargs i) t
               ≤A[pb] tProj (mkProjection ind nargs i) u
               : subst0 (t :: List.rev args) pd.(proj_type)@[univ])
       n (pd :: rest) ->
  False.
Proof using wfΣ.
  intro a. depelim a. eapply (proj_types_refutes h). eassumption.
Qed.

(* ========================================================================== *)
(** * 3.  [hProjTypes] also discards its induction hypothesis                 *)
(*                                                                            *)
(*  Conversion/PCUICAlgoConvType.v introduces the [cd_eta_record] case as       *)
(*                                                                            *)
(*    intros ... ht hu wt wu a IHa B S hT.                                     *)
(*                                                                            *)
(*  and closes the [Alli] with [eapply Alli_impl; [exact a|] ...], applying     *)
(*  [hProjTypes] to the RAW premise [a] and dropping [IHa].  That is the        *)
(*  [hFixSym] defect: the motive at each element of the [Alli] is              *)
(*                                                                            *)
(*    forall B S, index ≤A[Cumul] B : tSort S -> tProj .. t ≤A[pb] tProj .. u : B *)
(*                                                                            *)
(*  and [hProjTypes] is that motive with its type-comparison premise ERASED,   *)
(*  which is precisely what makes it refutable.  The lemma below is the case   *)
(*  closed from [IHa]: what is then needed is a comparison of the two type      *)
(*  INDICES, and nothing about projections at all.                            *)
(* ========================================================================== *)

Lemma alli_proj_types_move {Γ pb t u ind nargs args args' univ univ' projs n} :
  Alli (fun i pd =>
          forall B S,
            Σ ;;; Γ ⊢ subst0 (t :: List.rev args) pd.(proj_type)@[univ]
                 ≤A[Cumul] B : tSort S ->
            Σ ;;; Γ ⊢ tProj (mkProjection ind nargs i) t
                 ≤A[pb] tProj (mkProjection ind nargs i) u : B)
       n projs ->
  Alli (fun i pd =>
          ∑ S, Σ ;;; Γ ⊢ subst0 (t :: List.rev args) pd.(proj_type)@[univ]
                    ≤A[Cumul] subst0 (t :: List.rev args') pd.(proj_type)@[univ']
                    : tSort S)
       n projs ->
  Alli (fun i pd =>
          Σ ;;; Γ ⊢ tProj (mkProjection ind nargs i) t
               ≤A[pb] tProj (mkProjection ind nargs i) u
               : subst0 (t :: List.rev args') pd.(proj_type)@[univ'])
       n projs.
Proof using Type.
  intros h1 h2.
  eapply Alli_impl_Alli; [exact h1|].
  eapply Alli_impl; [exact h2|].
  intros j pd [S hS] m. exact (m _ _ hS).
Qed.

(** The premise [alli_proj_types_move] asks for is an instance of (O15),
    [SubstListCongruenceStatement] of Conversion/PCUICAlgoConvSubst.v: the two
    indices are the same projection type under two substitutions whose heads
    agree and whose tails are the two argument spines, which [cd_Ind] relates.
    It is a comparison of TYPES, so (O8) is needed only in its [hO8Ty] form.
    Nothing about the projection survives into it. *)

(* ========================================================================== *)
(** * 4.  [hProjTy] is refutable                                              *)
(* ========================================================================== *)

Definition ProjTyStatement :=
  forall Γ (i : inductive) univ univ' args args'
         (pd : projection_body) c c' T S,
    Σ ;;; Γ ⊢ c ~W[Conv] c' ▹ T ->
    Σ ;;; Γ ⊢ mkApps (tInd i univ) args
         ≤A[Conv] mkApps (tInd i univ') args' : tSort S ->
    ∑ s', Σ ;;; Γ ⊢ subst0 (c :: List.rev args) pd.(proj_type)@[univ]
               ≤A[Conv] subst0 (c' :: List.rev args') pd.(proj_type)@[univ']
               : tSort s'.

(** Unlike [hProjTypes], the two spines here are tied to each other by the
    second premise, so they cannot be chosen.  The projection body still can:
    it occurs in the conclusion alone.  An index past the end of the left
    substitution makes the conclusion compare [tRel #|Γ|], which no derivation
    of the checking layer can have as a subject.

    The two premises are exactly what [cn_Proj]'s case of [conv_sym_all] has
    in hand, and they are jointly satisfiable in any environment declaring an
    inductive type: a variable compared with itself gives the first, and the
    inductive type compared with itself gives the second.  So this refutation
    is not vacuous for lack of premises. *)
Lemma proj_ty_refutes (h : ProjTyStatement)
  {Γ i univ univ' args args' c c' T S} :
  Σ ;;; Γ ⊢ c ~W[Conv] c' ▹ T ->
  Σ ;;; Γ ⊢ mkApps (tInd i univ) args
       ≤A[Conv] mkApps (tInd i univ') args' : tSort S ->
  False.
Proof using wfΣ.
  intros hc hind.
  destruct (h Γ i univ univ' args args'
              (audit_body (tRel (#|c :: List.rev args| + #|Γ|))) c c' T S hc hind)
    as [s' hres].
  rewrite audit_body_type, !subst_instance_tRel, subst0_rel_ge in hres.
  exact (tRel_len_not_closed (cc_left_closed hres)).
Qed.

(** The same failure without the closedness argument, as a diagnosis: at
    [pd.(proj_type) := tRel 0] the conclusion says that the two scrutinees are
    themselves TYPES, comparable at a sort.  They are the subjects of a
    neutral comparison at a record type, so this is the shape the statement
    rules in that the syntax does not admit. *)
Lemma proj_ty_makes_scrutinees_types (h : ProjTyStatement)
  {Γ i univ univ' args args' c c' T S} :
  Σ ;;; Γ ⊢ c ~W[Conv] c' ▹ T ->
  Σ ;;; Γ ⊢ mkApps (tInd i univ) args
       ≤A[Conv] mkApps (tInd i univ') args' : tSort S ->
  ∑ s', Σ ;;; Γ ⊢ c ≤A[Conv] c' : tSort s'.
Proof using Type.
  intros hc hind.
  destruct (h Γ i univ univ' args args' (audit_body (tRel 0)) c c' T S hc hind)
    as [s' hres].
  exists s'. simpl in hres. now rewrite !lift0_id in hres.
Qed.

(** ** The premises are met in any environment with an inductive type

    A refutation is only as good as the premises it consumes, so here they are,
    built.  [cn_Rel] and [cnw_red] give the first from a variable whose type has
    a weak head normal form, and REFLEXIVITY gives the second from the
    inductive type alone.  So [hProjTy] fails in every well formed environment
    that declares an inductive type, exactly as [hNoBlock] fails in every one
    that declares a constructor.

    Reflexivity used to be the rule [cd_Refl] and so cost nothing.  That rule
    is gone (design note of Conversion/PCUICAlgoConv.v, section 2), so the two
    lemmas below now take it as an argument.  It is [AlgoReflStatement] of
    Conversion/PCUICAlgoConvComplete.v, restated here because that file comes
    later in the build.  The refutation is thereby conditional on reflexivity
    of the algorithm, which is not a weakening of substance: reflexivity is a
    theorem of the system and of the reference, and the refutation would be
    worth nothing in a system where it failed. *)
Lemma ne_whnf_of_rel {Γ n A B s} :
  Σ ;;; Γ |- tRel n : A ->
  Σ ;;; Γ |- A : tSort s ->
  red_typed typing Σ Γ (tSort s) A B -> whnf Σ Γ B ->
  Σ ;;; Γ ⊢ tRel n ~W[Conv] tRel n ▹ B.
Proof using Type.
  intros hn hA r w.
  eapply cnw_red; [apply cn_Rel; exact hn|exact hA|exact r|exact w].
Qed.

Lemma conv_check_ind_refl
  (hRefl : forall Γ t A, Σ ;;; Γ |- t : A -> Σ ;;; Γ ⊢ t ≤A[Conv] t : A)
  {Γ i univ args s} :
  Σ ;;; Γ |- mkApps (tInd i univ) args : tSort s ->
  Σ ;;; Γ ⊢ mkApps (tInd i univ) args
       ≤A[Conv] mkApps (tInd i univ) args : tSort s.
Proof using Type.
  intro h. exact (hRefl _ _ _ h).
Qed.

Lemma proj_ty_refutes_from_data (h : ProjTyStatement)
  (hRefl : forall Γ t A, Σ ;;; Γ |- t : A -> Σ ;;; Γ ⊢ t ≤A[Conv] t : A)
  {Γ n A B s i univ args s'} :
  Σ ;;; Γ |- tRel n : A ->
  Σ ;;; Γ |- A : tSort s ->
  red_typed typing Σ Γ (tSort s) A B -> whnf Σ Γ B ->
  Σ ;;; Γ |- mkApps (tInd i univ) args : tSort s' ->
  False.
Proof using wfΣ.
  intros hn hA r w hind.
  exact (proj_ty_refutes h (ne_whnf_of_rel hn hA r w)
           (conv_check_ind_refl hRefl hind)).
Qed.

(** The repaired statement, and its cost.  Both substitutions are given as
    [subslet]s over one context, the pointwise comparison is the [All3] (O15)
    asks for, and the projection type is a type in that context, which is what
    [declared_projection] provides through [on_projection].  Then the residue
    is (O15) followed by (O8) at a sort, and nothing else.

    Stated at ONE universe instance.  The general case, where [cd_Ind] relates
    [univ] to [univ'] by [cmp_universe_instance] rather than by equality, needs
    Typing/PCUICUnivInstanceCongr.v on top; that is the second of the two gaps
    the (O15) note already records, and it is not a substitution lemma. *)
Definition ProjTySafeStatement :=
  forall Γ (i : inductive) univ args args' (pd : projection_body) c c' Γ' s,
    wf_local Σ Γ ->
    subslet Σ Γ (c :: List.rev args) Γ' ->
    subslet Σ Γ (c' :: List.rev args') Γ' ->
    All3 (fun a a' B => Σ ;;; Γ ⊢ a ≤S[Conv] a' : B)
         (c :: List.rev args) (c' :: List.rev args') (map decl_type Γ') ->
    Σ ;;; Γ ,,, Γ' |- pd.(proj_type)@[univ] : tSort s ->
    ∑ s', Σ ;;; Γ ⊢ subst0 (c :: List.rev args) pd.(proj_type)@[univ]
               ≤A[Conv] subst0 (c' :: List.rev args') pd.(proj_type)@[univ]
               : tSort s'.

Lemma proj_ty_safe_of_O15
  (hO15 : @SubstListCongruenceStatement cf)
  (hO8Ty : forall Γ pb A B s,
      wf_local Σ Γ -> Σ ;;; Γ ⊢ A ≤S[pb] B : tSort s ->
      Σ ;;; Γ ⊢ A ≤A[pb] B : tSort s) :
  ProjTySafeStatement.
Proof using wfΣ.
  intros Γ i univ args args' pd c c' Γ' s wfΓ hs hs' hall hT.
  exists s. apply hO8Ty; [exact wfΓ|].
  exact (hO15 Σ Γ Γ' _ _ _ _ wfΣ hs hs' hall hT).
Qed.

(* ========================================================================== *)
(** * 5.  [hAppTy] is not an open statement: it is derivable                  *)
(* ========================================================================== *)

Definition AppTyStatement :=
  forall Γ na A B na' A' B' a a' S,
    Σ ;;; Γ ⊢ tProd na A B ≤A[Conv] tProd na' A' B' : tSort S ->
    Σ ;;; Γ ⊢ a ≤A[Conv] a' : A ->
    ∑ s', Σ ;;; Γ ⊢ B {0 := a} ≤A[Conv] B' {0 := a'} : tSort s'.

(** Everything the proof needs is already named on the branch:
    [conv_check_tProd_inv] hands over the codomain comparison in the extended
    context, [cumulSpec0_subst0_sort] moves the two substituted terms on the
    declarative side, where it is unconditional, and (O8) restricted to types
    brings the result back.  The reflexive case needs the codomain to be
    sorted, which is [inversion_Prod_codom] of PCUICValidity.v, and the third
    case of the inversion, an irrelevant sort, is what [no_sort_at_sProp] is
    for.

    So [hAppTy] costs exactly [hO8Ty], the same price
    Conversion/PCUICAlgoConvSubst.v records for every algorithmic congruence.
    It is NOT a new gap, and its call site in [conv_sym_all] discards nothing:
    [IHt] supplies the type comparison it is applied to and [IHa] rebuilds the
    argument premise of [cn_App]. *)
Lemma app_ty_derivable
  (gaps : cumul_typing_gaps Σ)
  (hO3A : forall Γ pb t u A,
      Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A)
  (hO8Ty : forall Γ pb A B s,
      wf_local Σ Γ -> Σ ;;; Γ ⊢ A ≤S[pb] B : tSort s ->
      Σ ;;; Γ ⊢ A ≤A[pb] B : tSort s)
  (hSort : @no_sort_at_sProp cf Σ) :
  AppTyStatement.
Proof using wfΣ hrel.
  intros Γ na A B na' A' B' a a' S hP ha.
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ (hO3A _ _ _ _ _ ha))
    as [haty _].
  pose proof (wfΓ := typing_wf_local haty).
  destruct (conv_check_tProd_inv hP) as (v & r & w & disj).
  assert (ev : tProd na' A' B' = v)
    by exact (red_typed_whnf_eq (whnf_tProd _ _ _ _ _) r).
  subst v.
  destruct disj as [[eq | (na1 & A1 & B1 & s1 & s2 & eq & _ & _ & cB & _)] | hirr].
  - (* the two products are the same *)
    noconf eq.
    destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ (hO3A _ _ _ _ _ hP))
      as [hprod _].
    destruct (inversion_Prod_codom hprod) as [s2 hB].
    exists s2. apply hO8Ty; [exact wfΓ|].
    exact (cumulSpec0_subst0_sort gaps (cumul_Refl _ _ _ _ _ _ hB)
             (hO3A _ _ _ _ _ ha)).
  - (* they differ, and the codomain comparison is carried by [cd_Prod] *)
    noconf eq.
    exists s2. apply hO8Ty; [exact wfΓ|].
    exact (cumulSpec0_subst0_sort gaps (hO3A _ _ _ _ _ cB) (hO3A _ _ _ _ _ ha)).
  - exfalso. eapply sort_not_irrelevant_of_no_sort_at_sProp;
      [exact hSort|exact hirr].
Qed.

(* ========================================================================== *)
(** * 6.  [hEtaRecordSym]: sound, but only with the premise it does not carry *)
(* ========================================================================== *)

Definition EtaRecordSymStatement :=
  forall Γ (i : inductive) univ args (nargs k : nat)
         (pd : projection_body) t u,
    Σ ;;; Γ ⊢ tProj (mkProjection i nargs k) u
         ≤A[Conv] tProj (mkProjection i nargs k) t
         : subst0 (t :: List.rev args) pd.(proj_type)@[univ] ->
    Σ ;;; Γ ⊢ tProj (mkProjection i nargs k) u
         ≤A[Conv] tProj (mkProjection i nargs k) t
         : subst0 (u :: List.rev args) pd.(proj_type)@[univ].

(** Why the refutation of the two projection statements does not reach this
    one.  Its two indices are the SAME projection type under two
    substitutions differing only in the head, so choosing [pd.(proj_type)]
    moves premise and conclusion together: at [tRel 1] and beyond both sides
    read the same slot, and at [tRel 0] the premise reads [t] and the
    conclusion [u], both of which occur in the subjects and are therefore
    already constrained to be well typed record terms.  There is no slot the
    auditor can point at an unconstrained term.

    The [tRel 0] instance is the sharpest reading, and it is recorded here
    rather than as a refutation: the hypothesis turns "the left projection is
    compared at the right term" into "it is compared at the left term", so it
    forces [u] to be a type as soon as [t] is one.  Deriving a contradiction
    from that would need a term to be barred from having both a sort and an
    applied inductive as types, which is inversion of typing, and this branch
    has none. *)
Lemma eta_record_sym_forces_type (h : EtaRecordSymStatement)
  {Γ i nargs k t u} :
  Σ ;;; Γ ⊢ tProj (mkProjection i nargs k) u
       ≤A[Conv] tProj (mkProjection i nargs k) t : t ->
  ∑ s, Σ ;;; Γ |- u : tSort s.
Proof using Type.
  intro hp.
  pose proof (h Γ i [] [] nargs k (audit_body (tRel 0)) t u) as h'.
  simpl in h'. rewrite !lift0_id in h'.
  exact (cc_index_typed (h' hp)).
Qed.

(** ** The usable form

    The premise the parked statement lacks is a comparison of [t] with [u] at
    the record type.  With it, the two indices are one substitution apart in
    the head slot, so [cumulSpec0_subst0_sort] compares them declaratively,
    (O8) at a sort makes that comparison algorithmic and (O4) moves the
    projection comparison along it.  No symmetry is used, so discharging this
    inside [conv_sym_all] is not circular. *)
Lemma eta_record_sym_usable
  (gaps : cumul_typing_gaps Σ)
  (hO3A : forall Γ pb t u A,
      Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A)
  (hO8Ty : forall Γ pb A B s,
      wf_local Σ Γ -> Σ ;;; Γ ⊢ A ≤S[pb] B : tSort s ->
      Σ ;;; Γ ⊢ A ≤A[pb] B : tSort s)
  (hO4 : forall Γ pb t u A B s,
      Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ |- B : tSort s ->
      Σ ;;; Γ ⊢ A ≤A[Cumul] B : tSort s -> Σ ;;; Γ ⊢ t ≤A[pb] u : B)
  {Γ ind univ args nargs k pd t u na s} :
  Σ ;;; Γ ,, vass na (mkApps (tInd ind univ) args)
     |- subst (List.rev args) 1 pd.(proj_type)@[univ] : tSort s ->
  Σ ;;; Γ ⊢ t ≤A[Conv] u : mkApps (tInd ind univ) args ->
  Σ ;;; Γ ⊢ tProj (mkProjection ind nargs k) u
       ≤A[Conv] tProj (mkProjection ind nargs k) t
       : subst0 (t :: List.rev args) pd.(proj_type)@[univ] ->
  Σ ;;; Γ ⊢ tProj (mkProjection ind nargs k) u
       ≤A[Conv] tProj (mkProjection ind nargs k) t
       : subst0 (u :: List.rev args) pd.(proj_type)@[univ].
Proof using wfΣ.
  intros hX htu hpr.
  assert (eX : forall w : term,
             subst0 (w :: List.rev args) pd.(proj_type)@[univ]
             = (subst (List.rev args) 1 pd.(proj_type)@[univ]) {0 := w}).
  { intro w.
    change (w :: List.rev args) with ([w] ++ List.rev args).
    rewrite subst_app_simpl. reflexivity. }
  rewrite (eX t) in hpr. rewrite (eX u).
  destruct (wf_local_vass_inv (typing_wf_local hX)) as [wfΓ _].
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ (hO3A _ _ _ _ _ htu))
    as [_ huty].
  eapply hO4.
  - exact hpr.
  - exact (substitution0 (Σ := Σ) hX huty).
  - apply conv_check_conv_cumul.
    apply hO8Ty; [exact wfΓ|].
    exact (cumulSpec0_subst0_sort gaps (cumul_Refl _ _ _ _ _ _ hX)
             (hO3A _ _ _ _ _ htu)).
Qed.

(** And the missing premise is free at the call site: it is [cd_eta_record]
    rebuilt from the very hypotheses the case introduces, lifted to the
    checking layer by [conv_check_of_whnf].  The type of the record is a type
    by validity, which [conv_sym_all] already assumes as [validity_gaps]. *)
Lemma eta_record_conv_check
  {Γ pb t u p mdecl idecl cdecl pdecl univ args s} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  #|args| = mdecl.(ind_npars) ->
  Σ ;;; Γ |- mkApps (tInd p.(proj_ind) univ) args : tSort s ->
  Σ ;;; Γ |- t : mkApps (tInd p.(proj_ind) univ) args ->
  Σ ;;; Γ |- u : mkApps (tInd p.(proj_ind) univ) args ->
  whnf Σ Γ t -> whnf Σ Γ u ->
  Alli (fun i pd =>
          Σ ;;; Γ ⊢ tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) t
               ≤A[Conv] tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) u
               : subst0 (t :: List.rev args) pd.(proj_type)@[univ])
       0 idecl.(ind_projs) ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : mkApps (tInd p.(proj_ind) univ) args.
Proof using Type.
  intros hd hlen hA ht hu wt wu a.
  eapply conv_check_of_whnf;
    [exact hA|apply whnf_tInd|exact ht|exact wt|exact hu|exact wu|].
  eapply cd_eta_record; eassumption.
Qed.

End SubstAudit.

(* ========================================================================== *)
(** * 7.  The transcription                                                   *)
(*                                                                            *)
(*  [ProjTypesStatement] above was a transcription of a hypothesis declared in *)
(*  Conversion/PCUICAlgoConvType.v, and this section used to close the gap     *)
(*  between the two by feeding the uniform form of [ProjTypesStatement] to     *)
(*  [algo_type_conversion] in the [hProjTypes] slot, which type checks only if *)
(*  the two agree.                                                            *)
(*                                                                            *)
(*  That check is GONE because its subject is gone: TO_REVIEW.md section 58's  *)
(*  first action has been carried out, [hProjTypes] is deleted from (O4), and  *)
(*  the [cd_eta_record] case is now closed inside the induction from its own   *)
(*  induction hypothesis by [alli_proj_types_move] above.  There is no slot    *)
(*  left to feed.  Dropping the check also lets the dependency run the right   *)
(*  way round: this file is now BELOW Conversion/PCUICAlgoConvType.v and       *)
(*  Conversion/PCUICAlgoConvSym.v, both of which import it for the repaired    *)
(*  forms.  [proj_types_uniform_refutes] below is unaffected, and records what *)
(*  the deleted hypothesis actually said.                                     *)
(*                                                                            *)
(*  The three (O5) statements are transcribed the same way, from the [Context] *)
(*  declarations of Conversion/PCUICAlgoConvSym.v; [hAppTy], [hProjTy] and     *)
(*  [hEtaRecordSym] are deleted there too, for the repaired forms of section 5 *)
(*  and section 6 above.                                                      *)
(* ========================================================================== *)

(** And the refutation at that uniform form: (O4)'s [cd_eta_record] case is
    vacuous in every well formed environment, not just in one. *)
Lemma proj_types_uniform_refutes {cf}
  (h : forall Σ : global_env_ext, wf Σ -> @ProjTypesStatement cf Σ)
  (Σ : global_env_ext) (wfΣ : wf Σ) Γ i nargs k pb t u X :
  Σ ;;; Γ ⊢ tProj (mkProjection i nargs k) t
       ≤A[pb] tProj (mkProjection i nargs k) u : X ->
  False.
Proof.
  exact (@proj_types_refutes cf Σ wfΣ (h Σ wfΣ) Γ i nargs k pb t u X).
Qed.
