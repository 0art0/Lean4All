(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICSigmaCalculus
     PCUICWeakeningEnv.
From MetaRocq.PCUIC Require Export PCUICGuardCorrectSpec.

(** * The laws of the obligations of a guard

    A guard checker gives, besides the guard, the obligations [type_Fix]
    and [cumul_Fix] ask to be typed for a guarded block
    ([PCUICGuard.guard_obligations]).  The metatheory moves
    typing derivations between environments and along substitutions, so it
    needs the obligations of a guarded block to move along: they are the
    same in an environment that declares the same inductive blocks, in the
    environment that completes an arities environment, and they commute
    with universe instantiation, instantiation and renaming.  The last three
    are asked for guarded blocks whose obligations are typed, which is what
    the typing rules have in hand.  A guard without obligations satisfies them
    all by [reflexivity].  The class is a field of
    [PCUICGuardSpecification.GuardCheckerCorrect]. *)

(** The two environments declare the same inductive blocks (the second may
    declare more). *)
Definition inductive_lookup_agree (Σ Σ' : global_env) : Prop :=
  forall kn m, lookup_env Σ kn = Some (InductiveDecl m) -> lookup_env Σ' kn = Some (InductiveDecl m).

(** ** Raising the type of a definition (TO_REVIEW note 37)

    [raise_rarg n s t] lifts the domain of the product of [t] at depth [n]
    (the outermost being at depth 0) to the sort [s], and sets the codomain
    sorts of the products around it to [s]: the type of a definition whose
    recursive argument is at [n], read at the larger sort [s].  The lift sits
    in a domain, so the conclusion of the type keeps its head (which
    [wf_fixpoint] and [wf_cofixpoint] inspect), and the result is the lift of
    [t] up to [cumul_up_Prod] and [cumul_up_dom].  The products around the
    raised one must have the relevance of [s]; [None] when they do not, or
    when [t] has fewer than [S n] products in head position. *)
Fixpoint raise_rarg (n : nat) (s : sort) (t : term) : option term :=
  match t with
  | tProd na sA sB A B =>
    match n with
    | 0 => Some (tProd na s sB (tUp sA s A) B)
    | S n =>
      if Bool.eqb (Sort.is_propositional sB) (Sort.is_propositional s) then
        option_map (tProd na sA s A) (raise_rarg n s B)
      else None
    end
  | _ => None
  end.

(** A definition raised to the sort [s]: same name, body and recursive
    argument, its type raised at its recursive argument. *)
Definition raise_def (s : sort) (d : def sort term) : option (def sort term) :=
  option_map (fun ty => {| dname := d.(dname); dtype := ty; dbody := d.(dbody);
                           rarg := d.(rarg); dsort := s |})
    (raise_rarg d.(rarg) s d.(dtype)).

(** [mfix'] is [mfix] with some of its definitions raised. *)
Definition raised_mfix (mfix mfix' : mfixpoint) : Prop :=
  Forall2 (fun d d' => d' = d \/ exists s, raise_def s d = Some d') mfix mfix'.

Class GuardObligationsCorrect `{checker_flags} {gc : GuardChecker} :=
{
  guard_obligations_lookups (Σ Σ' : global_env_ext) Γ mfix :
    inductive_lookup_agree Σ.1 Σ'.1 -> fix_guard Σ Γ mfix ->
    guard_obligations Σ' mfix = guard_obligations Σ mfix ;

  guard_obligations_complete (Σ : global_env_ext) kn md Γ mfix :
    declared_minductive Σ kn md -> fix_guard (arities_env Σ kn md) Γ mfix ->
    guard_obligations Σ mfix = guard_obligations (arities_env Σ kn md) mfix ;

  guard_obligations_arities_swap (Σ : global_env_ext) kn md md' Γ mfix :
    fix_guard (arities_env Σ kn md) Γ mfix ->
    guard_obligations (arities_env Σ kn md') mfix = guard_obligations (arities_env Σ kn md) mfix ;

  guard_obligations_subst_instance (Σ : global_env_ext) Γ mfix u univs :
    fix_guard Σ Γ mfix ->
    All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
    guard_obligations (Σ.1, univs) (subst_instance_mfix mfix u) =
      map (si_ob u) (guard_obligations Σ mfix) ;

  guard_obligations_inst {pc : PositivityCriterion} (Σ : global_env_ext) {wfΣ : wf Σ} Γ mfix σ :
    fix_guard Σ Γ mfix ->
    All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
    guard_obligations Σ (inst_mfix mfix σ) = map (inst_ob σ) (guard_obligations Σ mfix) ;

  guard_obligations_rename {pc : PositivityCriterion} (Σ : global_env_ext) {wfΣ : wf Σ} Γ mfix f :
    fix_guard Σ Γ mfix ->
    All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
    guard_obligations Σ (rename_mfix mfix f) = map (inst_ob (ren f)) (guard_obligations Σ mfix) ;

  (* Raising the types of a guarded block keeps its obligations
     (TO_REVIEW note 37); the guard itself is kept by
     [guard_term_reannotation], the raise keeping the skeleton. *)
  guard_obligations_raise (Σ : global_env_ext) Γ mfix mfix' :
    fix_guard Σ Γ mfix -> raised_mfix mfix mfix' ->
    guard_obligations Σ mfix' = guard_obligations Σ mfix ;
}.

(** ** Consequences, in the shape the typing proofs use *)

Section Obligations.
Context `{checker_flags} {gc : GuardChecker} {goc : GuardObligationsCorrect}.

Lemma inductive_lookup_agree_of (Σ Σ' : global_env) :
  lookup_agree Σ Σ' -> inductive_lookup_agree Σ Σ'.
Proof. intros [_ hl _ _] kn m. apply hl. Qed.

Lemma fix_obligation_list_agree (Σ Σ' : global_env_ext) Γ mfix :
  lookup_agree Σ.1 Σ'.1 -> fix_guard Σ Γ mfix ->
  guard_obligations Σ' mfix = guard_obligations Σ mfix.
Proof. intros hag. apply guard_obligations_lookups, inductive_lookup_agree_of, hag. Qed.

(** A block guarded in the arities environment has the same obligations once
    the block is completed. *)
Lemma fix_obligations_All_arities {P : fix_obligation -> Type}
    (Σ : global_env_ext) kn md Γ mfix :
  declared_minductive Σ kn md ->
  fix_guard (arities_env Σ kn md) Γ mfix ->
  All P (guard_obligations (arities_env Σ kn md) mfix) ->
  All P (guard_obligations Σ mfix).
Proof. intros hd h hall. rw (guard_obligations_complete Σ kn md Γ mfix hd h) //. Qed.

Lemma fix_obligations_All_arities_swap {P : fix_obligation -> Type}
    (Σ : global_env_ext) kn md md' Γ mfix :
  fix_guard (arities_env Σ kn md) Γ mfix ->
  All P (guard_obligations (arities_env Σ kn md) mfix) ->
  All P (guard_obligations (arities_env Σ kn md') mfix).
Proof. intros h hall. rw (guard_obligations_arities_swap Σ kn md md' Γ mfix h) //. Qed.

(** The typings of the obligations a block has move to the obligations of
    the instantiated block; [obligations_typed] closes the premise that the
    hypotheses at hand type them. *)
Lemma fix_obligations_All_si (Σ : global_env_ext) Γ mfix u univs
    {P Q : fix_obligation -> Type} :
  fix_guard Σ Γ mfix ->
  All P (guard_obligations Σ mfix) ->
  (forall ob, P ob -> Q (si_ob u ob)) ->
  (forall ob, P ob -> on_obligation (typing Σ) Γ ob) ->
  All Q (guard_obligations ((Σ.1, univs) : global_env_ext) (subst_instance_mfix mfix u)).
Proof.
  intros h hP hPQ hty. rw (guard_obligations_subst_instance Σ Γ mfix u univs h (All_impl hP hty)).
  apply All_map. eapply All_impl; [exact hP|exact hPQ].
Qed.

Lemma fix_obligations_All_inst {pc : PositivityCriterion} (Σ : global_env_ext) (wfΣ : wf Σ) Γ mfix σ
    {P Q : fix_obligation -> Type} :
  fix_guard Σ Γ mfix ->
  All P (guard_obligations Σ mfix) ->
  (forall ob, P ob -> Q (inst_ob σ ob)) ->
  (forall ob, P ob -> on_obligation (typing Σ) Γ ob) ->
  All Q (guard_obligations Σ (inst_mfix mfix σ)).
Proof.
  intros h hP hPQ hty. rw (guard_obligations_inst Σ Γ mfix σ h (All_impl hP hty)).
  apply All_map. eapply All_impl; [exact hP|exact hPQ].
Qed.

Lemma fix_obligations_All_rename {pc : PositivityCriterion} (Σ : global_env_ext) (wfΣ : wf Σ) Γ mfix f
    {P Q : fix_obligation -> Type} :
  fix_guard Σ Γ mfix ->
  All P (guard_obligations Σ mfix) ->
  (forall ob, P ob -> Q (inst_ob (ren f) ob)) ->
  (forall ob, P ob -> on_obligation (typing Σ) Γ ob) ->
  All Q (guard_obligations Σ (rename_mfix mfix f)).
Proof.
  intros h hP hPQ hty. rw (guard_obligations_rename Σ Γ mfix f h (All_impl hP hty)).
  apply All_map. eapply All_impl; [exact hP|exact hPQ].
Qed.

End Obligations.

(** Closes the premise [forall ob, P ob -> on_obligation (typing Σ) Γ ob] of
    the lemmas above, [P ob] being the typings of the obligation, possibly
    paired with induction hypotheses. *)
Ltac obligations_typed :=
  let h := fresh "h" in
  intros ? h; cbv beta in h;
  first [exact h | exact (fst (fst h), fst (snd h)) | exact (fst h, snd h)].
