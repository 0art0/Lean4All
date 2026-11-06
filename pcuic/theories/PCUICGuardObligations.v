(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICClosed PCUICTyping PCUICSigmaCalculus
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
    recursive argument is at [n], read at the larger sort [s].  The result is
    the lift of [t] up to [cumul_up_Prod] and [cumul_up_dom].  The lift sits
    in the domain of the recursive argument, which [wf_fixpoint] reads: its
    [check_one_fix] strips the lifts at the head of that domain before
    matching the inductive, so the raise keeps [wf_fixpoint]
    ([wf_fixpoint_raised]).  The conclusion of the type is unchanged, so
    [wf_cofixpoint], which reads it through lifts too, is kept as well
    ([wf_cofixpoint_raised]).  The products around the
    raised one must have the relevance of [s]; [None] when they do not, or
    when [t] has fewer than [S n] products in head position.  A let-in
    before the recursive argument is crossed without counting it, as
    [check_one_fix] smashes it away: it is kept, and the type annotation of
    its body becomes [tSort s].  The let reads no relevance (the structural
    guard stops at it), so no relevance check is made there; the typing of
    the let gives the relevance of its body's sort. *)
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
  | tLetIn na sb b B u _ =>
    option_map (fun u' => tLetIn na sb b B u' (tSort s)) (raise_rarg n s u)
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

(** *** A raise keeps [wf_fixpoint] and [wf_cofixpoint] *)

(** The domain of the product of [t] at depth [n]. *)
Fixpoint prod_domain (n : nat) (t : term) {struct t} : option term :=
  match t with
  | tProd _ _ _ A B => match n with 0 => Some A | S n => prod_domain n B end
  | tLetIn _ _ b _ u _ => option_map (subst [b] n) (prod_domain n u)
  | _ => None
  end.

(** The [n]-th declaration of the reversed context, substituted. *)
Lemma nth_error_rev_subst_context s k (Γ : context) n :
  nth_error (List.rev (subst_context s k Γ)) n =
  option_map (map_decl (subst s (n + k))) (nth_error (List.rev Γ) n).
Proof.
  rewrite /subst_context /fold_context_k List.rev_involutive nth_error_mapi. reflexivity.
Qed.
Lemma prod_domain_telescope n t A :
  prod_domain n t = Some A ->
  option_map decl_type
    (nth_error (List.rev (smash_context [] (decompose_prod_assum [] t).1)) n) = Some A.
Proof.
  induction t in n, A |- *; intros h; simpl in h; try discriminate.
  - rename t2 into B. cbn [decompose_prod_assum]. rewrite (decompose_prod_assum_ctx [_] B).
    destruct (decompose_prod_assum [] B) as [c r] eqn:e. cbn [fst].
    rewrite /app_context /snoc smash_context_app_ass List.rev_app_distr.
    destruct n as [|n]; cbn.
    + congruence.
    + specialize (IHt2 n _ h). exact IHt2.
  - rename t1 into b, t3 into u.
    destruct (prod_domain n u) as [A0|] eqn:e; cbn in h; [|discriminate].
    injection h as <-. specialize (IHt3 n _ e).
    cbn [decompose_prod_assum]. rewrite (decompose_prod_assum_ctx [_] u).
    destruct (decompose_prod_assum [] u) as [c r]. cbn [fst] in IHt3 |- *.
    rewrite /app_context /snoc smash_context_app_def.
    rewrite -(subst_context_nil [b] (0 + #|c|)) smash_context_subst.
    rewrite nth_error_rev_subst_context Nat.add_0_r.
    destruct (nth_error (List.rev (smash_context [] c)) n); cbn in IHt3 |- *; [|discriminate].
    now injection IHt3 as <-.
Qed.
Lemma raise_rarg_domain n s t t' :
  raise_rarg n s t = Some t' ->
  ∑ A sA, prod_domain n t = Some A × prod_domain n t' = Some (tUp sA s A).
Proof.
  induction t in n, t' |- *; intros h; try (destruct n; simpl in h; discriminate).
  - rename t1 into A, t2 into B. revert h. destruct n as [|n]; simpl.
    + intros [= <-]. eexists _, _; split; reflexivity.
    + destruct Bool.eqb; [|discriminate].
      destruct (raise_rarg n s B) as [B'|] eqn:e; cbn; [|discriminate].
      intros [= <-]. exact (IHt2 n B' e).
  - revert h. cbn [raise_rarg].
    destruct (raise_rarg n s t3) as [u'|] eqn:e; cbn; [|discriminate].
    intros [= <-]. destruct (IHt3 n u' e) as [A [sA [h1 h2]]].
    exists (subst [t1] n A), sA. cbn [prod_domain]. rewrite h1 h2. split; reflexivity.
Qed.
Lemma raise_rarg_conclusion n s t t' Γ Γ' :
  raise_rarg n s t = Some t' ->
  (decompose_prod_assum Γ t').2 = (decompose_prod_assum Γ' t).2.
Proof.
  induction t in n, t', Γ, Γ' |- *; intros h; try (destruct n; simpl in h; discriminate).
  revert h. destruct n as [|n]; simpl.
  - intros [= <-]. cbn [decompose_prod_assum].
    rewrite (decompose_prod_assum_ctx (Γ ,, _)) (decompose_prod_assum_ctx (Γ' ,, _)).
    now destruct decompose_prod_assum.
  - destruct Bool.eqb; [|discriminate].
    destruct (raise_rarg n s t2) as [B'|] eqn:e; cbn; [|discriminate].
    intros [= <-]. cbn [decompose_prod_assum]. exact (IHt2 _ _ _ _ e).
  - revert h. cbn [raise_rarg].
    destruct (raise_rarg n s t3) as [u'|] eqn:e; cbn; [|discriminate].
    intros [= <-]. cbn [decompose_prod_assum]. exact (IHt3 _ _ _ _ e).
Qed.
Lemma check_one_fix_raise s d d' :
  raise_def s d = Some d' -> check_one_fix d' = check_one_fix d.
Proof.
  unfold raise_def. destruct (raise_rarg d.(rarg) s d.(dtype)) as [t'|] eqn:e;
    cbn; [|discriminate]. intros [= <-].
  destruct (raise_rarg_domain _ _ _ _ e) as [A [sA [hA hA']]].
  pose proof (prod_domain_telescope _ _ _ hA) as l.
  pose proof (prod_domain_telescope _ _ _ hA') as l'.
  destruct d as [na ty b arg ds]; cbn in *.
  destruct (decompose_prod_assum [] ty) as [c r].
  destruct (decompose_prod_assum [] t') as [c' r']. cbn in l, l' |- *.
  destruct (nth_error (List.rev (smash_context [] c)) arg) as [x|]; [|discriminate].
  destruct (nth_error (List.rev (smash_context [] c')) arg) as [x'|]; [|discriminate].
  cbn in l, l'. injection l as ->. injection l' as ->. cbn. reflexivity.
Qed.

Lemma check_one_cofix_raise s d d' :
  raise_def s d = Some d' -> check_one_cofix d' = check_one_cofix d.
Proof.
  unfold raise_def. destruct (raise_rarg d.(rarg) s d.(dtype)) as [t'|] eqn:e;
    cbn; [|discriminate]. intros [= <-].
  pose proof (raise_rarg_conclusion _ _ _ _ [] [] e) as same.
  destruct d as [na ty b arg ds]; cbn in *.
  destruct (decompose_prod_assum [] ty), (decompose_prod_assum [] t').
  cbn in same |- *. now subst.
Qed.

Lemma raised_mfix_map {A} (f : def sort term -> A) mfix mfix' :
  (forall s d d', raise_def s d = Some d' -> f d' = f d) ->
  raised_mfix mfix mfix' -> map f mfix' = map f mfix.
Proof.
  intros hf r. induction r as [|d d' l l' h r IH]; cbn; [reflexivity|].
  rewrite IH. f_equal. destruct h as [->|[s h]]; [reflexivity|exact (hf _ _ _ h)].
Qed.

Lemma raised_mfix_forallb (f : def sort term -> bool) mfix mfix' :
  (forall s d d', raise_def s d = Some d' -> f d' = f d) ->
  raised_mfix mfix mfix' -> forallb f mfix' = forallb f mfix.
Proof.
  intros hf r. induction r as [|d d' l l' h r IH]; cbn; [reflexivity|].
  rewrite IH. f_equal. destruct h as [->|[s h]]; [reflexivity|exact (hf _ _ _ h)].
Qed.

Lemma wf_fixpoint_raised Σ mfix mfix' :
  wf_fixpoint Σ mfix -> raised_mfix mfix mfix' -> wf_fixpoint Σ mfix'.
Proof.
  intros wf r. unfold wf_fixpoint, wf_fixpoint_gen in *.
  rewrite (raised_mfix_forallb (isLambda ∘ dbody) mfix mfix').
  { intros s d d'. unfold raise_def. destruct raise_rarg; cbn; [|discriminate].
    now intros [= <-]. }
  { exact r. }
  now rewrite (raised_mfix_map _ _ _ check_one_fix_raise r).
Qed.

Lemma wf_cofixpoint_raised Σ mfix mfix' :
  wf_cofixpoint Σ mfix -> raised_mfix mfix mfix' -> wf_cofixpoint Σ mfix'.
Proof.
  intros wf r. unfold wf_cofixpoint, wf_cofixpoint_gen in *.
  now rewrite (raised_mfix_map _ _ _ check_one_cofix_raise r).
Qed.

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
