(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4 (run 135): the fitness of the moved parameters
    from membership in the target

    [ni_sub] for the [_np] source realization must recover, from an element
    of the target family, that the moved non-uniform parameters [Gs] fit
    the leading captures [Cap].  The target body carries them as its first
    [ncap] result indices, read back by the captures ([capix_val]).  So the
    first [ncap] fields of any constructor value of the target family at
    [Bs ++ (Gs ++ Is)] are [Gs] and satisfy [Cap]: [cap_fit_of_fits],
    [cap_fit_of_mem].
    Additive: nothing existing is edited.  No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelInterp ModelTelescope ModelInductive.
From MetaRocq.SetModel Require Import ModelNestedTauCapNp.

Set Default Goal Selector "!".

Module ModelNestedTauGsFitNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauCapNp.ModelNestedTauCapNp Z C.
Import L.

Module TauGsFitNp.

Lemma eqS_nat_eq (n m : nat) : n ≡ m -> n = m.
Proof.
  intros e. destruct (Nat.eq_dec n m) as [h|h]; [exact h|].
  have hb := transpS (fun x => if Nat.eqb n x then TrueS else FalseS) e
               ltac:(cbn; rw Nat.eqb_refl; exact ttS).
  cbn in hb. rw (proj2 (Nat.eqb_neq n m) h) in hb. destruct hb.
Qed.

Lemma context_assumptions_none (T : context) :
  Forall (fun d => d.(decl_body) = None) T -> context_assumptions T = #|T|.
Proof. induction 1 as [|d T e _ IH]; [reflexivity|]. cbn. now rewrite e IH. Qed.

Lemma map_eqS_all' {A} (f f' : A -> ZFSet) l : (forall a, f a ≡ f' a) -> map f l ≡ map f' l.
Proof. intros h. apply map_eqS. induction l as [|a l IH]; [exact All_nil|exact (All_cons (box (h a)) IH)]. Qed.

(** The constructor-level statement. *)
Lemma cap_fit_of_fits g w mt bt (Cap : context) ncap pv Gs Is k bs
  (Cap_none : Forall (fun d => d.(decl_body) = None) Cap) (Cap_length : #|Cap| = ncap) (Gs_length : #|Gs| = ncap)
  (cap_shape : forall k t, nth_error bt.(ind_ctors) k = Some t -> firstn ncap (List.rev t.(cstr_args)) = Cap)
  (capix_val : forall k t, nth_error bt.(ind_ctors) k = Some t -> forall gv rv, #|gv| = ncap ->
    map (interp g w (tenv g w (skipn ncap (List.rev t.(cstr_args))) (tenv g w Cap (penv g w mt pv) gv) rv))
      (firstn ncap t.(cstr_indices)) ≡ gv)
  (sshape : forall k t, nth_error bt.(ind_ctors) k = Some t -> #|Cap| <= #|t.(cstr_args)| ->
    context_assumptions t.(cstr_args) = #|t.(cstr_args)|) :
  (forall k t, nth_error bt.(ind_ctors) k = Some t -> ncap <= #|t.(cstr_args)|) ->
  ctor_fits g w mt bt pv (Gs ++ Is) k bs -> tsat g w Cap (penv g w mt pv) Gs.
Proof.
  intros hle. rewrite /ctor_fits. destruct (nth_error (ind_ctors bt) k) as [t|] eqn:ht; [|intros []].
  intros [hbs [hsat hidx]].
  have hl := eqS_nat_eq _ _ hbs. rewrite (sshape _ _ ht ltac:(rewrite Cap_length; exact (hle _ _ ht))) in hl.
  have hn := hle _ _ ht.
  have esp : List.rev t.(cstr_args) = Cap ++ skipn ncap (List.rev t.(cstr_args)).
  { rewrite -(cap_shape _ _ ht). symmetry. apply firstn_skipn. }
  have ca : context_assumptions Cap = ncap by rewrite context_assumptions_none // Cap_length.
  rw /ctel esp in hsat. destruct (fstS (tsat_app _ _ _ _ _ _) hsat) as [h1 _].
  set gv := firstn ncap bs.
  have hgv : #|gv| = ncap by rewrite /gv length_firstn hl; lia.
  have e0 : bs = gv ++ skipn ncap bs by rewrite /gv firstn_skipn.
  rw e0 in h1.
  have h1' := tsat_args_app g w Cap (penv g w mt pv) gv (skipn ncap bs) ltac:(rewrite ca hgv; lia) h1.
  refine (transpS (tsat g w Cap (penv g w mt pv)) _ h1').
  have hc := capix_val _ _ ht gv (skipn ncap bs) hgv.
  rw /cindices /ctel in hidx.
  have fa : firstn ncap (Gs ++ Is) = Gs.
  { rewrite firstn_app Gs_length Nat.sub_diag firstn_O app_nil_r. apply firstn_all2. lia. }
  have e2 := fequal (firstn ncap) hidx. rw fa firstn_map in e2.
  refine (trans (sym hc) (trans _ e2)).
  apply map_eqS_all'. intros x. apply interp_ext. intros j.
  set R := skipn ncap (List.rev (cstr_args t)) in esp |- *. rewrite esp. refine (trans _ (sym (tenv_app _ _ _ _ _ _ j))). rewrite ca.
  apply tenv_ext. intros j'. rewrite -(firstn_skipn ncap bs).
  apply sym. apply tenv_args_app. rewrite ca hgv. lia.
Qed.

(** The membership-level statement: an element of the target family at
    [pv ++ (Gs ++ Is)] witnesses that [Gs] fits the captures. *)
Lemma cap_fit_of_mem g mt bt u v (Cap : context) ncap pv Gs Is x
  (Cap_none : Forall (fun d => d.(decl_body) = None) Cap) (Cap_length : #|Cap| = ncap) (Gs_length : #|Gs| = ncap)
  (pv_length : #|pv| = mt.(ind_npars))
  (cap_shape : forall k t, nth_error bt.(ind_ctors) k = Some t -> firstn ncap (List.rev t.(cstr_args)) = Cap)
  (capix_val : forall k t, nth_error bt.(ind_ctors) k = Some t -> forall gv rv, #|gv| = ncap ->
    map (interp g (subst_instance_valuation u v) (tenv g (subst_instance_valuation u v) (skipn ncap (List.rev t.(cstr_args)))
      (tenv g (subst_instance_valuation u v) Cap (penv g (subst_instance_valuation u v) mt pv) gv) rv))
      (firstn ncap t.(cstr_indices)) ≡ gv)
  (sshape : forall k t, nth_error bt.(ind_ctors) k = Some t -> #|Cap| <= #|t.(cstr_args)| ->
    context_assumptions t.(cstr_args) = #|t.(cstr_args)|)
  (hle : forall k t, nth_error bt.(ind_ctors) k = Some t -> ncap <= #|t.(cstr_args)|) :
  x ∈ ind_sem g mt bt u v (pv ++ (Gs ++ Is)) -> tsat g (subst_instance_valuation u v) Cap (penv g (subst_instance_valuation u v) mt pv) Gs.
Proof.
  intros hx. destruct (ind_sem_elim g mt bt u v pv (Gs ++ Is) x pv_length hx) as [k [bs [_ hf]]].
  exact (cap_fit_of_fits g _ mt bt Cap ncap pv Gs Is k bs Cap_none Cap_length Gs_length cap_shape capix_val sshape hle hf).
Qed.

End TauGsFitNp.
End ModelNestedTauGsFitNp.
