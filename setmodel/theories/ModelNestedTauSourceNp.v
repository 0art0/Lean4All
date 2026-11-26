(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4 (run 133): the τ realisation of a source body
    with non-uniform parameters

    The twin of [tau_source_realization] ([ModelNestedTauCopy.v], Section
    [TSource]) for a source body [b] of a block [md] whose last [ncap]
    parameters are not uniform.  In the compiled block these parameters are
    leading captures of every constructor of the compiled body [bt]
    (telescope [Cap], all fields fixed) and leading result indices
    ([capix_val]); τ erases them ([caps i = ncap]).  The source is read at
    the parameters [As0 ++ Gs], the compiled body at the indices [Gs ++ Is].
    The old theorem is the case [ncap = 0] (not restated).

    Additive: nothing existing is edited.  No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd
  ModelNestedTau ModelNestedTauCopy ModelNestedTauNewIndG.

Set Default Goal Selector "!".

Module ModelNestedTauSourceNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauNewIndG.ModelNestedTauNewIndG Z C.
Import L.
Import Tau.
Import TauCopy.

Module TauSourceNp.

(** All-fixed telescopes: τ is the identity on them. *)
Lemma tau_fields_fixed_inv {cf : checker_flags} g kn md sel u v P (T : context) :
 Forall (fun d => d.(decl_body) = None) T -> forall q E vs vs',
 (forall q' d, nth_error T q' = Some d ->
    classify_ifield kn sel (abstract_instance md.(ind_universes)) md.(ind_npars) (q' + q) d.(decl_type) = ik_fixed) ->
 tau_fields g kn md sel u v P q E T vs vs' ->
 (#|vs| ≡ #|T| ∧ vs' ≡ vs) ∧ tsat g (subst_instance_valuation u v) T E vs.
Proof.
 induction 1 as [|d T body _ IH]; intros q E vs vs' hfix h.
 - destruct vs; destruct vs'; cbn in h; try (destruct h; fail). split; [split; reflexivity|constructor].
 - destruct vs as [|a vs]; destruct vs' as [|a' vs']; cbn in h; try (destruct h; fail).
   destruct h as [hf hr].
   have e0 := hfix 0 d eq_refl. cbn in e0. unfold tau_field in hf. rewrite e0 in hf. destruct hf as [ha ea].
   have hfix' : forall q' d', nth_error T q' = Some d' ->
     classify_ifield kn sel (abstract_instance md.(ind_universes)) md.(ind_npars) (q' + S q) d'.(decl_type) = ik_fixed.
   { intros q' d' e. rewrite Nat.add_succ_r. exact (hfix (S q') d' e). }
   destruct (IH (S q) (scons a E) vs vs' hfix' hr) as [[hl hv] hs].
   split; [split; [exact (fequal S hl)|exact (trans (fequal (fun l => a' :: l) hv) (fequal (fun x => x :: vs) ea))]|].
   cbn. rewrite body. cbn. split; [exact ha|exact hs].
Qed.

Lemma tau_fields_fixed_intro {cf : checker_flags} g kn md sel u v P (T : context) :
 Forall (fun d => d.(decl_body) = None) T -> forall q E vs,
 (forall q' d, nth_error T q' = Some d ->
    classify_ifield kn sel (abstract_instance md.(ind_universes)) md.(ind_npars) (q' + q) d.(decl_type) = ik_fixed) ->
 #|vs| = #|T| -> tsat g (subst_instance_valuation u v) T E vs ->
 tau_fields g kn md sel u v P q E T vs vs.
Proof.
 induction 1 as [|d T body _ IH]; intros q E vs hfix hl hs.
 - destruct vs; [constructor|discriminate].
 - destruct vs as [|a vs]; [discriminate|]. cbn in hs. rewrite body in hs. cbn in hs. destruct hs as [ha hs].
   have e0 := hfix 0 d eq_refl. cbn in e0. cbn. split.
   + unfold tau_field. rewrite e0. split; [exact ha|reflexivity].
   + apply IH; [|now injection hl|exact hs].
     intros q' d' e. rewrite Nat.add_succ_r. exact (hfix (S q') d' e).
Qed.

Lemma app_eqS_split {A} (l1 l2 l1' l2' : list A) : #|l1| = #|l1'| -> l1 ++ l2 ≡ l1' ++ l2' -> l1 ≡ l1' ∧ l2 ≡ l2'.
Proof.
 intros hl e. split.
 - have e1 := fequal (firstn #|l1|) e. rewrite firstn_app_len in e1. rewrite hl firstn_app_len in e1. exact e1.
 - have e1 := fequal (skipn #|l1|) e. rewrite skipn_app_len in e1. rewrite hl skipn_app_len in e1. exact e1.
Qed.

Section TSourceNp.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g) {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes))
 kt mt selt (sht : iblock_shape mt selt) (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 ut (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (caps : nat -> nat) (nopi : tau_nopib kt mt selt = true)
 (Bs : list ZFSet) (Bs_length : #|Bs| = mt.(ind_npars)) (Bs_fit : pars_fit g mt (subst_instance_valuation ut v) Bs)
 (gs : genv) (md : mutual_inductive_body) (us : Instance.t)
 (ncap : nat) (As0 Gs : list ZFSet) (As_length : #|As0| + ncap = md.(ind_npars)) (Gs_length : #|Gs| = ncap)
 (i : nat) (b bt : one_inductive_body)
 (hbt : nth_error mt.(ind_bodies) i = Some bt) (si : selt i = true) (ci : caps i = ncap)
 (hsort : Sort.is_propositional b.(ind_sort) = false)
 (sshape : forall k c, nth_error b.(ind_ctors) k = Some c ->
    Forall (fun d => d.(decl_body) = None) (List.rev c.(cstr_args)) /\
    context_assumptions c.(cstr_args) = #|c.(cstr_args)|)
 (ks : kername).
Let ws := subst_instance_valuation us v.
Let wt := subst_instance_valuation ut v.
Let trel := tau_rel g kt mt selt caps ut v Bs.
Let timg := tau_img g kt mt selt caps ut v Bs.
Let Et0 := penv g wt mt Bs.
Let Es0 := penv gs ws md (As0 ++ Gs).

(** The capture telescope: the first [ncap] fields of every constructor of
    [bt], fixed fields whose values are the first [ncap] result indices. *)
Context (Cap : context) (Cap_none : Forall (fun d => d.(decl_body) = None) Cap) (Cap_length : #|Cap| = ncap)
 (Cap_fixed : forall q d, nth_error Cap q = Some d ->
    classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed)
 (cap_shape : forall k t, nth_error bt.(ind_ctors) k = Some t -> firstn ncap (List.rev t.(cstr_args)) = Cap)
 (capix_val : forall k t, nth_error bt.(ind_ctors) k = Some t -> forall gv rv, #|gv| = ncap ->
    map (interp g wt (tenv g wt (skipn ncap (List.rev t.(cstr_args))) (tenv g wt Cap Et0 gv) rv))
      (firstn ncap t.(cstr_indices)) ≡ gv)
 (Gs_sat : tsat g wt Cap Et0 Gs).

Fixpoint sctors_corr_np (Cs Ct : list constructor_body) : SProp :=
 match Cs, Ct with
 | [], [] => TrueS
 | c :: Cs, t :: Ct =>
   sfields_corr g kt mt selt v ut caps Bs gs us ks ncap (List.rev c.(cstr_args)) (skipn ncap (List.rev t.(cstr_args)))
     c.(cstr_indices) (skipn ncap t.(cstr_indices)) Es0 (tenv g wt Cap Et0 Gs) ∧ sctors_corr_np Cs Ct
 | _, _ => FalseS
 end.

Lemma sctors_corr_np_left Cs Ct k c : sctors_corr_np Cs Ct -> nth_error Cs k = Some c ->
 match nth_error Ct k with
 | Some t => sfields_corr g kt mt selt v ut caps Bs gs us ks ncap (List.rev c.(cstr_args)) (skipn ncap (List.rev t.(cstr_args)))
     c.(cstr_indices) (skipn ncap t.(cstr_indices)) Es0 (tenv g wt Cap Et0 Gs)
 | None => FalseS end.
Proof.
 revert Ct k. induction Cs as [|c0 Cs IH]; intros [|t Ct] k h e; cbn in h; try (destruct h; fail).
 - destruct k; discriminate.
 - destruct h as [h1 h2]. destruct k as [|k]; cbn in e |- *; [injection e as <-; exact h1|exact (IH Ct k h2 e)].
Qed.
Lemma sctors_corr_np_right Cs Ct k t : sctors_corr_np Cs Ct -> nth_error Ct k = Some t ->
 match nth_error Cs k with
 | Some c => sfields_corr g kt mt selt v ut caps Bs gs us ks ncap (List.rev c.(cstr_args)) (skipn ncap (List.rev t.(cstr_args)))
     c.(cstr_indices) (skipn ncap t.(cstr_indices)) Es0 (tenv g wt Cap Et0 Gs)
 | None => FalseS end.
Proof.
 revert Ct k. induction Cs as [|c0 Cs IH]; intros [|t0 Ct] k h e; cbn in h; try (destruct h; fail).
 - destruct k; discriminate.
 - destruct h as [h1 h2]. destruct k as [|k]; cbn in e |- *; [injection e as <-; exact h1|exact (IH Ct k h2 e)].
Qed.

Lemma ctel_split k t : nth_error bt.(ind_ctors) k = Some t ->
 List.rev t.(cstr_args) = Cap ++ skipn ncap (List.rev t.(cstr_args)).
Proof. intros e. rewrite -{1}(firstn_skipn ncap (List.rev t.(cstr_args))). now rewrite (cap_shape k t e). Qed.

Lemma cindices_split k t gv rv : nth_error bt.(ind_ctors) k = Some t -> #|gv| = ncap ->
 cindices g wt mt t Bs (gv ++ rv) ≡
 gv ++ map (interp g wt (tenv g wt (skipn ncap (List.rev t.(cstr_args))) (tenv g wt Cap Et0 gv) rv)) (skipn ncap t.(cstr_indices)).
Proof.
 intros e hl. unfold cindices, ctel. fold Et0.
 have es := ctel_split k t e. set R := skipn ncap (List.rev t.(cstr_args)) in es |- *.
 rewrite es (tenv_app_none g wt Cap Cap_none).
 rewrite Cap_length -hl firstn_app_len skipn_app_len. rewrite hl.
 rewrite -{1}(firstn_skipn ncap t.(cstr_indices)) map_app.
 exact (fequal (fun l => l ++ _) (capix_val k t e gv rv hl)).
Qed.

Theorem tau_source_realization_np Is : sctors_corr_np b.(ind_ctors) bt.(ind_ctors) ->
 timg i (Gs ++ Is) ≡ ind_sem gs md b us v (As0 ++ Gs ++ Is).
Proof.
 intros corr. have Asl : #|As0 ++ Gs| = md.(ind_npars) by rewrite length_app Gs_length.
 rewrite app_assoc. apply ZFext; intros y member.
 - destruct (tau_img_elim Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi Bs Bs_length
               i _ y si member) as [x r].
   have step := nested_lfp_unfold _ (tau_operator_mono g kt mt selt caps ut v Bs) _ r.
   unfold tau_operator in step; cbn in step. rewrite si hbt in step.
   destruct step as [k step]. destruct (nth_error bt.(ind_ctors) k) as [ct|] eqn:tk; [|destruct step].
   destruct step as [values [values' [fields [hi [cx cy]]]]].
   have c' := sctors_corr_np_right _ _ k ct corr tk. revert c'.
   destruct (nth_error b.(ind_ctors) k) as [c|] eqn:fk; intro c'; [|destruct c'].
   destruct (sshape k c fk) as [ns ass].
   have nt := proj2 (ibs_bodies _ _ sht i bt hbt) k ct tk si.
   rewrite (ctel_split k ct tk) in nt fields.
   destruct (Forall_app _ _ _ nt) as [_ ntr].
   destruct (tau_fields_split g kt mt selt ut v _ Cap Cap_none _ 0 _ values values' fields) as [f1 f2].
   rewrite Cap_length in f1 f2.
   destruct (tau_fields_fixed_inv g kt mt selt ut v _ Cap Cap_none 0 _ _ _ Cap_fixed f1) as [[hl hv] _].
   rewrite Cap_length in hl. have hl' := eqS_nat _ _ hl.
   have hi2 := cindices_split k ct (firstn ncap values) (skipn ncap values) tk hl'.
   rewrite -{1}(firstn_skipn ncap values) in hi. have hi3 := trans (sym hi2) hi.
   destruct (app_eqS_split _ _ _ _ (eq_trans hl' (eq_sym Gs_length)) hi3) as [eg ei].
   rewrite Nat.add_0_r in f2.
   have f2' := transpS (fun l => tau_fields g kt mt selt ut v trel ncap (tenv g wt Cap Et0 l)
                  (skipn ncap (List.rev ct.(cstr_args))) (skipn ncap values) (skipn ncap values')) eg f2.
   destruct (sfields_fwd Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi Bs Bs_length Bs_fit
               gs us ks _ _ _ _ ncap _ _ (skipn ncap values) (skipn ncap values') ns ntr c' f2') as [[len sat] hix].
   have ei' := transpS (fun l => map (interp g wt (tenv g wt (skipn ncap (List.rev ct.(cstr_args))) (tenv g wt Cap Et0 l)
                  (skipn ncap values))) (skipn ncap ct.(cstr_indices)) ≡ Is) eg ei.
   rewrite ci in cy.
   assert (fits : ctor_fits gs ws md b (As0 ++ Gs) Is k (skipn ncap values')).
   { unfold ctor_fits. rewrite fk. split; [|split; [exact sat|exact (trans hix ei')]].
     rewrite ass. rewrite List.length_rev in len. exact len. }
   have hin := ind_sem_intro gs md b k us v (As0 ++ Gs) Is _ Asl fits.
   unfold ctor_sem, ctor_val in hin. rewrite hsort -Asl skipn_app_len in hin.
   exact (transpS (fun z => z ∈ _) (sym cy) hin).
 - destruct (ind_sem_elim gs md b us v (As0 ++ Gs) Is y Asl member) as [k [bs [hy fits]]].
   unfold ctor_fits in fits. destruct (nth_error b.(ind_ctors) k) as [c|] eqn:fk; [|destruct fits].
   destruct fits as [len [sat hix]].
   have c' := sctors_corr_np_left _ _ k c corr fk. revert c'.
   destruct (nth_error bt.(ind_ctors) k) as [ct|] eqn:tk; intro c'; [|destruct c'].
   destruct (sshape k c fk) as [ns ass].
   have nt := proj2 (ibs_bodies _ _ sht i bt hbt) k ct tk si.
   rewrite (ctel_split k ct tk) in nt.
   destruct (Forall_app _ _ _ nt) as [_ ntr].
   rewrite ass -(List.length_rev c.(cstr_args)) in len.
   destruct (sfields_bwd Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi Bs Bs_length
               gs us ks _ _ _ _ ncap _ _ bs ns ntr c' len sat) as [rv [fields hi2]].
   assert (f1 : tau_fields g kt mt selt ut v trel 0 Et0 Cap Gs Gs).
   { apply (tau_fields_fixed_intro g kt mt selt ut v _ Cap Cap_none 0 Et0 Gs Cap_fixed); [|exact Gs_sat].
     now rewrite Cap_length. }
   assert (fall : tau_fields g kt mt selt ut v trel 0 Et0 (List.rev ct.(cstr_args)) (Gs ++ rv) (Gs ++ bs)).
   { rewrite (ctel_split k ct tk). apply (tau_fields_join g kt mt selt ut v trel Cap Cap_none); [exact f1|].
     rewrite Cap_length Nat.add_0_r. exact fields. }
   apply (tau_img_intro Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi Bs Bs_length Bs_fit
            i _ ⟨tag k;enc (Gs ++ rv)⟩ y si).
   apply (nested_lfp_closed _ (tau_operator_mono g kt mt selt caps ut v Bs)).
   unfold tau_operator; cbn. rewrite si hbt. exists k. rewrite tk. exists (Gs ++ rv), (Gs ++ bs).
   split; [exact fall|split; [|split; [reflexivity|]]].
   + exact (trans (cindices_split k ct Gs rv tk Gs_length) (fequal (fun l => Gs ++ l) (trans (sym hi2) hix))).
   + rewrite ci -Gs_length skipn_app_len. unfold ctor_val in hy. rewrite hsort in hy. exact hy.
Qed.
End TSourceNp.
End TauSourceNp.
End ModelNestedTauSourceNp.
