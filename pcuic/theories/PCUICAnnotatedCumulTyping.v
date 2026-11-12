(* Distributed under the terms of the MIT license. *)
(** Conversion boundary for the fully annotated conversion relation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGlobalEnv PCUICTyping
  PCUICCumulativitySpec PCUICConversionBoundary PCUICBranchInstantiation
  PCUICIrrelevantIota PCUICProjectionConversion PCUICAnnotatedTypingBoundary
  PCUICWfUniverses.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.


Set Default Goal Selector "!".

Section ConversionTyping.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma conv_boundary_Prim Γ p p' prim_ty cdecl :
  wf_local Σ Γ ->
  primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
  declared_constant Σ prim_ty cdecl ->
  primitive_invariants (prim_val_tag p) cdecl ->
  primitive_typing_hyps typing Σ Γ p ->
  primitive_typing_hyps typing Σ Γ p' ->
  conv_prims (fun Δ t u A => convSpec0 typing Σ Δ  t u A × conv_boundary (Σ := Σ) Δ t u A)
    (eq_universe Σ ) Γ p p' ->
  conv_boundary (Σ := Σ) Γ (tPrim p) (tPrim p') (prim_type p prim_ty).
Proof.
  intros wfΓ hprim hdecl hinv hp hp' hps.
  split; [exact (type_Prim _ _ _ _ _ wfΓ hprim hdecl hinv hp)|].
  destruct hps as [i|f|st|a a' hu [hty _] _ _].
  1-3: pose proof (h := type_Prim _ _ _ _ _ wfΓ hprim hdecl hinv hp');
    simp prim_type in h; simp prim_type; exact h.
  assert (wfl : wf_universe Σ a.(array_universe)) by (depelim hp; assumption).
  assert (wfl' : wf_universe Σ a'.(array_universe)) by (depelim hp'; assumption).
  pose proof (sorted := prim_type_array_sorting wfΓ hdecl hinv hp).
  pose proof (hinv' := hinv). cbn in hinv. destruct hinv as [hcty hbod huniv].
  set (s := sType a.(array_universe)) in *. set (s' := sType a'.(array_universe)).
  assert (wfs : wf_sort Σ s) by exact wfl. assert (wfs' : wf_sort Σ s') by exact wfl'.
  assert (cs : eq_sort Σ  s s') by (unfold s, s'; exact hu).
  assert (cs' : eq_sort Σ  s' s) by (unfold s, s'; symmetry; exact hu).
  assert (hj : forall Δ, wf_local Σ Δ ->
    lift_typing typing Σ Δ (j_vass_s {| binder_name := nAnon; binder_relevance := rel_of_Type |} (tSort s) (Sort.super s))).
  { intros Δ wfΔ. refine (tt, (Sort.super s; (type_Sort _ _ _ wfΔ wfs, box (conj eq_refl _)))).
    apply relevance_super. }
  assert (sortconv : forall Δ, wf_local Σ Δ -> convSpec0 typing Σ Δ  (tSort s) (tSort s') (tSort (Sort.super s))).
  { intros Δ wfΔ. eapply conv_Conv.
    - exact (conv_Sort _ _ _  _ _ wfΔ wfs wfs' cs).
    - apply type_Sort; [exact wfΔ|apply wf_sort_super'; exact wfs].
    - apply conv_Sort; [exact wfΔ|apply wf_sort_super'; exact wfs'|apply wf_sort_super'; exact wfs|].
      apply compare_sort_super'. exact cs'. }
  eapply type_Conv; [exact (type_Prim _ _ (primArray; primArrayModel a') prim_ty cdecl wfΓ hprim hdecl hinv' hp')|exact sorted|].
  apply conv_Sym.
  rw !prim_type_equation_4. cbn zeta. fold s s'.
  change (tSort s) with ((tSort s){0 := a.(array_type)}) at 3.
  eapply conv_App.
  - reflexivity.
  - apply compare_sort_super'. exact cs.
  - apply wf_sort_super'. exact wfs'.
  - apply compare_sort_super'. exact cs.
  - apply wf_sort_super'. exact wfs'.
  - exact (hj Γ wfΓ).
  - exact (sortconv Γ wfΓ).
  - apply sortconv. apply localenv_cons_abs; [exact wfΓ|exact (hj Γ wfΓ)].
  - assert (hc : convSpec0 typing Σ Γ  (tConst prim_ty [a.(array_universe)]) (tConst prim_ty [a'.(array_universe)])
      cdecl.(cst_type)@[[a.(array_universe)]]).
    { apply conv_Const; [exact wfΓ|exact hdecl| | |constructor; [exact hu|constructor]].
      all: rw huniv; apply consistent_instance_array; assumption. }
    rw hcty tImpl_array_instance in hc. exact hc.
  - exact hty.
Qed.

(** Explicit universe lifts (TO_REVIEW 1.12). *)

(** A code of a sort is a code of any sort equal to it. *)
Lemma conv_boundary_sort_retype {Γ X a b} :
  Σ ;;; Γ |- X : tSort a -> wf_sort Σ b -> eq_sort Σ  a b ->
  Σ ;;; Γ |- X : tSort b.
Proof.
  intros h wb e.
  pose proof (wfΓ := typing_wf_local h).
  pose proof (wa := typing_wf_sort wfΣ h).
  eapply type_Conv; [exact h| |].
  - apply type_Sort; [exact wfΓ|exact wb].
  - apply conv_Sort; assumption.
Qed.

Lemma conv_boundary_Raise {Γ t u A s s'} :
  conv_boundary (Σ := Σ) Γ t u A -> Σ ;;; Γ |- A : tSort s -> wf_sort Σ s' ->
  leq_sort (global_ext_constraints Σ) s s' ->
  conv_boundary (Σ := Σ) Γ t u (tUp s s' A).
Proof. intros [ht hu] hA ws l. split; eapply type_Raise; eassumption. Qed.

Lemma conv_boundary_Lower {Γ t u A s s'} :
  conv_boundary (Σ := Σ) Γ t u (tUp s s' A) -> Σ ;;; Γ |- A : tSort s -> wf_sort Σ s' ->
  leq_sort (global_ext_constraints Σ) s s' ->
  conv_boundary (Σ := Σ) Γ t u A.
Proof. intros [ht hu] hA ws l. split; eapply type_Lower; eassumption. Qed.

Lemma conv_boundary_Up {Γ A A' s s' t t'} :
  wf_sort Σ s -> wf_sort Σ s' -> wf_sort Σ t -> wf_sort Σ t' ->
  eq_sort Σ  s t -> eq_sort Σ  s' t' ->
  leq_sort (global_ext_constraints Σ) s s' -> leq_sort (global_ext_constraints Σ) t t' ->
  conv_boundary (Σ := Σ) Γ A A' (tSort s) ->
  conv_boundary (Σ := Σ) Γ (tUp s s' A) (tUp t t' A') (tSort s').
Proof.
  intros ws ws' wt wt' cst cs't' l lt [hA hA'].
  split.
  - apply type_Up; assumption.
  - apply (conv_boundary_sort_retype (a := t')); [|exact ws'|exact (compare_sort_sym' cs't')].
    apply type_Up; [exact (conv_boundary_sort_retype hA' wt cst)|exact wt'|exact lt].
Qed.

Lemma conv_boundary_up_refl {Γ A s s'} :
  Σ ;;; Γ |- A : tSort s -> wf_sort Σ s' -> eq_sort Σ  s s' ->
  conv_boundary (Σ := Σ) Γ (tUp s s' A) A (tSort s').
Proof.
  intros hA ws' e. split.
  - apply type_Up; [exact hA|exact ws'|now apply eq_leq_sort].
  - exact (conv_boundary_sort_retype hA ws' e).
Qed.

Lemma conv_boundary_up_up {Γ A s s' s''} :
  Σ ;;; Γ |- A : tSort s -> wf_sort Σ s' -> wf_sort Σ s'' ->
  leq_sort (global_ext_constraints Σ) s s' -> leq_sort (global_ext_constraints Σ) s' s'' ->
  conv_boundary (Σ := Σ) Γ (tUp s' s'' (tUp s s' A)) (tUp s s'' A) (tSort s'').
Proof.
  intros hA ws' ws'' l1 l2. split.
  - apply type_Up; [apply type_Up; assumption|exact ws''|exact l2].
  - apply type_Up; [exact hA|exact ws''|etransitivity; eassumption].
Qed.

Lemma conv_boundary_up_Prod {Γ na A B sA sB s'} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  Σ ;;; Γ ,, vass na sA A |- B : tSort sB ->
  wf_sort Σ s' ->
  leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sA sB) s' ->
  conv_boundary (Σ := Σ) Γ (tUp (Sort.sort_of_product sA sB) s' (tProd na sA sB A B))
    (tProd na sA s' A (tUp sB s' B)) (tSort s').
Proof.
  intros hj hB ws' l.
  destruct (sort_of_product_up _ _ _ _ l) as [lB e].
  split.
  - apply type_Up; [apply type_Prod; assumption|exact ws'|exact l].
  - apply (conv_boundary_sort_retype (a := Sort.sort_of_product sA s')); [|exact ws'|exact e].
    apply type_Prod; [exact hj|apply type_Up; assumption].
Qed.

Lemma sort_of_product_mono_dom φ s1 s1' s2 :
  leq_sort φ s1 s1' ->
  leq_sort φ (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1' s2).
Proof.
  destruct s2 as [| | u2], s1 as [| | u1], s1' as [| | u1']; cbn => //= h.
  all: try reflexivity.
  all: unfold leq_universe, leq0_universe in *;
    intros v Hv; try specialize (h v Hv); rw ?val_sup in h |- *; lia.
Qed.

Lemma conv_boundary_up_dom {Γ na A B s1 s1' s2} :
  lift_typing typing Σ Γ (j_vass_s na A s1) ->
  Σ ;;; Γ ,, vass na s1 A |- B : tSort s2 ->
  Σ ;;; Γ ,, vass na s1' (tUp s1 s1' A) |- B : tSort s2 ->
  wf_sort Σ s1' -> wf_sort Σ (Sort.sort_of_product s1' s2) ->
  leq_sort (global_ext_constraints Σ) s1 s1' ->
  conv_boundary (Σ := Σ) Γ (tProd na s1' s2 (tUp s1 s1' A) B)
    (tUp (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1' s2) (tProd na s1 s2 A B))
    (tSort (Sort.sort_of_product s1' s2)).
Proof.
  intros hj hB hB' w1 w2 l. split.
  - apply type_Prod; [exact (lift_typing_vass_up hj w1 l)|exact hB'].
  - apply type_Up; [apply type_Prod; assumption|exact w2|exact (sort_of_product_mono_dom _ _ _ _ l)].
Qed.

Lemma conv_boundary_up_Ind {Γ i u u' args args' mdecl idecl s'} :
  wf_local Σ Γ ->
  declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
  ctx_inst (typing Σ) Γ args' (List.rev (ind_telescope mdecl idecl u')) ->
  wf_sort Σ s' ->
  leq_sort (global_ext_constraints Σ) (idecl.(ind_sort)@[u]) s' ->
  eq_sort Σ (idecl.(ind_sort)@[u']) s' ->
  conv_boundary (Σ := Σ) Γ (tUp (idecl.(ind_sort)@[u]) s' (tInd i u args)) (tInd i u' args') (tSort s').
Proof.
  intros wfΓ hd hu hu' ha ha' ws' l e. split.
  - apply type_Up; [eapply type_Ind; eassumption|exact ws'|exact l].
  - apply (conv_boundary_sort_retype (a := idecl.(ind_sort)@[u'])); [|exact ws'|exact e].
    eapply type_Ind; eassumption.
Qed.

Lemma conv_boundary_Construct_irr {Γ i k u u' pars pars' fields mdecl idecl cdecl} :
  wf_local Σ Γ ->
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  Σ ;;; Γ |- tConstruct i k u (pars ++ fields)
    : cstr_node_type i mdecl cdecl u' (pars' ++ fields) ->
  ctx_inst (typing Σ) Γ (pars' ++ fields) (List.rev (cstr_telescope i mdecl cdecl u')) ->
  conv_boundary (Σ := Σ) Γ (tConstruct i k u (pars ++ fields))
    (tConstruct i k u' (pars' ++ fields))
    (cstr_node_type i mdecl cdecl u' (pars' ++ fields)).
Proof.
  intros wfΓ hd hu' ht ha. split; [exact ht|].
  eapply type_Construct; eassumption.
Qed.

Theorem conv_typing Γ  t u A :
  @convSpec0 cf gc typing Σ Γ  t u A ->
  conv_boundary (Σ := Σ) Γ t u A.
Proof.
  revert Γ  t u A.
  apply (convSpec0_ind_all typing Σ
    (fun Γ t u A => conv_boundary (Σ := Σ) Γ t u A)); intros;
    eauto 3 using conv_boundary_Trans, conv_boundary_Sym, conv_boundary_Refl, conv_boundary_Conv,
      conv_boundary_Ind, conv_boundary_Construct, conv_boundary_Sort, conv_boundary_Const, conv_boundary_App, conv_boundary_Lambda,
      conv_boundary_Prod, conv_boundary_LetIn, conv_boundary_Fix, conv_boundary_CoFix, conv_boundary_beta, conv_boundary_zeta,
      conv_boundary_rel, conv_boundary_fix, conv_boundary_delta, conv_boundary_quot, conv_boundary_PI, conv_boundary_η_fun,
      conv_boundary_η_record, conv_boundary_Proj, iota_rel_conv_boundary, iota_irrel_conv_boundary,
      conv_boundary_Raise, conv_boundary_Lower, conv_boundary_Up, conv_boundary_up_refl,
      conv_boundary_up_up, conv_boundary_up_Prod, conv_boundary_up_dom,
      conv_boundary_up_Ind, conv_boundary_Construct_irr.
  (* the arity lift: the congruence carries both typings, and the beta rule
     types its redex by [type_App] and carries its reduct's typing *)
  all: try solve [ split; assumption
                 | split; [eapply type_App; eassumption|assumption] ].
  - split; [eapply typing_case_redex|assumption].
    all: try eassumption.
    all: shelve.
  - eapply conv_boundary_Fix; try eassumption.
    match goal with
    | h : conv_mfixpoint _ _ _ _ _ |- _ =>
        eapply conv_mfixpoint_impl; [exact h|]
    end.
    intros Δ x y B h. exact (fst h).
  - eapply conv_boundary_CoFix; try eassumption.
    match goal with
    | h : conv_mfixpoint _ _ _ _ _ |- _ =>
        eapply conv_mfixpoint_impl; [exact h|]
    end.
    intros Δ x y B h. exact (fst h).
  - eapply conv_boundary_Prim; try eassumption.
  - eapply iota_irrel_conv_boundary; try eassumption.
    all: shelve.
  Unshelve.
  all: match goal with h : conv_boundary ?G ?x ?y ?T |- (Σ ;;; ?G |- ?x : ?T) =>
         exact (fst h)
       end.
Qed.

End ConversionTyping.

End AbstractPositivity.

Set Default Goal Selector "!".
