(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.SetModel.Nested.NestedInductiveRenaming MetaRocq.SafeChecker.PCUICNestedRenamingCases.

(* ---- run 212: merged from NestedInductiveRenamingCases.v ---- *)
Module NestedInductiveRenamingCases.
(** * Renaming global inductives: the syntax the typing rules compute

    Commutation of [nested_map_names f] with the constructions the typing and
    conversion rules compute from a declaration and a match: application
    spines, the predicate and branch contexts of a case, the branch types,
    the type of a match, iota, the projections of the irrelevant iota rule,
    and record eta.  Everything here is pure syntax. *)
(* The lemmas moved to [MetaRocq.SafeChecker.PCUICNestedRenamingCases]
   (they only depend on pcuic); re-exported under the same names. *)
Export MetaRocq.SetModel.Nested.NestedInductiveRenaming.
Export MetaRocq.SafeChecker.PCUICNestedRenamingCases.
End NestedInductiveRenamingCases.

(* ---- run 212: host file NestedInductiveRenamingTyping.v ---- *)
(** * Renaming global inductives: the typing transport (M3)

    Under [rename_agree f Σ Σ'], [f] injective and the uniform prefix of
    every renamed block preserved, every typing and conversion derivation of
    [Σ] is mapped by [nested_map_names f] to one of [Σ']
    ([typing_rename_inductives]).  The guard side is discharged by the
    global-renaming laws of [GuardCheckerCorrect]
    ([guard_rename_inductives], [guard_obligations_rename_inductives]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICCases PCUICTyping
  PCUICCumulativitySpec PCUICCumulSize PCUICGuardSpecification PCUICWeakeningEnv
  PCUICWeakeningEnvTyp PCUICEquality PCUICFixObligation PCUICOnFreeVars
  PCUICNatLiteralShape PCUICNatLiteralRenaming PCUICInductiveRenamingFacts.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax PCUICNestedPositivityTransport.
From MetaRocq.SetModel Require Import NestedInductiveRenaming.
Import NestedInductiveRenamingTyping.NestedInductiveRenamingCases.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section Rename.
Context (f : kername -> kername).
Local Abbreviation rn := (nested_map_names f).
Local Abbreviation rnc := (rename_context f).
Local Abbreviation rni := (nested_map_inductive f).

Local Abbreviation rename_ob := (PCUICInductiveRenaming.rename_ob f).

(** ** Recursivity checks read whole blocks *)

(** [wf_fixpoint] asks [check_recursivity_kind] and [check_no_projections] of
    the WHOLE block the fixpoint recurses on.  [rename_mib_agree] lets the
    renamed block carry extra bodies, so these checks transfer only under the
    following premise, which holds when the blocks have the same number of
    bodies ([rename_rec_agree_of_lengths]). *)
Record rename_rec_agree (Σ Σ' : global_env) : Prop := {
  rra_kind : forall kn r, check_recursivity_kind (lookup_env Σ) kn r ->
    check_recursivity_kind (lookup_env Σ') (f kn) r;
  rra_noproj : forall kn, check_no_projections (lookup_env Σ) kn ->
    check_no_projections (lookup_env Σ') (f kn) }.

Lemma rename_mib_bodies_eq m m' : rename_mib_agree f m m' ->
  #|ind_bodies m'| = #|ind_bodies m| -> ind_bodies m' = map (rename_oib f) (ind_bodies m).
Proof.
  intros a hl. apply List.nth_error_ext.
  intros i. rw nth_error_map.
  destruct (nth_error (ind_bodies m) i) eqn:e.
  - now rw (rma_bodies _ _ _ a _ _ e).
  - apply nth_error_None. rw hl. now apply nth_error_None.
Qed.

Lemma rename_rec_agree_of_lengths Σ Σ' : rename_agree f Σ Σ' ->
  (forall kn m m', lookup_env Σ kn = Some (InductiveDecl m) ->
     lookup_env Σ' (f kn) = Some (InductiveDecl m') -> #|ind_bodies m'| = #|ind_bodies m|) ->
  rename_rec_agree Σ Σ'.
Proof.
  intros agree hl. split.
  - intros kn r. rw /check_recursivity_kind.
    destruct lookup_env as [[|m]|] eqn:e => //.
    destruct (ra_lookup_inductive f _ _ agree _ _ e) as [m' [e' a]]. rw e'.
    rw (rename_mib_bodies_eq _ _ a (hl _ _ _ e e')) forallb_map (rma_finite _ _ _ a) //.
  - intros kn. rw /check_no_projections.
    destruct lookup_env as [[|m]|] eqn:e => //.
    destruct (ra_lookup_inductive f _ _ agree _ _ e) as [m' [e' a]]. rw e'.
    rw (rename_mib_bodies_eq _ _ a (hl _ _ _ e e')) forallb_map.
    intros h. erewrite forallb_ext; [exact h|]. intros b. now rw /= rename_eta_record.
Qed.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (φ : universes_decl) (Σ' : global_env).
Context (agree : rename_agree f Σ0 Σ').
(** What the guard laws for renaming global inductives ask on top of
    [agree] ([rename_inductives_agree]): [f] separates names, and the
    renamed block (which may carry extra bodies) keeps the uniform prefix
    of parameters. *)
Context (injective : forall kn kn', f kn = f kn' -> kn = kn').
Context (prefix_agree : forall kn m m', lookup_env Σ0 kn = Some (InductiveDecl m) ->
  lookup_env Σ' (f kn) = Some (InductiveDecl m') -> uniform_prefix (f kn) m' = uniform_prefix kn m).
Context (rec_agree : rename_rec_agree Σ0 Σ').
(** Fresh names in the target, so that a declaration is determined by its name. *)
Context (fresh_target : NoDup (map fst Σ'.(declarations))).
Local Abbreviation Σ := ((Σ0, φ) : global_env_ext).
Local Abbreviation Σx := ((Σ', φ) : global_env_ext).

Lemma rename_ria : rename_inductives_agree f Σ0 Σ'.
Proof. split; [exact injective|exact agree|exact prefix_agree]. Qed.

(** The guard premises formerly assumed ([guard_rename_stable]), now
    consequences of [GuardCheckerCorrect]. *)
Lemma rename_fix_guard Γ mfix : fix_guard Σ Γ mfix ->
  fix_guard Σx (rnc Γ) (map (nested_map_def f) mfix).
Proof. exact (guard_rename_inductives Fix f Σ0 Σ' φ Γ mfix rename_ria). Qed.

Lemma rename_cofix_guard Γ mfix : cofix_guard Σ Γ mfix ->
  cofix_guard Σx (rnc Γ) (map (nested_map_def f) mfix).
Proof. exact (guard_rename_inductives CoFix f Σ0 Σ' φ Γ mfix rename_ria). Qed.

Definition rename_ty Γ t T := Σx ;;; rnc Γ |- rn t : rn T.
Definition rename_cu Γ  t u A := @convSpec0 cf gc typing Σx (rnc Γ)  (rn t) (rn u) (rn A).

Local Abbreviation TPr := (fun Γ t T => ((Σ ;;; Γ |- t : T) × rename_ty Γ t T)%type).

Lemma rn_tSort s : rn (tSort s) = tSort s.
Proof. reflexivity. Qed.

Lemma lt_rn Γ j : lift_typing0 (TPr Γ) j -> lift_typing typing Σx (rnc Γ) (judgment_map rn j).
Proof.
  intros [htm [s [[_ hs] hb]]]. split.
  - destruct j as [[tm|] ty u r]; cbn in *; [exact htm.2|exact tt].
  - exists s. split; [exact hs|exact hb].
Qed.

Lemma wfl_rn Γ : All_local_env (fun Γ => lift_typing0 (TPr Γ)) Γ -> wf_local Σx (rnc Γ).
Proof.
  induction 1 as [|Γ na s t _ ih h|Γ na s b t _ ih h]; cbn.
  - constructor.
  - apply localenv_cons_abs; [exact ih|]. exact (lt_rn _ _ h).
  - apply localenv_cons_def; [exact ih|]. exact (lt_rn _ _ h).
Qed.

Lemma ctxi_rn Γ args Δ :
  ctx_inst (fun Γ t T => (Σ ⨾ Γ ⊢ t : T) × rename_ty Γ t T) Γ args Δ ->
  ctx_inst (typing Σx) (rnc Γ) (map rn args) (rnc Δ).
Proof. apply rename_ctx_inst. now intros t T [_ h]. Qed.

Lemma ctxi_rev_rn Γ args Δ :
  ctx_inst (fun Γ t T => (Σ ⨾ Γ ⊢ t : T) × rename_ty Γ t T) Γ args (List.rev Δ) ->
  ctx_inst (typing Σx) (rnc Γ) (map rn args) (List.rev (rnc Δ)).
Proof.
  intros h. have e : List.rev (rnc Δ) = rnc (List.rev Δ).
  { rw /nested_map_context /map_context map_rev //. }
  rw e. now apply ctxi_rn.
Qed.

Lemma univ_view : lookup_agree Σ0 (rename_universe_view Σ0 Σ').
Proof. exact (rename_universe_view_agree f _ _ agree). Qed.

Lemma cie_rn ctrs u : consistent_instance_ext Σ ctrs u -> consistent_instance_ext Σx ctrs u.
Proof. now apply (rename_consistent_instance f Σ0 Σ' φ). Qed.

Lemma wfsort_rn s : wf_sort Σ s -> wf_sort Σx s.
Proof. now apply (rename_wf_sort f Σ). Qed.

Lemma wfuniv_rn u : wf_universe Σ u -> wf_universe Σx u.
Proof. exact (lookup_agree_wf_universe (Σ := Σ) (rename_universe_view Σ0 Σ') u univ_view). Qed.

Lemma csort_rn  s s' : eq_sort Σ  s s' -> eq_sort Σx  s s'.
Proof. exact (subrel_lookup_agree_eq_sort Σ0 (rename_universe_view Σ0 Σ')  φ univ_view s s'). Qed.

Lemma lsort_rn s s' : leq_sort Σ s s' -> leq_sort Σx s s'.
Proof. exact (leq_sort_subset _ _ s s' (lookup_agree_global_ext_constraints φ univ_view)). Qed.

Lemma cuniv_rn  : RelationClasses.subrelation (eq_universe Σ ) (eq_universe Σx ).
Proof. exact (subrel_lookup_agree_eq_universe  Σ0 (rename_universe_view Σ0 Σ') φ univ_view). Qed.

Lemma cui_rn u u' :
  cmp_universe_instance (eq_universe Σ ) u u' ->
  cmp_universe_instance (eq_universe Σx ) u u'.
Proof. apply cmp_universe_instance_impl, cuniv_rn. Qed.

(** ** Declarations and global instances *)
Lemma rename_destArity Γ t :
  destArity (rnc Γ) (rn t) = option_map (fun p => (rnc p.1, p.2)) (destArity Γ t).
Proof.
  induction t in Γ |- *; cbn; try reflexivity.
  - exact (IHt2 (Γ ,, vass _ _ _)).
  - exact (IHt3 (Γ ,, vdef _ _ _ _)).
Qed.

Lemma rename_destArity_nil t :
  destArity [] (rn t) = option_map (fun p => (rnc p.1, p.2)) (destArity [] t).
Proof. exact (rename_destArity [] t). Qed.

Lemma rename_decompose_prod_assum Γ t :
  decompose_prod_assum (rnc Γ) (rn t) =
  (rnc (decompose_prod_assum Γ t).1, rn (decompose_prod_assum Γ t).2).
Proof.
  induction t in Γ |- *; cbn; try reflexivity.
  - exact (IHt2 (Γ ,, vass _ _ _)).
  - exact (IHt3 (Γ ,, vdef _ _ _ _)).
Qed.

Lemma rename_decompose_prod_assum_up Γ t :
  decompose_prod_assum_up (rnc Γ) (rn t) =
  (rnc (decompose_prod_assum_up Γ t).1, rn (decompose_prod_assum_up Γ t).2).
Proof.
  induction t in Γ |- *; cbn; try reflexivity.
  - exact (IHt Γ).
  - exact (IHt2 (Γ ,, vass _ _ _)).
  - exact (IHt3 (Γ ,, vdef _ _ _ _)).
Qed.

Lemma rename_strip_up t : strip_up (rn t) = rn (strip_up t).
Proof. induction t; cbn; try reflexivity. exact IHt. Qed.

Lemma lookup_inductive_rn ind m b :
  lookup_inductive_gen (lookup_env Σ0) ind = Some (m, b) ->
  exists m', lookup_inductive_gen (lookup_env Σ') (rni ind) = Some (m', rename_oib f b) /\
    rename_mib_agree f m m'.
Proof.
  rw /lookup_inductive_gen /lookup_minductive_gen.
  destruct lookup_env as [[|m0]|] eqn:e => //.
  destruct nth_error eqn:en => //. intros [= <- <-].
  destruct (ra_lookup_inductive f _ _ agree _ _ e) as [m' [e' a]].
  exists m'. cbn. rw e' (rma_bodies _ _ _ a _ _ en). auto.
Qed.

Lemma global_variance_ind_rn i napp :
  global_variance_gen (lookup_env Σ0) (IndRef i) napp = AllEqual \/
  global_variance_gen (lookup_env Σ0) (IndRef i) napp =
  global_variance_gen (lookup_env Σ') (IndRef (rni i)) napp.
Proof.
  cbn [global_variance_gen].
  destruct (lookup_inductive_gen _ i) as [[m b]|] eqn:e; [|now left].
  destruct (lookup_inductive_rn _ _ _ e) as [m' [e' a]]. rw e' /=.
  rw rename_destArity_nil. destruct destArity as [[ctx s]|]; cbn; [|now left].
  rw rename_context_assumptions (rma_variance _ _ _ a). now right.
Qed.

Lemma global_variance_cstr_rn i k napp :
  global_variance_gen (lookup_env Σ0) (ConstructRef i k) napp = AllEqual \/
  global_variance_gen (lookup_env Σ0) (ConstructRef i k) napp =
  global_variance_gen (lookup_env Σ') (ConstructRef (rni i) k) napp.
Proof.
  cbn [global_variance_gen]. rw /lookup_constructor_gen.
  destruct (lookup_inductive_gen _ i) as [[m b]|] eqn:e; [|now left].
  destruct (lookup_inductive_rn _ _ _ e) as [m' [e' a]]. rw e' /= nth_error_map.
  destruct nth_error; cbn; [|now left]. rw (rma_npars _ _ _ a). now right.
Qed.

Lemma cmp_opt_variance_rn v v'  u u' : v = AllEqual \/ v = v' ->
  cmp_opt_variance (eq_universe Σ)  v u u' ->
  cmp_opt_variance (eq_universe Σx)  v' u u'.
Proof.
  intros [->| <-] h.
  - apply cmp_instance_opt_variance. cbn in *. now apply cui_rn.
  - destruct v; cbn in *; auto.
    + now apply cui_rn.
    + destruct h as [h|h]; [left; now apply cui_rn|right].
      eapply cmp_universe_instance_variance_impl; [..|exact h]; apply cuniv_rn.
Qed.

Lemma cindu_rn  i napp u u' :
  conv_Ind_univ Σ  i napp u u' -> conv_Ind_univ Σx  (rni i) napp u u'.
Proof. apply cmp_opt_variance_rn, global_variance_ind_rn. Qed.

Lemma cctru_rn  i k napp u u' :
  conv_Construct_univ Σ  i k napp u u' -> conv_Construct_univ Σx  (rni i) k napp u u'.
Proof. apply cmp_opt_variance_rn, global_variance_cstr_rn. Qed.

Lemma rename_destInd t :
  destInd (rn t) = option_map (fun p => (rni p.1, p.2)) (destInd t).
Proof. destruct t; reflexivity. Qed.

Lemma rename_check_one_fix d :
  check_one_fix (nested_map_def f d) = option_map f (check_one_fix d).
Proof.
  destruct d as [na ty b arg ds]. rw /check_one_fix /nested_map_def /map_def /=.
  have := rename_decompose_prod_assum_up [] ty. cbn [rename_context map_context map].
  intros ->. destruct decompose_prod_assum_up as [ctx t]; cbn.
  have e : smash_context [] (rnc ctx) = rnc (smash_context [] ctx).
  { now rw rename_smash_context. }
  rw e /nested_map_context /map_context -map_rev nth_error_map.
  destruct nth_error as [d|] => //=. rw rename_strip_up rename_destInd.
  destruct destInd as [[[mind i] u]|] => //.
Qed.

Lemma rename_check_one_cofix d :
  check_one_cofix (nested_map_def f d) = option_map f (check_one_cofix d).
Proof.
  destruct d as [na ty b arg ds]. rw /check_one_cofix /nested_map_def /map_def /=.
  have := rename_decompose_prod_assum_up [] ty. cbn [rename_context map_context map].
  intros ->. destruct decompose_prod_assum_up as [ctx t]; cbn. rw rename_strip_up rename_destInd.
  destruct destInd as [[[mind i] u]|] => //.
Qed.

Lemma map_option_out_map_option_map {A B} (g : A -> B) l :
  map_option_out (map (option_map g) l) = option_map (map g) (map_option_out l).
Proof.
  induction l as [|[a|] l ih]; cbn; auto. rw ih. destruct (map_option_out l); reflexivity.
Qed.

Lemma forallb_eqb_map_f (ind : kername) inds :
  forallb (eqb ind) inds -> forallb (eqb (f ind)) (map f inds).
Proof.
  rw forallb_map. apply forallb_impl => x _.
  intros h. apply ReflectEq.eqb_eq in h. subst x. apply ReflectEq.eqb_refl.
Qed.

Lemma isLambda_up_rn t : isLambda_up (nested_map_names f t) = isLambda_up t.
Proof. induction t; cbn; auto. Qed.

Lemma wffix_rn mfix : wf_fixpoint Σ mfix -> wf_fixpoint Σx (map (nested_map_def f) mfix).
Proof.
  rw /wf_fixpoint /wf_fixpoint_gen.
  move/andb_and => [hl]. rw forallb_map.
  have -> : forallb (fun x => (isLambda_up ∘ dbody) (nested_map_def f x)) mfix = forallb (isLambda_up ∘ dbody) mfix.
  { apply forallb_ext => [[]] /= *; apply isLambda_up_rn. }
  rw hl /=.
  have -> : map check_one_fix (map (nested_map_def f) mfix) = map (option_map f) (map check_one_fix mfix).
  { rw !map_map. apply map_ext, rename_check_one_fix. }
  rw map_option_out_map_option_map.
  destruct map_option_out as [[|ind inds]|] => //=.
  move/andb_and => [] /andb_and [he hk] hp.
  rw (forallb_eqb_map_f _ _ he) (rra_kind _ _ rec_agree _ _ hk) (rra_noproj _ _ rec_agree _ hp) //.
Qed.

Lemma wfcofix_rn mfix : wf_cofixpoint Σ mfix -> wf_cofixpoint Σx (map (nested_map_def f) mfix).
Proof.
  rw /wf_cofixpoint /wf_cofixpoint_gen.
  have -> : map check_one_cofix (map (nested_map_def f) mfix) = map (option_map f) (map check_one_cofix mfix).
  { rw !map_map. apply map_ext, rename_check_one_cofix. }
  rw map_option_out_map_option_map.
  destruct map_option_out as [[|ind inds]|] => //=.
  move/andb_and => [he hk].
  rw (forallb_eqb_map_f _ _ he) (rra_kind _ _ rec_agree _ _ hk) //.
Qed.

(** ** Case and fixpoint premises *)
Lemma eq_context_upto_names_rn Γ Δ :
  eq_context_upto_names Γ Δ -> eq_context_upto_names (rnc Γ) (rnc Δ).
Proof.
  induction 1 as [|d d' Γ Δ hd _ ih]; [constructor|].
  rw !rename_context_cons. constructor; [|exact ih].
  destruct hd; constructor; assumption.
Qed.

Local Abbreviation WFL := (fun (_ : global_env_ext) Δ =>
  All_local_env (fun Γ0 => lift_typing0 (Trel_conj (typing Σ Γ0) (rename_ty Γ0))) Δ).
Local Abbreviation TYP := (fun _ : global_env_ext => Prop_local_conj (typing Σ) rename_ty).

Lemma csc_rn Γ ci p ps m b indices predctx m' :
  rename_mib_agree f m m' ->
  case_side_conditions WFL TYP Σ Γ ci p ps m b indices predctx ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σx (rnc Γ)
    (mk_case_info (rni ci.(ci_ind)) ci.(ci_npar) ci.(ci_relevance)) (nested_map_predicate f p) ps
    m' (rename_oib f b) (map rn indices) (rnc predctx).
Proof.
  intros a [enp wfp cons wfpc cpc ae er ii nc ne ie se]. econstructor.
  - rw (rma_npars _ _ _ a) //.
  - exact (rename_wf_predicate f _ _ _ _ a wfp).
  - rw (rma_universes _ _ _ a). now apply cie_rn.
  - rw -rename_context_app. now apply wfl_rn.
  - cbn. rw -(rename_ind_predicate_context f _ _ a). exact (eq_context_upto_names_rn _ _ cpc).
  - exact ae.
  - exact er.
  - rw -(rename_ind_telescope _ _ _ _ _ a). cbn. rw -map_app. exact (ctxi_rev_rn _ _ _ ii).
  - rw (rma_finite _ _ _ a) //.
  - rw rename_eta_record //.
  - cbn. now rw ie.
  - exact se.
Qed.

Lemma cbt_rn Γ ci p ps m b ptm brs m' :
  rename_mib_agree f m m' ->
  case_branch_typing WFL TYP Σ Γ ci p ps m b ptm brs ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σx (rnc Γ)
    (mk_case_info (rni ci.(ci_ind)) ci.(ci_npar) ci.(ci_relevance)) (nested_map_predicate f p) ps
    m' (rename_oib f b) (rn ptm) (map (nested_map_branch f) brs).
Proof.
  intros a [wfb bt]. econstructor.
  - exact (rename_wf_branches f _ _ wfb).
  - change (ind_ctors (rename_oib f b)) with (map (rename_cstr f) (ind_ctors b)).
    apply All2i_map.
    eapply All2i_impl; [exact bt|]. cbn zeta.
    intros i c br [hc [hwf [[_ hb] [_ hty]]]].
    destruct (rename_case_branch_type f _ _ a ci.(ci_ind) b p br ptm i c) as [e1 e2].
    cbn zeta in e1, e2. split; [|split; [|split]].
    + cbn. rw -(rename_cstr_branch_context f _ _ a). exact (eq_context_upto_names_rn _ _ hc).
    + rw -e1 -rename_context_app. now apply wfl_rn.
    + rw -e1 -e2 -rename_context_app. exact hb.
    + rw -e1 -e2 -rename_context_app. exact hty.
Qed.

Lemma odt_rn Γ mfix :
  All (on_def_type (fun Γ => lift_typing0 (TPr Γ)) Γ) mfix ->
  All (on_def_type (lift_typing typing Σx) (rnc Γ)) (map (nested_map_def f) mfix).
Proof. intros h. apply All_map. eapply All_impl; [exact h|]. intros d hd. exact (lt_rn _ _ hd). Qed.

Lemma odb_rn Γ mfix :
  All (on_def_body (fun Γ => lift_typing0 (TPr Γ)) (fix_context mfix) Γ) mfix ->
  All (on_def_body (lift_typing typing Σx) (fix_context (map (nested_map_def f) mfix)) (rnc Γ))
    (map (nested_map_def f) mfix).
Proof.
  intros h. apply All_map. eapply All_impl; [exact h|]. intros d hd.
  rw /on_def_body in hd. have h' := lt_rn _ _ hd.
  rw rename_context_app /judgment_map /= (nested_map_names_lift f) in h'.
  rw /on_def_body rename_fix_context /= rename_context_length. exact h'.
Qed.

Lemma rename_ob_lambda ob : ob_lambda (rename_ob ob) = rn (ob_lambda ob).
Proof. rw /ob_lambda rename_it_mkLambda_or_LetIn //. Qed.
Lemma rename_ob_pi ob : ob_pi (rename_ob ob) = rn (ob_pi ob).
Proof. rw /ob_pi rename_it_mkProd_or_LetIn //. Qed.
Lemma rename_ob_pi_sort ob : ob_pi_sort (rename_ob ob) = ob_pi_sort ob.
Proof. rw /ob_pi_sort /= rename_it_sort_of_prod //. Qed.

Lemma obs_rn Γ mfix : fix_guard Σ Γ mfix ->
  All (fun ob => (Σ ⨾ Γ ⊢ ob_lambda ob : ob_pi ob × rename_ty Γ (ob_lambda ob) (ob_pi ob)) *
     (Σ ⨾ Γ ⊢ ob_pi ob : tSort (ob_pi_sort ob) × rename_ty Γ (ob_pi ob) (tSort (ob_pi_sort ob))))
    (guard_obligations Σ mfix) ->
  All (on_obligation (typing Σx) (rnc Γ)) (guard_obligations Σx (map (nested_map_def f) mfix)).
Proof.
  intros hg h.
  have hall : All (on_obligation (typing Σx) (rnc Γ)) (map rename_ob (guard_obligations Σ mfix)).
  { apply All_map. eapply All_impl; [exact h|]. intros ob [[_ h1] [_ h2]].
    rw /on_obligation rename_ob_lambda rename_ob_pi rename_ob_pi_sort. split; assumption. }
  rw (guard_obligations_rename_inductives f Σ0 Σ' φ Γ mfix rename_ria hg hall). exact hall.
Qed.

Lemma rename_on_free_vars0 t : on_free_vars xpred0 t -> on_free_vars xpred0 (rn t).
Proof.
  have e : forall u, on_free_vars xpred0 u = closedn 0 u.
  { intros u. rw closedP_on_free_vars. apply on_free_vars_ext. intros i. reflexivity. }
  rw !e (nested_map_names_closed f) //.
Qed.

Lemma rename_on_free_vars_ctx0 Γ : on_free_vars_ctx xpred0 Γ -> on_free_vars_ctx xpred0 (rnc Γ).
Proof.
  rw !(on_free_vars_ctx_all_term _ _ sProp).
  have e := rename_it_mkProd_or_LetIn f Γ sProp (tSort sProp). cbn in e |- *. rw -e.
  apply rename_on_free_vars0.
Qed.

Lemma rename_prim_type p cst : rn (prim_type p cst) = prim_type (map_prim rn p) cst.
Proof. destruct p as [? []]; reflexivity. Qed.

Lemma rename_prim_val_tag p : prim_val_tag (map_prim rn p) = prim_val_tag p.
Proof. destruct p as [? []]; reflexivity. Qed.

Lemma prim_rn Γ p :
  primitive_typing_hyps (fun _ => Prop_local_conj (typing Σ) rename_ty) Σ Γ p ->
  primitive_typing_hyps typing Σx (rnc Γ) (map_prim rn p).
Proof.
  intros h. destruct h as [i|fl|s|a wfl [_ hty] [_ hdef] hvalue]; cbn; try constructor.
  - now apply wfuniv_rn.
  - exact hty.
  - exact hdef.
  - apply All_map. eapply All_impl; [exact hvalue|]. now intros x [_ hx].
Qed.

Lemma rename_primitive_invariants tag d :
  primitive_invariants tag d -> primitive_invariants tag (rename_cst f d).
Proof.
  destruct tag; cbn; intros [h1 h2 h3]; split; cbn; rw ?h1 ?h2 ?h3 //.
Qed.

Lemma primc_rn tag cst : primitive_constant Σ0 tag = Some cst -> primitive_constant Σ' tag = Some cst.
Proof. exact (lookup_agree_primitive_constant Σ0 (rename_universe_view Σ0 Σ') tag cst univ_view). Qed.

(** Type-valued forms of [rename_declared_inductive]/[_constructor]: the
    target block is determined by the lookup. *)
Lemma ex_lookup_sig kn (P : mutual_inductive_body -> Prop) :
  (forall m', P m' -> lookup_env Σ' kn = Some (InductiveDecl m')) ->
  (exists m', P m') -> ∑ m', P m'.
Proof.
  intros hl hex. destruct (lookup_env Σ' kn) as [[c|m']|] eqn:e.
  1,3: exfalso; destruct hex as [m' hm]; have e' := hl _ hm; congruence.
  exists m'. destruct hex as [m'' hm]. have e' := hl _ hm.
  have em : m'' = m' by congruence. subst m''. exact hm.
Qed.

Lemma rename_declared_inductive_sig ind m b : declared_inductive Σ0 ind m b ->
  ∑ m', declared_inductive Σ' (rni ind) m' (rename_oib f b) × rename_mib_agree f m m'.
Proof.
  intros hd.
  destruct (ex_lookup_sig (inductive_mind (rni ind))
    (fun m' => declared_inductive Σ' (rni ind) m' (rename_oib f b) /\ rename_mib_agree f m m'))
    as [m' [h1 h2]].
  - intros m' [[hm _] _]. exact (proj1 (lookup_global_Some_iff_In_NoDup _ _ _ fresh_target) hm).
  - exact (rename_declared_inductive f _ _ _ _ _ agree hd).
  - now exists m'.
Qed.

Lemma rename_declared_constructor_sig ind k m b c : declared_constructor Σ0 (ind, k) m b c ->
  ∑ m', declared_constructor Σ' (rni ind, k) m' (rename_oib f b) (rename_cstr f c) ×
    rename_mib_agree f m m'.
Proof.
  intros hd.
  destruct (ex_lookup_sig (inductive_mind (rni ind))
    (fun m' => declared_constructor Σ' (rni ind, k) m' (rename_oib f b) (rename_cstr f c) /\
      rename_mib_agree f m m')) as [m' [h1 h2]].
  - intros m' [[[hm _] _] _]. exact (proj1 (lookup_global_Some_iff_In_NoDup _ _ _ fresh_target) hm).
  - exact (rename_declared_constructor f _ _ _ _ _ _ _ agree hd).
  - now exists m'.
Qed.

Lemma rename_declared_projection_sig p m b c pd : declared_projection Σ0 p m b c pd ->
  ∑ m', declared_projection Σ' (mkProjection (rni p.(proj_ind)) p.(proj_npars) p.(proj_arg))
      m' (rename_oib f b) (rename_cstr f c) (rename_proj f pd) × rename_mib_agree f m m'.
Proof.
  intros [hc [hp hn]]. destruct (rename_declared_constructor_sig _ _ _ _ _ hc) as [m' [hc' a]].
  exists m'. split; [|exact a]. split; [exact hc'|split].
  - cbn. rw nth_error_map hp //.
  - cbn. rw (rma_npars _ _ _ a) //.
Qed.

(** ** Renaming typed conversion *)

Local Abbreviation CPr := (fun Δ t u A =>
  ((@convSpec0 cf gc typing Σ Δ  t u A) × rename_cu Δ  t u A)%type).
Local Abbreviation CSx := (fun Δ t u A => @convSpec0 cf gc typing Σx Δ  t u A).

Lemma cci_rn Γ args args' Δ :
  conv_ctx_inst CPr Γ args args' Δ ->
  conv_ctx_inst CSx (rnc Γ) (map rn args) (map rn args') (rnc Δ).
Proof.
  induction 1 as [|na s t i i' inst inst' Δ [_ hi] _ ih|na s b t inst inst' Δ _ ih].
  - constructor.
  - rw rename_context_cons /=. constructor; [exact hi|].
    rw -(rename_subst_telescope f [i]). exact ih.
  - rw rename_context_cons /=. constructor.
    rw -(rename_subst_telescope f [b]). exact ih.
Qed.

Lemma cci_rev_rn Γ args args' Δ :
  conv_ctx_inst CPr Γ args args' (List.rev Δ) ->
  conv_ctx_inst CSx (rnc Γ) (map rn args) (map rn args') (List.rev (rnc Δ)).
Proof.
  intros h. have e : List.rev (rnc Δ) = rnc (List.rev Δ).
  { rw /nested_map_context /map_context map_rev //. }
  rw e. now apply cci_rn.
Qed.

Lemma rename_inst_case_predicate_context p :
  rnc (inst_case_predicate_context p) = inst_case_predicate_context (nested_map_predicate f p).
Proof. rw /inst_case_predicate_context rename_inst_case_context //. Qed.

Lemma rename_inst_case_branch_context p br :
  rnc (inst_case_branch_context p br) =
  inst_case_branch_context (nested_map_predicate f p) (nested_map_branch f br).
Proof. rw /inst_case_branch_context rename_inst_case_context //. Qed.

Lemma cumpred_rn Γ p p' ptel ps :
  conv_predicate CPr (eq_universe Σ ) Γ p p' ptel ps ->
  conv_predicate CSx (eq_universe Σx ) (rnc Γ)
    (nested_map_predicate f p) (nested_map_predicate f p') (rnc ptel) ps.
Proof.
  intros [hc [[hu] [he [_ hr]]]]. split; [|split; [|split]].
  - cbn. rw -!map_app. exact (cci_rn _ _ _ _ hc).
  - constructor. now apply cui_rn.
  - exact (eq_context_upto_names_rn _ _ he).
  - rw /rename_cu rename_context_app rename_inst_case_predicate_context in hr. exact hr.
Qed.

Lemma cumbrs_rn Γ p brs brs' typs :
  conv_branches CPr Γ p brs brs' typs ->
  conv_branches CSx (rnc Γ) (nested_map_predicate f p)
    (map (nested_map_branch f) brs) (map (nested_map_branch f) brs') (map rn typs).
Proof.
  rw /conv_branches. induction 1 as [|br br' ty brs brs' typs [he [_ hb]] _ ih];
    cbn; constructor; [|exact ih].
  split.
  - exact (eq_context_upto_names_rn _ _ he).
  - rw /rename_cu rename_context_app rename_inst_case_branch_context in hb. exact hb.
Qed.

Lemma cummfix_rn Γ mfix mfix' :
  conv_mfixpoint CPr (eq_sort Σ ) Γ mfix mfix' ->
  conv_mfixpoint CSx (eq_sort Σx ) (rnc Γ)
    (map (nested_map_def f) mfix) (map (nested_map_def f) mfix').
Proof.
  rw /conv_mfixpoint rename_fix_context.
  generalize (fix_context mfix) => Δ.
  induction 1 as [|d d' l l' [[_ ht] [[_ hb] [hr [hn [hs]]]]] _ ih]; cbn; constructor; [|exact ih].
  rw /rename_cu rename_context_app (nested_map_names_lift f) in hb.
  cbn. split; [exact ht|split; [|split; [exact hr|split; [exact hn|constructor; exact (csort_rn _ _ hs)]]]].
  rw rename_context_length. exact hb.
Qed.

Lemma cummfix_up_rn Γ mfix mfix' :
  conv_mfixpoint_up CPr (leq_sort (global_ext_constraints Σ)) Γ mfix mfix' ->
  conv_mfixpoint_up CSx (leq_sort (global_ext_constraints Σx)) (rnc Γ)
    (map (nested_map_def f) mfix) (map (nested_map_def f) mfix').
Proof.
  rw /conv_mfixpoint_up. intros h. apply All2_map.
  eapply All2_impl; [exact h|].
  intros d d' [[_ ht] [[hb] [[hr] [[hn] [hs]]]]]. cbn.
  split; [exact ht|]. split; [constructor; now rw hb|]. split; [now constructor|].
  split; [constructor; cbn; congruence|]. constructor. exact (lsort_rn _ _ hs).
Qed.

Lemma cumprims_rn Γ p p' :
  conv_prims CPr (eq_universe Σ ) Γ p p' ->
  conv_prims CSx (eq_universe Σx ) (rnc Γ) (map_prim rn p) (map_prim rn p').
Proof.
  intros h. destruct h as [i|fl|s|a a' hu [_ ht] [_ hd] hv]; cbn; try constructor.
  - exact (cuniv_rn  _ _ hu).
  - exact ht.
  - exact hd.
  - apply All2_map. eapply All2_impl; [exact hv|]. now intros x y [_ hx].
Qed.

Lemma isrel_rn Γ A :
  is_relevant (fun _ => Prop_local_conj (typing Σ) rename_ty) Σ Γ A ->
  is_relevant typing Σx (rnc Γ) (rn A).
Proof. intros [s [[_ h] hr]]. exists s. split; [exact h|exact hr]. Qed.

Lemma isirrel_rn Γ A :
  is_irrelevant (fun _ => Prop_local_conj (typing Σ) rename_ty) Σ Γ A ->
  is_irrelevant typing Σx (rnc Γ) (rn A).
Proof. intros [s [[_ h] hr]]. exists s. split; [exact h|exact hr]. Qed.

Lemma rn_arity_up_sort T s' : arity_up_sort (rn T) s' = arity_up_sort T s'.
Proof. induction T; cbn [nested_map_names arity_up_sort]; first [reflexivity|f_equal; assumption]. Qed.

Lemma rn_arity_up T s' : rn (arity_up T s') = arity_up (rn T) s'.
Proof.
  induction T; cbn [nested_map_names arity_up]; try reflexivity.
  rw rn_arity_up_sort. f_equal. assumption.
Qed.

Lemma rn_arity_relevant T : arity_relevant T -> arity_relevant (rn T).
Proof.
  induction T; cbn [nested_map_names arity_relevant]; try discriminate; [easy|].
  move/andP=> [hs hB]. now rw hs (IHT2 hB).
Qed.

Ltac rnsimpl := rw /rename_ty /rename_cu /=;
  rw ?(nested_map_names_lift f) ?(nested_map_names_subst f) ?(nested_map_names_instance f) ?map_app /=.

Theorem typing_rename_all :
  (forall Γ t T, Σ ⨾ Γ ⊢ t : T -> rename_ty Γ t T) ×
  (forall Γ  t u A, @convSpec0 cf gc typing Σ Γ  t u A -> rename_cu Γ  t u A).
Proof.
  apply typing_convSpec0_ind.
  - (* Rel *) intros Γ n decl wf hn. rnsimpl.
    have hn' : nth_error (rnc Γ) n = Some (map_decl rn decl).
    { rw /nested_map_context /map_context nth_error_map hn //. }
    exact (type_Rel _ _ _ _ (wfl_rn _ wf) hn').
  - (* Sort *) intros Γ s wf hs. rnsimpl. apply type_Sort; [exact (wfl_rn _ wf)|now apply wfsort_rn].
  - (* Prod *) intros Γ na A B s1 s2 hA _ hB. rnsimpl. eapply type_Prod; [exact (lt_rn _ _ hA)|exact hB].
  - (* Lambda *) intros Γ na A t B s1 s2 hA _ hB _ ht. rnsimpl.
    eapply type_Lambda; [exact (lt_rn _ _ hA)|exact hB|exact ht].
  - (* LetIn *) intros Γ na b B t A s sA hb _ hA _ ht. rnsimpl.
    eapply type_LetIn; [exact (lt_rn _ _ hb)|exact hA|exact ht].
  - (* App *) intros Γ t na A B sA sB u hA _ hB _ ht _ hu. rnsimpl.
    eapply type_App; [exact (lt_rn _ _ hA)|exact hB|exact ht|exact hu].
  - (* Const *) intros Γ cst u decl wf hd hc. rnsimpl.
    have hd' := rename_declared_constant f _ _ _ _ agree hd.
    eapply (type_Const _ _ _ _ (rename_cst f decl)); [exact (wfl_rn _ wf)|exact hd'|now apply cie_rn].
  - (* Ind *) intros Γ ind u args m b wf hd hc hi. rnsimpl.
    destruct (rename_declared_inductive_sig _ _ _ hd) as [m' [hd' a]].
    eapply (type_Ind _ _ _ _ _ m' (rename_oib f b)); [exact (wfl_rn _ wf)|exact hd'| |].
    + rw (rma_universes _ _ _ a). now apply cie_rn.
    + rw -(rename_ind_telescope _ _ _ _ _ a). exact (ctxi_rev_rn _ _ _ hi).
  - (* Construct *) intros Γ ind i u args m b c wf hd hc hi. rw /rename_ty.
    destruct (rename_declared_constructor_sig _ _ _ _ _ hd) as [m' [hd' a]].
    rw (rename_cstr_node_type _ _ _ _ _ _ _ a).
    eapply (type_Construct _ _ _ _ _ _ m' (rename_oib f b)); [exact (wfl_rn _ wf)|exact hd'| |].
    + rw (rma_universes _ _ _ a). now apply cie_rn.
    + rw -(rename_cstr_telescope _ _ _ _ _ _ a). exact (ctxi_rev_rn _ _ _ hi).
  - (* Case *) intros Γ ci p c brs indices ps m b predctx ptm hd _ hret _ hc hcsc hcbt _ hty.
    rw /rename_ty rename_tCase rename_case_type in hty |- *.
    destruct (rename_declared_inductive_sig _ _ _ hd) as [m' [hd' a]].
    have ep := rename_case_predicate_context f _ _ a ci b p.
    rw /rename_ty rename_context_app ep in hret.
    rw /predctx ep. rw /predctx ep in hty.
    have em := rename_case_motive f predctx p. rw /predctx ep in em.
    eapply type_Case; [exact hd'|exact hret| | | |].
    + rw /rename_ty /= map_app in hc. exact hc.
    + apply case_side_conditions_c_of. have h := csc_rn _ _ _ _ _ _ _ _ _ a hcsc. rw /predctx ep in h. exact h.
    + apply case_branch_typing_c_of. have h := cbt_rn _ _ _ _ _ _ _ _ _ a hcbt. rw /ptm /predctx em in h. exact h.
    + exact hty.
  - (* Proj *) intros Γ p c u m b cd pd args s hd hc _ hct hlen hci _ hst hcs.
    destruct (rename_declared_projection_sig _ _ _ _ _ hd) as [m' [hd' a]].
    have e : rn (subst0 (c :: List.rev args) (proj_type pd)@[u]) =
      subst0 (rn c :: List.rev (map rn args)) (proj_type (rename_proj f pd))@[u].
    { rw (nested_map_names_subst f) (nested_map_names_instance f) /= map_rev //. }
    have hst' : Σx ;;; rnc Γ |- subst0 (rn c :: List.rev (map rn args)) (proj_type (rename_proj f pd))@[u] : tSort s.
    { rw -e. exact hst. }
    rw /rename_ty e.
    eapply (type_Proj _ _ _ (rn c) u m' (rename_oib f b) (rename_cstr f cd) (rename_proj f pd)
      (map rn args) s); [exact hd'| |exact hct| | |exact hst'|].
    + rw (rma_universes _ _ _ a). now apply cie_rn.
    + rw length_map hlen (rma_npars _ _ _ a) //.
    + rw (rma_params _ _ _ a) -rename_subst_instance_context. exact (ctxi_rev_rn _ _ _ hci).
    + exact (csort_rn _ _ hcs).
  - (* Fix *) intros Γ mfix n decl wf hg hn hty hbody _ hwf hobs. rnsimpl.
    change (rn (dtype decl)) with (dtype (nested_map_def f decl)).
    eapply (type_Fix _ _ (map (nested_map_def f) mfix) n (nested_map_def f decl)).
    + exact (wfl_rn _ wf).
    + exact (rename_fix_guard _ _ hg).
    + rw nth_error_map hn //.
    + exact (odt_rn _ _ hty).
    + exact (odb_rn _ _ hbody).
    + exact (wffix_rn _ hwf).
    + exact (obs_rn _ _ hg hobs).
  - (* CoFix *) intros Γ mfix n decl wf hg hn hty hbody _ hwf. rnsimpl.
    change (rn (dtype decl)) with (dtype (nested_map_def f decl)).
    eapply (type_CoFix _ _ (map (nested_map_def f) mfix) n (nested_map_def f decl)).
    + exact (wfl_rn _ wf).
    + exact (rename_cofix_guard _ _ hg).
    + rw nth_error_map hn //.
    + exact (odt_rn _ _ hty).
    + exact (odb_rn _ _ hbody).
    + exact (wfcofix_rn _ hwf).
  - (* Prim *) intros Γ p prim_ty cdecl wf hp hd hinv hh. rnsimpl. rw rename_prim_type.
    eapply (type_Prim _ _ _ _ (rename_cst f cdecl)).
    + exact (wfl_rn _ wf).
    + rw rename_prim_val_tag. exact (primc_rn _ _ hp).
    + exact (rename_declared_constant f _ _ _ _ agree hd).
    + rw rename_prim_val_tag. exact (rename_primitive_invariants _ _ hinv).
    + exact (prim_rn _ _ hh).
  - (*  *) intros Γ t A B s _ ht _ hB _ hc. eapply type_Conv; [exact ht|exact hB|exact hc].
  - (* Up *) intros Γ A s s' _ hA hs hl. rnsimpl.
    eapply type_Up; [exact hA|now apply wfsort_rn|exact (lsort_rn _ _ hl)].
  - (* Raise *) intros Γ t A s s' _ ht _ hA hs hl. rnsimpl.
    eapply type_Raise; [exact ht|exact hA|now apply wfsort_rn|exact (lsort_rn _ _ hl)].
  - (* Lower *) intros Γ t A s s' _ ht _ hA hs hl. rnsimpl.
    eapply type_Lower; [exact ht|exact hA|now apply wfsort_rn|exact (lsort_rn _ _ hl)].
  - (* UpA *) intros Γ na sA sB A B s s' sT sU g wf _ hg _ hT hc hrel hs hl _ hU.
    rw /rename_ty in hg hT hU |- *. rw rn_arity_up in hU |- *.
    cbn [nested_map_names] in hg, hT, hU |- *.
    eapply type_UpA; [exact hg|exact hT|rw (nested_map_names_arity_concl f); exact hc
      |exact (rn_arity_relevant (tProd na sA sB A B) hrel)|now apply wfsort_rn|exact (lsort_rn _ _ hl)|exact hU].
  - (* Nat *) intros Γ key value md view wf found.
    have declared : declared_inductive Σ0 (mkInd key 0) md (literal_rule_body _ _ view).
    { split; [apply declared_minductive_from_gen; exact found|exact (literal_rule_body_lookup _ _ view)]. }
    destruct (rename_declared_inductive_sig _ _ _ declared) as [md' [target agreement]].
    rw /rename_ty /=.
    eapply type_Nat with (view := literal_rule_rename f key md md' view agreement).
    + exact (wfl_rn _ wf).
    + exact (proj1 (lookup_global_Some_iff_In_NoDup _ _ _ fresh_target) (proj1 target)).
  - (* Str *) intros Γ n p e _ _ he hu hs.
    rw /rename_ty /= in he |- *.
    eapply type_Str; [exact he| |exact (string_shape_nested_map f n p e hs)].
    destruct (andb_prop _ _ hu) as [hc hb]. apply andb_true_intro; split.
    { destruct n; exact hc. }
    have names : string_names_inductives (nested_map_string_names f n) =
      map (nested_map_inductive f) (string_names_inductives n) by (destruct n; reflexivity).
    rewrite names forallb_map. eapply forallb_impl; [|exact hb].
    intros [k i] _. unfold registered_inductive, nested_map_inductive; cbn [inductive_mind inductive_ind].
    intros hk. cbn [fst] in hk |- *. revert hk.
    generalize (ra_lookup_inductive _ _ _ agree k). destruct (lookup_env Σ0 k) as [[|m]|]; intros h hk; try discriminate hk.
    destruct (h _ eq_refl) as [m' [-> a]].
    destruct (nth_error (ind_bodies m) i) eqn:eb; [|discriminate].
    now rewrite (rma_bodies _ _ _ a _ _ eb).
  - (* Trans *) intros Γ  t u v A hfv _ h1 _ h2.
    eapply conv_Trans; [exact (rename_on_free_vars_ctx0 _ hfv)|exact h1|exact h2].
  - (* Sym *) intros Γ  t u A _ h. eapply conv_Sym; exact h.
  - (* Refl *) intros Γ  t A _ h. eapply conv_Refl; exact h.
  - (*  *) intros Γ  t u A B s _ h _ hB _ hc. eapply conv_Conv; [exact h|exact hB|exact hc].
  - (* Ind *) intros Γ  i u u' args args' m b wf hd hc hc' hcu hci. rnsimpl.
    destruct (rename_declared_inductive_sig _ _ _ hd) as [m' [hd' a]].
    eapply (conv_Ind _ _ _  _ _ _ _ _ m' (rename_oib f b)); [exact (wfl_rn _ wf)|exact hd'| | | |].
    1,2: rw (rma_universes _ _ _ a); now apply cie_rn.
    + exact (cui_rn _ _ hcu).
    + rw -(rename_ind_telescope _ _ _ _ _ a). exact (cci_rev_rn _ _ _ _ hci).
  - (* Construct *) intros Γ  i k u u' args args' m b c wf hd hc hc' hcu hci. rw /rename_cu.
    destruct (rename_declared_constructor_sig _ _ _ _ _ hd) as [m' [hd' a]].
    rw (rename_cstr_node_type _ _ _ _ _ _ _ a).
    eapply (conv_Construct _ _ _  _ _ _ _ _ _ m' (rename_oib f b)); [exact (wfl_rn _ wf)|exact hd'| | | |].
    1,2: rw (rma_universes _ _ _ a); now apply cie_rn.
    + exact (cui_rn _ _ hcu).
    + rw -(rename_cstr_telescope _ _ _ _ _ _ a). exact (cci_rev_rn _ _ _ _ hci).
  - (* Sort *) intros Γ  s s' wf hs hs' hc. rnsimpl.
    eapply conv_Sort; [exact (wfl_rn _ wf)|now apply wfsort_rn|now apply wfsort_rn|exact (csort_rn _ _ hc)].
  - (* Const *) intros Γ  c decl u u' wf hd hc hc' hcu. rnsimpl.
    eapply (conv_Const _ _ _  _ (rename_cst f decl)); [exact (wfl_rn _ wf)|exact (rename_declared_constant f _ _ _ _ agree hd)| | |].
    1,2: now apply cie_rn.
    exact (cui_rn _ _ hcu).
  - (* App *) intros Γ  na na' t t' u u' A A' B B' sA sA' sB sB' hna hsA hwA hsB hwB hA _ hAA _ hBB _ htt _ huu.
    rnsimpl. eapply conv_App; [exact hna|exact (csort_rn _ _ hsA)|now apply wfsort_rn|exact (csort_rn _ _ hsB)|now apply wfsort_rn|exact (lt_rn _ _ hA)|exact hAA|exact hBB|exact htt|exact huu].
  - (* Lambda *) intros Γ  na na' ty ty' codom codom' s s' s2 s2' t t' hna hs hws hs2 hws2 hty _ h1 _ h2 _ h3.
    rnsimpl. eapply conv_Lambda; [exact hna|exact (csort_rn _ _ hs)|now apply wfsort_rn|exact (csort_rn _ _ hs2)|now apply wfsort_rn|exact (lt_rn _ _ hty)|exact h1|exact h2|exact h3].
  - (* Prod *) intros Γ  na na' a a' b b' s1 s1' s2 s2' hna hs1 hw1 hs2 hw2 ha _ h1 _ h2.
    rnsimpl. eapply conv_Prod; [exact hna|exact (csort_rn _ _ hs1)|now apply wfsort_rn|exact (csort_rn _ _ hs2)|now apply wfsort_rn|exact (lt_rn _ _ ha)|exact h1|exact h2].
  - (* LetIn *) intros Γ  na na' t t' ty ty' codom codom' s s' s2 u u' hna hs hws hty _ h1 _ h2 _ h3 _ h4.
    rnsimpl. eapply conv_LetIn; [exact hna|exact (csort_rn _ _ hs)|now apply wfsort_rn|exact (lt_rn _ _ hty)|exact h1|exact h2|exact h3|exact h4].
  - (* Case *) intros Γ  ci p p' ps ps' c c' brs brs' typs indices indices' m b predctx ptm predctx' ptm'
      hd hps _ hret hcsc hcbt _ hty _ hret' hcsc' hcbt' hpred _ hc hbrs _ hcase.
    rw /rename_cu !rename_tCase rename_case_type.
    rw /rename_ty !rename_tCase rename_case_type in hty hcase.
    destruct (rename_declared_inductive_sig _ _ _ hd) as [m' [hd' a]].
    have ep := rename_case_predicate_context f _ _ a ci b p.
    have ep' := rename_case_predicate_context f _ _ a ci b p'.
    rw /rename_ty rename_context_app ep in hret.
    rw /rename_ty rename_context_app ep' in hret'.
    rw /predctx ep. rw /predctx ep in hty hcase.
    have em := rename_case_motive f predctx p. rw /predctx ep in em.
    have em' := rename_case_motive f predctx' p'. rw /predctx' ep' in em'.
    eapply conv_Case; [exact hd'|exact (csort_rn _ _ hps)|exact hret| | |exact hty|exact hret'| | | | | |exact hcase].
    + have h := csc_rn _ _ _ _ _ _ _ _ _ a hcsc. rw /predctx ep in h. exact h.
    + have h := cbt_rn _ _ _ _ _ _ _ _ _ a hcbt. rw /ptm /predctx em in h. exact h.
    + have h := csc_rn _ _ _ _ _ _ _ _ _ a hcsc'. rw /predctx' ep' in h. exact h.
    + have h := cbt_rn _ _ _ _ _ _ _ _ _ a hcbt'. rw /ptm' /predctx' em' in h. exact h.
    + have h := cumpred_rn _ _ _ _ _ hpred.
      have e : rnc (List.rev (ind_telescope m b (puinst p))) =
        List.rev (ind_telescope m' (rename_oib f b) (puinst (nested_map_predicate f p))).
      { rw -(rename_ind_telescope _ _ _ _ _ a) /nested_map_context /map_context map_rev //. }
      rw e in h. exact h.
    + rw /rename_cu /= map_app in hc. exact hc.
    + exact (cumbrs_rn _ _ _ _ _ hbrs).
  - (* Proj *) intros Γ  p c c' u u' m b cd pd args args' s s' hd hs hws hcu hc hc' hlen _ hst hci _ hcc hcs.
    destruct (rename_declared_projection_sig _ _ _ _ _ hd) as [m' [hd' a]].
    have e : rn (subst0 (c :: List.rev args) (proj_type pd)@[u]) =
      subst0 (rn c :: List.rev (map rn args)) (proj_type (rename_proj f pd))@[u].
    { rw (nested_map_names_subst f) (nested_map_names_instance f) /= map_rev //. }
    have hst' : Σx ;;; rnc Γ |- subst0 (rn c :: List.rev (map rn args)) (proj_type (rename_proj f pd))@[u] : tSort s.
    { rw -e. exact hst. }
    rw /rename_cu e /=.
    eapply (conv_Proj _ _ _  _ _ _ _ _ m' (rename_oib f b) (rename_cstr f cd) (rename_proj f pd));
      [exact hd'|exact (csort_rn _ _ hs)|now apply wfsort_rn|exact (cui_rn _ _ hcu)| | | |exact hst'| |exact hcc|exact (csort_rn _ _ hcs)].
    1,2: rw (rma_universes _ _ _ a); now apply cie_rn.
    + rw length_map hlen (rma_npars _ _ _ a) //.
    + rw (rma_params _ _ _ a) -rename_subst_instance_context. exact (cci_rev_rn _ _ _ _ hci).
  - (* Fix *) intros Γ  mfix mfix' idx decl hn wf hg hg' hty hbody hty' hbody' _ _ hwf hwf' hcm hobs hobs'.
    rnsimpl. change (rn (dtype decl)) with (dtype (nested_map_def f decl)).
    eapply conv_Fix; [rw nth_error_map hn //|exact (wfl_rn _ wf)
      |exact (rename_fix_guard _ _ hg)|exact (rename_fix_guard _ _ hg')
      |exact (odt_rn _ _ hty)|exact (odb_rn _ _ hbody)|exact (odt_rn _ _ hty')|exact (odb_rn _ _ hbody')
      |exact (wffix_rn _ hwf)|exact (wffix_rn _ hwf')|exact (cummfix_rn _ _ _ hcm)
      |exact (obs_rn _ _ hg hobs)|exact (obs_rn _ _ hg' hobs')].
  - (* CoFix *) intros Γ  mfix mfix' idx decl hn wf hg hg' hty hbody hty' hbody' _ _ hwf hwf' hcm.
    rnsimpl. change (rn (dtype decl)) with (dtype (nested_map_def f decl)).
    eapply conv_CoFix; [rw nth_error_map hn //|exact (wfl_rn _ wf)
      |exact (rename_cofix_guard _ _ hg)|exact (rename_cofix_guard _ _ hg')
      |exact (odt_rn _ _ hty)|exact (odb_rn _ _ hbody)|exact (odt_rn _ _ hty')|exact (odb_rn _ _ hbody')
      |exact (wfcofix_rn _ hwf)|exact (wfcofix_rn _ hwf')|exact (cummfix_rn _ _ _ hcm)].
  - (* Prim *) intros Γ  p p' prim_ty cdecl wf hp hd hinv hh hh' hcp. rnsimpl. rw rename_prim_type.
    eapply (conv_Prim _ _ _  _ _ _ (rename_cst f cdecl)).
    + exact (wfl_rn _ wf).
    + rw rename_prim_val_tag. exact (primc_rn _ _ hp).
    + exact (rename_declared_constant f _ _ _ _ agree hd).
    + rw rename_prim_val_tag. exact (rename_primitive_invariants _ _ hinv).
    + exact (prim_rn _ _ hh).
    + exact (prim_rn _ _ hh').
    + exact (cumprims_rn _ _ _ hcp).
  - (* beta *) intros Γ  na A t a B sA sB na' A' B' sA' sB' hA _ hB _ ht _ ha _ hl. rnsimpl.
    eapply conv_beta; [exact (lt_rn _ _ hA)|exact hB|exact ht|exact ha|exact hl].
  - (* zeta *) intros Γ  na A t a B sA sB hA _ ht _ hB. rnsimpl.
    eapply conv_zeta; [exact (lt_rn _ _ hA)|exact ht|exact hB].
  - (* rel *) intros Γ  i body decl wf hn hb. rnsimpl.
    eapply (conv_rel _ _ _  _ (rn body) (map_decl rn decl)); [exact (wfl_rn _ wf)| |rw /= hb //].
    rw /nested_map_context /map_context nth_error_map hn //.
  - (* iota_rel *) intros Γ  ci m b cd c u args p ps brs br indices predctx ptm hd hcu hrel _ hct hisr hn hci hnt _ hret hcsc hcbt _ hty hbr hlen.
    destruct (rename_declared_inductive_sig _ _ _ hd) as [m' [hd' a]].
    have ep := rename_case_predicate_context f _ _ a ci b p.
    have em := rename_case_motive f predctx p. rw /predctx ep in em.
    rw /rename_ty rename_context_app ep in hret.
    rw /rename_ty rename_case_type /predctx ep in hty.
    rw /rename_cu rename_tCase rename_case_type rename_iota_red /predctx ep.
    rw /rename_ty /= map_app in hct.
    change (rn (tConstruct ci c u args)) with (tConstruct (rni ci) c u (map rn args)) in hty |- *.
    eapply (conv_iota_rel _ _ _  (mk_case_info (rni ci) (ci_npar ci) (ci_relevance ci)) m' (rename_oib f b) (rename_cstr f cd)); [exact hd'|exact (cui_rn _ _ hcu)|exact hrel|exact hct| | | | |exact hret| | |exact hty| |].
    + have h := isrel_rn _ _ hisr. rw /= map_app in h. exact h.
    + change (ind_ctors (rename_oib f b)) with (map (rename_cstr f) (ind_ctors b)). rw nth_error_map hn //.
    + rw -(rename_cstr_telescope _ _ _ _ _ _ a). exact (ctxi_rev_rn _ _ _ hci).
    + have e := f_equal rn hnt. rw (rename_cstr_node_type _ _ _ _ _ _ _ a) /= map_app in e. exact e.
    + have h := csc_rn _ _ _ _ _ _ _ _ _ a hcsc. rw /predctx ep in h. exact h.
    + have h := cbt_rn _ _ _ _ _ _ _ _ _ a hcbt. rw /ptm /predctx em in h. exact h.
    + rw nth_error_map hbr //.
    + rw length_map hlen /= /map_context. f_equal. len.
  - (* iota_irrel *) intros Γ  ci m b cd indices c p ps brs br s predctx ptm hd hirr hall hcfp _ hc hisi _ hret hcsc hcbt _ hty hn0 hbr0 cbty _ hcu ci_br get_proj.
    destruct (rename_declared_inductive_sig _ _ _ hd) as [m' [hd' a]].
    have ep := rename_case_predicate_context f _ _ a ci b p.
    have em := rename_case_motive f predctx p. rw /predctx ep in em.
    have [e1 e2] := rename_case_branch_type f _ _ a ci b p br ptm 0 cd.
    rw /ptm em in e1 e2.
    rw /rename_ty rename_context_app ep in hret.
    rw /rename_ty rename_case_type /predctx ep in hty.
    rw /rename_ty /= map_app in hc.
    rw /rename_cu /= rename_context_app (nested_map_names_lift f) rename_case_type /predctx ep in hcu.
    rw -(rename_context_length f cbty.1) in hcu.
    rw /cbty e1 e2 in hcu.
    rw /rename_cu rename_tCase rename_case_type rename_iota_red /predctx ep.
    rw /get_proj map_rev rename_make_projections (rename_cstr_branch_context f _ _ a) /cbty e1.
    eapply (conv_iota_irrel typing Σx (rnc Γ)  (mk_case_info (rni ci) (ci_npar ci) (ci_relevance ci)) m' (rename_oib f b) (rename_cstr f cd)
      (map rn indices) (rn c) (nested_map_predicate f p) ps (map (nested_map_branch f) brs) (nested_map_branch f br) s);
      [exact hd'|exact hirr|exact hall|rw rename_constructor_fields_are_proofs //|exact hc| |exact hret| | |exact hty| | |exact hcu].
    + have h := isirrel_rn _ _ hisi. rw /= map_app in h. exact h.
    + have h := csc_rn _ _ _ _ _ _ _ _ _ a hcsc. rw /predctx ep in h. exact h.
    + have h := cbt_rn _ _ _ _ _ _ _ _ _ a hcbt. rw /ptm /predctx em in h. exact h.
    + change (ind_ctors (rename_oib f b)) with (map (rename_cstr f) (ind_ctors b)). rw nth_error_map hn0 //.
    + rw nth_error_map hbr0 //.
  - (* fix *) intros Γ  mfix idx args narg fn arg Targ T _ hfix hu hc hn _ harg hrel.
    rw /rename_cu !(nested_map_names_mkApps f).
    rw /rename_ty (nested_map_names_mkApps f) in hfix.
    eapply (conv_fix _ _ _  _ _ _ _ _ (nested_map_annot f arg) (rn Targ)); [exact hfix|exact (nested_map_names_unfold_fix f _ _ _ _ hu)| |rw nth_error_map hn //|exact harg|exact (isrel_rn _ _ hrel)].
    have -> : map aa_arg (map (nested_map_annot f) args) = map rn (map aa_arg args) by rw !map_map.
    rw nested_map_names_constructor_argument //.
  - (* cofix_proj *) intros Γ  p u pars sp mfix idx args narg fn T _ h1 _ h2 hu.
    rw /rename_cu /=. rw /rename_ty /= in h1 h2.
    rw !(nested_map_names_mkApps f) in h1 h2 |- *.
    eapply conv_cofix_proj; [exact h1|exact h2|exact (nested_map_names_unfold_cofix f _ _ _ _ hu)].
  - (* delta *) intros Γ  c decl body hd u _ hc hb. rnsimpl.
    rw /rename_ty (nested_map_names_instance f) in hc.
    eapply (conv_delta typing Σx (rnc Γ)  c (rename_cst f decl) (rn body) (rename_declared_constant f _ _ _ _ agree hd)); [exact hc|rw /= hb //].
  - (* proj *) intros Γ  p u pars sp m b cd pd args u' arg T _ ht _ harg hn hd hci heq.
    destruct (rename_declared_projection_sig _ _ _ _ _ hd) as [m' [hd' a]].
    rw /rename_cu /=. rw /rename_ty /= in ht.
    eapply (conv_proj typing Σx (rnc Γ)  (mkProjection (rni (proj_ind p)) (proj_npars p) (proj_arg p)) u (map rn pars) sp m' (rename_oib f b) (rename_cstr f cd) (rename_proj f pd) (map rn args)); [exact ht|exact harg|rw nth_error_map hn //|exact hd'| |].
    + rw -(rename_cstr_telescope _ _ _ _ _ _ a). exact (ctxi_rev_rn _ _ _ hci).
    + have e := f_equal rn heq. rw (rename_cstr_node_type _ _ _ _ _ _ _ a) /= in e. exact e.
  - (* quot_lift *) intros Γ  lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T hd hq hd' hq' h6 hfa hprop _ hn6 hrel _ hred _ hct.
    rw /rename_cu !(nested_map_names_mkApps f); cbn [map].
    rw /rename_ty (nested_map_names_mkApps f) in hred; cbn [map] in hred.
    rw /rename_ty (nested_map_names_mkApps f) in hct; cbn [map] in hct.
    eapply (conv_quot_lift typing Σx (rnc Γ)  lift u (rename_cst f decl) mk u' (rename_cst f decl') (nested_map_annot f n1) (nested_map_annot f n2) (nested_map_annot f n3) (nested_map_annot f n4) (nested_map_annot f n5) (nested_map_annot f n6) (nested_map_annot f m1) (nested_map_annot f m2) (nested_map_annot f m3) (nested_map_annot f fa) (map (nested_map_annot f) args) (rn Tq) (rn T));
      [exact (rename_declared_constant f _ _ _ _ agree hd)|exact hq|exact (rename_declared_constant f _ _ _ _ agree hd')|exact hq'
      | | |exact hprop|exact hn6|exact (isrel_rn _ _ hrel)|exact hred|exact hct].
    + rw /= h6 (nested_map_names_mkApps f) //.
    + rw /= hfa //.
  - (* quot_ind *) intros Γ  ind u decl mk u' decl' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T hd hq hd' hq' h5 hfa _ hn5 hrel _ hred _ hct.
    rw /rename_cu !(nested_map_names_mkApps f); cbn [map].
    rw /rename_ty (nested_map_names_mkApps f) in hred; cbn [map] in hred.
    rw /rename_ty (nested_map_names_mkApps f) in hct; cbn [map] in hct.
    eapply (conv_quot_ind typing Σx (rnc Γ)  ind u (rename_cst f decl) mk u' (rename_cst f decl') (nested_map_annot f n1) (nested_map_annot f n2) (nested_map_annot f n3) (nested_map_annot f n4) (nested_map_annot f n5) (nested_map_annot f m1) (nested_map_annot f m2) (nested_map_annot f m3) (nested_map_annot f fa) (map (nested_map_annot f) args) (rn Tq) (rn T));
      [exact (rename_declared_constant f _ _ _ _ agree hd)|exact hq|exact (rename_declared_constant f _ _ _ _ agree hd')|exact hq'
      | | |exact hn5|exact (isrel_rn _ _ hrel)|exact hred|exact hct].
    + rw /= h5 (nested_map_names_mkApps f) //.
    + rw /= hfa //.
  - (* PI *) intros Γ  t u A _ ht _ hu hirr. rw /rename_cu.
    eapply conv_PI; [exact ht|exact hu|exact (isirrel_rn _ _ hirr)].
  - (* eta_fun *) intros Γ  na t u A B sA sB hA _ hB _ ht _ hu _ hc. rnsimpl.
    eapply conv_η_fun; [exact (lt_rn _ _ hA)|exact hB|exact ht|exact hu|].
    rw /rename_cu /= !(nested_map_names_lift f) in hc. exact hc.
  - (* eta_record *) intros Γ  t u ind m b cd univ args hd heta _ ht _ hu _ hc.
    destruct (rename_declared_constructor_sig _ _ _ _ _ hd) as [m' [hd' a]]. rnsimpl.
    eapply (conv_η_record _ _ _  _ _ (rni ind) m' (rename_oib f b) (rename_cstr f cd)); [exact hd'|rw rename_eta_record //|exact ht|exact hu|].
    rw /rename_cu !(rename_record_eta _ _ _ _ _ _ _ _ _ a) in hc. exact hc.
  - (* Raise *) intros Γ  t u A s s' _ h _ hA hs hl. rnsimpl.
    eapply conv_Raise; [exact h|exact hA|now apply wfsort_rn|exact (lsort_rn _ _ hl)].
  - (* Lower *) intros Γ  t u A s s' _ h _ hA hs hl. rnsimpl.
    eapply conv_Lower; [exact h|exact hA|now apply wfsort_rn|exact (lsort_rn _ _ hl)].
  - (* Up *) intros Γ  A A' s s' t t' w1 w2 w3 w4 c1 c2 l1 l2 _ h. rnsimpl.
    eapply conv_Up; [now apply wfsort_rn|now apply wfsort_rn|now apply wfsort_rn|now apply wfsort_rn
      |exact (csort_rn _ _ c1)|exact (csort_rn _ _ c2)
      |exact (lsort_rn _ _ l1)|exact (lsort_rn _ _ l2)|exact h].
  - (* up_refl *) intros Γ  A s s' _ hA hs hc. rnsimpl.
    eapply conv_up_refl; [exact hA|now apply wfsort_rn|exact (csort_rn _ _ hc)].
  - (* up_up *) intros Γ  A s s' s'' _ hA w1 w2 l1 l2. rnsimpl.
    eapply conv_up_up; [exact hA|now apply wfsort_rn|now apply wfsort_rn
      |exact (lsort_rn _ _ l1)|exact (lsort_rn _ _ l2)].
  - (* up_Prod *) intros Γ  na A B sA sB s' hA _ hB hs hl. rnsimpl.
    eapply conv_up_Prod; [exact (lt_rn _ _ hA)|exact hB|now apply wfsort_rn|exact (lsort_rn _ _ hl)].
  - (* up_dom *) intros Γ  na A B s1 s1' s2 hA _ hB _ hB' w1 w2 hl. rnsimpl.
    eapply conv_up_dom; [exact (lt_rn _ _ hA)|exact hB|exact hB'|now apply wfsort_rn|now apply wfsort_rn
      |exact (lsort_rn _ _ hl)].
  - (* case_up *) intros Γ  ci p c brs s' T hs hl _ h1 _ h2.
    rw /rename_cu !rename_tCase. rw /rename_ty !rename_tCase in h1 h2.
    change (nested_map_predicate f (lift_predicate p s')) with (lift_predicate (nested_map_predicate f p) s') in h1 |- *.
    eapply conv_case_up; [now apply wfsort_rn|exact (lsort_rn _ _ hl)|exact h1|exact h2].
  - (* fix_up *) intros Γ  mfix mfix' idx T _ h1 _ h2 hm. rnsimpl.
    eapply conv_fix_up; [exact h1|exact h2|exact (cummfix_up_rn _ _ _ hm)].
  - (* cofix_up *) intros Γ  mfix mfix' idx T _ h1 _ h2 hm. rnsimpl.
    eapply conv_cofix_up; [exact h1|exact h2|exact (cummfix_up_rn _ _ _ hm)].
  - (* UpA *) intros Γ T T' s' t' g g' sU _ ht _ hu _ cT hs _ cg.
    rw /rename_cu /rename_ty in ht hu cT cg |- *. rw !rn_arity_up in ht hu |- *.
    cbn [nested_map_names] in ht, hu, cT, cg |- *.
    eapply conv_UpA; [exact ht|exact hu|exact cT|exact (csort_rn _ _ hs)|exact cg].
  - (* upA_beta *) intros Γ na sA sB A B na' sA' sB' A' B' s s' g a hA _ hB _ ha hc _ hh _ hr.
    rw /rename_cu /rename_ty /subst1 in hB ha hh hr |- *.
    rw (nested_map_names_up_at f) !(nested_map_names_subst f) in hr |- *.
    cbn [nested_map_names map] in hB, ha, hh, hr |- *.
    eapply conv_upA_beta; [exact (lt_rn _ _ hA)|exact hB|exact ha
      |rw (nested_map_names_arity_concl f); exact hc|exact hh|exact hr].
  - (* up_Ind *) intros Γ i u u' args args' m b v s' wf hd hv hm hc hc' hcu hi hi' hsh hws hle heq. rnsimpl.
    destruct (rename_declared_inductive_sig _ _ _ hd) as [m' [hd' a]].
    eapply (conv_up_Ind _ _ _ _ _ _ _ _ m' (rename_oib f b) v);
      [exact (wfl_rn _ wf)|exact hd'| | | | | | | | | | |].
    + rw (rma_variance _ _ _ a). exact hv.
    + exact (rename_ind_movable f i m m' b a hm).
    + rw (rma_universes _ _ _ a). now apply cie_rn.
    + rw (rma_universes _ _ _ a). now apply cie_rn.
    + exact (cmp_universe_instance_variance_impl _ _ v cuniv_rn cuniv_rn _ _ hcu).
    + rw -(rename_ind_telescope _ _ _ _ _ a). exact (ctxi_rev_rn _ _ _ hi).
    + rw -(rename_ind_telescope _ _ _ _ _ a). exact (ctxi_rev_rn _ _ _ hi').
    + apply All2_map. eapply All2_impl; [exact hsh|]. intros x y []; cbn; constructor.
    + now apply wfsort_rn.
    + exact (lsort_rn _ _ hle).
    + exact (csort_rn _ _ heq).
  - (* Construct_irr *)
    intros Γ i k u u' pars pars' fields fields' m b c v T
      wf hd hv hc hc' hcu hl hl' _ ht _ ht' hi.
    rw /rename_cu /rename_ty in ht ht' |- *.
    destruct (rename_declared_constructor_sig _ _ _ _ _ hd) as [m' [hd' a]].
    cbn [nested_map_names] in ht, ht' |- *. rw !map_app in ht ht' |- *.
    eapply conv_Construct_irr with
      (mdecl := m') (idecl := rename_oib f b) (cdecl := rename_cstr f c) (v := v);
      [exact (wfl_rn _ wf)|exact hd'| | | | | | |exact ht|exact ht'|].
    + rw (rma_variance _ _ _ a). exact hv.
    + rw (rma_universes _ _ _ a). now apply cie_rn.
    + rw (rma_universes _ _ _ a). now apply cie_rn.
    + exact (cmp_universe_instance_variance_impl _ _ v cuniv_rn cuniv_rn _ _ hcu).
    + rw length_map hl (rma_npars _ _ _ a) //.
    + rw length_map hl' (rma_npars _ _ _ a) //.
    + rw -!map_app -(rename_cstr_telescope _ _ _ _ _ _ a). exact (cci_rev_rn _ _ _ _ hi).
  - (* nat_view *) intros Γ ind value T _ first _ second.
    rw /rename_ty /= in first.
    rw /rename_ty nested_rename_nat_literal_view in second.
    rw /rename_cu nested_rename_nat_literal_view /=.
    eapply conv_nat_view; [exact first|exact second].
  - (* str_view *) intros Γ n p e T _ first _ second.
    rw /rename_ty /= in first second.
    rw /rename_cu /=.
    eapply conv_str_view; [exact first|exact second].

Qed.

Corollary typing_rename_inductives Γ t T :
  Σ ⨾ Γ ⊢ t : T -> Σx ⨾ rnc Γ ⊢ rn t : rn T.
Proof. exact (fst typing_rename_all Γ t T). Qed.

Corollary convSpec0_rename_inductives Γ  t u A :
  Σ ⨾ Γ ⊢ t ≡ u : A ->
  Σx ⨾ rnc Γ ⊢ rn t ≡ rn u : rn A.
Proof. exact (snd typing_rename_all Γ  t u A). Qed.

Corollary wf_local_rename_inductives Γ :
  wf_local Σ Γ -> wf_local Σx (rnc Γ).
Proof.
  intros wf. apply wfl_rn.
  eapply All_local_env_impl; [exact wf|]. intros Δ j h.
  eapply lift_typing_impl; [exact h|]. intros t T ht. exact (ht, typing_rename_inductives _ _ _ ht).
Qed.
End Rename.
