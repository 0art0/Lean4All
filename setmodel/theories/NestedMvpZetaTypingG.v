(* Distributed under the terms of the MIT license. *)
(** * Run 99 (D98-2): the zeta pass keeps a block well formed, at any criterion

    [mvp_zeta_on_inductive_g] is [mvp_zeta_on_inductive]
    (NestedMvpZetaTyping.v) with the input block's criterion [pc] (and its
    stability [pst]) abstracted: the original is stated at the default
    criterion because its typing lemmas were instantiated at
    [comparison_positivity_stable].  The proof is the same text with the
    section's [pst] in place of that instance.  The output criterion stays
    [mvp_triv_pc].  The original file is unchanged. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses
  PCUICSigmaCalculus PCUICSubslet PCUICContextSubst PCUICSubstitution.
From MetaRocq.PCUIC Require PCUICTelescopeWf PCUICAnnotatedSmash PCUICCtxInst.
From MetaRocq.PCUIC Require Import PCUICTelescopeType.
From MetaRocq.SetModel Require SupportedNestedSpec.
From MetaRocq.SetModel Require Import NestedMvpNormPass NestedMvpZeta NestedMvpZetaTyping.

Set Default Goal Selector "!".

Section ZetaOnIndG.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable}.
Context (kn : kername) (Σ : global_env_ext) (md md' : mutual_inductive_body).
Let Σa := arities_env Σ kn md.
Context (wfa : wf Σa.1).
Context (hpar : ind_params md' = ind_params md) (huni : ind_universes md' = ind_universes md)
  (har : arities_decl md' = arities_decl md).

Lemma mvp_zeta_on_constructor_g i b b' c cu :
  ind_sort b' = ind_sort b -> ind_relevance b' = ind_relevance b ->
  relevance_of_sort (ind_sort b) = ind_relevance b ->
  on_constructor (lift_typing typing) Σ kn md i b b.(ind_indices) c cu ->
  on_constructor (pc := mvp_triv_pc) (lift_typing typing) Σ kn md' i b' b.(ind_indices)
    (mvp_zeta_ctor kn md i b c) cu.
Proof.
  intros hs hr hrc oc.
  destruct (on_ctype oc) as [_ [s' [ht hrel]]]. cbn in ht.
  rw (cstr_eq oc) in ht.
  destruct (PCUICTelescopeWf.it_mkProd_or_LetIn_body (Σ := Σa) (wfΣ := wfa) _ [] _ _ _ ht) as [T1 h1].
  pose proof (hw := PCUICTelescopeWf.it_mkProd_or_LetIn_wf_local (Σ := Σa) (wfΣ := wfa) _ _ _ _ _ h1).
  rw app_context_nil_l in hw h1.
  pose proof (hw' := mvp_zeta_wf_local Σa wfa (ind_params md) (cstr_args c) [] hw).
  have hcu := mvp_sorts_local_ctx_sorts _ _ _ _ _ (on_cargs oc).
  have hl : #|smash_context [] (cstr_args c)| = context_assumptions (cstr_args c).
  { rw smash_context_length. reflexivity. }
  assert (ear : arities_env Σ kn md' = Σa) by (unfold Σa, arities_env; now rw har).
  constructor.
  - cbn. rw mvp_zeta_smash_assumptions. exact (cstr_args_length oc).
  - rw hpar hs. unfold mvp_ctor_type, cstr_concl, abstract_ind_instance. cbn. rw hpar huni. reflexivity.
  - rw ear hr. split; [exact tt|]. cbn. unfold mvp_ctor_type.
    destruct (cstr_args c) as [|d0 Δ0] eqn:ea.
    + exists s'. split; [|exact hrel]. cbn. rw map_id. unfold cstr_concl in ht. rw ea in ht. exact ht.
    + have hB := mvp_it_body_sort_any (pst := pst) (gcc := gcc) Σa wfa d0 Δ0 _ _ _ _ h1.
      unfold cstr_concl in hB. rw ea in hB.
      have hB' := mvp_zeta_typing (gcc := gcc) (pst := pst) Σa wfa (ind_params md) (d0 :: Δ0) [] _ _ hB.
      have e := mvp_zeta_term_concl (d0 :: Δ0) [] (mkInd kn i) (abstract_ind_instance md) (ind_params md) (cstr_indices c).
      cbn [length Nat.add] in e. rw e mvp_zeta_term_sort in hB'. rw hl.
      exists (it_sort_of_prod (ind_params md) (it_sort_of_prod (smash_context [] (d0 :: Δ0)) (ind_sort b))).
      split.
      * refine (type_it_mkProd_or_LetIn wfa (ind_params md) [] _ _ _ _).
        -- rw app_context_nil_l. exact (wf_local_app_l _ _ _ hw').
        -- rw app_context_nil_l. exact (type_it_mkProd_or_LetIn wfa _ _ _ _ hw' hB').
      * constructor; split; [exact I|]. rw !relevance_it_sort_of_prod. exact hrc.
  - rw ear hpar. cbn. have hs2 := sorts_local_ctx_of_wf_local (Σ := Σa) _ hw'.
    rw mvp_assumption_sorts_smash /= -hcu in hs2. exact hs2.
  - rw ear hpar. cbn. rw hl.
    have hc := mvp_zeta_ctx_inst (gcc := gcc) (pst := pst) Σa wfa (ind_params md) (cstr_args c) [] _ _ hw (on_cindices oc).
    have e := mvp_zeta_tel_lift (cstr_args c) [] (ind_indices b). cbn [length Nat.add] in e.
    rw e in hc. exact hc.
  - exact tt.
  - exact I.
Qed.

Lemma mvp_zeta_on_body_g i b b' :
  on_ind_body (lift_typing typing) Σ kn md i b -> mvp_zeta_body kn md i b = Some b' ->
  on_ind_body (pc := mvp_triv_pc) (lift_typing typing) Σ kn md' i b'.
Proof.
  intros ob hb. destruct (mvp_zeta_body_inv _ _ _ _ _ hb) as [hsp [hp ->]].
  refine (@Build_on_ind_body _ _ _ _ _ _ _ _ _ _ (ind_cunivs ob) _ _ _ _); cbn.
  - rw hpar. exact (ind_arity_eq ob).
  - rw hpar. exact (ind_type_sort_eq ob).
  - exact (onArity ob).
  - apply All2_map_left. refine (All2_impl (onConstructors ob) _).
    intros c cu oc. refine (mvp_zeta_on_constructor_g i b {| ind_name := ind_name b; ind_indices := ind_indices b; ind_sort := ind_sort b; ind_type := ind_type b; ind_type_sort := ind_type_sort b; ind_kelim := ind_kelim b; ind_ctors := map (mvp_zeta_ctor kn md i b) (ind_ctors b); ind_projs := []; ind_relevance := ind_relevance b |} c cu eq_refl eq_refl _ oc).
    exact (ind_relevance_compat ob).
  - exact tt.
  - destruct (ind_sorts ob) as [h1 [h2]]. split; [exact h1|]. constructor.
    destruct (ind_sort b) eqn:es; cbn in hsp |- *; try discriminate; exact h2.
  - exact (ind_relevance_compat ob).
Qed.

End ZetaOnIndG.

Theorem mvp_zeta_on_inductive_g {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable}
  kn (Σ : global_env_ext) md md' :
  wf (arities_env Σ kn md).1 ->
  on_inductive (lift_typing typing) Σ kn md -> mvp_zeta_block kn md = Some md' ->
  on_inductive (pc := mvp_triv_pc) (lift_typing typing) Σ kn md'.
Proof.
  intros wfa oi h. pose proof (har := mvp_zeta_arities _ _ _ h).
  destruct (mvp_zeta_block_inv _ _ _ h) as [e1 [e2 [e3 [e4 [e5 [e6 [hpa [hv e7]]]]]]]].
  constructor.
  - apply forall_nth_error_Alli. intros i b' hb'. cbn.
    destruct (mvp_omapi_nth_rev _ _ _ _ e7 _ _ hb') as [b [hb hbb]]. cbn in hbb.
    exact (mvp_zeta_on_body_g kn Σ md md' wfa e4 e5 har i b b'
             (Alli_nth_error _ _ _ _ _ _ (onInductives oi) hb) hbb).
  - rw e4. exact (onParams oi).
  - rw e4 e2. exact (onNpars oi).
  - exact hv.
  - rw e3 e2. exact (onNparsRec oi).
Qed.
