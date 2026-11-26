(* Run 135: generated twin of NestedMvpSrcArity at mvp_indexed_capb3 and the late oracle mvp_late_cv3. *)
(** * Run 113, item 1 (D107-1): typing transport from a source arities
    environment declaring the copy arities

    [mvp_src_block kn target md mt0] is [md] followed by the arities of the
    copies of [mt0] renamed back along [mvp_swap kn target].  Under the
    generalised copy agreement [mvp_mt0_r mt mt0] (equal arity bodies, so
    equal params, indices, sort, relevance and name):

    - [mvp_src_rename]: its arities rename to the arities of [mt];
    - [mvp_src_wf]: its arities environment is well formed, given that the
      target arities environment is ([on_ind_body_arity_shape] builds the
      body conditions of an arity body from its four arity fields);
    - [mvp_src_typing_swap]: typing in it transports to the target arities
      environment (instance of [typing_rename_inductives]);
    - [mvp_src_extends]: it extends [Σ0].

    This is the arity-environment transport: two arity declarations agreeing
    on params, indices, sorts, relevance (and names, which the abstract guard
    may read) of the bodies involved give the same typing up to renaming. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICClosed PCUICClosedTyp PCUICCtxInst PCUICInductiveRenaming
  PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICUnivSubstitutionConv
  PCUICUnivSubstitutionTyp PCUICCompletion PCUICWeakeningTyp PCUICSubstitution PCUICSubslet PCUICInductiveRenamingFacts.
From MetaRocq.PCUIC Require Import PCUICAbstractUniverseIdentity.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible PCUICAlphaCase.
From MetaRocq.PCUIC Require PCUICUnivSubst.
From MetaRocq.PCUIC Require PCUICTelescopeWf.
From MetaRocq.PCUIC Require PCUICSigmaCalculus PCUICInstConv.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualTyping
  NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedInductiveRenamingTyping
  NestedInductiveRenamingPrefix FreshNameInvariance NestedMvpCompile NestedMvpConv NestedMvpConvD NestedMvpConvZ NestedMvpCvLead NestedMvpTarget NestedMvpArgsMt NestedMvpLamX NestedMvpTyping NestedMutualSyntax NestedMvpInferX
  ModelPCUICLemmas NestedMvpInfer NestedMvpCtxInst NestedMvpILead NestedMvpIContainer NestedMvpNorm NestedMvpNormPass NestedMvpNctConv
  NestedMvpXOracle NestedMvpXOracleTyp NestedMvpShare NestedMvpCtorTyping.
From MetaRocq.SetModel Require Import NestedMvpBornLevels NestedMvpArgUp NestedMvpArgSOpen NestedMvpInferZ NestedMvpArgSOpenZ NestedMvpArgSOpenZ7 NestedMvpInferS NestedMvpConvZT NestedMvpConvTmpl NestedMvpInferA NestedMvpArgSOpenZ10 NestedMvpArgSOpenZ11 NestedMvpCopyArity.
From MetaRocq.SafeChecker Require PCUICNestedPositivitySyntax.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpSrcArity NestedMvpIndexed3 NestedMvpBornGxS NestedMvpConvRup3 NestedMvpBornOrigCv NestedMvpBornTwinsIx NestedMvpCtorTypingI5 NestedMvpArgUpI5 NestedMvpArgSOpenZI5 NestedMvpArgSOpenZ11I5 NestedMvpBodyCheckI5.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Import PCUICEnvironment.

Section SrcEnv.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Abbreviation univs := (md.(ind_universes)) (only parsing).
Local Abbreviation Σ := ((Σ0, univs)) (only parsing).
Context (cps : list nested_body_view).
Local Abbreviation mt := (nested_declaration_block target univs (mvp_params md) (mvp_originals Σ0.(declarations) kn target md) cps) (only parsing).
Local Abbreviation Σt := (arities_env Σ target mt) (only parsing).
Local Abbreviation sw := (mvp_swap kn target) (only parsing).
Local Notation rn := (nested_map_names sw).
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn Σ0.(declarations)) (ftg : fresh_global target Σ0.(declarations))
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb3 Σ0.(declarations) kn target md).
Context (hcps0 : md.(ind_bodies) = [] -> cps = []).
Context (mt0 : mutual_inductive_body) (hmt0r : mvp_mt0_r mt mt0).
Local Abbreviation mdS := (mvp_src_block kn target md mt0) (only parsing).
Local Abbreviation ΣS := (arities_env Σ kn mdS) (only parsing).
Local Abbreviation mvp_swap_invol := (NestedMvpSrcArity.mvp_swap_invol kn target) (only parsing).
Local Abbreviation mvp_swap_invol_ctx := (NestedMvpSrcArity.mvp_swap_invol_ctx kn target) (only parsing).
Local Abbreviation mvp_src_copy_invol := (NestedMvpSrcArity.mvp_src_copy_invol kn target) (only parsing).

Lemma mvp_src_rename : rename_mib_agree sw (arities_decl mdS) (arities_decl mt).
Proof.
  have hr := mvp_rename_arities Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa hidx.
  split; try exact (rma_finite _ _ _ hr); try exact (rma_npars _ _ _ hr); try exact (rma_npars_rec _ _ _ hr);
    try exact (rma_params _ _ _ hr); try exact (rma_universes _ _ _ hr); try exact (rma_variance _ _ _ hr).
  intros i b. cbn [arities_decl ind_bodies mdS mvp_src_block]. rw nth_error_map.
  destruct (lt_dec i #|md.(ind_bodies)|) as [lt|ge].
  - rw nth_error_app_lt //. intros h. apply (rma_bodies _ _ _ hr). cbn [arities_decl ind_bodies].
    rw nth_error_map. exact h.
  - rw nth_error_app_ge; [lia|]. rw nth_error_map nth_error_skipn.
    have -> : #|md.(ind_bodies)| + (i - #|md.(ind_bodies)|) = i by lia.
    destruct (nth_error mt0.(ind_bodies) i) as [c|] eqn:hc; [|discriminate]. cbn. intros [= <-].
    destruct (hmt0r _ _ hc) as [b' [e1 e2]].
    cbn [arities_decl ind_bodies]. rw nth_error_map e1 /=. f_equal.
    rw mvp_src_copy_invol. exact e2.
Qed.

Lemma mvp_src_agree : rename_agree sw ΣS.1 Σt.1.
Proof.
  exact (rename_agree_arities_env sw Σ Σ0 kn target mdS mt (mvp_rename_base Σ0 kn target wfΣ0 fkn ftg)
    (mvp_swap_kn kn target) (mvp_lookup_target Σ0 target ftg) mvp_src_rename).
Qed.

Lemma mvp_src_prefix_agree : forall k m m', lookup_env ΣS.1 k = Some (InductiveDecl m) ->
  lookup_env Σt.1 (sw k) = Some (InductiveDecl m') -> uniform_prefix (sw k) m' = uniform_prefix k m.
Proof.
  apply (prefix_agree_arities_env sw Σ0 Σ0 kn target mdS mt).
  - apply prefix_agree_on_fixed. intros k m h. split; [|exact h].
    apply (mvp_swap_fixes Σ0 kn target fkn ftg). now rw h.
  - exact (mvp_swap_kn kn target).
  - exact (mvp_swap_to_target kn target).
  - exact (rma_npars _ _ _ mvp_src_rename).
Qed.

Lemma mvp_src_rec_agree : rename_rec_agree sw ΣS.1 Σt.1.
Proof.
  apply (rename_rec_agree_arities sw Σ0 kn target mdS mt (mvp_swap_fixes Σ0 kn target fkn ftg)
    (mvp_swap_kn kn target) (mvp_swap_to_target kn target)).
  - cbn [mdS mvp_src_block ind_bodies]. intros hb. apply app_eq_nil in hb as [hb _].
    rw  /nested_declaration_block /= /mvp_originals hb (hcps0 hb). reflexivity.
  - exact (rma_finite _ _ _ mvp_src_rename).
Qed.

Lemma mvp_src_typing_swap Γ t T : ΣS ;;; Γ |- t : T -> Σt ;;; nested_map_context sw Γ |- rn t : rn T.
Proof.
  exact (typing_rename_inductives sw ΣS.1 univs Σt.1 mvp_src_agree (mvp_swap_injective kn target)
    mvp_src_prefix_agree mvp_src_rec_agree (mvp_fresh_target Σ0 kn target md cps wfΣ0 ftg) Γ t T).
Qed.
Local Abbreviation mvp_src_extends := (NestedMvpSrcArity.mvp_src_extends Σ0 kn target md mt0) (only parsing).

(** The target arities declaration, from the well-formedness of the target
    arities environment. *)
Lemma mvp_tgt_on_inductive (wfΣt : wf Σt.1) : on_inductive (lift_typing typing) Σ target (arities_decl mt).
Proof.
  destruct Σ0 as [u d r]. destruct wfΣt as [hu hd]. cbn in hd. depelim hd.
  exact (on_global_decl_d _ _ _ _ _ _ o).
Qed.

Lemma mvp_src_copy_body (wfΣt : wf Σt.1) i c : nth_error mt0.(ind_bodies) i = Some c ->
  on_ind_body (lift_typing typing) Σ kn (arities_decl mdS) i (arities_body (mvp_src_copy kn target c)).
Proof.
  intros hc. destruct (hmt0r _ _ hc) as [b' [e1 e2]].
  have Y : on_ind_body (lift_typing typing) Σ target (arities_decl mt) i (arities_body b').
  { apply (Alli_nth_error _ _ _ _ _ _ (onInductives (mvp_tgt_on_inductive wfΣt))). cbn [arities_decl ind_bodies].
    rw nth_error_map e1. reflexivity. }
  have ec : mvp_src_copy kn target c = PCUICInductiveRenaming.rename_oib sw (arities_body b').
  { rw /mvp_src_copy e2. reflexivity. }
  have hpm : (arities_decl mt).(ind_params) = md.(ind_params)
    by exact (mvp_params_context md hpa).
  have hfx := mvp_params_fixed Σ0 kn target md wfΣ0 fkn ftg onI.
  rw ec. apply on_ind_body_arity_shape; cbn [arities_body PCUICInductiveRenaming.rename_oib ind_type ind_indices
    ind_sort ind_type_sort ind_relevance arities_decl ind_params mdS mvp_src_block].
  - have ea := ind_arity_eq Y. cbn [arities_body ind_type ind_indices ind_sort] in ea. rw hpm in ea.
    rw ea !rn_it_mkProd_or_LetIn hfx rn_it_sort_of_prod. reflexivity.
  - have ea := ind_type_sort_eq Y. cbn [arities_body ind_type_sort ind_indices ind_sort] in ea. rw hpm in ea.
    rw ea rn_it_sort_of_prod. reflexivity.
  - have oa := onArity Y. cbn [arities_body ind_type] in oa.
    destruct oa as [ob [s' [ht hs]]] eqn:eoa.
    have [hf _] := typing_fixed Σ _ _ _ sw wfΣ0 ht (mvp_swap_fixes Σ0 kn target fkn ftg).
    rw hf. exact (onArity Y).
  - exact (ind_relevance_compat Y).
Qed.

Lemma mvp_src_on_inductive (wfΣt : wf Σt.1) : on_inductive (lift_typing typing) Σ kn (arities_decl mdS).
Proof.
  constructor.
  - cbn [arities_decl ind_bodies mdS mvp_src_block]. apply forall_nth_error_Alli. intros i x hx.
    rw nth_error_map in hx.
    destruct (lt_dec i #|md.(ind_bodies)|) as [lt|ge].
    + rw nth_error_app_lt // in hx. destruct (nth_error md.(ind_bodies) i) as [b|] eqn:hb; cbn in hx; [|discriminate].
      injection hx as <-. have X := Alli_nth_error _ _ _ _ _ _ (onInductives onI) hb.
      apply on_ind_body_arity_shape.
      * exact (ind_arity_eq X).
      * exact (ind_type_sort_eq X).
      * exact (onArity X).
      * exact (ind_relevance_compat X).
    + rw nth_error_app_ge in hx; [lia|]. rw nth_error_map nth_error_skipn in hx.
      have e : #|md.(ind_bodies)| + (i - #|md.(ind_bodies)|) = i by lia. rw e in hx.
      destruct (nth_error mt0.(ind_bodies) i) as [c|] eqn:hc; cbn in hx; [|discriminate].
      injection hx as <-. exact (mvp_src_copy_body wfΣt _ _ hc).
  - exact (onParams onI).
  - exact (onNpars onI).
  - reflexivity.
  - exact (onNparsRec onI).
Qed.

Lemma mvp_src_wf (wfΣt : wf Σt.1) : wf ΣS.1.
Proof.
  have onS := mvp_src_on_inductive wfΣt.
  clear -wfΣ0 hud fkn onS. rw  /arities_env /=.
  destruct Σ0 as [u d r]. destruct wfΣ0 as [hu hd].
  split; [exact hu|]. cbn. constructor; [exact hd|]. constructor.
  - exact fkn.
  - exact hud.
  - exact onS.
Qed.

End SrcEnv.
Local Abbreviation mvp_swap_invol := (NestedMvpSrcArity.mvp_swap_invol) (only parsing).
Local Abbreviation mvp_swap_invol_ctx := (NestedMvpSrcArity.mvp_swap_invol_ctx) (only parsing).
Local Abbreviation mvp_src_copy_invol := (NestedMvpSrcArity.mvp_src_copy_invol) (only parsing).
Local Abbreviation mvp_src_extends := (NestedMvpSrcArity.mvp_src_extends) (only parsing).
