(* Distributed under the terms of the MIT license. *)
(** Typing and conversion transport between converted temporary arity blocks. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICCumulSize PCUICEquality PCUICUnivSubst PCUICGuardCondition
  PCUICWeakeningEnv PCUICWeakeningEnvConv PCUICUnivSubstitutionConv
  PCUICUnfinishedInductives.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningEnvTyp
  PCUICContextConversionTyp PCUICUnivSubstitutionTyp.
From MetaRocq.SafeChecker Require Import PCUICArityContextTransport TemplateIndCheck.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ArityTransport.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (Σ : global_env_ext) (kn : kername)
  (m m' : mutual_inductive_body).
Local Abbreviation Σs := (arities_env Σ kn m).
Local Abbreviation Σt := (arities_env Σ kn m').
Context (fresh : fresh_global kn Σ.1.(declarations))
  (univs : m.(ind_universes) = Σ.2)
  (univs' : m'.(ind_universes) = Σ.2)
  (nonempty : m.(ind_bodies) <> []) (nonempty' : m'.(ind_bodies) <> [])
  (wtarget : wf Σt) (valid : on_udecl_prop Σ.1 Σ.2).

(** Each paired body carries conversion of its entire telescope, including
    parameters and local definitions, and equality of the result sort. *)
Context (bodies : All2 (fun b b' =>
  (b.(ind_sort) = b'.(ind_sort)) *
  (wf_local Σ (m.(ind_params) ,,, b.(ind_indices)) *
  (wf_local Σ (m'.(ind_params) ,,, b'.(ind_indices)) *
  conv_ctx Σ (m'.(ind_params) ,,, b'.(ind_indices))
    (m.(ind_params) ,,, b.(ind_indices))))) m.(ind_bodies) m'.(ind_bodies)).
Context (guards : forall kind Γ ds, guard kind Σs Γ ds -> guard kind Σt Γ ds).

Lemma arity_constant c d : declared_constant Σs c d -> declared_constant Σt c d.
Proof.
  intros [head|tail]; [discriminate head|]. right; exact tail.
Qed.

Lemma arity_inductive_other ind md b : ind.(inductive_mind) <> kn ->
  declared_inductive Σs ind md b -> declared_inductive Σt ind md b.
Proof.
  intros different [[head|tail] index].
  - exfalso. apply different. now injection head.
  - split; [right; exact tail|exact index].
Qed.

Lemma arity_inductive_self ind md b : ind.(inductive_mind) = kn ->
  declared_inductive Σs ind md b -> md = arities_decl m.
Proof.
  intros same [[head|tail] index].
  - now injection head as _ <-.
  - unfold fresh_global in fresh.
    eapply Forall_forall in fresh; [|exact tail]. cbn in fresh. contradiction.
Qed.

Lemma arity_completed_inductive ind md b : b.(ind_kelim) <> None ->
  declared_inductive Σs ind md b -> declared_inductive Σt ind md b.
Proof.
  intros complete declared. destruct (eqb_specT ind.(inductive_mind) kn) as [same|different].
  - pose proof (arity_inductive_self ind md b same declared) as ->.
    destruct declared as [_ index]. cbn in index. rw nth_error_map in index.
    destruct nth_error as [body|]; cbn in index; [|discriminate index].
    injection index as <-. contradiction complete; reflexivity.
  - exact (arity_inductive_other ind md b different declared).
Qed.

Lemma arity_constructor ref md b c : declared_constructor Σs ref md b c ->
  declared_constructor Σt ref md b c.
Proof.
  intros [declared index]. destruct declared as [[head|tail] bodyindex].
  - injection head as _ <-. cbn in bodyindex. rw nth_error_map in bodyindex.
    destruct (nth_error m.(ind_bodies) ref.1.(inductive_ind)) as [body|]; cbn in bodyindex; [|discriminate bodyindex].
    injection bodyindex as <-. cbn in index. destruct ref.2; discriminate index.
  - split; [split; [right; exact tail|exact bodyindex]|exact index].
Qed.

Lemma arity_projection ref md b c p : declared_projection Σs ref md b c p ->
  declared_projection Σt ref md b c p.
Proof. intros [declared rest]. split; [now apply arity_constructor|exact rest]. Qed.

Lemma arity_wfsort s : wf_sort Σs s -> wf_sort Σt s.
Proof. exact (fun h => h). Qed.
Lemma arity_wfuniverse u : wf_universe Σs u -> wf_universe Σt u.
Proof. exact (fun h => h). Qed.
Lemma arity_consistent ctrs u : consistent_instance_ext Σs ctrs u ->
  consistent_instance_ext Σt ctrs u.
Proof. exact (fun h => h). Qed.
Lemma arity_sort pb s s' : compare_sort Σs pb s s' -> compare_sort Σt pb s s'.
Proof. exact (fun h => h). Qed.
Lemma arity_instances u u' : cmp_universe_instance (compare_universe Σs Conv) u u' ->
  cmp_universe_instance (compare_universe Σt Conv) u u'.
Proof. exact (fun h => h). Qed.
Lemma arity_primitive p c : primitive_constant Σs p = Some c -> primitive_constant Σt p = Some c.
Proof. exact (fun h => h). Qed.
Lemma arity_wffix ds : wf_fixpoint Σs ds -> wf_fixpoint Σt ds.
Proof. rw -(arities_wf_fixpoint_agreement nonempty nonempty'). auto. Qed.
Lemma arity_wfcofix ds : wf_cofixpoint Σs ds -> wf_cofixpoint Σt ds.
Proof. rw -(arities_wf_cofixpoint_agreement nonempty nonempty'). auto. Qed.

Lemma arity_self_telescope ind md b u Γ
    (same : ind.(inductive_mind) = kn)
    (declared : declared_inductive Σs ind md b)
    (consistent : consistent_instance_ext Σs md.(ind_universes) u)
    (base : wf_local Σt Γ) :
  { b' : one_inductive_body &
    declared_inductive Σt ind (arities_decl m') (arities_body b') *
    ((b.(ind_sort) = b'.(ind_sort)) *
    (wf_local Σt (Γ ,,, ind_telescope md b u) *
    (wf_local Σt (Γ ,,, ind_telescope (arities_decl m') (arities_body b') u) *
    conv_ctx Σt (Γ ,,, ind_telescope (arities_decl m') (arities_body b') u)
      (Γ ,,, ind_telescope md b u)))) }.
Proof.
  pose proof (arity_inductive_self ind md b same declared) as ->.
  destruct declared as [_ index]. cbn in index. rw nth_error_map in index.
  destruct (nth_error m.(ind_bodies) ind.(inductive_ind)) as [body|] eqn:sourceindex;
    cbn in index; [|discriminate index]. injection index as <-.
  destruct (All2_nth_error_Some _ _ bodies sourceindex)
    as [body' [targetindex [sorts [source [target related]]]]].
  assert (extended : wf_ext_wk Σt) by (split; assumption).
  assert (instance : consistent_instance_ext Σt Σ.2 u).
  { change (consistent_instance_ext Σt m.(ind_universes) u) in consistent.
    now rw univs in consistent. }
  pose proof (weakening_env_wf_local Σ _ source _ wtarget
    (extends_add_global_decl _ _)) as sourcewf.
  pose proof (weakening_env_wf_local Σ _ target _ wtarget
    (extends_add_global_decl _ _)) as targetwf.
  pose proof (conv_ctx_extend_environment wtarget
    (extends_add_global_decl _ _) related) as targetrelated.
  pose proof (wf_local_subst_instance (Σ := Σt) (wfΣ := extended)
    (univs := Σ.2) instance sourcewf) as sourceinst.
  pose proof (wf_local_subst_instance (Σ := Σt) (wfΣ := extended)
    (univs := Σ.2) instance targetwf) as targetinst.
  pose proof (conv_ctx_instantiate extended instance targetrelated) as relatedinst.
  exists body'. split.
  - split.
    + left. now rw same.
    + cbn. now rw nth_error_map targetindex.
  - split; [exact sorts|]. split.
    + exact (closed_context_under_context wtarget base sourceinst).
    + split.
      * exact (closed_context_under_context wtarget base targetinst).
      * exact (conv_ctx_closed_under_context wtarget base targetinst sourceinst relatedinst).
Qed.

Lemma arity_ind_typing Γ ind md b u args
    (base : wf_local Σt Γ)
    (declared : declared_inductive Σs ind md b)
    (consistent : consistent_instance_ext Σs md.(ind_universes) u)
    (arguments : ctx_inst (typing Σt) Γ args (List.rev (ind_telescope md b u))) :
  typing Σt Γ (tInd ind u args) (tSort b.(ind_sort)@[u]).
Proof.
  destruct (eqb_specT ind.(inductive_mind) kn) as [same|different].
  - destruct (arity_self_telescope ind md b u Γ same declared consistent base)
      as [b' [targetdecl [sorts [source [target related]]]]].
    pose proof (arity_inductive_self ind md b same declared) as mdself.
    rw sorts. eapply (type_ind_converted_telescope wtarget base targetdecl
      (source_telescope := ind_telescope md b u));
      try eassumption.
    cbn. rw univs' -univs. now rw mdself in consistent.
  - eapply type_Ind; [exact base| |exact consistent|exact arguments].
    exact (arity_inductive_other ind md b different declared).
Qed.

Lemma arity_ind_comparison Γ pb ind md b u u' args args'
    (base : wf_local Σt Γ)
    (declared : declared_inductive Σs ind md b)
    (consistent : consistent_instance_ext Σs md.(ind_universes) u)
    (consistent' : consistent_instance_ext Σs md.(ind_universes) u')
    (instances : cmp_universe_instance (compare_universe Σs Conv) u u')
    (arguments : cumul_ctx_inst (fun Γ t u A => cumulSpec0 typing Σt Γ Conv t u A)
      Γ args args' (List.rev (ind_telescope md b u))) :
  cumulSpec0 typing Σt Γ pb (tInd ind u args) (tInd ind u' args')
    (tSort b.(ind_sort)@[u]).
Proof.
  destruct (eqb_specT ind.(inductive_mind) kn) as [same|different].
  - destruct (arity_self_telescope ind md b u Γ same declared consistent base)
      as [b' [targetdecl [sorts [source [target related]]]]].
    pose proof (arity_inductive_self ind md b same declared) as mdself.
    rw sorts. eapply (cumul_ind_converted_telescope wtarget base targetdecl
      (source_telescope := ind_telescope md b u));
      try eassumption.
    + cbn. rw univs' -univs. now rw mdself in consistent.
    + cbn. rw univs' -univs. now rw mdself in consistent'.
  - eapply cumul_Ind; try eassumption.
    exact (arity_inductive_other ind md b different declared).
Qed.

Local Abbreviation TPa := (fun Γ t A =>
  (typing Σs Γ t A * typing Σt Γ t A)).
Local Abbreviation CPa pb := (fun Γ t u A =>
  (cumulSpec0 typing Σs Γ pb t u A * cumulSpec0 typing Σt Γ pb t u A)).

  Lemma arity_lt Γ j : lift_typing1 (TPa) Γ j -> lift_typing typing Σt Γ j.
  Proof.
    intro H. apply lift_typing_impl with (1 := H).
    intros ?? [_ IH]. exact IH.
  Qed.

  Lemma arity_wfl Γ : All_local_env (lift_typing1 (TPa)) Γ -> wf_local Σt Γ.
  Proof.
    intro H. eapply All_local_env_impl; tea. intros ???. now apply arity_lt.
  Qed.

  Lemma arity_odt Γ mfix :
    All (on_def_type (lift_typing1 (TPa)) Γ) mfix ->
    All (on_def_type (lift_typing typing Σt) Γ) mfix.
  Proof.
    intro H. eapply All_impl; tea. intros ??. now apply arity_lt.
  Qed.

  Lemma arity_odb types Γ mfix :
    All (on_def_body (lift_typing1 (TPa)) types Γ) mfix ->
    All (on_def_body (lift_typing typing Σt) types Γ) mfix.
  Proof.
    intro H. eapply All_impl; tea. intros ??. now apply arity_lt.
  Qed.

  Lemma arity_ctxi Γ args Δ :
    ctx_inst (TPa) Γ args Δ -> ctx_inst (typing Σt) Γ args Δ.
  Proof.
    intro H. eapply ctx_inst_impl; tea. intros ?? [_ IH]. exact IH.
  Qed.

  Lemma arity_csc Γ ci p ps mdecl idecl indices predctx :
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 (TPa)) Δ)
      ((fun _ => TPa)) Σs Γ ci p ps mdecl idecl indices predctx ->
    case_side_conditions (fun Σs Γ => wf_local Σs Γ) typing Σt Γ ci p ps
      mdecl idecl indices predctx.
  Proof.
    intros []. econstructor; tea.
    - now apply arity_wfl.
    - now apply arity_ctxi.
  Qed.

  Lemma arity_cbt Γ ci p ps mdecl idecl ptm brs :
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 (TPa)) Δ)
      ((fun _ => TPa)) Σs Γ ci p ps mdecl idecl ptm brs ->
    case_branch_typing (fun Σs Γ => wf_local Σs Γ) typing Σt Γ ci p ps
      mdecl idecl ptm brs.
  Proof.
    intros [wf_brs brs_ty]. econstructor; tea.
    eapply All2i_impl; tea. cbn.
    intros i cdecl br [Hctx [Hwf [[_ Hbod] [_ Hty]]]].
    split; [exact Hctx|].
    split; [now apply arity_wfl|].
    split; assumption.
  Qed.

  Lemma arity_prim Γ p :
    primitive_typing_hyps ((fun _ => TPa)) Σs Γ p -> primitive_typing_hyps typing Σt Γ p.
  Proof.
    intro h. destruct h as [i|f|s|a wfl [_ hty] [_ hdef] hvalue].
    1-3: constructor.
    constructor.
    - exact wfl.
    - exact hty.
    - exact hdef.
    - eapply All_impl; tea. now intros ? [_ IH].
  Qed.

  Lemma arity_isrel Γ A : is_relevant ((fun _ => TPa)) Σs Γ A -> is_relevant typing Σt Γ A.
  Proof.
    intros [s [[_ IH] Hr]]. exists s. split; auto.
  Qed.

  Lemma arity_isirrel Γ A : is_irrelevant ((fun _ => TPa)) Σs Γ A -> is_irrelevant typing Σt Γ A.
  Proof.
    intros [s [[_ IH] Hr]]. exists s. split; auto.
  Qed.

  Lemma arity_all3 Γ l1 l2 l3 :
    All3 (CPa Conv Γ) l1 l2 l3 ->
    All3 (fun t u A => @cumulSpec0 cf gc typing Σt Γ Conv t u A) l1 l2 l3.
  Proof.
    induction 1; constructor; auto. now destruct r as [_ IH].
  Qed.

  Lemma arity_cumul_ctx_inst Γ inst inst' Δ :
    cumul_ctx_inst (CPa Conv) Γ inst inst' Δ ->
    cumul_ctx_inst (fun Γ t u A => @cumulSpec0 cf gc typing Σt Γ Conv t u A)
      Γ inst inst' Δ.
  Proof.
    intro h. refine (cumul_ctx_inst_impl h _).
    intros t u A [_ ih]. exact ih.
  Qed.


  Lemma arity_cumpred Γ p p' ptel ps :
    cumul_predicate (CPa Conv) (compare_universe Σs Conv) Γ p p' ptel ps ->
    cumul_predicate (fun Γ t u A => @cumulSpec0 cf gc typing Σt Γ Conv t u A)
      (compare_universe Σt Conv) Γ p p' ptel ps.
  Proof.
    intros [Hpars [Huniv [Hctx [_ Hret]]]].
    refine (_ , (_ , (Hctx , _))).
    - now apply arity_cumul_ctx_inst.
    - exact Huniv.
    - exact Hret.
  Qed.

  Lemma arity_cumbrs Γ p brs brs' typs :
    cumul_branches (CPa Conv) Γ p brs brs' typs ->
    cumul_branches (fun Γ t u A => @cumulSpec0 cf gc typing Σt Γ Conv t u A)
      Γ p brs brs' typs.
  Proof.
    unfold cumul_branches, cumul_branch.
    induction 1; constructor; auto.
    destruct r as [Hctx [_ IH]]. split; auto.
  Qed.

  Lemma arity_all2_mfix Γ Δ (mfix mfix' : mfixpoint) :
    All2 (fun d d' =>
      (CPa Conv Γ d.(dtype) d'.(dtype) (tSort d.(dsort))) ×
      (CPa Conv (Γ ,,, Δ) d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
      d.(rarg) = d'.(rarg) × eq_binder_annot d.(dname) d'.(dname)
      × compare_sort Σs Conv d.(dsort) d'.(dsort)) mfix mfix' ->
    All2 (fun d d' =>
      (@cumulSpec0 cf gc typing Σt Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort))) ×
      (@cumulSpec0 cf gc typing Σt (Γ ,,, Δ) Conv d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
      d.(rarg) = d'.(rarg) × eq_binder_annot d.(dname) d'.(dname)
      × compare_sort Σt Conv d.(dsort) d'.(dsort)) mfix mfix'.
  Proof.
    intro H. induction H as [|x y l l' r rs IH]; constructor.
    - destruct r as [[_ Hty] [[_ Hbod] [Hrarg [Hname Hsort]]]].
      refine (_ , (_ , (Hrarg , (Hname , arity_sort Conv _ _ Hsort)))).
      + exact Hty.
      + exact Hbod.
    - exact IH.
  Qed.

  Lemma arity_cummfix Γ (mfix mfix' : mfixpoint) :
    cumul_mfixpoint (CPa Conv) (compare_sort Σs Conv) Γ mfix mfix' ->
    cumul_mfixpoint (fun Γ t u A => @cumulSpec0 cf gc typing Σt Γ Conv t u A)
      (compare_sort Σt Conv) Γ mfix mfix'.
  Proof.
    exact (arity_all2_mfix Γ (fix_context mfix) mfix mfix').
  Qed.


Lemma arity_fix_guard Γ ds : fix_guard Σs Γ ds -> fix_guard Σt Γ ds.
Proof. apply guards. Qed.
Lemma arity_cofix_guard Γ ds : cofix_guard Σs Γ ds -> cofix_guard Σt Γ ds.
Proof. apply guards. Qed.

Create HintDb arity_transport.
#[local] Hint Resolve arity_lt arity_wfl arity_odt arity_odb arity_ctxi
  arity_csc arity_cbt arity_prim arity_isrel arity_isirrel arity_all3
  arity_cumul_ctx_inst arity_cumpred arity_cumbrs arity_cummfix
  arity_wfsort arity_wfuniverse arity_consistent arity_sort arity_instances
  arity_wffix arity_wfcofix arity_fix_guard arity_cofix_guard
  arity_constant arity_completed_inductive arity_constructor arity_projection
  arity_primitive case_side_conditions_not_unfinished : arity_transport.

(** Transport is proved simultaneously: changing a declaration's telescope
    affects both [type_Ind] and [cumul_Ind], while [type_Cumul] needs the
    conversion induction hypothesis. *)
Theorem arity_typing_conversion_transport :
  (forall Γ t T, typing Σs Γ t T -> typing Σt Γ t T) *
  (forall Γ pb t u A, cumulSpec0 typing Σs Γ pb t u A ->
    cumulSpec0 typing Σt Γ pb t u A).
Proof.
  apply typing_cumulSpec0_ind.
  all: intros.
  - eapply type_Rel; eauto with arity_transport.
  - eapply type_Sort; eauto with arity_transport.
  - eapply type_Prod; eauto with arity_transport.
  - eapply type_Lambda; eauto with arity_transport.
  - eapply type_LetIn; eauto with arity_transport.
  - eapply type_App; eauto with arity_transport.
  - eapply type_Const; eauto with arity_transport.
  - eapply arity_ind_typing; eauto with arity_transport.
  - eapply type_Construct; eauto with arity_transport.
  - eapply type_Case; eauto 8 with arity_transport.
  - eapply type_Proj; eauto with arity_transport.
  - eapply type_Fix; eauto with arity_transport.
  - eapply type_CoFix; eauto with arity_transport.
  - eapply type_Cumul; eauto with arity_transport.
  - eapply cumul_Trans; eauto with arity_transport.
  - eapply cumul_Sym; eauto with arity_transport.
  - eapply cumul_Refl; eauto with arity_transport.
  - eapply cumul_Cumul; eauto with arity_transport.
  - eapply arity_ind_comparison; eauto with arity_transport.
  - eapply cumul_Construct; eauto with arity_transport.
  - eapply cumul_Sort; eauto with arity_transport.
  - eapply cumul_Const; eauto with arity_transport.
  - eapply cumul_App; eauto with arity_transport.
  - eapply cumul_Lambda; eauto with arity_transport.
  - eapply cumul_Prod; eauto with arity_transport.
  - eapply cumul_LetIn; eauto with arity_transport.
  - eapply cumul_Case; eauto with arity_transport.
  - eapply cumul_Proj; eauto with arity_transport.
  - eapply cumul_Fix; eauto with arity_transport.
  - eapply cumul_CoFix; eauto with arity_transport.
  - eapply cumul_beta; eauto with arity_transport.
  - eapply cumul_zeta; eauto with arity_transport.
  - eapply cumul_rel; eauto with arity_transport.
  - eapply cumul_iota_rel; eauto with arity_transport.
  - eapply cumul_iota_irrel; eauto with arity_transport.
  - eapply cumul_fix; eauto with arity_transport.
  - eapply cumul_cofix_proj; eauto with arity_transport.
  - eapply cumul_delta; eauto with arity_transport.
  - eapply cumul_proj; eauto with arity_transport.
  - eapply cumul_PI; eauto with arity_transport.
  - eapply cumul_η_fun; eauto with arity_transport.
  - eapply cumul_η_record; eauto with arity_transport.
Qed.

End ArityTransport.
