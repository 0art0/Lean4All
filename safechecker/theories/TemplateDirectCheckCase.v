(* Distributed under the terms of the MIT license. *)
(** * Structural Template case checking

    Inversion indices are explicit. Parameters and indices are checked against
    the inductive telescope before its application is used as an expected type.
    The motive is checked in the declaration-derived context; only then are the
    scrutinee and branches compared with their certified expected types. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck
  TemplateBidirectional TemplateDirectCheckArguments TemplateDirectCheckCaseShape TemplateDirectCheckHeads.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionTwoContexts.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition direct_case_branch := Ast.branch Ast.term *
  (Ast.Env.context -> partial (option Ast.term)).

Fixpoint direct_case_branches declarations universes
    `{backend : template_split_backend declarations universes} Γ ci md id p
    (ctors : list Ast.Env.constructor_body) k (inputs : list direct_case_branch) :
    partial (option unit) :=
  match ctors, inputs with
  | [], [] => p_ret (Some tt)
  | cd :: ctors, (br, infer_body) :: inputs =>
    if direct_case_names br.(Ast.bcontext) cd.(Ast.Env.cstr_args) then
      match template_branch_application ci md id p cd k br.(Ast.bcontext) with
      | Some (Δ, A) =>
        direct_bind (direct_check declarations universes (Δ ++ Γ) (infer_body (Δ ++ Γ)) A)
          (fun _ => direct_case_branches declarations universes Γ ci md id p ctors (S k) inputs)
      | None => p_ret None
      end
    else p_ret None
  | _, _ => p_ret None
  end.

Definition direct_case declarations universes
    `{backend : template_split_backend declarations universes} valid_instance Γ ci (p : Ast.predicate Ast.term) c
    (params indices : list direct_argument)
    (infer_motive : Ast.Env.context -> partial (option Ast.term))
    (infer_scrutinee : partial (option Ast.term)) (branches : list direct_case_branch) :
    partial (option Ast.term) :=
  match p.(Ast.pinvert), template_inductive declarations ci.(ci_ind) with
  | Some inversion, Some (md,id) =>
    if valid_instance md.(Ast.Env.ind_universes) p.(Ast.puinst) &&
      (List.length p.(Ast.pparams) =? md.(Ast.Env.ind_npars)) &&
      direct_case_names p.(Ast.pcontext)
        (Ast.Env.vass (mkBindAnn nAnon id.(Ast.Env.ind_relevance)) (Ast.tSort Sort.type0) :: id.(Ast.Env.ind_indices))
    then
      direct_bind (direct_arguments declarations universes Γ
        (template_inductive_telescope p.(Ast.puinst) md id) [] (params ++ indices)) (fun _ =>
      match template_predicate_context ci md id p with
      | Some Δ =>
        direct_bind (direct_sort declarations universes (Δ ++ Γ) (infer_motive (Δ ++ Γ))) (fun s =>
        if direct_case_shape ci md id p s then
          direct_bind (direct_check declarations universes Γ infer_scrutinee
            (Ast.mkApps (Ast.tInd ci.(ci_ind) p.(Ast.puinst)) (p.(Ast.pparams) ++ inversion))) (fun _ =>
          direct_bind (direct_case_branches declarations universes Γ ci md id p id.(Ast.Env.ind_ctors) 0 branches)
            (fun _ => p_ret (template_motive_application ci md id p inversion c)))
        else p_ret None)
      | None => p_ret None
      end)
    else p_ret None
  | _, _ => p_ret None
  end.

From MetaRocq.PCUIC Require Import PCUICCases PCUICCtxInst PCUICEquality PCUICAnnotatedSpine PCUICConversionBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionAgreements
  TemplateCaseTyping TemplateDirectCheckCaseContext TemplateAnnotationSearch.
From Equations Require Import Equations.
From Stdlib Require Import Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Arguments existT {A P}.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signatures : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signatures)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Lemma direct_case_branches_correct Γ ci md id p rawmd rawid cds (k : nat) inputs
    (wfΓ : wf_local Σ Γ)
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
      (case_predicate_context ci.(ci_ind) md id p))
    (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
    (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
    (returns : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort p.(psort)))
    (constructors : forall j cd, nth_error cds j = Some cd -> declared_constructor Σ (ci.(ci_ind), Nat.add k j) md id cd)
    (correct : All (fun i : direct_case_branch => forall Δ, wf_local Σ (Γ ,,, Δ) ->
      direct_inference_correct (Σ := Σ) (Γ ,,, Δ) i.1.(Ast.bbody) (i.2 (trans_local (Γ ,,, Δ)))) inputs) :
  exists result,
    direct_case_branches declarations universes (trans_local Γ) ci rawmd rawid (template_erased_predicate p)
      (map (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes)))) cds) k inputs ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ brs,
        (All2i (metadata_branch_condition (Σ := Σ) Γ ci p p.(psort) md id
          (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) k cds brs *
         All2 (fun cd br => wf_branch cd br) cds brs) *
        (map template_erased_branch brs = map fst inputs) ∥
    end.
Proof.
  induction cds as [|cd cds ih] in k, inputs, constructors, correct |- *;
    destruct inputs as [|[rawbr infer] inputs]; cbn [map direct_case_branches fst snd];
    try solve [exists None; split; [apply hasdef_ret|exact I]].
  - exists (Some tt). split; [apply hasdef_ret|]. apply sq. exists []. repeat split; constructor.
  - depelim correct.
    destruct (direct_case_names rawbr.(Ast.bcontext)
      (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (abstract_instance md.(ind_universes)) cd).(Ast.Env.cstr_args)) eqn:names;
      [|exists None; split; [apply hasdef_ret|exact I]].
    destruct (direct_branch_names_certificate ci.(ci_ind) md cd _ names) as [[cache erased_names] shape].
    pose (br := {| bcontext := map2 set_binder_name rawbr.(Ast.bcontext) (cstr_branch_context ci.(ci_ind) md cd);
      bbody := tRel 0 |}).
    pose proof (parameters := template_case_parameters wfΣ declared side).
    pose proof side as side0. destruct side0 as [_ predicate_shape instance _ predcache _ _ _ _ _ _ _].
    assert (declared_cd : declared_constructor Σ (ci.(ci_ind), k) md id cd).
    { replace k with (Nat.add k 0) by lia. apply constructors. reflexivity. }
    pose proof (wfBranch := recovered_constructor_context_wf wfΣ wfΓ declared_cd instance parameters (br := br) cache).
    pose proof (sorted := direct_branch_type_sorting wfΣ Γ ci md id p k cd br wfΓ declared_cd
      predicate_shape instance predcache parameters returns cache wfBranch).
    pose proof (computed := template_case_branch_application wfΣ declared_cd side block body (br := br) cache).
    change (forget_types br.(bcontext) = rawbr.(Ast.bcontext)) in erased_names.
    change (template_branch_application ci rawmd rawid (template_erased_predicate p)
      (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (abstract_instance md.(ind_universes)) cd) k (forget_types br.(bcontext)) = Some (trans_local (inst_case_branch_context p br),
        trans (case_branch_type ci.(ci_ind) md id p br
          (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2)) in computed.
    rw erased_names -(case_branch_context_eq (p := p) (br := br) cache) in computed.
    rw computed. cbn.
    destruct (direct_check_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ _ _ sorted
      (d _ wfBranch)) as [[[]|] [checked typed]].
    + rw /trans_local /app_context !map_app in checked.
      destruct typed as [[b [typed erased]]].
      assert (constructors_tail : forall j cd', nth_error cds j = Some cd' ->
        declared_constructor Σ (ci.(ci_ind), Nat.add (S k) j) md id cd').
      { intros j cd' found. replace (Nat.add (S k) j) with (Nat.add k (S j)) by lia. exact (constructors (S j) cd' found). }
      destruct (ih (S k) inputs constructors_tail correct) as [result [tail tail_spec]].
      exists result. split.
      * eapply direct_bind_some; [exact checked|exact tail].
      * destruct result; [|exact I]. destruct tail_spec as [[brs [[conditions shapes] erased_brs]]].
        apply sq. exists ({| bcontext := br.(bcontext); bbody := b |} :: brs).
        split; [split|].
        -- constructor; [split; [exact cache|split; [exact wfBranch|split; assumption]]|exact conditions].
        -- constructor; [change (wf_branch_gen cd (forget_types br.(bcontext))); now rw erased_names|exact shapes].
        -- change ({| Ast.bcontext := forget_types br.(bcontext); Ast.bbody := trans b |} :: map template_erased_branch brs =
          rawbr :: map fst inputs).
          rw erased erased_names erased_brs. now destruct rawbr.
    + rw /trans_local /app_context !map_app in checked.
      exists None. split; [now apply direct_bind_none|exact I].
Qed.

Context (valid_instance : universes_decl -> Instance.t -> bool)
  (valid_instance_spec : forall univs inst,
    valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst).

Theorem direct_case_correct Γ ci rawp rawc params indices motive scrutinee branches
    (wfΓ : wf_local Σ Γ)
    (params_erased : map fst params = rawp.(Ast.pparams))
    (indices_erased : forall inversion, rawp.(Ast.pinvert) = Some inversion -> map fst indices = inversion)
    (arguments_correct : All (fun i : direct_argument =>
      direct_inference_correct (Σ := Σ) Γ i.1 (i.2 tt)) (params ++ indices))
    (motive_correct : forall Δ, wf_local Σ (Γ ,,, Δ) ->
      direct_inference_correct (Σ := Σ) (Γ ,,, Δ) rawp.(Ast.preturn) (motive (trans_local (Γ ,,, Δ))))
    (scrutinee_correct : direct_inference_correct (Σ := Σ) Γ rawc scrutinee)
    (branches_correct : All (fun i : direct_case_branch => forall Δ, wf_local Σ (Γ ,,, Δ) ->
      direct_inference_correct (Σ := Σ) (Γ ,,, Δ) i.1.(Ast.bbody) (i.2 (trans_local (Γ ,,, Δ)))) branches) :
  direct_inference_correct (Σ := Σ) Γ (Ast.tCase ci rawp rawc (map fst branches))
    (direct_case declarations universes valid_instance (trans_local Γ) ci rawp rawc params indices motive scrutinee branches).
Proof.
  unfold direct_case.
  destruct (template_inductive declarations ci.(ci_ind)) as [[rmd rid]|] eqn:lookup;
    destruct rawp.(Ast.pinvert) as [inversion|] eqn:inverted;
    try solve [exists None; split; [apply hasdef_ret|exact I]].
  destruct (_ && _ && _) eqn:prechecked;
    [|exists None; split; [apply hasdef_ret|exact I]].
  move/andP: prechecked=> [prechecked names]. move/andP: prechecked=> [valid count].
  destruct (direct_inductive_lookup translated _ _ _ lookup) as [md [id [[declared block] body]]].
  rw (direct_translated_universes _ _ _ block) in valid. apply valid_instance_spec in valid.
  rw (template_translated_npars _ _ _ block) in count. apply Nat.eqb_eq in count.
  pose proof (boundary := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared valid).1).
  assert (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (List.rev (ind_telescope md id rawp.(Ast.puinst)))))).
  { now rw subst_telescope_empty List.rev_involutive. }
  destruct (direct_arguments_correct wfΣ hInj hNorm hComparison translated conversion _ _ [] _ wfΔ arguments_correct)
    as [[[]|] [checked_arguments arguments_sound]].
  2: { exists None. split; [|exact I]. apply direct_bind_none.
       rw (template_inductive_telescope_trans _ _ _ _ _ _ block body). exact checked_arguments. }
  destruct arguments_sound as [[args [typed_args erased_args]]]. rw subst_telescope_empty in typed_args.
  rw map_app params_erased (indices_erased _ eq_refl) in erased_args.
  destruct (direct_case_arguments wfΣ declared typed_args erased_args count)
    as [pars [inds [[[args_split erased_pars] erased_inds] typed_pars]]].
  destruct (direct_predicate_names_certificate ci.(ci_ind) md id rid rawp.(Ast.pcontext) Sort.type0
    _ _ _ _ body names) as [cache erased_names].
  pose (p0 := {| pparams := pars; pindices := inds; psort := Sort.type0; puinst := rawp.(Ast.puinst);
    pcontext := map2 set_binder_name rawp.(Ast.pcontext) (ind_predicate_context ci.(ci_ind) md id);
    preturn := tRel 0 |}).
  pose proof (wfPred := recovered_cached_predicate_context_wf wfΣ
    (direct_predicate_context_wf wfΣ Γ ci.(ci_ind) md id rawp.(Ast.puinst) pars wfΓ declared valid typed_pars) cache).
  change (wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p0)) in wfPred.
  pose proof (computed_context := direct_predicate_context_trans declared (p := p0) valid cache typed_pars block body).
  assert (same_context : template_predicate_context ci rmd rid rawp =
    template_predicate_context ci rmd rid (template_erased_predicate p0)).
  { unfold template_predicate_context. cbn [p0 template_erased_predicate Ast.pparams Ast.puinst Ast.pcontext pparams puinst pcontext].
    unfold forget_types in erased_names. now rw erased_pars erased_names. }
  rw same_context computed_context.
  destruct (direct_sort_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ (motive_correct _ wfPred))
    as [[s|] [sorted_motive motive_sound]].
  2: { exists None. split; [|exact I]. eapply direct_bind_some.
       - rw (template_inductive_telescope_trans _ _ _ _ _ _ block body). exact checked_arguments.
       - apply direct_bind_none. rw /trans_local /app_context map_app in sorted_motive. exact sorted_motive. }
  destruct motive_sound as [[P [typed_motive erased_motive]]].
  pose (p := {| pparams := pars; pindices := inds; psort := s; puinst := rawp.(Ast.puinst);
    pcontext := p0.(pcontext); preturn := P |}).
  assert (erased_p : template_erased_predicate p = rawp).
  { unfold template_erased_predicate. cbn [p p0 pparams pindices psort puinst pcontext preturn].
    change (forget_types p0.(pcontext) = rawp.(Ast.pcontext)) in erased_names.
    change ({| Ast.puinst := rawp.(Ast.puinst); Ast.pparams := map trans pars;
      Ast.pcontext := forget_types p0.(pcontext); Ast.preturn := trans P; Ast.pinvert := Some (map trans inds) |} = rawp).
    rw erased_pars erased_names erased_motive erased_inds -inverted. now destruct rawp. }
  destruct (direct_case_shape ci rmd rid rawp s) eqn:shape.
  2: { exists None. split; [|exact I]. eapply direct_bind_some.
       - rw (template_inductive_telescope_trans _ _ _ _ _ _ block body). exact checked_arguments.
       - eapply direct_bind_some.
         + rw /trans_local /app_context map_app in sorted_motive. exact sorted_motive.
         + rw shape. apply hasdef_ret. }
  assert (annotations : case_annotation_constraints (Σ := Σ) ci p s md id inds).
  { eapply direct_case_shape_sound; [exact block|exact body|exact valid|exact cache|]. now rw erased_p. }
  assert (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s md id inds
    (case_predicate_context ci.(ci_ind) md id p)).
  { destruct annotations. constructor; try assumption. cbn [p pparams]. now rw -args_split. }
  assert (sorted_head : typing Σ Γ (tInd ci.(ci_ind) rawp.(Ast.puinst) (pars ++ inds))
    (tSort (subst_instance_sort rawp.(Ast.puinst) id.(ind_sort)))).
  { eapply type_Ind; try eassumption. now rw -args_split. }
  destruct (direct_check_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ _ _ sorted_head scrutinee_correct)
    as [[[]|] [checked_scrutinee scrutinee_sound]].
  2: { exists None. split; [|exact I]. eapply direct_bind_some.
       - rw (template_inductive_telescope_trans _ _ _ _ _ _ block body). exact checked_arguments.
       - eapply direct_bind_some.
         + rw /trans_local /app_context map_app in sorted_motive. exact sorted_motive.
         + rw shape. apply direct_bind_none. cbn [trans] in checked_scrutinee. rw map_app erased_pars erased_inds in checked_scrutinee. exact checked_scrutinee. }
  destruct scrutinee_sound as [[c [typed_scrutinee erased_c]]].
  assert (constructors : forall j cd, nth_error id.(ind_ctors) j = Some cd ->
    declared_constructor Σ (ci.(ci_ind), j) md id cd).
  { intros j cd found. split; assumption. }
  destruct (direct_case_branches_correct Γ ci md id p rmd rid id.(ind_ctors) 0 branches wfΓ declared side
    block body typed_motive constructors branches_correct) as [result [checked_branches branches_sound]].
  assert (run : forall result_type,
    (direct_bind (direct_case_branches declarations universes (trans_local Γ) ci rmd rid rawp rid.(Ast.Env.ind_ctors) 0 branches)
      (fun _ => p_ret (template_motive_application ci rmd rid rawp inversion rawc))) ↦ result_type ->
    direct_bind (direct_arguments declarations universes (trans_local Γ)
      (template_inductive_telescope rawp.(Ast.puinst) rmd rid) [] (params ++ indices))
      (fun _ => direct_bind (direct_sort declarations universes
        (trans_local (case_predicate_context ci.(ci_ind) md id p0) ++ trans_local Γ)
        (motive (trans_local (case_predicate_context ci.(ci_ind) md id p0) ++ trans_local Γ)))
        (fun s0 => if direct_case_shape ci rmd rid rawp s0 then
          direct_bind (direct_check declarations universes (trans_local Γ) scrutinee
            (Ast.mkApps (Ast.tInd ci.(ci_ind) rawp.(Ast.puinst)) (rawp.(Ast.pparams) ++ inversion)))
            (fun _ => direct_bind (direct_case_branches declarations universes (trans_local Γ) ci rmd rid rawp rid.(Ast.Env.ind_ctors) 0 branches)
              (fun _ => p_ret (template_motive_application ci rmd rid rawp inversion rawc)))
          else p_ret None)) ↦ result_type).
  { intros result_type done. eapply direct_bind_some.
    - rw (template_inductive_telescope_trans _ _ _ _ _ _ block body). exact checked_arguments.
    - eapply direct_bind_some.
      + rw /trans_local /app_context map_app in sorted_motive. exact sorted_motive.
      + rw shape. eapply direct_bind_some; [|exact done].
        cbn [trans] in checked_scrutinee. now rw map_app erased_pars erased_inds in checked_scrutinee. }
  rw erased_p in checked_branches.
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) in run |- *.
  destruct result as [[]|].
  - destruct branches_sound as [[brs [[typed_branches shapes] erased_branches]]].
    pose proof (result_type := template_case_motive_application wfΣ declared (p := p) (indices := inds) typed_scrutinee side block body).
    rw erased_p erased_inds erased_c in result_type.
    exists (Some (trans (case_type (case_predicate_context ci.(ci_ind) md id p) p inds c))). split.
    + apply run. eapply direct_bind_some; [exact checked_branches|]. rw result_type. apply hasdef_ret.
    + apply sq. exists (tCase ci p c brs), (case_type (case_predicate_context ci.(ci_ind) md id p) p inds c).
      split; [split|reflexivity].
      * eapply type_Case; try eassumption.
        -- constructor; [|exact typed_branches].
           unfold wf_branches, wf_branches_gen. apply All2_Forall2. exact shapes.
        -- exact (case_type_sorting (wfΣ := wfΣ) (p := p) declared typed_motive side typed_scrutinee).
      * change (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs) = Ast.tCase ci rawp rawc (map fst branches)).
        now rw erased_p erased_c erased_branches.
  - exists None. split; [apply run; now apply direct_bind_none|exact I].
Qed.
End Correctness.
