(** * Run 125 (L2a, rest): the sort check of a body of the emitted block.

    [mvp_copy_body_sorts_n2]: the [check_ind_sorts] obligation of
    [nested_mvp_body_check_of] for the copy body [mvp_copy_body_bixk_n2],
    from the sort check of the container body, the consistency of the key
    instance, soundness of the universe steps, and the per-field decidable
    check [mvp_fix_leqb] ([NestedMvpFixLeq]) on the fixed fields.  It is the
    emitted-block twin of the last bullet of [mvp_born_copy_body_check]
    ([NestedMvpBornBody]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICPositivityDefault PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICUnivSubstitutionConv PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax NestedMutualTyping
  NestedMutualChecking NestedStagedTyping NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpBodyCheck NestedMvpShare NestedMvpShareChecks NestedMvpBorn NestedMvpBornChecks NestedMvpBornKey
  NestedMvpBornCons NestedMvpBornAll NestedMvpBornArity NestedMvpLateG NestedMvpBornLeadX NestedMvpBornIdx NestedMvpTyping NestedSupportedTarget ModelNestedBlockRealization NestedMvpCapT NestedMvpCapTSound NestedMvpFixT NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpBornN2Bridge NestedMvpBornBody NestedMvpBornBodyN2 NestedMvpFixLeq.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Lemma mvp_copy_body_sorts_n2 {cf : checker_flags} {gc : GuardChecker} {pst : PositivityStable}
  {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}
  sb Σd target md ik keys T (Σ0 : global_env) φ' D C cmd k kc bc kelim ctors ctors' fin fin' :
  mvp_up_sound (PCUICLookup.global_ext_constraints (Σ0, φ')) ->
  wf_ext_wk (Σ0, cmd.(ind_universes)) -> consistent_instance_ext (Σ0, φ') cmd.(ind_universes) k.1.2 ->
  mvp_copy_orderb D C cmd -> In bc cmd.(ind_bodies) ->
  Sort.is_propositional bc.(ind_sort) = false ->
  check_ind_sorts (Σ0, cmd.(ind_universes)) kelim ctors (map (fun c => map decl_sort c.(cstr_args)) bc.(ind_ctors)) fin bc.(ind_sort) ->
  (forall c, In c bc.(ind_ctors) -> forall i d, nth_error (List.rev c.(cstr_args)) i = Some d ->
     mvp_fix_leqb sb Σd target (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)@[k.1.2]) ->
  check_ind_sorts (Σ0, φ') (Some (match kelim with Some e => e | None => IntoAny end)) ctors'
    (map (fun c => nested_constructor_universes (mvp_copy_constructor_bixk_n2 sb Σd target md ik keys T C cmd k kc c).2) bc.(ind_ctors))
    fin' (mvp_cap_sort_u kc k.1.2 cmd bc.(ind_sort)@[k.1.2]).
Proof.
  intros hup wk hcons hro hbI hnp hs0 hfx.
  set Σ := (Σ0, φ').
  have hnp' : Sort.is_propositional bc.(ind_sort)@[k.1.2] = false by (move: hnp; destruct (ind_sort bc)).
  have hupk : forall c, In c bc.(ind_ctors) -> forall i d, nth_error (List.rev c.(cstr_args)) i = Some d ->
    leq_sort (PCUICLookup.global_ext_constraints Σ)
      (mvp_src_sw_b2 Σd target sb (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)@[k.1.2])
      d.(decl_sort)@[k.1.2].
  { intros c hc i d hn. exact (mvp_fix_leqb_leq sb Σd target _ hup _ _ (hfx c hc i d hn)). }
  have hinst := mvp_check_ind_sorts_inst (pst := pst) Σ0 _ _ k.1.2 _ _ ctors' _ _ fin' _ wk hcons hnp hs0.
  have [l' el'] : { l' | bc.(ind_sort)@[k.1.2] = sType l' }.
  { move: hnp. destruct (ind_sort bc) as [| |l0]; try discriminate. intros _. now eexists. }
  have hnth := mvp_copy_sorts_sh_n2_nth (orc := orc) (ft := ft) (ft2 := ft2) (hxf := hxf) sb Σd target C cmd k kc.
  have hcs : forall c, In c bc.(ind_ctors) ->
    Forall (fun a => constructor_arg_smaller (PCUICLookup.global_ext_constraints Σ) a (sType l'))
      (map (subst_instance k.1.2) (map decl_sort c.(cstr_args))).
  { intros c hc. move: (hinst). rewrite el'. intros [_ [hs]]. cbn in hs. rewrite map_map in hs.
    have h := proj1 (Forall_forall _ _) hs _ (in_map (fun c => map (subst_instance k.1.2) (map decl_sort (cstr_args c))) _ _ hc).
    exact h. }
  rewrite mvp_cap_sort_u_t.
  destruct (mvp_cap_sorts_okb_t mvp_cap_sort_okb_u kc k.1.2 cmd) eqn:eo.
  - rewrite /mvp_cap_sort_t eo. rewrite el' in hinst |- *.
    apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ (sType l') (sType l') eq_refl eq_refl hinst).
    apply Forall_map. apply Forall_forall. intros c hc. cbn [snd mvp_copy_constructor_bixk_n2].
    apply (mvp_copy_universes_smaller_id_ft mvp_cap_sort_okb_u (mvp_src_sw_b2 Σd target sb) C cmd k kc _ hnth _ c _ _ _ eo (hupk c hc) (hcs c hc)).
    apply Forall_forall. intros a ha. apply in_rev, in_map_iff in ha. destruct ha as [nb [<- hnb]].
    rewrite -el'. apply (mvp_cap_sort_okb_u_smaller _ _ _ hnp').
    exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) eo bc hbI) nb hnb).
  - rewrite /mvp_cap_sort_t eo. rewrite el' in hinst |- *.
    have hp' : Sort.is_propositional (mvp_sort_lift kc (sType l')) = false by rewrite mvp_sort_lift_univ.
    apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ (sType l') _ eq_refl hp' hinst).
    apply Forall_map. apply Forall_forall. intros c hc. cbn [snd mvp_copy_constructor_bixk_n2].
    exact (mvp_copy_universes_smaller_ft mvp_cap_sort_okb_u (mvp_src_sw_b2 Σd target sb) C cmd k kc _ hnth _ D bc c l' _ _ hro hbI hc eo (hupk c hc) (hcs c hc)).
Qed.

(** The body check of an emitted copy body, with the sort obligation
    discharged by [mvp_copy_body_sorts_n2]; the other obligations of
    [nested_mvp_body_check_of] are hypotheses (they are the arity, validity,
    parameter, constructor-typing, relevance and index facts of the copy). *)
Lemma mvp_copy_body_check_n2_of {cf : checker_flags} {gc : GuardChecker} {pst : PositivityStable}
  {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}
  sb Σd target md ik keys T (Σ0 : global_env) φ' source univs params originals copies r
  D C cmd k kc bc ctors fin :
  let view := mvp_copy_body_bixk_n2 sb Σd target md ik keys T C cmd k kc bc in
  let mt := nested_declaration_block target univs params originals copies in
  let u := abstract_ind_instance mt in
  nth_error (originals ++ copies) r = Some view ->
  typing (Σ0, φ') [] (ind_type (nested_declaration_body target u #|originals| params r view))
    (tSort (ind_type_sort (nested_declaration_body target u #|originals| params r view))) ->
  All (fun c => nested_constructor_valid source target mt #|originals| (nested_binders_context params) c.2)
    view.(nbv_constructors) ->
  All (fun c => nested_constructor_parameters target u #|originals| params c.2) view.(nbv_constructors) ->
  All (fun c => nested_constructor_typed (arities_env (Σ0, φ') target mt) target u #|originals| r view.(nbv_sort)
    (nested_binders_context params) c.2) view.(nbv_constructors) ->
  mvp_up_sound (PCUICLookup.global_ext_constraints (Σ0, φ')) ->
  wf_ext_wk (Σ0, cmd.(ind_universes)) -> consistent_instance_ext (Σ0, φ') cmd.(ind_universes) k.1.2 ->
  mvp_copy_orderb D C cmd -> In bc cmd.(ind_bodies) ->
  Sort.is_propositional bc.(ind_sort) = false ->
  check_ind_sorts (Σ0, cmd.(ind_universes)) bc.(ind_kelim) ctors (map (fun c => map decl_sort c.(cstr_args)) bc.(ind_ctors)) fin bc.(ind_sort) ->
  (forall c, In c bc.(ind_ctors) -> forall i d, nth_error (List.rev c.(cstr_args)) i = Some d ->
     mvp_fix_leqb sb Σd target (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)@[k.1.2]) ->
  isSortRel view.(nbv_sort) view.(nbv_relevance) ->
  All (fun c => ctx_inst (fun Γ t T => lift_typing typing (arities_env (Σ0, φ') target mt) Γ (TermTyp t T))
     (nested_binders_context params ,,, List.rev (nested_constructor_fields target u #|originals| c.2))
     (skipn #|params| (nested_constructor_result c.2))
     (List.rev (lift_context #|nested_constructor_fields target u #|originals| c.2| 0 (nested_body_indices view))))
    view.(nbv_constructors) ->
  nested_body_check (Σ0, φ') source target mt #|originals| params r view.
Proof.
  intros view mt u hr har hv hp ht hup wk hcons hro hbI hnp hs0 hfx hrel hi.
  apply (nested_mvp_body_check_of (Σ0, φ') source target univs params originals copies r view hr har hv hp ht); [|exact hrel|exact hi].
  cbn [view mvp_copy_body_bixk_n2 nbv_constructors nbv_sort nbv_elimination].
  rewrite /mvp_elimination !map_map. exact (mvp_copy_body_sorts_n2 sb Σd target md ik keys T Σ0 φ' D C cmd k kc bc _ ctors _ fin _ hup wk hcons hro hbI hnp hs0 hfx).
Qed.
