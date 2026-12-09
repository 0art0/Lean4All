(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.PCUICWeakeningEnv.
Require MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv.
Require MetaRocq.PCUIC.PCUICInductiveRenaming MetaRocq.SetModel.Nested.SupportedNestedSpec.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax.
Require MetaRocq.SetModel.Nested.NestedMutualTyping MetaRocq.SetModel.Nested.NestedMutualChecking.
Require MetaRocq.SetModel.Nested.NestedStagedTyping MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpBodyCheck.
Require MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.NestedMvpShareChecks.
Require MetaRocq.SetModel.Nested.NestedMvpBorn MetaRocq.SetModel.Nested.NestedMvpBornChecks.
Require MetaRocq.SetModel.Nested.NestedMvpBornKey MetaRocq.SetModel.Nested.NestedMvpBornArity.
Require MetaRocq.SetModel.Nested.NestedMvpLateG MetaRocq.SetModel.Nested.NestedMvpBornIdx.
Require MetaRocq.SetModel.Nested.NestedMvpTyping MetaRocq.SetModel.Nested.NestedSupportedTarget.
Require MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.NestedMvpCapT.
Require MetaRocq.SetModel.Nested.NestedMvpBornIxW MetaRocq.SetModel.Nested.NestedMvpCapT.
Require MetaRocq.SetModel.Nested.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.NestedMvpBornNu.
Require MetaRocq.SetModel.Nested.NestedMvpBornN2Bridge MetaRocq.SetModel.Nested.NestedMvpBornBody.
Require MetaRocq.SetModel.Nested.NestedMvpFixLeq MetaRocq.SetModel.Nested.NestedMvpFixLeq2.
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.

(* ---- run 212: merged from NestedMvpBodySortsU2.v ---- *)
Module NestedMvpBodySortsU2.
(** * Run 128: the copy-body sort obligation from the weaker premises.

    Variants of [mvp_copy_universes_smaller_ft] ([NestedMvpBornBodyN2]),
    [mvp_copy_body_sorts_n2] and [mvp_copy_body_check_n2_of]
    ([NestedMvpBodySortsN2]) where [mvp_copy_orderb] is replaced by the
    pi-domain fact [mvp_copy_pi_prop] and [mvp_fix_leqb] by
    [mvp_fix_leqb2] ([NestedMvpFixLeq2]).  Proofs are the old ones. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.PCUICWeakeningEnv MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.PCUIC.PCUICInductiveRenaming.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualTyping MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedStagedTyping MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpBodyCheck MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.NestedMvpShareChecks MetaRocq.SetModel.Nested.NestedMvpBorn MetaRocq.SetModel.Nested.NestedMvpBornChecks MetaRocq.SetModel.Nested.NestedMvpBornKey MetaRocq.SetModel.Nested.NestedMvpBornArity MetaRocq.SetModel.Nested.NestedMvpLateG MetaRocq.SetModel.Nested.NestedMvpBornIdx MetaRocq.SetModel.Nested.NestedMvpTyping MetaRocq.SetModel.Nested.NestedSupportedTarget MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.NestedMvpCapT MetaRocq.SetModel.Nested.NestedMvpBornIxW MetaRocq.SetModel.Nested.NestedMvpCapT.NestedMvpFixT MetaRocq.SetModel.Nested.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.NestedMvpBornNu MetaRocq.SetModel.Nested.NestedMvpBornN2Bridge MetaRocq.SetModel.Nested.NestedMvpBornBody MetaRocq.SetModel.Nested.NestedMvpFixLeq MetaRocq.SetModel.Nested.NestedMvpFixLeq2.
Import MetaRocq.SetModel.Nested.NestedMvpBornArity.NestedMvpBornCons MetaRocq.SetModel.Nested.NestedMvpBornArity.NestedMvpBornAll MetaRocq.SetModel.Nested.NestedMvpBornChecks.NestedMvpBornLeadX MetaRocq.SetModel.Nested.NestedMvpBornIxW.NestedMvpCapTSound MetaRocq.SetModel.Nested.NestedMvpBornN2Bridge.NestedMvpBornBodyN2.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BodyU2.
Context {orc : mvp_orc} {hxf : mvp_hxf} {cf : checker_flags}.
Context (cso : sort -> nested_binder -> bool) (fxs : term -> sort -> sort).
Context (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder).
Context (csf : nat -> context -> context)
  (hnth : forall q L i d, nth_error (csf q L) i = Some d ->
    { d0 : context_decl | nth_error L i = Some d0 /\ d = mvp_set_sort (mvp_copy_sort_sh_ft cso fxs C cmd k kc (q + i) d0) d0 }).

Lemma mvp_copy_universes_smaller_ft_u2 φ D bc c l f res :
  mvp_copy_pi_prop D C cmd -> In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) ->
  mvp_cap_sorts_okb_t cso kc k.1.2 cmd = false ->
  (forall i d, nth_error (List.rev c.(cstr_args)) i = Some d ->
     leq_sort φ (fxs (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)@[k.1.2]) d.(decl_sort)@[k.1.2]) ->
  Forall (fun a => constructor_arg_smaller φ a (sType l)) (map (subst_instance k.1.2) (map decl_sort c.(cstr_args))) ->
  Forall (fun a => constructor_arg_smaller φ a (mvp_sort_lift kc (sType l)))
    (nested_constructor_universes (nested_parameters_prepend kc
      (mvp_fields f 0 (csf 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) res))).
Proof.
  intros hro hb hc eo hupk hs.
  have hsrc : forall d, In d (List.rev c.(cstr_args)) -> constructor_arg_smaller φ d.(decl_sort)@[k.1.2] (sType l).
  { intros d hd. apply in_rev in hd. apply (proj1 (Forall_forall _ _) hs).
    apply (in_map (subst_instance k.1.2)). exact (in_map decl_sort _ _ hd). }
  rw nested_parameters_prepend_universes mvp_fields_universes.
  apply (proj2 (List.Forall_app _ _ _)); split.
  - apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [d [<- hd]].
    apply In_nth_error in hd as [i hi].
    destruct (hnth _ _ _ _ hi) as [d0 [hd0 ->]]. cbn [mvp_set_sort decl_sort Nat.add].
    rw mvp_inst_sorts_rev' /mvp_inst_sorts nth_error_map in hd0.
    destruct (nth_error (List.rev c.(cstr_args)) i) as [d1|] eqn:hd1; [|discriminate]. cbn in hd0. injection hd0 as <-.
    have hin1 := nth_error_In _ _ hd1.
    rw /mvp_copy_sort_sh_ft. cbn [decl_type decl_sort].
    destruct (mvp_classify _ _ _ _ _ _) as [b' idx|na s1 s2 X b' idx|] eqn:hcl.
    + rw /mvp_cap_sort_t eo. apply mvp_arg_smaller_lift_rec. exact (hsrc _ hin1).
    + rw /mvp_cap_sort_t !eo.
      apply nth_error_split in hd1 as (Ξ1 & Ξ2 & eA & el). subst i.
      destruct (hro bc c hb hc Ξ1 d1 Ξ2 na s1 s2 X b' idx eA hcl) as (_ & cb & _ & _ & hsp).
      apply mvp_arg_smaller_lift_pi. rw -PCUICUnivSubst.product_subst_instance hsp. exact (hsrc _ hin1).
    + apply mvp_arg_smaller_lift_fixed. exact (mvp_arg_smaller_leq _ _ _ _ (hupk i d1 hd1) (hsrc _ hin1)).
  - apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [nb [<- hnb]].
    exact (mvp_sort_lift_cap φ _ l nb hnb).
Qed.

End BodyU2.

Lemma mvp_copy_body_sorts_u2 {cf : checker_flags} {gc : GuardChecker} {pst : PositivityStable}
  {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}
  sb Σd target md ik keys T (Σ0 : global_env) φ' D C cmd k kc bc kelim ctors ctors' fin fin' :
  mvp_up_sound (PCUICLookup.global_ext_constraints (Σ0, φ')) ->
  wf_ext_wk (Σ0, cmd.(ind_universes)) -> consistent_instance_ext (Σ0, φ') cmd.(ind_universes) k.1.2 ->
  mvp_copy_pi_prop D C cmd -> In bc cmd.(ind_bodies) ->
  Sort.is_propositional bc.(ind_sort) = false ->
  check_ind_sorts (Σ0, cmd.(ind_universes)) kelim ctors (map (fun c => map decl_sort c.(cstr_args)) bc.(ind_ctors)) fin bc.(ind_sort) ->
  (forall c, In c bc.(ind_ctors) -> forall i d, nth_error (List.rev c.(cstr_args)) i = Some d ->
     mvp_fix_leqb2 sb Σd target (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)@[k.1.2]) ->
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
  { intros c hc i d hn. exact (mvp_fix_leqb2_leq sb Σd target _ hup _ _ (hfx c hc i d hn)). }
  have hinst := mvp_check_ind_sorts_inst (pst := pst) Σ0 _ _ k.1.2 _ _ ctors' _ _ fin' _ wk hcons hnp hs0.
  have [l' el'] : { l' | bc.(ind_sort)@[k.1.2] = sType l' }.
  { move: hnp. destruct (ind_sort bc) as [| |l0]; try discriminate. intros _. now eexists. }
  have hnth := mvp_copy_sorts_sh_n2_nth (orc := orc) (ft := ft) (ft2 := ft2) (hxf := hxf) sb Σd target C cmd k kc.
  have hcs : forall c, In c bc.(ind_ctors) ->
    Forall (fun a => constructor_arg_smaller (PCUICLookup.global_ext_constraints Σ) a (sType l'))
      (map (subst_instance k.1.2) (map decl_sort c.(cstr_args))).
  { intros c hc. move: (hinst). rw el'. intros [_ [hs]]. cbn in hs. rw map_map in hs.
    have h := proj1 (Forall_forall _ _) hs _ (in_map (fun c => map (subst_instance k.1.2) (map decl_sort (cstr_args c))) _ _ hc).
    exact h. }
  rw mvp_cap_sort_u_t.
  destruct (mvp_cap_sorts_okb_t mvp_cap_sort_okb_u kc k.1.2 cmd) eqn:eo.
  - rw /mvp_cap_sort_t eo. rw el' in hinst |- *.
    apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ (sType l') (sType l') eq_refl eq_refl hinst).
    apply Forall_map. apply Forall_forall. intros c hc. cbn [snd mvp_copy_constructor_bixk_n2].
    apply (mvp_copy_universes_smaller_id_ft mvp_cap_sort_okb_u (mvp_src_sw_b2 Σd target sb) C cmd k kc _ hnth _ c _ _ _ eo (hupk c hc) (hcs c hc)).
    apply Forall_forall. intros a ha. apply in_rev, in_map_iff in ha. destruct ha as [nb [<- hnb]].
    rw -el'. apply (mvp_cap_sort_okb_u_smaller _ _ _ hnp').
    exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) eo bc hbI) nb hnb).
  - rw /mvp_cap_sort_t eo. rw el' in hinst |- *.
    have hp' : Sort.is_propositional (mvp_sort_lift kc (sType l')) = false by rw mvp_sort_lift_univ.
    apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ (sType l') _ eq_refl hp' hinst).
    apply Forall_map. apply Forall_forall. intros c hc. cbn [snd mvp_copy_constructor_bixk_n2].
    exact (mvp_copy_universes_smaller_ft_u2 mvp_cap_sort_okb_u (mvp_src_sw_b2 Σd target sb) C cmd k kc _ hnth _ D bc c l' _ _ hro hbI hc eo (hupk c hc) (hcs c hc)).
Qed.

(** The body check of an emitted copy body, with the sort obligation
    discharged by [mvp_copy_body_sorts_u2]; the other obligations of
    [nested_mvp_body_check_of] are hypotheses (they are the arity, validity,
    parameter, constructor-typing, relevance and index facts of the copy). *)
Lemma mvp_copy_body_check_u2_of {cf : checker_flags} {gc : GuardChecker} {pst : PositivityStable}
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
  mvp_copy_pi_prop D C cmd -> In bc cmd.(ind_bodies) ->
  Sort.is_propositional bc.(ind_sort) = false ->
  check_ind_sorts (Σ0, cmd.(ind_universes)) bc.(ind_kelim) ctors (map (fun c => map decl_sort c.(cstr_args)) bc.(ind_ctors)) fin bc.(ind_sort) ->
  (forall c, In c bc.(ind_ctors) -> forall i d, nth_error (List.rev c.(cstr_args)) i = Some d ->
     mvp_fix_leqb2 sb Σd target (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)@[k.1.2]) ->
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
  rw /mvp_elimination !map_map. exact (mvp_copy_body_sorts_u2 sb Σd target md ik keys T Σ0 φ' D C cmd k kc bc _ ctors _ fin _ hup wk hcons hro hbI hnp hs0 hfx).
Qed.
End NestedMvpBodySortsU2.

(* ---- run 212: host file NestedMvpBornBodyFinalU2.v ---- *)
(** * Run 128: [mvp_born_final_copy_body_check_u2], the body check of an
    emitted copy ([mvp_born_final_copy_body_check], NestedMvpBornBodyFinal.v)
    from the weaker container facts [mvp_copy_pi_prop] (instead of
    [mvp_copy_orderb]) and [mvp_fix_leqb2] (instead of [mvp_fix_leqb]),
    see [NestedMvpFixLeq2]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICWeakeningTyp PCUICPositivityDefault PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualTyping NestedStagedTyping NestedMutualChecking NestedMvpBodyCheck
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornNu
  NestedMvpBornBeta2 NestedMvpBornKey NestedMvpBornFinal NestedMvpBornCtorN2 NestedMvpBornValidN2
  NestedMvpFixLeq NestedMvpBornN2Bridge NestedMvpFixLeq2 NestedMvpBornArityN2 NestedMvpBornArityFinal.
Import MetaRocq.SetModel.Nested.NestedMvpBornN2Bridge.NestedMvpBodySortsN2 NestedMvpBornBodyFinalU2.NestedMvpBodySortsU2.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BodyFinalU2.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}
  {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Local Abbreviation D := Σ0.(declarations).
Context {hpxs : mvp_px_sound hxf}.
Context {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0)
  (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (onI : on_inductive (lift_typing typing) Σ kn md) (hpa : forallb is_assumption md.(ind_params)).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t).
Let b := mvp_bshare_bixk_n3 sb D kn target md.
Let T := b.(bsh_T).
Let ik := b.(bsh_sh).(msh_ik).
Let keys := b.(bsh_sh).(msh_keys).
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) b.(bsh_cps).
Let o := #|mvp_originals D kn target md|.
Context (hue : mvp_ue_ok (Some (Lf T)) (global_ext_levels Σ))
  (hok : mvp_born_okb_final sb D kn target md Lf b).

Theorem mvp_born_final_copy_body_check_u2 k cmd b0 bc
  (hk : In k (mvp_bkeys T)) (hcm : mvp_container D k = Some cmd)
  (hico : mvp_ico cmd k)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hb : nth_error cmd.(ind_bodies) b0 = Some bc)
  (hro : mvp_copy_pi_prop D k.1.1 cmd)
  (hfx : forall c, In c bc.(ind_ctors) -> forall i d, nth_error (List.rev c.(cstr_args)) i = Some d ->
     mvp_fix_leqb2 sb D target (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)@[k.1.2])
  (view := mvp_copy_body_bixk_n2 sb D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc)
  (r := #|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
  (hct : All (fun c => nested_constructor_typed (arities_env Σ target mt) target (abstract_ind_instance mt) o r
     view.(nbv_sort) (nested_binders_context (mvp_params md)) c.2) view.(nbv_constructors))
  (hix : All (fun c => ctx_inst (fun Γ t T => lift_typing typing (arities_env Σ target mt) Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,, List.rev (nested_constructor_fields target (abstract_ind_instance mt) o c.2))
     (skipn #|mvp_params md| (nested_constructor_result c.2))
     (List.rev (lift_context #|nested_constructor_fields target (abstract_ind_instance mt) o c.2| 0 (nested_body_indices view))))
    view.(nbv_constructors)) :
  nested_body_check Σ kn target mt o (mvp_params md) r view.
Proof.
  have hbI := nth_error_In _ _ hb.
  have hr : nth_error (mvp_originals D kn target md ++ b.(bsh_cps)) r = Some view.
  { rw nth_error_app_ge; [rw mvp_originals_length /r; lia|].
    rw mvp_originals_length /r. replace (_ + _ - _) with (mvp_base_in D (mvp_bkeys T) k + b0) by lia.
    exact (mvp_copies_T_bixk_n2_nth sb D target md ik keys T k cmd b0 bc hk hcm hb). }
  have har := mvp_born_final_arity_check (pst := pst) (gcc := gcc) Σ0 kn target md (hup := hup) (hpxs := hpxs) wfΣ0 onI hpa sb Lf b hue hok ik keys wfp mt o r
    k cmd hk hcm hcons b0 bc hb.
  have hnp : Sort.is_propositional bc.(ind_sort) = false.
  { move: (proj1 hico). rw /mvp_icontainer => /andP [_ /forallb_forall /(_ bc hbI)] /andP [hp _].
    move: hp. by destruct Sort.is_propositional. }
  have hnd : forallb (fun c => forallb is_assumption (List.rev c.(cstr_args))) bc.(ind_ctors).
  { apply forallb_forall. intros c hc.
    move: (proj1 hico). rw /mvp_icontainer => /andP [_ /forallb_forall /(_ bc hbI)] /andP [_ /forallb_forall /(_ c hc) h].
    apply forallb_forall. intros d hd.
    exact (proj1 (forallb_forall _ _) h d (proj2 (in_rev _ _) hd)). }
  have ob := Alli_nth_error _ _ _ _ _ _ (onInductives (copy_onI (pst := pst) (gcc := gcc) Σ0 wfΣ0 k cmd hcm)) hb.
  have wk : wf_ext_wk (positivity_criterion := pcuic_positivity_criterion) (Σ0, cmd.(ind_universes)).
  { split; [exact wfp|]. exact (mvp_container_udecl Σ0 wfp k cmd hcm). }
  have hs0 := ind_sorts ob. rw (on_ind_body_cunivs _ _ _ _ _ ob hnd) in hs0.
  have hpv := All_nth_error _ _ _ _ _ (mvp_born_final_parameters sb D kn target md) hr.
  have hvv := All_nth_error _ _ _ _ _ (mvp_born_final_copies_valid sb D kn target md Lf hok)
    (mvp_copies_T_bixk_n2_nth sb D target md ik keys T k cmd b0 bc hk hcm hb).
  exact (mvp_copy_body_check_u2_of (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := gcc)) sb D target md ik keys T Σ0 univs kn univs (mvp_params md)
    (mvp_originals D kn target md) b.(bsh_cps) r D k.1.1 cmd k (mvp_bcaps T k) bc _ _ hr (fst har) hvv hpv hct
    (mvp_up_sound_ext Σ hup) wk hcons hro hbI hnp hs0 hfx (snd har) hix).
Qed.

End BodyFinalU2.
