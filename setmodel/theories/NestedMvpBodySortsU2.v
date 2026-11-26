(** * Run 128: the copy-body sort obligation from the weaker premises.

    Variants of [mvp_copy_universes_smaller_ft] ([NestedMvpBornBodyN2]),
    [mvp_copy_body_sorts_n2] and [mvp_copy_body_check_n2_of]
    ([NestedMvpBodySortsN2]) where [mvp_copy_orderb] is replaced by the
    pi-domain fact [mvp_copy_pi_prop] and [mvp_fix_leqb] by
    [mvp_fix_leqb2] ([NestedMvpFixLeq2]).  Proofs are the old ones. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICPositivityDefault PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICUnivSubstitutionConv PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax NestedMutualTyping
  NestedMutualChecking NestedStagedTyping NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpBodyCheck NestedMvpShare NestedMvpShareChecks NestedMvpBorn NestedMvpBornChecks NestedMvpBornKey
  NestedMvpBornCons NestedMvpBornAll NestedMvpBornArity NestedMvpLateG NestedMvpBornLeadX NestedMvpBornIdx NestedMvpTyping NestedSupportedTarget ModelNestedBlockRealization NestedMvpCapT NestedMvpCapTSound NestedMvpFixT NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpBornN2Bridge NestedMvpBornBody NestedMvpBornBodyN2 NestedMvpFixLeq NestedMvpFixLeq2.
From Stdlib Require Import ssreflect ssrbool.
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
  rewrite nested_parameters_prepend_universes mvp_fields_universes.
  apply (proj2 (List.Forall_app _ _ _)); split.
  - apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [d [<- hd]].
    apply In_nth_error in hd as [i hi].
    destruct (hnth _ _ _ _ hi) as [d0 [hd0 ->]]. cbn [mvp_set_sort decl_sort Nat.add].
    rewrite mvp_inst_sorts_rev' /mvp_inst_sorts nth_error_map in hd0.
    destruct (nth_error (List.rev c.(cstr_args)) i) as [d1|] eqn:hd1; [|discriminate]. cbn in hd0. injection hd0 as <-.
    have hin1 := nth_error_In _ _ hd1.
    rewrite /mvp_copy_sort_sh_ft. cbn [decl_type decl_sort].
    destruct (mvp_classify _ _ _ _ _ _) as [b' idx|na s1 s2 X b' idx|] eqn:hcl.
    + rewrite /mvp_cap_sort_t eo. apply mvp_arg_smaller_lift_rec. exact (hsrc _ hin1).
    + rewrite /mvp_cap_sort_t !eo.
      apply nth_error_split in hd1 as (Ξ1 & Ξ2 & eA & el). subst i.
      destruct (hro bc c hb hc Ξ1 d1 Ξ2 na s1 s2 X b' idx eA hcl) as (_ & cb & _ & _ & hsp).
      apply mvp_arg_smaller_lift_pi. rewrite -PCUICUnivSubst.product_subst_instance hsp. exact (hsrc _ hin1).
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
  rewrite /mvp_elimination !map_map. exact (mvp_copy_body_sorts_u2 sb Σd target md ik keys T Σ0 φ' D C cmd k kc bc _ ctors _ fin _ hup wk hcons hro hbI hnp hs0 hfx).
Qed.
