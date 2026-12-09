(** * Run 125 (L2a/T4): body check of an emitted copy from the final acceptance

    [mvp_born_final_copy_body_check]: for a key [k] of the table of the
    emitted block [mvp_bshare_bixk_n3] accepted by [mvp_born_okb_final],
    each copy body of [k] passes [nested_body_check], given

    - the typing of its constructors ([hct], e.g. [born_ctor_typed_n2] /
      [born_ctor_typed_n2_old]) and their index obligations ([hix], e.g.
      [born_ctor_idx_n2]);
    - two decidable checks of the container: [mvp_copy_orderb] and the
      fixed-sort bound [mvp_fix_leqb] on every field.

    The arity, relevance, validity and parameter obligations, and the sort
    obligation up to the two checks, are discharged here. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICWeakeningTyp PCUICPositivityDefault PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualTyping NestedStagedTyping NestedMutualChecking NestedMvpBodyCheck
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornNu
  NestedMvpBornBeta2 NestedMvpBornKey NestedMvpBornFinal NestedMvpBornCtorN2 NestedMvpBornValidN2
  NestedMvpFixLeq NestedMvpBornN2Bridge NestedMvpBornArityN2 NestedMvpBornArityFinal.
Import MetaRocq.SetModel.Nested.NestedMvpBornN2Bridge.NestedMvpBodySortsN2.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BodyFinal.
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

Theorem mvp_born_final_copy_body_check k cmd b0 bc
  (hk : In k (mvp_bkeys T)) (hcm : mvp_container D k = Some cmd)
  (hico : mvp_ico cmd k)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hb : nth_error cmd.(ind_bodies) b0 = Some bc)
  (hro : mvp_copy_orderb D k.1.1 cmd)
  (hfx : forall c, In c bc.(ind_ctors) -> forall i d, nth_error (List.rev c.(cstr_args)) i = Some d ->
     mvp_fix_leqb sb D target (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)@[k.1.2])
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
  exact (mvp_copy_body_check_n2_of (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := gcc)) sb D target md ik keys T Σ0 univs kn univs (mvp_params md)
    (mvp_originals D kn target md) b.(bsh_cps) r D k.1.1 cmd k (mvp_bcaps T k) bc _ _ hr (fst har) hvv hpv hct
    (mvp_up_sound_ext Σ hup) wk hcons hro hbI hnp hs0 hfx (snd har) hix).
Qed.

End BodyFinal.
