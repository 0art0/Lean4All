(** * Decision F stage 3, step 2 (run 62): typing of born-field references

    A born field of the copy of key [k] (table [T], captures [mvp_bcaps T k])
    is the reference [tInd (mkInd target (#|md| + (mvp_base_in (mvp_bkeys T) k' + ind')))
    uabs (params_at ++ map tRel (rev cs) ++ idx)] to a copy of the born key
    [k'].  This file types it in the generic block at [cps := mvp_copies_T ik
    keys T], from [copy_ref_typed_g] (run 62, [NestedMvpCtorTyping] Section
    Copy) at [k'], with the hypothesis [hcpb] supplied by [mvp_block_T_body]
    (the copies of [k'] sit at [mvp_base_in] with captures [mvp_bcaps T k']).
    The born index-instance check [mvp_born_ixb] gives [idx = []]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping
  PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpBorn NestedMvpBornChecks.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BornTyping.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let D := Σ0.(declarations).
Context (ik keys : list mvp_key) (T : mvp_btab).
Let cps := mvp_copies_T D target md ik keys T.
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let Σt := arities_env Σ target mt.
Let uabs := abstract_ind_instance mt.
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hpa : forallb is_assumption md.(ind_params)).

(** The copy of a key of the table without indices, applied to captures
    typed against [mvp_bcaps T k'], is typed at the copy sort. *)
Lemma born_copy_ref_typed ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) k' cmd' b0 bc'
  (hin : In k' (mvp_bkeys T)) (hc : mvp_container D k' = Some cmd')
  (hcons : consistent_instance_ext Σ cmd'.(ind_universes) k'.1.2)
  (hargs : mvp_args_capb ue D target md kn (mvp_bcaps T k') k' cmd' = true)
  (hb : nth_error cmd'.(ind_bodies) b0 = Some bc') (hnil : bc'.(ind_indices) = [])
  (hix : mvp_copy_ix_wb mvp_wx (mvp_copy_cv D) ue D k' bc')
  (hs : wf_sort Σ bc'.(ind_sort)@[k'.1.2]) (Ξ : context) args
  (hw : wf_local Σt (md.(ind_params) ,,, Ξ))
  (ha : All2 (fun a nb => Σt ;;; md.(ind_params) ,,, Ξ |- a : nb.(nb_type)) args (mvp_bcaps T k')) :
  Σt ;;; md.(ind_params) ,,, Ξ |- tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k' + b0))) uabs
    (mvp_params_at #|md.(ind_params)| #|Ξ| ++ args) : tSort (mvp_cap_sort (mvp_bcaps T k') k'.1.2 cmd' bc'.(ind_sort)@[k'.1.2]).
Proof.
  rewrite -(app_nil_r args).
  pose proof (fun b1 bc1 h => @mvp_block_T_body hxf D kn target md ft univs ik keys T k' cmd' b1 bc1 hin hc h) as hcpb.
  have hki : List.rev (mvp_key_indices k' bc') = [] by rewrite /mvp_key_indices hnil.
  exact (copy_ref_typed_g Σ0 kn target md cps wfΣ0 hud onI hpa ue hue k' cmd' hc hcons (mvp_bcaps T k') hargs
    (mvp_base_in D (mvp_bkeys T) k') hcpb Ξ b0 bc' args [] hb hix hs hw ha
    (eq_rect_r (fun Δ => ctx_inst (typing Σt) (md.(ind_params) ,,, Ξ) [] Δ) (ctx_inst_nil _ _) hki)).
Qed.

(** The born field of a field of a constructor of a key [k] of a closed
    table, accepted by the born index-instance check: by
    [mvp_born_closed_noix] its view is a copy reference to [k'] (in the
    table) whose index arguments are the captured variables
    [map tRel (rev cs)], whose capture telescope is [mvp_bcaps T k'] and
    whose container body has no indices.  Given the per-key copy hypotheses
    of [k'] and the typing of the captured variables against
    [mvp_bcaps T k'], its target is typed at the copy sort of [k']. *)
Theorem born_field_ref_typed ind' k' cs cmd' bc' ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (hk' : In k' (mvp_bkeys T)) (hc' : mvp_container D k' = Some cmd')
  (hb' : nth_error cmd'.(ind_bodies) ind'.(inductive_ind) = Some bc') (hnil : bc'.(ind_indices) = [])
  (hcons : consistent_instance_ext Σ cmd'.(ind_universes) k'.1.2)
  (hargs : mvp_args_capb ue D target md kn (mvp_bcaps T k') k' cmd' = true)
  (hix : mvp_copy_ix_wb mvp_wx (mvp_copy_cv D) ue D k' bc')
  (hs : wf_sort Σ bc'.(ind_sort)@[k'.1.2]) (Ξ : context)
  (hw : wf_local Σt (md.(ind_params) ,,, Ξ))
  (hca : All2 (fun a nb => Σt ;;; md.(ind_params) ,,, Ξ |- a : nb.(nb_type)) (map tRel (List.rev cs)) (mvp_bcaps T k')) :
  Σt ;;; md.(ind_params) ,,, Ξ |- nested_field_target target uabs #|mvp_originals D kn target md|
    (nfv_container ind' k'.1.2 k'.2 (mvp_params_at #|md.(ind_params)| #|Ξ|) (map tRel (List.rev cs))
       (mvp_base_in D (mvp_bkeys T) k' + ind'.(inductive_ind))) :
    tSort (mvp_cap_sort (mvp_bcaps T k') k'.1.2 cmd' bc'.(ind_sort)@[k'.1.2]).
Proof.
  cbn [nested_field_target]. rewrite /mvp_originals length_map.
  exact (born_copy_ref_typed ue hue k' cmd' _ bc' hk' hc' hcons hargs hb' hnil hix hs Ξ _ hw hca).
Qed.

End BornTyping.
