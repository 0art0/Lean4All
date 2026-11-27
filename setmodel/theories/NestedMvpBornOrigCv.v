(** * Run 129 (F1): the originals of the final born block under the late
    check with the raise-under-lift oracle

    [mvp_orig_orderb] (NestedMvpBornOrigBx.v) reads the late fields of the
    originals through [mvp_late_cve mvp_ex].  On [typing] it is false: the
    late field 7 of [type_Fix] / [type_CoFix] ([nth_error mfix n = Some
    decl]) needs [mfixpoint (tUp Sort.t) term] = [list (tUp (def Sort.t
    term))], i.e. a delta unfolding and a raise against a lift under
    [list] ([mvp_cv_d11], NestedMvpConvRup3.v).  [mvp_late_cv3] adds
    [mvp_cv_d11] (with the lookup extended by the block) behind the old
    oracle; [mvp_orig_orderb3] is [mvp_orig_orderb] with the late
    conjunct read through it (the lead conjunct unchanged).  The twins
    [mvp_original_ncc_typed_cv] / [mvp_original_ncc_indices_cv] of the
    [_bx] theorems take it; they go through [mvp_fields_typed_cv], the twin
    of [mvp_fields_typed] generic in a sound late oracle.  Additive. *)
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
  NestedInductiveRenamingPrefix FreshNameInvariance NestedMvpCompile NestedMvpConv NestedMvpConvD NestedMvpCvLead NestedMvpTarget NestedMvpArgsMt NestedMvpLamX NestedMvpTyping NestedMutualSyntax NestedMvpInferX
  ModelPCUICLemmas NestedMvpInfer NestedMvpCtxInst NestedMvpILead NestedMvpIContainer NestedMvpNorm NestedMvpNormPass NestedMvpNctConv
  NestedMvpXOracle NestedMvpXOracleTyp NestedMvpBetaX NestedMvpShare.
From MetaRocq.SetModel Require Import NestedMvpCapSort NestedMvpLateG NestedMvpBetaMt.
From MetaRocq.SetModel Require Import NestedMvpCapT NestedMvpFixT.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpCtorTyping NestedMvpCapTSound NestedMvpOrigSortU NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpBornCtorN2 NestedMvpBorn NestedMvpBornTyping.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpBornOrigBx NestedMvpConvRup3 NestedMvpBornGxS.
Set Default Goal Selector "!".

Definition mvp_late_cv3 {orc : mvp_orc} {hxf : mvp_hxf} (Σ : global_declarations) kn md : context -> Sort.t -> term -> term -> bool :=
  mvp_cv_or (mvp_late_cve mvp_ex Σ kn md) (mvp_cv_d11 (mvp_ext_lookup Σ kn md) mvp_poly_inst Σ).

Definition mvp_orig_orderb3 {orc : mvp_orc} {hxf : mvp_hxf} (Σ : global_declarations) kn target md : bool :=
  mvp_late_okb_d mvp_dx (mvp_late_cv3 Σ kn md) Σ kn target md &&
  mvp_orig_lead_dvb mvp_dx (mvp_late_cve mvp_ex Σ kn md) (mvp_gate_cv Σ kn md) Σ kn target md.

(** Run 137: the shape of [mvp_indexed_cvb] at any late oracle (was
    [mvp_indexed_capb3_spec], NestedMvpIndexed3.v, now its instance). *)
Lemma mvp_indexed_cvb_spec {orc : mvp_orc} {hxf : mvp_hxf} cv Σ kn target md : mvp_indexed_cvb cv Σ kn target md ->
  forall b, In b md.(ind_bodies) ->
  (forall d, In d b.(ind_indices) -> d.(decl_body) = None) /\
  (forall c t, In c b.(ind_ctors) -> In t c.(cstr_indices) ->
     closedn (#|md.(ind_params)| + #|c.(cstr_args)|) t /\ no_ind_occ kn t /\ no_ind_occ target t) /\
  (b.(ind_indices) = [] \/
   forall c, In c b.(ind_ctors) -> #|c.(cstr_args)| <= mvp_first_occ Σ kn (List.rev c.(cstr_args)) \/
     mvp_res_inst_cvib cv Σ kn md b c).
Proof.
  move=> /forallb_forall h b hb.
  move: (h b hb) => /andP [/andP [/forallb_forall ha /forallb_forall hr] hn].
  split; [|split].
  - intros d hd. move: (ha d hd). rewrite /is_assumption. now destruct (decl_body d).
  - intros c t hc ht. move: (hr c hc) => /forallb_forall /(_ t ht) /andP [/andP [h1 h2] h3]. easy.
  - move/orP: hn => [hn|/forallb_forall hc]; [left; now destruct (ind_indices b)|right].
    intros c hc'. move: (hc c hc') => /orP [hle|hr']; [left; now apply Nat.leb_le|right; exact hr'].
Qed.

Section OrigCv.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (sb : bool) (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Local Notation D := Σ0.(declarations).
Context (ik keys : list mvp_key) (T : list (mvp_key * list nested_binder)).
Let cps := mvp_copies_T_bixk_n2 sb D target md ik keys T.
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let Σs := arities_env Σ kn md.
Let Σt := arities_env Σ target mt.
Local Notation sw := (mvp_swap kn target).
Local Notation rn := (nested_map_names sw).
Local Notation uabs := (abstract_ind_instance mt).
Local Notation o := #|mvp_originals D kn target md|.
Context {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf}.
Context {cvx : context -> Sort.t -> term -> term -> bool} {hcvx : mvp_cvx_sound Σ0 cvx}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn Σ0.(declarations)) (ftg : fresh_global target Σ0.(declarations))
  (ne : kn <> target)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_asmb orc hxf md).
Context (hcps0 : md.(ind_bodies) = [] -> cps = []).

Let mvp_params_context := @mvp_params_context md hpa.
Let mvp_params_len := @mvp_params_len md.
Let mvp_swap_kn := @mvp_swap_kn kn target.
Let mvp_wf_sort_source := @mvp_wf_sort_source cf gc pc pst gcc Σ0 kn md wfΣ0 hud fkn onI.
Let copy_nct_wf := @copy_nct_wf hxf cf gc Σ0 kn target md cps.
Let mvp_body_sort_wf := @mvp_body_sort_wf cf gc pc pst gcc Σ0 kn md wfΣ0 onI.
Let mvp_cindices_rename := @mvp_cindices_rename hxf cf gc pc pst gcc Σ0 kn target md cps wfΣ0 hud fkn ftg ne onI.
Let mvp_concl_typed := @mvp_concl_typed hxf cf gc pc pst gcc Σ0 kn target md cps wfΣ0 hud fkn onI.
Let mvp_fields_typed := @mvp_fields_typed orc hxf cf gc pc pst gcc Σ0 kn target md cps hup wfΣ0 hud fkn ftg ne onI hblk hpa hidx hcps0.
Let mvp_indices_closed := @mvp_indices_closed cf gc pc Σ0 kn md wfΣ0 onI.
Let mvp_indices_fixed := @mvp_indices_fixed cf gc pc Σ0 kn target md wfΣ0 fkn ftg onI.
Let mvp_indices_inst := @mvp_indices_inst hxf cf gc pc pst gcc Σ0 kn target md cps wfΣ0 hud onI.
Let mvp_key_consistent := @mvp_key_consistent hxf cf gc pc Σ0 kn target md wfΣ0 onI hsrc.
Let mvp_lead_wf_src := @mvp_lead_wf_src hxf cf gc pc pst gcc Σ0 kn target md cps wfΣ0 hud fkn onI.
Let mvp_lift_typing_swap := @mvp_lift_typing_swap orc hxf cf gc pc gcc Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa hidx hcps0.
Let mvp_mt_original_body := @mvp_mt_original_body hxf Σ0 kn target md cps.
Let mvp_original_body_indices := @mvp_original_body_indices orc hxf cf gc pc Σ0 kn target md wfΣ0 fkn onI hidx.
Let mvp_original_fields_length := @mvp_original_fields_length hxf Σ0 kn target md cps.
Let mvp_original_fields_prefix := @mvp_original_fields_prefix hxf cf gc pc Σ0 kn target md cps wfΣ0 hud fkn ftg ne onI hsrc.
Let mvp_original_fields_swap := @mvp_original_fields_swap hxf cf gc pc Σ0 kn target md cps wfΣ0 hud fkn ftg ne onI hsrc.
Let mvp_params_app := @mvp_params_app cf gc pc Σ0 kn target md wfΣ0 fkn ftg onI.
Let mvp_params_wf_target := @mvp_params_wf_target orc hxf cf gc pc gcc Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0.
Let mvp_source_body := @mvp_source_body cf gc pc Σ0 kn md onI.
Let mvp_type_iind := @mvp_type_iind hxf cf gc pc pst gcc Σ0 kn target md cps wfΣ0 hud onI hpa.
Let mvp_type_ind := @mvp_type_ind hxf cf gc pc pst gcc Σ0 kn target md cps wfΣ0 hud onI hpa.
Let mvp_typing_swap := @mvp_typing_swap orc hxf cf gc pc gcc Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa hidx hcps0.
Let mvp_wf_source := @mvp_wf_source cf gc pc Σ0 kn md wfΣ0 hud fkn onI.
Let orig_res_inst_cv := @orig_res_inst_cv orc hxf cf gc pc pst gcc Σ0 kn target md cps hup wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0.

Local Notation mvp_fix_inv := (@NestedMvpCtorTyping.mvp_fix_inv hxf Σ0 kn target md).
Local Notation mvp_fix_inv_cons := (@NestedMvpCtorTyping.mvp_fix_inv_cons hxf Σ0 kn target md).
Local Notation mvp_orig_sort_relevance := (@NestedMvpCtorTyping.mvp_orig_sort_relevance hxf Σ0 kn target md).
Local Notation mvp_prefix_eq := (NestedMvpCtorTyping.mvp_prefix_eq kn target).
Local Notation mvp_prefix_cons := (NestedMvpCtorTyping.mvp_prefix_cons kn target).
Local Notation mvp_prefix_firstn := (NestedMvpCtorTyping.mvp_prefix_firstn kn target).
Let mvp_field_rename := @mvp_field_rename cf gc pc Σ0 kn target md wfΣ0 hud fkn ftg ne onI.
Let mvp_params_fixed := @mvp_params_fixed cf gc pc Σ0 kn target md wfΣ0 fkn ftg onI.
Let mvp_params_wf_src := @mvp_params_wf_src cf gc pc gcc Σ0 kn md wfΣ0 hud fkn onI.
Let mvp_late_cv_sound := @mvp_late_cv_sound orc hxf cf gc pc pst gcc Σ0 kn md hup wfΣ0 hud fkn onI.

(** The late conversion-aware check is sound for any sound oracle. *)
Lemma mvp_late_cvb_sound_cv cv (hcv : mvp_cv_sound Σs cv) Γ T' s : mvp_late_cvb cv D kn md Γ T' s -> wf_local Σs Γ ->
  wf_universes Σs T' -> Σs ;;; Γ |- T' : tSort s.
Proof.
  rewrite /mvp_late_cvb.
  destruct (mvp_infer_cv (mvp_ext_lookup D kn md) mvp_poly_inst cv Γ T') as [TS|] eqn:hi; [|discriminate].
  intros e hw hu. apply eqb_eq in e. subst TS.
  exact (mvp_infer_cv_sound _ _ Σs mvp_wf_source (fun k => mvp_ext_lookup_spec Σ kn md k) (mvp_poly_inst_sound Σs) _
    hcv T' Γ _ hi hw hu).
Qed.

(** [mvp_late_cv3] is sound in the source environment. *)
Lemma mvp_late_cv3_sound : mvp_cv_sound Σs (mvp_late_cv3 D kn md).
Proof.
  exact (mvp_cv_or_sound Σs _ _ mvp_late_cv_sound
    (mvp_cv_d11_sound (mvp_ext_lookup D kn md) mvp_poly_inst Σs mvp_wf_source (fun k => mvp_ext_lookup_spec Σ kn md k)
      (mvp_poly_inst_sound Σs) (hup := hup) D)).
Qed.

(** Twin of [mvp_fields_typed] (NestedMvpCtorTyping.v) whose late premise
    is read through any sound oracle [cv] (the original is the instance
    [cv := mvp_late_cve mvp_ex D kn md]). *)
Lemma mvp_fields_typed_cv (cv : context -> Sort.t -> term -> term -> bool) (hcv : mvp_cv_sound Σs cv) (wfΣt : wf Σt.1) (A : context) (g : nat) (res : nat -> list term) (ri : nat) (s : sort)
  (hbody : forall d, In d A -> d.(decl_body) = None)
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σs (md.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)))
  (hlate : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> g <= #|Ξ1| ->
     mvp_occurrence D kn target md g #|Ξ1| d.(decl_type) = None ->
     mvp_late_fieldb_d mvp_dx cv D kn md (md.(ind_params) ,,, List.rev (firstn g A)) g #|Ξ1| d)
  (hkey : forall Ξ1 d Ξ2 ind k, A = Ξ1 ++ d :: Ξ2 ->
     mvp_occurrence D kn target md g #|Ξ1| d.(decl_type) = Some (ind, k) -> In k (mvp_keys D kn target md))
  (hsort : mvp_occ_sorts_okb D kn target md g 0 A)
  (hocc : forall Ξ1 d Ξ2 ind k Ξc, A = Ξ1 ++ d :: Ξ2 ->
     mvp_occurrence D kn target md g #|Ξ1| d.(decl_type) = Some (ind, k) -> #|Ξc| = #|Ξ1| ->
     wf_local Σt (md.(ind_params) ,,, Ξc) ->
     (∑ Ξr, Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g A))) -> mvp_fix_inv g Ξ1 Ξc ->
     Σt ;;; md.(ind_params) ,,, Ξc |- nested_field_target target uabs o (mvp_original_field D kn target md g #|Ξ1| d.(decl_type)) :
       tSort (mvp_orig_sort D kn target md g #|Ξ1| d))
  (hres : forall Ξ, #|Ξ| = #|A| -> wf_local Σt (md.(ind_params) ,,, Ξ) ->
     (#|A| <= g -> Ξ = nested_map_context sw (List.rev A)) ->
     (∑ Ξr, Ξ = Ξr ++ nested_map_context sw (List.rev (firstn g A))) ->
     nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, Ξ) (ncv_result (res #|A|))) :
  forall Tf Ξ1 Ξc, A = Ξ1 ++ Tf -> #|Ξc| = #|Ξ1| -> wf_local Σt (md.(ind_params) ,,, Ξc) ->
  (∑ Ξr, Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g Ξ1))) -> mvp_fix_inv g Ξ1 Ξc ->
  nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, Ξc)
    (mvp_fields (mvp_original_field D kn target md g) #|Ξ1| (mvp_orig_sorts D kn target md g #|Ξ1| Tf) res).
Proof.
  induction Tf as [|d Tf IH]; intros Ξ1 Ξc eA hl hw hinv hfx;
    cbn [mvp_fields mvp_orig_sorts mvp_set_sort decl_name decl_type decl_sort].
  - rewrite app_nil_r in eA. subst A. apply hres; [exact hl|exact hw|intros hle; exact (mvp_prefix_eq _ _ _ hl hle hinv)|exact hinv].
  - have hT' := hT Ξ1 d Tf eA.
    have hbd : d.(decl_body) = None. { apply hbody. rewrite eA. apply in_or_app. right. now left. }
    have hd' : A = (Ξ1 ++ [d]) ++ Tf by rewrite eA -app_assoc.
    have el : S #|Ξ1| = #|Ξ1 ++ [d]| by rewrite length_app /=; lia.
    pose proof hT' as [_ [s' [hty [[es _]]]]]. cbn in es, hty. subst s'.
    destruct (mvp_occurrence D kn target md g #|Ξ1| d.(decl_type)) as [[ind k]|] eqn:ho.
    + have [_ hle] := mvp_occurrence_some _ _ _ _ _ _ _ ho.
      have hpre : ∑ Ξr, Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g A))
        by rewrite eA mvp_prefix_firstn //.
      have hty' := hocc Ξ1 d Tf ind k Ξc eA ho hl hw hpre hfx.
      have hlt := lift_typing_resort _ _ _ _ _ _ _ _ _ (mvp_orig_sort_relevance g #|Ξ1| d) hT' hty'.
      econstructor.
      * exact hlt.
      * rewrite el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
        -- exact hd'.
        -- cbn. rewrite length_app /=. lia.
        -- apply localenv_cons_abs; [exact hw|exact hlt].
        -- exact (mvp_prefix_cons _ _ _ _ _ hle hinv).
        -- apply mvp_fix_inv_cons; [exact hfx|]. intros hn. rewrite hn in ho. discriminate.
    + have ef : mvp_original_field D kn target md g #|Ξ1| d.(decl_type) =
        mvp_view_of_term target (mvp_instance md) (nested_map_names (mvp_rename kn target) d.(decl_type))
        by rewrite /mvp_original_field ho.
      have eft : nested_field_target target uabs o
        (mvp_view_of_term target (mvp_instance md) (nested_map_names (mvp_rename kn target) d.(decl_type))) = rn d.(decl_type).
      { change (abstract_ind_instance mt) with (mvp_instance md). rewrite mvp_view_of_term_target.
        exact (mvp_field_rename _ _ _ hty). }
      have hlt : lift_typing typing Σt (md.(ind_params) ,,, Ξc) (j_vass_s d.(decl_name) (rn d.(decl_type)) d.(decl_sort)).
      { destruct (le_lt_dec g #|Ξ1|) as [hge|hgt]; cycle 1.
        - (* leading field: transported from the source [on_cargs] *)
          have eΞ := mvp_prefix_eq Ξc Ξ1 g hl ltac:(lia) hinv.
          have h := mvp_lift_typing_swap _ _ hT'. rewrite mvp_params_app -eΞ in h.
          cbn [judgment_map option_map j_term j_typ j_univ j_rel] in h. exact h.
        - have efA : firstn g A = firstn g Ξ1 by rewrite eA mvp_prefix_firstn.
          have hwΓ0 : wf_local Σs (md.(ind_params) ,,, List.rev (firstn g Ξ1)).
          { have hwl := typing_wf_local hty. rewrite -{1}(firstn_skipn g Ξ1) List.rev_app_distr in hwl.
            rewrite /app_context -app_assoc in hwl. exact (wf_local_app_l _ (_ ++ _) _ hwl). }
          have huq : forall q, lift0 q (mvp_lower q d.(decl_type)) = d.(decl_type) -> wf_universes Σs (mvp_lower q d.(decl_type)).
          { intros q el'. have h := proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σs) mvp_wf_source hty)).
            rewrite -el' wf_universes_lift in h. exact (h _ _). }
          (* the field is the lift of a type typed in the parameters alone
             (left) or in the leading prefix (right), by the literal late
             check or, behind [mvp_dx], by the conversion-aware one *)
          have hcase : (lift0 #|Ξ1| (mvp_lower #|Ξ1| d.(decl_type)) = d.(decl_type) ×
                         Σs ;;; md.(ind_params) |- mvp_lower #|Ξ1| d.(decl_type) : tSort d.(decl_sort)) +
                       (lift0 (#|Ξ1| - g) (mvp_lower (#|Ξ1| - g) d.(decl_type)) = d.(decl_type) ×
                         Σs ;;; md.(ind_params) ,,, List.rev (firstn g Ξ1) |- mvp_lower (#|Ξ1| - g) d.(decl_type) : tSort d.(decl_sort)).
          { move: (hlate Ξ1 d Tf eA hge ho). rewrite /mvp_late_fieldb_d efA.
            destruct (mvp_late_fieldb true D kn md (md.(ind_params) ,,, List.rev (firstn g Ξ1)) g #|Ξ1| d) eqn:hold.
            - intros _. move: hold. rewrite /mvp_late_fieldb.
              destruct (mvp_late_field0b true D kn md #|Ξ1| d) eqn:hlf0; cbn [orb]; intros hlf; [clear hlf; rename hlf0 into hlf|clear hlf0].
              + destruct (andb_prop _ _ hlf) as [el' hc]. apply eqb_eq in el'. left. split; [exact el'|].
                exact (mvp_check_app_sound _ _ Σs (fun k => mvp_ext_lookup_spec Σ kn md k) (mvp_poly_inst_sound Σs) (hup := hup)
                  _ _ _ hc mvp_params_wf_src (huq _ el')).
              + destruct (andb_prop _ _ hlf) as [el' hc]. apply eqb_eq in el'. right. split; [exact el'|].
                exact (mvp_check_app_sound _ _ Σs (fun k => mvp_ext_lookup_spec Σ kn md k) (mvp_poly_inst_sound Σs) (hup := hup)
                  _ _ _ hc hwΓ0 (huq _ el')).
            - case: ifP => _; [|discriminate].
              destruct (mvp_late_field0_cvb cv D kn md #|Ξ1| d) eqn:hlf0; intros hlf; [clear hlf; rename hlf0 into hlf|clear hlf0].
              + move: hlf. rewrite /mvp_late_field0_cvb. cbv zeta.
                destruct (lift0 #|Ξ1| (mvp_lower #|Ξ1| d.(decl_type)) == d.(decl_type)) eqn:el'; [|discriminate].
                apply eqb_eq in el'. intros hc. left. split; [exact el'|].
                exact (mvp_late_cvb_sound_cv cv hcv _ _ _ hc mvp_params_wf_src (huq _ el')).
              + move: hlf. rewrite /mvp_late_field1_cvb. cbv zeta.
                destruct (lift0 (#|Ξ1| - g) (mvp_lower (#|Ξ1| - g) d.(decl_type)) == d.(decl_type)) eqn:el'; [|discriminate].
                apply eqb_eq in el'. intros hc. right. split; [exact el'|].
                exact (mvp_late_cvb_sound_cv cv hcv _ _ _ hc hwΓ0 (huq _ el')). }
          destruct hcase as [[el' hs]|[el' hs]].
          + (* late field: inferred in the parameters alone, then weakened *)
            set T' := mvp_lower #|Ξ1| d.(decl_type) in el' hs.
            have h5 := mvp_typing_swap _ _ _ hs. rewrite /nested_map_context mvp_params_fixed in h5. cbn in h5.
            have h6 := weakening Σt md.(ind_params) Ξc _ _ wfΣt hw h5. cbn in h6.
            rewrite -el' nested_map_names_lift -hl.
            eapply lift_typing_retype; [exact hT'|]. apply h6. all: try exact _. all: try exact wfΣt.
          + (* G7a late field: inferred in the leading prefix, then weakened
               by the fields after the first genuine occurrence *)
            set T' := mvp_lower (#|Ξ1| - g) d.(decl_type) in el' hs.
            have h5 := mvp_typing_swap _ _ _ hs. rewrite mvp_params_app in h5.
            destruct hinv as [Ξr eΞ].
            have hlr : #|Ξr| = #|Ξ1| - g.
            { move: hl. rewrite eΞ length_app /nested_map_context /map_context length_map List.length_rev
                List.length_firstn. lia. }
            have hw1 : wf_local Σt (md.(ind_params) ,,, nested_map_context sw (List.rev (firstn g Ξ1)) ,,, Ξr)
              by move: hw; rewrite eΞ /app_context app_assoc.
            have h6 := weakening Σt _ Ξr _ _ wfΣt hw1 h5.
            rewrite -el' nested_map_names_lift -hlr eΞ.
            eapply lift_typing_retype; [exact hT'|]. rewrite /app_context -app_assoc. exact (h6 _). }
      have es : mvp_orig_sort D kn target md g #|Ξ1| d = d.(decl_sort) by rewrite /mvp_orig_sort ho.
      rewrite ef es. econstructor.
      * rewrite eft. exact hlt.
      * rewrite eft el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
        -- exact hd'.
        -- cbn. rewrite length_app /=. lia.
        -- apply localenv_cons_abs; [exact hw|exact hlt].
        -- destruct (le_lt_dec g #|Ξ1|) as [hge|hgt]; [exact (mvp_prefix_cons _ _ _ _ _ hge hinv)|].
           exists []. have eΞ := mvp_prefix_eq Ξc Ξ1 g hl ltac:(lia) hinv.
           have ef1 : firstn g (Ξ1 ++ [d]) = Ξ1 ++ [d] by apply List.firstn_all2; rewrite length_app /=; lia.
           rewrite ef1 eΞ List.rev_app_distr /nested_map_context /map_context /=. f_equal.
           destruct d as [na [bd|] ty sd]; cbn in hbd |- *; [discriminate|reflexivity].
        -- apply mvp_fix_inv_cons; [exact hfx|]. intros _. symmetry. exact (mvp_field_rename _ _ _ hty).
Qed.

Theorem mvp_original_ncc_typed_cvl {wd : bool} (cvl : context -> Sort.t -> term -> term -> bool) (hcvl : mvp_cv_sound Σs cvl)
  (wfΣt : wf Σt.1) (hlate : mvp_late_okb_d mvp_dx (mvp_late_cv3 D kn md) D kn target md)
  (hlead : mvp_orig_lead_cvb cvl D kn target md) (hix : mvp_indexed_cvb cvl D kn target md) (hsorts : mvp_copy_sorts_okb D kn target md)
  (hccl : mvp_caps_closedb D kn target md = true)
  (hkx : forall k cmd, In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
     {ue : option LevelSet.t & mvp_ue_ok ue (global_ext_levels Σ) /\
       mvp_cap_tel_wb ue D mvp_wx (mvp_bcaps T k) = true /\
       mvp_copy_indices_wb mvp_wx cvx ue D k cmd = true} *
     [/\ In k (mvp_bkeys T), mvp_base D kn target md k = mvp_base_in D (mvp_bkeys T) k,
        mvp_key_caps D kn target md k = mvp_bcaps T k,
        mvp_cap_sorts_okb_t mvp_cap_sort_okb_u (mvp_bcaps T k) k.1.2 cmd &
        forallb (fun bc => negb (Sort.is_propositional bc.(ind_sort)@[k.1.2])) cmd.(ind_bodies)])
  (hcaps : mvp_caps_okb D kn target md) (hdeps : mvp_deps_gokb wd D kn target md)
  i b j c :
  nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  nested_constructor_typed Σt target uabs o i b.(ind_sort) (nested_binders_context (mvp_params md))
    (mvp_original_constructor D kn target md c).2.
Proof.
  intros hb hj.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hb))) as [cu [_ oc]].
  have hcargs := on_cargs oc.
  move: hsrc => /forallb_forall /(_ b hbI) /andP [_ /forallb_forall /(_ c hcI) /andP [hnd _]].
  have hbody := assumption_fields_none _ hnd.
  rewrite mvp_params_context. cbn [snd mvp_original_constructor].
  change (md.(ind_params)) with (md.(ind_params) ,,, []).
  refine (mvp_fields_typed_cv (mvp_late_cv3 D kn md) mvp_late_cv3_sound wfΣt (List.rev c.(cstr_args)) (mvp_first_occ D kn (List.rev c.(cstr_args))) _ i b.(ind_sort)
    _ _ _ _ _ _ _ (List.rev c.(cstr_args)) [] []
    eq_refl eq_refl _ _ _).
  - exact hbody.
  - intros Ξ1 d Ξ2 e. apply (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 e). apply hbody. rewrite e.
    apply in_or_app. right. now left.
  - intros Ξ1 d Ξ2 eA hle hn.
    apply (mvp_late_okb_d_spec _ _ D kn target md hlate b c hbI hcI #|Ξ1| d); [|exact hle|exact hn].
    rewrite eA nth_error_app2 // Nat.sub_diag. reflexivity.
  - intros Ξ1 d Ξ2 ind k eA ho. apply (mvp_keys_complete D kn target md b c #|Ξ1| d ind k hbI hcI); [|exact ho].
    rewrite eA nth_error_app2 // Nat.sub_diag. reflexivity.
  - move: hsorts => /forallb_forall /(_ b hbI) /forallb_forall /(_ c hcI). exact.
  - intros Ξ1 d Ξ2 ind k Ξc eA ho hl hw [Ξr eΞ] hfx.
    have hn : nth_error (List.rev c.(cstr_args)) #|Ξ1| = Some d by rewrite eA nth_error_app2 // Nat.sub_diag.
    have hk := mvp_keys_complete D kn target md b c #|Ξ1| d ind k hbI hcI hn ho.
    have hsort1 : mvp_occ_sorts_okb D kn target md (mvp_first_occ D kn (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args))
      by move: hsorts => /forallb_forall /(_ b hbI) /forallb_forall /(_ c hcI).
    destruct (mvp_occ_sorts_nth D kn target (md:=md) _ 0 Ξ1 d Ξ2 ind k
      (eq_ind _ (fun A0 => is_true (mvp_occ_sorts_okb D kn target md (mvp_first_occ D kn (List.rev c.(cstr_args))) 0 A0)) hsort1 _ eA) ho)
      as (cmd & bc & hcm & hbc & hs).
    have hcons := mvp_key_consistent k cmd hk hcm.
    destruct (hkx k cmd hk hcm) as [[ue [hue [hcapsA hcix]]] [hkb heb hkc hokt hnp]].
    have hcixb := mvp_copy_indices_wb_spec _ _ _ D k cmd hcix _ _ hbc.
    have hbd : d.(decl_body) = None. { apply hbody. rewrite eA. apply in_or_app. right. now left. }
    pose proof (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 eA hbd) as [_ [s' [hty [[es _]]]]]. cbn in es, hty. subst s'.
    have hinst := mvp_orig_lead_cvb_spec _ D kn target md
      hlead b c hbI hcI #|Ξ1| d (ind, k) hn ho.
    have hceq := proj2 (mvp_caps_okb_spec D kn target md b c #|Ξ1| d ind k hcaps hbI hcI hn ho).
    rewrite hkc in hceq.
    have hcap : forall j0, In j0 (mvp_occ_captures D #|Ξ1| d.(decl_type)) -> j0 < #|Ξ1| /\
      exists e, nth_error Ξ1 (#|Ξ1| - S j0) = Some e /\
        mvp_occurrence D kn target md (mvp_first_occ D kn (List.rev c.(cstr_args))) (#|Ξ1| - S j0) e.(decl_type) = None /\
        closedn 0 e.(decl_type).
    { intros j0 hj0.
      have hdp : mvp_depsgb wd D kn target md (mvp_first_occ D kn (List.rev c.(cstr_args))) [] 0 (List.rev c.(cstr_args))
        by move: hdeps => /forallb_forall /(_ b hbI) /forallb_forall /(_ c hcI).
      destruct (mvp_depsb_capture _ _ _ _ _ _ _ hdp #|Ξ1| d (ind, k) hn ho j0 hj0) as (hlt & hfxd & _).
      have hlt' : j0 < #|Ξ1| := hlt. split; [exact hlt'|].
      destruct (hfxd hlt') as (e & he & hfe).
      have hfe' : is_true (mvp_fixedb D kn target md (mvp_first_occ D kn (List.rev c.(cstr_args))) (#|Ξ1| - S j0) e.(decl_type)) := hfe.
      destruct (mvp_caps_closedb_spec _ _ _ _ b c #|Ξ1| d (ind, k) hccl hbI hcI hn ho j0 hj0) as (e' & he' & hcl).
      rewrite he in he'. injection he' as <-.
      exists e. split; [|split; [|exact hcl]].
      - move: he. rewrite eA nth_error_app1; [lia|]. exact.
      - move: hfe'. rewrite /mvp_fixedb. move/andP => [_].
        case: (mvp_occurrence _ _ _ _ _ _ (decl_type e)) => //. }
    have eos : mvp_orig_sort D kn target md (mvp_first_occ D kn (List.rev c.(cstr_args))) #|Ξ1| d =
      mvp_key_sort D kn target md k cmd d.(decl_sort) by rewrite /mvp_orig_sort ho hcm.
    rewrite eos /mvp_key_sort hkc -hs.
    have hbcI := nth_error_In _ _ hbc.
    have hnp1 : Sort.is_propositional bc.(ind_sort)@[k.1.2] = false.
    { move: hnp => /forallb_forall /(_ bc hbcI). by case: Sort.is_propositional. }
    have hws : wf_sort Σ bc.(ind_sort)@[k.1.2] by rewrite hs; exact (mvp_wf_sort_source _ _ _ hty).
    have ht := orig_occ_typed_g_t_ag_cv (pst:=pst) (gcc:=gcc) (hup:=hup) Σ0 kn target md cps wfΣ0 hud fkn ftg ne onI hblk hpa hidx hcps0
      ue hue k cmd hcm hcons (mvp_bcaps T k) mt hcapsA (cso:=mvp_cap_sort_okb_u) (cvx:=cvx) (hcvx:=hcvx)
      (mvp_base_in D (mvp_bkeys T) k)
      (fun b0 bc0 h => mvp_block_T_bixk_n2_body sb D kn target md ik keys univs T k cmd b0 bc0 hkb hcm h)
      cvl hcvl (eq_sym heb) wfΣt _ _ Ξ1 d Ξ2 ind bc Ξc Ξr hfx hcap hceq eA hty ho hbc hs hcixb hinst hl eΞ hw.
    rewrite -hs in ht.
    refine (orig_occ_resort (hup := mvp_up_sound_ext Σt hup)
      (hc := mvp_cso_sound_u _ (hup := mvp_up_sound_ext Σt hup)) Σt wfΣt mvp_cap_sort_okb_u _ _
      (mvp_bcaps T k) k.1.2 cmd bc _ hokt hbcI hnp1 _ _ ht).
    + unfold NestedMvpBetaChain.mvp_seqb. apply/orP. left. by apply/eqb_spec.
    + exact (copy_key_sort_wf_g_ag Σ0 md wfΣ0 ue hue k cmd (mvp_bcaps T k) hcapsA _ hws).
  - intros Ξ hl hw hinv hpre. have hc := mvp_mt_original_body _ _ hb.
    have [_ [_ hor]] := mvp_indexed_cvb_spec _ _ _ _ _ hix b hbI.
    destruct (ind_indices b) as [|d0 ids] eqn:hi0.
    + (* index-free body: [type_Ind] on the parameters *)
      have hi : ind_indices b = [] by exact hi0.
      destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hb))) as [cu' [_ oc']].
      have hl0 := ctx_inst_length (cf := config.default_checker_flags) (on_cindices oc'). rewrite hi /= in hl0.
      destruct (cstr_indices c); [|discriminate]. rewrite app_nil_r. constructor.
      rewrite -hl. apply (mvp_type_ind Ξ i _ hc); [| exact (mvp_body_sort_wf _ _ hb) |exact hw].
      transitivity (ind_indices b); [exact (mvp_original_body_indices _ _ hb)|exact hi].
    + destruct (le_lt_dec #|cstr_args c| (mvp_first_occ D kn (List.rev (cstr_args c)))) as [hle|hgt]; cycle 1.
      { (* G7a: indexed body with a genuine occurrence: the result indices
           are checked in the leading prefix *)
        have hri : mvp_res_inst_cvib cvl D kn md b c.
        { destruct hor as [h|h]; [discriminate|]. destruct (h c hcI) as [h'|h']; [lia|exact h']. }
        have [hlow hck] := andb_prop _ _ hri.
        constructor. rewrite (mvp_cindices_rename _ _ _ _ hb hj) -hl.
        apply (mvp_type_iind Ξ i _ _ hc); [exact (mvp_body_sort_wf _ _ hb)|exact hw|].
        change (ind_indices (nested_declaration_body _ _ _ _ _ _)) with
          (nested_body_indices (mvp_original_body D kn target md b)).
        rewrite (mvp_original_body_indices _ _ hb) (mvp_indices_inst _ _ hb)
          (params_tele_lift _ _ _ (mvp_indices_closed _ _ hb)).
        destruct hpre as [Ξr eΞ]. subst Ξ.
        have hg : #|List.rev (firstn (mvp_first_occ D kn (List.rev (cstr_args c))) (List.rev (cstr_args c)))| =
          mvp_first_occ D kn (List.rev (cstr_args c)).
        { rewrite List.length_rev List.length_firstn List.length_rev. lia. }
        have hlr : #|Ξr| = #|List.rev (cstr_args c)| - mvp_first_occ D kn (List.rev (cstr_args c)).
        { move: hl. rewrite length_app /nested_map_context /map_context length_map hg. lia. }
        have hu : forallb (wf_universes Σs) c.(cstr_indices).
        { refine (ctx_inst_forallb _ _ _ _ _ _ (on_cindices oc)). intros t T0 ht.
          exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σs) mvp_wf_source (unlift_TermTyp ht)))). }
        have ci := orig_res_inst_cv cvl hcvl wfΣt _ Ξr _ _ _ i b hb hg hlr hlow hck (mvp_lead_wf_src _ _ _ _ _ hb hj) hu hw.
        have e : #|Ξr ++ nested_map_context sw
            (List.rev (firstn (mvp_first_occ D kn (List.rev (cstr_args c))) (List.rev (cstr_args c))))| =
          #|List.rev (cstr_args c)| - mvp_first_occ D kn (List.rev (cstr_args c)) + mvp_first_occ D kn (List.rev (cstr_args c)).
        { rewrite length_app /nested_map_context /map_context length_map hg hlr. reflexivity. }
        rewrite e. exact (ctx_inst_impl _ _ _ _ _ ci (fun t T h => unlift_TermTyp h)). }
      (* indexed body, no genuine occurrence: swap the source conclusion *)
      rewrite List.length_rev in hl.
      have eΞ := hinv ltac:(rewrite List.length_rev; exact hle). rewrite List.rev_involutive in eΞ. subst Ξ.
      constructor.
      have ht := mvp_typing_swap _ _ _ (mvp_concl_typed _ _ _ _ hb hj).
      rewrite mvp_params_app in ht. unfold cstr_concl in ht. cbn [nested_map_names] in ht. rewrite map_app in ht.
      change (nested_map_inductive sw (mkInd kn i)) with (mkInd (sw kn) i) in ht. rewrite mvp_swap_kn in ht.
      rewrite List.length_rev (mvp_cindices_rename _ _ _ _ hb hj).
      have e := nested_binders_extended (mvp_params md) #|cstr_args c|. rewrite mvp_params_context mvp_params_len in e.
      have hpars : map rn (mvp_params_at #|md.(ind_params)| #|cstr_args c|) = mvp_params_at #|md.(ind_params)| #|cstr_args c|.
      { rewrite /mvp_params_at map_map. reflexivity. }
      rewrite e hpars in ht. exact ht.
  - exact mvp_params_wf_target.
  - exists []. rewrite List.firstn_nil. reflexivity.
  - intros p d hp. destruct p; discriminate.
Qed.


Lemma mvp_original_ncc_indices_cvl {wd : bool} (cvl : context -> Sort.t -> term -> term -> bool) (hcvl : mvp_cv_sound Σs cvl)
  (wfΣt : wf Σt.1) (hlate : mvp_late_okb_d mvp_dx (mvp_late_cv3 D kn md) D kn target md)
  (hlead : mvp_orig_lead_cvb cvl D kn target md) (hix : mvp_indexed_cvb cvl D kn target md)
  (hsorts : mvp_copy_sorts_okb D kn target md) (hccl : mvp_caps_closedb D kn target md = true)
  (hkx : forall k cmd, In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
     {ue : option LevelSet.t & mvp_ue_ok ue (global_ext_levels Σ) /\
       mvp_cap_tel_wb ue D mvp_wx (mvp_bcaps T k) = true /\
       mvp_copy_indices_wb mvp_wx cvx ue D k cmd = true} *
     [/\ In k (mvp_bkeys T), mvp_base D kn target md k = mvp_base_in D (mvp_bkeys T) k,
        mvp_key_caps D kn target md k = mvp_bcaps T k,
        mvp_cap_sorts_okb_t mvp_cap_sort_okb_u (mvp_bcaps T k) k.1.2 cmd &
        forallb (fun bc => negb (Sort.is_propositional bc.(ind_sort)@[k.1.2])) cmd.(ind_bodies)])
  (hcaps : mvp_caps_okb D kn target md) (hdeps : mvp_deps_gokb wd D kn target md)
  i b j c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
    (md.(ind_params) ,,, List.rev (nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2))
    (skipn #|md.(ind_params)| (nested_constructor_result (mvp_original_constructor D kn target md c).2))
    (List.rev (lift_context #|nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2| 0
      b.(ind_indices))).
Proof.
  intros hb hj.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hb))) as [cu [_ oc]].
  have hci := on_cindices oc.
  have eres : skipn #|md.(ind_params)| (nested_constructor_result (mvp_original_constructor D kn target md c).2) =
    map rn c.(cstr_indices).
  { cbn [snd mvp_original_constructor]. rewrite mvp_fields_result.
    rewrite skipn_all_app_eq; [by rewrite mvp_params_at_length|]. exact (mvp_cindices_rename _ _ _ _ hb hj). }
  rewrite eres.
  have [_ [_ hor]] := mvp_indexed_cvb_spec _ _ _ _ _ hix b (nth_error_In _ _ hb).
  destruct (ind_indices b) as [|d0 ids] eqn:hi.
  - cbn. cbn in hci. have hl := ctx_inst_length (cf := config.default_checker_flags) hci. cbn in hl.
    destruct (cstr_indices c); [apply ctx_inst_nil|discriminate].
  - rewrite -hi. rewrite -hi in hci.
    destruct (le_lt_dec #|cstr_args c| (mvp_first_occ D kn (List.rev (cstr_args c)))) as [hle|hgt]; cycle 1.
    { (* G7a: genuine occurrence in an indexed body *)
      have hri : mvp_res_inst_cvib cvl D kn md b c.
      { destruct hor as [h|h]; [discriminate|]. destruct (h c (nth_error_In _ _ hj)) as [h'|h']; [lia|exact h']. }
      have [hlow hck] := andb_prop _ _ hri.
      have hnct := mvp_original_ncc_typed_cvl cvl hcvl wfΣt hlate hlead hix hsorts hccl hkx hcaps hdeps i b j c hb hj.
      have hwF := copy_nct_wf _ _ _ _ hnct ltac:(rewrite mvp_params_context; exact mvp_params_wf_target).
      rewrite mvp_params_context in hwF.
      destruct (mvp_original_fields_prefix _ _ _ _ hb hj ltac:(lia)) as [Ξr [eF hlr]].
      rewrite mvp_original_fields_length. rewrite eF in hwF |- *.
      have hg : #|List.rev (firstn (mvp_first_occ D kn (List.rev (cstr_args c))) (List.rev (cstr_args c)))| =
        mvp_first_occ D kn (List.rev (cstr_args c)).
      { rewrite List.length_rev List.length_firstn List.length_rev. lia. }
      rewrite -(List.length_rev (cstr_args c)) in hlr.
      have hu : forallb (wf_universes Σs) c.(cstr_indices).
      { refine (ctx_inst_forallb _ _ _ _ _ _ hci). intros t T0 ht.
        exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σs) mvp_wf_source (unlift_TermTyp ht)))). }
      have ci := orig_res_inst_cv cvl hcvl wfΣt _ Ξr _ _ _ i b hb hg hlr hlow hck (mvp_lead_wf_src _ _ _ _ _ hb hj) hu hwF.
      have e : #|List.rev (cstr_args c)| - mvp_first_occ D kn (List.rev (cstr_args c)) +
        mvp_first_occ D kn (List.rev (cstr_args c)) = #|cstr_args c| by rewrite List.length_rev; lia.
      rewrite e in ci. exact ci. }
    have ef := mvp_original_fields_swap _ _ _ _ hb hj hle.
    have elen : #|nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2| = #|cstr_args c|.
    { rewrite -List.length_rev ef /nested_map_context. apply map_context_length. }
    rewrite ef elen.
    rewrite -(mvp_indices_fixed _ _ hb) -rn_lift_context -map_rev.
    change (map (map_decl rn) ?Γ) with (map_context rn Γ). rewrite -/(nested_map_context sw _).
    rewrite -mvp_params_app.
    refine (rename_ctx_inst sw (fun Γ t T => lift_typing typing Σs Γ (TermTyp t T))
      (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T)) _ _ _ _ _ hci).
    intros t T0 h. exact (mvp_lift_typing_swap _ _ h).
Qed.


(** The run 134 forms: the instances at [mvp_late_cve] under
    [mvp_orig_orderb3] and [mvp_indexed_capb]. *)
Definition mvp_original_ncc_typed_cv {wd : bool} (hidxc : mvp_indexed_capb D kn target md) (wfΣt : wf Σt.1)
  (hord : mvp_orig_orderb3 D kn target md) :=
  @mvp_original_ncc_typed_cvl wd _ mvp_late_cv_sound wfΣt (proj1 (andb_prop _ _ hord))
    (mvp_orig_lead_dvb_late _ _ _ (mvp_gate_cv_late_e _ D kn md) _ _ _ _ (proj2 (andb_prop _ _ hord)))
    (mvp_indexed_capb_late _ _ _ _ hidxc).

Definition mvp_original_ncc_indices_cv {wd : bool} (hidxc : mvp_indexed_capb D kn target md) (wfΣt : wf Σt.1)
  (hord : mvp_orig_orderb3 D kn target md) :=
  @mvp_original_ncc_indices_cvl wd _ mvp_late_cv_sound wfΣt (proj1 (andb_prop _ _ hord))
    (mvp_orig_lead_dvb_late _ _ _ (mvp_gate_cv_late_e _ D kn md) _ _ _ _ (proj2 (andb_prop _ _ hord)))
    (mvp_indexed_capb_late _ _ _ _ hidxc).

End OrigCv.
