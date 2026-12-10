(** * Run 134 (T1, D133-1 (c), layer 2c): the copies of a born block, for
    any share whose block is built from the OLD originals

    The copies part of [mvp_born_final_bodies_of_u2]
    (NestedMvpBornBodiesFinalU2.v) with the share [b] a parameter instead of
    [mvp_bshare_bixk_n3]: [b] has the copies [mvp_copies_T_bixk_n2] of its
    own keys and table, a declared block [bsh_mt b] equal to the block of
    the old originals over those copies, and [#|msh_origs| = o].  The key
    consistency is read from [mvp_born_consb_t D md [] T] (every key of the
    table checked for its instance) instead of the old keys.  Instance:
    the G2 share with its declared block replaced by [mvp_bix_mt_old]
    (NestedMvpBornArIx.v); the copies then transfer to the G2 block by
    [ar_body_check].  Additive; the proofs are those of the old files. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICWeakeningTyp PCUICPositivityDefault.
From MetaRocq.SetModel Require Import NestedMvpIContainer.
Import MetaRocq.SetModel.Nested.NestedMvpIContainer.NestedMvpIContainerNpr.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualChecking NestedStagedTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornNu
  NestedMvpArgSOpenD15 NestedMvpBornBeta2 NestedMvpBornGxS NestedMvpBornL11
  NestedMvpBornFinal NestedMvpBornArity NestedMvpBornLevels
  NestedMvpBodyCheck NestedMvpBornCtorN2 NestedMvpBornFinalStep
  NestedMvpCapT NestedMvpBornOrigBx NestedMvpBornCtorAsm NestedMvpBornBodiesFinal NestedMvpBornFieldCkC NestedMvpBornCtorN15
  NestedMvpBornLp NestedMvpBornN2Bridge NestedMvpBornLeadGx2 NestedMvpBornLx NestedMvpBornOld NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpLateG NestedMvpBornCtor NestedMvpBornBodyFinalU2.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornKey MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornArityN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornArityFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornValidN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornBodyFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornTyckAll MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN15.NestedMvpUeMono MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpEnvLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN2Bridge.NestedMvpFixLeq MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.NestedMvpFixN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.NestedMvpBornLeadN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodyFinalU2.NestedMvpFixLeq2.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpBornBodiesFinal NestedMvpBornBodiesFinalU2 NestedMvpBornBodyFinalU2 NestedMvpBornFinal NestedMvpBornLevels.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornValidN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornArityFinal.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICWfUniverses PCUICWeakeningTyp PCUICPositivityDefault PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import NestedMvpBodyCheck NestedMvpBornN2Bridge NestedMvpBornBodyFinalU2 NestedMvpBornFinal.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN2Bridge.NestedMvpFixLeq MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodyFinalU2.NestedMvpFixLeq2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornArityN2.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN2Bridge.NestedMvpBodySortsN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodyFinalU2.NestedMvpBodySortsU2.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section CopiesG.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}
  {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Local Abbreviation D := Σ0.(declarations).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared).
Let T := b.(bsh_T).
Let ik := b.(bsh_sh).(msh_ik).
Let keys := b.(bsh_sh).(msh_keys).
Let cps := mvp_copies_T_bixk_n2 sb D target md ik keys T.
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let o := #|mvp_originals D kn target md|.
Let Σt := arities_env Σ target mt.
Context (ecps : b.(bsh_cps) = cps) (emt : b.(bsh_mt) = mt) (eo : #|msh_origs (bsh_sh b)| = o)
  (hcs0 : mvp_born_consb_t D md [] T).
Context {hpxs : mvp_px_sound hxf}.
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (acc : accepts_production_positivity pc).
Let wfΣ0 : wf Σ0 := wf_production_transfer acc Σ0 wfp.
Context (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn D) (ftg : fresh_global target D)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_asmb orc hxf md)
  (hue : mvp_ue_ok (Some (Lf T)) (global_ext_levels Σ))
  (hok : mvp_born_okb_final sb D kn target md Lf b).

Lemma mvp_bixk_g_nodup : NoDup (mvp_bkeys T).
Proof. have [[h _ _ _ _] _] := mvp_born_okb_final_inv sb D kn target md Lf b hok. exact (mvp_bixk_nodup_n2 _ _ _ _ _ h). Qed.

Lemma mvp_bixk_g_key_consistent k cmd : In k (mvp_bkeys T) -> mvp_container D k = Some cmd ->
  consistent_instance_ext Σ cmd.(ind_universes) k.1.2.
Proof.
  intros hk hcm.
  exact (mvp_born_consb_t_consistent Σ0 kn md wfΣ0 hud fkn onI [] T k cmd hcs0 hk (fun h => h) hcm).
Qed.

Lemma mvp_born_g_arities_check : Alli (nested_arity_check Σ target mt o (mvp_params md)) 0
  (mvp_originals D kn target md ++ cps).
Proof.
  have hnd := mvp_bixk_g_nodup.
  apply forall_nth_error_Alli. intros r view hr. cbn [Nat.add].
  destruct (lt_dec r o) as [lt|ge].
  - rw nth_error_app_lt // in hr. rw /mvp_originals nth_error_map in hr.
    destruct (nth_error md.(ind_bodies) r) as [bo|] eqn:hb; [|discriminate]. injection hr as <-.
    exact (mvp_original_arity_check Σ0 kn target md wfp acc fkn onI hpa hidx r bo hb).
  - rw nth_error_app_ge in hr; [lia|].
    destruct (mvp_copies_T_bixk_n2_in_inv sb D kn target md ik keys T _ _ hnd hr) as (k & cmd & b0 & bc & [hin hc hb er ev]).
    subst view.
    have -> : r = #|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0).
    { rw -er. move: ge. rw /o mvp_originals_length. lia. }
    exact (mvp_born_final_arity_check Σ0 kn target md wfΣ0 onI hpa sb Lf b hue hok ik keys wfp mt o _ k cmd hin hc
      (mvp_bixk_g_key_consistent k cmd hin hc) b0 bc hb).
Qed.

Lemma mvp_born_g_target_arities_wf : wf (positivity_criterion := pcuic_positivity_criterion) (arities_env Σ target mt).1.
Proof.
  have h := mvp_born_g_arities_check. have ht := mvp_params_typed_ext Σ0 kn md onI hpa.
  rw /Σ /mt /o in h ht |- *. move: wfp ftg hud h ht. clear.
  destruct Σ0 as [u r rt]. cbn. intros wfΣ0' ftg' hud' h ht.
  exact (nested_arities_env_wf_of_arities u rt r target md.(ind_universes) (mvp_params md) _ _ wfΣ0' ftg' hud' ht h).
Qed.

Lemma mvp_born_g_target_arities_wf_pc : wf Σt.1.
Proof. exact (wf_production_transfer acc _ mvp_born_g_target_arities_wf). Qed.

Theorem mvp_born_g_copies_valid :
  All (fun bv => All (fun c => nested_constructor_valid kn target mt o (nested_binders_context (mvp_params md)) c.2)
    bv.(nbv_constructors)) cps.
Proof.
  have [_ [hv _ _]] := mvp_born_okb_final_inv sb D kn target md Lf b hok.
  move: hv. rw /mvp_copies_validb_bsh => /andP [_ hc].
  move: hc. rw emt ecps eo. intros hc.
  apply All_of_In. intros bv hbv. apply All_of_In. intros c hc'.
  apply nested_constructor_validb_spec. rw mvp_params_context_length.
  move: hc => /forallb_forall /(_ bv hbv) /forallb_forall /(_ c hc'). exact.
Qed.

Theorem mvp_born_g_copy_body_check k cmd b0 bc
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
  have hr : nth_error (mvp_originals D kn target md ++ cps) r = Some view.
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
  have hpv := All_nth_error _ _ _ _ _ (mvp_born_parameters_n2 sb D kn target md ik keys T) hr.
  have hvv := All_nth_error _ _ _ _ _ mvp_born_g_copies_valid
    (mvp_copies_T_bixk_n2_nth sb D target md ik keys T k cmd b0 bc hk hcm hb).
  exact (mvp_copy_body_check_u2_of (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := gcc)) sb D target md ik keys T Σ0 univs kn univs (mvp_params md)
    (mvp_originals D kn target md) cps r D k.1.1 cmd k (mvp_bcaps T k) bc _ _ hr (fst har) hvv hpv hct
    (mvp_up_sound_ext Σ hup) wk hcons hro hbI hnp hs0 hfx (snd har) hix).
Qed.

Section CopiesU.
Context (hcps0b : mvp_born_cps0b md cps)
  (hicb : mvp_born_keys_icontb D b) (hkeys : mvp_born_keys_chkb2 sb D target md b)
  (htyall : mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md T) b).

Let hcps0 := mvp_born_cps0b_spec md cps hcps0b.
Let wfΣt := mvp_born_g_target_arities_wf_pc.
Local Abbreviation lic10 := (mvp_lic_p (mvp_copy_cvy10 D) D).
Local Abbreviation lsc10 := (mvp_lsc_p (mvp_copy_cvy10 D) D).

Lemma mvp_born_g_copy_ctor k cmd b0 bc j c (hk : In k (mvp_bkeys T)) (hcm : mvp_container D k = Some cmd)
  (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c) :
  let c' := mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) c in
  nested_constructor_typed Σt target (abstract_ind_instance mt) o
    (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_cap_sort_u (mvp_bcaps T k) k.1.2 cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md)) c'.2 ×
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,,
       List.rev (nested_constructor_fields target (abstract_ind_instance mt) o c'.2))
     (skipn #|mvp_params md| (nested_constructor_result c'.2))
     (List.rev (lift_context #|nested_constructor_fields target (abstract_ind_instance mt) o c'.2| 0
       (nested_body_indices (mvp_copy_body_bixk_n2 sb D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc)))).
Proof.
  cbv zeta.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  have hkc := proj1 (forallb_forall _ _) hkeys k hk. rw hcm in hkc.
  move: hkc => /andP [/andP [/andP [/Nat.eqb_eq hnp hord0] hbase0] hctors].
  have hic : mvp_icontainer (mvp_npr_full cmd) by (have := proj1 (forallb_forall _ _) hicb k hk; rw hcm).
  have hico : mvp_ico cmd k := conj hic hnp.
  have hcons := mvp_bixk_g_key_consistent k cmd hk hcm.
  have [_ _ hrok hs2k _] := mvp_born_okb_final_key sb D kn target md Lf b k cmd hok hk hcm.
  have [[_ _ hctorsb _ _] _] := mvp_born_okb_final_inv sb D kn target md Lf b hok.
  destruct (mvp_born_okb_final_entry sb D kn target md Lf b (k, mvp_bcaps T k) cmd hok (mvp_bcaps_in T k hk) hcm)
    as [ua [hua [[_ hargs hrec hrs] [hlx hix hbk]]]].
  cbn [fst snd] in hargs, hrec, hrs, hlx, hix, hbk. rw emt in hargs hbk.
  have hueA : mvp_ue_ok ua (global_ext_levels Σ) by destruct hua as [->| ->]; [exact I|exact hue].
  have hro : mvp_order_gb lsc10 ua D target k.1.1 k cmd.
  { destruct hua as [->| ->].
    - move: hrok hord0. cbv zeta. case: mvp_container_capb_atl_n3 => /= h1 h2; [exact h1|exact h2].
    - move: hrok. cbv zeta. apply mvp_order_gb_shape. by case: mvp_container_capb_atl_n3. }
  have hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args).
  { intros bc1 c1 hb1 hc1.
    move: (proj1 hico). rw /mvp_icontainer => /andP [_ /forallb_forall /(_ bc1 hb1)] /andP [_ /forallb_forall /(_ c1 hc1) h].
    exact h. }
  move: (hctors) => /forallb_forall /(_ bc hbI) /forallb_forall /(_ c hcI).
  rw /mvp_born_ctor_chkb2. cbv zeta.
  move=> /andP [/andP [/andP [/andP [hpi hld] hn2] hlr] _].
  have hlg := mvp_born_leadb_at_n2 lic10 lsc10 target k.1.1 cmd k _ _ _ _ bc c
    (proj1 (mvp_born_ctorsb_n3x2_at sb lic10 lsc10 D target md (mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 D)) (mvp_lsc_le_p _ _)
      keys T k cmd bc c hctorsb hk hcm hbI hcI)) hld.
  set (vc := mvp_born_tyck_vc D md b k).
  have hvc : forall u v, nested_field_target target u o (vc v) = nested_field_target target u o v.
  { intros u v. rw /vc /mvp_born_tyck_vc. case: existsb.
    - exact (mvp_view_c_sh_target Σ0 kn target md _ _ T u v).
    - exact (mvp_view_ccK_target _ _ _ _ _ u v). }
  have hF : forall F, mvp_fields (mvp_copy_field_bixk_n2 sb D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args))) 0
       (mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (mvp_bcaps T k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) F =
     mvp_fields (mvp_copy_field_gbft target md mvp_cap_sort_okb_u (mvp_red_sw_b2 D target sb) (mvp_bcaps T k)
       (mvp_base_in D (mvp_bkeys T) k) vc (mvp_born_fb_n3 sb D target md T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args)))
       k.1.1 cmd k) 0
       (mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (mvp_bcaps T k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) F.
  { intros F. rw /vc /mvp_born_tyck_vc. destruct (existsb _ (msh_keys (bsh_sh b))) eqn:he.
    - move: hbase0. rw he /= => /Nat.eqb_eq hbase.
      exact (mvp_fields_bixk_n2_gbft_old_l sb D target md ik keys T _ _ _ _ _ _ _ _ F he hbase hpi).
    - exact (mvp_fields_bixk_n2_gbft_l sb D target md ik keys T _ _ _ _ _ _ _ _ F he hpi). }
  have hL : LevelSet.Subset (mvp_tab_levels_e D md md T) (global_ext_levels Σt).
  { exact (mvp_tab_levels_e_ue_ok Σ0 kn kn md md wfΣ0 hud fkn onI hud fkn onI T _ Σt.1 eq_refl). }
  have hty := mvp_born_tyck_allb_at sb D target md _ b k cmd bc c htyall hk hcm hbI hcI.
  cbv zeta in hty. rw emt eo in hty.
  pose proof (born_ctor_typed_n15_x (pst := pst) (gcc := gcc) sb Σ0 kn target md ik keys T
    (hup := hup) (hpxs := hpxs) (cvx := mvp_copy_cv10 D) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0)
    (lic := lic10) (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 D))
    (lsc := lsc10) (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0)) (hlsc_of := mvp_lsc_le_p _ _)
    wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 wfΣt
    (cv := mvp_copy_dv10 Σt.1.(declarations)) (mvp_copy_dv10_sound (pst := pst) (gcc := gcc) (hup := hup) Σt.1 wfΣt Σt.2)
    ua hueA k cmd hico hcm hcons ua (or_intror eq_refl) hargs hk vc hvc hrs hro
    (mvp_lead_xb_inv D _ (mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 D)) _ _ hlx)
    (mvp_copy_indices_xb_or D _ ua k cmd hix) hs2k hassum hrec hbk b0 bc j c hb hj hF hlg hn2
    (fun Ξ1 d Ξ2 v eA hfb => mvp_born_tyck_c_spec Σ0 kn target md cps k cmd _ _ _ _ _ _ _ _ _ hL _ _ hty Ξ1 d Ξ2 v eA hfb)) as hct.
  split; [exact hct|].
  exact (born_ctor_idx_n15_l (pst := pst) (gcc := gcc) sb Σ0 kn target md ik keys T
    (hup := hup) (hpxs := hpxs) (cvx := mvp_copy_cv10 D) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0)
    (lic := lic10) (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (lsc := lsc10)
    wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 wfΣt
    ua hueA k cmd hico hcm hcons ua (or_intror eq_refl) hargs vc hvc
    (mvp_copy_indices_xb_or D _ ua k cmd hix) hassum b0 bc j c hb hj hF hlr hct).
Qed.

Lemma mvp_born_g_copy_body k cmd b0 bc (hk : In k (mvp_bkeys T)) (hcm : mvp_container D k = Some cmd)
  (hb : nth_error cmd.(ind_bodies) b0 = Some bc) :
  nested_body_check Σ kn target mt o (mvp_params md) (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_copy_body_bixk_n2 sb D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc).
Proof.
  have hkc := proj1 (forallb_forall _ _) hkeys k hk. rw hcm in hkc.
  move: hkc => /andP [/andP [/andP [/Nat.eqb_eq hnp hord0] _] hctors].
  have hic : mvp_icontainer (mvp_npr_full cmd) by (have := proj1 (forallb_forall _ _) hicb k hk; rw hcm).
  have hico : mvp_ico cmd k := conj hic hnp.
  have hcons := mvp_bixk_g_key_consistent k cmd hk hcm.
  have [_ _ hrok _ _] := mvp_born_okb_final_key sb D kn target md Lf b k cmd hok hk hcm.
  destruct (mvp_born_okb_final_entry sb D kn target md Lf b (k, mvp_bcaps T k) cmd hok (mvp_bcaps_in T k hk) hcm)
    as [ua [hua _]].
  have hro : mvp_order_gb lsc10 ua D target k.1.1 k cmd.
  { destruct hua as [->| ->].
    - move: hrok hord0. cbv zeta. case: mvp_container_capb_atl_n3 => /= h1 h2; [exact h1|exact h2].
    - move: hrok. cbv zeta. apply mvp_order_gb_shape. by case: mvp_container_capb_atl_n3. }
  have hcc := mvp_born_g_copy_ctor k cmd b0 bc _ _ hk hcm hb.
  apply (mvp_born_g_copy_body_check k cmd b0 bc hk hcm hico hcons hb (mvp_copy_pi_prop_of_order_gb _ _ _ _ _ _ _ hro)).
  - intros c hc i d hd.
    move: (hctors) => /forallb_forall /(_ bc (nth_error_In _ _ hb)) /forallb_forall /(_ c hc).
    rw /mvp_born_ctor_chkb2. cbv zeta. move=> /andP [_ hfl].
    have h := alli_nth_spec _ _ _ _ _ hfl hd. rw Nat.add_0_l in h. exact h.
  - apply forall_nth_error_All. intros j c' hj. cbn in hj. rw nth_error_map in hj.
    destruct (nth_error bc.(ind_ctors) j) as [c|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (fst (hcc j c hc)).
  - apply forall_nth_error_All. intros j c' hj. cbn in hj. rw nth_error_map in hj.
    destruct (nth_error bc.(ind_ctors) j) as [c|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (snd (hcc j c hc)).
Qed.

(** Every copy of the block passes [nested_body_check] (over the block of
    the old originals). *)
Theorem mvp_born_g_copies_bodies : Alli (nested_body_check Σ kn target mt o (mvp_params md)) o cps.
Proof.
  have hnd := mvp_bixk_g_nodup.
  apply forall_nth_error_Alli. intros r view hr.
  destruct (mvp_copies_T_bixk_n2_in_inv sb D kn target md ik keys T _ _ hnd hr) as (k & cmd & b0 & bc & [hin hc hb er ev]).
  subst view.
  have -> : o + r = #|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0).
  { rw -er /o mvp_originals_length. lia. }
  exact (mvp_born_g_copy_body k cmd b0 bc hin hc hb).
Qed.
End CopiesU.

End CopiesG.
