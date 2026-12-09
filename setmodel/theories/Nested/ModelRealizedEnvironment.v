(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.Utils.utils.
Require MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICPositivityDefault.
Require MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.SetModel.Core.SetTheory.
Require MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Nested.SupportedNestedSpec.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.ModelNestedBlockRealization.
Require MetaRocq.SetModel.Nested.ModelNestedSupportedCorr MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpCtorTyping.
Require MetaRocq.PCUIC.PCUICCumulativitySpec MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.SafeChecker.GuardChecker.PCUICFixShape MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuard.
Require MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect MetaRocq.SetModel.Nested.NestedMvpNorm.

Module ModelNestedMvpParsFit.
(** * [pars_fit] for the copy selection (route (b), step (b5))

    A container occurrence accepted by [mvp_args_okb] instantiates every
    container parameter by a direct occurrence [tInd target j ui pars] of
    the compiled target, at its own parameters, and the container parameter
    has type [tSort (ind_sort body_j)].  In the target's parameter
    environment the argument denotes the target family [j] at the target
    parameters, which is small at that sort ([block_family_small_selected]).
    Hence the container parameters fit as soon as the target parameters
    do. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv.
Import MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.ModelNestedSupportedCorr MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpCtorTyping.
Set Default Goal Selector "!".

(** The checked container arguments of [mvp_args_okb] (stated against the
    source block) are direct occurrences of the compiled target at its own
    parameters (stated against the compiled block). *)
Lemma mvp_direct_arg_ok_compiled {ft : mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf} Σ kn target md ui a p : kn <> target ->
  mvp_direct_arg_ok target md ui a p -> p.(decl_body) = None ->
  exists j body, a = tInd (mkInd target j) (Instance.of_level_instance (abstract_instance (mvp_compile Σ kn target md).(ind_universes)))
      (mvp_params_at (mvp_compile Σ kn target md).(ind_npars) 0) /\
    nth_error (mvp_compile Σ kn target md).(ind_bodies) j = Some body /\
    p.(decl_type)@[ui] = tSort body.(ind_sort) /\ p.(decl_body) = None.
Proof.
  intros ne (j & b & -> & hb & ht & _) hp.
  eexists j, _. split; [|split; [exact (mvp_compile_original_body Σ kn target md j b hb)|split; [exact ht|exact hp]]].
  cbn. rw /mvp_params List.length_rev length_map. reflexivity.
Qed.

(** G7b-1: the same for a direct argument at closed index arguments. *)
Lemma mvp_idirect_arg_compiled {ft : mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf} Σ kn target md ui a p : kn <> target ->
  mvp_idirect_arg_mb None Σ target md 0 ui a p = true -> p.(decl_body) = None ->
  exists j body idx, a = tInd (mkInd target j) (Instance.of_level_instance (abstract_instance (mvp_compile Σ kn target md).(ind_universes)))
      (mvp_params_at (mvp_compile Σ kn target md).(ind_npars) 0 ++ idx) /\
    nth_error (mvp_compile Σ kn target md).(ind_bodies) j = Some body /\
    subst_instance ui p.(decl_type) = tSort body.(ind_sort) /\ p.(decl_body) = None.
Proof.
  intros ne h hp. destruct (mvp_idirect_arg_mb_inv _ _ _ _ _ _ _ _ h) as (j & b & idx & -> & hb & ht & _).
  eexists j, _, idx. split; [|split; [exact (mvp_compile_original_body Σ kn target md j b hb)|split; [exact ht|exact hp]]].
  cbn. rw /mvp_params List.length_rev length_map. reflexivity.
Qed.

Module ModelNestedMvpParsFit (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedSupportedCorr.ModelNestedSupportedCorr Z C.
Import L.

Lemma interp_sort_relevant_lvl v (s : sort) :
  Sort.is_propositional s = false -> interp_sort v s = 𝕍 (lvl v s).
Proof. destruct s; cbn; try discriminate; reflexivity. Qed.

(** The compiled target has the source's parameter telescope, so the
    target parameters fit exactly when the source parameters do. *)
Lemma mvp_compile_pars_fit {ft : mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf} g D kn target md w Bs :
  forallb is_assumption md.(ind_params) -> md.(ind_npars) = #|md.(ind_params)| ->
  pars_fit g md w Bs -> pars_fit g (mvp_compile D kn target md) w Bs.
Proof.
  intros hpa hn. unfold pars_fit, ptel. cbn [mvp_compile nested_declaration_block ind_npars ind_params].
  rw (mvp_params_context md hpa) /mvp_params List.length_rev length_map -hn. exact (fun h => h).
Qed.

Section ParsFit.
Context {ft : mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf} {cf : checker_flags} (Σ : global_env) (wellformed : wf Σ) (modeled : env_model Σ)
  kt mt psel (ishape : iblock_shape mt psel) (declared : declared_minductive Σ kt mt)
  φ u (instance : consistent_instance_ext (Σ,φ) mt.(ind_universes) u)
  v (valid : satisfies v (global_ext_constraints (Σ,φ))).
Let g := genv_of Σ.(declarations).
Let shape := iblock_shape_block_shape_none kt mt psel ishape.
Let w := subst_instance_valuation u v.

(** A direct occurrence of target body [j] at its parameters. *)
Definition mvp_target_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
  exists j body, a = tInd (mkInd kt j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) 0) /\
    nth_error mt.(ind_bodies) j = Some body /\ p.(decl_type)@[ui] = tSort body.(ind_sort) /\ p.(decl_body) = None.

Lemma mvp_target_arg_small Bs j body : #|Bs| = mt.(ind_npars) -> pars_fit g mt w Bs ->
  nth_error mt.(ind_bodies) j = Some body ->
  interp g w (penv g w mt Bs) (tInd (mkInd kt j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) 0))
    ∈ interp_sort w body.(ind_sort).
Proof.
  intros hl fit found.
  destruct (bs_bodies _ _ _ shape j body found) as [nonprop _].
  rw (interp_sort_relevant_lvl w _ nonprop).
  have small := block_family_small_any Σ modeled kt mt (fun _ => false) shape declared φ u instance v valid
    wellformed Bs j body found fit.
  refine (transpS (fun X => X ∈ _) _ small). cbn. unfold block_original.
  refine (trans (sym (abstract_ind_stable g _ mt.(ind_universes) u v Bs (genv_of_ok _) (consistent_instance_length instance))) _).
  refine (transpS (fun l => g_ind g _ _ w Bs ≡ g_ind g _ _ w l) (sym _) (eqS_refl _)).
  apply (block_args_interp Σ kt mt (fun _ => false) shape u v (penv g w mt Bs) Bs 0 hl). intros i. reflexivity.
Qed.

Lemma mvp_target_args_tsat ui (cu : closedu_instance 0 ui) Bs args ps γ : #|Bs| = mt.(ind_npars) -> pars_fit g mt w Bs ->
  Forall2 (mvp_target_arg ui) args ps -> tsat g (subst_instance_valuation ui v) ps γ (map (interp g w (penv g w mt Bs)) args).
Proof.
  intros hl fit h. induction h as [|a p args ps (j & body & -> & found & hty & hb) _ IH] in γ |- *; [exact ttS|].
  cbn. rw hb. split; [|exact (IH _)].
  refine (transpS (fun X => _ ∈ X) (interp_closedu_instance g ui u v γ _ (genv_of_ok _) cu) _).
  rw hty. exact (mvp_target_arg_small Bs j body hl fit found).
Qed.

Theorem mvp_container_pars_fit ui (cu : closedu_instance 0 ui) cmd args Bs :
  #|cmd.(ind_params)| = cmd.(ind_npars) ->
  Forall2 (mvp_target_arg ui) args (List.rev cmd.(ind_params)) ->
  #|Bs| = mt.(ind_npars) -> pars_fit g mt w Bs ->
  pars_fit g cmd (subst_instance_valuation ui v) (map (interp g w (penv g w mt Bs)) args).
Proof.
  intros hn hargs hl fit. have hlen := Forall2_length hargs. rw List.length_rev in hlen.
  split.
  - rw length_map hlen hn Nat.leb_refl. exact ttS.
  - rw firstn_all2; [rw length_map; lia|]. exact (mvp_target_args_tsat ui cu Bs args _ junk hl fit hargs).
Qed.
End ParsFit.

(** The copy-selection corollary [mvp_copy_pars_fit] is stated (and,
    since G6, covers closed key arguments) for realized environment models
    in [ModelGenericBlockRealization.GR]. *)
End ModelNestedMvpParsFit.
End ModelNestedMvpParsFit.

(* ---- run 212: host file ModelRealizedEnvironment.v ---- *)
(** A semantic environment for source declarations need not be the old
    recursive [genv_of]. Keep its complete obligations explicit, and derive
    typing/conversion soundness for a mutual-first realization. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelFixOk NestedFiniteTarget NestedFiniteTargetReading ModelNestedPolynomialRealization.
Import MetaRocq.SetModel.Nested.ModelNestedPolynomialRealization.ModelNestedFinitePair ModelRealizedEnvironment.ModelNestedMvpParsFit.
Module ModelRealizedEnvironment (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedMvpParsFit.ModelNestedMvpParsFit Z C.
Import L.
Set Default Goal Selector "!".
Theorem emitted_realized_environment {cf : checker_flags} univs retro rest target labels outputs families
 (wellformed : wf (mk_global_env univs rest retro))
 (modeled : env_model (mk_global_env univs rest retro))
 (fresh : fresh_global target rest) (legal : on_udecl univs Monomorphic_ctx)
 (read : read_finite_emissions target labels outputs = Some families) :
 let extended := mk_global_env univs ((target,InductiveDecl (finite_target target families))::rest) retro in
 wf extended × realized_env_model extended (genv_of extended.(declarations)).
Proof.
 cbn zeta. destruct (read_finite_emissions_model univs retro rest target labels outputs families
  wellformed modeled fresh legal read) as [checked model].
 split; [exact checked|exact (ordinary_realized_environment _ model)].
Qed.
Theorem emitted_target_consistency {cf : checker_flags} univs retro rest target labels outputs families
 (wellformed : wf (mk_global_env univs rest retro))
 (modeled : env_model (mk_global_env univs rest retro))
 (fresh : fresh_global target rest) (legal : on_udecl univs Monomorphic_ctx)
 (read : read_finite_emissions target labels outputs = Some families)
 φ (legal_type : on_udecl univs φ) na s t :
 let extended := mk_global_env univs ((target,InductiveDecl (finite_target target families))::rest) retro in
 Sort.is_propositional s = true ->
 (extended,φ) ⨾ [] ⊢ t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
Proof.
 cbn zeta. intros propositional typed.
 destruct (emitted_realized_environment univs retro rest target labels outputs families
  wellformed modeled fresh legal read) as [checked model].
 refine (realized_consistency
  (mk_global_env univs ((target,InductiveDecl (finite_target target families))::rest) retro,φ)
  _ model na s t _ propositional typed).
 split; [exact checked|exact (MRSquash.box legal_type)].
Qed.
End ModelRealizedEnvironment.

Module ModelNestedNorm.
(** * Reduction certificates in a realized model (item 3, option N-B)

    A reduct computed by a certificate of [NestedMvpNorm] has the same
    denotation as the term it comes from, in every realized model of the
    environment and under every valuation satisfying the context; the term
    denotes an element of its type.  This is the semantic layer of the
    normalizing gate arm: it is obtained from the typed conversion
    [mvp_nred_sound] and the soundness of typed conversion in a realized
    model ([realized_sound_in]); no hypothesis is added to the ones the
    environment step already has (a well-formed environment and its model). *)
Import Stdlib.ssr.ssreflect Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICCumulativitySpec.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SafeChecker.GuardChecker.PCUICFixShape MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuard.
Import MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect.
Import MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Nested.NestedMvpNorm.
Module ModelNestedNorm (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelRealizedEnvironment.ModelRealizedEnvironment Z C.
Import L.
Set Default Goal Selector "!".

Theorem mvp_nred_model {cf : checker_flags} (Σ : global_env) (g : genv) φ c Γ t t' Ty :
  realized_env_model Σ g -> wf Σ ->
  (Σ, φ) ;;; Γ |- t : Ty -> mvp_nred (lookup_env Σ) c t = Some t' ->
  Pcm (Σ, φ) g Γ t t' Ty.
Proof.
  intros modeled wfΣ ht hr.
  destruct (realized_sound_in Σ g φ Σ modeled wfΣ eq_refl) as [_ conversion].
  apply conversion.
  exact (mvp_nred_sound (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := structural_guard_checker_correct))
           (gcc := structural_guard_checker_correct) (lookup_env Σ) (Σ, φ) wfΣ (fun k d e => e) c Γ t t' Ty ht hr).
Qed.

(** The two readings separately: equal denotations, and membership of the
    redex in its type. *)
Corollary mvp_nred_interp {cf : checker_flags} (Σ : global_env) (g : genv) φ c Γ t t' Ty :
  realized_env_model Σ g -> wf Σ ->
  (Σ, φ) ;;; Γ |- t : Ty -> mvp_nred (lookup_env Σ) c t = Some t' ->
  forall v γ, satisfies v (global_ext_constraints (Σ, φ)) -> sat_ctx g v γ Γ ->
  interp g v γ t ≡ interp g v γ t'.
Proof.
  intros modeled wfΣ ht hr v γ hv hγ.
  destruct (mvp_nred_model Σ g φ c Γ t t' Ty modeled wfΣ ht hr) as [h].
  exact (sndS (h v γ hv hγ)).
Qed.

End ModelNestedNorm.
End ModelNestedNorm.
