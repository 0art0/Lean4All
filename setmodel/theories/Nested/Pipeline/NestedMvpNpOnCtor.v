(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.Utils.utils.
Require MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Require MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniform.

Module NestedMvpNonUniformTyping.
(** * Run 131: the arities environment of the regrouped block (A3)

    [md' := mvp_np_md md] declares the same inductive types as [md] with
    the [k] innermost parameters moved to leading indices.  Its arities
    declaration is well formed whenever [md] is ([mvp_np_on_inductive_arities],
    [mvp_np_wf_arities_env]): the arity of every body is unchanged and the
    kept parameters are a prefix of the old ones.  The constructor data of
    [md'] are then re-checked by [mvp_np_recheckb] (NestedMvpNonUniformCheck)
    in that environment; see the header of that file for why they cannot be
    transported from [arities_env Σ kn md]. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniform.

Section NpArities.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}.

Lemma mvp_np_arity_eq (params gs indices : context) (s : Sort.t) :
  it_mkProd_or_LetIn (params ,,, gs) (it_sort_of_prod indices (Sort.super s))
    (it_mkProd_or_LetIn indices (Sort.super s) (tSort s)) =
  it_mkProd_or_LetIn params (it_sort_of_prod (indices ++ gs) (Sort.super s))
    (it_mkProd_or_LetIn (indices ++ gs) (Sort.super s) (tSort s)).
Proof. rw /app_context !it_mkProd_or_LetIn_app !it_sort_of_prod_app. reflexivity. Qed.

Lemma mvp_np_sort_eq (params gs indices : context) (s : Sort.t) :
  it_sort_of_prod (params ,,, gs) (it_sort_of_prod indices (Sort.super s)) =
  it_sort_of_prod params (it_sort_of_prod (indices ++ gs) (Sort.super s)).
Proof. rw /app_context !it_sort_of_prod_app. reflexivity. Qed.

Lemma mvp_np_on_ind_body_arities Σ kn md i b : mvp_np_okbw md = true ->
  on_ind_body (lift_typing typing) Σ kn md i b ->
  on_ind_body (lift_typing typing) Σ kn (arities_decl (mvp_np_md md)) i (arities_body (mvp_np_body (mvp_np_gs md) b)).
Proof.
  intros hok X.
  have ep : (arities_decl (mvp_np_md md)).(ind_params) = mvp_np_params md by rw /= (mvp_np_md_params_w md hok).
  refine {| ind_cunivs := [] |}.
  - rw ep /=. rw X.(ind_arity_eq) -(mvp_np_params_split md). apply mvp_np_arity_eq.
  - rw ep /=. rw X.(ind_type_sort_eq) -(mvp_np_params_split md). apply mvp_np_sort_eq.
  - exact X.(onArity).
  - constructor.
  - exact tt.
  - unfold check_ind_sorts. cbn.
    split; [constructor; right; split; reflexivity|].
    constructor. destruct Sort.to_family; constructor.
  - exact X.(ind_relevance_compat).
Qed.

(** The arities declaration of the regrouped block is well formed. *)
Lemma mvp_np_on_inductive_arities Σ kn md :
  on_inductive (lift_typing typing) Σ kn md ->
  on_inductive (lift_typing typing) Σ kn (arities_decl (mvp_np_md md)).
Proof.
  destruct (mvp_np_okb md) eqn:hok0; [have hok := mvp_np_okbw_of md hok0|rw (mvp_np_md_id md hok0); exact on_inductive_arities].
  intros [onI onP onN onV onNR].
  have hsplit := mvp_np_params_split md.
  constructor.
  - rw /= (mvp_np_md_bodies_w md hok) map_map. apply forall_nth_error_Alli. intros i x hx.
    rw nth_error_map in hx.
    destruct (nth_error md.(ind_bodies) i) as [b|] eqn:e; cbn in hx; [|discriminate hx].
    injection hx as <-.
    exact (mvp_np_on_ind_body_arities _ _ _ _ _ hok (Alli_nth_error _ _ _ _ _ _ onI e)).
  - rw /= (mvp_np_md_params_w md hok). move: onP. rw /on_context -hsplit.
    intros h. exact (All_local_env_app_inv h).1.
  - rw /= (mvp_np_md_params_w md hok) (mvp_np_md_npars_w md hok).
    have ha := mvp_np_gs_assumptions_w md hok.
    move: onN. rw -hsplit context_assumptions_app ha /mvp_np_k. lia.
  - reflexivity.
  - cbn. rw (mvp_np_md_npars_w md hok) (mvp_np_md_npars_rec md). lia.
  - left. apply arities_decl_idempotent.
Qed.

Lemma mvp_np_wf_arities_env {univs retro Σdecls kn md} :
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro Σdecls ->
  fresh_global kn Σdecls ->
  on_udecl univs (ind_universes md) ->
  on_inductive (lift_typing typing) (mk_global_env univs Σdecls retro, ind_universes md) kn md ->
  wf (arities_env (mk_global_env univs Σdecls retro, ind_universes md) kn (mvp_np_md md)).1.
Proof.
  intros hu hd hfresh hudecl X.
  split; [exact (box hu)|]. cbn. constructor; [exact hd|]. constructor.
  - exact hfresh.
  - cbn. rw mvp_np_md_universes. exact hudecl.
  - have h := mvp_np_on_inductive_arities _ _ _ X.
    cbn. rw mvp_np_md_universes. exact h.
Qed.
End NpArities.
End NestedMvpNonUniformTyping.

(* ---- run 212: host file NestedMvpNpOnCtor.v ---- *)
(** * Run 135 (A5): a constructor of the regrouped block is well formed

    For [md' := mvp_np_md md], a constructor [mvp_np_ctor gs c] of the body
    [mvp_np_body gs b] satisfies [on_constructor] in [arities_env Σ kn md']
    ([np_on_constructor]) from: the [on_constructor] of [c] for [md] (for
    the shape fields), the re-checked fields and indices
    ([mvp_np_checkb2_sound] gives them in that environment), and the
    positivity of the constructor for [md'] (NestedMvpNpPositivity).  The
    constructor's type is typed from these data ([np_ctype_typed]):
    its conclusion by [type_Ind] in [arities_env Σ kn md'], whose
    parameter-and-index telescope is the one of [md] at the same body. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICClosed PCUICClosedTyp PCUICGuardSpecification
  PCUICWfUniverses PCUICUnivSubstitutionConv PCUICAbstractUniverseIdentity PCUICTelescopeType.
From MetaRocq.SetModel Require Import GuardInst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpTarget NestedMvpCtxInst
  NestedMvpCtorTyping NestedMvpNonUniform.
Import NestedMvpNpOnCtor.NestedMvpNonUniformTyping.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Lemma np_assumption_context_of (Γ : context) : forallb is_assumption Γ -> assumption_context Γ.
Proof.
  induction Γ as [|[na [b|] t s] Γ IH]; cbn; [constructor|discriminate|].
  intros h. constructor. exact (IH h).
Qed.

Section OnCtor.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn : kername) (md : mutual_inductive_body) (hok : mvp_np_okbw md = true).
Let Σ : global_env_ext := (Σ0, md.(ind_universes)).
Let md' := mvp_np_md md.
Let gs := mvp_np_gs md.
Let Σa := arities_env Σ kn md'.
Context (wkΣ : wf_ext_wk Σ) (wka : wf_ext_wk Σa).

Lemma np_params_asm : forallb is_assumption md'.(ind_params).
Proof.
  rw /md' (mvp_np_md_params_w md hok). have [_ [_ h]] := proj1 (mvp_np_okbw_spec md) hok.
  rw -(mvp_np_params_split md) /app_context forallb_app in h. exact (proj2 (andb_prop _ _ h)).
Qed.

Lemma np_wf_local_of_sorts Γ Δ us : wf_local Σa Γ ->
  sorts_local_ctx (lift_typing typing) Σa Γ Δ us -> wf_local Σa (Γ ,,, Δ).
Proof.
  intros hw. induction Δ as [|[na [b|] t s] Δ IH] in us |- *; cbn.
  - intros _. exact hw.
  - intros [h1 h2]. exact (localenv_cons_def (IH _ h1) h2).
  - destruct us as [|u us]; [intros []|]. intros [h1 [h2 _]].
    exact (localenv_cons_abs (IH _ h1) h2).
Qed.

Section Ctor.
Context (i : nat) (b : one_inductive_body) (hb : nth_error md.(ind_bodies) i = Some b) (c : constructor_body).
Let b' := mvp_np_body gs b.
Let c' := mvp_np_ctor gs c.
Context (cu : list sort) (oc : on_constructor (lift_typing typing) Σ kn md i b b.(ind_indices) c cu).

Lemma np_cstr_args_length : context_assumptions c'.(cstr_args) = c'.(cstr_arity).
Proof.
  rw /c' /gs (mvp_np_ctor_assumptions_w md c hok) (cstr_args_length oc) /=.
  rw (mvp_np_gs_length_w md hok). reflexivity.
Qed.

Lemma np_cstr_eq : cstr_type c' =
  it_mkProd_or_LetIn md'.(ind_params) (it_sort_of_prod (cstr_args c') b'.(ind_sort))
    (it_mkProd_or_LetIn (cstr_args c') b'.(ind_sort) (cstr_concl kn md' i c')).
Proof.
  rw /c' /md' /gs (mvp_np_cstr_concl_w kn md i c hok) (mvp_np_md_params_w md hok).
  rw (mvp_np_ctor_type (mvp_np_gs md) c) (cstr_eq oc) -{1}(mvp_np_params_split md).
  rw /app_context /= !it_mkProd_or_LetIn_app !it_sort_of_prod_app. reflexivity.
Qed.

Context (cu' : list sort) (hwp : wf_local Σa md'.(ind_params))
  (hcarg : sorts_local_ctx (lift_typing typing) Σa md'.(ind_params) c'.(cstr_args) cu')
  (hcidx : ctx_inst (fun Γ t T => lift_typing typing Σa Γ (TermTyp t T)) (md'.(ind_params) ,,, c'.(cstr_args))
     c'.(cstr_indices) (List.rev (lift_context #|c'.(cstr_args)| 0 b'.(ind_indices))))
  (hpi : wf_local Σ (md.(ind_params) ,,, b.(ind_indices)))
  (hs : wf_sort Σ b.(ind_sort)).

Lemma np_ctx_wf : wf_local Σa (md'.(ind_params) ,,, c'.(cstr_args)).
Proof. exact (np_wf_local_of_sorts _ _ _ hwp hcarg). Qed.

Lemma np_declared : declared_inductive Σa (mkInd kn i) (arities_decl md') (arities_body b').
Proof.
  split.
  - rw /declared_minductive /lookup_env /=. now left.
  - cbn. rw /md' (mvp_np_md_bodies_w md hok) nth_error_map nth_error_map hb. reflexivity.
Qed.

Lemma np_inst_eq : abstract_ind_instance (arities_decl md') = declaration_instance Σ.
Proof. rw /abstract_ind_instance /declaration_instance /= /md' mvp_np_md_universes. reflexivity. Qed.

Lemma np_tele_id : subst_instance (abstract_ind_instance (arities_decl md')) (md.(ind_params) ,,, b.(ind_indices)) =
  md.(ind_params) ,,, b.(ind_indices).
Proof. rw np_inst_eq. exact (abstract_typed_context_identity Σ _ wkΣ hpi). Qed.

Lemma np_indices_closed : closedn_ctx #|md'.(ind_params)| b'.(ind_indices).
Proof.
  have h := closed_wf_local (Σ := Σ) wkΣ.1 hpi.
  rw -/gs -(mvp_np_body_ctx md b) /md' (mvp_np_md_params_w md hok) closedn_ctx_app in h |- *.
  exact (proj2 (andb_prop _ _ h)).
Qed.

Lemma np_concl_typed :
  Σa ;;; md'.(ind_params) ,,, c'.(cstr_args) |- cstr_concl kn md' i c' : tSort b'.(ind_sort).
Proof.
  have hw := np_ctx_wf.
  have ha := np_assumption_context_of _ np_params_asm.
  have hc : closed_ctx md'.(ind_params) := closed_wf_local (Σ := Σa) wka.1 hwp.
  have hpar := ctx_inst_params Σa _ _ ha hc hw.
  have hci : ctx_inst (typing Σa) (md'.(ind_params) ,,, c'.(cstr_args))
      (to_extended_list_k md'.(ind_params) #|c'.(cstr_args)| ++ c'.(cstr_indices))
      (List.rev (ind_telescope (arities_decl md') (arities_body b') (abstract_ind_instance md'))).
  { rw /ind_telescope. change (abstract_ind_instance md') with (abstract_ind_instance (arities_decl md')).
    cbn [arities_decl arities_body ind_params ind_indices].
    have e : md'.(ind_params) ,,, b'.(ind_indices) = md.(ind_params) ,,, b.(ind_indices).
    { rw /md' /b' /gs (mvp_np_md_params_w md hok). apply mvp_np_body_ctx. }
    rw e np_tele_id -e /app_context List.rev_app_distr.
    apply ctx_inst_join; [exact hpar| |exact (assumption_context_rev_In _ ha)].
    rw /to_extended_list_k (reln_vass [] _ _ np_params_asm) app_nil_r.
    rw (params_tele_lift _ _ _ np_indices_closed).
    exact (ctx_inst_impl _ (typing Σa) _ _ _ hcidx (fun t T h => h.1)). }
  have hcons : consistent_instance_ext Σa (ind_universes (arities_decl md')) (abstract_ind_instance md').
  { change (abstract_ind_instance md') with (abstract_ind_instance (arities_decl md')).
    rw np_inst_eq. cbn [arities_decl ind_universes]. rw /md' mvp_np_md_universes.
    exact (abstract_instance_consistent Σa wka). }
  have ht := type_Ind Σa _ (mkInd kn i) (abstract_ind_instance md') _ _ _ hw np_declared hcons hci.
  rw /cstr_concl. change (ind_sort b') with (ind_sort b).
  change (ind_sort (arities_body b')) with (ind_sort b) in ht.
  change (abstract_ind_instance md') with (abstract_ind_instance (arities_decl md')) in ht |- *.
  rw np_inst_eq in ht |- *. rw (abstract_sort_identity Σ _ wkΣ hs) in ht. exact ht.
Qed.

Lemma np_ctype_typed : Σa ;;; [] |- cstr_type c' :
  tSort (it_sort_of_prod md'.(ind_params) (it_sort_of_prod (cstr_args c') b'.(ind_sort))).
Proof.
  rw np_cstr_eq.
  have h1 := @type_it_mkProd_or_LetIn cf gc pc pst gcc Σa wka.1 (cstr_args c') md'.(ind_params) _ _ np_ctx_wf np_concl_typed.
  have hw : wf_local Σa ([] ,,, md'.(ind_params)) by rw app_context_nil_l; exact hwp.
  have h1' : Σa ;;; [] ,,, md'.(ind_params) |- it_mkProd_or_LetIn (cstr_args c') b'.(ind_sort) (cstr_concl kn md' i c') :
    tSort (it_sort_of_prod (cstr_args c') b'.(ind_sort)) by rw app_context_nil_l; exact h1.
  exact (@type_it_mkProd_or_LetIn cf gc pc pst gcc Σa wka.1 md'.(ind_params) [] _ _ hw h1').
Qed.

Context (hrel : isSortRel b.(ind_sort) b.(ind_relevance)).

Theorem np_on_constructor :
  on_constructor (lift_typing typing) Σ kn md' i b' b'.(ind_indices) c' cu'.
Proof.
  constructor.
  - exact np_cstr_args_length.
  - exact np_cstr_eq.
  - split; [exact tt|].
    exists (it_sort_of_prod md'.(ind_params) (it_sort_of_prod (cstr_args c') b'.(ind_sort))).
    split; [exact np_ctype_typed|].
    constructor. split; [exact I|]. rw !relevance_it_sort_of_prod. exact hrel.
  - exact hcarg.
  - exact hcidx.
  - exact I.
Qed.
End Ctor.

Section Body.
Context (i : nat) (b : one_inductive_body) (hb : nth_error md.(ind_bodies) i = Some b)
  (X : on_ind_body (lift_typing typing) Σ kn md i b).
Let b' := mvp_np_body gs b.
Context (cuf : constructor_body -> list sort) (hwp : wf_local Σa md'.(ind_params))
  (hpi : wf_local Σ (md.(ind_params) ,,, b.(ind_indices))) (hs : wf_sort Σ b.(ind_sort))
  (hcarg : forall c, In c b.(ind_ctors) ->
     sorts_local_ctx (lift_typing typing) Σa md'.(ind_params) (mvp_np_ctor gs c).(cstr_args) (cuf c))
  (hcidx : forall c, In c b.(ind_ctors) ->
     ctx_inst (fun Γ t T => lift_typing typing Σa Γ (TermTyp t T)) (md'.(ind_params) ,,, (mvp_np_ctor gs c).(cstr_args))
       (mvp_np_ctor gs c).(cstr_indices) (List.rev (lift_context #|(mvp_np_ctor gs c).(cstr_args)| 0 b'.(ind_indices))))
  (hprojs : b.(ind_projs) = [])
  (hsorts : check_ind_sorts Σ b.(ind_kelim) b'.(ind_ctors) (map cuf b.(ind_ctors)) md.(ind_finite) b.(ind_sort)).

Lemma np_on_constructors_gen (l : list constructor_body) cus :
  (forall c, In c l -> In c b.(ind_ctors)) ->
  All2 (on_constructor (lift_typing typing) Σ kn md i b b.(ind_indices)) l cus ->
  All2 (on_constructor (lift_typing typing) Σ kn md' i b' b'.(ind_indices)) (map (mvp_np_ctor gs) l) (map cuf l).
Proof.
  intros hin h. induction h as [|c cu l cus oc _ IH]; cbn; constructor.
  - have hc : In c b.(ind_ctors) := hin c (or_introl eq_refl).
    exact (np_on_constructor i b hb c cu oc (cuf c) hwp (hcarg c hc) (hcidx c hc) hpi hs
      X.(ind_relevance_compat)).
  - apply IH. intros c' h'. exact (hin c' (or_intror h')).
Qed.

Theorem np_on_ind_body : on_ind_body (lift_typing typing) Σ kn md' i b'.
Proof.
  have ep : md'.(ind_params) = mvp_np_params md by rw /md' (mvp_np_md_params_w md hok).
  refine {| ind_cunivs := map cuf b.(ind_ctors) |}.
  - rw ep /b' /=. rw X.(ind_arity_eq) -(mvp_np_params_split md). apply mvp_np_arity_eq.
  - rw ep /b' /=. rw X.(ind_type_sort_eq) -(mvp_np_params_split md). apply mvp_np_sort_eq.
  - exact X.(onArity).
  - exact (np_on_constructors_gen _ _ (fun c h => h) X.(onConstructors)).
  - rw /b' /= hprojs. exact tt.
  - rw /md' mvp_np_md_finite. exact hsorts.
  - exact X.(ind_relevance_compat).
Qed.
End Body.

Section Block.
Context (onI : on_inductive (lift_typing typing) Σ kn md) (hvar : md.(ind_variance) = None)
  (cuf : constructor_body -> list sort) (hwp : wf_local Σa md'.(ind_params))
  (hpi : forall i b, nth_error md.(ind_bodies) i = Some b -> wf_local Σ (md.(ind_params) ,,, b.(ind_indices)))
  (hs : forall i b, nth_error md.(ind_bodies) i = Some b -> wf_sort Σ b.(ind_sort))
  (hcarg : forall b c, In b md.(ind_bodies) -> In c b.(ind_ctors) ->
     sorts_local_ctx (lift_typing typing) Σa md'.(ind_params) (mvp_np_ctor gs c).(cstr_args) (cuf c))
  (hcidx : forall b c, In b md.(ind_bodies) -> In c b.(ind_ctors) ->
     ctx_inst (fun Γ t T => lift_typing typing Σa Γ (TermTyp t T)) (md'.(ind_params) ,,, (mvp_np_ctor gs c).(cstr_args))
       (mvp_np_ctor gs c).(cstr_indices)
       (List.rev (lift_context #|(mvp_np_ctor gs c).(cstr_args)| 0 (mvp_np_body gs b).(ind_indices))))
  (hpos : positive_inductive Σ kn md -> positive_inductive Σ kn md')
  (hprojs : forall b, In b md.(ind_bodies) -> b.(ind_projs) = [])
  (hsorts : forall i b, nth_error md.(ind_bodies) i = Some b -> on_ind_body (lift_typing typing) Σ kn md i b ->
     check_ind_sorts Σ b.(ind_kelim) (mvp_np_body gs b).(ind_ctors) (map cuf b.(ind_ctors)) md.(ind_finite) b.(ind_sort)).

Theorem np_on_inductive : on_inductive (lift_typing typing) Σ kn md'.
Proof.
  destruct onI as [onB onP onN onV onNR positive].
  have hsplit := mvp_np_params_split md.
  constructor.
  - rw /md' (mvp_np_md_bodies_w md hok). apply forall_nth_error_Alli. intros i x hx.
    rw nth_error_map in hx.
    destruct (nth_error md.(ind_bodies) i) as [b|] eqn:e; cbn in hx; [|discriminate hx].
    injection hx as <-.
    have hin : In b md.(ind_bodies) := nth_error_In _ _ e.
    exact (np_on_ind_body i b e (Alli_nth_error _ _ _ _ _ _ onB e) cuf hwp (hpi i b e) (hs i b e)
      (fun c => hcarg b c hin) (fun c => hcidx b c hin) (hprojs b hin) (hsorts i b e (Alli_nth_error _ _ _ _ _ _ onB e))).
  - rw /md' (mvp_np_md_params_w md hok). move: onP. rw /on_context -hsplit.
    intros h. exact (All_local_env_app_inv h).1.
  - rw /md' (mvp_np_md_params_w md hok) (mvp_np_md_npars_w md hok).
    have ha := mvp_np_gs_assumptions_w md hok.
    move: onN. rw -hsplit context_assumptions_app ha /mvp_np_k. lia.
  - change (pcuic_inductive_variance_ok kn md' = true).
    rw /pcuic_inductive_variance_ok /variance_universes_ok /irrelevant_variance_ok /md' mvp_np_md_variance hvar.
    reflexivity.
  - rw /md' (mvp_np_md_npars_w md hok) (mvp_np_md_npars_rec md). lia.
  - destruct positive as [stage|positive]; [left|right; exact (hpos positive)].
    assert (commute : arities_decl (mvp_np_md md) = mvp_np_md (arities_decl md)).
    { unfold mvp_np_md.
      change (mvp_np_okb (arities_decl md)) with (mvp_np_okb md).
      destruct (mvp_np_okb md); [|reflexivity].
      unfold arities_decl, mvp_np_md_raw. cbn. f_equal.
      rewrite !map_map. apply map_ext. intro b. reflexivity. }
    exact (eq_trans commute (f_equal mvp_np_md stage)).
Qed.
End Block.
End OnCtor.
