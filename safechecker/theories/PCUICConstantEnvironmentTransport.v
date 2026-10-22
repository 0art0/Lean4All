(* Distributed under the terms of the MIT license. *)
(** Semantic transport when constants are replaced by convertible declarations.
    Inductive declarations remain exact; this also preserves case caches.
    The accept-all guard argument is the existing experimental backend's
    assumption, not an additional guard transport contract. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICCumulSize PCUICUnivSubst PCUICEquality PCUICGlobalEnv
  PCUICConversionBoundary PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition inductive_lookup_view (Σ : global_env) kn :=
  match lookup_env Σ kn with Some (InductiveDecl block) => Some block | _ => None end.

Definition constant_instance_agreement {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
    (old new : constant_body) : Type :=
  forall Γ u, wf_local Σ Γ -> consistent_instance_ext Σ old.(cst_universes) u ->
    {s : sort &
      cumulSpec0 typing Σ Γ Conv old.(cst_type)@[u] new.(cst_type)@[u] (tSort s) *
      match old.(cst_body), new.(cst_body) with
      | Some b, Some b' => cumulSpec0 typing Σ Γ Conv b@[u] b'@[u] new.(cst_type)@[u]
      | None, None => unit
      | _, _ => False
      end}.

Section Transport.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (source target : global_declarations) (ud : universes_decl).
Local Abbreviation Σs := ((mk_global_env univs source retro, ud) : global_env_ext).
Local Abbreviation Σt := ((mk_global_env univs target retro, ud) : global_env_ext).
Context (source_wf : wf Σs) (target_wf : wf Σt).
Context (inductives : forall kn block, declared_minductive Σs kn block ->
    declared_minductive Σt kn block)
  (inductive_views : forall kn, inductive_lookup_view Σs kn = inductive_lookup_view Σt kn)
  (constants : forall kn old, declared_constant Σs kn old ->
    {new : constant_body &
      declared_constant Σt kn new *
      (new.(cst_universes) = old.(cst_universes)) * constant_instance_agreement Σt old new})
  (accept_guard : forall (Σ : global_env_ext) kind Γ ds, guard kind Σ Γ ds).

Lemma constant_env_inductive ind md b : declared_inductive Σs ind md b ->
  declared_inductive Σt ind md b.
Proof. intros [block index]. split; [now apply inductives|exact index]. Qed.
Lemma constant_env_constructor ref md b c : declared_constructor Σs ref md b c ->
  declared_constructor Σt ref md b c.
Proof. intros [block index]. split; [now apply constant_env_inductive|exact index]. Qed.
Lemma constant_env_projection ref md b c p : declared_projection Σs ref md b c p ->
  declared_projection Σt ref md b c p.
Proof. intros [block rest]. split; [now apply constant_env_constructor|exact rest]. Qed.
Lemma constant_env_wfsort s : wf_sort Σs s -> wf_sort Σt s.
Proof. exact (fun h => h). Qed.
Lemma constant_env_wfuniverse u : wf_universe Σs u -> wf_universe Σt u.
Proof. exact (fun h => h). Qed.
Lemma constant_env_consistent ctrs u : consistent_instance_ext Σs ctrs u ->
  consistent_instance_ext Σt ctrs u.
Proof. exact (fun h => h). Qed.
Lemma constant_env_sort pb s s' : compare_sort Σs pb s s' -> compare_sort Σt pb s s'.
Proof. exact (fun h => h). Qed.
Lemma constant_env_instances u u' : cmp_universe_instance (compare_universe Σs Conv) u u' ->
  cmp_universe_instance (compare_universe Σt Conv) u u'.
Proof. exact (fun h => h). Qed.
Lemma constant_env_primitive p c : primitive_constant Σs p = Some c -> primitive_constant Σt p = Some c.
Proof. exact (fun h => h). Qed.

Lemma constant_env_recursivity kn kind :
  check_recursivity_kind (lookup_env Σs) kn kind = check_recursivity_kind (lookup_env Σt) kn kind.
Proof.
  pose proof (same := inductive_views kn).
  unfold inductive_lookup_view in same. unfold check_recursivity_kind.
  destruct (lookup_env Σs kn) as [[c|block]|];
    destruct (lookup_env Σt kn) as [[c'|block']|]; try discriminate same; try reflexivity.
  now injection same as <-.
Qed.
Lemma constant_env_no_projections kn :
  check_no_projections (lookup_env Σs) kn = check_no_projections (lookup_env Σt) kn.
Proof.
  pose proof (same := inductive_views kn).
  unfold inductive_lookup_view in same. unfold check_no_projections.
  destruct (lookup_env Σs kn) as [[c|block]|];
    destruct (lookup_env Σt kn) as [[c'|block']|]; try discriminate same; try reflexivity.
  now injection same as <-.
Qed.
Lemma constant_env_wffix ds : wf_fixpoint Σs ds -> wf_fixpoint Σt ds.
Proof.
  unfold wf_fixpoint, wf_fixpoint_gen.
  destruct (map_option_out (map check_one_fix ds)) as [[|ind inds]|]; try exact (fun h => h).
  now rw (constant_env_recursivity ind Finite) (constant_env_no_projections ind).
Qed.
Lemma constant_env_wfcofix ds : wf_cofixpoint Σs ds -> wf_cofixpoint Σt ds.
Proof.
  unfold wf_cofixpoint, wf_cofixpoint_gen.
  destruct (map_option_out (map check_one_cofix ds)) as [[|ind inds]|]; try exact (fun h => h).
  now rw (constant_env_recursivity ind CoFinite).
Qed.

Lemma constant_env_constant_typing Γ kn old u
    (base : wf_local Σt Γ) (declared : declared_constant Σs kn old)
    (consistent : consistent_instance_ext Σs old.(cst_universes) u) :
  typing Σt Γ (tConst kn u) old.(cst_type)@[u].
Proof.
  destruct (constants kn old declared) as [new [[found universes] related]].
  destruct (related Γ u base consistent) as [s [types bodies]].
  destruct (cumul_typing target_wf _ _ _ _ _ types) as [old_sort new_sort].
  eapply type_Cumul; [|exact old_sort|now apply cumul_Sym].
  eapply type_Const; [exact base|exact found|now rw universes].
Qed.

Lemma constant_env_constant_comparison Γ pb kn old u u'
    (base : wf_local Σt Γ) (declared : declared_constant Σs kn old)
    (consistent : consistent_instance_ext Σs old.(cst_universes) u)
    (consistent' : consistent_instance_ext Σs old.(cst_universes) u')
    (instances : cmp_universe_instance (compare_universe Σs Conv) u u') :
  cumulSpec0 typing Σt Γ pb (tConst kn u) (tConst kn u') old.(cst_type)@[u].
Proof.
  destruct (constants kn old declared) as [new [[found universes] related]].
  destruct (related Γ u base consistent) as [s [types bodies]].
  destruct (cumul_typing target_wf _ _ _ _ _ types) as [old_sort new_sort].
  eapply cumul_Cumul; [|exact old_sort|now apply cumul_Sym].
  eapply cumul_Const; [exact base|exact found|now rw universes|now rw universes|exact instances].
Qed.

Lemma constant_env_delta Γ pb kn old body u
    (declared : declared_constant Σs kn old)
    (oldtyped : typing Σs Γ (tConst kn u) old.(cst_type)@[u])
    (newtyped : typing Σt Γ (tConst kn u) old.(cst_type)@[u])
    (bodyeq : old.(cst_body) = Some body) :
  cumulSpec0 typing Σt Γ pb (tConst kn u) body@[u] old.(cst_type)@[u].
Proof.
  destruct (conv_boundary_Const_consistent oldtyped) as [old' [found' consistent]].
  assert (same : old = old').
  { eapply declared_constant_inj.
    - exact (declared_constant_to_gen (wfΣ := source_wf) declared).
    - exact (declared_constant_to_gen (wfΣ := source_wf) found'). }
  subst old'.
  pose proof (base := typing_wf_local newtyped).
  destruct (constants kn old declared) as [new [[found universes] related]].
  destruct (related Γ u base consistent) as [s [types bodies]].
  destruct (cumul_typing target_wf _ _ _ _ _ types) as [old_sort new_sort].
  rw bodyeq in bodies.
  destruct new.(cst_body) as [newbody|] eqn:new_body; [|contradiction].
  eapply cumul_Cumul; [|exact old_sort|now apply cumul_Sym].
  eapply cumul_Trans.
  - exact (typing_closed_context newtyped).
  - eapply cumul_delta; [exact found| |exact new_body].
    eapply type_Const; [exact base|exact found|now rw universes].
  - now apply cumul_Sym.
Qed.

Local Abbreviation TPa := (fun Γ t A =>
  (typing Σs Γ t A * typing Σt Γ t A)).
Local Abbreviation CPa pb := (fun Γ t u A =>
  (cumulSpec0 typing Σs Γ pb t u A * cumulSpec0 typing Σt Γ pb t u A)).

  Lemma constant_env_lt Γ j : lift_typing1 (TPa) Γ j -> lift_typing typing Σt Γ j.
  Proof.
    intro H. apply lift_typing_impl with (1 := H).
    intros ?? [_ IH]. exact IH.
  Qed.

  Lemma constant_env_wfl Γ : All_local_env (lift_typing1 (TPa)) Γ -> wf_local Σt Γ.
  Proof.
    intro H. eapply All_local_env_impl; tea. intros ???. now apply constant_env_lt.
  Qed.

  Lemma constant_env_odt Γ mfix :
    All (on_def_type (lift_typing1 (TPa)) Γ) mfix ->
    All (on_def_type (lift_typing typing Σt) Γ) mfix.
  Proof.
    intro H. eapply All_impl; tea. intros ??. now apply constant_env_lt.
  Qed.

  Lemma constant_env_odb types Γ mfix :
    All (on_def_body (lift_typing1 (TPa)) types Γ) mfix ->
    All (on_def_body (lift_typing typing Σt) types Γ) mfix.
  Proof.
    intro H. eapply All_impl; tea. intros ??. now apply constant_env_lt.
  Qed.

  Lemma constant_env_ctxi Γ args Δ :
    ctx_inst (TPa) Γ args Δ -> ctx_inst (typing Σt) Γ args Δ.
  Proof.
    intro H. eapply ctx_inst_impl; tea. intros ?? [_ IH]. exact IH.
  Qed.

  Lemma constant_env_csc Γ ci p ps mdecl idecl indices predctx :
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 (TPa)) Δ)
      ((fun _ => TPa)) Σs Γ ci p ps mdecl idecl indices predctx ->
    case_side_conditions (fun Σs Γ => wf_local Σs Γ) typing Σt Γ ci p ps
      mdecl idecl indices predctx.
  Proof.
    intros []. econstructor; tea.
    - now apply constant_env_wfl.
    - now apply constant_env_ctxi.
  Qed.

  Lemma constant_env_cbt Γ ci p ps mdecl idecl ptm brs :
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 (TPa)) Δ)
      ((fun _ => TPa)) Σs Γ ci p ps mdecl idecl ptm brs ->
    case_branch_typing (fun Σs Γ => wf_local Σs Γ) typing Σt Γ ci p ps
      mdecl idecl ptm brs.
  Proof.
    intros [wf_brs brs_ty]. econstructor; tea.
    eapply All2i_impl; tea. cbn.
    intros i cdecl br [Hctx [Hwf [[_ Hbod] [_ Hty]]]].
    split; [exact Hctx|].
    split; [now apply constant_env_wfl|].
    split; assumption.
  Qed.

  Lemma constant_env_prim Γ p :
    primitive_typing_hyps ((fun _ => TPa)) Σs Γ p -> primitive_typing_hyps typing Σt Γ p.
  Proof.
    intro h. destruct h as [i|f|s|a wfl [_ hty] [_ hdef] hvalue].
    1-3: constructor.
    constructor.
    - exact wfl.
    - exact hty.
    - exact hdef.
    - eapply All_impl; tea. now intros ? [_ IH].
  Qed.

  Lemma constant_env_isrel Γ A : is_relevant ((fun _ => TPa)) Σs Γ A -> is_relevant typing Σt Γ A.
  Proof.
    intros [s [[_ IH] Hr]]. exists s. split; auto.
  Qed.

  Lemma constant_env_isirrel Γ A : is_irrelevant ((fun _ => TPa)) Σs Γ A -> is_irrelevant typing Σt Γ A.
  Proof.
    intros [s [[_ IH] Hr]]. exists s. split; auto.
  Qed.

  Lemma constant_env_all3 Γ l1 l2 l3 :
    All3 (CPa Conv Γ) l1 l2 l3 ->
    All3 (fun t u A => @cumulSpec0 cf gc typing Σt Γ Conv t u A) l1 l2 l3.
  Proof.
    induction 1; constructor; auto. now destruct r as [_ IH].
  Qed.

  Lemma constant_env_cumul_ctx_inst Γ inst inst' Δ :
    cumul_ctx_inst (CPa Conv) Γ inst inst' Δ ->
    cumul_ctx_inst (fun Γ t u A => @cumulSpec0 cf gc typing Σt Γ Conv t u A)
      Γ inst inst' Δ.
  Proof.
    intro h. refine (cumul_ctx_inst_impl h _).
    intros t u A [_ ih]. exact ih.
  Qed.


  Lemma constant_env_cumpred Γ p p' ptel ps :
    cumul_predicate (CPa Conv) (compare_universe Σs Conv) Γ p p' ptel ps ->
    cumul_predicate (fun Γ t u A => @cumulSpec0 cf gc typing Σt Γ Conv t u A)
      (compare_universe Σt Conv) Γ p p' ptel ps.
  Proof.
    intros [Hpars [Huniv [Hctx [_ Hret]]]].
    refine (_ , (_ , (Hctx , _))).
    - now apply constant_env_cumul_ctx_inst.
    - exact Huniv.
    - exact Hret.
  Qed.

  Lemma constant_env_cumbrs Γ p brs brs' typs :
    cumul_branches (CPa Conv) Γ p brs brs' typs ->
    cumul_branches (fun Γ t u A => @cumulSpec0 cf gc typing Σt Γ Conv t u A)
      Γ p brs brs' typs.
  Proof.
    unfold cumul_branches, cumul_branch.
    induction 1; constructor; auto.
    destruct r as [Hctx [_ IH]]. split; auto.
  Qed.

  Lemma constant_env_all2_mfix Γ Δ (mfix mfix' : mfixpoint) :
    All2 (fun d d' =>
      (CPa Conv Γ d.(dtype) d'.(dtype) (tSort d.(dsort))) ×
      (CPa Conv (Γ ,,, Δ) d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
      d.(rarg) = d'.(rarg) × eq_binder_annot d.(dname) d'.(dname)
      × compare_sort Σs Conv d.(dsort) d'.(dsort)) mfix mfix' ->
    All2 (fun d d' =>
      (@cumulSpec0 cf gc typing Σt Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort))) ×
      (@cumulSpec0 cf gc typing Σt (Γ ,,, Δ) Conv d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
      d.(rarg) = d'.(rarg) × eq_binder_annot d.(dname) d'.(dname)
      × compare_sort Σt Conv d.(dsort) d'.(dsort)) mfix mfix'.
  Proof.
    intro H. induction H as [|x y l l' r rs IH]; constructor.
    - destruct r as [[_ Hty] [[_ Hbod] [Hrarg [Hname Hsort]]]].
      refine (_ , (_ , (Hrarg , (Hname , constant_env_sort Conv _ _ Hsort)))).
      + exact Hty.
      + exact Hbod.
    - exact IH.
  Qed.

  Lemma constant_env_cummfix Γ (mfix mfix' : mfixpoint) :
    cumul_mfixpoint (CPa Conv) (compare_sort Σs Conv) Γ mfix mfix' ->
    cumul_mfixpoint (fun Γ t u A => @cumulSpec0 cf gc typing Σt Γ Conv t u A)
      (compare_sort Σt Conv) Γ mfix mfix'.
  Proof.
    exact (constant_env_all2_mfix Γ (fix_context mfix) mfix mfix').
  Qed.


Lemma constant_env_fix_guard Γ ds : fix_guard Σs Γ ds -> fix_guard Σt Γ ds.
Proof. intros _. apply accept_guard. Qed.
Lemma constant_env_cofix_guard Γ ds : cofix_guard Σs Γ ds -> cofix_guard Σt Γ ds.
Proof. intros _. apply accept_guard. Qed.

Create HintDb constant_env_transport.
#[local] Hint Resolve constant_env_lt constant_env_wfl constant_env_odt constant_env_odb constant_env_ctxi
  constant_env_csc constant_env_cbt constant_env_prim constant_env_isrel constant_env_isirrel constant_env_all3
  constant_env_cumul_ctx_inst constant_env_cumpred constant_env_cumbrs constant_env_cummfix
  constant_env_wfsort constant_env_wfuniverse constant_env_consistent constant_env_sort constant_env_instances
  constant_env_wffix constant_env_wfcofix constant_env_fix_guard constant_env_cofix_guard
  constant_env_inductive constant_env_constructor constant_env_projection
  constant_env_primitive : constant_env_transport.

Theorem constant_env_typing_conversion_transport :
  (forall Γ t T, typing Σs Γ t T -> typing Σt Γ t T) *
  (forall Γ pb t u A, cumulSpec0 typing Σs Γ pb t u A ->
    cumulSpec0 typing Σt Γ pb t u A).
Proof.
  apply typing_cumulSpec0_ind.
  all: intros.
  - eapply type_Rel; eauto with constant_env_transport.
  - eapply type_Sort; eauto with constant_env_transport.
  - eapply type_Prod; eauto with constant_env_transport.
  - eapply type_Lambda; eauto with constant_env_transport.
  - eapply type_LetIn; eauto with constant_env_transport.
  - eapply type_App; eauto with constant_env_transport.
  - eapply constant_env_constant_typing; eauto with constant_env_transport.
  - eapply type_Ind; eauto with constant_env_transport.
  - eapply type_Construct; eauto with constant_env_transport.
  - eapply type_Case; eauto 8 with constant_env_transport.
  - eapply type_Proj; eauto with constant_env_transport.
  - eapply type_Fix; eauto with constant_env_transport.
  - eapply type_CoFix; eauto with constant_env_transport.
  - eapply type_Cumul; eauto with constant_env_transport.
  - eapply cumul_Trans; eauto with constant_env_transport.
  - eapply cumul_Sym; eauto with constant_env_transport.
  - eapply cumul_Refl; eauto with constant_env_transport.
  - eapply cumul_Cumul; eauto with constant_env_transport.
  - eapply cumul_Ind; eauto with constant_env_transport.
  - eapply cumul_Construct; eauto with constant_env_transport.
  - eapply cumul_Sort; eauto with constant_env_transport.
  - eapply constant_env_constant_comparison; eauto with constant_env_transport.
  - eapply cumul_App; eauto with constant_env_transport.
  - eapply cumul_Lambda; eauto with constant_env_transport.
  - eapply cumul_Prod; eauto with constant_env_transport.
  - eapply cumul_LetIn; eauto with constant_env_transport.
  - eapply cumul_Case; eauto with constant_env_transport.
  - eapply cumul_Proj; eauto with constant_env_transport.
  - eapply cumul_Fix; eauto with constant_env_transport.
  - eapply cumul_CoFix; eauto with constant_env_transport.
  - eapply cumul_beta; eauto with constant_env_transport.
  - eapply cumul_zeta; eauto with constant_env_transport.
  - eapply cumul_rel; eauto with constant_env_transport.
  - eapply cumul_iota_rel; eauto with constant_env_transport.
  - eapply cumul_iota_irrel; eauto with constant_env_transport.
  - eapply cumul_fix; eauto with constant_env_transport.
  - eapply cumul_cofix_proj; eauto with constant_env_transport.
  - eapply constant_env_delta; eauto with constant_env_transport.
    all: match goal with h : _ * _ |- _ => first [exact h.1|exact h.2] end.
  - eapply cumul_proj; eauto with constant_env_transport.
  - eapply cumul_PI; eauto with constant_env_transport.
  - eapply cumul_η_fun; eauto with constant_env_transport.
  - eapply cumul_η_record; eauto with constant_env_transport.
Qed.

End Transport.
