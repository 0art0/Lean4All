(* Distributed under the terms of the MIT license. *)
(** * The variance masks of a well formed environment

    [template_universes Σ] carries, as data, the masks the Template test of
    [PCUICToTemplateMovable] computes on the translated parts of each block.
    On a well formed environment this data is [ind_var]: the two readings
    of a declared type can only differ on an application chain standing on a
    node of the block itself, and typing excludes such a chain, since a typed
    node is already fully applied (TO_REVIEW note 160). No injectivity or
    normalization assumption is used. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICEraseAnnotations PCUICCumulativitySpec PCUICAlphaAdmissible PCUICConversionBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICDeepNormal.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateMovable.
From MetaRocq.SafeChecker Require Import TemplateConversion.

Set Default Goal Selector "!".

Section SpineCount.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

(** The function of a typed application is typed; stated here without the
    well formedness the general inversion carries, since the fields of a
    block are typed in the environment of its arities. *)
Lemma typed_application_function (Σ : global_env_ext) Γ na sA sB A B f a T :
  typing Σ Γ (tApp na sA sB A B f a) T -> ∑ T', typing Σ Γ f T'.
Proof. intro h. depind h; eauto. Qed.

(** The node an erased application chain stands on is typed, hence fully
    applied: the chain has at least as many arguments as its telescope has
    assumptions. *)
Lemma typed_spine_count (Σ : global_env_ext) t :
  forall Γ T jj uu mm, typing Σ Γ t T -> p_spine (erase_annotations t) = Some (jj, uu, mm) ->
  ∑ mib component, declared_inductive Σ jj mib component ×
    (context_assumptions mib.(ind_params) + context_assumptions component.(ind_indices) <= mm).
Proof.
  induction t; intros Γ T jj uu mm typed spine; cbn in spine; try discriminate spine.
  - destruct (inversion_tUp typed) as [hA _]. eauto.
  - destruct (typed_application_function _ _ _ _ _ _ _ _ _ _ typed) as [Tf hf].
    destruct (p_spine (erase_annotations t3)) as [[[j' u'] m']|] eqn:inner; [|discriminate spine].
    injection spine as <- <- <-.
    destruct (IHt3 _ _ _ _ _ hf eq_refl) as [mib [component [declared count]]].
    exists mib, component. split; [exact declared|lia].
  - injection spine as <- <- <-.
    destruct (typing_inductive_argument_count typed) as [mib [component [declared count]]].
    exists mib, component. split; [exact declared|]. rewrite ?length_map. lia.
  - destruct (inversion_tUpA typed) as [na [sA [sB [A [B [s0 [sT [sU [_ [hf _]]]]]]]]]]. eauto.
Qed.

Lemma typed_not_own_bad (Σ : global_env_ext) Γ ty T i n :
  typing Σ Γ ty T ->
  (forall mib component, declared_inductive Σ i mib component ->
     n <= context_assumptions mib.(ind_params) + context_assumptions component.(ind_indices)) ->
  own_bad i n ty = false.
Proof.
  intros typed count. unfold own_bad.
  destruct (erase_annotations ty) eqn:shape; try reflexivity.
  match goal with |- match p_spine ?f with _ => _ end = _ =>
    destruct (p_spine f) as [[[jj uu] mm]|] eqn:inner; [|reflexivity] end.
  destruct (eqb_spec jj i) as [->|]; [|reflexivity]. cbn [andb].
  apply Nat.eqb_neq. intro same.
  revert typed shape. revert Γ T.
  induction ty; intros Γ T typed shape; cbn in shape; try discriminate shape.
  - destruct (inversion_tUp typed) as [hA _]. eauto.
  - destruct (typed_application_function _ _ _ _ _ _ _ _ _ _ typed) as [Tf hf].
    injection shape as _ _ _ _ _ ef _. rewrite -ef in inner.
    destruct (typed_spine_count _ _ _ _ _ _ _ hf inner) as [mib [component [declared le]]].
    specialize (count _ _ declared). lia.
  - destruct (inversion_tUpA typed) as [na' [sA' [sB' [A [B [s0 [sT [sU [_ [hf _]]]]]]]]]]. eauto.
Qed.

Lemma sorts_local_ctx_typed (Σ : global_env_ext) Γ Δ us d (Q : Prop) :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us -> In d Δ ->
  (forall Γ' T, typing Σ Γ' (decl_type d) T -> Q) -> Q.
Proof.
  intros ctx inside k. revert us ctx inside.
  induction Δ as [|[na [b|] ty s] Δ ih]; intros us; cbn; [intros _ []| |].
  - intros [rest here] [<-|inside]; [|exact (ih _ rest inside)].
    destruct here as [_ [s' [typed _]]]. cbn in typed. exact (k _ _ typed).
  - destruct us as [|u us]; [intros []|].
    intros [rest [here _]] [<-|inside]; [|exact (ih _ rest inside)].
    destruct here as [_ [s' [typed _]]]. cbn in typed. exact (k _ _ typed).
Qed.

Lemma All2_In_left_prop {A B} (P : A -> B -> Type) l l' x (Q : Prop) :
  All2 P l l' -> In x l -> (forall y, P x y -> Q) -> Q.
Proof.
  intros all inside k. induction all as [|a y l l' h _ ih]; [destruct inside|].
  destruct inside as [->|inside]; [exact (k y h)|exact (ih inside)].
Qed.

Lemma own_params_assumptions mdecl idecl :
  own_params mdecl idecl = true ->
  context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)| /\ idecl.(ind_indices) = [].
Proof.
  unfold own_params. destruct (ind_indices idecl); [|discriminate].
  intro all. split; [|reflexivity].
  induction (ind_params mdecl) as [|[na [b|] ty s] ps ih]; cbn in all |- *; try discriminate; [reflexivity|].
  apply andb_true_iff in all as [_ all]. now rw (ih all).
Qed.

(** The fields of a declared block never show the excluded chain. *)
Lemma declared_fields_not_own_bad (Σ : global_env_ext) (wfΣ : wf Σ) ind mdecl idecl :
  declared_inductive Σ ind mdecl idecl ->
  own_params mdecl idecl = true ->
  forall cd, In cd idecl.(ind_ctors) -> forall d, In d cd.(cstr_args) ->
  own_bad ind #|mdecl.(ind_params)| (decl_type d) = false.
Proof.
  intros declared own cd hcd d hd.
  destruct (own_params_assumptions _ _ own) as [pars noindices].
  destruct (on_declared_inductive declared) as [_ body].
  pose proof (onConstructors body) as ctors.
  apply (All2_In_left_prop _ _ _ _ _ ctors hcd). intros cunivs oncd'.
  apply (sorts_local_ctx_typed _ _ _ _ _ _ (on_cargs oncd') hd). intros Γ' T typed.
  eapply typed_not_own_bad; [exact typed|].
  intros mib component [hm hi].
  assert (same : ind_params mib = ind_params mdecl /\
    context_assumptions (ind_indices component) = 0).
  { destruct declared as [dm di].
    cbn in hm. destruct hm as [he|hin].
    - injection he as <-. cbn in hi |- *. rw nth_error_map in hi. rw di in hi. cbn in hi.
      injection hi as <-. cbn. now rw noindices.
    - assert (dm' : declared_minductive Σ.1 (inductive_mind ind) mib) by exact hin.
      unshelve eapply declared_minductive_to_gen in dm'; tea.
      unshelve eapply declared_minductive_to_gen in dm; tea.
      unfold declared_minductive_gen in dm, dm'. rw dm in dm'. injection dm' as <-.
      rw di in hi. injection hi as <-. now rw noindices. }
  destruct same as [-> ->]. lia.
Qed.

End SpineCount.

(** ** The mask list of an environment, read at a declared body *)

Lemma mask_lookup_app (a b : mask_entries) ind :
  mask_lookup (a ++ b) ind =
  match mask_lookup a ind with Some v => Some v | None => mask_lookup b ind end.
Proof.
  unfold mask_lookup. induction a as [|e a ih]; cbn; [reflexivity|].
  destruct (eqb e.1 ind); [reflexivity|exact ih].
Qed.

Lemma pcuic_masks_absent ds kn i :
  ~ In kn (map fst ds) -> mask_lookup (pcuic_masks_of ds) (mkInd kn i) = None.
Proof.
  induction ds as [|[kn' d] ds ih]; cbn; [reflexivity|].
  intro fresh.
  assert (rest : mask_lookup (pcuic_masks_of ds) (mkInd kn i) = None) by (apply ih; tauto).
  destruct d; [exact rest|].
  rewrite mask_lookup_app mask_lookup_other_block; [|exact rest].
  intros ->. tauto.
Qed.

Lemma pcuic_masks_present ds kn md i :
  NoDup (map fst ds) -> In (kn, InductiveDecl md) ds ->
  mask_lookup (pcuic_masks_of ds) (mkInd kn i) =
  mask_lookup (pcuic_block_masks kn md) (mkInd kn i).
Proof.
  induction ds as [|[kn' d] ds ih]; cbn; [intros _ []|].
  intros nodup inside. inversion nodup as [|? ? fresh nodup']; subst.
  destruct inside as [here|inside].
  - injection here as -> ->. rewrite mask_lookup_app.
    destruct (mask_lookup (pcuic_block_masks kn md) (mkInd kn i)); [reflexivity|].
    now apply pcuic_masks_absent.
  - assert (other : kn' <> kn).
    { intros ->. apply fresh. now apply (in_map fst) in inside. }
    destruct d; [exact (ih nodup' inside)|].
    rewrite mask_lookup_app mask_lookup_other_block; [exact other|].
    exact (ih nodup' inside).
Qed.

Section MaskLookup.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

(** The mask a universe comparison of [Σ] carries at a declared body is the
    variance the conversion rules read there. *)
Theorem pcuic_masks_lookup (Σ : global_env_ext) (wfΣ : wf Σ) ind mdecl idecl :
  declared_inductive Σ ind mdecl idecl ->
  mask_lookup (pcuic_masks_of Σ.1.(declarations)) ind = ind_var ind mdecl idecl.
Proof.
  intro declared.
  pose proof (declared_fields_not_own_bad Σ wfΣ ind mdecl idecl declared) as fields.
  destruct ind as [kn i]. destruct declared as [dm di]. cbn in dm, di.
  rewrite (pcuic_masks_present _ kn mdecl i).
  - destruct wfΣ as [_ decls]. eapply NoDup_on_global_decls; exact decls.
  - exact dm.
  - now apply pcuic_block_masks_lookup.
Qed.

End MaskLookup.

(** ** The blended instance test is the masked test *)

Lemma template_blend_masked (phi : UnivConstraintSet.t) v u u' :
  forallb2 (normal_universe_eqb phi) u (template_blend_instance v u u') =
  normal_form_eqb phi (masked_instance v u) (masked_instance v u').
Proof.
  revert v u'. induction u as [|l u ih]; intros v u'.
  - destruct u' as [|l' u']; destruct v as [|[] v]; reflexivity.
  - destruct u' as [|l' u']; [destruct v as [|[] v]; reflexivity|].
    destruct v as [|[] v]; cbn.
    + f_equal. rewrite -(ih [] u'). now destruct u', u.
    + rewrite ih. 
      assert (same : normal_universe_eqb phi l l = true).
      { apply normal_universe_eqb_spec. reflexivity. }
      now rewrite same.
    + f_equal. exact (ih v u').
    + f_equal. exact (ih v u').
Qed.
