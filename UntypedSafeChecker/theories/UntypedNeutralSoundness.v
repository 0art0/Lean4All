(* Distributed under the terms of the MIT license. *)
(** Soundness of the neutral step of the one-context checker: two weak head
    normal forms with the same rigid head and pairwise related components are
    convertible at any of their types. Variables, constants, projections and
    ordinary applications are proved here; saturated global nodes, matches and
    recursive blocks are proved in [UntypedCaseAssembly] and [UntypedFixSoundness]. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionSimulations TemplateConversionVerdicts TemplateConversionAgreements
  TemplateConversionSplitNeutrals TemplateElaborationCompleteness PCUICConversionCongruence
  PartialFixpointGraph.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedRecordSoundness UntypedCaseSoundness UntypedFixSoundness.
From MetaRocq.PCUIC Require Import PCUICGlobalEnv PCUICEquality PCUICConversionBoundary PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionVerdicts.TemplateConversionErasureCoherence.
Set Default Goal Selector "!".

(** ** Application spines of annotated terms *)

Fixpoint spine (t : term) : term * list app_annot :=
 match t with
 | tApp na sa sb A B f a =>
   let '(h, args) := spine f in
   (h, args ++ [{| aa_name := na; aa_sdom := sa; aa_scod := sb; aa_dom := A; aa_cod := B; aa_arg := a |}])
 | _ => (t, [])
 end.

Lemma mkApps_snoc f args a : mkApps f (args ++ [a]) = mkApp a (mkApps f args).
Proof. induction args as [|x args ih] in f |- *; [reflexivity|]. cbn. apply ih. Qed.

Lemma spine_mkApps t : mkApps (spine t).1 (spine t).2 = t.
Proof.
 induction t; try reflexivity. cbn. destruct (spine t3) as [h args]. cbn in *.
 rewrite mkApps_snoc, IHt3. reflexivity.
Qed.

Lemma spine_head t : isApp (spine t).1 = false.
Proof. induction t; try reflexivity. cbn. destruct (spine t3). exact IHt3. Qed.

Lemma spine_nonempty t : isApp t = true -> (spine t).2 <> [].
Proof.
 destruct t; try discriminate. cbn. destruct (spine t3) as [h args]. cbn.
 intros _ empty. destruct args; discriminate.
Qed.

(** ** Origins of Template shapes *)

Lemma trans_rel_inv t i : trans t = Ast.tRel i -> t = tRel i.
Proof.
 destruct t; cbn; try discriminate; try (now intros [= ->]).
 - destruct (trans t3); discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Lemma trans_array_inv t u xs d A : trans t = Ast.tArray u xs d A ->
 ∑ a, (t = tPrim (primArray; primArrayModel a)) × (a.(array_universe) = u)
  × (map trans a.(array_value) = xs) × (trans a.(array_default) = d) × (trans a.(array_type) = A).
Proof.
 destruct t; cbn; try discriminate.
 - destruct (trans t3); discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - destruct prim as [tag value]. destruct value; try discriminate.
   intros e. injection e as <- <- <- <-. exists a. repeat split.
Qed.

Lemma trans_const_inv t c u : trans t = Ast.tConst c u -> t = tConst c u.
Proof.
 destruct t; cbn; try discriminate; try (now intros [= -> ->]).
 - destruct (trans t3); discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Lemma trans_proj_inv t p c' : trans t = Ast.tProj p c' ->
 ∑ u pars s c, (t = tProj p u pars s c) × (trans c = c').
Proof.
 destruct t; cbn; try discriminate.
 - destruct (trans t3); discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - intros [= -> <-]. do 4 eexists. split; reflexivity.
 - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Section Neutral.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation under := (returns_under declarations universes (sound_request (Σ := Σ) (declarations := declarations))).

(** A typed ordinary application is the translation of its spine. *)
Lemma ordinary_application_origin {Γ t T f xs} (typed : typing Σ Γ t T)
 (erased : trans t = Ast.tApp f xs) (ordinary : template_global_head f = false) :
 ((spine t).2 <> []) × (trans (spine t).1 = f) ×
 (map (fun a => trans a.(aa_arg)) (spine t).2 = xs).
Proof.
 pose proof (origin := template_source_application_origin wfΣ hInj typed).
 rewrite erased in origin. cbn in origin. rewrite ordinary in origin. cbn in origin.
 pose proof (nonempty := spine_nonempty t (eq_sym origin)).
 pose proof (not_app := spine_head t).
 rewrite <- (spine_mkApps t) in typed, erased.
 pose proof (no_prefix := template_application_spine_no_prefix wfΣ hInj nonempty typed).
 rewrite (template_trans_application_spine _ _ not_app no_prefix nonempty) in erased.
 injection erased as <- <-. repeat split; assumption.
Qed.

(** Congruence for a spine whose heads are related heterogeneously and whose
    arguments are related at convertible types. *)
Lemma application_spine_conversion Γ h k args args'
 (heads : template_heterogeneous_conversion Σ Γ h k)
 (arguments : All2 (fun a b => untyped_convertible (Σ := Σ) Γ a.(aa_arg) b.(aa_arg)) args args') :
 template_heterogeneous_conversion Σ Γ (mkApps h args) (mkApps k args').
Proof.
 induction arguments as [|a b args args' pair _ ih] in h, k, heads |- *; [exact heads|].
 cbn [mkApps]. apply ih. clear ih. intros T U left right. unfold mkApp in left, right.
 pose proof (headL := annotated_app_head left). pose proof (headR := annotated_app_head right).
 destruct (heads _ _ headL headR) as [head_conversion].
 destruct (reconstructed_type_conversion wfΣ head_conversion headR) as [r products].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) headL) as [s old_product].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) headR) as [s' new_product].
 destruct (property1_product_injective hInj Γ _ _ _ _ _ _ _ _ _ _ s s' r old_product new_product products)
   as (_ & _ & _ & _ & _ & domains & _).
 destruct (pair _ _ (annotated_app_argument left) (annotated_app_argument right) (inl (_; domains)))
   as [argument_conversion].
 apply sq. exact (conversion_retype wfΣ
   (reconstructed_application_conversion wfΣ hInj head_conversion argument_conversion headR) left).
Qed.

Definition global_application (t : Ast.term) : bool :=
 match t with
 | Ast.tApp h _ => template_global_head h
 | Ast.tInd _ _ | Ast.tConstruct _ _ _ => true
 | _ => false
 end.

(** ** Global applications

    An inductive or a constructor applied to arguments is a saturated node of
    the specification: the heads are compared by name and instance, the
    arguments pairwise, and the telescope walk [cumul_Ind] and
    [cumul_Construct] ask for is rebuilt from the pairwise conversions. *)

Lemma global_heads_none f g : template_global_head f = false -> template_global_head g = false ->
 Untyped.global_heads universes f g = None.
Proof. intros nf ng. destruct f; try discriminate nf; destruct g; try discriminate ng; reflexivity. Qed.

Lemma cmp_instance_sym v v' :
 cmp_universe_instance (compare_universe Σ Conv) v v' -> cmp_universe_instance (compare_universe Σ Conv) v' v.
Proof.
 intro h. apply Forall2_sym in h. eapply Forall2_impl; [exact h|].
 intros x y e. cbn in e |- *. symmetry. exact e.
Qed.

Lemma inductive_nodes_conversion Γ i v v' args args' A B
 (instances : cmp_universe_instance (compare_universe Σ Conv) v v')
 (pairs : All2 (untyped_convertible (Σ := Σ) Γ) args args')
 (left : typing Σ Γ (tInd i v args) A) (right : typing Σ Γ (tInd i v' args') B) :
 ∥ cumulSpec0 typing Σ Γ Conv (tInd i v args) (tInd i v' args') A ∥.
Proof.
 destruct (inversion_tInd (wfΣ := wfΣ) left) as [mdecl [idecl [local [declared [consistent walkL]]]]].
 destruct (inversion_tInd (wfΣ := wfΣ) right) as [mdecl' [idecl' [_ [declared' [consistent' walkR]]]]].
 destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) declared')
   (declared_inductive_to_gen (wfΣ := wfΣ) declared)) as [<- <-].
 pose proof (look := declared_minductive_to_gen (wfΣ := wfΣ) (proj1 declared)).
 pose proof (walkR' := ctx_inst_instances (wfΣ := wfΣ) look consistent' consistent
   (cmp_instance_sym _ _ instances) local (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) declared) walkR).
 destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) local declared consistent) as [hw _].
 assert (hw' : wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (ind_telescope mdecl idecl v))))
   by (rewrite List.rev_involutive; exact hw).
 destruct (untyped_telescope_walk wfΣ Γ (List.rev (ind_telescope mdecl idecl v)) [] [] [] args args' hw'
   (conv_subslet2_nil Γ) ltac:(rewrite subst_telescope_empty; exact walkL)
   ltac:(rewrite subst_telescope_empty; exact walkR') pairs) as [walk].
 rewrite subst_telescope_empty in walk.
 apply sq. refine (conversion_retype wfΣ _ left).
 eapply cumul_Ind; [exact local|exact declared|exact consistent|exact consistent'|exact instances|].
 exact (cumul_ctx_inst_impl walk (fun _ _ _ c => c.1)).
Qed.

Lemma constructor_nodes_conversion Γ i k v v' args args' A B
 (instances : cmp_universe_instance (compare_universe Σ Conv) v v')
 (pairs : All2 (untyped_convertible (Σ := Σ) Γ) args args')
 (left : typing Σ Γ (tConstruct i k v args) A) (right : typing Σ Γ (tConstruct i k v' args') B) :
 ∥ cumulSpec0 typing Σ Γ Conv (tConstruct i k v args) (tConstruct i k v' args') A ∥.
Proof.
 destruct (inversion_tConstruct (wfΣ := wfΣ) left) as [mdecl [idecl [cdecl [local [declared [consistent walkL]]]]]].
 destruct (inversion_tConstruct (wfΣ := wfΣ) right) as [mdecl' [idecl' [cdecl' [_ [declared' [consistent' walkR]]]]]].
 destruct (declared_constructor_inj (declared_constructor_to_gen (wfΣ := wfΣ) declared')
   (declared_constructor_to_gen (wfΣ := wfΣ) declared)) as [<- [<- ->]].
 pose proof (look := declared_minductive_to_gen (wfΣ := wfΣ) (proj1 (proj1 declared))).
 unfold cstr_telescope in walkR. rewrite <- subst_instance_app_ctx in walkR.
 pose proof (walkR' := ctx_inst_instances (wfΣ := wfΣ) look consistent' consistent
   (cmp_instance_sym _ _ instances) local (conv_boundary_cstr_telescope_decl (wfΣ := wfΣ) declared) walkR).
 rewrite subst_instance_app_ctx in walkR'.
 pose proof (hw := conv_boundary_cstr_telescope (wfΣ := wfΣ) local declared consistent).
 assert (hw' : wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (cstr_telescope i mdecl cdecl v))))
   by (rewrite List.rev_involutive; exact hw).
 destruct (untyped_telescope_walk wfΣ Γ (List.rev (cstr_telescope i mdecl cdecl v)) [] [] [] args args' hw'
   (conv_subslet2_nil Γ) ltac:(rewrite subst_telescope_empty; exact walkL)
   ltac:(rewrite subst_telescope_empty; exact walkR') pairs) as [walk].
 rewrite subst_telescope_empty in walk.
 apply sq. refine (conversion_retype wfΣ _ left).
 eapply cumul_Construct; [exact local|exact declared|exact consistent|exact consistent'|exact instances|].
 exact (cumul_ctx_inst_impl walk (fun _ _ _ c => c.1)).
Qed.

Lemma global_application_sound Γ' t' u' r :
 global_application t' || global_application u' = true ->
 under (Untyped.neutral_step declarations universes Γ' t' u') r -> neutral_sound (Σ := Σ) Γ' t' u' r.
Proof.
 intros global execution same Γ t u -> -> -> A B left right. subst r.
 unfold Untyped.neutral_step in execution.
 destruct (template_partial_shortcut (trans t) (trans u)) eqn:shortcut.
 { exact (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.template_partial_shortcut_sound
     wfΣ hInj hNorm t u Γ shortcut A B left right). }
 destruct (trans t) eqn:et; destruct (trans u) eqn:eu;
   try (apply under_ret_inv in execution; discriminate execution);
   try (cbn [global_application template_global_head orb] in global; discriminate global);
   cbn beta iota match in execution.
 - (* applications *)
   match type of execution with context [Nat.eqb ?a ?b] => destruct (Nat.eqb a b) eqn:lengths end;
     [|apply under_ret_inv in execution; discriminate execution].
   destruct t0; destruct t1; cbn [Untyped.global_heads] in execution;
     try (apply under_ret_inv in execution; discriminate execution);
     try (cbn [global_application template_global_head orb] in global; discriminate global).
   + (* inductives *)
     match type of execution with context [eqb ?a ?b] => destruct (eqb a b) eqn:names end;
       [|apply under_ret_inv in execution; discriminate execution].
     apply ReflectEq.eqb_eq in names. subst.
     match type of execution with context [template_instance_compare _ ?a ?b] =>
       destruct (template_instance_compare universes a b) as [[|]|] eqn:instances end;
       try (apply under_ret_inv in execution; discriminate execution).
     apply template_constraint_instance_accepts in instances.
     apply under_all_conv_true in execution.
     destruct (template_trans_inductive_inv wfΣ hInj left ltac:(rewrite et; reflexivity)) as [pargs [-> eargs]].
     destruct (template_trans_inductive_inv wfΣ hInj right ltac:(rewrite eu; reflexivity)) as [pargs' [-> eargs']].
     rewrite <- eargs, <- eargs' in execution. apply Forall2_map_inv in execution.
     refine (inductive_nodes_conversion Γ _ _ _ _ _ A B instances _ left right).
     apply Forall2_All2. eapply Forall2_impl; [exact execution|]. cbn. intros a b sound.
     exact (sound eq_refl Γ _ _ eq_refl eq_refl eq_refl).
   + (* constructors *)
     match type of execution with context [eqb ?a ?b && Nat.eqb ?k ?l] =>
       destruct (eqb a b) eqn:names; destruct (Nat.eqb k l) eqn:ks end;
       cbn [andb] in execution; try (apply under_ret_inv in execution; discriminate execution).
     apply ReflectEq.eqb_eq in names. apply Nat.eqb_eq in ks. subst.
     match type of execution with context [template_instance_compare _ ?a ?b] =>
       destruct (template_instance_compare universes a b) as [[|]|] eqn:instances end;
       try (apply under_ret_inv in execution; discriminate execution).
     apply template_constraint_instance_accepts in instances.
     apply under_all_conv_true in execution.
     destruct (template_trans_constructor_inv wfΣ hInj left ltac:(rewrite et; reflexivity)) as [pargs [-> eargs]].
     destruct (template_trans_constructor_inv wfΣ hInj right ltac:(rewrite eu; reflexivity)) as [pargs' [-> eargs']].
     rewrite <- eargs, <- eargs' in execution. apply Forall2_map_inv in execution.
     refine (constructor_nodes_conversion Γ _ _ _ _ _ _ A B instances _ left right).
     apply Forall2_All2. eapply Forall2_impl; [exact execution|]. cbn. intros a b sound.
     exact (sound eq_refl Γ _ _ eq_refl eq_refl eq_refl).
 - (* bare inductives *)
   apply under_ret_inv in execution.
   match type of execution with context [eqb ?a ?b] => destruct (eqb a b) eqn:names end; [|discriminate execution].
   apply ReflectEq.eqb_eq in names. subst. apply template_constraint_instance_accepts in execution.
   destruct (template_trans_inductive_inv wfΣ hInj left ltac:(rewrite et; reflexivity)) as [pargs [-> eargs]].
   destruct (template_trans_inductive_inv wfΣ hInj right ltac:(rewrite eu; reflexivity)) as [pargs' [-> eargs']].
   destruct pargs; [|discriminate eargs]. destruct pargs'; [|discriminate eargs'].
   exact (inductive_nodes_conversion Γ _ _ _ [] [] A B execution All2_nil left right).
 - (* bare constructors *)
   apply under_ret_inv in execution.
   match type of execution with context [eqb ?a ?b && Nat.eqb ?k ?l] =>
     destruct (eqb a b) eqn:names; destruct (Nat.eqb k l) eqn:ks end;
     cbn [andb] in execution; try discriminate execution.
   apply ReflectEq.eqb_eq in names. apply Nat.eqb_eq in ks. subst.
   apply template_constraint_instance_accepts in execution.
   destruct (template_trans_constructor_inv wfΣ hInj left ltac:(rewrite et; reflexivity)) as [pargs [-> eargs]].
   destruct (template_trans_constructor_inv wfΣ hInj right ltac:(rewrite eu; reflexivity)) as [pargs' [-> eargs']].
   destruct pargs; [|discriminate eargs]. destruct pargs'; [|discriminate eargs'].
   exact (constructor_nodes_conversion Γ _ _ _ _ [] [] A B execution All2_nil left right).
Qed.

Theorem neutral_step_sound
 (cases : untyped_case_soundness (Σ := Σ) (declarations := declarations)) Γ' t' u' r :
 under (Untyped.neutral_step declarations universes Γ' t' u') r -> neutral_sound (Σ := Σ) Γ' t' u' r.
Proof.
 intro execution. destruct (global_application t' || global_application u') eqn:global.
 { exact (global_application_sound _ _ _ _ global execution). }
 apply orb_false_iff in global. destruct global as [global global'].
 (* [global'] matters only for applications; keep it opaque until then. *)
 intros -> Γ t u -> -> ->.
 pose proof (original := execution).
 unfold Untyped.neutral_step in execution.
 destruct (template_partial_shortcut (trans t) (trans u)) eqn:shortcut.
 { exact (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.template_partial_shortcut_sound
     wfΣ hInj hNorm t u Γ shortcut). }
 destruct (trans t) eqn:et; destruct (trans u) eqn:eu;
   try (apply under_ret_inv in execution; discriminate execution);
   try discriminate global; try discriminate global'.
 all: cbn beta iota match in execution.
 - (* variables *)
   apply under_ret_inv in execution. injection execution as same. apply Nat.eqb_eq in same. subst.
   apply (template_erasure_structural_coherence wfΣ hInj hNorm t). congruence.
 - (* ordinary applications *)
   cbn in global, global'.
   rewrite (global_heads_none _ _ global global') in execution.
   match type of execution with context [Nat.eqb ?a ?b] => destruct (Nat.eqb a b) eqn:lengths end;
     [|apply under_ret_inv in execution; discriminate execution].
   apply under_and_then_true in execution as [heads arguments].
   apply under_neutral_true in heads. apply under_all_conv_true in arguments.
   intros A B left right.
   destruct (ordinary_application_origin left et global) as [nonemptyL [headL argsL]].
   destruct (ordinary_application_origin right eu global') as [nonemptyR [headR argsR]].
   rewrite <- (spine_mkApps t) in left |- *. rewrite <- (spine_mkApps u) in right |- *.
   refine (application_spine_conversion Γ _ _ _ _ _ _ A B left right).
   + exact (heads eq_refl Γ _ _ eq_refl (eq_sym headL) (eq_sym headR)).
   + apply Forall2_All2. rewrite <- argsL, <- argsR in arguments. apply Forall2_map_inv in arguments.
     eapply Forall2_impl; [exact arguments|]. cbn. intros a b sound.
     exact (sound eq_refl Γ _ _ eq_refl eq_refl eq_refl).
 - (* constants *)
   match type of execution with context [eqb ?a ?b] => destruct (eqb a b) eqn:names end;
     [|apply under_ret_inv in execution; discriminate execution].
   apply ReflectEq.eqb_eq in names. subst.
   apply under_ret_inv in execution. apply template_constraint_instance_accepts in execution.
   apply trans_const_inv in et, eu. subst t u.
   intros A B left right.
   destruct (inversion_tConst (wfΣ := wfΣ) left) as [decl [local [declared consistent]]].
   destruct (const_node_data (sq wfΣ) declared (sq right)) as [[_ consistent']].
   apply sq. eapply (conversion_retype wfΣ); [|exact left].
   eapply cumul_Const; [exact local|exact declared|exact consistent|exact consistent'|exact execution].
 - (* matches *)
   match type of execution with context [eqb ?a ?b] => destruct (eqb a b) eqn:names end;
     [|apply under_ret_inv in execution; discriminate execution].
   apply ReflectEq.eqb_eq in names. subst.
   destruct (case_step_facts _ _ _ _ _ _ _ _ execution) as [md [id facts]].
   exact (cases _ _ _ _ _ _ _ _ _ _ facts eq_refl Γ t u eq_refl (eq_sym et) (eq_sym eu)).
 - (* projections *)
   match type of execution with context [eqb ?a ?b] => destruct (eqb a b) eqn:names end;
     [|apply under_ret_inv in execution; discriminate execution].
   apply ReflectEq.eqb_eq in names. subst.
   apply under_neutral_true in execution.
   destruct (trans_proj_inv _ _ _ et) as (v & pars & s & c & -> & <-).
   destruct (trans_proj_inv _ _ _ eu) as (v' & pars' & s' & c' & -> & <-).
   apply (template_projection_heterogeneous_conversion wfΣ hInj).
   exact (execution eq_refl Γ _ _ eq_refl eq_refl eq_refl).
 - (* fixpoints *)
   exact (fix_sound wfΣ hInj hNorm _ _ _ _ _ _ original eq_refl Γ t u eq_refl (eq_sym et) (eq_sym eu)).
 - (* cofixpoints *)
   exact (cofix_sound wfΣ hInj hNorm _ _ _ _ _ _ original eq_refl Γ t u eq_refl (eq_sym et) (eq_sym eu)).
 (* Scalar literals are convertible exactly when they are the same literal. *)
 - apply under_ret_inv in execution. injection execution as same.
   apply ReflectEq.eqb_eq in same. subst.
   apply (template_erasure_structural_coherence wfΣ hInj hNorm t). congruence.
 - apply under_ret_inv in execution. injection execution as same.
   apply ReflectEq.eqb_eq in same. subst.
   apply (template_erasure_structural_coherence wfΣ hInj hNorm t). congruence.
 - apply under_ret_inv in execution. injection execution as same.
   apply ReflectEq.eqb_eq in same. subst.
   apply (template_erasure_structural_coherence wfΣ hInj hNorm t). congruence.
 - (* arrays *)
   apply under_and_then_true in execution as [universe execution].
   apply under_and_then_true in execution as [types execution].
   apply under_and_then_true in execution as [defaults values].
   apply under_ret_inv in universe. apply template_constraint_instance_accepts in universe.
   apply under_conv_true in types. apply under_conv_true in defaults. apply under_all_conv_true in values.
   destruct (trans_array_inv _ _ _ _ _ et) as (a & -> & <- & <- & <- & <-).
   destruct (trans_array_inv _ _ _ _ _ eu) as (a' & -> & <- & <- & <- & <-).
   intros A B left right.
   destruct (prim_typing_hyps_of left) as (c & cd & hc & hd & hinv & hyps).
   destruct (prim_typing_hyps_of right) as (c' & cd' & hc' & hd' & hinv' & hyps').
   pose proof (hyps0 := hyps). pose proof (hyps0' := hyps').
   depelim hyps0. depelim hyps0'.
   destruct (types eq_refl Γ _ _ eq_refl eq_refl eq_refl _ _ hty hty0 (inr (_; _; (eq_refl, eq_refl)))) as [convT].
   destruct (defaults eq_refl Γ _ _ eq_refl eq_refl eq_refl _ _ hdef hdef0 (inl (_; convT))) as [convD].
   assert (vals : ∥ All2 (fun x y => cumulSpec0 typing Σ Γ Conv x y a.(array_type))
     a.(array_value) a'.(array_value) ∥).
   { apply Forall2_map_inv in values. apply Forall2_All2 in values.
     clear -values hvalue hvalue0 convT.
     induction values as [|x y xs ys sound rest IH] in hvalue, hvalue0 |- *.
     { exact (sq All2_nil). }
     depelim hvalue. depelim hvalue0.
     destruct (sound eq_refl Γ _ _ eq_refl eq_refl eq_refl _ _ t t0 (inl (_; convT))) as [conv].
     destruct (IH hvalue hvalue0) as [rest']. exact (sq (All2_cons conv rest')). }
   destruct vals as [vals].
   apply sq. eapply (conversion_retype wfΣ); [|exact left].
   eapply (cumul_Prim typing Σ Γ Conv _ _ c cd (typing_wf_local left) hc hd hinv hyps hyps').
   constructor.
   + inversion universe; subst; assumption.
   + exact convT.
   + exact convD.
   + exact vals.
Qed.
End Neutral.
