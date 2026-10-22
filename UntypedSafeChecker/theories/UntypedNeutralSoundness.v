(* Distributed under the terms of the MIT license. *)
(** Soundness of the neutral step of the one-context checker: two weak head
    normal forms with the same rigid head and pairwise related components are
    convertible at any of their types. Variables, constants, projections and
    ordinary applications are proved here; saturated global nodes, matches and
    recursive blocks are collected in [untyped_neutral_obligations]. *)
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
  UntypedConversionSoundness.
From Partial Require Import Util Partial PFix.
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
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation under := (returns_under declarations universes (sound_request (Σ := Σ))).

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

(** The neutral shapes not treated here. *)
Record untyped_neutral_obligations := {
 obligation_global : forall Γ t u r, global_application t || global_application u = true ->
   under (Untyped.neutral_step declarations universes Γ t u) r -> neutral_sound (Σ := Σ) Γ t u r;
 obligation_case : forall Γ ci p c brs ci' p' c' brs' r,
   under (Untyped.neutral_step declarations universes Γ (Ast.tCase ci p c brs) (Ast.tCase ci' p' c' brs')) r ->
   neutral_sound (Σ := Σ) Γ (Ast.tCase ci p c brs) (Ast.tCase ci' p' c' brs') r;
 obligation_fix : forall Γ ds k es l r,
   under (Untyped.neutral_step declarations universes Γ (Ast.tFix ds k) (Ast.tFix es l)) r ->
   neutral_sound (Σ := Σ) Γ (Ast.tFix ds k) (Ast.tFix es l) r;
 obligation_cofix : forall Γ ds k es l r,
   under (Untyped.neutral_step declarations universes Γ (Ast.tCoFix ds k) (Ast.tCoFix es l)) r ->
   neutral_sound (Σ := Σ) Γ (Ast.tCoFix ds k) (Ast.tCoFix es l) r }.

Theorem neutral_step_sound (ob : untyped_neutral_obligations) Γ' t' u' r :
 under (Untyped.neutral_step declarations universes Γ' t' u') r -> neutral_sound (Σ := Σ) Γ' t' u' r.
Proof.
 intro execution. destruct (global_application t' || global_application u') eqn:global.
 { exact (ob.(obligation_global) _ _ _ _ global execution). }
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
   exact (ob.(obligation_case) _ _ _ _ _ _ _ _ _ _ original eq_refl Γ t u eq_refl (eq_sym et) (eq_sym eu)).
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
   exact (ob.(obligation_fix) _ _ _ _ _ _ original eq_refl Γ t u eq_refl (eq_sym et) (eq_sym eu)).
 - (* cofixpoints *)
   exact (ob.(obligation_cofix) _ _ _ _ _ _ original eq_refl Γ t u eq_refl (eq_sym et) (eq_sym eu)).
Qed.
End Neutral.
