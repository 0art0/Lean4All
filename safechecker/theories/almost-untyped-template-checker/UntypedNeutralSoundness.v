From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
(* Distributed under the terms of the MIT license. *)
(** Soundness of the neutral step of the one-context checker: two weak head
    normal forms with the same rigid head and pairwise related components are
    convertible at any of their types. Variables, constants, projections and
    ordinary applications are proved here; saturated global nodes, matches and
    recursive blocks are proved in [UntypedCaseAssembly] and [UntypedFixSoundness]. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionSimulations TemplateConversionVerdicts TemplateConversionAgreements TemplateConversionSplitNeutrals TemplateCheckCompleteness PCUICConversionCongruence.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedSpineNormal UntypedRecordSoundness UntypedCaseSoundness UntypedFixSoundness.
From MetaRocq.PCUIC Require PCUICWfUniverses.
From MetaRocq.PCUIC Require Import PCUICGlobalEnv PCUICEquality PCUICConversionBoundary PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction PCUICChainCollapse.
From MetaRocq.SafeChecker Require PCUICSafeConversionElChains PCUICSafeConversionNodeWalk TemplateCheckCompleteness.
From MetaRocq.PCUIC Require PCUICConversionChain PCUICLiftTower PCUICEraseAnnotations.
From MetaRocq.PCUIC.Conversion Require PCUICTowerNormal.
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
 destruct t; try discriminate. cbn. match goal with |- context [spine ?f] => destruct (spine f) as [h args] end. cbn.
 intros _ empty. destruct args; discriminate.
Qed.

(** The head of the spine is the head through the applications. *)
Lemma spine_app_head t : (spine t).1 = app_head t.
Proof. induction t; try reflexivity. cbn. destruct (spine t3). exact IHt3. Qed.

Lemma app_head_app_head t : app_head (app_head t) = app_head t.
Proof. induction t; try reflexivity. exact IHt3. Qed.

Lemma plain_app_head t : plain t -> plain (app_head t).
Proof. unfold plain. rewrite app_head_app_head. exact (fun h => h). Qed.

Lemma spine_plain_strip_up t : spine_plain t -> spine_plain (strip_up t).
Proof.
 unfold spine_plain.
 assert (e : strip_up (strip_up t) = strip_up t) by (induction t; try reflexivity; exact IHt).
 rewrite e. exact (fun h => h).
Qed.

(** ** Origins of Template shapes

    The readers take a plain source: an arity lift at the head of the spine
    is erased by [trans], so the Template node would not show it. *)

Lemma trans_rel_inv t i : spine_plain t -> trans t = Ast.tRel i -> strip_up t = tRel i.
Proof.
 unfold spine_plain, plain.
 induction t; cbn; intro pl; try discriminate; try (now intros [= ->]).
 - exact (IHt pl).
 - match goal with |- context [trans ?f] => destruct (trans f) end; discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - destruct prim as [tag value]. destruct value; discriminate.
 - contradiction.
Qed.

Lemma trans_array_inv t u xs d A : spine_plain t -> trans t = Ast.tArray u xs d A ->
 ∑ a, (strip_up t = tPrim (primArray; primArrayModel a)) × (a.(array_universe) = u)
  × (map trans a.(array_value) = xs) × (trans a.(array_default) = d) × (trans a.(array_type) = A).
Proof.
 unfold spine_plain, plain.
 induction t; cbn; intro pl; try discriminate.
 - exact (IHt pl).
 - match goal with |- context [trans ?f] => destruct (trans f) end; discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - destruct prim as [tag value]. destruct value; try discriminate.
   intros e. injection e as <- <- <- <-. exists a. repeat split.
 - contradiction.
Qed.

Lemma trans_const_inv t c u : spine_plain t -> trans t = Ast.tConst c u -> strip_up t = tConst c u.
Proof.
 unfold spine_plain, plain.
 induction t; cbn; intro pl; try discriminate; try (now intros [= -> ->]).
 - exact (IHt pl).
 - match goal with |- context [trans ?f] => destruct (trans f) end; discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - destruct prim as [tag value]. destruct value; discriminate.
 - contradiction.
Qed.

Lemma trans_proj_inv t p c' : spine_plain t -> trans t = Ast.tProj p c' ->
 ∑ u pars s c, (strip_up t = tProj p u pars s c) × (trans c = c').
Proof.
 unfold spine_plain, plain.
 induction t; cbn; intro pl; try discriminate.
 - exact (IHt pl).
 - match goal with |- context [trans ?f] => destruct (trans f) end; discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - intros [= -> <-]. do 4 eexists. split; reflexivity.
 - destruct prim as [tag value]. destruct value; discriminate.
 - contradiction.
Qed.

Lemma trans_scalar_inv t a : spine_plain t -> trans t = a ->
 match a with Ast.tInt _ | Ast.tFloat _ | Ast.tString _ => True | _ => False end ->
 ∑ p, (strip_up t = tPrim p) × (trans (tPrim p) = a).
Proof.
 unfold spine_plain, plain.
 intros pl e; subst a. induction t; cbn [strip_up trans]; intros h; cbn in h, pl; try contradiction.
 all: try exact (IHt pl h).
 all: try (destruct args; cbn in h; contradiction).
 all: try (match type of h with context [trans ?f] => destruct (trans f) end; cbn in h; contradiction).
 all: try (destruct prim as [tag value]; destruct value; cbn in h; contradiction).
 all: eexists; split; reflexivity.
Qed.

(** Two scalar literals with the same erasure are the same literal. *)
Lemma trans_scalar_same t u : spine_plain t -> spine_plain u -> trans t = trans u ->
 match trans t with Ast.tInt _ | Ast.tFloat _ | Ast.tString _ => True | _ => False end ->
 strip_up t = strip_up u.
Proof.
 intros plT plU e h. destruct (trans_scalar_inv t _ plT eq_refl h) as [p [-> ep]].
 rewrite e in h. destruct (trans_scalar_inv u _ plU eq_refl h) as [p' [-> ep']].
 rewrite <- e, <- ep in ep'. rewrite <- e, <- ep in h. clear -ep' h.
 destruct p as [tag v], p' as [tag' v']. destruct v, v'; cbn in ep', h; try discriminate; try contradiction;
   injection ep' as ->; reflexivity.
Qed.

Section Neutral.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
  .
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).
Local Abbreviation under := (returns_under declarations universes (sound_request (Σ := Σ) (declarations := declarations))).

(** Lifts are erased, and below them a typed term stays typed. *)
Lemma trans_strip_up_eq t : trans (strip_up t) = trans t.
Proof. induction t; cbn [strip_up trans]; try reflexivity. exact IHt. Qed.

Lemma strip_up_not_up t : match strip_up t with tUp _ _ _ => False | _ => True end.
Proof. induction t; cbn [strip_up]; try exact I. exact IHt. Qed.

Lemma strip_up_typing {Γ t T} : Σ ⨾ Γ ⊢ t : T -> ∑ T', Σ ⨾ Γ ⊢ strip_up t : T'.
Proof.
 induction t in T |- *; intros typed; try exact (T; typed).
 cbn [strip_up]. exact (IHt _ (fst (PCUICConversionBoundary.inversion_tUp typed))).
Qed.

(** A lift is typed at a sort, never at a product ([up_not_prod]) or an
    inductive type. *)
Local Abbreviation up_not_prod := (UntypedSpineNormal.up_not_prod wfΣ hNorm hInj).

(** The head of a typed application is not a lift: it has a product type. *)
Lemma spine_head_unlifted {t Γ T} : Σ ⨾ Γ ⊢ t : T -> (spine t).2 <> [] ->
 strip_up (spine t).1 = (spine t).1.
Proof.
 induction t in Γ, T |- *; intros h app; try (exfalso; apply app; reflexivity).
 destruct (PCUICAlphaAdmissible.inversion_tApp h) as (_ & _ & hf & _).
 destruct (isApp t3) eqn:ia.
 - specialize (IHt3 _ _ hf (spine_nonempty _ ia)). cbn. destruct (spine t3). exact IHt3.
 - destruct t3; try discriminate ia; cbn; try reflexivity. exfalso; exact (up_not_prod hf).
Qed.

Lemma up_not_ind {Γ s s' X i u l} :
 Σ ⨾ Γ ⊢ tUp s s' X : tInd i u l -> False.
Proof.
 intro h. destruct (inversion_tUp h) as [hX [w l']].
 pose proof (ch := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ h (type_Up _ _ _ _ _ hX w l')).
 destruct (annotated_typing_boundary (wfΣ := wfΣ) h) as [r hr].
 pose proof (la := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj hr
   ltac:(apply TypingCertificates.dn_whnf_ind) ltac:(apply TypingCertificates.dn_whnf_sort) ch).
 depelim la.
 2: { cbn in *. discriminate. }
 cbn in c.
 pose proof (PCUICAnnotatedCumulTyping.conv_typing wfΣ Γ  _ _ _ c) as [t0 t1].
 pose proof (hInj Γ _ _ _ _ _ ltac:(apply TypingCertificates.dn_whnf_ind) ltac:(apply TypingCertificates.dn_whnf_sort) t0 t1 c) as ag.
 depelim ag.
 - eapply PCUICChainCollapse.certified_whne_not_sort; eassumption.
 - match goal with l : PCUICNormalInjectivity.lift_pair _ _ _ _ |- _ => depelim l end.
Qed.

(** The subject of a typed projection is not a lift: it has an inductive type. *)
Lemma proj_subject_unlifted {Γ p u pars s c T} :
 Σ ⨾ Γ ⊢ tProj p u pars s c : T -> strip_up c = c.
Proof.
 intros h. destruct (PCUICAlphaAdmissible.inversion_tProj h) as (md & id & cd & pd & _ & _ & hc & _).
 destruct c; try reflexivity. exfalso. exact (up_not_ind hc).
Qed.

(** A term at an inductive type is plain: a spine over an arity lift has an
    arity as its type. *)
Lemma ind_typed_plain {Γ c i u l} : Σ ⨾ Γ ⊢ c : tInd i u l -> plain c.
Proof.
 intro h. unfold plain. rewrite <- spine_app_head.
 rewrite <- (spine_mkApps c) in h.
 destruct (spine c).1 eqn:eh; try exact I.
 exact (TemplateConversionSimulation.typed_arity_lift_spine_not_inductive wfΣ hInj hNorm h
   (PCUICConversionChain.chain_nil _ _ _)).
Qed.

Lemma ind_typed_spine_plain {Γ c i u l} : Σ ⨾ Γ ⊢ c : tInd i u l -> spine_plain c.
Proof.
 intro h. unfold spine_plain.
 assert (e : strip_up c = c) by (destruct c; try reflexivity; exfalso; exact (up_not_ind h)).
 rewrite e. exact (ind_typed_plain h).
Qed.

(** The Template stuck test sees the stuck shape below the lifts. *)
Lemma untyped_stuck_app1 x y : Untyped.untyped_stuck (Ast.mkApps x [y]) = Untyped.untyped_stuck x.
Proof. destruct x; reflexivity. Qed.

Lemma stuck_strip_up {Γ t T} : Σ ⨾ Γ ⊢ t : T -> spine_plain t -> Untyped.untyped_stuck (trans t) = true ->
 TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts.template_stuck_shape (strip_up t) = true.
Proof.
 revert Γ T. induction t; intros Γ T h pl st; cbn [trans strip_up] in st |- *; try discriminate; try reflexivity.
 all: try (destruct (map trans _); discriminate).
 all: try (destruct (inversion_tUp h) as [hX _]; exact (IHt _ _ hX pl st)).
 all: try (destruct (PCUICAlphaAdmissible.inversion_tApp h) as (_ & _ & hf & _); cbn;
   rewrite untyped_stuck_app1 in st;
   assert (pl3 : spine_plain t3)
     by (destruct t3; try exact pl; exfalso; exact (up_not_prod hf));
   specialize (IHt3 _ _ hf pl3 st);
   destruct t3; try exact IHt3; exfalso; exact (up_not_prod hf)).
 all: try (destruct (PCUICAlphaAdmissible.inversion_tProj h) as (md & id & cd & pd & _ & _ & hc & _); cbn;
   specialize (IHt _ _ hc (ind_typed_spine_plain hc) st);
   destruct t; try exact IHt; exfalso; exact (up_not_ind hc)).
 all: try (destruct prim as [tag value]; destruct value; discriminate).
 exfalso. exact pl.
Qed.

Lemma strip_up_strip_up t : strip_up (strip_up t) = strip_up t.
Proof. induction t; try reflexivity. exact IHt. Qed.

(** The neutral shortcut, taken between stuck terms only, is a conversion of
    the terms below their lifts. *)
Lemma stuck_shortcut_sound {Γ t u} (plT : spine_plain t) (plU : spine_plain u) :
 template_partial_shortcut (trans t) (trans u) && Untyped.untyped_stuck (trans t) && Untyped.untyped_stuck (trans u) = true ->
 template_heterogeneous_conversion Σ Γ (strip_up t) (strip_up u).
Proof.
 intros accepted. apply andb_true_iff in accepted. destruct accepted as [accepted stuckR]. apply andb_true_iff in accepted. destruct accepted as [accepted stuckL].
 intros A B left right.
 rewrite <- (trans_strip_up_eq t) in accepted, stuckL.
 rewrite <- (trans_strip_up_eq u) in accepted, stuckR.
 pose proof (sL := stuck_strip_up left (spine_plain_strip_up _ plT) stuckL).
 pose proof (sR := stuck_strip_up right (spine_plain_strip_up _ plU) stuckR).
 rewrite strip_up_strip_up in sL, sR.
 exact (TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts.template_stuck_shortcut_conversion
   wfΣ hInj hHeads hNorm hComparison (strip_up t) (strip_up u) sL sR accepted Γ A B left right).
Qed.

(** A term is heterogeneously convertible to itself. *)
Lemma same_heterogeneous {Γ t} : template_heterogeneous_conversion Σ Γ t t.
Proof.
 intros A B left right.
 exact (template_erasure_structural_coherence wfΣ hInj hHeads hNorm hComparison eq_refl left right
   (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ left right)).
Qed.

(** A typed ordinary application is, below its lifts, the translation of its
    spine. *)
Lemma ordinary_application_origin {Γ t0 T0 f xs} (typed0 : Σ ⨾ Γ ⊢ t0 : T0) (pl : spine_plain t0)
 (erased : trans t0 = Ast.tApp f xs) (ordinary : template_global_head f = false) :
 ((spine (strip_up t0)).2 <> []) × (trans (spine (strip_up t0)).1 = f) ×
 (map (fun a => trans a.(aa_arg)) (spine (strip_up t0)).2 = xs).
Proof.
 destruct (strip_up_typing typed0) as [T typed].
 rewrite <- trans_strip_up_eq in erased.
 pose proof (unlifted := strip_up_not_up t0).
 unfold spine_plain, plain in pl. rewrite <- spine_app_head in pl.
 remember (strip_up t0) as t eqn:et. clear et typed0.
 assert (unlifted' : match t with tUp _ _ _ | tUpA _ _ _ => False | _ => True end)
   by (destruct t; try exact I; [exact unlifted|exact pl]).
 pose proof (origin := template_source_application_origin_unlifted wfΣ hInj hNorm typed unlifted').
 rewrite erased in origin. cbn in origin. rewrite ordinary in origin. cbn in origin.
 pose proof (nonempty := spine_nonempty t (eq_sym origin)).
 pose proof (not_app := spine_head t).
 rewrite <- (spine_mkApps t) in typed, erased.
 pose proof (no_prefix := template_application_spine_no_prefix wfΣ hInj hNorm nonempty typed pl).
 rewrite (template_trans_application_spine _ _ not_app no_prefix nonempty) in erased.
 injection erased as <- <-. repeat split; assumption.
Qed.

(** Congruence for a spine whose heads are related heterogeneously and whose
    arguments are related at convertible types. *)
Lemma application_spine_conversion_with Γ h k args args'
 (related : term -> term -> Prop)
 (convert_related : forall a b, related a b -> forall A B,
   Σ ⨾ Γ ⊢ a : A -> Σ ⨾ Γ ⊢ b : B -> PCUICConversionChain.Chain Σ Γ A B ->
   ∥ Σ ⨾ Γ ⊢ a ≡ b : A ∥)
 (heads : template_heterogeneous_conversion Σ Γ h k)
 (arguments : All2 (fun a b => related a.(aa_arg) b.(aa_arg)) args args') :
 template_heterogeneous_conversion Σ Γ (mkApps h args) (mkApps k args').
Proof.
 induction arguments as [|a b args args' pair _ ih] in h, k, heads |- *; [exact heads|].
 cbn [mkApps]. apply ih. clear ih. intros T U left right. unfold mkApp in left, right.
 pose proof (headL := annotated_app_head left). pose proof (headR := annotated_app_head right).
 destruct (heads _ _ headL headR) as [head_conversion].
 pose proof (products := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _
   (PCUICAnnotatedCumulTyping.conv_typing wfΣ _  _ _ _ head_conversion).2 headR).
 destruct (annotated_typing_boundary (wfΣ := wfΣ) headL) as [s old_product].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) headR) as [s' new_product].
 destruct (PCUICSafeConversionElChains.chain_products_domains wfΣ hNorm hInj old_product new_product products)
   as [_ [_ domains]].
 destruct (convert_related _ _ pair _ _
   (annotated_app_argument left) (annotated_app_argument right) domains) as [argument_conversion].
 apply sq. exact (conversion_retype wfΣ
   (TemplateCheckCompleteness.reconstructed_application_conversion wfΣ hInj hNorm
     head_conversion argument_conversion headR) left).
Qed.

Lemma application_spine_conversion Γ h k args args'
 (heads : template_heterogeneous_conversion Σ Γ h k)
 (arguments : All2 (fun a b => untyped_convertible (Σ := Σ) Γ a.(aa_arg) b.(aa_arg)) args args') :
 template_heterogeneous_conversion Σ Γ (mkApps h args) (mkApps k args').
Proof.
 eapply application_spine_conversion_with; [|exact heads|exact arguments].
 intros a b related A B left right domains.
 exact (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison related left right domains).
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
    arguments pairwise, and the telescope walk [conv_Ind] and
    [conv_Construct] ask for is rebuilt from the pairwise conversions. *)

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
 (left : Σ ⨾ Γ ⊢ tInd i v args : A) (right : Σ ⨾ Γ ⊢ tInd i v' args' : B) :
 ∥ Σ ⨾ Γ ⊢ tInd i v args ≡ tInd i v' args' : A ∥.
Proof.
 destruct (inversion_tInd left) as [mdecl [idecl [local [declared [consistent walkL]]]]].
 destruct (inversion_tInd right) as [mdecl' [idecl' [_ [declared' [consistent' walkR]]]]].
 destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) declared')
   (declared_inductive_to_gen (wfΣ := wfΣ) declared)) as [<- <-].
 pose proof (look := declared_minductive_to_gen (wfΣ := wfΣ) (proj1 declared)).
 pose proof (walkR' := ctx_inst_instances (wfΣ := wfΣ) look consistent' consistent
   (cmp_instance_sym _ _ instances) local (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) declared) walkR).
 destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) local declared consistent) as [hw _].
 assert (hw' : wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (ind_telescope mdecl idecl v))))
   by (rewrite List.rev_involutive; exact hw).
 destruct (untyped_telescope_walk wfΣ hInj hHeads hNorm hComparison Γ (List.rev (ind_telescope mdecl idecl v)) [] [] [] args args' hw'
   (conv_subslet2_nil Γ) ltac:(rewrite subst_telescope_empty; exact walkL)
   ltac:(rewrite subst_telescope_empty; exact walkR') pairs) as [walk].
 rewrite subst_telescope_empty in walk.
 apply sq. refine (conversion_retype wfΣ _ left).
 eapply conv_Ind; [exact local|exact declared|exact consistent|exact consistent'|exact instances|].
 exact (conv_ctx_inst_impl walk (fun _ _ _ c => c.1)).
Qed.

Lemma constructor_nodes_conversion Γ i k v v' args args' A B
 (instances : cmp_universe_instance (compare_universe Σ Conv) v v')
 (pairs : All2 (untyped_convertible (Σ := Σ) Γ) args args')
 (left : Σ ⨾ Γ ⊢ tConstruct i k v args : A) (right : Σ ⨾ Γ ⊢ tConstruct i k v' args' : B) :
 ∥ Σ ⨾ Γ ⊢ tConstruct i k v args ≡ tConstruct i k v' args' : A ∥.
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
 destruct (untyped_telescope_walk wfΣ hInj hHeads hNorm hComparison Γ (List.rev (cstr_telescope i mdecl cdecl v)) [] [] [] args args' hw'
   (conv_subslet2_nil Γ) ltac:(rewrite subst_telescope_empty; exact walkL)
   ltac:(rewrite subst_telescope_empty; exact walkR') pairs) as [walk].
 rewrite subst_telescope_empty in walk.
 apply sq. refine (conversion_retype wfΣ _ left).
 eapply conv_Construct; [exact local|exact declared|exact consistent|exact consistent'|exact instances|].
 exact (conv_ctx_inst_impl walk (fun _ _ _ c => c.1)).
Qed.

(** A heterogeneous conversion is a neutral conversion. *)
Lemma heterogeneous_neutral {Γ x y} : template_heterogeneous_conversion Σ Γ x y ->
 neutral_convertible (Σ := Σ) Γ x y.
Proof.
 intro h. destruct x; cbn [neutral_convertible]; try exact h; try split; try (intros; exact h).
 all: apply (convertible_of_joins wfΣ hInj hHeads hNorm hComparison); intros A B left right;
   destruct (h A B left right) as [c]; exact (conversion_join wfΣ c A B left right).
Qed.

(** ** The walk of a movable telescope

    The arguments of two nodes of a movable block, compared pairwise by
    [untyped_convertible], give the entry by entry goal of the PCUIC node
    walk: a sort entry by the [Chain] the two sorts carry, an arity entry by
    the eta bodies, an ordinary entry by a conversion at the left type
    (TO_REVIEW note 163). *)
Lemma untyped_movable_walk Γ u u' (wfl : wf_local Σ Γ) tel : forall pre s s' args args',
 movable_tel pre tel = true -> PCUICSafeConversionNodeWalk.walk_inv (Σ := Σ) Γ pre s s' ->
 ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel@[u]) ->
 ctx_inst (typing Σ) Γ args' (subst_telescope s' 0 tel@[u']) ->
 All2 (untyped_convertible (Σ := Σ) Γ) args args' ->
 ∥ PCUICSafeConversionElChains.args_goal (Σ := Σ) Γ u u' s s' tel args args' ∥.
Proof.
 induction tel as [|d tel ih]; intros pre s s' args args' mov inv typed typed' pairs.
 - cbn in typed, typed'. depelim typed. depelim typed'. exact (sq (PCUICSafeConversionElChains.args_goal_nil Γ u u' s s')).
 - destruct (PCUICSafeConversionNodeWalk.movable_cons_inv mov) as [[nobody hm] mov'].
   destruct d as [na [b|] ty sd]; cbn in nobody; [discriminate nobody|]. cbn [decl_type] in hm, mov'.
   cbn [subst_instance subst_instance_context map_context_su List.map map_decl_su] in typed, typed'.
   rewrite !PCUICContextSubst.subst_telescope_cons in typed, typed'. cbn [map_decl decl_body decl_type] in typed, typed'.
   depelim typed. depelim typed'. depelim pairs.
   rewrite telescope_cons_subst in typed, typed'.
   change (map (map_decl_su (subst_instance u) (subst_instance u)) tel) with (subst_instance u tel) in typed.
   change (map (map_decl_su (subst_instance u') (subst_instance u')) tel) with (subst_instance u' tel) in typed'.
   cbn [decl_type map_decl_su] in t0, t1.
   rename t0 into left, t1 into right, u0 into pair.
   change (typing Σ Γ i (subst0 s (subst_instance u ty))) in left.
   change (typing Σ Γ i0 (subst0 s' (subst_instance u' ty))) in right.
   destruct (typed_sort wfΣ left) as [U hT].
   destruct (typed_sort wfΣ right) as [U' hT'].
   assert (entry : ∥ PCUICSafeConversionElChains.entry_goal (Σ := Σ) Γ u u' s s' ty i i0 ∥ ×
     PCUICSafeConversionNodeWalk.walk_inv (Σ := Σ) Γ (PCUICEraseAnnotations.erase_annotations ty :: pre) (i :: s) (i0 :: s')).
   { destruct (PCUICSafeConversionNodeWalk.entry_kind ty)
       as [[[l e]|[na0 [sA [sB [D [C [j [l [e [eD eC]]]]]]]]]]|other].
     - pose proof (eL := PCUICTowerNormal.up_core_subst_inst_sort _ s 0 u _ e).
       pose proof (eR := PCUICTowerNormal.up_core_subst_inst_sort _ s' 0 u' _ e).
       pose proof (lL := PCUICLiftTower.tower_lower hT left). rewrite eL in lL.
       pose proof (lR := PCUICLiftTower.tower_lower hT' right). rewrite eR in lR.
       pose proof (ch := pair _ _ lL lR (inl (inr (_; _; (eq_refl, eq_refl))))). cbn [comparable_join] in ch.
       split.
       + exact (PCUICSafeConversionNodeWalk.walk_sort_goal (sq wfΣ) Γ u u' (d := vass na sd ty) e ch).
       + rewrite (PCUICSafeConversionNodeWalk.kind_sort_erased e). exact (PCUICSafeConversionNodeWalk.walk_inv_sort Γ inv ch).
     - destruct (PCUICSafeConversionNodeWalk.arity_entry_bound (d := vass na sd ty) mov e eD eC) as [lA hj].
       destruct (inv j lA hj) as [x [x' [ex [ex' [ch]]]]].
       pose proof (cL := PCUICSafeConversionNodeWalk.tower_domain_chain (Σ := Σ) s u x _ eD ex
         (PCUICSafeConversionNodeWalk.tower_product_domain s u _ e hT)).
       pose proof (cR := PCUICSafeConversionNodeWalk.tower_domain_chain (Σ := Σ) s' u' x' _ eD ex'
         (PCUICSafeConversionNodeWalk.tower_product_domain s' u' _ e hT')).
       pose proof (eT := PCUICTowerNormal.up_core_subst_inst_prod _ s 0 u _ _ _ _ _ e).
       pose proof (eCs := PCUICTowerNormal.up_core_subst_inst_sort _ s 1 u _ eC).
       pose proof (eT' := PCUICTowerNormal.up_core_subst_inst_prod _ s' 0 u' _ _ _ _ _ e).
       pose proof (eCs' := PCUICTowerNormal.up_core_subst_inst_sort _ s' 1 u' _ eC).
       pose proof (dom := PCUICConversionChain.chain_trans cL (PCUICConversionChain.chain_trans ch (PCUICConversionChain.chain_sym cR))).
       pose (cmp := inr (_; (_; (_; (_; (_; (_; (_; (_; (_; (_; (_; (_; ((((eT, eCs), eT'), eCs'), dom))))))))))))) : comparable_types (Σ := Σ) Γ (subst0 s (subst_instance u ty)) (subst0 s' (subst_instance u' ty))).
       pose proof (body := pair _ _ left right cmp).
       cbn [comparable_join cmp] in body.
       assert (hjs : j < #|s|) by (apply nth_error_Some; congruence).
       assert (hjs' : j < #|s'|) by (apply nth_error_Some; congruence).
       split.
       + exact (PCUICSafeConversionNodeWalk.walk_arity_goal (sq wfΣ) Γ u u' (d := vass na sd ty) e eD eC hjs hjs' body).
       + apply PCUICSafeConversionNodeWalk.walk_inv_other; [|exact inv].
         destruct (PCUICSafeConversionNodeWalk.kind_arity_erased e eD eC) as [n0 [a0 [b0 ee]]]. rewrite ee. discriminate.
     - destruct (PCUICSafeConversionNodeWalk.other_retype (sq wfΣ) (sq hNorm) (sq hInj) Γ Γ u u'
         (sq (PCUICSafeConversionElChains.ctx_moves_refl wfl)) hm other inv (sq hT) (sq hT') (sq right)) as [right0].
       destruct (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison pair left right0
         (PCUICConversionChain.chain_nil _ _ _)) as [cv].
       split.
       + exact (sq (PCUICSafeConversionElChains.entry_goal_other wfΣ other left cv)).
       + exact (PCUICSafeConversionNodeWalk.walk_inv_other Γ
           (PCUICSafeConversionNodeWalk.other_not_sort (sq wfΣ) (sq hNorm) (sq hInj) Γ u other (sq hT)) inv). }
   destruct entry as [[goal] inv'].
   destruct (ih _ _ _ _ _ mov' inv' typed typed' pairs) as [rest].
   exact (sq (PCUICSafeConversionElChains.args_goal_cons (d := vass na sd ty) goal rest)).
Qed.

Lemma neutral_of_typed_head {Γ x y} :
 (forall A, Σ ⨾ Γ ⊢ x : A -> neutral_convertible (Σ := Σ) Γ x y) -> neutral_convertible (Σ := Σ) Γ x y.
Proof.
 intro h. destruct x; cbn [neutral_convertible] in h |- *;
   try (intros zA zB zl zr; apply (h zA zl zA zB zl zr)).
 split.
 - intros zA zB zl zr. apply (fst (h zA zl) zA zB zl zr).
 - intros md id d hv zA zB zl zr. apply (snd (h zA zl) md id d hv zA zB zl zr).
Qed.

(** Two constructor nodes with [untyped_convertible] arguments are
    [untyped_convertible]: their types are chain related, so the right node
    is typed at the left type, where it aligns with the left node. *)
Lemma constructor_nodes_convertible Γ i k v v' args args'
 (pairs : All2 (untyped_convertible (Σ := Σ) Γ) args args') :
 untyped_convertible (Σ := Σ) Γ (tConstruct i k v args) (tConstruct i k v' args').
Proof.
 intros A B left right c.
 destruct (construct_comparable wfΣ hInj hNorm left c) as [ch ->].
 cbn [comparable_join].
 enough (cv : ∥ convSpec0 typing Σ Γ (tConstruct i k v args) (tConstruct i k v' args') A ∥)
   by (destruct cv as [cv]; exact (conversion_join wfΣ cv)).
 pose proof (rightA := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym ch) right).
 destruct (inversion_tConstruct (wfΣ := wfΣ) left) as [md [id [cd [local [declared [consistent walkL]]]]]].
 destruct (PCUICConstructorObserver.constructor_at_parameterized_family (wfΣ := wfΣ) declared left) as [_ [countL famL]].
 pose proof (rightF := PCUICChainCollapse.chain_retype wfΣ
   (PCUICAnnotatedTypingUnique.typing_unique wfΣ Γ _ _ _ left famL) rightA).
 destruct (PCUICConstructorObserver.constructor_at_parameterized_family (wfΣ := wfΣ) declared rightF) as [_ [countR _]].
 pose proof (npars := onNpars (PCUICWeakeningEnvTyp.on_declared_inductive (proj1 declared)).1).
 assert (hlen : #|firstn md.(ind_npars) args| = context_assumptions md.(ind_params)) by lia.
 assert (hle : context_assumptions md.(ind_params) <= #|args'|).
 { rewrite List.length_firstn in countR. lia. }
 destruct (PCUICComputationalNormalSound.ComputationalSoundness.ctor_node_align wfΣ hNorm hInj declared hlen hle rightF)
   as [cRM [tyM _]].
 assert (pairsM : All2 (untyped_convertible (Σ := Σ) Γ) args
   (firstn md.(ind_npars) args ++ skipn (context_assumptions md.(ind_params)) args')).
 { rewrite <- (firstn_skipn md.(ind_npars) args) at 1. rewrite npars.
   apply All2_app; [apply (all2_untyped_refl wfΣ hInj hHeads hNorm hComparison)|].
   apply All2_skipn. exact pairs. }
 destruct (constructor_nodes_conversion Γ i k v v _ _ A _
   (cmp_universe_instance_refl _ (compare_universe_refl _ _) v) pairsM left tyM) as [cLM].
 apply sq. eapply conv_Trans; [exact (PCUICClosedTyp.typing_closed_context left)|exact cLM|].
 apply conv_Sym. exact (PCUICNormalSound.conversion_retype wfΣ cRM rightA).
Qed.

(** Two inductive nodes accepted by the masked comparison, with
    [untyped_convertible] arguments, are [untyped_convertible]. *)
Lemma inductive_nodes_convertible Γ i v v' args args'
 (masked : template_masked_compare universes i v v' = Some true)
 (pairs : All2 (untyped_convertible (Σ := Σ) Γ) args args') :
 untyped_convertible (Σ := Σ) Γ (tInd i v args) (tInd i v' args').
Proof.
 intros A B left right c.
 destruct (inversion_tInd left) as (md & id & wfl & declared & consistent & walkL).
 destruct (inversion_tInd right) as (md' & id' & _ & declared' & consistent' & walkR).
 destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) declared')
   (declared_inductive_to_gen (wfΣ := wfΣ) declared)) as [<- <-].
 destruct (ind_var i md id) as [w|] eqn:hv.
 - apply (TemplateConversionSplitMovable.TemplateConversionTwoContextsMovableEntries.template_masked_some wfΣ i md id w v v' declared hv) in masked.
   pose proof (lenw := PCUICIndMovable.declared_variance_length (wfΣ := wfΣ) _ _ _ _ _ declared
     (PCUICChainCollapse.ind_var_movable _ _ _ _ hv).2 consistent).
   pose proof (cmp := PCUICNormalSound.masked_instance_eqb_cmp w v v' lenw masked).
   pose proof (sL := type_Ind Σ Γ i v args md id wfl declared consistent walkL).
   pose proof (sR := type_Ind Σ Γ i v' args' md id wfl declared consistent' walkR).
   assert (tel : forall u0, List.rev (ind_telescope md id u0) =
     subst_telescope [] 0 (subst_instance u0 (ind_declared_telescope md id))).
   { intro u0. rewrite PCUICCtxInst.subst_telescope_empty. unfold ind_telescope, ind_declared_telescope.
     apply PCUICUnivSubst.rev_subst_instance. }
   assert (mov : movable_tel [] (ind_declared_telescope md id) = true).
   { apply (ind_movable_tel i). exact (PCUICChainCollapse.ind_var_movable _ _ _ _ hv).1. }
   assert (inv : PCUICSafeConversionNodeWalk.walk_inv (Σ := Σ) Γ [] [] []).
   { intros j l e. destruct j; discriminate e. }
   rewrite tel in walkL, walkR.
   destruct (untyped_movable_walk Γ v v' wfl _ [] [] [] args args' mov inv walkL walkR pairs) as [goal].
   pose proof (chn := PCUICSafeConversionElChains.ind_nodes_goal_chain wfΣ hNorm hInj hComparison declared hv sL sR cmp goal).
   exact (type_chain_convertible wfΣ hInj hNorm hComparison chn sL sR A B left right c).
 - apply (TemplateConversionSplitMovable.TemplateConversionTwoContextsMovableEntries.template_masked_none wfΣ i md id v v' declared hv) in masked.
   refine (convertible_of_joins wfΣ hInj hHeads hNorm hComparison _ A B left right c).
   intros A0 B0 l r. destruct (inductive_nodes_conversion Γ _ _ _ _ _ A0 B0 masked pairs l r) as [cv].
   exact (conversion_join wfΣ cv A0 B0 l r).
Qed.

Lemma constructor_neutral_of_typed_right {Γ i k v args y} :
 (forall B, Σ ⨾ Γ ⊢ y : B -> neutral_convertible (Σ := Σ) Γ (tConstruct i k v args) y) ->
 neutral_convertible (Σ := Σ) Γ (tConstruct i k v args) y.
Proof.
 cbn [neutral_convertible]. intro h. split.
 - intros A B l r. exact (fst (h B r) A B l r).
 - intros md id d hv A B l r. exact (snd (h B r) md id d hv A B l r).
Qed.

(** Constructor nodes accepted by the masked comparison: [untyped_convertible],
    and heterogeneously convertible when the block has no variance. *)
Lemma constructor_nodes_neutral Γ i k v v' args args'
 (instances : template_masked_compare universes i v v' = Some true)
 (pairs : All2 (untyped_convertible (Σ := Σ) Γ) args args') :
 neutral_convertible (Σ := Σ) Γ (tConstruct i k v args) (tConstruct i k v' args').
Proof.
 cbn [neutral_convertible]. split; [exact (constructor_nodes_convertible Γ i k v v' args args' pairs)|].
 intros md id d hv A B l r.
 apply (TemplateConversionSplitMovable.TemplateConversionTwoContextsMovableEntries.template_masked_none wfΣ i md id v v' d hv) in instances.
 exact (constructor_nodes_conversion Γ i k v v' args args' A B instances pairs l r).
Qed.

Lemma global_application_sound Γ' t' u' r :
 global_application t' || global_application u' = true ->
 under (Untyped.neutral_step declarations universes Γ' t' u') r -> neutral_sound (Σ := Σ) Γ' t' u' r.
Proof.
 intros global execution same Γ t u -> -> -> plT plU. subst r.
 unfold Untyped.neutral_step in execution.
 destruct (template_partial_shortcut (trans t) (trans u) && Untyped.untyped_stuck (trans t) && Untyped.untyped_stuck (trans u)) eqn:shortcut.
 { exact (heterogeneous_neutral (stuck_shortcut_sound plT plU shortcut)). }
 apply neutral_of_typed_head. intros A left.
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
     match type of execution with context [template_masked_compare _ ?i ?a ?b] =>
       destruct (template_masked_compare universes i a b) as [[|]|] eqn:instances end;
       try (apply under_ret_inv in execution; discriminate execution).
     apply under_all_conv_true in execution.
     destruct (template_trans_inductive_inv wfΣ hInj hNorm left ltac:(rewrite trans_strip_up_eq, et; reflexivity)) as [pargs [eleft eargs]].
     rewrite (surface_core_strip_up _ (spine_plain_strip_up _ plT)), strip_up_strip_up in eleft. rewrite eleft in left |- *.
     cbn [neutral_convertible]. intros A0 B left0 right c.
     destruct (template_trans_inductive_inv wfΣ hInj hNorm right ltac:(rewrite trans_strip_up_eq, eu; reflexivity)) as [pargs' [eright eargs']].
     rewrite (surface_core_strip_up _ (spine_plain_strip_up _ plU)), strip_up_strip_up in eright. rewrite eright in right |- *.
     rewrite <- eargs, <- eargs' in execution. apply Forall2_map_inv in execution.
     refine (inductive_nodes_convertible Γ _ _ _ _ _ instances _ A0 B left0 right c).
     eapply Forall2_All2; [|exact (fun _ _ shape => shape)]. eapply Forall2_impl; [exact execution|]. cbn. intros a b sound.
     exact (sound eq_refl Γ _ _ eq_refl eq_refl eq_refl).
   + (* constructors *)
     match type of execution with context [eqb ?a ?b && Nat.eqb ?k ?l] =>
       destruct (eqb a b) eqn:names; destruct (Nat.eqb k l) eqn:ks end;
       cbn [andb] in execution; try (apply under_ret_inv in execution; discriminate execution).
     apply ReflectEq.eqb_eq in names. apply Nat.eqb_eq in ks. subst.
     match type of execution with context [template_masked_compare _ ?i ?a ?b] =>
       destruct (template_masked_compare universes i a b) as [[|]|] eqn:instances end;
       try (apply under_ret_inv in execution; discriminate execution).
     apply under_all_conv_true in execution.
     destruct (template_trans_constructor_inv wfΣ hInj hNorm left ltac:(rewrite trans_strip_up_eq, et; reflexivity)) as [pargs [eleft eargs]].
     rewrite eleft in left |- *.
     apply constructor_neutral_of_typed_right. intros B right.
     destruct (template_trans_constructor_inv wfΣ hInj hNorm right ltac:(rewrite trans_strip_up_eq, eu; reflexivity)) as [pargs' [eright eargs']].
     rewrite eright in right |- *.
     rewrite <- eargs, <- eargs' in execution. apply Forall2_map_inv in execution.
     refine (constructor_nodes_neutral Γ _ _ _ _ _ _ instances _).
     eapply Forall2_All2; [|exact (fun _ _ shape => shape)]. eapply Forall2_impl; [exact execution|]. cbn. intros a b sound.
     exact (sound eq_refl Γ _ _ eq_refl eq_refl eq_refl).
 - (* bare inductives *)
   apply under_ret_inv in execution.
   match type of execution with context [eqb ?a ?b] => destruct (eqb a b) eqn:names end; [|discriminate execution].
   apply ReflectEq.eqb_eq in names. subst.
   destruct (template_trans_inductive_inv wfΣ hInj hNorm left ltac:(rewrite trans_strip_up_eq, et; reflexivity)) as [pargs [eleft eargs]].
     rewrite (surface_core_strip_up _ (spine_plain_strip_up _ plT)), strip_up_strip_up in eleft. rewrite eleft in left |- *.
   cbn [neutral_convertible]. intros A0 B left0 right c.
   destruct (template_trans_inductive_inv wfΣ hInj hNorm right ltac:(rewrite trans_strip_up_eq, eu; reflexivity)) as [pargs' [eright eargs']].
     rewrite (surface_core_strip_up _ (spine_plain_strip_up _ plU)), strip_up_strip_up in eright. rewrite eright in right |- *.
   destruct pargs; [|discriminate eargs]. destruct pargs'; [|discriminate eargs'].
   exact (inductive_nodes_convertible Γ _ _ _ [] [] execution All2_nil A0 B left0 right c).
 - (* bare constructors *)
   apply under_ret_inv in execution.
   match type of execution with context [eqb ?a ?b && Nat.eqb ?k ?l] =>
     destruct (eqb a b) eqn:names; destruct (Nat.eqb k l) eqn:ks end;
     cbn [andb] in execution; try discriminate execution.
   apply ReflectEq.eqb_eq in names. apply Nat.eqb_eq in ks. subst.
   destruct (template_trans_constructor_inv wfΣ hInj hNorm left ltac:(rewrite trans_strip_up_eq, et; reflexivity)) as [pargs [eleft eargs]].
     rewrite eleft in left |- *.
   apply constructor_neutral_of_typed_right. intros B right.
   destruct (template_trans_constructor_inv wfΣ hInj hNorm right ltac:(rewrite trans_strip_up_eq, eu; reflexivity)) as [pargs' [eright eargs']].
     rewrite eright in right |- *.
   destruct pargs; [|discriminate eargs]. destruct pargs'; [|discriminate eargs'].
   exact (constructor_nodes_neutral Γ _ _ _ _ [] [] execution All2_nil).
Qed.

(** At the head of an ordinary application, [neutral_convertible] is the
    heterogeneous conversion: the head is not an inductive or constructor
    node (an applied node has no prefix, and a bare one is a global head). *)
Lemma neutral_ordinary_head {Γ x y T args} (typed : Σ ⨾ Γ ⊢ mkApps x args : T) (nonempty : args <> [])
 (plain : match x with tUpA _ _ _ => False | _ => True end)
 (ordinary : template_global_head (trans x) = false) :
 neutral_convertible (Σ := Σ) Γ x y -> template_heterogeneous_conversion Σ Γ x y.
Proof.
 pose proof (np := template_application_spine_no_prefix wfΣ hInj hNorm nonempty typed plain).
 destruct x; cbn [neutral_convertible]; intro h; try exact h; cbn in np; subst; discriminate ordinary.
Qed.

(** The subject of a projection is typed at a record type; a record has no
    variance, so a constructor subject is compared heterogeneously. *)
Lemma neutral_projection_subject {Γ x y p u pars md id cd pd}
 (dp : declared_projection Σ p md id cd pd) (tx : Σ ⨾ Γ ⊢ x : tInd p.(proj_ind) u pars) :
 neutral_convertible (Σ := Σ) Γ x y -> template_heterogeneous_conversion Σ Γ x y.
Proof.
 destruct x; cbn [neutral_convertible]; intro h; try exact h.
 - exfalso. destruct (inversion_tInd tx) as (md0 & id0 & wfl & d0 & ci0 & w0).
   pose proof (sI := type_Ind Σ Γ _ _ _ md0 id0 wfl d0 ci0 w0).
   pose proof (ch := PCUICAnnotatedTypingUnique.typing_unique wfΣ Γ _ _ _ sI tx).
   exact (TemplateConversionSimulation.chain_sort_inductive_absurd wfΣ hInj hNorm wfl
     (PCUICWfUniverses.typing_wf_sort wfΣ sI) ch).
 - destruct h as [_ h].
   destruct (PCUICAlphaAdmissible.inversion_tConstruct (wfΣ := wfΣ) tx) as (md0 & id0 & cd0 & wfl & d0 & ci0 & _).
   destruct (ind_var ind md0 id0) as [w|] eqn:hv; [exfalso|exact (h md0 id0 (proj1 d0) hv)].
   destruct (construct_family wfΣ tx) as (a & S & ch & sF).
   destruct (typed_sort wfΣ tx) as [S' sP].
   destruct (PCUICNormalComparisonSteps.ind_chain_core_right wfΣ hNorm hInj sF (proj1 d0) hv sP
     ltac:(apply TypingCertificates.dn_whnf_ind) (PCUICConversionChain.chain_sym ch)) as (u0 & a0 & e & _).
   cbn in e. injection e as ei _ _.
   destruct dp as [[dI _] [hnth _]]. rewrite ei in dI.
   destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) dI)
     (declared_inductive_to_gen (wfΣ := wfΣ) (proj1 d0))) as [-> ->].
   rewrite (PCUICCumulativitySpec.ind_movable_no_projs _ _ _ (PCUICChainCollapse.ind_var_movable _ _ _ _ hv).1) in hnth.
   destruct (proj_arg p); discriminate hnth.
Qed.

Theorem neutral_step_sound
 (cases : untyped_case_soundness (Σ := Σ) (declarations := declarations)) Γ' t' u' r :
 under (Untyped.neutral_step declarations universes Γ' t' u') r -> neutral_sound (Σ := Σ) Γ' t' u' r.
Proof.
 intro execution. destruct (global_application t' || global_application u') eqn:global.
 { exact (global_application_sound _ _ _ _ global execution). }
 apply orb_false_iff in global. destruct global as [global global'].
 (* [global'] matters only for applications; keep it opaque until then. *)
 intros -> Γ t u -> -> -> plT plU.
 pose proof (original := execution).
 unfold Untyped.neutral_step in execution.
 destruct (template_partial_shortcut (trans t) (trans u) && Untyped.untyped_stuck (trans t) && Untyped.untyped_stuck (trans u)) eqn:shortcut.
 { exact (heterogeneous_neutral (stuck_shortcut_sound plT plU shortcut)). }
 destruct (trans t) eqn:et; destruct (trans u) eqn:eu;
   try (apply under_ret_inv in execution; discriminate execution);
   try discriminate global; try discriminate global'.
 all: cbn beta iota match in execution.
 - (* variables *)
   apply under_ret_inv in execution. injection execution as same. apply Nat.eqb_eq in same. subst.
   rewrite (trans_rel_inv _ _ plT et), (trans_rel_inv _ _ plU eu). exact (heterogeneous_neutral same_heterogeneous).
 - (* ordinary applications *)
   cbn in global, global'.
   rewrite (global_heads_none _ _ global global') in execution.
   match type of execution with context [Nat.eqb ?a ?b] => destruct (Nat.eqb a b) eqn:lengths end;
     [|apply under_ret_inv in execution; discriminate execution].
   apply under_and_then_true in execution as [heads arguments].
   apply under_neutral_true in heads. apply under_all_conv_true in arguments.
   apply heterogeneous_neutral. intros A B left right.
   destruct (ordinary_application_origin left (spine_plain_strip_up _ plT) (eq_trans (trans_strip_up_eq t) et) global) as [nonemptyL [headL argsL]].
   destruct (ordinary_application_origin right (spine_plain_strip_up _ plU) (eq_trans (trans_strip_up_eq u) eu) global') as [nonemptyR [headR argsR]].
   rewrite strip_up_strip_up in nonemptyL, headL, argsL, nonemptyR, headR, argsR.
   pose proof (uL := spine_head_unlifted left nonemptyL). pose proof (uR := spine_head_unlifted right nonemptyR).
   rewrite <- (spine_mkApps (strip_up t)) in left |- *. rewrite <- (spine_mkApps (strip_up u)) in right |- *.
   refine (application_spine_conversion Γ _ _ _ _ _ _ A B left right).
   + assert (plL : spine_plain (spine (strip_up t)).1).
     { unfold spine_plain. rewrite uL, spine_app_head. exact (plain_app_head _ plT). }
     assert (bareL : match (spine (strip_up t)).1 with tUpA _ _ _ => False | _ => True end).
     { pose proof (p := plL). unfold spine_plain, plain in p. rewrite uL in p.
       destruct (spine (strip_up t)).1; try exact I. exact p. }
     apply (neutral_ordinary_head left nonemptyL bareL ltac:(rewrite headL; exact global)).
     assert (plR : spine_plain (spine (strip_up u)).1).
     { unfold spine_plain. rewrite uR, spine_app_head. exact (plain_app_head _ plU). }
     rewrite <- uL, <- uR. exact (heads eq_refl Γ _ _ eq_refl (eq_sym headL) (eq_sym headR) plL plR).
   + eapply Forall2_All2; [|exact (fun _ _ shape => shape)]. rewrite <- argsL, <- argsR in arguments. apply Forall2_map_inv in arguments.
     eapply Forall2_impl; [exact arguments|]. cbn. intros a b sound.
     exact (sound eq_refl Γ _ _ eq_refl eq_refl eq_refl).
 - (* constants *)
   match type of execution with context [eqb ?a ?b] => destruct (eqb a b) eqn:names end;
     [|apply under_ret_inv in execution; discriminate execution].
   apply ReflectEq.eqb_eq in names. subst.
   apply under_ret_inv in execution. apply template_constraint_instance_accepts in execution.
   rewrite (trans_const_inv _ _ _ plT et), (trans_const_inv _ _ _ plU eu).
   apply heterogeneous_neutral. intros A B left right.
   destruct (inversion_tConst (wfΣ := wfΣ) left) as [decl [local [declared consistent]]].
   destruct (const_node_data (sq wfΣ) declared (sq right)) as [[_ consistent']].
   apply sq. eapply (conversion_retype wfΣ); [|exact left].
   eapply conv_Const; [exact local|exact declared|exact consistent|exact consistent'|exact execution].
 - (* matches *)
   match type of execution with context [eqb ?a ?b] => destruct (eqb a b) eqn:names end;
     [|apply under_ret_inv in execution; discriminate execution].
   apply ReflectEq.eqb_eq in names. subst.
   destruct (case_step_facts _ _ _ _ _ _ _ _ execution) as [md [id facts]].
   exact (cases _ _ _ _ _ _ _ _ _ _ facts eq_refl Γ t u eq_refl (eq_sym et) (eq_sym eu) plT plU).
 - (* projections *)
   match type of execution with context [eqb ?a ?b] => destruct (eqb a b) eqn:names end;
     [|apply under_ret_inv in execution; discriminate execution].
   apply ReflectEq.eqb_eq in names. subst.
   apply under_neutral_true in execution.
   destruct (trans_proj_inv _ _ _ plT et) as (v & pars & s & c & -> & <-).
   destruct (trans_proj_inv _ _ _ plU eu) as (v' & pars' & s' & c' & -> & <-).
   apply heterogeneous_neutral. intros A B left right.
   refine (template_projection_heterogeneous_conversion wfΣ hInj hNorm _ A B left right).
   destruct (PCUICAlphaAdmissible.inversion_tProj left) as (mdL & idL & cdL & pdL & dpL & _ & hcL & _).
   destruct (PCUICAlphaAdmissible.inversion_tProj right) as (mdR & idR & cdR & pdR & _ & _ & hcR & _).
   apply (neutral_projection_subject dpL hcL).
   rewrite <- (proj_subject_unlifted left), <- (proj_subject_unlifted right).
   exact (execution eq_refl Γ _ _ eq_refl eq_refl eq_refl (ind_typed_spine_plain hcL) (ind_typed_spine_plain hcR)).
 - (* fixpoints *)
   exact (fix_sound wfΣ hInj hHeads hNorm hComparison _ _ _ _ _ _ original eq_refl Γ t u eq_refl (eq_sym et) (eq_sym eu) plT plU).
 - (* cofixpoints *)
   exact (cofix_sound wfΣ hInj hHeads hNorm hComparison _ _ _ _ _ _ original eq_refl Γ t u eq_refl (eq_sym et) (eq_sym eu) plT plU).
 (* Scalar literals are convertible exactly when they are the same literal. *)
 - apply under_ret_inv in execution. injection execution as same.
   apply ReflectEq.eqb_eq in same. subst.
   rewrite (trans_scalar_same t u plT plU ltac:(congruence) ltac:(rewrite et; exact I)). exact (heterogeneous_neutral same_heterogeneous).
 - apply under_ret_inv in execution. injection execution as same.
   apply ReflectEq.eqb_eq in same. subst.
   rewrite (trans_scalar_same t u plT plU ltac:(congruence) ltac:(rewrite et; exact I)). exact (heterogeneous_neutral same_heterogeneous).
 - apply under_ret_inv in execution. injection execution as same.
   apply ReflectEq.eqb_eq in same. subst.
   rewrite (trans_scalar_same t u plT plU ltac:(congruence) ltac:(rewrite et; exact I)). exact (heterogeneous_neutral same_heterogeneous).
 - (* arrays *)
   apply under_and_then_true in execution as [universe execution].
   apply under_and_then_true in execution as [types execution].
   apply under_and_then_true in execution as [defaults values].
   apply under_ret_inv in universe. apply template_constraint_instance_accepts in universe.
   apply under_conv_true in types. apply under_conv_true in defaults. apply under_all_conv_true in values.
   destruct (trans_array_inv _ _ _ _ _ plT et) as (a & -> & <- & <- & <- & <-).
   destruct (trans_array_inv _ _ _ _ _ plU eu) as (a' & -> & <- & <- & <- & <-).
   apply heterogeneous_neutral. intros A B left right.
   destruct (prim_typing_hyps_of left) as (c & cd & hc & hd & hinv & hyps).
   destruct (prim_typing_hyps_of right) as (c' & cd' & hc' & hd' & hinv' & hyps').
   pose proof (hyps0 := hyps). pose proof (hyps0' := hyps').
   depelim hyps0. depelim hyps0'.
   assert (cu : compare_sort Σ Conv (sType (array_universe a)) (sType (array_universe a'))).
   { inversion universe; subst. cbn. assumption. }
   destruct (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison (types eq_refl Γ _ _ eq_refl eq_refl eq_refl) hty hty0
     (PCUICConversionChain.chain_cons (_; conv_Sort typing Σ Γ  _ _ (typing_wf_local left)
        (PCUICWfUniverses.typing_wf_sort wfΣ hty) (PCUICWfUniverses.typing_wf_sort wfΣ hty0) cu) (PCUICConversionChain.chain_nil _ _ _))) as [convT].
   destruct (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison (defaults eq_refl Γ _ _ eq_refl eq_refl eq_refl) hdef hdef0 (PCUICConversionChain.chain_cons (_; convT) (PCUICConversionChain.chain_nil _ _ _))) as [convD].
   assert (vals : ∥ All2 (fun x y => convSpec0 typing Σ Γ  x y a.(array_type))
     a.(array_value) a'.(array_value) ∥).
   { apply Forall2_map_inv in values. eapply Forall2_All2 in values; [|exact (fun _ _ shape => shape)].
     clear -gcc pc pst wfΣ hInj hHeads hNorm hComparison values hvalue hvalue0 convT.
     induction values as [|x y xs ys sound rest IH] in hvalue, hvalue0 |- *.
     { exact (sq All2_nil). }
     depelim hvalue. depelim hvalue0.
     destruct (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison (sound eq_refl Γ _ _ eq_refl eq_refl eq_refl) t t0 (PCUICConversionChain.chain_cons (_; convT) (PCUICConversionChain.chain_nil _ _ _))) as [conv].
     destruct (IH hvalue hvalue0) as [rest']. exact (sq (All2_cons conv rest')). }
   destruct vals as [vals].
   apply sq. eapply (conversion_retype wfΣ); [|exact left].
   eapply (conv_Prim typing Σ Γ  _ _ c cd (typing_wf_local left) hc hd hinv hyps hyps').
   constructor.
   + inversion universe; subst; assumption.
   + exact convT.
   + exact convD.
   + exact vals.
Qed.
End Neutral.
