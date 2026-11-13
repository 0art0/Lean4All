From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
(** * Completeness of the untyped checker on neutral heads

    Two weak head normal forms that are neither sorts, products, functions
    nor eta records are compared by [Untyped.neutral_step]: syntactically on
    their heads, and as values on their arguments.

    At a product type the left operand's certificate is an eta-expanded one
    ([dn_normal_lambda]), so the neutral certificate lives in an extension
    of the context, on the lifted operand applied to the eta variables.
    Certificates are weakened along a renaming ([certified_derivation_rename])
    but not strengthened, so the comparison is carried out in the extended
    context, and the conversions it yields for the arguments are brought back
    to the original context by [conversion_strengthening]: two convertible
    liftings have comparable normal forms, which the comparison of the
    original forms reads back, and equal forms are convertible. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible PCUICWfUniverses PCUICGuardSpecification
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICCtxInst
  PCUICContextSubst PCUICGlobalEnv PCUICSigmaCalculus PCUICRenameDef PCUICEquality.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICAstUtils.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSyntax.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalRenaming
  PCUICNormalCertificateRename PCUICNormalSound PCUICNormalSoundVariance PCUICComputationalNormalSound PCUICNormalComparisonSteps
  PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalReductionComplete PCUICWeakeningConv PCUICRenameConv.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICContextConversionTyp PCUICSubstCongr PCUICWeakeningTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionFoundations TemplateConversionSimulations TemplateConversionAgreements PCUICConversionCongruence.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateCheckCompleteness.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedConversionStepSoundness UntypedCaseAssembly UntypedLocalSoundness
  UntypedNeutralSoundness UntypedCompleteness UntypedCompletenessSteps
  UntypedHeadCompleteness UntypedRecordCompleteness.
From MetaRocq.Template Require Ast AstUtils.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.

From MetaRocq.SafeChecker Require  PCUICSafeConversionElChains TemplateConversionVerdicts.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCoreSize.
From MetaRocq.PCUIC Require PCUICConversionChain PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require PCUICChainCollapse.

Set Default Goal Selector "!".
Module C := TypingCertificates.
Local Notation app_head := UntypedSpineNormal.app_head.
Local Notation plain := UntypedSpineNormal.plain.
Local Notation spine_plain := UntypedSpineNormal.spine_plain.
Local Notation up_not_prod := UntypedSpineNormal.up_not_prod.

(** ** Normal forms under a renaming *)

(** Renaming a form keeps its size: only the indices of its variables change. *)
Lemma nf_size_rename_gen k : forall n, nf_size n < k -> forall f,
  nf_size (rename_nf f n) = nf_size n × nf_size (rename_nf_ctx f n) = nf_size n ×
  (forall j, nf_size (rename_nf_mfix j f n) = nf_size n).
Proof.
  induction k as [|k IH]; intros n hn f; [cbn in hn; lia|].
  assert (main : nf_size (rename_nf f n) = nf_size n).
  { destruct n; rewrite ?rename_nf_case, ?rename_nf_fix, ?rename_nf_cofix, ?rename_nf_branch;
      cbn [rename_nf].
    all: cbn [nf_size] in hn |- *.
    all: repeat match goal with
      | |- context [nf_size (rename_nf ?g ?x)] =>
          rewrite (fst (IH x ltac:(cbn [nf_size] in hn |- *; lia) g))
      | |- context [nf_size (rename_nf_ctx ?g ?x)] =>
          rewrite (fst (snd (IH x ltac:(cbn [nf_size] in hn |- *; lia) g)))
      | |- context [nf_size (rename_nf_mfix ?j ?g ?x)] =>
          rewrite (snd (snd (IH x ltac:(cbn [nf_size] in hn |- *; lia) g)) j)
      end.
    all: reflexivity. }
  split; [exact main|split].
  - destruct n; try exact main.
    rewrite rename_nf_ctx_cons. cbn [nf_size] in hn |- *.
    pose proof (nf_size_pos n2).
    rewrite (fst (snd (IH n2 ltac:(lia) f))).
    f_equal. f_equal.
    destruct n1; cbn [rename_nf_decl];
      try (exact (fst (IH _ ltac:(cbn [nf_size] in hn |- *; lia) f))).
    all: cbn [nf_size] in hn |- *.
    all: repeat match goal with
      | |- context [nf_size (rename_nf ?g ?x)] =>
          rewrite (fst (IH x ltac:(cbn [nf_size] in hn |- *; lia) g))
      end.
    all: reflexivity.
  - intro j. destruct n; try exact main.
    rewrite rename_nf_mfix_cons. cbn [nf_size] in hn |- *.
    pose proof (nf_size_pos n2).
    rewrite (snd (snd (IH n2 ltac:(lia) f)) j).
    f_equal. f_equal.
    destruct n1; cbn [rename_nf_def];
      try (exact (fst (IH _ ltac:(cbn [nf_size] in hn |- *; lia) f))).
    all: cbn [nf_size] in hn |- *.
    all: repeat match goal with
      | |- context [nf_size (rename_nf ?g ?x)] =>
          rewrite (fst (IH x ltac:(cbn [nf_size] in hn |- *; lia) g))
      end.
    all: reflexivity.
Qed.

Lemma nf_size_rename f n : nf_size (rename_nf f n) = nf_size n.
Proof. exact (fst (nf_size_rename_gen (S (nf_size n)) n ltac:(lia) f)). Qed.

Local Abbreviation nf_core_size := PCUICNormalCoreSize.nf_core_size.

(** Renaming a form keeps its lift-free size as well. *)
Lemma nf_core_size_rename_gen k : forall n, nf_size n < k -> forall f,
  nf_core_size (rename_nf f n) = nf_core_size n × nf_core_size (rename_nf_ctx f n) = nf_core_size n ×
  (forall j, nf_core_size (rename_nf_mfix j f n) = nf_core_size n).
Proof.
  induction k as [|k IH]; intros n hn f; [cbn in hn; lia|].
  assert (main : nf_core_size (rename_nf f n) = nf_core_size n).
  { destruct n; rewrite ?rename_nf_case, ?rename_nf_fix, ?rename_nf_cofix, ?rename_nf_branch;
      cbn [rename_nf].
    all: cbn [nf_size] in hn; cbn [PCUICNormalCoreSize.nf_core_size].
    all: repeat match goal with
      | |- context [nf_core_size (rename_nf ?g ?x)] =>
          rewrite (fst (IH x ltac:(cbn [nf_size] in hn |- *; lia) g))
      | |- context [nf_core_size (rename_nf_ctx ?g ?x)] =>
          rewrite (fst (snd (IH x ltac:(cbn [nf_size] in hn |- *; lia) g)))
      | |- context [nf_core_size (rename_nf_mfix ?j ?g ?x)] =>
          rewrite (snd (snd (IH x ltac:(cbn [nf_size] in hn |- *; lia) g)) j)
      end.
    all: reflexivity. }
  split; [exact main|split].
  - destruct n; try exact main.
    rewrite rename_nf_ctx_cons. cbn [nf_size] in hn; cbn [PCUICNormalCoreSize.nf_core_size].
    pose proof (nf_size_pos n2).
    rewrite (fst (snd (IH n2 ltac:(lia) f))).
    f_equal. f_equal.
    destruct n1; cbn [rename_nf_decl];
      try (exact (fst (IH _ ltac:(cbn [nf_size] in hn |- *; lia) f))).
    all: cbn [nf_size] in hn; cbn [PCUICNormalCoreSize.nf_core_size].
    all: repeat match goal with
      | |- context [nf_core_size (rename_nf ?g ?x)] =>
          rewrite (fst (IH x ltac:(cbn [nf_size] in hn |- *; lia) g))
      end.
    all: reflexivity.
  - intro j. destruct n; try exact main.
    rewrite rename_nf_mfix_cons. cbn [nf_size] in hn; cbn [PCUICNormalCoreSize.nf_core_size].
    pose proof (nf_size_pos n2).
    rewrite (snd (snd (IH n2 ltac:(lia) f)) j).
    f_equal. f_equal.
    destruct n1; cbn [rename_nf_def];
      try (exact (fst (IH _ ltac:(cbn [nf_size] in hn |- *; lia) f))).
    all: cbn [nf_size] in hn; cbn [PCUICNormalCoreSize.nf_core_size].
    all: repeat match goal with
      | |- context [nf_core_size (rename_nf ?g ?x)] =>
          rewrite (fst (IH x ltac:(cbn [nf_size] in hn |- *; lia) g))
      end.
    all: reflexivity.
Qed.

Lemma nf_core_size_rename f n : nf_core_size (rename_nf f n) = nf_core_size n.
Proof. exact (fst (nf_core_size_rename_gen (S (nf_size n)) n ltac:(lia) f)). Qed.

Section Neutral.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
  .

Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).
Context {engine : untyped_execution declarations universes}
 {engine_correct : untyped_execution_correct (Σ := Σ) (declarations := declarations)}.
Local Abbreviation body := (@execution_step declarations universes backend engine).
Local Abbreviation exec := (orec_returns body).

(** ** Universe instances *)

(** The instance comparison accepts two convertible instances. *)
Lemma instance_complete u v :
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  universes.(template_instance_compare) u v = Some true.
Proof.
  intro agree. rewrite template_universes_instance_eqb. f_equal.
  apply normal_instance_eqb_spec. exact agree.
Qed.

(** ** Weakening and strengthening *)

(** The renaming that weakens [Γ ,,, Ξ] by [Δ] under [Ξ] moves derivations. *)
Lemma nren_weaken Γ Δ Ξ :
  wf_local Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ) ->
  nren (Σ := Σ) (Γ ,,, Ξ) (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ) (lift_renaming #|Δ| #|Ξ|).
Proof.
  intro wfExtended.
  assert (lookup : forall i, nth_error (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ) (lift_renaming #|Δ| #|Ξ| i)
    = option_map (fun d => if Nat.leb #|Ξ| i then d else lift_decl #|Δ| (#|Ξ| - S i) d) (nth_error (Γ ,,, Ξ) i)).
  { intro i. unfold lift_renaming, app_context.
    destruct (Nat.leb_spec #|Ξ| i).
    - rewrite (nth_error_app_ge (lift_context #|Δ| 0 Ξ)) by (rewrite lift_context_length; lia).
      rewrite lift_context_length.
      rewrite (nth_error_app_ge Δ) by lia.
      rewrite (nth_error_app_ge Ξ) by lia.
      replace (#|Δ| + i - #|Ξ| - #|Δ|) with (i - #|Ξ|) by lia.
      destruct (nth_error Γ (i - #|Ξ|)); reflexivity.
    - rewrite (nth_error_app_lt (lift_context #|Δ| 0 Ξ)) by (rewrite lift_context_length; lia).
      rewrite (nth_error_app_lt Ξ) by lia.
      rewrite nth_error_lift_context_eq. rewrite Nat.add_0_r.
      destruct (nth_error Ξ i); reflexivity. }
  split; [split; [exact wfExtended|]|split; [|split]].
  - pose proof (weakening_renaming Γ Ξ Δ) as ren.
    eapply urenaming_ext; [..|exact ren]; [reflexivity|reflexivity].
  - intros i j same. unfold lift_renaming in same.
    destruct (Nat.leb_spec #|Ξ| i); destruct (Nat.leb_spec #|Ξ| j); lia.
  - intros i assumption. rewrite lookup.
    destruct (nth_error (Γ ,,, Ξ) i) as [d|]; [|discriminate assumption].
    cbn in assumption |- *. destruct d as [na [b|] ty]; [discriminate assumption|].
    destruct (Nat.leb #|Ξ| i); reflexivity.
  - intro i. rewrite lookup.
    destruct (nth_error (Γ ,,, Ξ) i) as [d|]; [|reflexivity].
    cbn. destruct (Nat.leb #|Ξ| i); reflexivity.
Qed.

(** Two terms whose liftings are convertible are convertible: their
    certificates, weakened along the same renaming, are compared by the
    conversion of the liftings; the comparison of forms is invariant under
    an injective renaming; and equal forms are convertible. *)
Lemma conversion_strengthening Γ Δ Ξ a b A s T :
  wf_local Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ) ->
  typing Σ (Γ ,,, Ξ) a A -> typing Σ (Γ ,,, Ξ) b A -> typing Σ (Γ ,,, Ξ) A (tSort s) ->
  convSpec0 typing Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ)
    (lift #|Δ| #|Ξ| a) (lift #|Δ| #|Ξ| b) T ->
  convSpec0 typing Σ (Γ ,,, Ξ)  a b A.
Proof.
  intros wfExtended typeda typedb sorted lifted.
  destruct (hNorm.(C.deep_type_normalization_in) typeda sorted) as [nA [n certa]].
  destruct (hNorm.(C.deep_type_normalization_in) typedb sorted) as [nB [m certb]].
  pose proof (ren := nren_weaken Γ Δ Ξ wfExtended).
  pose proof (certified_derivation_rename (wfΣ := wfΣ) certa _ _ ren) as ra.
  pose proof (certified_derivation_rename (wfΣ := wfΣ) certb _ _ ren) as rb.
  cbn [nj_rename_goal nj_rename nj_ctx] in ra, rb.
  rewrite <- !lift_rename in ra, rb.
  destruct (joint_comparison_induction wfΣ hNorm hInj hComparison (S (nf_size (rename_nf (lift_renaming #|Δ| #|Ξ|) n))))
    as [_ [terms _]].
  pose proof (agree := terms _ (Nat.lt_succ_diag_r _) _ _ _ _ _ _ _ _ _ _ _ _
    (normal_ctx_bridge_refl wfExtended) ra rb lifted).
  rewrite rename_nf_eqb in agree.
  2:{ intros i j same. unfold lift_renaming in same.
      destruct (Nat.leb_spec #|Ξ| i); destruct (Nat.leb_spec #|Ξ| j); lia. }
  exact (deep_normal_comparison_sound wfΣ hNorm hInj _ _ _ _ _ _ _ _ _ _ certa certb agree).
Qed.

(** ** Graph plumbing for neutral requests *)

Lemma exec_neutral Γ' x y answer :
  graph body (untyped_neutral Γ' x y) (Some answer) -> exec (Untyped.neutral Γ' x y) (Some answer).
Proof. intro g. econstructor; [exact g|constructor]. Qed.

Lemma neutral_graph Γ' x y answer :
  exec (Untyped.neutral_step declarations universes Γ' x y) (Some answer) ->
  graph body (untyped_neutral Γ' x y) (Some answer).
Proof. intro execution. apply (orec_returns_graph body (untyped_neutral Γ' x y)). rewrite execution_neutral. exact execution. Qed.

(** A neutral request answered positively relates convertible operands, by
    the soundness of the checker's steps. *)
(** The head of a spine without arity lift carries none either. *)
Lemma spine_head_plain Y : UntypedSpineNormal.spine_plain Y -> strip_up Y = Y ->
  UntypedSpineNormal.plain (spine Y).1.
Proof.
  intros sp e. unfold UntypedSpineNormal.spine_plain in sp. rewrite e in sp.
  unfold UntypedSpineNormal.plain in *. rewrite spine_app_head, app_head_app_head. exact sp.
Qed.

Lemma neutral_answer_sound Γ t u :
  graph body (untyped_neutral (trans_local Γ) (trans t) (trans u)) (Some true) ->
  unlifted t -> unlifted u ->
  UntypedSpineNormal.plain t -> UntypedSpineNormal.plain u ->
  neutral_convertible (Σ := Σ) Γ t u.
Proof.
  intros derivation nt nu pt pu.
  assert (et : strip_up t = t) by (destruct t; first [contradiction|reflexivity]).
  assert (eu : strip_up u = u) by (destruct u; first [contradiction|reflexivity]).
  rewrite <- et, <- eu.
  exact (execution_sound _ _ derivation eq_refl Γ t u eq_refl eq_refl eq_refl
    ltac:(unfold UntypedSpineNormal.spine_plain; rewrite et; exact pt)
    ltac:(unfold UntypedSpineNormal.spine_plain; rewrite eu; exact pu)).
Qed.

(** ** Neutral terms applied to variables *)

(** A neutral term applied to a variable stays neutral: a stuck fixpoint
    either stays short of its recursive argument or gets the variable there. *)
Lemma whne_app_variable Γ X T na sa sb A B i :
  C.whne Σ Γ X -> typing Σ Γ X T -> option_map decl_body (nth_error Γ i) = Some None ->
  C.whne Σ Γ (tApp na sa sb A B X (tRel i)).
Proof.
  intros neutral typed var. pose proof (copy := neutral).
  (* An eliminator waiting for its matched node gets the variable there: a
     stuck eliminator spine, since a variable is not a [Quot.mk] spine. *)
  destruct (quot_eliminator_headb Σ X) eqn:eliminator.
  { destruct (quot_eliminator_headb_inv X eliminator)
      as (c & u & decl & declared & [(n1 & n2 & n3 & n4 & n5 & -> & kind)|(n1 & n2 & n3 & n4 & -> & kind)]).
    - change (tApp na sa sb A B (mkApps (tConst c u) [n1; n2; n3; n4; n5]) (tRel i))
        with (mkApp (mk_app_annot na sa sb A B (tRel i)) (mkApps (tConst c u) [n1; n2; n3; n4; n5])).
      rewrite <- mkApps_snoc. cbn [app].
      eapply C.dn_whne_quot_lift_stuck; [exact declared|exact kind|apply C.dn_whne_rel; exact var|reflexivity].
    - change (tApp na sa sb A B (mkApps (tConst c u) [n1; n2; n3; n4]) (tRel i))
        with (mkApp (mk_app_annot na sa sb A B (tRel i)) (mkApps (tConst c u) [n1; n2; n3; n4])).
      rewrite <- mkApps_snoc. cbn [app].
      eapply C.dn_whne_quot_ind_stuck; [exact declared|exact kind|apply C.dn_whne_rel; exact var|reflexivity]. }
  unfold C.whne in neutral. depelim neutral.
  all: try solve [apply C.dn_whne_app; [exact copy|reflexivity|exact eliminator]].
  - apply C.dn_whne_app; [exact copy| |exact eliminator].
    unfold isFixApp, head, decompose_app in *. cbn [decompose_app_rec].
    rewrite fst_decompose_app_rec. assumption.
  - exfalso. destruct (inversion_tFix typed) as (decl & _ & _ & nth & _).
    unfold unfold_fix in *. rewrite nth in *. discriminate.
  - change (tApp na sa sb A B (mkApps (tFix mfix idx) args) (tRel i))
      with (mkApp (mk_app_annot na sa sb A B (tRel i)) (mkApps (tFix mfix idx) args)).
    rewrite <- mkApps_snoc.
    match goal with short : nth_error (map aa_arg args) narg = None |- _ =>
      apply nth_error_None in short; rewrite length_map in short end.
    destruct (Nat.eq_dec narg #|args|) as [->|different].
    + eapply C.dn_whne_fix_stuck; [eassumption| |apply C.dn_whne_rel; exact var].
      rewrite map_app, nth_error_app_ge by (rewrite length_map; lia).
      rewrite length_map, Nat.sub_diag. reflexivity.
    + eapply C.dn_whne_fix_short; [eassumption|].
      rewrite map_app, nth_error_app_ge by (rewrite length_map; lia).
      apply nth_error_None. cbn. rewrite length_map. lia.
  - change (tApp na sa sb A B (mkApps (tFix mfix idx) args) (tRel i))
      with (mkApp (mk_app_annot na sa sb A B (tRel i)) (mkApps (tFix mfix idx) args)).
    rewrite <- mkApps_snoc.
    eapply C.dn_whne_fix_stuck; [eassumption|rewrite map_app; apply nth_error_app_left; eassumption|eassumption].
  - change (tApp na sa sb A B (mkApps (tFix mfix idx) args) (tRel i))
      with (mkApp (mk_app_annot na sa sb A B (tRel i)) (mkApps (tFix mfix idx) args)).
    rewrite <- mkApps_snoc.
    eapply C.dn_whne_fix_irrel; [eassumption|apply nth_error_app_left; eassumption|eassumption|eassumption].
Qed.

(** ** Application spines over a pair of heads *)

(** Two terms built on two heads by the same number of applications. *)
Inductive applied2 (Z Z' : term) : term -> term -> Type :=
| applied2_nil : applied2 Z Z' Z Z'
| applied2_cons X Y na sa sb A B a na' sa' sb' A' B' a' :
    applied2 Z Z' X Y -> applied2 Z Z' (tApp na sa sb A B X a) (tApp na' sa' sb' A' B' Y a').
Derive Signature for applied2.

Lemma applied2_lift Z Z' X Y k :
  applied2 Z Z' X Y -> applied2 (lift0 k Z) (lift0 k Z') (lift0 k X) (lift0 k Y).
Proof. induction 1; cbn [lift]; constructor; assumption. Qed.

Lemma applied2_agree Γ Z Z' X Y :
  applied2 Z Z' X Y -> declarative_neutral_agree Σ Γ X Y -> declarative_neutral_agree Σ Γ Z Z'.
Proof.
  induction 1 as [|X Y na sa sb A B a na' sa' sb' A' B' a' _ ih]; [auto|]. intro agree. depelim agree. apply ih. assumption.
Qed.

Lemma applied2_head Z Z' X Y : applied2 Z Z' X Y -> head X = head Z.
Proof.
  induction 1; [reflexivity|].
  change (tApp na sa sb A B X a) with (mkApp (mk_app_annot na sa sb A B a) X).
  rewrite head_tapp. assumption.
Qed.


(** ** Application spines *)

Lemma lift_mkApps n k t l :
  lift n k (mkApps t l) = mkApps (lift n k t) (map (map_annot_k (lift n) k) l).
Proof.
  revert t; induction l as [|a l IH]; intro t; [reflexivity|].
  cbn [mkApps map]. rewrite IH. reflexivity.
Qed.

Lemma typing_spine_head Γ Z args T : typing Σ Γ (mkApps Z args) T -> ∑ T', typing Σ Γ Z T'.
Proof.
  revert T. induction args as [|a args IH] using rev_ind; intros T typed.
  - exists T. exact typed.
  - rewrite mkApps_snoc in typed. unfold mkApp in typed.
    destruct (inversion_App_parts typed) as (_ & _ & typedf & _). exact (IH _ typedf).
Qed.

(** The head of a nonempty typed spine is not a lift: lifts are typed at
    sorts, never at products. *)
Lemma spine_head_not_up Γ W b bs T : typing Σ Γ (mkApps W (b :: bs)) T -> unlifted W.
Proof.
  intro h. destruct (typing_spine_head Γ (mkApp b W) bs T h) as [T' hb].
  exact (PCUICErasureNormalDeterminism.app_head_not_up wfΣ hNorm hInj hb).
Qed.

Lemma whnf_spine_head Γ Z args : C.whnf Σ Γ (mkApps Z args) -> C.whnf Σ Γ Z.
Proof.
  induction args as [|a args IH] using rev_ind; intro normal; [exact normal|].
  rewrite mkApps_snoc in normal. unfold mkApp in normal.
  apply IH. eapply application_whnf_function; [eassumption|exact normal].
Qed.

(** The shapes a neutral term can take. *)
Definition neutral_shape (t : term) : bool :=
  match t with
  | tRel _ | tConst _ _ | tApp _ _ _ _ _ _ _ | tCase _ _ _ _ | tProj _ _ _ _ _ | tFix _ _ => true
  | _ => false
  end.

Lemma mkApps_fix_shape mfix idx args : neutral_shape (mkApps (tFix mfix idx) args) = true.
Proof. induction args as [|a args IH] using rev_ind; [reflexivity|]. rewrite mkApps_snoc. reflexivity. Qed.

Lemma whne_shape Γ t : C.whne Σ Γ t -> neutral_shape t = true.
Proof. intro neutral. unfold C.whne in neutral. depelim neutral; try reflexivity; apply mkApps_fix_shape. Qed.

(** A fixpoint spine is never a term of another shape. *)
Ltac refute_fix_spine :=
  match goal with
  | e : mkApps (tFix _ _) ?args = _ |- _ =>
      destruct args using rev_ind; [discriminate e|rewrite mkApps_snoc in e; discriminate e]
  | e : _ = mkApps (tFix _ _) ?args |- _ =>
      destruct args using rev_ind; [discriminate e|rewrite mkApps_snoc in e; discriminate e]
  | e : mkApps (tCoFix _ _) ?args = _ |- _ =>
      destruct args using rev_ind; [discriminate e|rewrite mkApps_snoc in e; discriminate e]
  | e : _ = mkApps (tCoFix _ _) ?args |- _ =>
      destruct args using rev_ind; [discriminate e|rewrite mkApps_snoc in e; discriminate e]
  end.

Lemma whnf_proj_scrutinee Γ p u params s c :
  C.whnf Σ Γ (tProj p u params s c) -> C.whne Σ Γ c.
Proof.
  intro normal. unfold C.whnf in normal. depelim normal; try refute_fix_spine.
  unfold C.whne in *. depelim normal; try refute_fix_spine. assumption.
Qed.

Lemma inversion_Proj_scrutinee Γ p u params s c T :
  typing Σ Γ (tProj p u params s c) T -> ∑ u' args, typing Σ Γ c (tInd p.(proj_ind) u' args).
Proof.
  intro h. depind h.
  all: first [solve [eexists; eexists; eassumption] | solve [eauto]].
Qed.

(** The certificates a neutral spine holds for its arguments and its head. *)
Definition spine_certificate Γ bound (a : app_annot) : Type :=
  ∑ A nA s m, C.deep_normal Σ Γ a.(aa_arg) m A nA s × nf_core_size m < bound.

Lemma spine_certificate_weaken Γ bound bound' a :
  bound <= bound' -> spine_certificate Γ bound a -> spine_certificate Γ bound' a.
Proof. intros le (A & nA & s & m & cert & lt). exists A, nA, s, m. split; [exact cert|lia]. Qed.

Lemma spine_certificates j (cert : C.certified_derivation Σ j) :
  forall Γ X n T S, j = C.nj_neutral Γ X n T S ->
  forall Z xs, X = mkApps Z xs -> isApp Z = false -> isFixApp Z = false ->
  All (spine_certificate Γ (nf_core_size n)) xs ×
  (xs <> [] -> ∑ nZ TZ SZ, C.deep_neutral Σ Γ Z nZ TZ SZ × nf_core_size nZ < nf_core_size n).
Proof.
  induction cert; intros Γ0 X0 n0 T0 S0 shape Z xs split nonapp nonfix; try discriminate shape.
  - injection shape as <- <- <- <- <-.
    destruct xs as [|a xs] using rev_ind; [|rewrite mkApps_snoc in split; discriminate split].
    split; [constructor|intro absurd; contradiction].
  - injection shape as <- <- <- <- <-.
    destruct xs as [|a xs] using rev_ind; [|rewrite mkApps_snoc in split; discriminate split].
    split; [constructor|intro absurd; contradiction].
  - injection shape as <- <- <- <- <-.
    destruct xs as [|a0 xs] using rev_ind.
    + cbn in split. subst Z. discriminate nonapp.
    + rewrite mkApps_snoc in split. unfold mkApp in split.
      injection split as eNa eSa eSb eA eB ef ea. subst f.
      destruct (IHcert2 _ _ _ _ _ eq_refl Z xs eq_refl nonapp nonfix) as [argsCerts headCert].
      split.
      * apply All_app_inv.
        { eapply All_impl; [exact argsCerts|]. intros x. apply spine_certificate_weaken. cbn [PCUICNormalCoreSize.nf_core_size]. lia. }
        constructor; [|constructor]. unfold spine_certificate. exists A, nA, sA, narg.
        split; [rewrite <- ea; exact cert5|cbn [PCUICNormalCoreSize.nf_core_size]; lia].
      * intros _. destruct xs as [|a1 xs].
        { exists nf, (tProd na' sA' sB' A' B'), S. split; [exact cert2|cbn [PCUICNormalCoreSize.nf_core_size]; lia]. }
        destruct (headCert ltac:(discriminate)) as (n'' & T'' & S'' & cert' & lt).
        exists n'', T'', S''. split; [exact cert'|cbn [PCUICNormalCoreSize.nf_core_size]; lia].
  - injection shape as <- <- <- <- <-.
    destruct xs as [|a xs] using rev_ind; [|rewrite mkApps_snoc in split; discriminate split].
    split; [constructor|intro absurd; contradiction].
  - injection shape as <- <- <- <- <-.
    destruct xs as [|a xs] using rev_ind; [|rewrite mkApps_snoc in split; discriminate split].
    split; [constructor|intro absurd; contradiction].
  - injection shape as <- <- <- <- <-.
    destruct xs as [|a xs] using rev_ind; [|rewrite mkApps_snoc in split; discriminate split].
    split; [constructor|intro absurd; contradiction].
  - injection shape as <- <- <- <- <-.
    destruct xs as [|a xs] using rev_ind; [|rewrite mkApps_snoc in split; discriminate split].
    split; [constructor|intro absurd; contradiction].
  - injection shape as <- <- <- <- <-. exfalso.
    destruct (mkApps_notApp_inj (tFix mfix idx) _ _ _ eq_refl nonapp split) as [<- _].
    discriminate nonfix.
  - injection shape as <- <- <- <- <-.
    match goal with IH : _ |- _ => exact (IH _ _ _ _ _ eq_refl Z xs split nonapp nonfix) end.
  - injection shape as <- <- <- <- <-.
    match goal with IH : _ |- _ => exact (IH _ _ _ _ _ eq_refl Z xs split nonapp nonfix) end.
Qed.

(** Agreement of two spines: equal lengths, agreeing heads, convertible arguments. *)
Lemma agree_spine_inv Γ : forall args bargs Z W,
  isApp Z = false -> isApp W = false ->
  declarative_neutral_agree Σ Γ (mkApps Z args) (mkApps W bargs) ->
  (#|args| = #|bargs|) × declarative_neutral_agree Σ Γ Z W ×
  All2 (fun a b => ∑ A, convSpec0 typing Σ Γ  a.(aa_arg) b.(aa_arg) A) args bargs.
Proof.
  intros args. induction args as [|a args IH] using rev_ind; intros bargs Z W nonappZ nonappW agree.
  - destruct bargs as [|b bargs] using rev_ind.
    + split; [reflexivity|split; [exact agree|constructor]].
    + exfalso. cbn in agree. rewrite mkApps_snoc in agree. unfold mkApp in agree.
      destruct Z; try discriminate nonappZ; depelim agree.
  - destruct bargs as [|b bargs] using rev_ind.
    + exfalso. cbn in agree. rewrite mkApps_snoc in agree. unfold mkApp in agree.
      destruct W; try discriminate nonappW; depelim agree.
    + rewrite !mkApps_snoc in agree. unfold mkApp in agree.
      destruct (declarative_neutral_app_left agree)
        as (na' & sa' & sb' & A' & B' & g & b' & eq & _ & _ & _ & _ & _ & _ & argsConv & heads).
      injection eq as <- <- <- <- <- <- <-.
      destruct (IH bargs Z W nonappZ nonappW heads) as [len [headsAgree argsAgree]].
      split; [rewrite !length_app; cbn; lia|split; [exact headsAgree|]].
      apply All2_app; [exact argsAgree|]. constructor; [|constructor].
      eexists. exact argsConv.
Qed.

(** A certificate of a lifted term yields one of the term itself, of the same size. *)
Lemma certificate_strengthening Γ Δ a A s m T nT sT :
  wf_local Σ (Γ ,,, Δ) -> typing Σ Γ a A -> typing Σ Γ A (tSort s) ->
  C.deep_normal Σ (Γ ,,, Δ) (lift0 #|Δ| a) m T nT sT ->
  ∑ m' nA, C.deep_normal Σ Γ a m' A nA s × nf_core_size m' = nf_core_size m.
Proof.
  intros wfExtended typeda sorted lifted.
  destruct (hNorm.(C.deep_type_normalization_in) typeda sorted) as [nA [n certa]].
  pose proof (ren := nren_weaken Γ Δ [] wfExtended : nren (Σ := Σ) Γ (Γ ,,, Δ) (lift_renaming #|Δ| 0)).
  pose proof (certified_derivation_rename (wfΣ := wfΣ) certa _ _ ren) as ra.
  cbn [nj_rename_goal nj_rename nj_ctx] in ra.
  rewrite <- !lift_rename in ra.
  destruct (joint_comparison_induction wfΣ hNorm hInj hComparison (S (nf_size (rename_nf (lift_renaming #|Δ| 0) n))))
    as [_ [terms _]].
  pose proof (agree := terms _ (Nat.lt_succ_diag_r _) _ _ _ _ _ _ _ _ _ _ _ _
    (normal_ctx_bridge_refl wfExtended) ra lifted
    (conv_Refl _ _ _  _ _ (C.deep_normal_soundness Σ _ _ _ _ _ _ lifted))).
  exists n, nA. split; [exact certa|].
  rewrite <- (nf_core_size_rename (lift_renaming #|Δ| 0) n). exact (normal_form_eqb_size _ _ _ agree).
Qed.

(** Strengthening at the top of the context. *)
Lemma conversion_strengthening0 Γ Δ a b A s T :
  wf_local Σ (Γ ,,, Δ) -> typing Σ Γ a A -> typing Σ Γ b A -> typing Σ Γ A (tSort s) ->
  convSpec0 typing Σ (Γ ,,, Δ)  (lift0 #|Δ| a) (lift0 #|Δ| b) T ->
  convSpec0 typing Σ Γ  a b A.
Proof.
  intros wfExtended typeda typedb sorted lifted.
  exact (conversion_strengthening Γ Δ [] a b A s T wfExtended typeda typedb sorted lifted).
Qed.

Lemma isApp_lift n k Z : isApp (lift n k Z) = isApp Z.
Proof. destruct Z; reflexivity. Qed.

(** The scrutinee of a neutral projection has a smaller certificate. *)
Lemma neutral_proj_certificate j (cert : C.certified_derivation Σ j) :
  forall Γ p u params s c n T S, j = C.nj_neutral Γ (tProj p u params s c) n T S ->
  ∑ nc Tc Sc, C.deep_neutral Σ Γ c nc Tc Sc × nf_core_size nc < nf_core_size n.
Proof.
  induction cert; intros Γ0 p0 u0 params0 s0 c0' n0 T0 S0 shape; try discriminate shape.
  - injection shape as <- <- <- <- <- <- <- <- <-.
    exists nc, (tInd p.(proj_ind) u' args), src. split; [exact cert4|cbn [PCUICNormalCoreSize.nf_core_size]; lia].
  - injection shape as _ split _ _ _. refute_fix_spine.
  - injection shape as <- -> <- <- <-. match goal with IH : _ |- _ => exact (IH _ _ _ _ _ _ _ _ _ eq_refl) end.
- injection shape as <- -> <- <- <-. match goal with IH : _ |- _ => exact (IH _ _ _ _ _ _ _ _ _ eq_refl) end.
Qed.

(** ** The argument walk of two application spines *)

(** The arguments are compared left to right once the heads are known to be
    convertible; each positive answer makes the next pair of heads convertible. *)
Lemma spine_walk bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child) Γ Δ
  (wfExtended : wf_local Σ (Γ ,,, Δ)) :
  forall args bargs Z W TZ TW,
  typing Σ Γ (mkApps Z args) TZ -> typing Σ Γ (mkApps W bargs) TW ->
  All (spine_certificate (Γ ,,, Δ) bound) (map (map_annot_k (lift #|Δ|) 0) args) ->
  #|args| = #|bargs| ->
  (∑ T, convSpec0 typing Σ Γ  Z W T) ->
  exists answer,
    exec (Untyped.all_conv (trans_local Γ) (map (fun a => trans a.(aa_arg)) args)
      (map (fun a => trans a.(aa_arg)) bargs)) (Some answer) /\
    (All2 (fun a b => ∑ A, convSpec0 typing Σ (Γ ,,, Δ)  (lift0 #|Δ| a.(aa_arg)) (lift0 #|Δ| b.(aa_arg)) A)
      args bargs -> answer = true).
Proof.
  intros args. induction args as [|a args IH]; intros bargs Z W TZ TW typedZ typedW certs len heads.
  - destruct bargs; [|discriminate len].
    exists true. split; [constructor|reflexivity].
  - destruct bargs as [|b bargs]; [discriminate len|]. cbn [length] in len.
    cbn [map] in certs. depelim certs. rename certs into certsRest.
    match goal with h : spine_certificate _ _ _ |- _ => rename h into certa end.
    destruct certa as (A0 & nA0 & s0 & m & certLifted & lt).
    cbn [mkApps] in typedZ, typedW.
    destruct (typing_spine_head _ _ _ _ typedZ) as [T1 typedApp].
    destruct (typing_spine_head _ _ _ _ typedW) as [T2 typedApp'].
    unfold mkApp in typedApp, typedApp'.
    destruct (inversion_App_parts typedApp) as (hj & hB & hZ & ha).
    destruct (inversion_App_parts typedApp') as (hj' & hB' & hW & hb).
    pose proof (sortedA := conv_boundary_vass_typ hj).
    pose proof (sortedA' := conv_boundary_vass_typ hj').
    destruct heads as [T headsConv].
    pose proof (headsProd := conversion_retype wfΣ headsConv hZ).
    destruct (conv_typing wfΣ _  _ _ _ headsProd) as [_ hW'].
    destruct (annotated_typing_boundary (wfΣ := wfΣ) hZ) as [r sortedProd].
    destruct (annotated_typing_boundary (wfΣ := wfΣ) hW) as [r' sortedProd'].
    pose proof (products := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ hW' hW).
    destruct (PCUICSafeConversionElChains.chain_products_domains wfΣ hNorm hInj sortedProd sortedProd' products)
      as (_ & _ & domains).
    cbn [aa_arg map_annot_k] in certLifted.
    destruct (certificate_strengthening _ _ _ _ _ _ _ _ _ wfExtended ha sortedA certLifted) as (m' & nA & certa & size).
    assert (smaller : task_size (utask_values Γ a.(aa_arg) b.(aa_arg) _ b.(aa_dom) _ b.(aa_sdom) m' nA certa) < bound).
    { cbn [task_size]. lia. }
    destruct (ih _ smaller ha hb sortedA sortedA' (inl domains)) as [answer [graphC [soundC completeC]]].
    destruct answer.
    + destruct (untyped_convertible_conversion
        wfΣ hInj hHeads hNorm hComparison (soundC eq_refl) ha hb domains) as [argsConv].
      pose proof (newHeads := reconstructed_application_conversion wfΣ hInj hNorm headsProd argsConv hW).
      destruct (IH bargs _ _ _ _ typedZ typedW certsRest ltac:(lia) (_; newHeads)) as [answer [graphRest correctRest]].
      exists answer. split.
      * cbn [map Untyped.all_conv]. unfold Untyped.and_then.
        exact (graph_bind _ _ _ _ (exec_conv _ _ _ _ graphC) graphRest).
      * intro agree. depelim agree. apply correctRest. assumption.
    + exists false. split.
      * cbn [map Untyped.all_conv]. unfold Untyped.and_then.
        exact (graph_bind _ _ _ _ (exec_conv _ _ _ _ graphC) (returns_ret _)).
      * intro agree. depelim agree.
        match goal with h : ∑ _, convSpec0 _ _ _  _ _ _ |- _ => destruct h as [A1 convLifted] end.
        pose proof (hbA := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym domains) hb).
        pose proof (unlifted := conversion_strengthening0 _ _ _ _ _ _ _ wfExtended ha hbA sortedA convLifted).
        exact (completeC (inl (conversion_join wfΣ unlifted))).
Qed.

(** ** Heads of neutral spines *)

Lemma whne_spine_head Γ Z args :
  isApp Z = false -> isFixApp Z = false -> C.whne Σ Γ (mkApps Z args) -> C.whne Σ Γ Z.
Proof.
  intros nonapp nonfix. induction args as [|a args IH] using rev_ind; [auto|].
  rewrite mkApps_snoc. intro neutral. unfold C.whne in neutral. depelim neutral.
  all: try solve [apply IH; assumption].
  all: match goal with
    | x : mkApps ?z ?l = PCUICAst.mkApp ?n5 (PCUICAst.mkApp ?n4 (PCUICAst.mkApp ?n3 (PCUICAst.mkApp ?n2 (PCUICAst.mkApp ?n1 (tConst ?c ?u))))) |- _ =>
      change (mkApps z l = mkApps (tConst c u) [n1; n2; n3; n4; n5]) in x;
      destruct (mkApps_notApp_inj z (tConst c u) _ _ nonapp eq_refl x) as [-> _];
      eapply C.dn_whne_const; [eassumption|eapply (quot_constant_body wfΣ); eassumption]
    | x : mkApps ?z ?l = PCUICAst.mkApp ?n4 (PCUICAst.mkApp ?n3 (PCUICAst.mkApp ?n2 (PCUICAst.mkApp ?n1 (tConst ?c ?u)))) |- _ =>
      change (mkApps z l = mkApps (tConst c u) [n1; n2; n3; n4]) in x;
      destruct (mkApps_notApp_inj z (tConst c u) _ _ nonapp eq_refl x) as [-> _];
      eapply C.dn_whne_const; [eassumption|eapply (quot_constant_body wfΣ); eassumption]
    | x : _ = mkApps (tFix ?mfix ?idx) _ |- _ =>
      destruct (mkApps_notApp_inj (tFix mfix idx) Z _ _ eq_refl nonapp (eq_trans (eq_sym x) (eq_sym (mkApps_snoc Z args a)))) as [<- _];
      discriminate nonfix
    | x : mkApps (tFix ?mfix ?idx) _ = _ |- _ =>
      destruct (mkApps_notApp_inj (tFix mfix idx) Z _ _ eq_refl nonapp (eq_trans x (eq_sym (mkApps_snoc Z args a)))) as [<- _];
      discriminate nonfix
    end.
Qed.

(** The head of a certified neutral spine has a certificate of at most the
    same size. *)
Lemma head_certificate Γ Z xs n T S :
  C.deep_neutral Σ Γ (mkApps Z xs) n T S -> isApp Z = false -> isFixApp Z = false ->
  ∑ nZ TZ SZ, C.deep_neutral Σ Γ Z nZ TZ SZ × nf_core_size nZ <= nf_core_size n.
Proof.
  intros cert nonapp nonfix. destruct xs as [|a xs].
  - exists n, T, S. split; [exact cert|lia].
  - destruct (spine_certificates _ cert _ _ _ _ _ eq_refl Z (a :: xs) eq_refl nonapp nonfix) as [_ heads].
    destruct (heads ltac:(discriminate)) as (nZ & TZ & SZ & certZ & lt).
    exists nZ, TZ, SZ. split; [exact certZ|lia].
Qed.

(** ** Template shapes of weak head normal forms *)

Definition template_plain_shape (y : T.term) : bool :=
  match y with
  | T.tCast _ _ _ | T.tLetIn _ _ _ _ | T.tEvar _ _ | T.tVar _ => false
  | _ => true
  end.

Lemma template_mkApps_plain h xs : template_plain_shape h = true -> template_plain_shape (T.mkApps h xs) = true.
Proof. intro plain. destruct xs; [exact plain|]. destruct h; try discriminate plain; reflexivity. Qed.

Lemma template_mkApps_cons_plain h x xs : template_plain_shape (T.mkApps h (x :: xs)) = true.
Proof. destruct h; reflexivity. Qed.

Lemma whne_trans_plain Γ Y : C.whne Σ Γ Y -> template_plain_shape (trans Y) = true.
Proof.
  intro normal. unfold C.whne in normal. depelim normal; try reflexivity.
  all: try solve [cbn [trans]; apply template_mkApps_cons_plain].
  all: rewrite trans_mkApps; apply template_mkApps_plain; reflexivity.
Qed.

(** A weak head normal arity lift lifts a weak head normal form: it is
    neither neutral nor a spine. *)
Lemma whnf_upA_inv Γ T s' f : C.whnf Σ Γ (tUpA T s' f) -> C.whnf Σ Γ f.
Proof.
  intro normal. unfold C.whnf in normal. depelim normal.
  all: try solve [exfalso; eapply PCUICNormalComplete.certified_whne_not_upA; eassumption].
  all: try solve [exfalso; match goal with
    | e : mkApps _ ?args = tUpA _ _ _ |- _ =>
        destruct args using rev_ind; [discriminate e|rewrite mkApps_snoc in e; discriminate e]
    | e : tUpA _ _ _ = mkApps _ ?args |- _ =>
        destruct args using rev_ind; [discriminate e|rewrite mkApps_snoc in e; discriminate e]
    end].
  assumption.
Qed.

Lemma head_app_head t : head t = app_head t.
Proof.
  induction t; try reflexivity.
  match goal with |- head (tApp ?na ?sA ?sB ?A ?B ?f ?a) = _ =>
    change (head (tApp na sA sB A B f a)) with (head (mkApp (mk_app_annot na sA sB A B a) f)) end.
  rewrite head_tapp. assumption.
Qed.

(** A weak head normal form that is not itself an arity lift is plain: an
    applied arity lift steps (note 99). *)
Lemma whnf_plain Γ Y : C.whnf Σ Γ Y -> match Y with tUpA _ _ _ => False | _ => True end -> plain Y.
Proof.
  intros normal root. unfold plain. rewrite <- head_app_head.
  destruct (isApp Y) eqn:app.
  - pose proof (e := PCUICNormalComplete.certified_whnf_head_not_upA_all _ normal). cbn beta iota in e.
    specialize (e app). destruct (head Y); try exact I. discriminate e.
  - assert (e : head Y = Y) by (destruct Y; try reflexivity; discriminate app).
    rewrite e. exact root.
Qed.

Lemma whnf_spine_plain Γ Y : C.whnf Σ Γ Y -> PCUICErasureNormalDeterminism.not_up Y ->
  match Y with tUpA _ _ _ => False | _ => True end -> spine_plain Y.
Proof.
  intros normal nu root. unfold spine_plain.
  assert (e : strip_up Y = Y) by (clear - nu; destruct Y; first [contradiction|reflexivity]).
  rewrite e. exact (whnf_plain _ _ normal root).
Qed.

(** A term whose type has a head that is not a product is not an arity
    lift: an arity lift has a product type (note 99). *)
Lemma nonproduct_not_upA Γ t A H s :
  typing Σ Γ t A -> convSpec0 typing Σ Γ A H (tSort s) -> C.whnf Σ Γ H ->
  (forall na sA sB A0 B, H <> tProd na sA sB A0 B) ->
  match t with tUpA _ _ _ => False | _ => True end.
Proof.
  intros typed conv normal notProd. destruct t; try exact I.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts typed)
    as (na0 & sA0 & sB0 & A0 & B0 & s0 & sT & sU & eP & hg & hP & hc & ws' & ls & hU).
  match type of eP with ?T = _ => subst T end.
  pose proof (hup := type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg hP hc (PCUICTyping.typing_tUpA_relevant typed) ws' ls hU). cbn [arity_up] in hup.
  destruct (conv_typing wfΣ _ _ _ _ conv) as [_ sortedH].
  pose proof (ch := PCUICConversionChain.chain_trans
    (PCUICConversionChain.chain_sym (PCUICConversionChain.chain_cons (s; conv) (PCUICConversionChain.chain_nil _ _ _)))
    (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ typed hup)).
  destruct (PCUICArityRaise.raise_prod_target wfΣ hNorm hInj sortedH normal (PCUICArityRaise.raise_chain _ _ _ _ ch))
    as (na1 & sa1 & sb1 & A1 & B1 & e).
  exact (notProd _ _ _ _ _ e).
Qed.

(** The root predicate of a plain weak head normal form. *)
Definition not_upA (t : term) : Prop := match t with tUpA _ _ _ => False | _ => True end.

(** Below the arity lifts of a weak head normal form sits a weak head normal
    form with the same erasure that is no lift at all (note 99). *)
Lemma whnf_upA_core Y : forall Γ TY, typing Σ Γ Y TY -> C.whnf Σ Γ Y -> unlifted Y ->
  ∑ Y0 TY0, typing Σ Γ Y0 TY0 × C.whnf Σ Γ Y0 × PCUICErasureNormalDeterminism.not_up Y0 × not_upA Y0 ×
    (trans Y0 = trans Y) × ((Y0 = Y) + (not_upA Y -> False)).
Proof.
  induction Y; intros Γ TY typed normal nu.
  18:{ destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts typed)
         as (na0 & sA0 & sB0 & A0 & B0 & s0 & sT & sU & eP & hg & _).
       match type of eP with ?T = _ => subst T end.
       assert (nuf : unlifted Y2).
       { destruct Y2; try exact I. exact (up_not_prod wfΣ hNorm hInj hg). }
       destruct (IHY2 _ _ hg (whnf_upA_inv _ _ _ _ normal) nuf) as (Y0 & TY0 & typed0 & normal0 & nu0 & root0 & e0 & _).
       exists Y0, TY0. repeat split; try assumption. right. intro root. exact root. }
  all: try (exfalso; exact nu).
  all: match type of typed with typing _ _ ?Y0 _ => exists Y0, TY end; repeat split; try eassumption; try exact I; left; reflexivity.
Qed.

Fixpoint upA_depth (t : term) : nat :=
  match t with tUpA _ _ f => S (upA_depth f) | _ => 0 end.

Lemma whnf_trans_plain_all n : forall Γ Y, upA_depth Y = n -> C.whnf Σ Γ Y -> template_plain_shape (trans Y) = true.
Proof.
  induction n; intros Γ Y depth normal.
  all: unfold C.whnf in normal; depelim normal; try reflexivity.
  all: try (match goal with |- context [trans (tPrim ?q)] => destruct q as [? []]; reflexivity end).
  all: try solve [cbn [trans]; apply template_mkApps_plain; reflexivity].
  all: try solve [rewrite trans_mkApps; apply template_mkApps_plain; reflexivity].
  all: try solve [cbn [trans]; first [reflexivity | eapply whne_trans_plain; eassumption]].
  all: try solve [eapply whne_trans_plain; eassumption].
  all: cbn [trans]; cbn [upA_depth] in depth; first [discriminate depth|injection depth as depth].
  all: eapply IHn; eassumption.
Qed.

Lemma whnf_trans_plain Γ Y TY (typed : typing Σ Γ Y TY) :
  C.whnf Σ Γ Y -> template_plain_shape (trans Y) = true.
Proof. exact (whnf_trans_plain_all _ Γ Y eq_refl). Qed.

Lemma trans_head_plain Z : isApp Z = false -> template_plain_shape (trans Z) = true ->
  T.mkApps (trans Z) [] = trans Z.
Proof. reflexivity. Qed.

(** Translated heads of ordinary spines are not applications or global heads. *)
Lemma trans_rel_const_proj_head Z : match Z with tRel _ | tConst _ _ | tProj _ _ _ _ _ => True | _ => False end ->
  forall xs, xs <> [] -> T.mkApps (trans Z) xs = T.tApp (trans Z) xs.
Proof. intros shape xs nonempty. destruct xs; [congruence|]. destruct Z; try contradiction; reflexivity. Qed.

Lemma trans_rel_const_proj_global Z : match Z with tRel _ | tConst _ _ | tProj _ _ _ _ _ => True | _ => False end ->
  template_global_head (trans Z) = false.
Proof. intro shape. destruct Z; try contradiction; reflexivity. Qed.

(** ** Agreement determines the shape of the right operand *)

Lemma lift_rel_inv k W j : isApp W = false -> lift0 k W = tRel (k + j) -> W = tRel j.
Proof.
  intros _ e. destruct W; try discriminate e. cbn in e. injection e as e. f_equal. lia.
Qed.

Lemma lift_const_inv k W c u : lift0 k W = tConst c u -> W = tConst c u.
Proof. intro e. destruct W; try discriminate e; cbn in e. exact e. Qed.

Lemma lift_proj_inv k W p u params s c :
  lift0 k W = tProj p u params s c ->
  ∑ params' c', W = tProj p u params' s c' × params = map (lift0 k) params' × c = lift0 k c'.
Proof.
  intro e. destruct W; try discriminate e. cbn in e. injection e as <- <- <- <- <-.
  eexists _, _. split; [reflexivity|split; reflexivity].
Qed.

(** Agreement of two lifted spines: lengths, heads and arguments agree. *)
Lemma agree_spine_lifted Γ Δ Z args W bargs extra :
  isApp Z = false -> isApp W = false ->
  declarative_neutral_agree Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| (mkApps Z args)) extra)
    (mkApps (lift0 #|Δ| (mkApps W bargs)) extra) ->
  (#|args| = #|bargs|) × declarative_neutral_agree Σ (Γ ,,, Δ) (lift0 #|Δ| Z) (lift0 #|Δ| W) ×
  All2 (fun a b => ∑ A, convSpec0 typing Σ (Γ ,,, Δ)  (lift0 #|Δ| a.(aa_arg)) (lift0 #|Δ| b.(aa_arg)) A) args bargs.
Proof.
  intros nonappZ nonappW agree. rewrite !lift_mkApps, <- !mkApps_app in agree.
  destruct (agree_spine_inv _ _ _ _ _ ltac:(rewrite isApp_lift; exact nonappZ)
    ltac:(rewrite isApp_lift; exact nonappW) agree) as (len & heads & walk).
  assert (len' : #|args| = #|bargs|) by (rewrite !length_app, !length_map in len; lia).
  split; [exact len'|split; [exact heads|]].
  assert (lenMap : #|map (map_annot_k (lift #|Δ|) 0) args| = #|map (map_annot_k (lift #|Δ|) 0) bargs|)
    by (rewrite !length_map; exact len').
  destruct (All2_app_inv _ _ _ _ _ _ _ lenMap walk) as [walk' _].
  apply All2_map_inv in walk'. exact walk'.
Qed.

Definition ordinary_head (Z : term) : Prop :=
  match Z with tRel _ | tConst _ _ | tProj _ _ _ _ _ => True | _ => False end.

Lemma agree_rel_head Γ Δ i W :
  isApp W = false -> declarative_neutral_agree Σ (Γ ,,, Δ) (lift0 #|Δ| (tRel i)) (lift0 #|Δ| W) -> W = tRel i.
Proof.
  intros nonapp agree. cbn [lift Nat.leb] in agree. depelim agree.
  apply (lift_rel_inv #|Δ| W i nonapp). congruence.
Qed.

Lemma agree_const_head Γ Δ c u W :
  isApp W = false -> declarative_neutral_agree Σ (Γ ,,, Δ) (lift0 #|Δ| (tConst c u)) (lift0 #|Δ| W) ->
  ∑ u', (W = tConst c u') × cmp_universe_instance (compare_universe Σ Conv) u u'.
Proof.
  intros nonapp agree. cbn [lift] in agree. depelim agree.
  exists u'. split; [apply (lift_const_inv #|Δ| W); congruence|assumption].
Qed.

Lemma agree_proj_head Γ Δ p u params s c W :
  isApp W = false ->
  declarative_neutral_agree Σ (Γ ,,, Δ) (lift0 #|Δ| (tProj p u params s c)) (lift0 #|Δ| W) ->
  ∑ u' params' s' c', (W = tProj p u' params' s' c') ×
    declarative_neutral_agree Σ (Γ ,,, Δ) (lift0 #|Δ| c) (lift0 #|Δ| c').
Proof.
  intros nonapp agree. cbn [lift] in agree. depelim agree.
  match goal with e : lift0 #|Δ| W = tProj _ _ _ _ _ |- _ =>
    destruct (lift_proj_inv _ _ _ _ _ _ _ e) as (params'' & c'' & -> & -> & ->) end.
  do 4 eexists. split; [reflexivity|eassumption].
Qed.

Lemma agree_head_ordinary Γ Δ Z W :
  ordinary_head Z -> isApp W = false ->
  declarative_neutral_agree Σ (Γ ,,, Δ) (lift0 #|Δ| Z) (lift0 #|Δ| W) ->
  ordinary_head W.
Proof.
  intros shape nonapp agree. destruct Z; try contradiction.
  - rewrite (agree_rel_head _ _ _ _ nonapp agree). exact I.
  - destruct (agree_const_head _ _ _ _ _ nonapp agree) as (u' & -> & _). exact I.
  - destruct (agree_proj_head _ _ _ _ _ _ _ _ nonapp agree) as (u' & params' & s' & c' & -> & _). exact I.
Qed.

Lemma ordinary_head_nonapp Z : ordinary_head Z -> isApp Z = false.
Proof. destruct Z; try contradiction; reflexivity. Qed.

Lemma ordinary_head_nonfix Z : ordinary_head Z -> isFixApp Z = false.
Proof. destruct Z; try contradiction; reflexivity. Qed.

Lemma ordinary_head_global Z : ordinary_head Z -> template_global_head (trans Z) = false.
Proof. destruct Z; try contradiction; reflexivity. Qed.

Lemma ordinary_head_spine Z xs : ordinary_head Z -> xs <> [] -> T.mkApps (trans Z) xs = T.tApp (trans Z) xs.
Proof. intros shape nonempty. destruct xs; [congruence|]. destruct Z; try contradiction; reflexivity. Qed.

Lemma template_mkApps_cons_app h x xs : ∑ f ys, T.mkApps h (x :: xs) = T.tApp f ys.
Proof. destruct h; do 2 eexists; reflexivity. Qed.

Lemma global_heads_right_global f g :
  template_global_head f = false -> template_global_head g = true ->
  Untyped.global_heads universes f g = Some (Some false).
Proof. intros nf ng. destruct f; try discriminate nf; destruct g; try discriminate ng; reflexivity. Qed.

Lemma neutral_exec_graph Γ' x y answer :
  exec (Untyped.neutral Γ' x y) (Some answer) -> graph body (untyped_neutral Γ' x y) (Some answer).
Proof. intro e. unfold Untyped.neutral in e. depelim e. depelim e. assumption. Qed.

(** ** Completeness of the neutral step *)

(** The checker's verdict on two neutrals, read in an extended context where
    the left operand is certified: agreement of the lifted operands forces a
    positive answer. *)
Definition neutral_progress Γ Δ extra X Y : Prop :=
  exists answer, exec (Untyped.neutral (trans_local Γ) (trans X) (trans Y)) (Some answer) /\
    (declarative_neutral_agree Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| X) extra) (mkApps (lift0 #|Δ| Y) extra) -> answer = true).

Lemma neutral_progress_of_step Γ Δ extra X Y answer :
  exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans X) (trans Y)) (Some answer) ->
  (declarative_neutral_agree Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| X) extra) (mkApps (lift0 #|Δ| Y) extra) -> answer = true) ->
  neutral_progress Γ Δ extra X Y.
Proof.
  intros e c. exists answer. split; [exact (exec_neutral _ _ _ _ (neutral_graph _ _ _ _ e))|exact c].
Qed.

(** The induction hypothesis of the inner induction on certificates. *)
Definition neutral_ih bound k : Prop :=
  forall n, nf_core_size n < k -> forall Γ Δ X Y extra T S,
  wf_local Σ (Γ ,,, Δ) -> (∑ TX, typing Σ Γ X TX) -> (∑ TY, typing Σ Γ Y TY) ->
  C.whne Σ Γ X -> C.whnf Σ Γ Y ->
  C.deep_neutral Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| X) extra) n T S -> nf_core_size n <= bound ->
  neutral_progress Γ Δ extra X Y.

(** The right operand of a neutral comparison is read below its lifts: the
    checker sees the erasure, which a sort lift and an arity lift share with
    the term they lift, and no agreement relates a neutral to a lift. *)
Lemma whnf_lift_cases Γ Y TY (run : T.term -> bool -> Prop) (agree : term -> Type) :
  typing Σ Γ Y TY -> C.whnf Σ Γ Y ->
  (forall s0 s0' N, agree (tUp s0 s0' N) -> False) ->
  (forall T0 s1 f0, agree (tUpA T0 s1 f0) -> False) ->
  (forall Y' TY', typing Σ Γ Y' TY' -> C.whnf Σ Γ Y' -> PCUICErasureNormalDeterminism.not_up Y' -> not_upA Y' ->
    exists answer, run (trans Y') answer /\ (agree Y' -> answer = true)) ->
  exists answer, run (trans Y) answer /\ (agree Y -> answer = true).
Proof.
  intros typedY normalY noUp noUpA plain.
  assert (upY : (∑ s0 s0' N, Y = tUp s0 s0' N) + unlifted Y)
    by (destruct Y; try (right; exact I); left; do 3 eexists; reflexivity).
  destruct upY as [[s0 [s0' [N ->]]]|nuY].
  - destruct (inversion_tUp typedY) as [typedN _].
    pose proof (lc := lift_core_whnf Γ _ normalY I). cbn in lc. destruct lc as [normalN nuN].
    destruct (whnf_upA_core _ _ _ typedN normalN (not_up_unlifted _ nuN)) as (Y0 & TY0 & typed0 & normal0 & nu0 & root0 & e0 & _).
    destruct (plain _ _ typed0 normal0 nu0 root0) as [answer [ran _]].
    exists answer. split; [rewrite e0 in ran; exact ran|].
    intro agreed. destruct (noUp _ _ _ agreed).
  - destruct (whnf_upA_core _ _ _ typedY normalY nuY)
      as (Y0 & TY0 & typed0 & normal0 & nu0 & root0 & e0 & [->|lifted]).
    + exact (plain _ _ typed0 normal0 nu0 root0).
    + destruct (plain _ _ typed0 normal0 nu0 root0) as [answer [ran _]].
      exists answer. split; [rewrite e0 in ran; exact ran|].
      intro agreed.
      assert (shapeY : ∑ T0 s1 f0, Y = tUpA T0 s1 f0)
        by (clear - lifted; destruct Y; try (exfalso; apply lifted; exact I); do 3 eexists; reflexivity).
      destruct shapeY as (T0 & s1 & f0 & ->). destruct (noUpA _ _ _ agreed).
Qed.

(** An ordinary head applied to at least one argument. *)
Lemma applied_complete_plain bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  k (IHk : neutral_ih bound k) Γ Δ Z a args Y extra n T S TX TY :
  ordinary_head Z -> wf_local Σ (Γ ,,, Δ) ->
  typing Σ Γ (mkApps Z (a :: args)) TX -> typing Σ Γ Y TY ->
  C.whne Σ Γ (mkApps Z (a :: args)) -> C.whnf Σ Γ Y -> PCUICErasureNormalDeterminism.not_up Y -> not_upA Y ->
  C.deep_neutral Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| (mkApps Z (a :: args))) extra) n T S ->
  nf_core_size n <= k -> nf_core_size n <= bound ->
  neutral_progress Γ Δ extra (mkApps Z (a :: args)) Y.
Proof.
  intros shape wfExtended typedX typedY neutralX normalY nuY rootY cert lt small.
  assert (eY0 : strip_up Y = Y) by (clear - nuY; destruct Y; first [contradiction|reflexivity]).
  pose proof (spY := whnf_spine_plain _ _ normalY nuY rootY).
  set (X := mkApps Z (a :: args)) in *.
  pose proof (splitY := spine_mkApps Y). pose proof (nonappW := spine_head Y).
  destruct (spine Y) as [W bargs] eqn:spineY. cbn in splitY, nonappW.
  pose proof (nonappZ := ordinary_head_nonapp _ shape).
  pose proof (nonfixZ := ordinary_head_nonfix _ shape).
  pose proof (neutralZ := whne_spine_head _ _ _ nonappZ nonfixZ neutralX).
  pose proof (plainY := whnf_trans_plain _ _ _ typedY normalY).
  assert (erasedX : trans X = T.tApp (trans Z) (map (fun a => trans a.(aa_arg)) (a :: args))).
  { unfold X. rewrite trans_mkApps. apply ordinary_head_spine; [exact shape|discriminate]. }
  assert (certSpine : C.deep_neutral Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| Z) (map (map_annot_k (lift #|Δ|) 0) (a :: args) ++ extra)) n T S).
  { unfold X in cert. rewrite lift_mkApps, <- mkApps_app in cert. exact cert. }
  destruct (spine_certificates _ certSpine _ _ _ _ _ eq_refl _ _ eq_refl
    ltac:(rewrite isApp_lift; exact nonappZ) ltac:(destruct Z; try contradiction; reflexivity)) as [argCerts headCert].
  destruct (headCert ltac:(discriminate)) as (nZ & TZ & SZ & certZ & ltZ).
  destruct (typing_spine_head _ _ _ _ typedX) as [TZ' typedZ].
  assert (typedY' : typing Σ Γ (mkApps W bargs) TY) by (rewrite splitY; exact typedY).
  destruct (typing_spine_head _ _ _ _ typedY') as [TW typedW].
  assert (normalW : C.whnf Σ Γ W) by (apply (whnf_spine_head _ _ bargs); rewrite splitY; exact normalY).
  assert (agreeInv : declarative_neutral_agree Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| X) extra) (mkApps (lift0 #|Δ| Y) extra) ->
    (#|a :: args| = #|bargs|) × declarative_neutral_agree Σ (Γ ,,, Δ) (lift0 #|Δ| Z) (lift0 #|Δ| W) ×
    All2 (fun a b => ∑ A, convSpec0 typing Σ (Γ ,,, Δ)  (lift0 #|Δ| a.(aa_arg)) (lift0 #|Δ| b.(aa_arg)) A) (a :: args) bargs).
  { intro agree. rewrite <- splitY in agree. exact (agree_spine_lifted _ _ _ _ _ _ extra nonappZ nonappW agree). }
  assert (typedX' : typing Σ Γ (mkApps Z (a :: args)) TX) by exact typedX.
  clearbody X.
  enough (stepped : exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans X) (trans Y)) (Some answer) /\
    (declarative_neutral_agree Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| X) extra) (mkApps (lift0 #|Δ| Y) extra) -> answer = true)).
  { destruct stepped as [answer [e c]]. exact (neutral_progress_of_step _ _ _ _ _ _ e c). }
  unfold Untyped.neutral_step.
  destruct (template_partial_shortcut (trans X) (trans Y) && Untyped.untyped_stuck (trans X) && Untyped.untyped_stuck (trans Y)); cbv beta iota.
  { exists true. split; [constructor|reflexivity]. }
  rewrite erasedX.
  destruct (trans Y) eqn:eY; cbv beta iota.
  all: try (cbn in plainY; discriminate plainY).
  all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
    intro agree; destruct (agreeInv agree) as [len _]; exfalso;
    destruct bargs as [|b bs]; [cbn in len; discriminate len|];
    rewrite <- splitY, trans_mkApps in eY; cbn [map] in eY;
    destruct (template_mkApps_cons_app (trans W) (trans b.(aa_arg)) (map (fun a => trans a.(aa_arg)) bs))
      as (f' & ys' & e'); rewrite e' in eY; discriminate eY).
  match type of eY with _ = T.tApp ?h ?l => rename h into g; rename l into ys end.
  destruct (template_global_head g) eqn:globalG.
  - rewrite (global_heads_right_global _ _ (ordinary_head_global _ shape) globalG).
    exists false. split.
    { destruct (Nat.eqb _ _); cbv beta iota; constructor. }
    intro agree. destruct (agreeInv agree) as [len [heads _]]. exfalso.
    pose proof (shapeW := agree_head_ordinary _ _ _ _ shape nonappW heads).
    assert (nonemptyB : map (fun a => trans a.(aa_arg)) bargs <> [])
      by (destruct bargs; [cbn in len; discriminate len|discriminate]).
    rewrite <- splitY, trans_mkApps, (ordinary_head_spine _ _ shapeW nonemptyB) in eY.
    injection eY as eHead _.
    rewrite <- eHead, (ordinary_head_global _ shapeW) in globalG. discriminate globalG.
  - destruct (ordinary_application_origin wfΣ hInj hNorm typedY spY eY globalG) as [nonemptyB [headEq argsEq]].
    rewrite eY0, spineY in nonemptyB, headEq, argsEq. cbn in nonemptyB, headEq, argsEq.
    subst g ys.
    rewrite (global_heads_none _ _ (ordinary_head_global _ shape) globalG).
    destruct (Nat.eqb_spec #|map (fun a => trans a.(aa_arg)) (a :: args)| #|map (fun a => trans a.(aa_arg)) bargs|)
      as [len|len]; cbv beta iota.
    + rewrite !length_map in len.
      assert (certZ' : C.deep_neutral Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| Z) []) nZ TZ SZ) by exact certZ.
      destruct (IHk nZ ltac:(lia) Γ Δ Z W [] TZ SZ wfExtended (_; typedZ) (_; typedW) neutralZ normalW certZ' ltac:(lia))
        as [b [execHead correctHead]].
      destruct b.
      * pose proof (headsRelated := neutral_answer_sound Γ Z W (neutral_exec_graph _ _ _ _ execHead)
          ltac:(destruct Z; try contradiction; exact I)
          ltac:(destruct bargs as [|b bs]; [cbn in len; lia|exact (spine_head_not_up _ _ _ _ _ typedY')])
          ltac:(destruct Z; try contradiction; exact I)
          ltac:(pose proof (pw := spine_head_plain _ spY eY0); rewrite spineY in pw; exact pw)).
        destruct (neutral_ordinary_head wfΣ hInj hNorm typedX' ltac:(discriminate)
          ltac:(destruct Z; try contradiction; exact I) (ordinary_head_global _ shape) headsRelated
          _ _ typedZ typedW) as [headsConv].
        destruct (All_app argCerts) as [certs _].
        destruct (spine_walk bound ih Γ Δ wfExtended (a :: args) bargs Z W _ _ typedX' typedY'
          (All_impl certs (fun x => spine_certificate_weaken _ _ _ x small)) len (_; headsConv))
          as [answer [walk correct]].
        exists answer. split.
        { unfold Untyped.and_then. exact (graph_bind _ _ _ _ execHead walk). }
        intro agree. destruct (agreeInv agree) as [_ [_ argsAgree]]. exact (correct argsAgree).
      * exists false. split.
        { unfold Untyped.and_then. exact (graph_bind _ _ _ _ execHead (returns_ret _)). }
        intro agree. destruct (agreeInv agree) as [_ [heads _]]. discriminate (correctHead heads).
    + exists false. split; [constructor|].
      intro agree. destruct (agreeInv agree) as [len' _]. rewrite !length_map in len. exact (False_ind _ (len len')).
Qed.

Lemma applied_complete bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  k (IHk : neutral_ih bound k) Γ Δ Z a args Y extra n T S TX TY :
  ordinary_head Z -> wf_local Σ (Γ ,,, Δ) ->
  typing Σ Γ (mkApps Z (a :: args)) TX -> typing Σ Γ Y TY ->
  C.whne Σ Γ (mkApps Z (a :: args)) -> C.whnf Σ Γ Y ->
  C.deep_neutral Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| (mkApps Z (a :: args))) extra) n T S ->
  nf_core_size n <= k -> nf_core_size n <= bound ->
  neutral_progress Γ Δ extra (mkApps Z (a :: args)) Y.
Proof.
  intros shape wfExtended typedX typedY neutralX normalY cert lt small.
  assert (upY : (∑ s0 s0' N, Y = tUp s0 s0' N) + unlifted Y)
    by (destruct Y; try (right; exact I); left; do 3 eexists; reflexivity).
  destruct upY as [[s0 [s0' [N ->]]]|nuY].
  2:{ destruct (whnf_upA_core _ _ _ typedY normalY nuY)
        as (Y0 & TY0 & typed0 & normal0 & nu0 & root0 & e0 & [->|lifted]).
      - exact (applied_complete_plain bound ih k IHk Γ Δ Z a args _ extra n T S TX _ shape wfExtended
          typedX typed0 neutralX normal0 nu0 root0 cert lt small).
      - destruct (applied_complete_plain bound ih k IHk Γ Δ Z a args Y0 extra n T S TX TY0 shape wfExtended
          typedX typed0 neutralX normal0 nu0 root0 cert lt small) as [answer [run complete]].
        exists answer. split; [rewrite e0 in run; exact run|].
        intro agree. exfalso.
        assert (shapeY : ∑ T0 s1 f0, Y = tUpA T0 s1 f0)
          by (clear - lifted; destruct Y; try (exfalso; apply lifted; exact I); do 3 eexists; reflexivity).
        destruct shapeY as (T0 & s1 & f0 & ->).
        change (mkApps (lift0 #|Δ| (tUpA T0 s1 f0)) extra)
          with (mkApps (lift0 #|Δ| (mkApps (tUpA T0 s1 f0) [])) extra) in agree.
        destruct (agree_spine_lifted _ _ Z (a :: args) (tUpA T0 s1 f0) [] extra (ordinary_head_nonapp _ shape) eq_refl agree)
          as [len _].
        discriminate len. }
  destruct (inversion_tUp typedY) as [typedN _].
  pose proof (lc := lift_core_whnf Γ _ normalY I). cbn in lc. destruct lc as [normalN nuN].
  destruct (whnf_upA_core _ _ _ typedN normalN (not_up_unlifted _ nuN)) as (Y0 & TY0 & typed0 & normal0 & nu0 & root0 & e0 & _).
  destruct (applied_complete_plain bound ih k IHk Γ Δ Z a args Y0 extra n T S TX TY0 shape wfExtended
       typedX typed0 neutralX normal0 nu0 root0 cert lt small) as [answer [run complete]].
  exists answer. split; [rewrite e0 in run; exact run|].
  intro agree. exfalso.
  change (mkApps (lift0 #|Δ| (tUp s0 s0' N)) extra) with (mkApps (lift0 #|Δ| (mkApps (tUp s0 s0' N) [])) extra) in agree.
  destruct (agree_spine_lifted _ _ Z (a :: args) (tUp s0 s0' N) [] extra (ordinary_head_nonapp _ shape) eq_refl agree) as [len _].
  discriminate len.
Qed.

(** A bare head agreeing with a lifted term forces that term to be bare too. *)
Lemma agree_bare Γ Δ extra Z Y :
  isApp Z = false ->
  declarative_neutral_agree Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| Z) extra) (mkApps (lift0 #|Δ| Y) extra) ->
  (isApp Y = false) × declarative_neutral_agree Σ (Γ ,,, Δ) (lift0 #|Δ| Z) (lift0 #|Δ| Y).
Proof.
  intros nonappZ agree.
  pose proof (splitY := spine_mkApps Y). pose proof (nonappW := spine_head Y).
  destruct (spine Y) as [W bargs]. cbn in splitY, nonappW.
  assert (agree' : declarative_neutral_agree Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| (mkApps Z [])) extra)
    (mkApps (lift0 #|Δ| (mkApps W bargs)) extra)) by (rewrite splitY; exact agree).
  destruct (agree_spine_lifted _ _ _ _ _ _ _ nonappZ nonappW agree') as [len _].
  destruct bargs; [|discriminate len]. cbn in splitY. subst W. split; [assumption|].
  destruct (agree_spine_lifted _ _ _ _ _ _ _ nonappZ nonappW agree') as [_ [heads _]]. exact heads.
Qed.

(** A lifted operand never agrees with a neutral; its comparison is the one of
    the lifted type, which the checker sees through the erasure of [tUp]. *)
Lemma neutral_progress_lift_cases Γ Δ extra X Y TY :
  isApp X = false -> typing Σ Γ Y TY -> C.whnf Σ Γ Y ->
  (forall Y' TY', typing Σ Γ Y' TY' -> C.whnf Σ Γ Y' -> PCUICErasureNormalDeterminism.not_up Y' -> not_upA Y' ->
    neutral_progress Γ Δ extra X Y') ->
  neutral_progress Γ Δ extra X Y.
Proof.
  intros nonapp typedY normalY plain.
  assert (upY : (∑ s0 s0' N, Y = tUp s0 s0' N) + unlifted Y)
    by (destruct Y; try (right; exact I); left; do 3 eexists; reflexivity).
  destruct upY as [[s0 [s0' [N ->]]]|nuY].
  - destruct (inversion_tUp typedY) as [typedN _].
    pose proof (lc := lift_core_whnf Γ _ normalY I). cbn in lc. destruct lc as [normalN nuN].
    destruct (whnf_upA_core _ _ _ typedN normalN (not_up_unlifted _ nuN)) as (Y0 & TY0 & typed0 & normal0 & nu0 & root0 & e0 & _).
    destruct (plain _ _ typed0 normal0 nu0 root0) as [answer [run _]].
    exists answer. split; [rewrite e0 in run; exact run|].
    intro agree. destruct (agree_bare _ _ extra X _ nonapp agree) as [_ agree'].
    exfalso. cbn [lift] in agree'. depelim agree'.
  - destruct (whnf_upA_core _ _ _ typedY normalY nuY)
      as (Y0 & TY0 & typed0 & normal0 & nu0 & root0 & e0 & [->|lifted]).
    + exact (plain _ _ typed0 normal0 nu0 root0).
    + destruct (plain _ _ typed0 normal0 nu0 root0) as [answer [run _]].
      exists answer. split; [rewrite e0 in run; exact run|].
      intro agree. destruct (agree_bare _ _ extra X _ nonapp agree) as [_ agree'].
      exfalso.
      assert (shapeY : ∑ T0 s1 f0, Y = tUpA T0 s1 f0)
        by (clear - lifted; destruct Y; try (exfalso; apply lifted; exact I); do 3 eexists; reflexivity).
      destruct shapeY as (T0 & s1 & f0 & ->).
      cbn [lift] in agree'. depelim agree'.
Qed.

(** ** Bare ordinary heads *)

Lemma rel_complete Γ Δ extra i Y TY (typedY : typing Σ Γ Y TY) : C.whnf Σ Γ Y -> neutral_progress Γ Δ extra (tRel i) Y.
Proof.
  intro normalY. pose proof (plainY := whnf_trans_plain _ _ _ typedY normalY).
  enough (stepped : exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tRel i)) (trans Y)) (Some answer) /\
    (declarative_neutral_agree Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| (tRel i)) extra) (mkApps (lift0 #|Δ| Y) extra) -> answer = true)).
  { destruct stepped as [answer [e c]]. exact (neutral_progress_of_step _ _ _ _ _ _ e c). }
  unfold Untyped.neutral_step. destruct (template_partial_shortcut _ _ && Untyped.untyped_stuck _ && Untyped.untyped_stuck _); cbv beta iota.
  { exists true. split; [apply returns_ret|reflexivity]. }
  cbn [trans]. destruct (trans Y) eqn:eY; cbv beta iota.
  all: try (cbn in plainY; discriminate plainY).
  all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
    intro agree; destruct (agree_bare _ _ extra (tRel i) _ eq_refl agree) as [nonappY agree'];
    rewrite (agree_rel_head _ _ _ _ nonappY agree') in eY; cbn in eY; discriminate eY).
  exists (Nat.eqb i n). split; [apply returns_ret|].
  intro agree. destruct (agree_bare _ _ extra (tRel i) _ eq_refl agree) as [nonappY agree'].
  rewrite (agree_rel_head _ _ _ _ nonappY agree') in eY. cbn in eY. injection eY as <-. apply Nat.eqb_refl.
Qed.

Lemma const_complete Γ Δ extra c u Y TY (typedY : typing Σ Γ Y TY) : C.whnf Σ Γ Y -> neutral_progress Γ Δ extra (tConst c u) Y.
Proof.
  intro normalY. pose proof (plainY := whnf_trans_plain _ _ _ typedY normalY).
  enough (stepped : exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tConst c u)) (trans Y)) (Some answer) /\
    (declarative_neutral_agree Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| (tConst c u)) extra) (mkApps (lift0 #|Δ| Y) extra) -> answer = true)).
  { destruct stepped as [answer [e c']]. exact (neutral_progress_of_step _ _ _ _ _ _ e c'). }
  unfold Untyped.neutral_step. destruct (template_partial_shortcut _ _ && Untyped.untyped_stuck _ && Untyped.untyped_stuck _); cbv beta iota.
  { exists true. split; [apply returns_ret|reflexivity]. }
  cbn [trans]. destruct (trans Y) eqn:eY; cbv beta iota.
  all: try (cbn in plainY; discriminate plainY).
  all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
    intro agree; destruct (agree_bare _ _ extra (tConst c u) _ eq_refl agree) as [nonappY agree'];
    destruct (agree_const_head _ _ _ _ _ nonappY agree') as (u' & -> & _); cbn in eY; discriminate eY).
  match type of eY with _ = T.tConst ?a ?b => rename a into kn'; rename b into inst' end.
  destruct (eqb_spec c kn') as [<-|neq]; cbv beta iota.
  - rewrite template_universes_instance_eqb. eexists. split; [apply returns_ret|].
    intro agree. destruct (agree_bare _ _ extra (tConst c u) _ eq_refl agree) as [nonappY agree'].
    destruct (agree_const_head _ _ _ _ _ nonappY agree') as (u' & e & cmp). rewrite e in eY. cbn in eY. injection eY as <-.
    pose proof (accepted := instance_complete _ _ cmp).
    rewrite template_universes_instance_eqb in accepted. injection accepted as e2. exact e2.
  - exists false. split; [unfold Untyped.pure; apply returns_ret|].
    intro agree. destruct (agree_bare _ _ extra (tConst c u) _ eq_refl agree) as [nonappY agree'].
    destruct (agree_const_head _ _ _ _ _ nonappY agree') as (u' & e & _). rewrite e in eY. cbn in eY. injection eY as e' _. congruence.
Qed.

Lemma proj_complete bound k (IHk : neutral_ih bound k) Γ Δ p u params s c Y extra n T S TX TY :
  wf_local Σ (Γ ,,, Δ) ->
  typing Σ Γ (tProj p u params s c) TX -> typing Σ Γ Y TY ->
  C.whne Σ Γ (tProj p u params s c) -> C.whnf Σ Γ Y ->
  C.deep_neutral Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| (tProj p u params s c)) extra) n T S ->
  nf_core_size n <= k -> nf_core_size n <= bound ->
  neutral_progress Γ Δ extra (tProj p u params s c) Y.
Proof.
  intros wfExtended typedX typedY neutralX normalY cert lt small.
  apply (neutral_progress_lift_cases _ _ _ (tProj p u params s c) _ _ eq_refl typedY normalY).
  clear Y TY typedY normalY. intros Y TY typedY normalY nuY rootY.
  assert (eY0 : strip_up Y = Y) by (clear - nuY; destruct Y; first [contradiction|reflexivity]).
  pose proof (spY := whnf_spine_plain _ _ normalY nuY rootY).
  pose proof (plainY := whnf_trans_plain _ _ _ typedY normalY).
  destruct (head_certificate _ _ _ _ _ _ cert ltac:(rewrite isApp_lift; reflexivity) eq_refl)
    as (nX & TX' & SX & certX & leX).
  cbn [lift] in certX.
  destruct (neutral_proj_certificate _ certX _ _ _ _ _ _ _ _ _ eq_refl) as (nc & Tc & Sc & certc & ltc).
  enough (stepped : exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tProj p u params s c)) (trans Y)) (Some answer) /\
    (declarative_neutral_agree Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| (tProj p u params s c)) extra) (mkApps (lift0 #|Δ| Y) extra) -> answer = true)).
  { destruct stepped as [answer [e c']]. exact (neutral_progress_of_step _ _ _ _ _ _ e c'). }
  unfold Untyped.neutral_step. destruct (template_partial_shortcut _ _ && Untyped.untyped_stuck _ && Untyped.untyped_stuck _); cbv beta iota.
  { exists true. split; [apply returns_ret|reflexivity]. }
  cbn [trans]. destruct (trans Y) eqn:eY; cbv beta iota.
  all: try (cbn in plainY; discriminate plainY).
  all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
    intro agree; destruct (agree_bare _ _ extra (tProj p u params s c) _ eq_refl agree) as [nonappY agree'];
    destruct (agree_proj_head _ _ _ _ _ _ _ _ nonappY agree') as (u' & params' & s' & c' & -> & _);
    cbn in eY; discriminate eY).
  match type of eY with _ = T.tProj ?a ?b => rename a into p'; rename b into c0' end.
  destruct (trans_proj_inv _ _ _ spY eY) as (u' & params' & s' & c' & eS & <-).
  rewrite eY0 in eS. subst Y.
  destruct (eqb_spec p p') as [<-|neq]; cbv beta iota.
  2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
      intro agree. destruct (agree_bare _ _ extra (tProj p u params s c) _ eq_refl agree) as [nonappY agree'].
      destruct (agree_proj_head _ _ _ _ _ _ _ _ nonappY agree') as (u'' & params'' & s'' & c'' & e & _).
      exfalso. injection e as e _ _ _ _. congruence. }
  destruct (inversion_Proj_scrutinee _ _ _ _ _ _ _ typedX) as (uX & argsX & typedc).
  destruct (inversion_Proj_scrutinee _ _ _ _ _ _ _ typedY) as (uY & argsY & typedc').
  pose proof (neutralc := whnf_proj_scrutinee _ _ _ _ _ _ (C.dn_whnf_ne _ _ _ neutralX)).
  pose proof (neutralc' := whnf_proj_scrutinee _ _ _ _ _ _ normalY).
  assert (certc' : C.deep_neutral Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| c) []) nc Tc Sc) by exact certc.
  destruct (IHk nc ltac:(lia) Γ Δ c c' [] Tc Sc wfExtended (_; typedc) (_; typedc') neutralc
    (C.dn_whnf_ne _ _ _ neutralc') certc' ltac:(lia)) as [b [execHead correctHead]].
  exists b. split; [exact execHead|].
  intro agree. destruct (agree_bare _ _ extra (tProj p u params s c) _ eq_refl agree) as [nonappY agree'].
  destruct (agree_proj_head _ _ _ _ _ _ _ _ nonappY agree') as (u'' & params'' & s'' & c'' & e & agreec).
  noconf e. exact (correctHead agreec).
Qed.

(** ** The inner induction *)

(** Head shapes whose completeness is still open: case analyses and fixpoint
    spines. Their statements mirror [applied_complete]. *)
Record untyped_neutral_shape_obligations := {
  shape_case : forall bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
    k (IHk : neutral_ih bound k) Γ Δ ci p c brs args Y extra n T S TX TY,
    wf_local Σ (Γ ,,, Δ) ->
    typing Σ Γ (mkApps (tCase ci p c brs) args) TX -> typing Σ Γ Y TY ->
    C.whne Σ Γ (mkApps (tCase ci p c brs) args) -> C.whnf Σ Γ Y ->
    C.deep_neutral Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| (mkApps (tCase ci p c brs) args)) extra) n T S ->
    nf_core_size n <= k -> nf_core_size n <= bound ->
    neutral_progress Γ Δ extra (mkApps (tCase ci p c brs) args) Y;
  shape_fix : forall bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
    k (IHk : neutral_ih bound k) Γ Δ mfix idx args Y extra n T S TX TY,
    wf_local Σ (Γ ,,, Δ) ->
    typing Σ Γ (mkApps (tFix mfix idx) args) TX -> typing Σ Γ Y TY ->
    C.whne Σ Γ (mkApps (tFix mfix idx) args) -> C.whnf Σ Γ Y ->
    C.deep_neutral Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| (mkApps (tFix mfix idx) args)) extra) n T S ->
    nf_core_size n <= k -> nf_core_size n <= bound ->
    neutral_progress Γ Δ extra (mkApps (tFix mfix idx) args) Y }.

Lemma neutral_complete bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  (shapes : untyped_neutral_shape_obligations) k : neutral_ih bound k.
Proof.
  induction k as [|k IHk]; [intros n lt; lia|].
  intros n lt Γ Δ X Y extra T S wfExtended [TX typedX] [TY typedY] neutralX normalY cert small.
  assert (le : nf_core_size n <= k) by lia. clear lt.
  pose proof (splitX := spine_mkApps X). pose proof (nonappZ := spine_head X).
  destruct (spine X) as [Z args] eqn:spineX. cbn in splitX, nonappZ. subst X.
  destruct Z; try discriminate nonappZ.
  all: try (exfalso; pose proof (neutralZ := whne_spine_head _ _ _ nonappZ eq_refl neutralX);
    discriminate (whne_shape _ _ neutralZ)).
  - destruct args as [|a args]; [exact (rel_complete _ _ _ _ _ _ typedY normalY)|].
    refine (applied_complete bound ih k IHk Γ Δ _ a args Y extra n T S TX TY _ wfExtended typedX typedY
      neutralX normalY cert le small); exact I.
  - destruct args as [|a args]; [exact (const_complete _ _ _ _ _ _ _ typedY normalY)|].
    refine (applied_complete bound ih k IHk Γ Δ _ a args Y extra n T S TX TY _ wfExtended typedX typedY
      neutralX normalY cert le small); exact I.
  - exact (shapes.(shape_case) bound ih k IHk Γ Δ _ _ _ _ args Y extra n T S TX TY wfExtended typedX typedY
      neutralX normalY cert le small).
  - destruct args as [|a args].
    { exact (proj_complete bound k IHk Γ Δ _ _ _ _ _ Y extra n T S TX TY wfExtended typedX typedY
        neutralX normalY cert le small). }
    refine (applied_complete bound ih k IHk Γ Δ _ a args Y extra n T S TX TY _ wfExtended typedX typedY
      neutralX normalY cert le small); exact I.
  - exact (shapes.(shape_fix) bound ih k IHk Γ Δ _ _ args Y extra n T S TX TY wfExtended typedX typedY
      neutralX normalY cert le small).
Qed.

(** ** Eta descent to a positive type *)

(** An opaque operand: a neutral or a cofixpoint spine. These are the
    weak-head normal forms that stay in weak-head normal form under
    eta-expansion. *)
Definition opaque Γ X : Type :=
  C.whne Σ Γ X + (∑ mfix idx args, X = mkApps (tCoFix mfix idx) args).

Lemma product_shape_opaque Γ X na sA sB A B :
  typing Σ Γ X (tProd na sA sB A B) -> C.whnf Σ Γ X -> isLambda X = false ->
  match X with tUpA _ _ _ => False | _ => True end -> opaque Γ X.
Proof.
  intros typed normal nonlambda root.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [S sortedP].
  unfold C.whnf in normal. depelim normal.
  all: try solve [exfalso; destruct (inversion_tUp typed) as [inner [w l]];
    exact (sorted_not_at_product wfΣ hInj hNorm _ _ _ _ _ _ _ _ _ (type_Up _ _ _ _ _ inner w l) typed sortedP)].
  all: try (exfalso; exact root).
  - left. exact normal.
  - exfalso. destruct (inversion_tSort typed) as [wf ws].
    exact (sorted_not_at_product wfΣ hInj hNorm _ _ _ _ _ _ _ _ _ (type_Sort _ _ _ wf ws) typed sortedP).
  - exfalso. destruct (inversion_tProd typed) as [dom cod].
    exact (sorted_not_at_product wfΣ hInj hNorm _ _ _ _ _ _ _ _ _ (type_Prod _ _ _ _ _ _ _ dom cod) typed sortedP).
  - discriminate nonlambda.
  - exfalso. destruct (inversion_tInd typed) as (mdecl & idecl & wf & declared & consistent & inst).
    exact (sorted_not_at_product wfΣ hInj hNorm _ _ _ _ _ _ _ _ _ (type_Ind _ _ _ _ _ _ _ wf declared consistent inst) typed sortedP).
  - exfalso. destruct (inversion_tConstruct (wfΣ := wfΣ) typed) as (mdecl & idecl & cdecl & wf & declared & consistent & inst).
    pose proof (atInd := type_Construct _ _ _ _ _ _ _ _ _ wf declared consistent inst).
    unfold cstr_node_type in atInd.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) atInd) as [r sortedI].
    exact (PCUICChainCollapse.chain_ind_prod_absurd wfΣ hNorm hInj sortedI
      (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ atInd typed)).
  - right. exists mfix, idx, []. reflexivity.
  - exfalso. destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [r sortedR].
    exact (prim_not_at_product wfΣ hNorm hInj _ _ _ _ _ _ _ _ sortedR typed).
  - right. exists mfix, idx, args. reflexivity.
Qed.

Lemma opaque_whnf Γ X : opaque Γ X -> C.whnf Σ Γ X.
Proof.
  intros [neutral|(mfix & idx & args & ->)]; [exact (C.dn_whnf_ne _ _ _ neutral)|apply C.dn_whnf_cofix_app].
Qed.

Lemma opaque_lift Γ Δ X : wf_local Σ (Γ ,,, Δ) -> opaque Γ X -> opaque (Γ ,,, Δ) (lift0 #|Δ| X).
Proof.
  intros wf [neutral|(mfix & idx & args & ->)].
  - left. exact (comparison_whne_weakening wfΣ wf neutral).
  - right. rewrite lift_mkApps. cbn [lift]. do 3 eexists. reflexivity.
Qed.

Lemma opaque_app_variable Γ X T na sa sb A B i :
  opaque Γ X -> typing Σ Γ X T -> option_map decl_body (nth_error Γ i) = Some None ->
  opaque Γ (tApp na sa sb A B X (tRel i)).
Proof.
  intros [neutral|(mfix & idx & args & ->)] typed var.
  - left. exact (whne_app_variable _ _ _ _ _ _ _ _ _ neutral typed var).
  - right. exists mfix, idx, (args ++ [{| aa_name := na; aa_sdom := sa; aa_scod := sb; aa_dom := A; aa_cod := B; aa_arg := tRel i |}]).
    rewrite mkApps_snoc. reflexivity.
Qed.

(** The eta-expanded spine, as a spine. *)
Definition eta_annot na sA sB A B : app_annot :=
  {| aa_name := na; aa_sdom := sA; aa_scod := sB; aa_dom := lift0 1 A; aa_cod := lift 1 1 B; aa_arg := tRel 0 |}.

Lemma eta_spine k t extra na sA sB A B :
  tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 (mkApps (lift0 k t) extra)) (tRel 0)
  = mkApps (lift0 (S k) t) (map (map_annot_k (lift 1) 0) extra ++ [eta_annot na sA sB A B]).
Proof.
  rewrite mkApps_app, lift_mkApps, <- simpl_lift0. reflexivity.
Qed.

(** The codomain of a relevant product is relevant. *)
Lemma product_codomain_relevant S sA sB :
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  Sort.is_sprop S = false -> Sort.is_sprop sB = false.
Proof.
  intros same nonsprop. apply normal_sort_eqb_spec in same.
  destruct sB; try reflexivity. destruct S; cbn in *; [discriminate nonsprop|contradiction|contradiction].
Qed.

(** Where the eta descent of two operands ends: at a neutral spine under a
    positive type, with the agreement of the two spines following from the
    conversion of the operands, or at an eta record under at least one
    binder (the gap of the untyped neutral step). *)
(** Lifting and extending a cofixpoint spine gives a cofixpoint spine. *)
Lemma cofix_spine_lift k mfix idx args extra :
  mkApps (lift0 k (mkApps (tCoFix mfix idx) args)) extra =
  mkApps (tCoFix (map (map_def (lift0 k) (lift k (#|mfix| + 0))) mfix) idx)
    (map (map_annot_k (lift k) 0) args ++ extra).
Proof. rewrite lift_mkApps, <- mkApps_app. reflexivity. Qed.

Ltac refute_lifted_cofix_spine h :=
  exfalso; rewrite cofix_spine_lift in h;
  match type of h with context [mkApps (tCoFix ?m ?i) ?l] =>
    revert h; generalize l as l'; intros l' h; destruct l' as [|? ?] using rev_ind;
    [discriminate h|rewrite mkApps_snoc in h; unfold mkApp in h; discriminate h] end.

(** The head of a descent: a neutral expanded spine, or a cofixpoint spine
    at the top (whose expansions are cofixpoint spines as well). *)
Definition descent_head Γ Δ t extra : Type :=
  C.whne Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| t) extra) + (∑ mfix idx args, t = mkApps (tCoFix mfix idx) args).

Lemma descent_head_whnf Γ Δ t extra : descent_head Γ Δ t extra -> C.whnf Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| t) extra).
Proof.
  intros [neutral|(mfix & idx & args & ->)]; [exact (C.dn_whnf_ne _ _ _ neutral)|].
  rewrite cofix_spine_lift. apply C.dn_whnf_cofix_app.
Qed.

Inductive descent_bottom Γ t u A (bound : nat) (viaProduct : Prop) : Type :=
| db_cofix Δ extra idx nds nargs T nT s :
    wf_local Σ (Γ ,,, Δ) ->
    Sort.is_sprop s = false ->
    (∑ mfix idx' args, t = mkApps (tCoFix mfix idx') args) ->
    C.deep_normal_whnf Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| t) extra) (nfCoFix idx nds nargs) T nT s ->
    (∑ i u params, T = tInd i u params) ->
    nf_core_size (nfCoFix idx nds nargs) <= bound ->
    C.whnf Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| u) extra) ->
    typing Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| u) extra) T ->
    (∥ convSpec0 typing Σ Γ  t u A ∥ ->
      ∥ convSpec0 typing Σ (Γ ,,, Δ)  (mkApps (lift0 #|Δ| t) extra) (mkApps (lift0 #|Δ| u) extra) T ∥) ->
    descent_bottom Γ t u A bound viaProduct
| db_neutral Δ extra n T S :
    wf_local Σ (Γ ,,, Δ) ->
    C.deep_neutral Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| t) extra) n T S ->
    nf_core_size n <= bound ->
    (∥ convSpec0 typing Σ Γ  t u A ∥ ->
      ∥ declarative_neutral_agree Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| t) extra) (mkApps (lift0 #|Δ| u) extra) ∥) ->
    descent_bottom Γ t u A bound viaProduct
| db_record Δ extra ind ui params mdecl idecl cdecl :
    Δ <> [] -> viaProduct -> wf_local Σ (Γ ,,, Δ) ->
    declared_constructor Σ (ind, 0) mdecl idecl cdecl -> eta_record idecl = true ->
    typing Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| t) extra) (tInd ind ui params) ->
    descent_bottom Γ t u A bound viaProduct.

(** The code under a stuck lift is neutral, an inductive type or a sort. *)
Lemma whnf_up_inner Γ s s' A0 : C.whnf Σ Γ (tUp s s' A0) ->
  (C.whne Σ Γ A0 + (∑ i ui args, A0 = tInd i ui args)) + (∑ k, A0 = tSort k).
Proof.
  intro h. unfold C.whnf in h. depelim h.
  all: try solve [left; left; assumption|left; right; eauto|right; eauto].
  all: exfalso; first
    [match goal with h : C.certified_derivation _ (C.nj_whne _ _) |- _ => exact (whne_not_up _ h _ _ _ _ eq_refl) end
    |match goal with h : tUp _ _ _ = mkApps (tCoFix _ _) ?l |- _ =>
       revert h; generalize l as l'; intros l' h; destruct l' as [|? ?] using rev_ind;
       [discriminate h|rewrite mkApps_snoc in h; unfold mkApp in h; discriminate h] end].
Qed.

Lemma eta_descent bound Γ t u A (viaProduct : Prop) k :
  forall n, nf_core_size n < k -> forall Δ extra T nT s,
  Sort.is_sprop s = false ->
  wf_local Σ (Γ ,,, Δ) ->
  descent_head Γ Δ t extra ->
  C.deep_normal Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| t) extra) n T nT s ->
  nf_core_size n <= bound ->
  C.whnf Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| u) extra) ->
  isLambda (mkApps (lift0 #|Δ| u) extra) = false ->
  match mkApps (lift0 #|Δ| u) extra with tUpA _ _ _ => False | _ => True end ->
  typing Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| u) extra) T +
    (∑ s0, convSpec0 typing Σ (Γ ,,, Δ)  T (tSort s0) (tSort s)) ->
  (Δ = [] -> C.whnf Σ (Γ ,,, Δ) T ×
    (forall ind ui params mdecl idecl, PCUICChainCollapse.lift_core T = tInd ind ui params ->
      declared_inductive Σ ind mdecl idecl -> eta_record idecl = false) ×
    (forall na sA sB A0 B, T <> tProd na sA sB A0 B)) ->
  (Δ <> [] -> viaProduct) ->
  (∥ convSpec0 typing Σ Γ  t u A ∥ ->
    ∥ convSpec0 typing Σ (Γ ,,, Δ)  (mkApps (lift0 #|Δ| t) extra) (mkApps (lift0 #|Δ| u) extra) T ∥) ->
  descent_bottom Γ t u A bound viaProduct.
Proof.
  induction k as [|k IHk]; intros n lt Δ extra T nT s relevantS wfExtended opaqueX cert small normalY nonlambdaY rootY typedY top viaOK transfer;
    [lia|].
  pose proof (whole := cert).
  pose proof (whnfX := descent_head_whnf _ _ _ _ opaqueX).
  unfold descent_head in opaqueX.
  set (X := mkApps (lift0 #|Δ| t) extra) in *.
  set (Y := mkApps (lift0 #|Δ| u) extra) in *.
  assert (eX : X = mkApps (lift0 #|Δ| t) extra) by reflexivity.
  assert (eY : Y = mkApps (lift0 #|Δ| u) extra) by reflexivity.
  clearbody X Y.
  unfold C.deep_normal in cert. depelim cert.
  2:{ (* A proof would need the type to live in SProp, but the descent only
         passes relevant sorts. *)
      discriminate relevantS. }
  match goal with h : C.certified_derivation _ (C.nj_red_type _ _ _ _) |- _ => rename h into redT end.
  match goal with h : C.certified_derivation _ (C.nj_red_term _ _ _ _ _) |- _ => rename h into redX end.
  match goal with h : C.certified_derivation _ (C.nj_normal_whnf _ _ _ _ _ _) |- _ => rename h into node end.
  match goal with h : Sort.is_sprop _ = false |- _ => rename h into relevant end.
  (* The type reduces to [T']; the operand is already in weak-head normal form. *)
  depelim redT.
  match goal with h : convSpec0 _ _ _  T _ _ |- _ => rename h into convT end.
  match goal with h : C.certified_derivation _ (C.nj_whnf _ _) |- _ => rename h into normalT' end.
  depelim redX.
  match goal with h : C.certified_derivation _ (C.nj_red _ _ ?x) |- _ =>
    pose proof (eXid := whnf_whred_identity wfΣ hNorm hInj whnfX h); subst x end.
  match goal with h : typing _ _ _ (tSort s) |- _ => rename h into sortedT' end.
  match goal with h : typing _ _ X _ |- _ => rename h into typedX end.
  (* Retype the right operand at the reduct. *)
  match type of convT with convSpec0 _ _ _  _ ?T' _ =>
    assert (typedY' : typing Σ (Γ ,,, Δ) Y T' + (∑ s0, convSpec0 typing Σ (Γ ,,, Δ)  T' (tSort s0) (tSort s))) end.
  { destruct typedY as [typedY|[s0 convS]].
    - left. exact (type_Conv _ _ _ _ _ _ typedY sortedT' convT).
    - right. exists s0. eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) wfExtended)|
        exact (conv_Sym _ _ _  _ _ _ convT)|exact convS]. }
  pose proof (node' := node).
  depelim node; try subst X; try subst Y.
  (* Shapes a neutral or a cofixpoint spine cannot take. *)
  - destruct opaqueX as [neutralX|(mfixC & idxC & argsC & eT)];
      [exfalso; exact (deep_whne_not_sort _ _ _ neutralX)|rewrite eT in eX; refute_lifted_cofix_spine eX].
  - destruct opaqueX as [neutralX|(mfixC & idxC & argsC & eT)];
      [exfalso; exact (deep_whne_not_product _ _ _ _ _ _ _ neutralX)|rewrite eT in eX; refute_lifted_cofix_spine eX].
  - (* The eta step. *)
    match goal with h : typing _ _ (tProd _ _ _ _ _) (tSort _) |- _ => rename h into product end.
    match goal with h : C.certified_derivation _ (C.nj_type (_ ,, vass _ _ _) _ _ _) |- _ => rename h into codomain end.
    match goal with h : C.certified_derivation _ (C.nj_normal (_ ,, vass _ _ _) _ _ _ _ _) |- _ => rename h into body end.
    match goal with h : normal_sort_eqb _ _ _ = true |- _ => rename h into sorts end.
    destruct typedY' as [typedY'|[s0 convS]].
    2:{ exfalso. destruct (conv_typing wfΣ _  _ _ _ convS) as [_ sortedS].
        exact (sorted_not_at_product wfΣ hInj hNorm _ _ s0 na sA sB A0 B _
          (type_Conv _ _ _ _ _ _ typedX sortedS convS) typedX product). }
    assert (nonempty : Δ <> []).
    { intro empty. destruct (top empty) as [normalT [_ notProd]].
      match goal with h : C.certified_derivation _ (C.nj_red _ T _) |- _ =>
        pose proof (eT := whnf_whred_identity wfΣ hNorm hInj normalT h) end.
      subst. exact (notProd _ _ _ _ _ eq_refl). }
    pose proof (wfΔ' := typing_wf_local (C.deep_type_has_type Σ _ _ _ _ codomain)).
    rewrite eta_spine in body.
    pose proof (opaqueY := product_shape_opaque _ _ _ _ _ _ _ typedY' normalY nonlambdaY rootY).
    refine (IHk _ _ (Δ ,, vass na sA A0) (map (map_annot_k (lift 1) 0) extra ++ [eta_annot na sA sB A0 B]) B nB sB _ wfΔ' _ body _ _ _ _ _ _ (fun _ => viaOK nonempty) _).
    all: change #|Δ ,, vass na sA A0| with (S #|Δ|).
    + cbn [PCUICNormalCoreSize.nf_core_size] in lt. lia.
    + exact (product_codomain_relevant _ _ _ sorts relevant).
    + unfold descent_head. change #|Δ ,, vass na sA A0| with (S #|Δ|).
      destruct opaqueX as [neutralX|cof]; [left|right; exact cof].
      rewrite <- eta_spine. apply (whne_app_variable _ _ (lift0 1 (tProd na sA sB A0 B)) _ _ _ _ _ 0).
      * exact (comparison_whne_weakening wfΣ (Δ := [vass na sA A0]) wfΔ' neutralX).
      * exact (weakening Σ _ [vass na sA A0] _ _ wfΣ wfΔ' typedX).
      * reflexivity.
    + cbn [PCUICNormalCoreSize.nf_core_size] in small. lia.
    + rewrite <- eta_spine. apply opaque_whnf.
      apply (opaque_app_variable _ _ (lift0 1 (tProd na sA sB A0 B)) _ _ _ _ _ 0).
      * exact (opaque_lift _ [vass na sA A0] _ wfΔ' opaqueY).
      * exact (weakening Σ _ [vass na sA A0] _ _ wfΣ wfΔ' typedY').
      * reflexivity.
    + rewrite <- eta_spine. reflexivity.
    + rewrite <- eta_spine. exact I.
    + left. rewrite <- eta_spine.
      exact (conv_typing wfΣ _  _ _ _ (eta_body_conversion wfΣ hInj hNorm _ na sA sB A0 B _ _ product typedY')).1.
    + intro e. discriminate e.
    + intro converted. destruct (transfer converted) as [convX].
      destruct (eta_fun_conversion_inverse (sq wfΣ) (sq product) (sq typedX) (sq typedY')
        (sq (conversion_retype wfΣ convX typedX))) as [expanded].
      rewrite !eta_spine in expanded. exact (sq expanded).
  - destruct opaqueX as [neutralX|(mfixC & idxC & argsC & eT)];
      [exfalso; exact (deep_whne_not_ind _ _ _ _ _ neutralX)|rewrite eT in eX; refute_lifted_cofix_spine eX].
  - destruct opaqueX as [neutralX|(mfixC & idxC & argsC & eT)];
      [exfalso; exact (deep_whne_not_ind _ _ _ _ _ neutralX)|rewrite eT in eX; refute_lifted_cofix_spine eX].
  - destruct opaqueX as [neutralX|(mfixC & idxC & argsC & eT)];
      [exfalso; pose proof (shape := whne_shape _ _ neutralX); discriminate shape|rewrite eT in eX; refute_lifted_cofix_spine eX].
  - destruct opaqueX as [neutralX|(mfixC & idxC & argsC & eT)];
      [exfalso; pose proof (shape := whne_shape _ _ neutralX); discriminate shape|rewrite eT in eX; refute_lifted_cofix_spine eX].
  (* Primitive values are neither neutral nor cofixpoint spines. *)
  - destruct opaqueX as [neutralX|(mfixC & idxC & argsC & eT)];
      [exfalso; pose proof (shape := whne_shape _ _ neutralX); discriminate shape|rewrite eT in eX; refute_lifted_cofix_spine eX].
  - destruct opaqueX as [neutralX|(mfixC & idxC & argsC & eT)];
      [exfalso; pose proof (shape := whne_shape _ _ neutralX); discriminate shape|rewrite eT in eX; refute_lifted_cofix_spine eX].
  - destruct opaqueX as [neutralX|(mfixC & idxC & argsC & eT)];
      [exfalso; pose proof (shape := whne_shape _ _ neutralX); discriminate shape|rewrite eT in eX; refute_lifted_cofix_spine eX].
  - destruct opaqueX as [neutralX|(mfixC & idxC & argsC & eT)];
      [exfalso; pose proof (shape := whne_shape _ _ neutralX); discriminate shape|rewrite eT in eX; refute_lifted_cofix_spine eX].
  - (* An eta record under a binder. *)
    match goal with h : declared_constructor _ _ _ _ _ |- _ => rename h into declared end.
    match goal with h : eta_record _ = true |- _ => rename h into record end.
    assert (nonempty : Δ <> []).
    { intro empty. destruct (top empty) as [normalT [nonrecord _]].
      match goal with h : C.certified_derivation _ (C.nj_red _ T _) |- _ =>
        pose proof (eT := whnf_whred_identity wfΣ hNorm hInj normalT h) end.
      subst. exact (eq_true_false_abs _ record (nonrecord _ _ _ _ _ eq_refl (proj1 declared))). }
    exact (db_record _ _ _ _ _ _ Δ extra _ _ _ _ _ _ nonempty (viaOK nonempty) wfExtended declared record typedX).
  - (* The cofixpoint bottom. *)
    destruct opaqueX as [neutralX|cof]; [exfalso; exact (whne_not_mkApps_cofix _ _ _ _ neutralX)|].
    destruct typedY' as [typedY'|[s0 convS]].
    2:{ exfalso. destruct (conv_typing wfΣ _  _ _ _ convS) as [_ sortedS].
        exact (sorted_not_at_ind wfΣ hInj hNorm _ _ s0 _ _ _ (type_Conv _ _ _ _ _ _ typedX sortedS convS) typedX). }
    rewrite eX in node', typedX.
    refine (db_cofix _ _ _ _ _ _ Δ extra _ _ _ _ _ _ wfExtended relevant cof node' (_; _; _; eq_refl) small normalY typedY' _).
    intro converted. destruct (transfer converted) as [convX]. rewrite eX in convX.
    exact (sq (conversion_retype wfΣ convX typedX)).
  - (* The neutral bottom. *)
    match goal with h : C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ => rename h into neutralCert end.
    destruct opaqueX as [neutralX|(mfixC & idxC & argsC & eT)].
    2:{ exfalso. subst t. try rewrite eX in neutralCert. rewrite cofix_spine_lift in neutralCert.
        exact (whne_not_mkApps_cofix _ _ _ _ (normal_derivation_neutral_whne wfΣ neutralCert)). }
    refine (db_neutral _ _ _ _ _ _ Δ extra _ _ _ wfExtended neutralCert small _).
    intro converted. destruct (transfer converted) as [convX].
    pose proof (convX' := conversion_retype wfΣ convX typedX).
    pose proof (shape := normal_derivation_neutral_nf Σ _ neutralCert). cbn in shape.
    pose proof (positive := comparison_neutral_whnf_positive wfΣ shape relevant node').
    (* The right operand's certificate carries the same, neutral, form. *)
    destruct (conv_typing wfΣ _  _ _ _ convX') as [_ typedY''].
    destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ s typedY'' sortedT') as [nY [m certY]].
    pose proof (happ := joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison).
    pose proof (same := comparison_complete_observe wfΣ hNorm hInj happ convT convX whole certY).
    pose proof (shapeY := neutral_nf_eqb _ _ _ shape same).
    unfold C.deep_normal in certY. depelim certY; [|discriminate shapeY].
    match goal with h : C.certified_derivation _ (C.nj_red_term _ (mkApps (lift0 _ u) _) _ _ _) |- _ => depelim h end.
    match goal with h : C.certified_derivation _ (C.nj_red _ (mkApps (lift0 _ u) _) _) |- _ =>
      pose proof (eYid := whnf_whred_identity wfΣ hNorm hInj normalY h) end.
    subst.
    match goal with h : C.certified_derivation _ (C.nj_normal_whnf _ (mkApps (lift0 _ u) _) _ _ _ _) |- _ =>
      destruct (deep_normal_whnf_neutral_certificate Σ _ _ _ _ _ _ shapeY h) as (TY & nTY & sY & neutralY & _) end.
    pose proof (whneY := normal_derivation_neutral_whne wfΣ neutralY). cbn in whneY.
    destruct (positive_under_lift_conv wfΣ positive convX') as [T0 [positive0 convX0]].
    exact (sq (declarative_neutral_injectivity hComparison.(comparison_neutral_injectivity) _ _ _ _ positive0 neutralX whneY convX0)).
  - destruct opaqueX as [neutralX|(mfixC & idxC & argsC & eT)];
      [exfalso; exact (whne_not_up _ neutralX _ _ _ _ eq_refl)|rewrite eT in eX; refute_lifted_cofix_spine eX].
  - (* A stuck lift: the operand is read at the code below it. *)
    destruct (inversion_tUp t3) as [sortedA0 [wA0 lA0]].
    assert (relevant0 : Sort.is_sprop s0 = false).
    { destruct s0, s', s; cbn in *; try contradiction; try discriminate; reflexivity. }
    pose proof (typedX0 := type_Lower _ _ _ _ _ _ typedX sortedA0 wA0 lA0).
    pose proof (upShape := whnf_up_inner _ _ _ _ normalT').
    pose proof (node2' := node2).
    set (X := mkApps (lift0 #|Δ| t) extra) in *.
    assert (eX : X = mkApps (lift0 #|Δ| t) extra) by reflexivity.
    clearbody X.
    depelim node2; try subst X.
    all: try (destruct opaqueX as [neutralX|(mfixC & idxC & argsC & eT)];
      [exfalso; first [exact (deep_whne_not_sort _ _ _ neutralX)
        |exact (deep_whne_not_product _ _ _ _ _ _ _ neutralX)
        |exact (deep_whne_not_ind _ _ _ _ _ neutralX)
        |exact (whne_not_up _ neutralX _ _ _ _ eq_refl)
        |(pose proof (shape := whne_shape _ _ neutralX); discriminate shape)]
      |rewrite eT in eX; refute_lifted_cofix_spine eX]; fail).
    all: try (exfalso; destruct upShape as [[neutralA0|(? & ? & ? & eA0)]|(? & eA0)];
      [first [exact (deep_whne_not_product _ _ _ _ _ _ _ neutralA0)|exact (whne_not_up _ neutralA0 _ _ _ _ eq_refl)
        |(pose proof (shape := whne_shape _ _ neutralA0); discriminate shape)]|discriminate eA0|discriminate eA0]; fail).
    + (* An eta record below the lift: the type is the lift of an eta record. *)
      match goal with h : declared_constructor _ _ _ _ _ |- _ => rename h into declared end.
      match goal with h : eta_record _ = true |- _ => rename h into record end.
      assert (nonempty : Δ <> []).
      { intro empty. destruct (top empty) as [normalT [nonrecord _]].
        pose proof (eT := whnf_whred_identity wfΣ hNorm hInj normalT redT1).
        subst. exact (eq_true_false_abs _ record (nonrecord _ _ _ _ _ eq_refl (proj1 declared))). }
      exact (db_record _ _ _ _ _ _ Δ extra _ _ _ _ _ _ nonempty (viaOK nonempty) wfExtended declared record typedX0).
    + (* The cofixpoint bottom, at the inductive type below the lift. *)
      destruct opaqueX as [neutralX|cof]; [exfalso; exact (whne_not_mkApps_cofix _ _ _ _ neutralX)|].
      destruct typedY' as [typedY'|[s1 convS]].
      2:{ exfalso. destruct (conv_typing wfΣ _  _ _ _ convS) as [_ sortedS].
          exact (sorted_not_at_ind wfΣ hInj hNorm _ _ s1 _ _ _ (type_Conv _ _ _ _ _ _ typedX sortedS convS) typedX0). }
      pose proof (typedY0 := type_Lower _ _ _ _ _ _ typedY' sortedA0 wA0 lA0).
      rewrite eX in node2', typedX0.
      refine (db_cofix _ _ _ _ _ _ Δ extra _ _ _ _ _ _ wfExtended relevant0 cof node2' (_; _; _; eq_refl) small normalY typedY0 _).
      intro converted. destruct (transfer converted) as [convX]. rewrite eX in convX.
      exact (sq (conversion_retype wfΣ convX typedX0)).
    + (* The neutral bottom, read below the lift. *)
      match goal with h : C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ => rename h into neutralCert end.
      destruct opaqueX as [neutralX|(mfixC & idxC & argsC & eT)].
      2:{ exfalso. subst t. try rewrite eX in neutralCert. rewrite cofix_spine_lift in neutralCert.
          exact (whne_not_mkApps_cofix _ _ _ _ (normal_derivation_neutral_whne wfΣ neutralCert)). }
      refine (db_neutral _ _ _ _ _ _ Δ extra _ _ _ wfExtended neutralCert small _).
      intro converted. destruct (transfer converted) as [convX].
      pose proof (convX' := conversion_retype wfΣ convX typedX).
      pose proof (shape := normal_derivation_neutral_nf Σ _ neutralCert). cbn in shape.
      pose proof (positive := comparison_neutral_whnf_positive wfΣ shape relevant node').
      destruct (conv_typing wfΣ _  _ _ _ convX') as [_ typedY''].
      destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ s typedY'' sortedT') as [nY [m certY]].
      pose proof (happ := joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison).
      pose proof (same := comparison_complete_observe wfΣ hNorm hInj happ convT convX whole certY).
      pose proof (shapeY := neutral_nf_eqb _ _ _ shape same).
      unfold C.deep_normal in certY. depelim certY; [|discriminate shapeY].
      match goal with h : C.certified_derivation _ (C.nj_red_term _ (mkApps (lift0 _ u) _) _ _ _) |- _ => depelim h end.
      match goal with h : C.certified_derivation _ (C.nj_red _ (mkApps (lift0 _ u) _) _) |- _ =>
        pose proof (eYid := whnf_whred_identity wfΣ hNorm hInj normalY h) end.
      subst.
      match goal with h : C.certified_derivation _ (C.nj_normal_whnf _ (mkApps (lift0 _ u) _) _ _ _ _) |- _ =>
        destruct (deep_normal_whnf_neutral_certificate Σ _ _ _ _ _ _ shapeY h) as (TY & nTY & sY & neutralY & _) end.
      pose proof (whneY := normal_derivation_neutral_whne wfΣ neutralY). cbn in whneY.
      destruct (positive_under_lift_conv wfΣ positive convX') as [T0 [positive0 convX0]].
      exact (sq (declarative_neutral_injectivity hComparison.(comparison_neutral_injectivity) _ _ _ _ positive0 neutralX whneY convX0)).
Qed.

(** ** The neutral head case *)

Lemma top_spine t : mkApps (lift0 #|@nil context_decl| t) [] = t.
Proof. cbn. apply lift0_id. Qed.

Lemma cast_top (P : term -> Type) t : P t -> P (mkApps (lift0 #|@nil context_decl| t) []).
Proof. rewrite top_spine. exact id. Qed.

Lemma plain_not_lambda t u : head_plain (trans t) (trans u) = true -> isLambda u = false.
Proof.
  intro plain. destruct u; try reflexivity. exfalso. cbn [trans] in plain.
  destruct (trans t); discriminate plain.
Qed.

(** The statement of the neutral head case, for a head input and the
    weak-head normal form of the left operand's type. *)
Definition neutral_case_goal (i : head_input (Σ := Σ) (declarations := declarations)) H : Prop :=
  head_plain (trans i.(hi_t)) (trans i.(hi_u)) = true ->
  convSpec0 typing Σ i.(hi_Γ)  i.(hi_A) H (tSort i.(hi_s)) ->
  typing Σ i.(hi_Γ) H (tSort i.(hi_s)) -> C.whnf Σ i.(hi_Γ) H ->
  (forall na sA sB A B, H <> tProd na sA sB A B) ->
  (forall ind inst args mdecl idecl, PCUICChainCollapse.lift_core H = tInd ind inst args ->
    declared_inductive Σ ind mdecl idecl -> eta_record idecl = false) ->
  head_answer i (Untyped.neutral (trans_local i.(hi_Γ)) (trans i.(hi_t)) (trans i.(hi_u))).

(** The remaining obligations of the head case: a left operand that is an
    inductive type, a constructor or a cofixpoint spine, and the eta record
    gap (two neutrals whose eta expansion ends at an eta record). *)
Record untyped_neutral_top_obligations := {
  top_ind : forall i H ind ui args, i.(hi_t) = tInd ind ui args -> neutral_case_goal i H;
  top_construct : forall i H ind k ui args, i.(hi_t) = tConstruct ind k ui args -> neutral_case_goal i H;
  top_cofix : forall i H mfix idx args, i.(hi_t) = mkApps (tCoFix mfix idx) args -> neutral_case_goal i H;
  top_prim : forall i H p, i.(hi_t) = tPrim p -> neutral_case_goal i H;
  top_movable : forall (i : head_input (Σ := Σ) (declarations := declarations)),
    movable_head_related (Σ := Σ) i.(hi_Γ) i.(hi_t) i.(hi_u) ->
    exec (Untyped.head_step declarations universes (trans_local i.(hi_Γ))
      (trans i.(hi_t)) (trans i.(hi_u))) (Some true) }.

Lemma neutral_case_complete (shapes : untyped_neutral_shape_obligations)
  (tops : untyped_neutral_top_obligations) i H : neutral_case_goal i H.
Proof.
  intros plain convH sortedH normalH notProd nonrecord.
  pose proof (normalT := i.(hi_whnf)). unfold C.whnf in normalT.
  set (t := i.(hi_t)) in normalT. assert (et : i.(hi_t) = t) by reflexivity. clearbody t.
  depelim normalT.
  all: try (exfalso; rewrite et in plain; cbn in plain; destruct (trans (hi_u i)); discriminate plain).
  all: try (exfalso; pose proof (nu := i.(hi_nu)); rewrite et in nu; cbn in nu; exact nu).
  all: try (exfalso; pose proof (root := nonproduct_not_upA _ _ _ _ _ i.(hi_left) convH normalH notProd);
    rewrite et in root; exact root).
  2: exact (tops.(top_ind) i H _ _ _ et plain convH sortedH normalH notProd nonrecord).
  2: exact (tops.(top_construct) i H _ _ _ _ et plain convH sortedH normalH notProd nonrecord).
  2: exact (tops.(top_cofix) i H _ _ [] et plain convH sortedH normalH notProd nonrecord).
  2: exact (tops.(top_prim) i H _ et plain convH sortedH normalH notProd nonrecord).
  2: exact (tops.(top_cofix) i H _ _ _ et plain convH sortedH normalH notProd nonrecord).
  subst t. rename normalT into neutralT.
  pose proof (left := i.(hi_left)). pose proof (right := i.(hi_right)).
  pose proof (sorted := i.(hi_sorted)). pose proof (stop' := i.(hi_whnf')).
  pose proof (ih := i.(hi_ih)). pose proof (comparable := i.(hi_comparable)).
  pose proof (sprop := i.(hi_sprop)). pose proof (red := i.(hi_red)). pose proof (cert0 := i.(hi_cert0)).
  pose proof (leftH := type_Conv _ _ _ _ _ _ left sortedH convH).
  destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ leftH sortedH) as [nH [m certF]].
  pose proof (happ := joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison).
  pose proof (sizes := normal_form_eqb_size _ _ _
    (comparison_complete_observe wfΣ hNorm hInj happ convH red cert0 certF)).
  (* The right operand is typed at [H], unless both operands are types. *)
  assert (typedY : typing Σ (i.(hi_Γ) ,,, []) (mkApps (lift0 #|@nil context_decl| i.(hi_u)) []) H +
    (∑ s0, convSpec0 typing Σ (i.(hi_Γ) ,,, [])  H (tSort s0) (tSort i.(hi_s)))).
  { destruct comparable as [ch|[s0 [s0' [eA eA2]]]].
    - left. apply (cast_top (fun x => typing Σ (i.(hi_Γ) ,,, []) x H)).
      exact (PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym ch)
        (PCUICConversionChain.chain_cons (_; convH) (PCUICConversionChain.chain_nil _ _ _))) right).
    - right. exists s0. rewrite eA in convH. exact (conv_Sym _ _ _  _ _ _ convH). }
  (* The right operand is no arity lift: its type is no product. *)
  assert (rootU : match i.(hi_u) with tUpA _ _ _ => False | _ => True end).
  { destruct comparable as [ch|[s0 [s0' [eA eA2]]]].
    - exact (nonproduct_not_upA _ _ _ _ _
        (PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym ch)
          (PCUICConversionChain.chain_cons (_; convH) (PCUICConversionChain.chain_nil _ _ _))) right)
        (conv_Refl _ _ _ _ _ sortedH) normalH notProd).
    - rewrite eA2 in right. exact (sorted_not_upA wfΣ hInj hNorm _ _ _ right). }
  assert (transfer0 : ∥ convSpec0 typing Σ i.(hi_Γ)  i.(hi_t) i.(hi_u) i.(hi_A) ∥ ->
    ∥ convSpec0 typing Σ (i.(hi_Γ) ,,, [])  (mkApps (lift0 #|@nil context_decl| i.(hi_t)) [])
        (mkApps (lift0 #|@nil context_decl| i.(hi_u)) []) H ∥).
  { intros [converted]. apply sq.
    apply (cast_top (fun x => convSpec0 typing Σ (i.(hi_Γ) ,,, [])  x (mkApps (lift0 #|@nil context_decl| i.(hi_u)) []) H)).
    apply (cast_top (fun y => convSpec0 typing Σ (i.(hi_Γ) ,,, [])  i.(hi_t) y H)).
    exact (conversion_retype wfΣ converted leftH). }
  destruct (eta_descent (nf_core_size i.(hi_n)) _ _ _ i.(hi_A) False (S (nf_core_size m)) m (Nat.lt_succ_diag_r _) [] [] H nH _ sprop
    (typing_wf_local left)
    (inl (cast_top (fun x => C.whne Σ (i.(hi_Γ) ,,, []) x) _ neutralT))
    (cast_top (fun x => C.deep_normal Σ (i.(hi_Γ) ,,, []) x m H nH _) _ certF)
    ltac:(lia)
    (cast_top (fun x => C.whnf Σ (i.(hi_Γ) ,,, []) x) _ stop')
    (cast_top (fun x => isLambda x = false) _ (plain_not_lambda _ _ plain))
    (cast_top (fun x => (match x with tUpA _ _ _ => False | _ => True end : Prop)) i.(hi_u) rootU)
    typedY
    (fun _ => (normalH, (nonrecord, notProd))) (fun ne => ne eq_refl) transfer0)
    as [Δ extra idxC ndsC nargsC T nT sN wfΔ _ (mfixC & idxC' & argsC & eT) _ _ _ _ _ _|Δ extra nb T sN wfΔ certB small transfer|Δ extra ind ui params mdecl idecl cdecl nonempty absurd wfΔ declared record typedR].
  { exfalso. rewrite eT in neutralT. exact (whne_not_mkApps_cofix _ _ _ _ neutralT). }
  - destruct (neutral_complete (nf_core_size i.(hi_n)) ih shapes (S (nf_core_size nb)) nb (Nat.lt_succ_diag_r _)
      _ Δ _ _ extra T sN wfΔ (_; left) (_; right) neutralT stop' certB small) as [answer [e correct]].
    unfold head_answer. exists answer. split; [exact e|].
    intro converted. destruct (transfer converted) as [agree]. exact (correct agree).
  - destruct absurd.
Qed.

Definition neutral_obligations_from (shapes : untyped_neutral_shape_obligations)
  (tops : untyped_neutral_top_obligations) :
  untyped_neutral_case_obligations (Σ := Σ) (declarations := declarations) :=
  {| neutral_case := fun i H => neutral_case_complete shapes tops i H;
     neutral_movable := tops.(top_movable) |}.

(** Completeness of the checker, up to the shape obligations (cases and
    fixpoints inside neutrals) and the global-head obligations. *)
Theorem untyped_complete_from_obligations (shapes : untyped_neutral_shape_obligations)
  (tops : untyped_neutral_top_obligations) Γ t u A s
  (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
  exists answer, hasdef (computational_pfix body (untyped_conv (trans_local Γ) (trans t) (trans u))) (Some answer) /\
    (answer = true <-> ∥ convSpec0 typing Σ Γ  t u A ∥).
Proof.
  exact (untyped_complete_from_neutral wfΣ hInj hHeads hNorm hComparison translated
    (neutral_obligations_from shapes tops) Γ t u A s left right sorted).
Qed.

End Neutral.
