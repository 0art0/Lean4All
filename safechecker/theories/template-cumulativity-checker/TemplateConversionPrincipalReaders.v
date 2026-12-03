(* Distributed under the terms of the MIT license. *)
(** Principal sources, readers and eta, and the partial joint induction.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionPrincipalReaderOrder] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete PCUICComputationalNormalSound PCUICNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder TemplateConversionHeadRanks TemplateConversionComparisonRanks TemplateConversionPartial TemplateConversionPartialProofs.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateConversionOrigins.
From Partial Require Partial PFix.
From Stdlib Require ssreflect Lia.
From Equations Require Equations.
Module TemplateConversionPrincipalReaderOrder.
Arguments existT {A P}.
(** Principal readers use the same certificate order as head evaluation and
    singleton guards, following inferred types through applications and projections. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedSpine.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete PCUICComputationalNormalSound PCUICNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionComparisonRanks.TemplateConversionApplicationProgress TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialInference TemplateConversionPartialProofs.TemplateConversionPartialReader TemplateConversionPartialProofs.TemplateConversionPartialReaderProgress TemplateConversionPartialProofs.TemplateConversionPartialOrder PartialFixpoint TemplateConversionOrigins.TemplateConversionTwoContextsOrder TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness.
Import Partial PFix.
Import ssreflect Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Sources.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.

(** Applications, including recursive spines, and projections follow the
    inferred type, independently of their cached annotations: an application
    continues at the codomain of the product its head's type exposes, as
    [dn_spine_cons] does, and a projection is typed at the declared type read
    off its scrutinee's exposed inductive, as [dn_neutral_proj] concludes.
    Exposure traces here identify the head; their size is never used as a
    termination assumption. The execution uses a trace selected from the
    parent normalization certificate instead. *)
Inductive template_principal_source (Γ : context) : term -> term -> Type :=
| principal_declaration f T :
    template_declared_head_type (Σ := Σ) Γ f T -> template_principal_source Γ f T
| principal_application na sa sb A B f a T :
    template_principal_source Γ f T ->
    C.whred Σ Γ T (tProd na sa sb A B) ->
    template_principal_source Γ (tApp na sa sb A B f a) (subst0 [a] B)
| principal_inferred_application na sa sb A B f a T nb sc sd D E :
    template_principal_source Γ f T ->
    C.whred Σ Γ T (tProd nb sc sd D E) ->
    template_principal_source Γ (tApp na sa sb A B f a) (subst0 [a] E)
| principal_projection p u pars s c T W v args md id cd pd :
    template_principal_source Γ c T ->
    C.whred Σ Γ T W -> strip_ind_up W = tInd p.(proj_ind) v args ->
    declared_projection Σ p md id cd pd ->
    #|args| = md.(ind_npars) ->
    template_principal_source Γ (tProj p u pars s c)
      (subst0 (c :: List.rev args) pd.(proj_type)@[v])
| principal_case ci p c brs md id :
    declared_inductive Σ ci.(ci_ind) md id ->
    template_principal_source Γ (tCase ci p c brs)
      (PCUICNormalSyntax.case_result_type ci md id p p.(pindices) c)
| principal_fix ds idx decl :
    nth_error ds idx = Some decl ->
    template_principal_source Γ (tFix ds idx) decl.(dtype)
| principal_cofix ds idx decl :
    nth_error ds idx = Some decl ->
    template_principal_source Γ (tCoFix ds idx) decl.(dtype).

Inductive template_principal_spine (Γ : context) : term -> list app_annot -> term -> Type :=
| principal_spine_nil T : template_principal_spine Γ T [] T
| principal_spine_cons T a args R nb sc sd D E :
    C.whred Σ Γ T (tProd nb sc sd D E) ->
    template_principal_spine Γ (subst0 [a.(aa_arg)] E) args R ->
    template_principal_spine Γ T (a :: args) R.
Derive Signature for template_principal_spine.

Derive Signature for template_principal_source.
Lemma template_principal_mkApps_inv Γ h args R
 (source : template_principal_source Γ (mkApps h args) R)
 (recursive : PCUICNormalSyntax.isFixApp h = true) :
 {T : term & template_principal_source Γ h T * template_principal_spine Γ T args R}.
Proof.
 induction args as [|a args ih] in h, R, source, recursive |- *.
 - exists R. split; [exact source|constructor].
 - assert (recursive_app : PCUICNormalSyntax.isFixApp (mkApp a h) = true).
   { unfold PCUICNormalSyntax.isFixApp. rw head_tapp. exact recursive. }
   destruct (ih (mkApp a h) R source recursive_app) as [T [head rest]].
   destruct a as [na sa sb A B a]. cbn [mkApp] in head.
   depelim head.
   + match goal with d : template_declared_head_type _ _ _ |- _ => depelim d end.
   + eexists. split; [exact head|]. econstructor; eassumption.
   + eexists. split; [exact head|]. econstructor; eassumption.
Qed.

End Sources.

(** The translation erases lifts, so a lifted inductive and its lowering
    translate alike (TO_REVIEW note 44). *)
Lemma principal_trans_strip W : trans (strip_ind_up W) = trans W.
Proof. destruct W; try reflexivity. destruct W; reflexivity. Qed.

Section Model.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.

(** The normalization argument only needs these local execution rules.
    Both concrete implementations below discharge all fields; the record
    contains no totality requirement. *)
Record template_reader_model := {
 reader_head : context -> term -> term -> Prop;
 reader_infer : context -> term -> term -> Prop;
 reader_spine : context -> term -> list app_annot -> term -> Prop;
 reader_declared : forall Γ f T, template_declared_head_type (Σ := Σ) Γ f T -> reader_infer Γ f T;
 reader_nil : forall Γ T, reader_spine Γ T [] T;
 reader_cons : forall Γ T nb sc sd D E a args R,
   reader_head Γ T (tProd nb sc sd D E) ->
   reader_spine Γ (subst0 [a.(aa_arg)] E) args R -> reader_spine Γ T (a :: args) R;
 reader_app : forall Γ na sa sb A B f a T nb sc sd D E,
   reader_infer Γ f T -> reader_head Γ T (tProd nb sc sd D E) ->
   reader_infer Γ (tApp na sa sb A B f a) (subst0 [a] E);
 reader_projection : forall Γ p u pars s c X md id cd pd v args,
   declared_projection Σ p md id cd pd -> #|args| = md.(ind_npars) ->
   reader_infer Γ c X -> forall W, reader_head Γ X W -> strip_ind_up W = tInd p.(proj_ind) v args ->
   reader_infer Γ (tProj p u pars s c) (subst0 (c :: List.rev args) pd.(proj_type)@[v]);
 reader_case : forall Γ ci p c brs md id T,
   declared_inductive Σ ci.(ci_ind) md id -> typing Σ Γ (tCase ci p c brs) T ->
   reader_infer Γ (tCase ci p c brs) (PCUICNormalSyntax.case_result_type ci md id p p.(pindices) c);
 reader_fix : forall Γ ds idx decl, nth_error ds idx = Some decl ->
   reader_infer Γ (tFix ds idx) decl.(dtype);
 reader_mkApps : forall Γ h T args R,
   reader_infer Γ h T -> reader_spine Γ T args R -> reader_infer Γ (mkApps h args) R
}.
End Model.

Section Reader.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (model : template_reader_model (Σ := Σ)).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_model_spine_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_spine Γ h T args _ A => fun cert => forall R,
     template_principal_spine (Σ := Σ) Γ T args R ->
     (R = A) *
     (forall budget, csize cert <= budget ->
       (forall Δ U (query : template_head_task (Σ := Σ) Δ U),
         template_head_task_size query < budget -> forall u, Σ ⨾ Δ ⊢ U : tSort u ->
         reader_head model Δ U query.(head_task_end)) ->
       reader_spine model Γ T args R)
 | _ => fun _ => unit
 end cert.

Definition template_model_spine_statement_in_context j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_spine Γ h T args _ A => fun cert => forall R,
     template_principal_spine (Σ := Σ) Γ T args R ->
     (R = A) *
     (forall budget, csize cert <= budget ->
       (forall U (query : template_head_task (Σ := Σ) Γ U),
         template_head_task_size query < budget -> forall u, Σ ⨾ Γ ⊢ U : tSort u ->
         reader_head model Γ U query.(head_task_end)) ->
       reader_spine model Γ T args R)
 | _ => fun _ => unit
 end cert.

Lemma template_model_spine_reader_in_context j (cert : C.certified_derivation Σ j) :
 template_model_spine_statement_in_context j cert.
Proof.
 induction cert; cbn [template_model_spine_statement_in_context] in *; try exact tt.
 - intros R source. depelim source. split; [reflexivity|]. intros budget bounded earlier. apply reader_nil.
 - intros R source. depelim source.
   (* the certificate and the source read the same product: both are the
      weak-head form of the incoming type *)
   pose proof cert4 as exposure. depelim exposure.
   match goal with
   | r : C.certified_derivation _ (C.nj_red _ T _), n : C.certified_derivation _ (C.nj_whnf _ _) |- _ =>
     pose proof (read := whnf_reduct_unique wfΣ hNorm hInj r n
       w (C.dn_whnf_prod Σ Γ nb sc sd D E))
   end.
   injection read as names domsort codsort domains codomains. subst na' sA' sB' A' B'.
   destruct (IHcert7 _ source) as [same rest]. subst R. split; [reflexivity|].
   intros budget bounded earlier.
   destruct (template_retained_type_head _ cert8) as [query smaller].
   assert (lower : template_head_task_size query < budget).
   { eapply Nat.lt_le_trans; [|exact bounded].
     change (template_head_task_size query < Datatypes.S
       (csize cert1 + csize cert2 + csize cert3 + csize cert4 + csize cert5 + csize cert6
        + csize cert7 + csize cert8)). lia. }
   pose proof (exposed := earlier T query lower _ (C.deep_type_has_type Σ _ _ _ _ cert8)).
   pose proof (same := whnf_reduct_unique wfΣ hNorm hInj query.(head_task_red) query.(head_task_stop)
     w (C.dn_whnf_prod Σ Γ nb sc sd D E)).
   rw same in exposed.
   apply reader_cons with (nb := nb) (sc := sc) (sd := sd) (D := D) (E := E).
   + exact exposed.
   + apply (rest budget); [|exact earlier].
     eapply Nat.le_trans; [|exact bounded].
     change (csize cert7 <= Datatypes.S
       (csize cert1 + csize cert2 + csize cert3 + csize cert4 + csize cert5 + csize cert6
        + csize cert7 + csize cert8)). lia.
Qed.

Lemma template_model_spine_reader j (cert : C.certified_derivation Σ j) :
  template_model_spine_statement j cert.
Proof.
  pose proof (template_model_spine_reader_in_context j cert) as scoped.
  destruct j; cbn [template_model_spine_statement template_model_spine_statement_in_context] in *;
    try exact tt.
  intros R source. destruct (scoped R source) as [same run].
  split; [exact same|]. intros budget bounded earlier.
  eapply run; [exact bounded|]. intros U query lower u sorted.
  exact (earlier _ U query lower u sorted).
Qed.

(** The type a neutral's principal type exposes: the neutral's own type, or,
    for a neutral lowered by [dn_neutral_lower] (TO_REVIEW note 44), the lift
    of its inductive type. *)
Definition principal_exposure (W A : term) (s0 s : sort) : Type :=
  ((W = A) * (s0 = s)) + ∑ i u args, (A = tInd i u args) * (W = tUp s s0 (tInd i u args)).

Lemma principal_strip_red Γ X Y i u args :
  C.whred Σ Γ X Y -> strip_ind_up X = tInd i u args -> strip_ind_up Y = strip_ind_up X.
Proof.
  intros h e. destruct (strip_ind_up_cases X) as [(a&b&i0&u0&args0&->)|e0].
  - destruct (red_from_up_ind h) as [->| ->]; reflexivity.
  - rw e0 in e. subst X. now rw (red_from_value_former _ (tInd i u args) _ eq_refl h).
Qed.

Lemma principal_strip_agree Γ T W W' i u args i' u' args' :
  C.whred Σ Γ T W -> C.whred Σ Γ T W' ->
  strip_ind_up W = tInd i u args -> strip_ind_up W' = tInd i' u' args' ->
  tInd i u args = tInd i' u' args'.
Proof.
  intros h h' e e'. destruct (whred_prefix wfΣ hNorm hInj h h') as [r|r].
  - rw (principal_strip_red _ _ _ _ _ _ r e) in e'. congruence.
  - rw (principal_strip_red _ _ _ _ _ _ r e') in e. congruence.
Qed.

(** A weak head normal exposure of an inductive, lifted or not. *)
Lemma principal_ind_head_task Γ T W i u args (trace : C.whred Σ Γ T W) :
  strip_ind_up W = tInd i u args ->
  ∑ q : template_head_task (Σ := Σ) Γ T,
    (strip_ind_up q.(head_task_end) = tInd i u args) * (template_head_task_size q <= csize trace + 3).
Proof.
  intro e. destruct (strip_ind_up_cases W) as [(a0&b0&i0&u0&args0&->)|e0].
  - cbn in e. injection e as -> -> ->. destruct (normal_sort_eqb Σ a0 b0) eqn:eq.
    + destruct (template_compose_red_size _ trace _
        (C.dn_red_step Σ Γ _ _ _ (C.dn_up_refl Σ Γ a0 b0 _ eq) (C.dn_red_refl Σ Γ _)))
        as [combined size].
      exists {| head_task_end := tInd i u args; head_task_red := combined;
        head_task_stop := C.dn_whnf_ind Σ Γ i u args |}.
      split; [reflexivity|]. change (csize combined + 1 <= csize trace + 3). cbn in size. lia.
    + exists {| head_task_end := tUp a0 b0 (tInd i u args); head_task_red := trace;
        head_task_stop := C.dn_whnf_up_ind Σ Γ a0 b0 i u args eq |}.
      split; [reflexivity|]. change (csize trace + 1 <= csize trace + 3). lia.
  - rw e0 in e. subst W.
    exists {| head_task_end := tInd i u args; head_task_red := trace;
      head_task_stop := C.dn_whnf_ind Σ Γ i u args |}.
    split; [reflexivity|]. change (csize trace + 1 <= csize trace + 3). lia.
Qed.

Definition template_model_reader_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_neutral Γ f _ A s => fun cert => forall T,
     template_principal_source (Σ := Σ) Γ f T ->
     {W : term & {s0 : sort & principal_exposure W A s0 s *
     {trace : C.whred Σ Γ T W &
       ((Σ ⨾ Γ ⊢ T : tSort s0) * (csize trace < csize cert)) *
       (forall budget : nat, csize cert <= budget ->
        (forall Δ U (query : template_head_task (Σ := Σ) Δ U),
          template_head_task_size query < budget ->
          forall u, Σ ⨾ Δ ⊢ U : tSort u ->
          reader_head model Δ U query.(head_task_end)) ->
        reader_infer model Γ f T)}}}
 | _ => fun _ => unit
 end cert.

Definition template_model_reader_statement_in_context j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_neutral Γ f _ A s => fun cert => forall T,
     template_principal_source (Σ := Σ) Γ f T ->
     {W : term & {s0 : sort & principal_exposure W A s0 s *
     {trace : C.whred Σ Γ T W &
       ((Σ ⨾ Γ ⊢ T : tSort s0) * (csize trace < csize cert)) *
       (forall budget : nat, csize cert <= budget ->
        (forall U (query : template_head_task (Σ := Σ) Γ U),
          template_head_task_size query < budget ->
          forall u, Σ ⨾ Γ ⊢ U : tSort u ->
          reader_head model Γ U query.(head_task_end)) ->
        reader_infer model Γ f T)}}}
 | _ => fun _ => unit
 end cert.

(** The projection and application queries below select strictly smaller
    evidence in the existing shared order. No normal-form-size reset occurs. *)
Theorem template_model_reader_in_context j (cert : C.certified_derivation Σ j) :
 template_model_reader_statement_in_context j cert.
Proof.
 induction cert; cbn [template_model_reader_statement_in_context] in *; try exact tt.
 all: intros T source.
 - depelim source. depelim t0. rw e in e1. injection e1 as <-.
   eexists; eexists; split; [left; split; reflexivity|]. exists (C.dn_red_refl Σ Γ _). split; [split; [exact t|]|].
   + change (1 < Datatypes.S (csize cert)). pose proof (certified_derivation_size_positive _ cert). lia.
   + intros budget bounded earlier. exact (reader_declared model Γ _ _ (declared_head_rel Γ i decl e)).
 - depelim source.
   pose proof (same := template_declared_head_type_unique wfΣ Γ _ _ _ t1
     (declared_head_const Γ c u decl d)). subst T.
   eexists; eexists; split; [left; split; reflexivity|]. exists (C.dn_red_refl Σ Γ _). split; [split; [exact t0|]|].
   + change (1 < Datatypes.S (csize cert)). pose proof (certified_derivation_size_positive _ cert). lia.
   + intros budget bounded earlier. exact (reader_declared model Γ _ _ (declared_head_const Γ c u decl d)).
 - depelim source.
   + depelim t1.
   + destruct (IHcert2 _ source) as [W0 [s00 [[[-> ->]|(?&?&?&eA&_)] [trace [[sorted smaller] read]]]]]; [|discriminate eA].
     pose proof (same := whnf_reduct_unique wfΣ hNorm hInj trace
       (C.dn_whnf_prod Σ Γ na' sA' sB' A' B') w
       (C.dn_whnf_prod Σ Γ na sA sB A B)).
     injection same as names domsort codsort domains codomains. subst na' sA' sB' A' B'.
     eexists; eexists; split; [left; split; reflexivity|]. exists (C.dn_red_refl Σ Γ _). split; [split; [exact t0|]|].
     * change (1 < Datatypes.S (csize cert1 + csize cert2 + csize cert3 +
         csize cert4 + csize cert5 + csize cert6 + csize cert7)).
       pose proof (certified_derivation_size_positive _ cert1). lia.
     * intros budget bounded earlier.
       assert (child_bound : csize cert2 < budget).
       { eapply Nat.lt_le_trans; [|exact bounded].
         change (csize cert2 < Datatypes.S (csize cert1 + csize cert2 + csize cert3 +
           csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia. }
       pose proof (read_f := read budget (Nat.lt_le_incl _ _ child_bound) earlier).
       pose (query := ({| head_task_end := tProd na sA sB A B; head_task_red := trace;
         head_task_stop := C.dn_whnf_prod Σ Γ na sA sB A B |} : template_head_task (Σ := Σ) Γ T0)).
       assert (lower : template_head_task_size query < budget).
       { change (csize trace + 1 < budget). lia. }
       pose proof (exposed := earlier T0 query lower _ sorted).
       exact (reader_app model Γ na sA sB A B f a T0 na sA sB A B read_f exposed).
   + destruct (IHcert2 _ source) as [W0 [s00 [[[-> ->]|(?&?&?&eA&_)] [trace [[sorted smaller] read]]]]]; [|discriminate eA].
     pose proof (same := whnf_reduct_unique wfΣ hNorm hInj trace
       (C.dn_whnf_prod Σ Γ na' sA' sB' A' B') w
       (C.dn_whnf_prod Σ Γ nb sc sd D E)).
     injection same as names domsort codsort domains codomains. subst nb sc sd D E.
     eexists; eexists; split; [left; split; reflexivity|]. exists (C.dn_red_refl Σ Γ _). split; [split; [exact t0|]|].
     * change (1 < Datatypes.S (csize cert1 + csize cert2 + csize cert3 +
         csize cert4 + csize cert5 + csize cert6 + csize cert7)).
       pose proof (certified_derivation_size_positive _ cert1). lia.
     * intros budget bounded earlier.
       assert (child_bound : csize cert2 < budget).
       { eapply Nat.lt_le_trans; [|exact bounded].
         change (csize cert2 < Datatypes.S (csize cert1 + csize cert2 + csize cert3 +
           csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia. }
       pose proof (read_f := read budget (Nat.lt_le_incl _ _ child_bound) earlier).
       pose (query := ({| head_task_end := tProd na' sA' sB' A' B'; head_task_red := trace;
         head_task_stop := C.dn_whnf_prod Σ Γ na' sA' sB' A' B' |} : template_head_task (Σ := Σ) Γ T0)).
       assert (lower : template_head_task_size query < budget).
       { change (csize trace + 1 < budget). lia. }
       pose proof (exposed := earlier T0 query lower _ sorted).
       exact (reader_app model Γ na sA sB A B f a T0 na' sA' sB' A' B' read_f exposed).
 - depelim source.
   + match goal with d : template_declared_head_type _ _ _ |- _ => depelim d end.
   + destruct (annotated_projection_unique (wfΣ := wfΣ) d d0) as [-> [-> [-> ->]]].
     destruct (IHcert4 _ source) as [W0 [s00 [ex [trace [[sorted smaller] read]]]]].
     assert (eW0 : strip_ind_up W0 = tInd p.(proj_ind) u' args).
     { destruct ex as [[-> ->]|(?&?&?&eA&->)]; [reflexivity|]. cbn. now rw eA. }
     pose proof (same := principal_strip_agree _ _ _ _ _ _ _ _ _ _ trace w eW0 e3).
     injection same as insts parameters. subst v args0.
     destruct (principal_ind_head_task _ _ _ _ _ _ trace eW0) as [query [qend qsize]].
     eexists; eexists; split; [left; split; reflexivity|]. exists (C.dn_red_refl Σ Γ _). split; [split|].
     * exact (C.deep_type_has_type Σ _ _ _ _ cert7).
     * change (1 < Datatypes.S (csize cert1 + csize cert2 + csize cert3 +
         csize cert4 + csize cert5 + csize cert6 + csize cert7)).
       pose proof (certified_derivation_size_positive _ cert1). lia.
     * intros budget bounded earlier.
       assert (child_bound : csize cert4 < budget).
       { eapply Nat.lt_le_trans; [|exact bounded].
         change (csize cert4 < Datatypes.S (csize cert1 + csize cert2 + csize cert3 +
           csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia. }
       pose proof (read_c := read budget (Nat.lt_le_incl _ _ child_bound) earlier).
       assert (lower : template_head_task_size query < budget).
       { pose proof (certified_derivation_size_positive _ cert1).
         pose proof (certified_derivation_size_positive _ cert2).
         pose proof (certified_derivation_size_positive _ cert3).
         eapply Nat.le_lt_trans; [exact qsize|]. eapply Nat.lt_le_trans; [|exact bounded].
         change (csize trace + 3 < Datatypes.S (csize cert1 + csize cert2 + csize cert3 +
           csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia. }
       pose proof (exposed := earlier T0 query lower _ sorted).
       eapply reader_projection; [exact d|eassumption|exact read_c|exact exposed|exact qend].
 - depelim source.
   + match goal with d : template_declared_head_type _ _ _ |- _ => depelim d end.
   + pose proof (same := declared_inductive_inj
       (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
       (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d0)).
     destruct same as [-> ->].
     eexists; eexists; split; [left; split; reflexivity|]. exists (C.dn_red_refl Σ Γ _). split; [split|].
     * eapply case_type_sorting; [exact d| |eassumption|eassumption].
       exact (C.deep_type_has_type Σ _ _ _ _ cert4).
     * change (1 < Datatypes.S (csize cert1 + csize cert2 + csize cert3 + csize cert4 + csize cert5 + csize cert6 + csize cert7 + csize cert8)).
       pose proof (certified_derivation_size_positive _ cert1). lia.
     * intros budget bounded earlier.
       exact (reader_case model Γ _ _ _ _ _ _ _ d t).
 - depelim source.
   + match goal with d : template_declared_head_type _ _ _ |- _ => depelim d end.
   + pose proof (same := declared_inductive_inj
       (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d.(C.ic_declared))
       (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d0)).
     destruct same as [-> ->].
     eexists; eexists; split; [left; split; reflexivity|]. exists (C.dn_red_refl Σ Γ _). split; [split|].
     * eapply case_type_sorting; [exact d.(C.ic_declared)| |eassumption|exact d.(C.ic_scrutinee)].
       exact (C.deep_type_has_type Σ _ _ _ _ cert5).
     * change (1 < Datatypes.S (csize cert1 + csize cert2 + csize cert3 + csize cert4 + csize cert5 + csize cert6 + csize cert7)).
       pose proof (certified_derivation_size_positive _ cert1). lia.
     * intros budget bounded earlier.
       exact (reader_case model Γ _ _ _ _ _ _ _ d.(C.ic_declared) d.(C.ic_case_typing)).
 - depelim source.
   + match goal with d : template_declared_head_type _ _ _ |- _ => depelim d end.
   + pose proof (same := declared_inductive_inj
       (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
       (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d0)).
     destruct same as [-> ->].
     eexists; eexists; split; [left; split; reflexivity|]. exists (C.dn_red_refl Σ Γ _). split; [split|].
     * eapply case_type_sorting; [exact d| |eassumption|eassumption].
       exact (C.deep_type_has_type Σ _ _ _ _ cert3).
     * change (1 < Datatypes.S (csize cert1 + csize cert2 + csize cert3 + csize cert4)).
       pose proof (certified_derivation_size_positive _ cert1). lia.
     * intros budget bounded earlier.
       exact (reader_case model Γ _ _ _ _ _ _ _ d t).
 - destruct (template_principal_mkApps_inv Γ (tFix mfix idx) args T source eq_refl)
     as [Tin [head spine]].
   depelim head.
   + match goal with d : template_declared_head_type _ _ _ |- _ => depelim d end.
   + rw e in e0. injection e0 as <-.
     destruct (template_model_spine_reader_in_context _ cert3 _ spine) as [same run]. subst T.
     eexists; eexists; split; [left; split; reflexivity|]. exists (C.dn_red_refl Σ Γ _). split; [split; [exact t0|]|].
     * change (1 < Datatypes.S (csize cert1 + csize cert2 + csize cert3)).
       pose proof (certified_derivation_size_positive _ cert1). lia.
     * intros budget bounded earlier.
       eapply reader_mkApps with (T := decl.(dtype)).
       -- exact (reader_fix model Γ mfix idx decl e).
       -- apply (run budget); [|exact earlier].
          eapply Nat.le_trans; [|exact bounded].
          change (csize cert3 <= Datatypes.S (csize cert1 + csize cert2 + csize cert3)). lia.
 - (* a lowering exposes the lift of the inductive (note 44) *)
   destruct (IHcert _ source) as [W0 [s00 [[[-> ->]|(?&?&?&eA&_)] [trace [[sorted smaller] read]]]]];
     [|discriminate eA].
   exists (tUp s s' (tInd i u args)), s'. split; [right; exists i, u, args; split; reflexivity|].
   exists trace. split; [split; [exact sorted|change (csize trace < Datatypes.S (csize cert)); lia]|].
   intros budget bounded earlier. apply (read budget); [|exact earlier].
   eapply Nat.le_trans; [|exact bounded]. change (csize cert <= Datatypes.S (csize cert)). lia.
 - destruct (IHcert1 _ source) as [W0 [s00 [[[-> ->]|(i0&u0&a0&eA&eW)] [prefix [[sorted smaller] read]]]]].
   2:{ subst A. unfold C.deep_red_type in cert2. depelim cert2.
       pose proof (red_from_value_former _ (tInd i0 u0 a0) _ eq_refl cert2_1) as ->.
       exists W0, s00. split; [right; exists i0, u0, a0; split; [reflexivity|exact eW]|].
       exists prefix. split; [split; [exact sorted|]|].
       + change (csize prefix < Datatypes.S (csize cert1 + Datatypes.S (csize cert2_1 + csize cert2_2))). lia.
       + intros budget bounded earlier. apply (read budget); [|exact earlier].
         eapply Nat.le_trans; [|exact bounded].
         change (csize cert1 <= Datatypes.S (csize cert1 + Datatypes.S (csize cert2_1 + csize cert2_2))). lia. }
   eexists; eexists; split; [left; split; reflexivity|].
   unfold C.deep_red_type in cert2. depelim cert2.
   destruct (template_compose_red_size _ prefix _ cert2_1) as [combined size].
   exists combined. split; [split; [exact sorted|]|].
   + change (csize combined < Datatypes.S (csize cert1 + Datatypes.S (csize cert2_1 + csize cert2_2))). lia.
   + intros budget bounded earlier. apply (read budget); [|exact earlier].
     eapply Nat.le_trans; [|exact bounded].
     change (csize cert1 <= Datatypes.S (csize cert1 + Datatypes.S (csize cert2_1 + csize cert2_2))). lia.
Qed.
Theorem template_model_reader j (cert : C.certified_derivation Σ j) :
  template_model_reader_statement j cert.
Proof.
  pose proof (template_model_reader_in_context j cert) as scoped.
  destruct j; cbn [template_model_reader_statement template_model_reader_statement_in_context] in *;
    try exact tt.
  intros T source.
  destruct (scoped T source) as (W & level & shape & trace & facts & run).
  exists W, level. split; [exact shape|]. exists trace. split; [exact facts|].
  intros budget bounded earlier.
  eapply run; [exact bounded|]. intros U query lower u sorted.
  exact (earlier _ U query lower u sorted).
Qed.

End Reader.

Section Reader.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Local Abbreviation csize c := (certified_derivation_size _ c).

End Reader.
End TemplateConversionPrincipalReaderOrder.

(** * [TemplateConversionPrincipalSources] *)
From MetaRocq.PCUIC Require PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICAlphaAdmissible PCUICConversionBoundary PCUICCtxInst PCUICClosedTyp PCUICWfUniverses PCUICSubstitution PCUICSubslet.
From MetaRocq.PCUIC.Conversion Require PCUICProjectionRetyping PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require TemplateConversionSimulations TemplateCheckCompleteness.
From MetaRocq.PCUIC Require PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require PCUICChainCollapse.
From Stdlib Require ssrbool.
Module TemplateConversionPrincipalSources.
Arguments existT {A P}.
(** Principal sources of neutral readers and recursive spines, read off the
    terms' own inferred types. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICAnnotatedProjection PCUICConversionBoundary PCUICWeakeningEnvTyp PCUICCtxInst PCUICClosedTyp PCUICWfUniverses PCUICSubstitution PCUICSubslet.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICProjectionRetyping PCUICComputationalNormalSound PCUICNormalComplete PCUICNormalComparisonInduction PCUICNormalSound.
Import PCUICToTemplate.
Import TemplateConversionPrincipalReaderOrder TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionComparisonRanks.TemplateConversionApplicationProgress TemplateConversionSimulations.TemplateConversionCoherence TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateCheckCompleteness.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Inductive template_principal_shape : term -> Type :=
| principal_shape_rel i : template_principal_shape (tRel i)
| principal_shape_const kn u : template_principal_shape (tConst kn u)
| principal_shape_app na sa sb A B f a : template_principal_shape f ->
    template_principal_shape (tApp na sa sb A B f a)
| principal_shape_proj p u pars s c : template_principal_shape c ->
    template_principal_shape (tProj p u pars s c)
| principal_shape_case ci p c brs : template_principal_shape (tCase ci p c brs)
| principal_shape_fix ds idx : template_principal_shape (tFix ds idx)
| principal_shape_cofix ds idx : template_principal_shape (tCoFix ds idx).

Lemma template_principal_shape_mkApps h args : template_principal_shape h ->
 template_principal_shape (mkApps h args).
Proof.
 induction args as [|a args ih] in h |- *; intro source; [exact source|].
 apply ih. destruct a. now apply principal_shape_app.
Qed.

Definition template_principal_shape_statement (j : C.normalization_judgment) : Type :=
 match j with C.nj_neutral _ t _ _ _ => template_principal_shape t | _ => unit end.

Lemma template_neutral_principal_shape {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 j (cert : C.certified_derivation Σ j) : template_principal_shape_statement j.
Proof.
 induction cert; cbn [template_principal_shape_statement] in *; try exact tt.
 - constructor.
 - constructor.
 - now constructor.
 - now constructor.
 - constructor.
 - constructor.
 - constructor.
 - apply template_principal_shape_mkApps. constructor.
 - exact IHcert.
 - exact IHcert1.
Qed.

Section Exposure.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ).

Lemma template_lagree_product_shape Γ na sa sb A B H :
 PCUICChainCollapse.lagree (Σ := Σ) Γ (tProd na sa sb A B) H ->
 {nb : aname & {sc : sort & {sd : sort & {D : term & {E : term & H = tProd nb sc sd D E}}}}}.
Proof.
 intro agree. depelim agree; [do 5 eexists; reflexivity|discriminate|discriminate].
Qed.

(** Two types of one term are related by a [Chain] only, so the product
    read off the inferred type is found through the chain's collapse. *)
Lemma template_principal_product_exposure Γ f T na sa sb A B
 (inferred : Σ ⨾ Γ ⊢ f : T) (typed : Σ ⨾ Γ ⊢ f : tProd na sa sb A B) :
 {nb : aname & {sc : sort & {sd : sort & {D : term & {E : term &
 C.whred Σ Γ T (tProd nb sc sd D E) * (Σ ⨾ Γ ⊢ f : tProd nb sc sd D E)}}}}}.
Proof.
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 pose (query := template_query_of_typing wfΣ hNorm Γ T sx sortedX).
 pose proof (converted := template_query_conversion query).
 pose proof (normal := template_query_head_normal query).
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sp sortedP].
 pose proof (chain := PCUICConversionChain.chain_trans (typing_unique wfΣ Γ f _ _ typed inferred)
   (PCUICConversionChain.chain_cons (existT sx converted) (PCUICConversionChain.chain_nil _ _ _))).
 destruct (template_lagree_product_shape Γ na sa sb A B _
   (PCUICChainCollapse.chain_lagree wfΣ hNorm hInj sortedP (C.dn_whnf_prod Σ Γ na sa sb A B) normal chain))
   as [nb [sc [sd [D [E shape]]]]].
 exists nb, sc, sd, D, E. split.
 - rw -shape. exact (template_query_steps query).
 - rw -shape. eapply type_Conv; [exact inferred| |exact converted].
   exact (conv_typing wfΣ _  _ _ _ converted).2.
Qed.
End Exposure.

Section Sources.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ).

(** A reader model with no content: [template_model_reader] at this model
    gives only the traces from principal types to certified types. *)
Definition template_trace_model : template_reader_model (Σ := Σ).
Proof.
 unshelve econstructor.
 1-3: intros; exact True.
 all: intros; exact I.
Defined.

Lemma template_principal_trace Γ f n A s (cert : C.certified_derivation Σ (C.nj_neutral Γ f n A s))
 T (source : template_principal_source (Σ := Σ) Γ f T) :
 {W & {s0 & principal_exposure W A s0 s * C.whred Σ Γ T W}}.
Proof.
 destruct (template_model_reader wfΣ hNorm hInj template_trace_model _ cert T source)
   as [W [s0 [ex [trace _]]]].
 exact (W; (s0; (ex, trace))).
Qed.

(** One application node over a principally sourced function. *)
Lemma template_principal_app_source Γ na sa sb A B f a X
 (typed : Σ ⨾ Γ ⊢ tApp na sa sb A B f a : X)
 (head : {T : term & template_principal_source (Σ := Σ) Γ f T * (Σ ⨾ Γ ⊢ f : T)}) :
 {T : term & template_principal_source (Σ := Σ) Γ (tApp na sa sb A B f a) T *
   (Σ ⨾ Γ ⊢ tApp na sa sb A B f a : T)}.
Proof.
 destruct head as [T [source inferred]].
 destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
 destruct (template_principal_product_exposure wfΣ hNorm hInj Γ f T na sa sb A B inferred function)
   as [nb [sc [sd [D [E [exposed new_function]]]]]].
 exists (subst0 [a] E). split.
 - eapply principal_inferred_application; eassumption.
 - pose proof (product := type_Prod Σ Γ na A B sa sb domain codomain).
   destruct (PCUICChainCollapse.chain_product_collapse wfΣ hNorm hInj product
     (typing_unique wfΣ Γ f _ _ function new_function)) as [_ codomains].
   pose proof (applied := type_App Σ Γ f na A B sa sb a domain codomain function argument).
   exact (PCUICChainCollapse.chain_retype wfΣ (codomains a argument) applied).
Qed.

Lemma template_principal_spine_source Γ h args X
 (typed : Σ ⨾ Γ ⊢ mkApps h args : X)
 (head : forall Y, Σ ⨾ Γ ⊢ h : Y -> {T : term & template_principal_source (Σ := Σ) Γ h T * (Σ ⨾ Γ ⊢ h : T)}) :
 {T : term & template_principal_source (Σ := Σ) Γ (mkApps h args) T * (Σ ⨾ Γ ⊢ mkApps h args : T)}.
Proof.
 revert X typed. induction args as [|b args IH] using rev_ind; intros X typed.
 - exact (head X typed).
 - rw mkApps_app in typed |- *. destruct b as [na sa sb A B a]. cbn in typed |- *.
   destruct (inversion_App_parts typed) as [_ [_ [function _]]].
   exact (template_principal_app_source Γ na sa sb A B _ a X typed (IH _ function)).
Qed.

Definition template_principal_source_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j with
 | C.nj_neutral Γ t _ A _ => Σ ⨾ Γ ⊢ t : A ->
     {T : term & template_principal_source (Σ := Σ) Γ t T * (Σ ⨾ Γ ⊢ t : T)}
 | _ => unit
 end.

(** Every neutral is its own principal source. The induction follows the
    certificate, whose projection rule types the scrutinee at an inductive
    type exactly, so the principal type of the scrutinee reduces to it or,
    after a lowering (TO_REVIEW note 44), to its lift. *)
Theorem template_principal_source_exists j (cert : C.certified_derivation Σ j) :
 template_principal_source_statement j cert.
Proof.
 induction cert; cbn [template_principal_source_statement] in *; try exact tt.
 all: intro typed.
 - exists (lift0 (S i) decl.(decl_type)). split.
   + apply principal_declaration. now apply declared_head_rel.
   + exact typed.
 - exists decl.(cst_type)@[u]. split.
   + apply principal_declaration. now apply declared_head_const.
   + exact typed.
 - exists (B'{0 := a}). split; [|assumption].
   destruct (IHcert2 (C.normal_derivation_typing Σ _ cert2)) as [T [source _]].
   destruct (template_principal_trace Γ f nf _ S cert2 T source)
     as [W [s0 [[[-> _]|(?&?&?&eA&_)] trace]]]; [|discriminate eA].
   exact (principal_inferred_application Γ na sA sB A B f a T na' sA' sB' A' B' source trace).
 - destruct (IHcert4 (C.normal_derivation_typing Σ _ cert4)) as [T [source _]].
   eexists. split; [|eassumption].
   destruct (template_principal_trace Γ c nc _ src cert4 T source)
     as [W [s0 [ex trace]]].
   eapply principal_projection; [exact source|exact trace| |eassumption|eassumption].
   destruct ex as [[-> _]|(?&?&?&eA&->)]; [reflexivity|]. cbn. now rw eA.
 - eexists. split.
   + eapply principal_case. eassumption.
   + eassumption.
 - eexists. split.
   + eapply principal_case. exact (C.ic_declared d).
   + exact (C.ic_case_typing d).
 - eexists. split.
   + eapply principal_case. eassumption.
   + eassumption.
 - destruct (template_principal_spine_source Γ (tFix mfix idx) args A t) as [T rest];
     [|exact (T; rest)].
   intros Y fixtyped. exists decl.(dtype). split.
   + now apply principal_fix.
   + exact (template_source_head_typing wfΣ fixtyped (head_Fix Σ Γ mfix idx decl e)).
 - exact (IHcert (C.normal_derivation_typing Σ _ cert)).
 - exact (IHcert1 (C.normal_derivation_typing Σ _ cert1)).
Qed.

Corollary template_neutral_principal_source Γ t n A s
 (cert : C.deep_neutral Σ Γ t n A s) :
 {T : term & template_principal_source (Σ := Σ) Γ t T * (Σ ⨾ Γ ⊢ t : T)}.
Proof.
 exact (template_principal_source_exists _ cert (C.normal_derivation_typing Σ _ cert)).
Qed.
End Sources.
End TemplateConversionPrincipalSources.

(** * [TemplateConversionCertifiedReader] *)
Module TemplateConversionCertifiedReader.
Arguments existT {A P}.
(** Inference dependencies selected from retained neutral and spine
    certificates. The callers need no separate principal-source hypothesis. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionPrincipalReaderOrder TemplateConversionPrincipalSources PCUICCertifiedComparisonOrder PartialFixpoint.
Import Partial PFix.
Import ssreflect Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_certified_spine_source_statement
 {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (j : C.normalization_judgment) : Type :=
 match j with
 | C.nj_spine Γ h T args n R => template_principal_spine (Σ := Σ) Γ T args R
 | _ => unit
 end.

Lemma template_certified_spine_source {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 j (cert : C.certified_derivation Σ j) : template_certified_spine_source_statement (Σ := Σ) j.
Proof.
 induction cert; cbn [template_certified_spine_source_statement] in *; try exact tt.
 - constructor.
 - depelim cert4. econstructor; eassumption.
Qed.

End TemplateConversionCertifiedReader.

(** * [TemplateConversionContextOrder] *)
From MetaRocq.SafeChecker Require PCUICNormalizationCompleteness.
Module TemplateConversionContextOrder.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Keeping the runtime context's type certificates during binder descent.
    A domain moves from the parent's certificate into the context evidence;
    the total forest still strictly decreases. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping.
Import PCUICNormalCertificate.
Import PCUICCertifiedComparisonOrder TemplateConversionHeadRanks.TemplateConversionRank PCUICNormalizationCompleteness.
Import ssreflect Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.
Module C := TypingCertificates.

Section ContextOrder.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

(** Both the context prefix and the declaration type remain below the
    context certificate. A lookup can reuse the prefix for the next query. *)
Definition template_context_entry_with_prefix_statement j (parent : C.certified_derivation Σ j) : Type :=
  match j as j' return C.certified_derivation Σ j' -> Type with
  | C.nj_context Γ Ξ nΞ => fun parent => forall i decl,
      nth_error Ξ i = Some decl ->
      {nPrefix : normal_form &
      {prefix : C.deep_context Σ Γ (skipn (S i) Ξ) nPrefix &
      {nEntry : normal_form &
      {entry : C.deep_type Σ (Γ ,,, skipn (S i) Ξ) decl.(decl_type) nEntry decl.(decl_sort) &
       csize prefix + csize entry < csize parent}}}}
  | _ => fun _ => unit
  end parent.

Lemma template_context_entry_with_prefix j (parent : C.certified_derivation Σ j) :
  template_context_entry_with_prefix_statement j parent.
Proof.
  induction parent; cbn [template_context_entry_with_prefix_statement] in *; try exact tt.
  - intros i decl missing. destruct i; discriminate missing.
  - intros [|i] decl selected.
    + cbn in selected. injection selected as <-. eexists; exists parent1, nA, parent2.
      change (csize parent1 + csize parent2 < S (csize parent1 + csize parent2)). lia.
    + destruct (IHparent1 i decl selected) as (nPrefix & prefix & nEntry & entry & lower).
      exists nPrefix, prefix, nEntry, entry.
      change (csize prefix + csize entry < S (csize parent1 + csize parent2)). lia.
  - intros [|i] decl selected.
    + cbn in selected. injection selected as <-. eexists; exists parent1, nA, parent2.
      change (csize parent1 + csize parent2 < S (csize parent1 + csize parent2 + csize parent3)). lia.
    + destruct (IHparent1 i decl selected) as (nPrefix & prefix & nEntry & entry & lower).
      exists nPrefix, prefix, nEntry, entry.
      change (csize prefix + csize entry < S (csize parent1 + csize parent2 + csize parent3)). lia.
Qed.

Definition template_context_entry_statement j (parent : C.certified_derivation Σ j) : Type :=
 match j as j' return C.certified_derivation Σ j' -> Type with
 | C.nj_context Γ Ξ nΞ => fun parent => forall i decl,
     nth_error Ξ i = Some decl ->
     {n : normal_form &
       {entry : C.deep_type Σ (Γ ,,, skipn (S i) Ξ) decl.(decl_type) n decl.(decl_sort) &
         csize entry < csize parent}}
 | _ => fun _ => unit
 end parent.

(** A declaration's own type normalization is retained at its prefix,
    rather than obtained afresh after looking the declaration up. *)
Lemma template_context_entry j (parent : C.certified_derivation Σ j) :
 template_context_entry_statement j parent.
Proof.
  destruct j; cbn [template_context_entry_statement]; try exact tt.
  intros i decl selected.
  destruct (template_context_entry_with_prefix _ parent i decl selected)
    as (nPrefix & prefix & nEntry & entry & smaller).
  exists nEntry, entry. lia.
Qed.

End ContextOrder.
End TemplateConversionContextOrder.

(** * [TemplateConversionOriginPrefixes] *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificateRename.
From MetaRocq.Template Require AstUtils.
From MetaRocq.SafeChecker Require TemplateConversionAgreements.
Module TemplateConversionOriginPrefixes.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** A direct call may still carry reductions already performed by the
    annotated checker. Prefixes are proof evidence, not runtime annotations. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalCertificateRename PCUICNormalInjectivity PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionAgreements.TemplateConversionPositive TemplateConversionComparisonRanks.TemplateConversionComparisonProgress TemplateConversionOrigins.TemplateConversionOriginProgress TemplateConversionHeadRanks.TemplateConversionHeadOrder TemplateCheckCompleteness PCUICSafeConversionComplete PCUICConversionCongruence.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_eta_source na sa sb A B f :=
  tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0).

Section Eta.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

Context (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_universes Σ).

End Eta.
End TemplateConversionOriginPrefixes.

(** * [TemplateConversionPrincipalEta] *)
From MetaRocq.PCUIC Require PCUICCases PCUICRenameDef PCUICSigmaCalculus PCUICLiftSubst PCUICClosed PCUICOnFreeVars PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICRenameConv PCUICNormalRenaming.
Module TemplateConversionPrincipalEta.

End TemplateConversionPrincipalEta.

(** * [TemplateConversionPrincipalOrder] *)
Module TemplateConversionPrincipalOrder.
Arguments existT {A P}.
(** One certificate-forest order for comparison, head evaluation, principal
    inference and spine consumption. Reader steps are discharged by selecting
    retained traces, rather than restarting at a normal-form-size rank. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping.
Import PCUICNormalCertificate PCUICNormalInjectivity.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionPrincipalReaderOrder TemplateConversionPrincipalEta TemplateConversionCertifiedReader TemplateConversionOrigins.TemplateConversionTwoContextsOrder TemplateConversionComparisonRanks.TemplateConversionApplicationProgress TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionOriginPrefixes PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder PartialFixpoint.
Import Partial PFix.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Order.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.

Inductive template_principal_obligation :=
| principal_core (request : template_partial_obligation (Σ := Σ))
| principal_read (Γ : context) (f : term)
| principal_apply (Γ : context) (T : term) (args : list app_annot).

Definition template_principal_represents (request : template_principal_obligation)
 (evidence : template_partial_evidence (Σ := Σ)) : Prop :=
 match request with
 | principal_core q => template_partial_represents q evidence
 | principal_read Γ f => exists n A s (cert : C.deep_neutral Σ Γ f n A s),
     evidence = ([pack_comparison_certificate cert], 0)
 | principal_apply Γ T args => exists h n A (cert : C.deep_spine Σ Γ h T args n A),
     evidence = ([pack_comparison_certificate cert], 0)
 end.

End Order.
End TemplateConversionPrincipalOrder.

(** * [TemplateConversionPartialTransport] *)
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
From MetaRocq.PCUIC Require PCUICIrrelevantFields PCUICWeakeningTyp PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require PCUICChainCollapse PCUICNormalSyntax.
Module TemplateConversionPartialTransport.
Arguments existT {A P}.
(** Retained head certificates preserve their size under renaming.
    Primitive reduction traces also replay directly in the partial checker.
    Declaration queries move from their prefix to the runtime context. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICRenameDef PCUICSigmaCalculus PCUICLiftSubst PCUICCases PCUICClosed PCUICClosedTyp.
Import PCUICNormalCertificate PCUICNormalRenaming PCUICNormalCertificateRename PCUICRenameConv.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialGraph TemplateConversionPartialProofs.TemplateConversionPartialReduction TemplateConversionPartialProofs.TemplateConversionPartialSimulation TemplateConversionPartialProofs.TemplateConversionPartialInference TemplateConversionPartialProofs.TemplateConversionPartialPrefixes TemplateConversionHeadRanks.TemplateConversionRank TemplateSyntaxEquality TemplateConversionComparisonRanks.TemplateConversionCertificateRenameSize PartialFixpoint.
Import TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module C := TypingCertificates.

Section Lookup.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

Lemma template_declaration_prefix_renaming Γ (wfΓ : wf_local Σ Γ) i decl
 (selected : nth_error Γ i = Some decl) :
 nren (Σ := Σ) (skipn (S i) Γ) Γ (lift_renaming (S i) 0).
Proof.
 assert (inside : S i <= #|Γ|).
 { apply nth_error_Some_length in selected. lia. }
 assert (extended : wf_local Σ (skipn (S i) Γ ,,, firstn (S i) Γ)).
 { now rw /app_context firstn_skipn. }
 pose proof (weakened := nren_weaken extended).
 assert (length : #|firstn (S i) Γ| = S i).
 { rw length_firstn. now apply Nat.min_l. }
 rw /app_context firstn_skipn length in weakened. exact weakened.
Qed.

End Lookup.

Section DeclarationHead.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} {wfΣ : wf Σ}.
Import TypingCertificates PCUICCertifiedComparisonOrder TemplateConversionContextOrder.
Import Equations PCUICNormalSyntax.
Local Open Scope nat_scope.

Local Definition retained_head_task_rename Γ Δ f
    (move : nren (Σ := Σ) Γ Δ f) t
    (head : template_head_task (Σ := Σ) Γ t) :
  template_head_task (Σ := Σ) Δ (rename f t) :=
  {| head_task_end := rename f (head_task_end head);
     head_task_red := certified_derivation_rename (head_task_red head) Δ f move;
     head_task_stop := certified_derivation_rename (head_task_stop head) Δ f move |}.

Local Lemma retained_head_task_rename_size Γ Δ f move t head :
  template_head_task_size (retained_head_task_rename Γ Δ f move t head) =
  template_head_task_size head.
Proof.
  unfold retained_head_task_rename, template_head_task_size.
  cbn [head_task_red head_task_stop].
  pose proof (red := certified_derivation_rename_size (wfΣ := wfΣ) _ (head_task_red head) Δ f move).
  pose proof (stop := certified_derivation_rename_size (wfΣ := wfΣ) _ (head_task_stop head) Δ f move).
  exact (f_equal2 Nat.add red stop).
Qed.

(** Weakening past added declarations preserves the size of the head task.
    The old prefix is available for further carrier lookups. *)
Lemma template_retained_outer_declaration_heads
  (Γ fields : context) nΓ (certificate : deep_context Σ nil Γ nΓ)
  (formed : wf_local Σ (fields ++ Γ))
  i decl (selected : List.nth_error Γ i = Some decl) :
  let index := List.length fields + i in
  {nPrefix : normal_form &
   {context_prefix : deep_context Σ nil (List.skipn (S i) Γ) nPrefix &
    {prefix_head : template_head_task (Σ := Σ) (List.skipn (S i) Γ) decl.(decl_type) &
     {head : template_head_task (Σ := Σ) (fields ++ Γ) (lift0 (S index) decl.(decl_type)) &
      head_task_end head = lift0 (S index) (head_task_end prefix_head) /\
      template_head_task_size head = template_head_task_size prefix_head /\
      certified_derivation_size _ context_prefix + template_head_task_size head <
        certified_derivation_size _ certificate}}}}.
Proof.
  intros index.
  assert (outside : List.length fields <= index).
  { unfold index. apply Nat.le_add_r. }
  assert (found : List.nth_error (fields ++ Γ) index = Some decl).
  { rewrite (List.nth_error_app2 fields Γ outside).
    replace (index - List.length fields) with i; [exact selected|unfold index; lia]. }
  assert (prefix : List.skipn (S index) (fields ++ Γ) = List.skipn (S i) Γ).
  { rewrite List.skipn_app.
    assert (skipped : List.skipn (S index) fields = nil) by (apply List.skipn_all2; lia).
    rewrite skipped. cbn.
    replace (S index - List.length fields) with (S i); [reflexivity|unfold index; lia]. }
  destruct (template_context_entry_with_prefix _ certificate i decl selected)
    as (nPrefix & context_prefix & nEntry & entry & smaller).
  exists nPrefix, context_prefix.
  assert (move : nren (Σ := Σ) (List.skipn (S i) Γ) (fields ++ Γ)
    (lift_renaming (S index) 0)).
  { rw -prefix.
    exact (template_declaration_prefix_renaming (fields ++ Γ) formed index decl found). }
  revert entry smaller. rw BasicAst.app_context_nil_l.
  intros entry smaller.
  destruct (template_retained_type_head _ entry) as [prefix_head head_smaller].
  exists prefix_head.
  pose (renamed := retained_head_task_rename _ _ _ move _ prefix_head).
  pose proof (same := retained_head_task_rename_size _ _ _ move _ prefix_head).
  change (template_head_task_size renamed = template_head_task_size prefix_head) in same.
  assert (endpoint : head_task_end renamed = lift0 (S index) (head_task_end prefix_head)).
  { unfold renamed, retained_head_task_rename. cbn [head_task_end].
    rw -(lift_rename (S index) 0 (head_task_end prefix_head)). reflexivity. }
  assert (bound : certified_derivation_size _ context_prefix + template_head_task_size renamed <
    certified_derivation_size _ certificate).
  { rw same. lia. }
  clearbody renamed. clear move entry head_smaller smaller.
  revert renamed same endpoint bound. rw -(lift_rename (S index) 0 (decl_type decl)).
  intros head same endpoint bound. exists head.
  exact (conj endpoint (conj same bound)).
Qed.

Lemma template_retained_outer_declaration_head
  (Γ fields : context) nΓ (certificate : deep_context Σ nil Γ nΓ)
  (formed : wf_local Σ (fields ++ Γ))
  i decl (selected : List.nth_error Γ i = Some decl) :
  let index := List.length fields + i in
  {nPrefix : normal_form &
   {context_prefix : deep_context Σ nil (List.skipn (S i) Γ) nPrefix &
    {head : template_head_task (Σ := Σ) (fields ++ Γ) (lift0 (S index) decl.(decl_type)) &
     certified_derivation_size _ context_prefix + template_head_task_size head <
       certified_derivation_size _ certificate}}}.
Proof.
  destruct (template_retained_outer_declaration_heads Γ fields nΓ certificate formed i decl selected)
    as (nPrefix & prefix & prefix_head & head & endpoint & same & smaller).
  exists nPrefix, prefix, head. exact smaller.
Qed.

Lemma template_retained_declaration_head
  Γ nΓ (certificate : deep_context Σ nil Γ nΓ) (formed : wf_local Σ Γ)
  i decl (selected : List.nth_error Γ i = Some decl) :
  {head : template_head_task (Σ := Σ) Γ (lift0 (S i) decl.(decl_type)) &
    template_head_task_size head < certified_derivation_size _ certificate}.
Proof.
  destruct (template_retained_outer_declaration_head Γ nil nΓ certificate formed i decl selected)
    as (normal & prefix & head & smaller).
  exists head.
  change (certified_derivation_size _ prefix + template_head_task_size head <
    certified_derivation_size _ certificate) in smaller.
  exact (Nat.le_lt_trans _ _ _ (Nat.le_add_l _ _) smaller).
Qed.

(** The extra assumptions created by a singleton guard are proofs. A
    relevant stopped relative therefore comes from the original context.
    Retain its declaration prefix for further descent. *)
Lemma template_proof_fields_relative_lookup
    (Γ fields : context) i A s
    (typed : typing Σ (fields ++ Γ) (tRel i) A)
    (sorted : typing Σ (fields ++ Γ) A (tSort s))
    (relevant : s <> sSProp)
    (stopped : whne Σ (fields ++ Γ) (tRel i))
    (hNorm : DeepNormalizationIn Σ) (hInj : PCUICNormalInjectivity.DeepTypeCtorInjStatement Σ) :
  PCUICIrrelevantFields.assumptions_prop fields ->
  {decl : context_decl & {index : nat &
    List.nth_error Γ index = Some decl /\ List.length fields + index = i}}.
Proof.
  intro proofs.
  pose proof (formed := typing_wf_local typed).
  assert (body : option_map decl_body (List.nth_error (fields ++ Γ) i) = Some None).
  { depelim stopped; try head_absurd; assumption. }
  destruct (List.nth_error (fields ++ Γ) i) as [decl|] eqn:found;
    cbn in body; try discriminate.
  injection body as body.
  pose proof (principal := type_Rel Σ (fields ++ Γ) i decl formed found).
  pose proof (principal_sorted := unlift_TypUniv
    (PCUICWeakeningTyp.All_local_env_nth_error_weaken wfΣ formed found)).
  assert (decl_relevant : decl.(decl_sort) <> sSProp).
  { intro irrelevant.
    pose proof (same := PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj
      (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ principal typed)
      principal_sorted sorted).
    rw irrelevant in same. destruct s; [contradiction|discriminate|discriminate]. }
  assert (outside : List.length fields <= i).
  { destruct (Nat.lt_ge_cases i (List.length fields)) as [inside|outside]; [|exact outside].
    exfalso. apply decl_relevant.
    pose proof (selected := List.nth_error_app1 fields Γ inside).
    rw found in selected.
    exact (proj1 (List.Forall_forall _ _) proofs decl
      (List.nth_error_In fields i (eq_sym selected)) body). }
  pose proof (outer := List.nth_error_app2 fields Γ outside).
  rw found in outer.
  pose (index := i - List.length fields).
  assert (shifted : List.length fields + index = i) by (unfold index; lia).
  exists decl, index. exact (conj (eq_sym outer) shifted).
Qed.

Lemma template_retained_proof_fields_relative_head
    (Γ fields : context) nΓ (certificate : deep_context Σ nil Γ nΓ) i A s
    (typed : typing Σ (fields ++ Γ) (tRel i) A)
    (sorted : typing Σ (fields ++ Γ) A (tSort s))
    (relevant : s <> sSProp)
    (stopped : whne Σ (fields ++ Γ) (tRel i))
    (hNorm : DeepNormalizationIn Σ) (hInj : PCUICNormalInjectivity.DeepTypeCtorInjStatement Σ) :
  PCUICIrrelevantFields.assumptions_prop fields ->
  {decl : context_decl &
   {index : nat &
   {nPrefix : normal_form &
   {prefix : deep_context Σ nil (List.skipn (S index) Γ) nPrefix &
   {head : template_head_task (Σ := Σ) (fields ++ Γ) (lift0 (S i) decl.(decl_type)) &
    (List.nth_error (fields ++ Γ) i = Some decl) /\
    (List.nth_error Γ index = Some decl) /\
    (certified_derivation_size _ prefix + template_head_task_size head <
      certified_derivation_size _ certificate)}}}}}.
Proof.
  intro proofs.
  destruct (template_proof_fields_relative_lookup Γ fields i A s
    typed sorted relevant stopped hNorm hInj proofs) as (decl & index & selected & <-).
  pose proof (formed := typing_wf_local typed).
  assert (outside : List.length fields <= List.length fields + index) by lia.
  assert (found : List.nth_error (fields ++ Γ) (List.length fields + index) = Some decl).
  { rw (List.nth_error_app2 fields Γ outside).
    now replace (List.length fields + index - List.length fields) with index by lia. }
  destruct (template_retained_outer_declaration_head Γ fields nΓ certificate
    formed index decl selected) as (nPrefix & prefix & head & smaller).
  exists decl, index, nPrefix, prefix, head.
  exact (conj found (conj selected smaller)).
Qed.

End DeclarationHead.
End TemplateConversionPartialTransport.

(** * [TemplateConversionContextualJoint] *)
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
Module TemplateConversionContextualJoint.
Arguments existT {A P}.
(** Joint comparison induction carrying normalization evidence for contexts.
    The context is a proof resource: head queries can keep it unchanged, and
    binder descent can move a retained domain into its extended certificate.
    No context evidence is constructed or inspected by the executable checker. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICSize PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICRenameDef PCUICSigmaCalculus.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalRenaming.
Import PCUICContextConversionTyp.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress TemplateConversionPrincipalOrder TemplateConversionPartialProofs.TemplateConversionPartialTypes TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionContextOrder TemplateConversionCertifiedReader TemplateConversionPartialTransport TemplateConversionPartialProofs.TemplateConversionPartialGraph TemplateConversionFoundations.TemplateConversionContexts TemplateConversionOrigins.TemplateConversionOriginProgress TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionComparison PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder PartialFixpoint.
Import TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section TypeOrigins.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Definition template_contextual_types Γ Δ A B s r
 (left : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) (right : ∥ Σ ⨾ Δ ⊢ B : tSort r ∥)
 (contexts : ∥ PCUICSafeConversionElChains.ctx_moves (Σ := Σ) Γ Δ ∥) : template_type_origin (Σ := Σ) :=
 {| types_left := template_type_self wfΣ Γ A s left;
    types_right := template_type_self wfΣ Δ B r right;
    types_left_sort := s; types_right_sort := r;
    types_left_kind := eq_refl; types_right_kind := eq_refl;
    types_left_shape := eq_refl; types_right_shape := eq_refl;
    types_contexts := contexts |}.

Lemma template_contextual_types_represents Γ Δ A B n m s r
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Δ B m r) contexts :
 template_principal_represents (principal_core (partial_comparison
   (simulation_types (template_contextual_types Γ Δ A B s r
     (sq (C.deep_type_has_type Σ _ _ _ _ left))
     (sq (C.deep_type_has_type Σ _ _ _ _ right)) contexts))))
   ([pack_comparison_certificate left; pack_comparison_certificate right], 0).
Proof.
 split; [|reflexivity].
 exists (pack_comparison_certificate left), (pack_comparison_certificate right).
 split; [reflexivity|]. split.
 - right. exists s. split; [reflexivity|]. exists n, left. reflexivity.
 - right. exists r. split; [reflexivity|]. exists m, right. reflexivity.
Qed.
End TypeOrigins.

End TemplateConversionContextualJoint.

Export TemplateConversionPrincipalReaderOrder TemplateConversionPrincipalSources TemplateConversionCertifiedReader TemplateConversionContextOrder TemplateConversionOriginPrefixes TemplateConversionPrincipalEta TemplateConversionPrincipalOrder TemplateConversionPartialTransport TemplateConversionContextualJoint.
