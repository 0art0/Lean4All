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
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder TemplateConversionHeadRanks TemplateConversionComparisonRanks TemplateConversionPartial TemplateConversionPartialProofs PartialFixpointGraph TemplateConversionOrigins.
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
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionComparisonRanks.TemplateConversionApplicationProgress TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialInference TemplateConversionPartialProofs.TemplateConversionPartialReader TemplateConversionPartialProofs.TemplateConversionPartialReaderProgress TemplateConversionPartialProofs.TemplateConversionPartialOrder PartialFixpointGraph TemplateConversionOrigins.TemplateConversionTwoContextsOrder TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness.
Import Partial PFix.
Import ssreflect Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Sources.
Context {cf : checker_flags} {Σ : global_env_ext}.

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
| principal_projection p u pars s c T v args md id cd pd :
    template_principal_source Γ c T ->
    C.whred Σ Γ T (tInd p.(proj_ind) v args) ->
    declared_projection Σ p md id cd pd ->
    #|args| = md.(ind_npars) ->
    template_principal_source Γ (tProj p u pars s c)
      (subst0 (c :: List.rev args) pd.(proj_type)@[v])
| principal_case ci p c brs md id :
    declared_inductive Σ ci.(ci_ind) md id ->
    template_principal_source Γ (tCase ci p c brs)
      (C.case_result_type ci md id p p.(pindices) c)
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
 (recursive : C.isFixApp h = true) :
 {T : term & template_principal_source Γ h T * template_principal_spine Γ T args R}.
Proof.
 induction args as [|a args ih] in h, R, source, recursive |- *.
 - exists R. split; [exact source|constructor].
 - assert (recursive_app : C.isFixApp (mkApp a h) = true).
   { unfold C.isFixApp. rw head_tapp. exact recursive. }
   destruct (ih (mkApp a h) R source recursive_app) as [T [head rest]].
   destruct a as [na sa sb A B a]. cbn [mkApp] in head.
   depelim head.
   + match goal with d : template_declared_head_type _ _ _ |- _ => depelim d end.
   + eexists. split; [exact head|]. econstructor; eassumption.
   + eexists. split; [exact head|]. econstructor; eassumption.
Qed.

End Sources.

Section Model.
Context {cf : checker_flags} {Σ : global_env_ext}.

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
   reader_infer Γ c X -> reader_head Γ X (tInd p.(proj_ind) v args) ->
   reader_infer Γ (tProj p u pars s c) (subst0 (c :: List.rev args) pd.(proj_type)@[v]);
 reader_case : forall Γ ci p c brs md id T,
   declared_inductive Σ ci.(ci_ind) md id -> typing Σ Γ (tCase ci p c brs) T ->
   reader_infer Γ (tCase ci p c brs) (C.case_result_type ci md id p p.(pindices) c);
 reader_fix : forall Γ ds idx decl, nth_error ds idx = Some decl ->
   reader_infer Γ (tFix ds idx) decl.(dtype);
 reader_mkApps : forall Γ h T args R,
   reader_infer Γ h T -> reader_spine Γ T args R -> reader_infer Γ (mkApps h args) R
}.
End Model.

Section Reader.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 (model : template_reader_model (Σ := Σ)).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_model_spine_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_spine Γ h T args _ A => fun cert => forall R,
     template_principal_spine (Σ := Σ) Γ T args R ->
     (R = A) *
     (forall budget, csize cert <= budget ->
       (forall Δ U (query : template_head_task (Σ := Σ) Δ U),
         template_head_task_size query < budget -> forall u, typing Σ Δ U (tSort u) ->
         reader_head model Δ U query.(head_task_end)) ->
       reader_spine model Γ T args R)
 | _ => fun _ => unit
 end cert.

Lemma template_model_spine_reader j (cert : C.certified_derivation Σ j) :
 template_model_spine_statement j cert.
Proof.
 induction cert; cbn [template_model_spine_statement] in *; try exact tt.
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
   pose proof (exposed := earlier Γ T query lower _ (C.deep_type_has_type Σ _ _ _ _ cert8)).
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

Definition template_model_reader_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_neutral Γ f _ A s => fun cert => forall T,
     template_principal_source (Σ := Σ) Γ f T ->
     {trace : C.whred Σ Γ T A &
       (typing Σ Γ T (tSort s) * (csize trace < csize cert)) *
       (forall budget : nat, csize cert <= budget ->
        (forall Δ U (query : template_head_task (Σ := Σ) Δ U),
          template_head_task_size query < budget ->
          forall u, typing Σ Δ U (tSort u) ->
          reader_head model Δ U query.(head_task_end)) ->
        reader_infer model Γ f T)}
 | _ => fun _ => unit
 end cert.

(** The projection and application queries below select strictly smaller
    evidence in the existing shared order. No normal-form-size reset occurs. *)
Theorem template_model_reader j (cert : C.certified_derivation Σ j) :
 template_model_reader_statement j cert.
Proof.
 induction cert; cbn [template_model_reader_statement] in *; try exact tt.
 all: intros T source.
 - depelim source. depelim t0. rw e in e1. injection e1 as <-.
   exists (C.dn_red_refl Σ Γ _). split; [split; [exact t|]|].
   + change (1 < Datatypes.S (csize cert)). pose proof (certified_derivation_size_positive _ cert). lia.
   + intros budget bounded earlier. exact (reader_declared model Γ _ _ (declared_head_rel Γ i decl e)).
 - depelim source.
   pose proof (same := template_declared_head_type_unique wfΣ Γ _ _ _ t1
     (declared_head_const Γ c u decl d)). subst T.
   exists (C.dn_red_refl Σ Γ _). split; [split; [exact t0|]|].
   + change (1 < Datatypes.S (csize cert)). pose proof (certified_derivation_size_positive _ cert). lia.
   + intros budget bounded earlier. exact (reader_declared model Γ _ _ (declared_head_const Γ c u decl d)).
 - depelim source.
   + depelim t1.
   + destruct (IHcert2 _ source) as [trace [[sorted smaller] read]].
     pose proof (same := whnf_reduct_unique wfΣ hNorm hInj trace
       (C.dn_whnf_prod Σ Γ na' sA' sB' A' B') w
       (C.dn_whnf_prod Σ Γ na sA sB A B)).
     injection same as names domsort codsort domains codomains. subst na' sA' sB' A' B'.
     exists (C.dn_red_refl Σ Γ _). split; [split; [exact t0|]|].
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
       pose proof (exposed := earlier Γ T0 query lower _ sorted).
       exact (reader_app model Γ na sA sB A B f a T0 na sA sB A B read_f exposed).
   + destruct (IHcert2 _ source) as [trace [[sorted smaller] read]].
     pose proof (same := whnf_reduct_unique wfΣ hNorm hInj trace
       (C.dn_whnf_prod Σ Γ na' sA' sB' A' B') w
       (C.dn_whnf_prod Σ Γ nb sc sd D E)).
     injection same as names domsort codsort domains codomains. subst nb sc sd D E.
     exists (C.dn_red_refl Σ Γ _). split; [split; [exact t0|]|].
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
       pose proof (exposed := earlier Γ T0 query lower _ sorted).
       exact (reader_app model Γ na sA sB A B f a T0 na' sA' sB' A' B' read_f exposed).
 - depelim source.
   + match goal with d : template_declared_head_type _ _ _ |- _ => depelim d end.
   + destruct (annotated_projection_unique (wfΣ := wfΣ) d d0) as [-> [-> [-> ->]]].
     destruct (IHcert4 _ source) as [trace [[sorted smaller] read]].
     pose proof (same := whnf_reduct_unique wfΣ hNorm hInj trace
       (C.dn_whnf_ind Σ Γ p.(proj_ind) u' args) w (C.dn_whnf_ind Σ Γ p.(proj_ind) v args0)).
     injection same as insts parameters. subst v args0.
     exists (C.dn_red_refl Σ Γ _). split; [split|].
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
       pose (query := ({| head_task_end := tInd p.(proj_ind) u' args; head_task_red := trace;
         head_task_stop := C.dn_whnf_ind Σ Γ p.(proj_ind) u' args |} : template_head_task (Σ := Σ) Γ T0)).
       assert (lower : template_head_task_size query < budget).
       { change (csize trace + 1 < budget). lia. }
       pose proof (exposed := earlier Γ T0 query lower _ sorted).
       exact (reader_projection model _ _ _ _ _ _ _ _ _ _ _ _ _
         d e1 read_c exposed).
 - depelim source.
   + match goal with d : template_declared_head_type _ _ _ |- _ => depelim d end.
   + pose proof (same := declared_inductive_inj
       (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
       (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d0)).
     destruct same as [-> ->].
     exists (C.dn_red_refl Σ Γ _). split; [split|].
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
     exists (C.dn_red_refl Σ Γ _). split; [split|].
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
     exists (C.dn_red_refl Σ Γ _). split; [split|].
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
     destruct (template_model_spine_reader _ cert3 _ spine) as [same run]. subst T.
     exists (C.dn_red_refl Σ Γ _). split; [split; [exact t0|]|].
     * change (1 < Datatypes.S (csize cert1 + csize cert2 + csize cert3)).
       pose proof (certified_derivation_size_positive _ cert1). lia.
     * intros budget bounded earlier.
       eapply reader_mkApps with (T := decl.(dtype)).
       -- exact (reader_fix model Γ mfix idx decl e).
       -- apply (run budget); [|exact earlier].
          eapply Nat.le_trans; [|exact bounded].
          change (csize cert3 <= Datatypes.S (csize cert1 + csize cert2 + csize cert3)). lia.
 - destruct (IHcert1 _ source) as [prefix [[sorted smaller] read]].
   unfold C.deep_red_type in cert2. depelim cert2.
   destruct (template_compose_red_size _ prefix _ cert2_1) as [combined size].
   exists combined. split; [split; [exact sorted|]|].
   + change (csize combined < Datatypes.S (csize cert1 + Datatypes.S (csize cert2_1 + csize cert2_2))). lia.
   + intros budget bounded earlier. apply (read budget); [|exact earlier].
     eapply Nat.le_trans; [|exact bounded].
     change (csize cert1 <= Datatypes.S (csize cert1 + Datatypes.S (csize cert2_1 + csize cert2_2))). lia.
Qed.

End Reader.

Section Reader.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Local Abbreviation csize c := (certified_derivation_size _ c).
Let body := TemplatePartial.step declarations universes.

Lemma template_principal_case_reader Γ ci p c brs md id T
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (typed : typing Σ Γ (tCase ci p c brs) T) :
 graph body (request_infer (trans_local Γ) (trans (tCase ci p c brs)))
   (Some (trans (C.case_result_type ci md id p p.(pindices) c))).
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md' [id' [declared' [returned [scrutinee [side branches]]]]]]].
 pose proof (same := declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared')).
 destruct same as [-> ->].
 destruct (template_declared_inductive wfΣ translated declared')
   as [rawmd [rawid [[block body'] lookup]]].
 apply (template_partial_immediate_inference declarations universes (trans_local Γ)
   (trans (tCase ci p c brs)) _ 1).
 - eexists. reflexivity.
 - rw template_infer_next /template_infer_step /= lookup.
   exact (template_case_motive_application wfΣ declared' scrutinee side block body').
Qed.

Definition template_partial_reader_model : template_reader_model (Σ := Σ).
Proof.
 refine {| reader_head := fun Γ t h => graph body
     (request_whnf (trans_local Γ) (trans t)) (Some (trans h));
   reader_infer := fun Γ f T => graph body
     (request_infer (trans_local Γ) (trans f)) (Some (trans T));
   reader_spine := fun Γ T args R => orec_returns body
     (TemplatePartial.p_apply_type TemplatePartial.call_whnf (trans_local Γ) (trans T)
       (map (fun a => trans a.(aa_arg)) args)) (Some (trans R)) |}.
 - intros Γ f T declared.
   exact (template_partial_declared_head_reader wfΣ translated universes Γ f T declared).
 - intros Γ T. constructor.
 - intros Γ T nb sc sd D E a args R exposed rest.
   apply template_partial_apply_type_cons with (na := nb) (dom := trans D) (cod := trans E).
   + exact exposed.
   + rw -(trans_subst E [a.(aa_arg)] 0). exact rest.
 - intros Γ na sa sb A B f a T nb sc sd D E inferred exposed.
   cbn [trans]. rw trans_subst.
   eapply template_partial_infer_mkApp; eassumption.
 - intros. eapply template_partial_infer_projection; eassumption.
 - intros. eapply template_principal_case_reader; eassumption.
 - intros Γ ds idx decl selected.
   apply (template_partial_immediate_inference declarations universes (trans_local Γ)
     (trans (tFix ds idx)) _ 1 I).
   exact (template_infer_trans_fix declarations universes 0 Γ ds idx decl selected).
 - intros Γ h T args R inferred applied.
   rw trans_mkApps. eapply template_partial_infer_mkApps; eassumption.
Defined.

Definition template_principal_spine_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_spine Γ h T args _ A => fun cert => forall R,
     template_principal_spine (Σ := Σ) Γ T args R ->
     (R = A) *
     (forall budget, csize cert <= budget ->
       (forall Δ U (query : template_head_task (Σ := Σ) Δ U),
         template_head_task_size query < budget -> forall u, typing Σ Δ U (tSort u) ->
         graph body (request_whnf (trans_local Δ) (trans U)) (Some (trans query.(head_task_end)))) ->
       orec_returns body (TemplatePartial.p_apply_type TemplatePartial.call_whnf
         (trans_local Γ) (trans T) (map (fun a => trans a.(aa_arg)) args)) (Some (trans R)))
 | _ => fun _ => unit
 end cert.

Lemma template_principal_spine_reader j (cert : C.certified_derivation Σ j) :
 template_principal_spine_statement j cert.
Proof.
 induction cert; cbn [template_principal_spine_statement] in *; try exact tt.
 - intros R source. depelim source. split; [reflexivity|]. intros budget bounded earlier. constructor.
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
   pose proof (exposed := earlier Γ T query lower _ (C.deep_type_has_type Σ _ _ _ _ cert8)).
   pose proof (same := whnf_reduct_unique wfΣ hNorm hInj query.(head_task_red) query.(head_task_stop)
     w (C.dn_whnf_prod Σ Γ nb sc sd D E)).
   rw same in exposed.
   apply template_partial_apply_type_cons with (na := nb) (dom := trans D) (cod := trans E).
   + exact exposed.
   + rw -(trans_subst E [a.(aa_arg)] 0). apply (rest budget); [|exact earlier].
     eapply Nat.le_trans; [|exact bounded].
     change (csize cert7 <= Datatypes.S
       (csize cert1 + csize cert2 + csize cert3 + csize cert4 + csize cert5 + csize cert6
        + csize cert7 + csize cert8)). lia.
Qed.

Definition template_principal_reader_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_neutral Γ f _ A s => fun cert => forall T,
     template_principal_source (Σ := Σ) Γ f T ->
     {trace : C.whred Σ Γ T A &
       (typing Σ Γ T (tSort s) * (csize trace < csize cert)) *
       (forall budget : nat, csize cert <= budget ->
        (forall Δ U (query : template_head_task (Σ := Σ) Δ U),
          template_head_task_size query < budget ->
          forall u, typing Σ Δ U (tSort u) ->
          graph body (request_whnf (trans_local Δ) (trans U)) (Some (trans query.(head_task_end)))) ->
        graph body (request_infer (trans_local Γ) (trans f)) (Some (trans T)))}
 | _ => fun _ => unit
 end cert.

(** The projection and application queries below select strictly smaller
    evidence in the existing shared order. No normal-form-size reset occurs. *)
Theorem template_principal_reader j (cert : C.certified_derivation Σ j) :
 template_principal_reader_statement j cert.
Proof. exact (template_model_reader wfΣ hNorm hInj template_partial_reader_model j cert). Qed.

(** A recursive head's declaration is read once; its entire remaining spine
    uses retained queries in the same order. This includes cofixpoint spines. *)
Corollary template_principal_spine_shared Γ h T args n A R
 (cert : C.deep_spine Σ Γ h T args n A)
 (source : template_principal_spine (Σ := Σ) Γ T args R)
 (inferred : graph body (request_infer (trans_local Γ) (trans h)) (Some (trans T)))
 (evidence : template_partial_evidence (Σ := Σ))
 (bounded : csize cert <= comparison_forest_size evidence.1)
 (earlier : forall Δ U (query : template_head_task (Σ := Σ) Δ U),
   template_partial_evidence_lt
     (template_task_forest (task_head Δ U query), template_task_syntax (task_head Δ U query)) evidence ->
   forall u, typing Σ Δ U (tSort u) ->
   graph body (request_whnf (trans_local Δ) (trans U)) (Some (trans query.(head_task_end)))) :
 graph body (request_infer (trans_local Γ) (trans (mkApps h args))) (Some (trans R)).
Proof.
 destruct (template_principal_spine_reader _ cert _ source) as [same run].
 rw trans_mkApps. eapply template_partial_infer_mkApps; [exact inferred|].
 apply (run _ bounded). intros Δ U query lower.
 apply earlier. left. cbn [fst]. rw template_task_forest_size. exact lower.
Qed.

Corollary template_principal_source_trace Γ f T
 (source : template_principal_source (Σ := Σ) Γ f T) :
 template_principal_reader_trace (Σ := Σ) Γ f T.
Proof.
 intros n A s cert.
 destruct (template_principal_reader _ cert _ source) as [trace [[sorted lower] read]].
 exists trace. exact lower.
Qed.

(** The recursive hypothesis is exactly the head-evaluation part of
    [template_partial_simulation_induction]. The same evidence order also
    contains the reducing and stuck singleton guards in
    [TemplateConversionPartialOrder]. *)
Corollary template_principal_reader_shared Γ f n A s T
 (cert : C.deep_neutral Σ Γ f n A s)
 (source : template_principal_source (Σ := Σ) Γ f T)
 (evidence : template_partial_evidence (Σ := Σ))
 (bounded : csize cert <= comparison_forest_size evidence.1)
 (earlier : forall Δ U (query : template_head_task (Σ := Σ) Δ U),
   template_partial_evidence_lt
     (template_task_forest (task_head Δ U query), template_task_syntax (task_head Δ U query)) evidence ->
   forall u, typing Σ Δ U (tSort u) ->
   graph body (request_whnf (trans_local Δ) (trans U)) (Some (trans query.(head_task_end)))) :
 graph body (request_infer (trans_local Γ) (trans f)) (Some (trans T)).
Proof.
 destruct (template_principal_reader _ cert _ source) as [trace [[sorted smaller] read]].
 apply (read _ bounded). intros Δ U query lower.
 apply earlier. left. cbn [fst]. rw template_task_forest_size. exact lower.
Qed.

Corollary template_principal_argument_lower (parent : view_problem (Σ := Σ))
 na sa sb dom cod f arg T name sd sc domain codomain
 (neutral : parent.(problem_kind) = CompareNeutral)
 (shape : parent.(problem_left) = tApp na sa sb dom cod f arg)
 (source : template_principal_source (Σ := Σ) parent.(problem_context) f T)
 (nonfix : C.isFixApp f = false)
 (expose : C.whred Σ parent.(problem_context) T (tProd name sd sc domain codomain))
 (supported : view_problem_supported parent) q
 (component : (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type), q.(problem_sort)) =
   (CompareValue, parent.(problem_context), arg, domain, sd)) :
 view_problem_retained_lt q parent.
Proof.
 eapply template_split_inferred_argument_lower; try eassumption.
 exact (template_principal_source_trace _ _ _ source).
Qed.
End Reader.
End TemplateConversionPrincipalReaderOrder.

(** * [TemplateConversionPrincipalSources] *)
From MetaRocq.PCUIC Require PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICAlphaAdmissible PCUICConversionBoundary PCUICCtxInst PCUICClosedTyp PCUICWfUniverses PCUICSubstitution PCUICSubslet.
From MetaRocq.PCUIC.Conversion Require PCUICProjectionRetyping PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require TemplateConversionSimulations TemplateFixpointCompleteness TemplateMetadataCompleteness TemplateElaborationCompleteness.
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
Import TemplateConversionPrincipalReaderOrder TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionComparisonRanks.TemplateConversionApplicationProgress TemplateConversionSimulations.TemplateConversionCoherence TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateFixpointCompleteness TemplateMetadataCompleteness TemplateElaborationCompleteness.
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

Lemma template_neutral_principal_shape {cf : checker_flags} {Σ : global_env_ext}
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
 - exact IHcert1.
Qed.

Section Exposure.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma template_principal_product_exposure Γ f T na sa sb A B
 (inferred : typing Σ Γ f T) (typed : typing Σ Γ f (tProd na sa sb A B)) :
 {nb : aname & {sc : sort & {sd : sort & {D : term & {E : term &
 C.whred Σ Γ T (tProd nb sc sd D E) * typing Σ Γ f (tProd nb sc sd D E)}}}}}.
Proof.
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 pose (query := template_query_of_typing wfΣ hNorm Γ T sx sortedX).
 pose proof (converted := template_query_conversion query).
 pose proof (normal := template_query_head_normal query).
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sp sortedP].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred sortedP).
 pose proof (convertedP := conv_retarget (wfΣ := wfΣ) converted (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (product_to_H : cumulSpec0 typing Σ Γ Conv (tProd na sa sb A B) (query_head query) (tSort sp)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact types|exact convertedP]. }
 destruct (property1_product_left hInj Γ Conv na sa sb A B (query_head query) sp sx sp
   (C.dn_whnf_prod Σ Γ na sa sb A B) normal sortedP
   (cumul_typing wfΣ _ Conv _ _ _ converted).2 product_to_H)
   as [nb [sc [sd [D [E [shape rest]]]]]].
 exists nb, sc, sd, D, E. split.
 - rw -shape. exact (template_query_steps query).
 - rw -shape. eapply type_Cumul; [exact inferred| |exact converted].
   exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
Qed.

Lemma template_principal_inductive_exposure Γ c T ind u pars
 (inferred : typing Σ Γ c T) (typed : typing Σ Γ c (tInd ind u pars)) :
 {v : Instance.t & {args : list term &
 C.whred Σ Γ T (tInd ind v args) * typing Σ Γ c (tInd ind v args)}}.
Proof.
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 pose (query := template_query_of_typing wfΣ hNorm Γ T sx sortedX).
 pose proof (converted := template_query_conversion query).
 pose proof (normal := template_query_head_normal query).
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [si sortedI].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred sortedI).
 pose proof (convertedI := conv_retarget (wfΣ := wfΣ) converted (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (ind_to_H : cumulSpec0 typing Σ Γ Conv (tInd ind u pars) (query_head query) (tSort si)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact types|exact convertedI]. }
 destruct (property1_ind_left hInj Γ Conv ind u pars (query_head query) si sx si
   (C.dn_whnf_ind Σ Γ ind u pars) normal sortedI
   (cumul_typing wfΣ _ Conv _ _ _ converted).2 ind_to_H)
   as [v [args [md [id [shape rest]]]]].
 exists v, args. split.
 - rw -shape. exact (template_query_steps query).
 - rw -shape. eapply type_Cumul; [exact inferred| |exact converted].
   exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
Qed.
End Exposure.

Section Sources.
Context {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).

(** Every typed term of this reader grammar is its own principal source: the
    sources follow inferred types, so no cache needs to be rewritten. *)
Theorem template_principal_source_exists t (shape : template_principal_shape t) :
 forall Γ A, typing Σ Γ t A ->
 {T : term & template_principal_source (Σ := Σ) Γ t T * typing Σ Γ t T}.
Proof.
 induction shape; intros Γ X typed.
 - destruct (typing_head_chain typed) as [T [canonical chain]]. depelim canonical.
   exists (lift0 (S i) decl.(decl_type)). split.
   + apply principal_declaration. now apply declared_head_rel.
   + exact (template_source_head_typing wfΣ typed (head_Rel Σ Γ i decl e)).
 - destruct (typing_head_chain typed) as [T [canonical chain]]. depelim canonical.
   exists decl.(cst_type)@[u]. split.
   + apply principal_declaration. now apply declared_head_const.
   + exact (template_source_head_typing wfΣ typed (head_Const Σ Γ kn u decl d)).
 - destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   destruct (IHshape Γ _ function) as [T [source inferred]].
   destruct (template_principal_product_exposure wfΣ hNorm hInj Γ f T na sa sb A B inferred function)
     as [nb [sc [sd [D [E [exposed new_function]]]]]].
   exists (subst0 [a] E). split.
   + eapply principal_inferred_application; eassumption.
   + (* the exposed product's codomain is convertible to the node's own *)
     pose proof (product := type_Prod Σ Γ na A B sa sb domain codomain).
     destruct (annotated_typing_boundary (wfΣ := wfΣ) new_function) as [sP sortedP].
     assert (compatible : cumulSpec0 typing Σ Γ Conv (tProd nb sc sd D E)
       (tProd na sa sb A B) (tSort (Sort.sort_of_product sa sb))).
     { apply cumul_Sym. apply (ComputationalSoundness.chain_comparison_at_sort wfΣ);
         [exact (typing_unique wfΣ Γ f _ _ function new_function)|exact product]. }
     destruct (property1_product_injective hInj Γ na nb sa sc sb sd A D B E
       _ _ _ product sortedP (cumul_Sym typing Σ Γ Conv _ _ _ compatible))
       as [_ [_ [_ [_ [_ [_ codomains]]]]]].
     pose proof (applied := type_App Σ Γ f na A B sa sb a domain codomain function argument).
     assert (results : cumulSpec0 typing Σ Γ Conv (B{0 := a}) (E{0 := a}) (tSort sb)).
     { exact (substitution_cumulSpec0_0 (wfΣ := wfΣ) (Γ' := [vass na sa A])
         (subslet_ass_tip argument) (typing_wf_local codomain) codomains). }
     exact (type_Cumul Σ Γ _ _ _ _ applied (cumul_typing wfΣ _ Conv _ _ _ results).2 results).
 - destruct (annotated_projection_inversion typed)
     as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
   destruct (IHshape Γ _ scrutinee) as [T [source inferred]].
   destruct (template_principal_inductive_exposure wfΣ hNorm hInj Γ c T p.(proj_ind) u pars inferred scrutinee)
     as [v [args [exposed new_scrutinee]]].
   destruct (projection_retyping wfΣ hInj typed declared new_scrutinee) as [count retyped].
   exists (subst0 (c :: List.rev args) pd.(proj_type)@[v]). split.
   + eapply principal_projection; eassumption.
   + exact retyped.
 - destruct (ComputationalSoundness.annotated_case_parts typed)
     as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
   exists (C.case_result_type ci md id p p.(pindices) c). split.
   + now apply principal_case.
   + exact (template_source_head_typing wfΣ typed
       (head_Case Σ Γ ci p c brs p.(pindices) md id declared eq_refl)).
 - destruct (typing_head_chain typed) as [T [canonical chain]]. depelim canonical.
   exists decl.(dtype). split.
   + now apply principal_fix.
   + exact (template_source_head_typing wfΣ typed (head_Fix Σ Γ ds idx decl e)).
 - destruct (typing_head_chain typed) as [T [canonical chain]]. depelim canonical.
   exists decl.(dtype). split.
   + now apply principal_cofix.
   + exact (template_source_head_typing wfΣ typed (head_CoFix Σ Γ ds idx decl e)).
Qed.

Corollary template_neutral_principal_source Γ t n A s
 (cert : C.deep_neutral Σ Γ t n A s) :
 {T : term & template_principal_source (Σ := Σ) Γ t T * typing Σ Γ t T}.
Proof.
 exact (template_principal_source_exists t (template_neutral_principal_shape _ cert)
   Γ A (C.normal_derivation_typing Σ _ cert)).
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
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionPrincipalReaderOrder TemplateConversionPrincipalSources PCUICCertifiedComparisonOrder PartialFixpointGraph.
Import Partial PFix.
Import ssreflect Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_certified_spine_source_statement
 {cf : checker_flags} {Σ : global_env_ext} (j : C.normalization_judgment) : Type :=
 match j with
 | C.nj_spine Γ h T args n R => template_principal_spine (Σ := Σ) Γ T args R
 | _ => unit
 end.

Lemma template_certified_spine_source {cf : checker_flags} {Σ : global_env_ext}
 j (cert : C.certified_derivation Σ j) : template_certified_spine_source_statement (Σ := Σ) j.
Proof.
 induction cert; cbn [template_certified_spine_source_statement] in *; try exact tt.
 - constructor.
 - depelim cert4. econstructor; eassumption.
Qed.

Section Readers.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Local Abbreviation csize c := (certified_derivation_size _ c).
Let body := TemplatePartial.step declarations universes.

(** The chosen type comes from inference on the original term. Only the
    head queries selected from its certificate need recursive progress. *)
Theorem template_certified_neutral_reader Γ f n A s
 (cert : C.deep_neutral Σ Γ f n A s) :
 {T : term & {source : template_principal_source (Σ := Σ) Γ f T &
   typing Σ Γ f T *
   {trace : C.whred Σ Γ T A &
     (typing Σ Γ T (tSort s) * (csize trace < csize cert)) *
     (forall evidence : template_partial_evidence (Σ := Σ),
       csize cert <= comparison_forest_size evidence.1 ->
       (forall Δ U (query : template_head_task (Σ := Σ) Δ U),
         template_partial_evidence_lt
           (template_task_forest (task_head Δ U query), template_task_syntax (task_head Δ U query))
           evidence ->
         forall u, typing Σ Δ U (tSort u) ->
         graph body (request_whnf (trans_local Δ) (trans U)) (Some (trans query.(head_task_end)))) ->
       graph body (request_infer (trans_local Γ) (trans f)) (Some (trans T)))}}}.
Proof.
 destruct (template_neutral_principal_source wfΣ hInj hNorm Γ f n A s cert)
   as [T [source typed]].
 destruct (template_principal_reader wfΣ hNorm hInj translated universes _ cert _ source)
   as [trace [[sorted lower] read]].
 exists T, source. split; [exact typed|].
 exists trace. split; [exact (sorted, lower)|].
 intros evidence bounded earlier.
 exact (template_principal_reader_shared wfΣ hNorm hInj translated universes
   Γ f n A s T cert source evidence bounded earlier).
Qed.

Theorem template_certified_spine_reader Γ h T args n R
 (cert : C.deep_spine Σ Γ h T args n R) evidence
 (bounded : csize cert <= comparison_forest_size evidence.1)
 (earlier : forall Δ U (query : template_head_task (Σ := Σ) Δ U),
   template_partial_evidence_lt
     (template_task_forest (task_head Δ U query), template_task_syntax (task_head Δ U query)) evidence ->
   forall u, typing Σ Δ U (tSort u) ->
   graph body (request_whnf (trans_local Δ) (trans U)) (Some (trans query.(head_task_end)))) :
 orec_returns body (TemplatePartial.p_apply_type TemplatePartial.call_whnf
   (trans_local Γ) (trans T) (map (fun a => trans a.(aa_arg)) args)) (Some (trans R)).
Proof.
 destruct (template_principal_spine_reader wfΣ hNorm hInj
   (declarations := declarations) universes _ cert R (template_certified_spine_source _ cert))
   as [same run].
 apply (run _ bounded). intros Δ U query lower.
 apply earlier. left. cbn [fst]. rw template_task_forest_size. exact lower.
Qed.

(** A recursive application compares its next argument at the domain exposed
    by inference, and continues at that product's codomain. Both certificates
    are retained children, including for fixpoint and cofixpoint heads. *)
Lemma template_certified_spine_step Γ h T a args n R
 (cert : C.deep_spine Σ Γ h T (a :: args) n R)
 nb sc sd D E (exposed : C.whred Σ Γ T (tProd nb sc sd D E)) :
 {nD : normal_form & {narg : normal_form & {nargs : normal_form &
   {domain : C.deep_type Σ Γ D nD sc &
   {argument : C.deep_normal Σ Γ a.(aa_arg) narg D nD sc &
   {rest : C.deep_spine Σ Γ (mkApp a h) (subst0 [a.(aa_arg)] E) args nargs R &
     csize argument + csize rest < csize cert}}}}}}.
Proof.
 depelim cert. depelim cert4.
 match goal with
 | red : C.certified_derivation _ (C.nj_red _ T _),
   stop : C.certified_derivation _ (C.nj_whnf _ _) |- _ =>
   pose proof (same := whnf_reduct_unique wfΣ hNorm hInj red stop
     exposed (C.dn_whnf_prod Σ Γ nb sc sd D E))
 end.
 injection same as names domsort codsort domains codomains.
 subst nb sc sd D E.
 exists nA', narg', nargs, cert5, cert6, cert7.
 change (csize cert6 + csize cert7 < Datatypes.S
   (csize cert1 + csize cert2 + csize cert3 + Datatypes.S (csize cert4_1 + csize cert4_2)
    + csize cert5 + csize cert6 + csize cert7 + csize cert8)). lia.
Qed.
End Readers.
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
Context {cf : checker_flags} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

(** Initial context evidence follows from logical normalization. It is
    constructed in the proof and introduces no executable normalizer. *)
Theorem template_context_certificate (wfΣ : wf Σ) (hNorm : C.DeepNormalizationIn Σ)
 Γ (wfΓ : wf_local Σ Γ) : {n : normal_form & C.deep_context Σ [] Γ n}.
Proof.
 induction wfΓ as [|Γ na s A wfΓ ih declaration|Γ na s b A wfΓ ih declaration].
 - exists nfNil. constructor.
 - destruct ih as [nΓ context].
   destruct declaration as [_ [s' [typed [same relevant]]]]. cbn in same. subst s'.
   destruct (certified_type_normalization wfΣ hNorm Γ A s typed) as [nA domain].
   exists (nfCons (nfAssum na.(binder_relevance) s nA) nΓ).
   apply C.dn_context_assum; [exact context|]. now rw app_context_nil_l.
 - destruct ih as [nΓ context].
   destruct declaration as [typed [s' [sorted [same relevant]]]]. cbn in same. subst s'.
   destruct (@C.deep_type_normalization_in cf Σ hNorm Γ b A s typed sorted) as [nA [nb body]].
   exists (nfCons (nfDef na.(binder_relevance) s nA nb) nΓ).
   apply C.dn_context_def; [exact context| |].
   + rw app_context_nil_l. exact (C.deep_normal_boundary Σ _ _ _ _ _ _ body).
   + now rw app_context_nil_l.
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
 induction parent; cbn [template_context_entry_statement] in *; try exact tt.
 - intros i decl missing. destruct i; discriminate missing.
 - intros [|i] decl selected.
   + cbn in selected. injection selected as <-. exists nA, parent2.
     change (csize parent2 < Datatypes.S (csize parent1 + csize parent2)). lia.
   + destruct (IHparent1 i decl selected) as [n [entry lower]]. exists n, entry.
     change (csize entry < Datatypes.S (csize parent1 + csize parent2)). lia.
 - intros [|i] decl selected.
   + cbn in selected. injection selected as <-. exists nA, parent2.
     change (csize parent2 < Datatypes.S (csize parent1 + csize parent2 + csize parent3)). lia.
   + destruct (IHparent1 i decl selected) as [n [entry lower]]. exists n, entry.
     change (csize entry < Datatypes.S (csize parent1 + csize parent2 + csize parent3)). lia.
Qed.


Definition template_context_entry_prefix_statement j (parent : C.certified_derivation Σ j) : Type :=
 match j as j' return C.certified_derivation Σ j' -> Type with
 | C.nj_context Γ Ξ nΞ => fun parent => forall i decl,
     nth_error Ξ i = Some decl ->
     {nPrefix : normal_form &
       {prefix : C.deep_context Σ Γ (skipn (S i) Ξ) nPrefix &
       {n : normal_form &
       {entry : C.deep_type Σ (Γ ,,, skipn (S i) Ξ) decl.(decl_type) n decl.(decl_sort) &
         csize prefix + csize entry < csize parent}}}}
 | _ => fun _ => unit
 end parent.

(** The prefix and selected type are disjoint retained parts of the context
    certificate, so lookup can keep the older declarations for nested queries. *)
Lemma template_context_entry_prefix j (parent : C.certified_derivation Σ j) :
 template_context_entry_prefix_statement j parent.
Proof.
 induction parent; cbn [template_context_entry_prefix_statement] in *; try exact tt.
 - intros i decl missing. destruct i; discriminate missing.
 - intros [|i] decl selected.
   + cbn in selected. injection selected as <-. exists nΔ, parent1, nA, parent2.
     change (csize parent1 + csize parent2 < Datatypes.S (csize parent1 + csize parent2)). lia.
   + destruct (IHparent1 i decl selected) as [nPrefix [prefix [n [entry lower]]]].
     exists nPrefix, prefix, n, entry.
     change (csize prefix + csize entry < Datatypes.S (csize parent1 + csize parent2)). lia.
 - intros [|i] decl selected.
   + cbn in selected. injection selected as <-. exists nΔ, parent1, nA, parent2.
     change (csize parent1 + csize parent2 < Datatypes.S (csize parent1 + csize parent2 + csize parent3)). lia.
   + destruct (IHparent1 i decl selected) as [nPrefix [prefix [n [entry lower]]]].
     exists nPrefix, prefix, n, entry.
     change (csize prefix + csize entry < Datatypes.S (csize parent1 + csize parent2 + csize parent3)). lia.
Qed.

Lemma template_context_entry_head Γ Ξ nΞ (context : C.deep_context Σ Γ Ξ nΞ)
 i decl (selected : nth_error Ξ i = Some decl) :
 {head : template_head_task (Σ := Σ) (Γ ,,, skipn (S i) Ξ) decl.(decl_type) &
   template_head_task_size head < csize context}.
Proof.
 destruct (template_context_entry _ context i decl selected) as [n [entry lower]].
 destruct (template_retained_type_head _ entry) as [head smaller].
 exists head. lia.
Qed.

Lemma template_context_product_descent Γ Ξ nΞ Δ
 na sa sb A B S nA nB nb sc sd D E T nD nE
 (context : C.deep_context Σ Γ Ξ nΞ)
 (left_typed : typing Σ (Γ ,,, Ξ) (tProd na sa sb A B) (tSort S))
 (left_sort : normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true)
 (left_domain : C.deep_type Σ (Γ ,,, Ξ) A nA sa)
 (left_body : C.deep_type Σ (Γ ,,, Ξ ,, vass na sa A) B nB sb)
 (right_typed : typing Σ Δ (tProd nb sc sd D E) (tSort T))
 (right_sort : normal_sort_eqb Σ T (Sort.sort_of_product sc sd) = true)
 (right_domain : C.deep_type Σ Δ D nD sc)
 (right_body : C.deep_type Σ (Δ ,, vass nb sc D) E nE sd) rest :
 comparison_forest_lt
   ([pack_comparison_certificate (C.dn_context_assum Σ Γ Ξ na sa A nΞ nA context left_domain);
     pack_comparison_certificate left_body; pack_comparison_certificate right_body] ++ rest)
   ([pack_comparison_certificate context;
     pack_comparison_certificate (C.dn_type_prod Σ (Γ ,,, Ξ) na sa sb A B S nA nB
       left_typed left_sort left_domain left_body);
     pack_comparison_certificate (C.dn_type_prod Σ Δ nb sc sd D E T nD nE
       right_typed right_sort right_domain right_body)] ++ rest).
Proof.
 unfold comparison_forest_lt. rw !comparison_forest_size_app.
 change (Datatypes.S (csize context + csize left_domain) + (csize left_body + (csize right_body + 0)) +
     comparison_forest_size rest <
   csize context + (Datatypes.S (csize left_domain + csize left_body) +
     (Datatypes.S (csize right_domain + csize right_body) + 0)) + comparison_forest_size rest).
 lia.
Qed.

Lemma template_context_function_descent Γ Ξ nΞ Δ
 na sa sb f A B S nA nB nf nb sc sd g D E T nD nE ng
 (context : C.deep_context Σ Γ Ξ nΞ)
 (left_typed : typing Σ (Γ ,,, Ξ) f (tProd na sa sb A B))
 (left_sorted : typing Σ (Γ ,,, Ξ) (tProd na sa sb A B) (tSort S))
 (left_sort : normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true)
 (left_domain : C.deep_type Σ (Γ ,,, Ξ) A nA sa)
 (left_codomain : C.deep_type Σ (Γ ,,, Ξ ,, vass na sa A) B nB sb)
 (left_body : C.deep_normal Σ (Γ ,,, Ξ ,, vass na sa A)
   (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0)) nf B nB sb)
 (right_typed : typing Σ Δ g (tProd nb sc sd D E))
 (right_sorted : typing Σ Δ (tProd nb sc sd D E) (tSort T))
 (right_sort : normal_sort_eqb Σ T (Sort.sort_of_product sc sd) = true)
 (right_domain : C.deep_type Σ Δ D nD sc)
 (right_codomain : C.deep_type Σ (Δ ,, vass nb sc D) E nE sd)
 (right_body : C.deep_normal Σ (Δ ,, vass nb sc D)
   (tApp nb sc sd (lift0 1 D) (lift 1 1 E) (lift0 1 g) (tRel 0)) ng E nE sd) rest :
 comparison_forest_lt
   ([pack_comparison_certificate (C.dn_context_assum Σ Γ Ξ na sa A nΞ nA context left_domain);
     pack_comparison_certificate left_body; pack_comparison_certificate right_body] ++ rest)
   ([pack_comparison_certificate context;
     pack_comparison_certificate (C.dn_normal_fun Σ (Γ ,,, Ξ) na sa sb f A B S nA nB nf
       left_typed left_sorted left_sort left_domain left_codomain left_body);
     pack_comparison_certificate (C.dn_normal_fun Σ Δ nb sc sd g D E T nD nE ng
       right_typed right_sorted right_sort right_domain right_codomain right_body)] ++ rest).
Proof.
 unfold comparison_forest_lt. rw !comparison_forest_size_app.
 change (Datatypes.S (csize context + csize left_domain) + (csize left_body + (csize right_body + 0)) +
     comparison_forest_size rest <
   csize context + (Datatypes.S (csize left_domain + csize left_codomain + csize left_body) +
     (Datatypes.S (csize right_domain + csize right_codomain + csize right_body) + 0)) + comparison_forest_size rest).
 lia.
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
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionAgreements.TemplateConversionPositive TemplateConversionComparisonRanks.TemplateConversionComparisonProgress TemplateConversionOrigins.TemplateConversionOriginProgress TemplateConversionHeadRanks.TemplateConversionHeadOrder TemplateMetadataCompleteness PCUICSafeConversionComplete PCUICConversionCongruence.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Prefixes.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** Logical prefixes may contain singleton guards. Their execution bounds
    must be supplied when connecting this relation to head evaluation. *)
Record template_value_prefix (p : origin_view_problem (Σ := Σ)) := {
  prefix_left : term;
  prefix_right : term;
  prefix_left_typed : ∥ typing Σ p.(origin_request).(problem_context) prefix_left p.(origin_request).(problem_type) ∥;
  prefix_right_typed : ∥ typing Σ p.(request_origin).(origin_context) prefix_right p.(request_origin).(origin_type) ∥;
  prefix_left_steps : ∥ C.whred Σ p.(origin_request).(problem_context) prefix_left p.(origin_request).(problem_left) ∥;
  prefix_right_steps : ∥ C.whred Σ p.(request_origin).(origin_context) prefix_right p.(origin_request).(problem_right) ∥
}.
Arguments prefix_left {p} _.
Arguments prefix_right {p} _.
Arguments prefix_left_typed {p} _.
Arguments prefix_right_typed {p} _.
Arguments prefix_left_steps {p} _.
Arguments prefix_right_steps {p} _.

Definition template_prefix_run declarations p (prefix : template_value_prefix p) fuel :=
  isconv_template_direct declarations (template_constraint_universes Σ) fuel
    (trans_local p.(origin_request).(problem_context)) (trans p.(origin_request).(problem_type))
    p.(origin_request).(problem_sort) (trans prefix.(prefix_left)) (trans prefix.(prefix_right)).
Definition template_prefix_progress declarations p (prefix : template_value_prefix p) :=
  eventually (fun fuel => ∑ answer, template_prefix_run declarations p prefix fuel = Some answer).

Definition template_reflexive_prefix p : template_value_prefix p :=
  {| prefix_left := p.(origin_request).(problem_left); prefix_right := p.(origin_request).(problem_right);
     prefix_left_typed := p.(origin_request).(problem_left_typed);
     prefix_right_typed := p.(request_origin).(origin_right_typed);
     prefix_left_steps := sq (C.dn_red_refl Σ _ _); prefix_right_steps := sq (C.dn_red_refl Σ _ _) |}.
End Prefixes.
Arguments prefix_left {cf Σ p} _.
Arguments prefix_right {cf Σ p} _.
Arguments prefix_left_typed {cf Σ p} _.
Arguments prefix_right_typed {cf Σ p} _.
Arguments prefix_left_steps {cf Σ p} _.
Arguments prefix_right_steps {cf Σ p} _.

Definition template_eta_source na sa sb A B f :=
  tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0).

Section Eta.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma template_eta_prefix_steps Γ na sa sb A B f g
  (context : ∥ wf_local Σ (Γ ,, vass na sa A) ∥) (steps : ∥ C.whred Σ Γ f g ∥) :
  ∥ C.whred Σ (Γ ,, vass na sa A) (template_eta_source na sa sb A B f)
      (template_eta_source na sa sb A B g) ∥.
Proof.
  destruct context as [context], steps as [steps]. apply sq.
  pose (lifted := whred_lift1 (wfΣ := wfΣ) context steps).
  destruct (template_map_head_reduction _ lifted
    (fun h => tApp na sa sb (lift0 1 A) (lift 1 1 B) h (tRel 0))
    (fun x y step => C.dn_step_app Σ _ na sa sb _ _ x y (tRel 0) step)) as [mapped length].
  exact mapped.
Qed.

Definition template_function_prefix (parent : origin_view_problem (Σ := Σ))
  (prefix : template_value_prefix parent) na sa sb A B nb sa' sb' A' B' shape own_shape
  annots sortsA wsA wsA' sortsB wsB' :
  template_value_prefix (origin_function_body (sq wfΣ) (sq hInj) parent
    na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
Proof.
  refine {| prefix_left := template_eta_source na sa sb A B prefix.(prefix_left);
    prefix_right := template_eta_source nb sa' sb' A' B' prefix.(prefix_right) |}.
  - pose proof prefix.(prefix_left_typed) as typed.
    pose proof parent.(origin_request).(problem_type_sorted) as sorted. rw shape in typed, sorted.
    exact (eta_expansion_typing (sq wfΣ) sorted typed).
  - pose proof prefix.(prefix_right_typed) as typed.
    pose proof parent.(request_origin).(origin_type_sorted) as sorted. rw own_shape in typed, sorted.
    exact (eta_expansion_typing (sq wfΣ) sorted typed).
  - change (∥ C.whred Σ (parent.(origin_request).(problem_context) ,, vass na sa A)
      (template_eta_source na sa sb A B prefix.(prefix_left))
      (template_eta_source na sa sb A B parent.(origin_request).(problem_left)) ∥).
    apply template_eta_prefix_steps; [|exact prefix.(prefix_left_steps)].
    pose proof parent.(origin_request).(problem_type_sorted) as sorted. rw shape in sorted.
    exact (typing_context (eta_codomain (sq wfΣ) sorted)).
  - change (∥ C.whred Σ (parent.(request_origin).(origin_context) ,, vass nb sa' A')
      (template_eta_source nb sa' sb' A' B' prefix.(prefix_right))
      (template_eta_source nb sa' sb' A' B' parent.(origin_request).(problem_right)) ∥).
    apply template_eta_prefix_steps; [|exact prefix.(prefix_right_steps)].
    pose proof parent.(request_origin).(origin_type_sorted) as sorted. rw own_shape in sorted.
    exact (typing_context (eta_codomain (sq wfΣ) sorted)).
Defined.

Context (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Lemma template_function_prefix_body_progress (parent : origin_view_problem (Σ := Σ))
  (prefix : template_value_prefix parent) na sa sb A B nb sa' sb' A' B'
  (shape : parent.(origin_request).(problem_type) = tProd na sa sb A B)
  (own_shape : parent.(request_origin).(origin_type) = tProd nb sa' sb' A' B')
  (annots : eq_binder_annot na nb) (sortsA : compare_sort Σ Conv sa sa')
  (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
  (sortsB : compare_sort Σ Conv sb sb') (wsB' : wf_sort Σ sb')
  (body : template_prefix_progress declarations
    (origin_function_body (sq wfΣ) (sq hInj) parent na sa sb A B nb sa' sb' A' B'
      shape own_shape annots sortsA wsA wsA' sortsB wsB')
    (template_function_prefix parent prefix na sa sb A B nb sa' sb' A' B'
      shape own_shape annots sortsA wsA wsA' sortsB wsB')) :
  template_prefix_progress declarations parent prefix.
Proof.
  assert (relevance : Sort.is_sprop parent.(origin_request).(problem_sort) = Sort.is_sprop sb).
  { pose proof parent.(origin_request).(problem_type_sorted) as [sorted]. rw shape in sorted.
    exact (template_product_relevance wfΣ hInj sorted). }
  unfold template_prefix_progress, template_prefix_run. rw shape.
  eapply (template_function_comparison_progress declarations Σ _ _ _ _ _ na (trans A) (trans B)).
  - exists 1. intros [|fuel] enough; [lia|reflexivity].
  - destruct body as [bound complete]. exists bound. intros fuel enough.
    destruct (complete fuel enough) as [answer computed]. exists answer.
    change (isconv_template_direct declarations universes fuel
      (trans_local (parent.(origin_request).(problem_context) ,, vass na sa A)) (trans B) sb
      (trans (template_eta_source na sa sb A B prefix.(prefix_left)))
      (trans (template_eta_source nb sa' sb' A' B' prefix.(prefix_right))) = Some answer) in computed.
    unfold template_eta_source in computed. cbn [trans] in computed.
    rw !trans_lift trans_local_assumption in computed.
    unfold isconv_template_direct, template_compare in computed |- *.
    rw (template_compare_relevance_only declarations universes fuel _ _
      parent.(origin_request).(problem_sort) sb _ _ relevance). exact computed.
Qed.

(** The recursive bound belongs to eta of the annotated endpoints. Lifting
    and application move the direct subjects' pending reductions into that
    child, without ranking a newly constructed normalization certificate. *)
Theorem template_function_prefix_progress (parent : origin_view_problem (Σ := Σ))
  (prefix : template_value_prefix parent) na sa sb A B nb sa' sb' A' B'
  (shape : parent.(origin_request).(problem_type) = tProd na sa sb A B)
  (own_shape : parent.(request_origin).(origin_type) = tProd nb sa' sb' A' B')
  (annots : eq_binder_annot na nb) (sortsA : compare_sort Σ Conv sa sa')
  (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
  (sortsB : compare_sort Σ Conv sb sb') (wsB' : wf_sort Σ sb')
  (value : parent.(origin_request).(problem_kind) = CompareValue)
  (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
  (left_head : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
  (right_head : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
  (supported : origin_forest_supported parent)
  (earlier : forall child, origin_forest_lt child parent ->
    forall pending : template_value_prefix child, template_prefix_progress declarations child pending) :
  template_prefix_progress declarations parent prefix.
Proof.
  pose (child := origin_function_body (sq wfΣ) (sq hInj) parent
    na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
  pose (pending := template_function_prefix parent prefix
    na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
  pose (lower := origin_function_body_lower (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) parent
    na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB'
    value nonproof left_head right_head supported).
  pose proof (body := earlier child lower pending).
  exact (template_function_prefix_body_progress parent prefix na sa sb A B nb sa' sb' A' B'
    shape own_shape annots sortsA wsA wsA' sortsB wsB' body).
Qed.
End Eta.
End TemplateConversionOriginPrefixes.

(** * [TemplateConversionPrincipalEta] *)
From MetaRocq.PCUIC Require PCUICCases PCUICRenameDef PCUICSigmaCalculus PCUICLiftSubst PCUICClosed PCUICOnFreeVars PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICRenameConv PCUICNormalRenaming.
Module TemplateConversionPrincipalEta.
Arguments existT {A P}.
(** Principal-reader evidence survives weakening and function eta.
    Inferred product annotations may differ from the product used by eta. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICRenameDef PCUICSigmaCalculus PCUICLiftSubst PCUICGlobalEnv PCUICClosed PCUICOnFreeVars PCUICClosedTyp PCUICWeakeningTyp PCUICWfUniverses PCUICWeakeningEnvTyp PCUICAnnotatedProjection PCUICAlphaAdmissible PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine.
Import PCUICNormalCertificate PCUICNormalSound PCUICRenameConv PCUICNormalRenaming PCUICNormalCertificateRename PCUICNormalInjectivity PCUICComputationalNormalSound.

Import PCUICToTemplate.
Import TemplateConversionPrincipalReaderOrder TemplateConversionPrincipalSources TemplateConversionComparisonRanks.TemplateConversionApplicationProgress TemplateConversionOriginPrefixes TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionOrigins.TemplateConversionTwoContextsOrder TemplateConversion.
Import ssreflect ssrbool.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Transport.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_principal_red_rename Γ Δ g t u (renaming : nren (Σ := Σ) Γ Δ g)
 (red : C.whred Σ Γ t u) : C.whred Σ Δ (rename g t) (rename g u).
Proof. exact (certified_derivation_rename (wfΣ := wfΣ) red _ _ renaming). Qed.

Lemma template_principal_declaration_rename Γ Δ g f T
 (renaming : nren (Σ := Σ) Γ Δ g)
 (source : template_declared_head_type (Σ := Σ) Γ f T) :
 template_principal_source (Σ := Σ) Δ (rename g f) (rename g T).
Proof.
 destruct source as [i decl found|kn u decl declared].
 - destruct renaming as [[wfΔ compatible] rest].
   destruct (compatible i decl eq_refl found) as [decl' [found' [_ [types _]]]].
   assert (same : rename g (lift0 (S i) decl.(decl_type)) = lift0 (S (g i)) decl'.(decl_type)).
   { rw !lift0_rename -types rename_compose. apply rename_ext. intro x. reflexivity. }
   cbn [rename]. rw same. apply principal_declaration. now apply declared_head_rel.
 - assert (same : rename g decl.(cst_type)@[u] = decl.(cst_type)@[u]).
   { apply rename_closed. rw closedn_subst_instance. exact (declared_constant_closed_type (wfΣ := wfΣ) declared). }
   cbn [rename]. rw same. apply principal_declaration. now apply declared_head_const.
Qed.

Lemma template_principal_source_rename Γ t T
 (source : template_principal_source (Σ := Σ) Γ t T) :
 forall X, typing Σ Γ t X -> forall Δ g, nren (Σ := Σ) Γ Δ g ->
 template_principal_source (Σ := Σ) Δ (rename g t) (rename g T).
Proof.
 induction source; intros X typed Δ g renaming.
 - exact (template_principal_declaration_rename _ _ _ _ _ renaming t).
 - destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   rw rename_subst10. cbn [rename]. eapply principal_application.
   + exact (IHsource _ function _ _ renaming).
   + exact (template_principal_red_rename _ _ _ _ _ renaming w).
 - destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   rw rename_subst10. cbn [rename]. eapply principal_inferred_application.
   + exact (IHsource _ function _ _ renaming).
   + exact (template_principal_red_rename _ _ _ _ _ renaming w).
 - destruct (annotated_projection_inversion typed)
     as [md' [id' [cd' [pd' [declared [consistent [scrutinee [count rest]]]]]]]].
   destruct (annotated_projection_unique (wfΣ := wfΣ) d declared) as [<- [<- [<- <-]]].
   match goal with read : #|args| = md.(ind_npars) |- _ =>
     rw (rename_proj_type g p md id cd pd c args v d read); cbn [rename];
     eapply principal_projection;
     [ exact (IHsource _ scrutinee _ _ renaming)
     | exact (template_principal_red_rename _ _ _ _ _ renaming w)
     | exact d
     | rw length_map; exact read ]
   end.
 - destruct (ComputationalSoundness.annotated_case_parts typed)
     as [ps [md' [id' [declared [returned [scrutinee [side branches]]]]]]].
   pose proof (same := declared_inductive_inj
     (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
     (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)).
   destruct same as [-> ->].
   rw (rename_case_result_type g ci md id p p.(pindices) c d (case_side_wf_predicate side)).
   cbn [rename]. now apply principal_case.
 - cbn [rename]. eapply principal_fix with
     (decl := map_def (rename g) (rename (shiftn #|ds| g)) decl).
   rw nth_error_map e. reflexivity.
 - cbn [rename]. eapply principal_cofix with
     (decl := map_def (rename g) (rename (shiftn #|ds| g)) decl).
   rw nth_error_map e. reflexivity.
Qed.
End Transport.

Section Eta.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma template_principal_source_lift Γ Ξ t T X
 (source : template_principal_source (Σ := Σ) Γ t T)
 (typed : typing Σ Γ t X) (context : wf_local Σ (Γ ,,, Ξ)) :
 template_principal_source (Σ := Σ) (Γ ,,, Ξ) (lift0 #|Ξ| t) (lift0 #|Ξ| T).
Proof.
 rw !lift_rename.
 exact (template_principal_source_rename wfΣ _ _ _ source _ typed _ _ (nren_weaken context)).
Qed.

(** The product used by eta can be a different presentation of the inferred
    product. The existing neutral-application rule retains the argument at
    the inferred domain as well as at the cached one. *)
Lemma template_principal_function_eta Γ f T na sa sb A B
 (source : template_principal_source (Σ := Σ) Γ f T)
 (inferred : typing Σ Γ f T)
 (function : typing Σ Γ f (tProd na sa sb A B)) :
 {R : term & template_principal_source (Σ := Σ) (Γ ,, vass na sa A)
     (template_eta_source na sa sb A B f) R *
   typing Σ (Γ ,, vass na sa A) (template_eta_source na sa sb A B f) R}.
Proof.
 destruct (annotated_typing_boundary (wfΣ := wfΣ) function) as [s sorted].
 destruct (inversion_tProd sorted) as [domain codomain].
 pose proof (context := typing_wf_local codomain).
 pose proof (lifted_source := template_principal_source_lift Γ [vass na sa A] f T _ source inferred context).
 pose proof (lifted_inferred := weakening Σ Γ [vass na sa A] _ _ wfΣ context inferred).
 pose proof (lifted_function := weakening Σ Γ [vass na sa A] _ _ wfΣ context function).
 destruct (template_principal_product_exposure wfΣ hNorm hInj (Γ ,, vass na sa A)
   (lift0 1 f) (lift0 1 T) na sa sb (lift0 1 A) (lift 1 1 B) lifted_inferred lifted_function)
   as [nb [sc [sd [D [E [exposed actual_function]]]]]].
 exists (subst0 [tRel 0] E). split.
 - unfold template_eta_source. eapply principal_inferred_application.
   + exact lifted_source.
   + exact exposed.
 - apply (TemplateConversionFoundations.TemplateConversionInferenceSoundness.template_application_retyping wfΣ hInj
     lifted_function
     (type_Rel Σ (Γ ,, vass na sa A) 0 (vass na sa A) context eq_refl) actual_function).
Qed.
(** Eta does not require a fresh normalization certificate for the inferred
    type. Its reader trace is selected from the retained eta-body certificate. *)
Corollary template_principal_function_eta_trace
 (declarations : Ast.Env.global_declarations)
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) Γ f T na sa sb A B
 (source : template_principal_source (Σ := Σ) Γ f T)
 (inferred : typing Σ Γ f T)
 (function : typing Σ Γ f (tProd na sa sb A B)) :
 {R : term & typing Σ (Γ ,, vass na sa A)
     (template_eta_source na sa sb A B f) R *
   template_principal_reader_trace (Σ := Σ) (Γ ,, vass na sa A)
     (template_eta_source na sa sb A B f) R}.
Proof.
 destruct (template_principal_function_eta Γ f T na sa sb A B source inferred function)
   as [R [eta_source eta_typed]].
 exists R. split; [exact eta_typed|].
 exact (template_principal_source_trace wfΣ hNorm hInj (declarations := declarations) translated universes _ _ _ eta_source).
Qed.
End Eta.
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
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionPrincipalReaderOrder TemplateConversionPrincipalEta TemplateConversionCertifiedReader TemplateConversionOrigins.TemplateConversionTwoContextsOrder TemplateConversionComparisonRanks.TemplateConversionApplicationProgress TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionOriginPrefixes PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder PartialFixpointGraph.
Import Partial PFix.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Order.
Context {cf : checker_flags} {Σ : global_env_ext}.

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

Definition template_principal_obligation_lt :=
 supported_measured_request_lt template_principal_represents template_partial_evidence_lt.

Theorem template_principal_obligation_well_founded :
 well_founded template_principal_obligation_lt.
Proof.
 exact (supported_measured_request_well_founded template_principal_represents
   template_partial_evidence_lt template_partial_evidence_well_founded).
Qed.

(** Every existing comparison, head-frame and singleton-guard edge lifts
    unchanged to this order. *)
Lemma template_principal_core_lower child parent : template_partial_obligation_lt child parent ->
 template_principal_obligation_lt (principal_core child) (principal_core parent).
Proof.
 intros [supported selected]. split; [exact supported|exact selected].
Qed.

Lemma template_principal_read_select Γ f n A s
 (cert : C.deep_neutral Σ Γ f n A s) evidence
 (lower : certified_derivation_size _ cert < comparison_forest_size evidence.1) :
 exists residual, template_principal_represents (principal_read Γ f) residual /\
   template_partial_evidence_lt residual evidence.
Proof.
 exists ([pack_comparison_certificate cert], 0). split.
 - exists n, A, s, cert. reflexivity.
 - left. change (certified_derivation_size _ cert + 0 < comparison_forest_size evidence.1). lia.
Qed.

Lemma template_principal_apply_select Γ h T args n A
 (cert : C.deep_spine Σ Γ h T args n A) evidence
 (lower : certified_derivation_size _ cert < comparison_forest_size evidence.1) :
 exists residual, template_principal_represents (principal_apply Γ T args) residual /\
   template_partial_evidence_lt residual evidence.
Proof.
 exists ([pack_comparison_certificate cert], 0). split.
 - exists h, n, A, cert. reflexivity.
 - left. change (certified_derivation_size _ cert + 0 < comparison_forest_size evidence.1). lia.
Qed.

(** A neutral application's head reader is a child of its represented
    normalization certificate. The head may itself be a projection or an
    application. *)
Lemma template_principal_application_read_select (p : view_problem (Σ := Σ)) certificate
 na sa sb A B f arg
 (neutral : p.(problem_kind) = CompareNeutral)
 (shape : p.(problem_left) = tApp na sa sb A B f arg)
 (nonfix : C.isFixApp f = false)
 (represented : view_problem_represents p certificate) :
 exists residual,
   template_principal_represents (principal_read p.(problem_context) f) residual /\
   template_partial_evidence_lt residual ([certificate], 0).
Proof.
 unfold view_problem_represents in represented. rw neutral shape in represented.
 destruct represented as [n [U [s [cert ->]]]].
 destruct (template_retained_nonfix_application _ cert na sa sb A B f arg eq_refl nonfix)
   as [view lower].
 apply (template_principal_read_select _ _ _ _ _ view.(app_certificate_head)).
 change (certified_derivation_size _ view.(app_certificate_head) <
   certified_derivation_size _ cert + 0). lia.
Qed.

(** Select either operand's reader in its own context from the full paired
    comparison forest. *)
Lemma template_principal_comparison_read_select parent forest (p : view_problem (Σ := Σ))
 (side : p = simulation_left parent \/ p = simulation_right parent)
 na sa sb A B f arg
 (neutral : p.(problem_kind) = CompareNeutral)
 (shape : p.(problem_left) = tApp na sa sb A B f arg)
 (nonfix : C.isFixApp f = false)
 (represented : template_simulation_represents parent forest) :
 exists residual,
   template_principal_represents (principal_read p.(problem_context) f) residual /\
   template_partial_evidence_lt residual (forest, 0).
Proof.
 assert (selected : exists certificate, view_problem_represents p certificate /\
   comparison_certificate_size certificate <= comparison_forest_size forest).
 { destruct represented as [left [right [-> [left_rep right_rep]]]].
   destruct side as [same|same].
   - subst p. exists left. split; [exact left_rep|].
     change (comparison_certificate_size left <=
       comparison_certificate_size left + (comparison_certificate_size right + 0)). lia.
   - subst p. exists right. split; [exact right_rep|].
     change (comparison_certificate_size right <=
       comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 destruct selected as [certificate [rep bounded]].
 destruct (template_principal_application_read_select p certificate na sa sb A B f arg
   neutral shape nonfix rep) as [residual [reader lower]].
 exists residual. split; [exact reader|].
 destruct lower as [strict|[same impossible]].
 - left. change (comparison_forest_size residual.1 < comparison_certificate_size certificate + 0) in strict.
   change (comparison_forest_size residual.1 < comparison_forest_size forest). lia.
 - change (residual.2 < 0) in impossible. lia.
Qed.
End Order.

Section EtaSelection.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ).

(** A retained neutral eta body supports its reader in the same forest
    order, even when eta uses a different presentation of the product. *)
Lemma template_principal_eta_reader_select Γ f T na sa sb A B
 (source : template_principal_source (Σ := Σ) Γ f T)
 (inferred : typing Σ Γ f T)
 (function : typing Σ Γ f (tProd na sa sb A B)) n U s
 (cert : C.deep_neutral Σ (Γ ,, vass na sa A)
   (template_eta_source na sa sb A B f) n U s)
 (evidence : template_partial_evidence (Σ := Σ))
 (lower : certified_derivation_size _ cert < comparison_forest_size evidence.1) :
 {R : term & {eta_source : template_principal_source (Σ := Σ) (Γ ,, vass na sa A)
   (template_eta_source na sa sb A B f) R &
   typing Σ (Γ ,, vass na sa A) (template_eta_source na sa sb A B f) R *
   (exists residual, template_principal_represents
     (principal_read (Γ ,, vass na sa A) (template_eta_source na sa sb A B f)) residual /\
     template_partial_evidence_lt residual evidence)}}.
Proof.
 destruct (template_principal_function_eta wfΣ hNorm hInj Γ f T na sa sb A B
   source inferred function) as [R [eta_source eta_typed]].
 exists R, eta_source. split; [exact eta_typed|].
 exact (template_principal_read_select _ _ _ _ _ cert evidence lower).
Qed.
End EtaSelection.

Section Induction.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.
Variable core_progress : template_partial_obligation (Σ := Σ) -> Prop.

Definition template_principal_progress (request : template_principal_obligation (Σ := Σ)) : Prop :=
 match request with
 | principal_core q => core_progress q
 | principal_read Γ f =>
     exists T, ∥ template_principal_source (Σ := Σ) Γ f T * typing Σ Γ f T ∥ /\
       graph body (request_infer (trans_local Γ) (trans f)) (Some (trans T))
 | principal_apply Γ T args =>
     exists R, ∥ template_principal_spine (Σ := Σ) Γ T args R ∥ /\
       orec_returns body (TemplatePartial.p_apply_type TemplatePartial.call_whnf
         (trans_local Γ) (trans T) (map (fun a => trans a.(aa_arg)) args)) (Some (trans R))
 end.

(** Only the core comparison/evaluation cases remain obligations of the
    caller. The inference and spine cases are proved here, using the same
    recursive hypothesis that handles singleton guards. *)
Theorem template_principal_simulation_induction
 (head_progress : forall Γ U (query : template_head_task (Σ := Σ) Γ U),
   core_progress (partial_evaluation (task_head Γ U query)) ->
   forall u, typing Σ Γ U (tSort u) ->
   graph body (request_whnf (trans_local Γ) (trans U)) (Some (trans query.(head_task_end))))
 (step : forall parent evidence, template_partial_represents parent evidence ->
   (forall child residual, template_principal_represents child residual ->
      template_partial_evidence_lt residual evidence -> template_principal_progress child) ->
   core_progress parent) :
 forall request, ∥ {evidence & template_principal_represents request evidence} ∥ ->
   template_principal_progress request.
Proof.
 assert (progress : forall evidence request,
   template_principal_represents request evidence -> template_principal_progress request).
 { intro evidence. induction (template_partial_evidence_well_founded evidence)
     as [evidence accessible earlier].
   intros request represented. destruct request as [parent|Γ f|Γ T args].
   - apply (step parent evidence represented). intros child residual selected lower.
     exact (earlier residual lower child selected).
   - cbn [template_principal_represents] in represented.
     destruct represented as [n [A [s [cert ->]]]].
     destruct (template_certified_neutral_reader wfΣ hNorm hInj translated universes Γ f n A s cert)
       as [T [source [typed [trace [[sorted smaller] read]]]]].
     exists T. split; [exact (sq (source, typed))|].
     apply (read ([pack_comparison_certificate cert], 0));
       [change (certified_derivation_size _ cert <= certified_derivation_size _ cert + 0); lia|].
     intros Δ U query lower u typedU. apply (head_progress Δ U query) with (u := u); [|exact typedU].
     exact (earlier _ lower (principal_core (partial_evaluation (task_head Δ U query))) eq_refl).
   - cbn [template_principal_represents] in represented.
     destruct represented as [h [n [A [cert ->]]]].
     exists A. split; [exact (sq (template_certified_spine_source _ cert))|].
     apply (template_certified_spine_reader wfΣ hNorm hInj universes Γ h T args n A cert
       ([pack_comparison_certificate cert], 0));
       [change (certified_derivation_size _ cert <= certified_derivation_size _ cert + 0); lia|].
     intros Δ U query lower u typed. apply (head_progress Δ U query) with (u := u); [|exact typed].
     exact (earlier _ lower (principal_core (partial_evaluation (task_head Δ U query))) eq_refl). }
 intros request [[evidence represented]]. exact (progress evidence request represented).
Qed.
End Induction.
End TemplateConversionPrincipalOrder.

(** * [TemplateConversionPartialJoint] *)
From MetaRocq.PCUIC Require PCUICSize.
From MetaRocq.SafeChecker Require TemplateConversionVerdicts.
Module TemplateConversionPartialJoint.
Arguments existT {A P}.
(** Joint induction with head evaluation and type readers discharged.
    The remaining premises are local comparison steps under the same
    strictly smaller-certificate hypothesis. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICSize.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress TemplateConversionPrincipalOrder TemplateConversionPartialProofs.TemplateConversionPartialTypes TemplateConversionOrigins.TemplateConversionTypeOrigins PCUICCertifiedComparisonOrder PartialFixpointGraph.
Import TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Joint.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Variable comparison_progress : template_partial_obligation (Σ := Σ) -> Prop.

Definition template_partial_joint_core (request : template_partial_obligation (Σ := Σ)) : Prop :=
 match request with
 | partial_evaluation task => template_partial_head_call_progress (declarations := declarations) (model := template_partial_local_model declarations universes) task
 | partial_comparison (simulation_types p) =>
     template_partial_type_agreement wfΣ hInj hNorm hComparison declarations p
 | _ => comparison_progress request
 end.

Definition template_partial_comparison_branch (request : template_partial_obligation (Σ := Σ)) : Prop :=
 match request with
 | partial_evaluation _ => False
 | _ => True
 end.

(** Head evaluation, principal inference and application of inferred types
    are proved by the induction itself. Only comparison branches are passed
    to [step]; their recursive hypothesis includes all these operations. *)
Theorem template_partial_joint_induction
 (step : forall parent evidence,
   template_partial_comparison_branch parent -> template_partial_represents parent evidence ->
   (forall child residual, template_principal_represents child residual ->
     template_partial_evidence_lt residual evidence ->
     template_principal_progress (declarations := declarations) universes template_partial_joint_core child) ->
   template_partial_joint_core parent) :
 forall request, ∥ {evidence & template_principal_represents request evidence} ∥ ->
 template_principal_progress (declarations := declarations) universes template_partial_joint_core request.
Proof.
 apply (template_principal_simulation_induction wfΣ hNorm hInj translated universes
   template_partial_joint_core).
 - intros Γ U query ready u typed. exact (ready (tSort u) typed).
 - intros parent evidence represented earlier.
   destruct parent as [request|task|Γ t u|Γ Δ t u].
   + exact (step (partial_comparison request) evidence I represented earlier).
   + destruct task as [Γ t parent|Γ A B s parent|Γ t u A s parent].
     * cbn [template_partial_represents] in represented. subst evidence.
       apply (template_partial_head_body wfΣ hInj hNorm hComparison translated (model := template_partial_local_model declarations universes)).
       intros child lower.
       apply (earlier (principal_core (partial_evaluation child))
         (template_task_forest child, template_task_syntax child) eq_refl).
       unfold template_partial_evidence_lt. cbv beta iota zeta delta [fst snd].
       rw !template_task_forest_size.
       exact lower.
     * cbn [template_partial_represents] in represented. subst evidence.
       destruct parent as [n m left right].
       pose (p := template_partial_guard_origin wfΣ Γ A B s s
         (sq (C.deep_type_has_type Σ _ _ _ _ left))
         (sq (C.deep_type_has_type Σ _ _ _ _ right))).
       assert (selected : template_principal_represents
         (principal_core (partial_comparison (simulation_types p)))
         ([pack_comparison_certificate left; pack_comparison_certificate right], 0)).
       { split; [apply template_partial_guard_represents|reflexivity]. }
       assert (lower : template_partial_evidence_lt
         ([pack_comparison_certificate left; pack_comparison_certificate right], 0)
         (template_task_forest (task_types Γ A B s
           {| type_task_left := left; type_task_right := right |}),
          template_task_syntax (task_types Γ A B s
           {| type_task_left := left; type_task_right := right |}))).
       { right. split; [reflexivity|].
         change (0 < size A + size B). destruct A; cbn [size]; lia. }
       pose proof (ready := earlier _ _ selected lower).
       change (template_partial_type_agreement wfΣ hInj hNorm hComparison declarations p) in ready.
       unfold template_partial_type_agreement in ready.
       rw (template_partial_guard_answer wfΣ hInj hNorm hComparison
         Γ A B n m s s left right) in ready.
       exact ready.
     * exact I.
   + exact (step (partial_neutral Γ t u) evidence I represented earlier).
   + exact (step (partial_neutral_between Γ Δ t u) evidence I represented earlier).
Qed.
End Joint.
End TemplateConversionPartialJoint.

(** * [TemplateConversionPartialTransport] *)
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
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
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialGraph TemplateConversionPartialProofs.TemplateConversionPartialReduction TemplateConversionPartialProofs.TemplateConversionPartialSimulation TemplateConversionPartialProofs.TemplateConversionPartialInference TemplateConversionPartialProofs.TemplateConversionPartialPrefixes TemplateConversionHeadRanks.TemplateConversionRank TemplateSyntaxEquality TemplateConversionComparisonRanks.TemplateConversionCertificateRenameSize PartialFixpointGraph.
Import TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module C := TypingCertificates.

Section HeadCertificates.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** Retained head evidence is replayed by the kernel's renaming construction.
    Its size is unchanged, including guards and forced recursive arguments. *)
Definition template_head_task_rename Γ Δ f
 (renaming : nren (Σ := Σ) Γ Δ f) t (head : template_head_task (Σ := Σ) Γ t) :
 template_head_task (Σ := Σ) Δ (rename f t) :=
 {| head_task_end := rename f head.(head_task_end);
    head_task_red := @certified_derivation_rename cf Σ wfΣ _ head.(head_task_red) Δ f renaming;
    head_task_stop := @certified_derivation_rename cf Σ wfΣ _ head.(head_task_stop) Δ f renaming |}.

Lemma template_head_task_rename_size Γ Δ f renaming t head :
 template_head_task_size (template_head_task_rename Γ Δ f renaming t head) =
 template_head_task_size head.
Proof.
 unfold template_head_task_rename, template_head_task_size. cbn [head_task_red head_task_stop].
 rw (certified_derivation_rename_size _ head.(head_task_red) Δ f renaming).
 rw (certified_derivation_rename_size _ head.(head_task_stop) Δ f renaming).
 reflexivity.
Qed.
End HeadCertificates.

Section Renaming.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_head_contraction_rename Γ Δ f (renaming : nren (Σ := Σ) Γ Δ f)
 t u (step : template_head_contraction Σ Γ t u) :
 template_head_contraction Σ Δ (rename f t) (rename f u).
Proof.
 destruct step.
 - cbn [rename].
   destruct renaming as [[wfΔ preserves] [injective [assumptions sorts]]].
   destruct (preserves i d eq_refl e) as [d' [found [_ [_ bodies]]]].
   rw e0 in bodies. cbn in bodies.
   destruct d'.(decl_body) as [body'|] eqn:defined; cbn in bodies; [|discriminate bodies].
   injection bodies as bodies.
   replace (rename f (lift (S i) 0 body)) with (lift (S (f i)) 0 body').
   + exact (template_head_local Σ Δ (f i) d' body' found defined).
   + rw !lift0_rename -bodies rename_compose. apply rename_ext. intro x. reflexivity.
 - cbn [rename]. rw (rename_closed f (subst_instance inst body)).
   + rw closedn_subst_instance.
     exact (declared_constant_closed_body Σ kn cb body wfΣ d e).
   + econstructor; eassumption.
 - cbn [rename]. rw rename_subst10. constructor.
 - cbn [rename]. rw rename_subst10. constructor.
 - cbn [rename]. rw !rename_mkApps. cbn [rename].
   econstructor. now apply rename_unfold_cofix.
 - cbn [rename]. econstructor. now rw nth_error_map e.
Qed.

Lemma template_head_contractions_rename Γ Δ f (renaming : nren (Σ := Σ) Γ Δ f)
 t u (trace : template_head_contractions Σ Γ t u) :
 template_head_contractions Σ Δ (rename f t) (rename f u).
Proof.
 induction trace.
 - constructor.
 - econstructor; [exact (template_head_contraction_rename _ _ _ renaming _ _ t0)|exact IHtrace].
Qed.
End Renaming.


(** Extraction reads the retained reduction. It recognizes primitive
    contractions; iota, fixpoint inspection and congruence remain outside this
    fragment. This operation is used only in proofs. *)
Definition template_primitive_red_result {cf : checker_flags} {Σ : global_env_ext}
 (j : C.normalization_judgment) : Type :=
 match j with
 | C.nj_red Γ t u => option (template_head_contractions Σ Γ t u)
 | _ => unit
 end.

Definition template_primitive_red_extract {cf : checker_flags} {Σ : global_env_ext}
 j (cert : C.certified_derivation Σ j) : template_primitive_red_result (Σ := Σ) j.
Proof.
 induction cert; cbn [template_primitive_red_result] in *; try exact tt.
 - exact (Some (template_head_done Σ Γ t)).
 - destruct (template_primitive_step cert1) as [step|]; [|exact None].
   destruct IHcert2 as [trace|]; [|exact None].
   exact (Some (template_head_next Σ Γ t u v step trace)).
Defined.

Section Execution.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.

Theorem template_partial_contractions_rename_prefix Γ Δ f
 (renaming : nren (Σ := Σ) Γ Δ f) t u
 (trace : template_head_contractions Σ Γ t u) :
 template_partial_prefix declarations universes (trans_local Δ) (trans (rename f t)) (trans (rename f u)).
Proof.
 apply (template_partial_contractions_prefix wfΣ translated universes (model := template_partial_local_model declarations universes)).
 exact (template_head_contractions_rename wfΣ _ _ _ renaming _ _ trace).
Qed.

Theorem template_partial_product_rename Γ Δ f
 (renaming : nren (Σ := Σ) Γ Δ f) T na sa sb A B
 (trace : template_head_contractions Σ Γ T (tProd na sa sb A B)) :
 graph body (request_whnf (trans_local Δ) (trans (rename f T)))
   (Some (trans (rename f (tProd na sa sb A B)))).
Proof.
 apply (template_partial_contractions_rename_prefix Γ Δ f renaming _ _ trace).
 apply template_partial_whnf_leaf. exact I.
Qed.
End Execution.

Section Lookup.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.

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

(** This is the query made after inferring a variable's type. Its result is
    the lifted product, including the shift beneath its binder. The trace is
    replayed in the runtime context rather than replaced by a fresh one. *)
Theorem template_partial_declared_product_exposure Γ (wfΓ : wf_local Σ Γ) i decl
 (selected : nth_error Γ i = Some decl) na sa sb A B
 (trace : template_head_contractions Σ (skipn (S i) Γ) decl.(decl_type) (tProd na sa sb A B)) :
 graph body (request_whnf (trans_local Γ) (trans (lift (S i) 0 decl.(decl_type))))
   (Some (trans (tProd na sa sb (lift (S i) 0 A) (lift (S i) 1 B)))).
Proof.
 pose proof (exposed := template_partial_product_rename wfΣ translated universes _ _ _
   (template_declaration_prefix_renaming Γ wfΓ i decl selected) _ _ _ _ _ _ trace).
 rw -!lift_rename in exposed. exact exposed.
Qed.

Corollary template_partial_certified_declaration_exposure Γ (wfΓ : wf_local Σ Γ) i decl
 (selected : nth_error Γ i = Some decl)
 (head : template_head_task (Σ := Σ) (skipn (S i) Γ) decl.(decl_type)) na sa sb A B
 (product : head.(head_task_end) = tProd na sa sb A B)
 (primitive : (match template_primitive_red_extract _ head.(head_task_red) with
   | Some _ => true | None => false end) = true) :
 graph body (request_whnf (trans_local Γ) (trans (lift (S i) 0 decl.(decl_type))))
   (Some (trans (tProd na sa sb (lift (S i) 0 A) (lift (S i) 1 B)))).
Proof.
 destruct (template_primitive_red_extract _ head.(head_task_red)) as [trace|]; [|discriminate primitive].
 rw product in trace.
 exact (template_partial_declared_product_exposure Γ wfΓ i decl selected na sa sb A B trace).
Qed.

(** The actual application reader consumes the inferred declaration type.
    Neither its source caches nor a reconstructed annotated term is used. *)
Theorem template_partial_declared_application_reader Γ (wfΓ : wf_local Σ Γ) i decl
 (selected : nth_error Γ i = Some decl) na sa sb A B
 (trace : template_head_contractions Σ (skipn (S i) Γ) decl.(decl_type) (tProd na sa sb A B))
 cache_name cache_dom_sort cache_cod_sort cache_domain cache_codomain arg :
 graph body (request_infer (trans_local Γ)
   (trans (tApp cache_name cache_dom_sort cache_cod_sort cache_domain cache_codomain (tRel i) arg)))
   (Some (trans (subst0 [arg] (lift (S i) 1 B)))).
Proof.
 rw trans_subst.
 apply template_partial_infer_mkApp with (A := trans (lift (S i) 0 decl.(decl_type)))
   (na := na) (dom := trans (lift (S i) 0 A)).
 - exact (template_partial_infer_source_rel declarations universes (model := template_partial_local_model declarations universes) Γ i decl selected).
 - exact (template_partial_declared_product_exposure Γ wfΓ i decl selected _ _ _ _ _ trace).
Qed.

(** Neutral application comparison uses the runtime declaration's exposed
    domain, even if the right operand was certified in another presentation
    of the context. Its only remaining call compares the two arguments. *)
Theorem template_partial_declared_neutral_application Γ (wfΓ : wf_local Σ Γ) i decl
 (selected : nth_error Γ i = Some decl) na sa sb A B
 (trace : template_head_contractions Σ (skipn (S i) Γ) decl.(decl_type) (tProd na sa sb A B))
 a b answer
 (shortcut : template_partial_shortcut (Ast.tApp (Ast.tRel i) [trans a])
   (Ast.tApp (Ast.tRel i) [trans b]) = false)
 (arguments : graph body (request_compare (trans_local Γ) (trans (lift (S i) 0 A))
   (template_relevance_sort na.(binder_relevance)) (trans a) (trans b)) (Some answer)) :
 graph body (request_neutral (trans_local Γ)
   (Ast.tApp (Ast.tRel i) [trans a]) (Ast.tApp (Ast.tRel i) [trans b])) (Some answer).
Proof.
 assert (head_equal : graph body (request_neutral (trans_local Γ) (Ast.tRel i) (Ast.tRel i)) (Some true)).
 { assert (same : eqb_template_term (Ast.tRel i) (Ast.tRel i) = true).
   { destruct (eqb_template_term_spec (Ast.tRel i) (Ast.tRel i)); congruence. }
   apply orec_returns_graph.
   change (orec_returns body (TemplatePartial.neutral_step declarations universes
     (trans_local Γ) (Ast.tRel i) (Ast.tRel i)) (Some true)).
   cbn [TemplatePartial.neutral_step TemplatePartial.syntax TemplatePartial.action_bind orec_bind
     template_partial_shortcut].
   rw same. constructor. }
 apply orec_returns_graph.
 change (orec_returns body (TemplatePartial.neutral_step declarations universes (trans_local Γ)
   (Ast.tApp (Ast.tRel i) [trans a]) (Ast.tApp (Ast.tRel i) [trans b])) (Some answer)).
 cbn [TemplatePartial.neutral_step TemplatePartial.syntax TemplatePartial.action_bind orec_bind].
 rw shortcut. apply template_partial_and_true.
 - apply template_partial_neutral. exact head_equal.
 - eapply template_partial_bind.
   + apply template_partial_infer. exact (template_partial_infer_source_rel declarations universes (model := template_partial_local_model declarations universes) Γ i decl selected).
   + eapply template_partial_bind.
     * apply template_partial_head.
       exact (template_partial_declared_product_exposure Γ wfΓ i decl selected _ _ _ _ _ trace).
     * destruct answer.
       -- apply template_partial_and_true; [apply template_partial_compare; exact arguments|constructor].
       -- apply template_partial_and_false, template_partial_compare. exact arguments.
Qed.
End Lookup.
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
Import TemplateConversion TemplateConversionPartial TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress TemplateConversionPrincipalOrder TemplateConversionPartialProofs.TemplateConversionPartialTypes TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionContextOrder TemplateConversionPartialJoint TemplateConversionCertifiedReader TemplateConversionPartialTransport TemplateConversionPartialProofs.TemplateConversionPartialGraph TemplateConversionPartialProofs.TemplateConversionPartialProgress TemplateConversionFoundations.TemplateConversionContexts TemplateConversionOrigins.TemplateConversionOriginProgress TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionComparison PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder PartialFixpointGraph.
Import TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Measure.
Local Open Scope nat_scope.
Context {cf : checker_flags} {Σ : global_env_ext}.

Definition template_contextual_measure Γ nΓ (context : C.deep_context Σ [] Γ nΓ)
 (evidence : template_partial_evidence (Σ := Σ)) : template_partial_evidence (Σ := Σ) :=
 (pack_comparison_certificate context :: evidence.1, evidence.2).

(** Calls that preserve the context retain every existing strict decrease,
    including the syntax tie-break used by forced head frames. *)
Lemma template_contextual_keep Γ nΓ (context : C.deep_context Σ [] Γ nΓ) child parent :
 template_partial_evidence_lt child parent ->
 template_partial_evidence_lt (template_contextual_measure Γ nΓ context child)
   (template_contextual_measure Γ nΓ context parent).
Proof.
 intros [lower|[same lower]].
 - left. change (certified_derivation_size _ context + comparison_forest_size child.1 <
     certified_derivation_size _ context + comparison_forest_size parent.1). lia.
 - right. split; [|exact lower].
   change (certified_derivation_size _ context + comparison_forest_size child.1 =
     certified_derivation_size _ context + comparison_forest_size parent.1). now rw same.
Qed.

Definition template_contextual_extend Γ nΓ na sa A nA
 (context : C.deep_context Σ [] Γ nΓ) (domain : C.deep_type Σ Γ A nA sa) :
 C.deep_context Σ [] (Γ ,, vass na sa A)
   (nfCons (nfAssum na.(binder_relevance) sa nA) nΓ) :=
 C.dn_context_assum Σ [] Γ na sa A nΓ nA context
   (eq_rect Γ (fun Ξ => C.deep_type Σ Ξ A nA sa) domain ([] ,,, Γ)
     (eq_sym (app_context_nil_l Γ))).

Lemma template_contextual_extend_size Γ nΓ na sa A nA context domain :
 certified_derivation_size _ (template_contextual_extend Γ nΓ na sa A nA context domain) =
 Datatypes.S (certified_derivation_size _ context + certified_derivation_size _ domain).
Proof.
 assert (cast_size : forall Γ Δ (same : Γ = Δ) A nA sa (domain : C.deep_type Σ Γ A nA sa),
   certified_derivation_size _ (eq_rect Γ (fun Ξ => C.deep_type Σ Ξ A nA sa) domain Δ same) =
   certified_derivation_size _ domain).
 { intros Γ' Δ same. destruct same. reflexivity. }
 change (Datatypes.S (certified_derivation_size _ context +
   certified_derivation_size _ (eq_rect Γ (fun Ξ => C.deep_type Σ Ξ A nA sa)
     domain ([] ,,, Γ) (eq_sym (app_context_nil_l Γ)))) =
   Datatypes.S (certified_derivation_size _ context + certified_derivation_size _ domain)).
 now rw cast_size.
Qed.

(** Binder calls use the actual left domain. The right certificate remains
    in its own context; no conversion transport of its size is assumed. *)
Lemma template_contextual_product Γ nΓ Δ
 na sa sb A B S nA nB nb sc sd D E T nD nE
 (context : C.deep_context Σ [] Γ nΓ)
 (left_typed : typing Σ Γ (tProd na sa sb A B) (tSort S))
 (left_sort : normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true)
 (left_domain : C.deep_type Σ Γ A nA sa)
 (left_body : C.deep_type Σ (Γ ,, vass na sa A) B nB sb)
 (right_typed : typing Σ Δ (tProd nb sc sd D E) (tSort T))
 (right_sort : normal_sort_eqb Σ T (Sort.sort_of_product sc sd) = true)
 (right_domain : C.deep_type Σ Δ D nD sc)
 (right_body : C.deep_type Σ (Δ ,, vass nb sc D) E nE sd) :
 template_partial_evidence_lt
   (template_contextual_measure (Γ ,, vass na sa A) _
     (template_contextual_extend Γ nΓ na sa A nA context left_domain)
     ([pack_comparison_certificate left_body; pack_comparison_certificate right_body], 0))
   (template_contextual_measure Γ nΓ context
     ([pack_comparison_certificate (C.dn_type_prod Σ Γ na sa sb A B S nA nB
         left_typed left_sort left_domain left_body);
       pack_comparison_certificate (C.dn_type_prod Σ Δ nb sc sd D E T nD nE
         right_typed right_sort right_domain right_body)], 0)).
Proof.
 left.
 change (certified_derivation_size _
   (template_contextual_extend Γ nΓ na sa A nA context left_domain) +
   (certified_derivation_size _ left_body + (certified_derivation_size _ right_body + 0)) <
   certified_derivation_size _ context +
   (Datatypes.S (certified_derivation_size _ left_domain + certified_derivation_size _ left_body) +
    (Datatypes.S (certified_derivation_size _ right_domain + certified_derivation_size _ right_body) + 0))).
 rw template_contextual_extend_size. lia.
Qed.

Lemma template_contextual_product_domain Γ nΓ Δ
 na sa sb A B S nA nB nb sc sd D E T nD nE
 (context : C.deep_context Σ [] Γ nΓ)
 (left_typed : typing Σ Γ (tProd na sa sb A B) (tSort S))
 (left_sort : normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true)
 (left_domain : C.deep_type Σ Γ A nA sa)
 (left_body : C.deep_type Σ (Γ ,, vass na sa A) B nB sb)
 (right_typed : typing Σ Δ (tProd nb sc sd D E) (tSort T))
 (right_sort : normal_sort_eqb Σ T (Sort.sort_of_product sc sd) = true)
 (right_domain : C.deep_type Σ Δ D nD sc)
 (right_body : C.deep_type Σ (Δ ,, vass nb sc D) E nE sd) :
 template_partial_evidence_lt
   (template_contextual_measure Γ nΓ context
     ([pack_comparison_certificate left_domain; pack_comparison_certificate right_domain], 0))
   (template_contextual_measure Γ nΓ context
     ([pack_comparison_certificate (C.dn_type_prod Σ Γ na sa sb A B S nA nB
         left_typed left_sort left_domain left_body);
       pack_comparison_certificate (C.dn_type_prod Σ Δ nb sc sd D E T nD nE
         right_typed right_sort right_domain right_body)], 0)).
Proof.
 apply template_contextual_keep. left.
 change (certified_derivation_size _ left_domain + (certified_derivation_size _ right_domain + 0) <
   Datatypes.S (certified_derivation_size _ left_domain + certified_derivation_size _ left_body) +
    (Datatypes.S (certified_derivation_size _ right_domain + certified_derivation_size _ right_body) + 0)).
 lia.
Qed.

(** A declaration query runs in the complete runtime context. Renaming its
    retained prefix certificate preserves its size; no normalization is redone. *)
Lemma template_contextual_entry_select (wfΣ : wf Σ) Γ (wfΓ : wf_local Σ Γ)
 nΓ (context : C.deep_context Σ [] Γ nΓ)
 i decl (selected : nth_error Γ i = Some decl) evidence :
 {nPrefix : normal_form &
 {prefix : C.deep_context Σ [] (skipn (S i) Γ) nPrefix &
 {head : template_head_task (Σ := Σ) Γ (rename (lift_renaming (S i) 0) decl.(decl_type)) &
   (typing Σ Γ (rename (lift_renaming (S i) 0) decl.(decl_type)) (tSort decl.(decl_sort)) *
   template_partial_evidence_lt
     (template_contextual_measure (skipn (S i) Γ) nPrefix prefix
       (template_task_forest (task_head _ _ head), template_task_syntax (task_head _ _ head)))
     (template_contextual_measure Γ nΓ context evidence))%type}}}.
Proof.
 destruct (template_context_entry_prefix _ context i decl selected)
   as [nPrefix [prefix [n [entry lower]]]].
 destruct (template_retained_type_head _ entry) as [head smaller].
 assert (renaming : nren (Σ := Σ) ([] ,,, skipn (S i) Γ) Γ (lift_renaming (S i) 0)).
 { rw app_context_nil_l. exact (template_declaration_prefix_renaming Γ wfΓ i decl selected). }
 exists nPrefix, prefix, (template_head_task_rename wfΣ _ _ _ renaming _ head). split.
 - exact (nren_typing renaming (C.deep_type_has_type Σ _ _ _ _ entry)).
 - left.
   change (certified_derivation_size _ prefix + comparison_forest_size (template_task_forest (task_head _ _
     (template_head_task_rename wfΣ _ _ _ renaming _ head))) <
     certified_derivation_size _ context + comparison_forest_size evidence.1).
   rw template_task_forest_size.
   change (certified_derivation_size _ prefix +
     template_head_task_size (template_head_task_rename wfΣ _ _ _ renaming _ head) <
     certified_derivation_size _ context + comparison_forest_size evidence.1).
   rw template_head_task_rename_size. lia.
Qed.

End Measure.

Section ContextualJoint.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Variable comparison_progress : context -> template_partial_obligation (Σ := Σ) -> Prop.

Definition template_contextual_joint_core (reserve : context) (request : template_partial_obligation (Σ := Σ)) : Prop :=
 match request with
 | partial_evaluation task => template_partial_head_call_progress (declarations := declarations) (model := template_partial_local_model declarations universes) task
 | partial_comparison (simulation_types p) =>
     template_partial_type_agreement wfΣ hInj hNorm hComparison declarations p
 | _ => comparison_progress reserve request
 end.

(** The induction hypothesis may change the retained context. Its measure
    includes both that context certificate and the ordinary request evidence.
    All head-evaluation and principal-reader branches are discharged here. *)
Theorem template_contextual_joint_induction
 (step : forall Γ nΓ (context : C.deep_context Σ [] Γ nΓ) parent evidence,
   template_partial_comparison_branch parent -> template_partial_represents parent evidence ->
   (forall Δ nΔ (context' : C.deep_context Σ [] Δ nΔ) child residual,
     template_principal_represents child residual ->
     template_partial_evidence_lt (template_contextual_measure Δ nΔ context' residual)
       (template_contextual_measure Γ nΓ context evidence) ->
     template_principal_progress (declarations := declarations) universes
       (template_contextual_joint_core Δ) child) ->
   template_contextual_joint_core Γ parent) :
 forall Γ (wfΓ : wf_local Σ Γ) request,
   ∥ {evidence & template_principal_represents request evidence} ∥ ->
   template_principal_progress (declarations := declarations) universes
     (template_contextual_joint_core Γ) request.
Proof.
 assert (progress : forall total Γ nΓ (context : C.deep_context Σ [] Γ nΓ) request evidence,
   total = template_contextual_measure Γ nΓ context evidence ->
   template_principal_represents request evidence ->
   template_principal_progress (declarations := declarations) universes
     (template_contextual_joint_core Γ) request).
 { intro total. induction (template_partial_evidence_well_founded total)
     as [total accessible earlier].
   intros reserve nReserve context request evidence -> represented.
   assert (previous : forall Δ nΔ (context' : C.deep_context Σ [] Δ nΔ) child residual,
     template_principal_represents child residual ->
     template_partial_evidence_lt (template_contextual_measure Δ nΔ context' residual)
       (template_contextual_measure reserve nReserve context evidence) ->
     template_principal_progress (declarations := declarations) universes
       (template_contextual_joint_core Δ) child).
   { intros Δ nΔ context' child residual selected lower.
     exact (earlier _ lower Δ nΔ context' child residual eq_refl selected). }
   assert (keep : forall child residual, template_principal_represents child residual ->
     template_partial_evidence_lt residual evidence ->
     template_principal_progress (declarations := declarations) universes
       (template_contextual_joint_core reserve) child).
   { intros child residual selected lower.
     exact (previous reserve nReserve context child residual selected
       (template_contextual_keep _ _ context _ _ lower)). }
   destruct request as [parent|Γ f|Γ T args].
   - destruct parent as [request|task|Γ t u|Γ Δ t u].
     + exact (step reserve nReserve context (partial_comparison request) evidence I represented previous).
     + destruct task as [Γ t parent|Γ A B s parent|Γ t u A s parent].
       * cbn [template_principal_represents template_partial_represents] in represented. subst evidence.
         apply (template_partial_head_body wfΣ hInj hNorm hComparison translated (model := template_partial_local_model declarations universes)).
         intros child lower.
         apply (keep (principal_core (partial_evaluation child))
           (template_task_forest child, template_task_syntax child) eq_refl).
         unfold template_partial_evidence_lt. cbv beta iota zeta delta [fst snd].
         rw !template_task_forest_size. exact lower.
       * cbn [template_principal_represents template_partial_represents] in represented. subst evidence.
         destruct parent as [n m left right].
         pose (p := template_partial_guard_origin wfΣ Γ A B s s
           (sq (C.deep_type_has_type Σ _ _ _ _ left))
           (sq (C.deep_type_has_type Σ _ _ _ _ right))).
         assert (selected : template_principal_represents
           (principal_core (partial_comparison (simulation_types p)))
           ([pack_comparison_certificate left; pack_comparison_certificate right], 0)).
         { split; [apply template_partial_guard_represents|reflexivity]. }
         assert (lower : template_partial_evidence_lt
           ([pack_comparison_certificate left; pack_comparison_certificate right], 0)
           (template_task_forest (task_types Γ A B s
             {| type_task_left := left; type_task_right := right |}),
            template_task_syntax (task_types Γ A B s
             {| type_task_left := left; type_task_right := right |}))).
         { right. split; [reflexivity|].
           change (0 < size A + size B). destruct A; cbn [size]; lia. }
         pose proof (ready := keep _ _ selected lower).
         change (template_partial_type_agreement wfΣ hInj hNorm hComparison declarations p) in ready.
         unfold template_partial_type_agreement in ready.
         rw (template_partial_guard_answer wfΣ hInj hNorm hComparison
           Γ A B n m s s left right) in ready. exact ready.
       * exact I.
     + exact (step reserve nReserve context (partial_neutral Γ t u) evidence I represented previous).
     + exact (step reserve nReserve context (partial_neutral_between Γ Δ t u) evidence I represented previous).
   - cbn [template_principal_represents] in represented.
     destruct represented as [n [A [s [cert ->]]]].
     destruct (template_certified_neutral_reader wfΣ hNorm hInj translated universes Γ f n A s cert)
       as [T [source [typed [trace [[sorted smaller] read]]]]].
     exists T. split; [exact (sq (source, typed))|].
     apply (read ([pack_comparison_certificate cert], 0));
       [change (certified_derivation_size _ cert <= certified_derivation_size _ cert + 0); lia|].
     intros Δ U query lower u typedU.
     exact (keep (principal_core (partial_evaluation (task_head Δ U query))) _ eq_refl lower
       (tSort u) typedU).
   - cbn [template_principal_represents] in represented.
     destruct represented as [h [n [A [cert ->]]]].
     exists A. split; [exact (sq (template_certified_spine_source _ cert))|].
     apply (template_certified_spine_reader wfΣ hNorm hInj universes Γ h T args n A cert
       ([pack_comparison_certificate cert], 0));
       [change (certified_derivation_size _ cert <= certified_derivation_size _ cert + 0); lia|].
     intros Δ U query lower u typedU.
     exact (keep (principal_core (partial_evaluation (task_head Δ U query))) _ eq_refl lower
       (tSort u) typedU). }
 intros Γ wfΓ request [[evidence represented]].
 destruct (template_context_certificate wfΣ hNorm Γ wfΓ) as [nΓ context].
 exact (progress _ Γ nΓ context request evidence eq_refl represented).
Qed.

(** The variable reader's lifted type query is an actual smaller head call
    in the joint induction, for arbitrary retained reduction certificates. *)
Theorem template_contextual_declaration_head_progress Γ (wfΓ : wf_local Σ Γ)
 nΓ (context : C.deep_context Σ [] Γ nΓ)
 i decl (selected : nth_error Γ i = Some decl) evidence
 (earlier : forall Δ nΔ (context' : C.deep_context Σ [] Δ nΔ) child residual,
   template_principal_represents child residual ->
   template_partial_evidence_lt (template_contextual_measure Δ nΔ context' residual)
     (template_contextual_measure Γ nΓ context evidence) ->
   template_principal_progress (declarations := declarations) universes
     (template_contextual_joint_core Δ) child) :
 exists u, graph (TemplatePartial.step declarations universes)
   (request_whnf (trans_local Γ) (trans (lift (S i) 0 decl.(decl_type)))) (Some (trans u)).
Proof.
 destruct (template_contextual_entry_select wfΣ Γ wfΓ nΓ context i decl selected evidence)
   as [nPrefix [prefix [head [typed lower]]]].
 pose proof (ready := earlier (skipn (S i) Γ) nPrefix prefix
   (principal_core (partial_evaluation (task_head _ _ head)))
   (template_task_forest (task_head _ _ head), template_task_syntax (task_head _ _ head))
   eq_refl lower).
 change (template_partial_head_call_progress (declarations := declarations) (model := template_partial_local_model declarations universes) (task_head _ _ head)) in ready.
 exists head.(head_task_end). rw lift_rename.
 exact (ready (tSort decl.(decl_sort)) typed).
Qed.

End ContextualJoint.

Section TypeOrigins.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Definition template_contextual_types Γ Δ A B s r
 (left : ∥ typing Σ Γ A (tSort s) ∥) (right : ∥ typing Σ Δ B (tSort r) ∥)
 (contexts : ∥ conv_ctx Σ Γ Δ ∥) : template_type_origin (Σ := Σ) :=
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

Section Products.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Let body := TemplatePartial.step declarations universes.

Context Γ nΓ Δ na sa sb A B S nA nB nb sc sd D E T nD nE
 (context : C.deep_context Σ [] Γ nΓ)
 (left_typed : typing Σ Γ (tProd na sa sb A B) (tSort S))
 (left_sort : normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true)
 (left_domain : C.deep_type Σ Γ A nA sa)
 (left_body : C.deep_type Σ (Γ ,, vass na sa A) B nB sb)
 (right_typed : typing Σ Δ (tProd nb sc sd D E) (tSort T))
 (right_sort : normal_sort_eqb Σ T (Sort.sort_of_product sc sd) = true)
 (right_domain : C.deep_type Σ Δ D nD sc)
 (right_body : C.deep_type Σ (Δ ,, vass nb sc D) E nE sd).

Let parent :=
 ([pack_comparison_certificate (C.dn_type_prod Σ Γ na sa sb A B S nA nB
      left_typed left_sort left_domain left_body);
   pack_comparison_certificate (C.dn_type_prod Σ Δ nb sc sd D E T nD nE
      right_typed right_sort right_domain right_body)], 0).

(** The only recursive premises are instances of the contextual joint
    induction hypothesis. The codomain call retains the domain in its context
    evidence and executes both operands in the left extended context. *)
Theorem template_contextual_products_agreement
 (contexts : ∥ conv_ctx Σ Γ Δ ∥)
 (earlier : forall reserve nReserve (context' : C.deep_context Σ [] reserve nReserve) p residual,
   template_principal_represents (principal_core (partial_comparison (simulation_types p))) residual ->
   template_partial_evidence_lt (template_contextual_measure reserve nReserve context' residual)
     (template_contextual_measure Γ nΓ context parent) ->
   template_partial_type_agreement wfΣ hInj hNorm hComparison declarations p)
 (shortcut : template_partial_shortcut (trans (tProd na sa sb A B))
   (trans (tProd nb sc sd D E)) = false) :
 template_partial_type_agreement wfΣ hInj hNorm hComparison declarations
   (template_contextual_types wfΣ Γ Δ (tProd na sa sb A B) (tProd nb sc sd D E) S T
     (sq left_typed) (sq right_typed) contexts).
Proof.
 pose (products := template_contextual_types wfΣ Γ Δ (tProd na sa sb A B) (tProd nb sc sd D E) S T
     (sq left_typed) (sq right_typed) contexts).
 pose proof (template_type_origin_right_common wfΣ products) as [right_common_product].
 pose proof (parts := template_products_conversion_iff wfΣ hInj hNorm left_typed right_common_product).
 change (graph body (request_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (tProd na sa sb A B)) (trans (tProd nb sc sd D E)))
   (Some (conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison products)))).
 destruct (eqb na.(binder_relevance) nb.(binder_relevance)) eqn:binders.
 2: {
   assert (rejected : conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison products) = false).
   { destruct (template_type_origin_decide wfΣ hInj hNorm hComparison products) as [yes|error no];
       [|reflexivity].
     destruct (proj1 parts yes) as [same _].
     change (na.(binder_relevance) = nb.(binder_relevance)) in same.
     rw same ReflectEq.eqb_refl in binders. discriminate binders. }
   rw rejected. apply template_partial_compare_products; [exact shortcut|]. rw binders. constructor. }
 pose proof (ReflectEq.eqb_eq _ _ binders) as annots.
   pose (domain_request := template_contextual_types wfΣ Γ Δ A D sa sc
     (sq (C.deep_type_has_type Σ _ _ _ _ left_domain))
     (sq (C.deep_type_has_type Σ _ _ _ _ right_domain)) contexts).
   pose proof (domain_graph := earlier Γ nΓ context domain_request
     ([pack_comparison_certificate left_domain; pack_comparison_certificate right_domain], 0)
     (template_contextual_types_represents wfΣ _ _ _ _ _ _ _ _ left_domain right_domain contexts)
     (template_contextual_product_domain Γ nΓ Δ na sa sb A B S nA nB nb sc sd D E T nD nE
       context left_typed left_sort left_domain left_body right_typed right_sort right_domain right_body)).
   unfold template_partial_type_agreement in domain_graph.
   destruct (template_type_origin_decide wfΣ hInj hNorm hComparison domain_request)
     as [domains|error rejected] eqn:decision.
   2: {
     assert (rejected_product : conversion_answer
       (template_type_origin_decide wfΣ hInj hNorm hComparison products) = false).
     { destruct (template_type_origin_decide wfΣ hInj hNorm hComparison products) as [yes|err no];
         [|reflexivity].
       exfalso. apply rejected. exact (proj1 (proj2 (proj1 parts yes))). }
     rw rejected_product. apply template_partial_compare_products; [exact shortcut|].
     rw binders. apply template_partial_and_false, template_partial_compare. exact domain_graph. }
   assert (right_common : ∥ typing Σ Γ D (tSort sa) ∥).
   { destruct domains as [converted]. exact (sq (cumul_typing wfΣ _ Conv _ _ _ converted).2). }
   assert (sortsA : compare_sort Σ Conv sa sc).
   { destruct right_common as [at_left].
     pose proof (template_type_origin_right_common wfΣ domain_request) as [at_right].
     exact (sort_of_type_unique wfΣ hNorm hInj at_left at_right). }
   pose (body_contexts := origin_contexts_vass Γ Δ na nb sa sc A D contexts
     annots sortsA domains right_common).
   pose (body_request := template_contextual_types wfΣ (Γ ,, vass na sa A) (Δ ,, vass nb sc D) B E sb sd
     (sq (C.deep_type_has_type Σ _ _ _ _ left_body))
     (sq (C.deep_type_has_type Σ _ _ _ _ right_body)) body_contexts).
   pose proof (body_graph := earlier (Γ ,, vass na sa A) _
     (template_contextual_extend Γ nΓ na sa A nA context left_domain) body_request
     ([pack_comparison_certificate left_body; pack_comparison_certificate right_body], 0)
     (template_contextual_types_represents wfΣ _ _ _ _ _ _ _ _ left_body right_body body_contexts)
     (template_contextual_product Γ nΓ Δ na sa sb A B S nA nB nb sc sd D E T nD nE
       context left_typed left_sort left_domain left_body right_typed right_sort right_domain right_body)).
   unfold template_partial_type_agreement in body_graph.
   assert (same_answer : conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison products) =
     conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison body_request)).
   { destruct (template_type_origin_decide wfΣ hInj hNorm hComparison products) as [yes|error no];
     destruct (template_type_origin_decide wfΣ hInj hNorm hComparison body_request) as [body_yes|err body_no];
       try reflexivity.
     - exfalso. apply body_no. exact (proj2 (proj2 (proj1 parts yes))).
     - exfalso. apply no. apply (proj2 parts). exact (conj annots (conj domains body_yes)). }
   rw same_answer. apply template_partial_compare_products; [exact shortcut|]. rw binders.
   apply template_partial_and_true.
   + apply template_partial_compare. exact domain_graph.
   + apply template_partial_compare. rw -(trans_local_assumption na sa A Γ). exact body_graph.
Qed.

Corollary template_contextual_products_progress
 (contexts : ∥ conv_ctx Σ Γ Δ ∥)
 (earlier : forall reserve nReserve (context' : C.deep_context Σ [] reserve nReserve) p residual,
   template_principal_represents (principal_core (partial_comparison (simulation_types p))) residual ->
   template_partial_evidence_lt (template_contextual_measure reserve nReserve context' residual)
     (template_contextual_measure Γ nΓ context parent) ->
   template_partial_type_agreement wfΣ hInj hNorm hComparison declarations p) :
 exists answer, graph body (request_compare (trans_local Γ)
   (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (tProd na sa sb A B)) (trans (tProd nb sc sd D E))) (Some answer).
Proof.
 destruct (template_partial_shortcut (trans (tProd na sa sb A B))
   (trans (tProd nb sc sd D E))) eqn:shortcut.
 - exists true. apply template_partial_compare_shortcut. exact shortcut.
 - pose proof (ready := template_contextual_products_agreement contexts earlier shortcut).
   exists (conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison
     (template_contextual_types wfΣ Γ Δ (tProd na sa sb A B) (tProd nb sc sd D E) S T
       (sq left_typed) (sq right_typed) contexts))).
   exact ready.
Qed.
End Products.
End TemplateConversionContextualJoint.

Export TemplateConversionPrincipalReaderOrder TemplateConversionPrincipalSources TemplateConversionCertifiedReader TemplateConversionContextOrder TemplateConversionOriginPrefixes TemplateConversionPrincipalEta TemplateConversionPrincipalOrder TemplateConversionPartialJoint TemplateConversionPartialTransport TemplateConversionContextualJoint.
