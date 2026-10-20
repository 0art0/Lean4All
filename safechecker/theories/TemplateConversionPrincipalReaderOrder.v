(* Distributed under the terms of the MIT license. *)
(** Principal readers use the same certificate order as head evaluation and
    singleton guards, following inferred types through applications and projections. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv
 PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComplete PCUICComputationalNormalSound PCUICNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder
 TemplateConversionRank TemplateConversionApplicationProgress TemplateConversionPartial
 TemplateConversionPartialInference TemplateConversionPartialReader
 TemplateConversionPartialReaderProgress TemplateConversionPartialOrder PartialFixpointGraph
 TemplateConversionTwoContextsOrder TemplateConversionCase TemplateConversionEnvironment
 TemplateConversionInference TemplateConversionInferenceSoundness.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect Lia.
From Equations Require Import Equations.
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
