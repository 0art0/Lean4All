(* Distributed under the terms of the MIT license. *)
(** Application progress from the inferred product retained by the neutral
    certificate. Declaration heads have an exact reader and a retained trace
    from that declaration's type to the product used for its argument. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionCorrectness TemplateConversionVariables
  TemplateConversionEnvironment TemplateConversionPositive TemplateConversionRank
  TemplateConversionRankProgress TemplateConversionInference
  PCUICCertifiedComparisonOrder TemplateMetadataCompleteness TemplateFixpointCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_declared_head (t : term) : Prop :=
  match t with tRel _ | tConst _ _ => True | _ => False end.

(** These are precisely the neutral spines whose reader starts at a local
    variable or a declared constant and only exposes product types. *)
Fixpoint template_declared_spine (t : term) : Prop :=
  match t with
  | tRel _ | tConst _ _ => True
  | tApp _ _ _ _ _ f _ => template_declared_spine f
  | _ => False
  end.

Lemma template_declared_spine_head t :
  template_declared_spine t -> template_declared_head (head t).
Proof.
  induction t; cbn [template_declared_spine head template_declared_head];
    intro spine; try contradiction; try exact I.
  change (template_declared_head (head (mkApp (mk_app_annot na sA sB t1 t2 t4) t3))).
  rw head_tapp. exact (IHt3 spine).
Qed.

Definition template_declared_application_head (n : normal_form) : option term :=
  match n with
  | nfApp _ _ _ (nfRel i) _ _ _ => Some (tRel i)
  | nfApp _ _ _ (nfConst kn inst) _ _ _ => option_map (tConst kn) (read_normal_instance inst)
  | _ => None
  end.

Lemma template_declared_application_neutral n i :
  template_declared_application_head n = Some i -> neutral_nf n = true.
Proof.
  destruct n; cbn [template_declared_application_head neutral_nf]; intro found; try discriminate.
  destruct n1; try discriminate found; reflexivity.
Qed.

Definition template_declared_application_pair n m :
  option (sigT (fun index : term => (template_declared_application_head n = Some index) *
    (template_declared_application_head m = Some index))).
Proof.
  destruct (template_declared_application_head n) as [i|] eqn:left; [|exact None].
  destruct (template_declared_application_head m) as [j|] eqn:right; [|exact None].
  destruct (eq_dec i j) as [same|different]; [subst j|exact None].
  exact (Some (existT _ i (eq_refl, eq_refl))).
Defined.

Record template_declared_application (index : term) (t : term) : Type := {
  application_name : aname;
  application_domain_sort : sort;
  application_codomain_sort : sort;
  application_domain : term;
  application_codomain : term;
  application_argument : term;
  application_equation : t = tApp application_name application_domain_sort
    application_codomain_sort application_domain application_codomain
    index application_argument
}.

Lemma template_compare_neutral_reflexive declarations universes fuel Γ t :
  template_compare_neutral declarations universes fuel Γ t t = Some true.
Proof.
  destruct fuel; cbn [template_compare_neutral]; now rw template_syntax_equal_refl.
Qed.

Lemma template_declared_head_application f na sa sb dom cod a : template_declared_head f ->
  trans (tApp na sa sb dom cod f a) = Ast.tApp (trans f) [trans a].
Proof. destruct f; cbn [template_declared_head]; intro atomic; try contradiction; reflexivity. Qed.

Section RetainedInference.
Context {cf : checker_flags} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

Inductive template_declared_head_type (Γ : context) : term -> term -> Type :=
| declared_head_rel i d : nth_error Γ i = Some d ->
    template_declared_head_type Γ (tRel i) (lift0 (S i) d.(decl_type))
| declared_head_const kn inst cb : declared_constant Σ kn cb ->
    template_declared_head_type Γ (tConst kn inst) cb.(cst_type)@[inst].
Derive Signature for template_declared_head_type.

Definition template_compose_red_size_statement j (first : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_red Γ t u => fun first => forall v (second : C.whred Σ Γ u v),
      ∑ combined : C.whred Σ Γ t v, csize combined + 1 <= csize first + csize second
  | _ => fun _ => unit
  end first.

Lemma template_compose_red_size j (first : C.certified_derivation Σ j) :
  template_compose_red_size_statement j first.
Proof.
  induction first; cbn [template_compose_red_size_statement] in *; try exact tt.
  - intros v second. exists second. change (csize second + 1 <= 1 + csize second). lia.
  - intros w second. destruct (IHfirst2 w second) as [tail smaller].
    exists (C.dn_red_step Σ Γ t u w first1 tail).
    change (S (csize first1 + csize tail) + 1 <= S (csize first1 + csize first2) + csize second). lia.
Qed.

Lemma template_declared_head_not_fix_spine ds idx args :
  template_declared_head (mkApps (tFix ds idx) args) -> False.
Proof.
  intro atomic. destruct (mkApps_shape (tFix ds idx) args) as [at_head|app].
  - rw at_head in atomic. exact atomic.
  - destruct (mkApps (tFix ds idx) args); cbn [template_declared_head] in atomic;
      try contradiction; discriminate app.
Qed.

Definition template_declared_head_trace_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_neutral Γ f _ A s => fun cert => template_declared_head f ->
      ∑ T, ∑ red : C.whred Σ Γ T A,
        (template_declared_head_type Γ f T * typing Σ Γ T (tSort s)) * (csize red < csize cert)
  | _ => fun _ => unit
  end cert.

Lemma template_declared_head_trace j (cert : C.certified_derivation Σ j) :
  template_declared_head_trace_statement j cert.
Proof.
  induction cert; cbn [template_declared_head_trace_statement] in *; try exact tt.
  all: intro atomic; cbn [template_declared_head] in atomic; try contradiction.
  - exists (lift0 (S i) decl.(decl_type)), (C.dn_red_refl Σ Γ _).
    split; [split; [now constructor|exact t]|].
    change (1 < S (csize cert)). pose proof (certified_derivation_size_positive _ cert). lia.
  - exists decl.(cst_type)@[u], (C.dn_red_refl Σ Γ _).
    split; [split; [now constructor|exact t0]|].
    change (1 < S (csize cert)). pose proof (certified_derivation_size_positive _ cert). lia.
  - exfalso. exact (template_declared_head_not_fix_spine _ _ _ atomic).
  - destruct (IHcert1 atomic) as [T [prefix [[declared sorted] smaller]]].
    unfold C.deep_red_type in cert2. depelim cert2.
    destruct (template_compose_red_size _ prefix _ cert2_1) as [combined bounded].
    exists T, combined. split; [exact (declared, sorted)|].
    change (csize combined < S (csize cert1 + S (csize cert2_1 + csize cert2_2))). lia.
Qed.

Record template_application_certificates Γ f a : Type := {
  app_certificate_name : aname;
  app_certificate_domain_sort : sort;
  app_certificate_codomain_sort : sort;
  app_certificate_domain : term;
  app_certificate_codomain : term;
  app_certificate_head_sort : sort;
  app_certificate_head_form : normal_form;
  app_certificate_argument_form : normal_form;
  app_certificate_domain_form : normal_form;
  app_certificate_product_form : normal_form;
  app_certificate_head : C.deep_neutral Σ Γ f app_certificate_head_form
    (tProd app_certificate_name app_certificate_domain_sort app_certificate_codomain_sort
      app_certificate_domain app_certificate_codomain) app_certificate_head_sort;
  app_certificate_argument : C.deep_normal Σ Γ a app_certificate_argument_form
    app_certificate_domain app_certificate_domain_form app_certificate_domain_sort;
  app_certificate_product : C.deep_type Σ Γ
    (tProd app_certificate_name app_certificate_domain_sort app_certificate_codomain_sort
      app_certificate_domain app_certificate_codomain) app_certificate_product_form app_certificate_head_sort
}.
Arguments app_certificate_head {Γ f a} _.
Arguments app_certificate_argument {Γ f a} _.
Arguments app_certificate_product {Γ f a} _.

Definition template_retained_declared_application_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_neutral Γ t _ _ _ => fun cert => forall na sa sb dom cod f a,
      t = tApp na sa sb dom cod f a -> template_declared_head f ->
      ∑ view : template_application_certificates Γ f a,
        csize view.(app_certificate_head) + csize view.(app_certificate_argument) < csize cert
  | _ => fun _ => unit
  end cert.

Lemma template_retained_declared_application j (cert : C.certified_derivation Σ j) :
  template_retained_declared_application_statement j cert.
Proof.
  induction cert; cbn [template_retained_declared_application_statement] in *; try exact tt.
  all: intros na0 sa0 sb0 dom cod f0 arg0 same atomic; try discriminate same.
  - noconf same.
    pose (view := ({| app_certificate_head := cert2;
      app_certificate_argument := cert7; app_certificate_product := cert6 |} :
      template_application_certificates Γ f a)).
    exists view. change (csize cert2 + csize cert7 <
      Datatypes.S (csize cert1 + csize cert2 + csize cert3 + csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia.
  - exfalso. pose proof (f_equal head same) as heads.
    change (head (mkApps (tFix mfix idx) args) =
      head (mkApp (mk_app_annot na0 sa0 sb0 dom cod arg0) f0)) in heads.
    rw head_mkApps head_tapp in heads.
    destruct f0; cbn [template_declared_head] in atomic; try contradiction; discriminate heads.
  - destruct (IHcert1 na0 sa0 sb0 dom cod f0 arg0 same atomic) as [view smaller].
    exists view. change (csize view.(app_certificate_head) + csize view.(app_certificate_argument) <
      S (csize cert1 + csize cert2)). lia.
Qed.

Definition template_neutral_rel_source_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_neutral _ t n _ _ => forall i, n = nfRel i -> t = tRel i
  | _ => unit
  end.

Lemma template_neutral_rel_source j (cert : C.certified_derivation Σ j) :
  template_neutral_rel_source_statement j.
Proof.
  induction cert; cbn [template_neutral_rel_source_statement] in *; try exact tt.
  all: intros index shape; try discriminate shape.
  - injection shape as <-. reflexivity.
  - exact (IHcert1 index shape).
Qed.

Definition template_neutral_declared_source_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_neutral _ t n _ _ => forall f, normal_atom n = Some f ->
      template_declared_head f -> t = f
  | _ => unit
  end.

Lemma template_neutral_declared_source j (cert : C.certified_derivation Σ j) :
  template_neutral_declared_source_statement j.
Proof.
  induction cert; cbn [template_neutral_declared_source_statement] in *; try exact tt.
  all: intros atom_head found atomic; cbn [normal_atom] in found; try discriminate found.
  - injection found as <-. reflexivity.
  - rw read_normal_instance_encode in found. injection found as <-. reflexivity.
  - exact (IHcert1 atom_head found atomic).
Qed.

Definition template_neutral_declared_application_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_neutral _ t n _ _ => forall f,
      template_declared_application_head n = Some f ->
      (template_declared_head f * template_declared_application f t)
  | _ => unit
  end.

Lemma template_neutral_declared_application j (cert : C.certified_derivation Σ j) :
  template_neutral_declared_application_statement j.
Proof.
  induction cert; cbn [template_neutral_declared_application_statement] in *; try exact tt.
  all: intros index shape; try discriminate shape.
  - destruct nf; cbn [template_declared_application_head] in shape; try discriminate shape.
    + injection shape as <-.
      pose proof (source := template_neutral_rel_source _ cert2 _ eq_refl).
      subst f. exact (I, {| application_equation := eq_refl |}).
    + destruct (read_normal_instance nf) as [inst|] eqn:decoded; try discriminate shape.
      injection shape as <-.
      assert (source : f = tConst name inst).
      { eapply (template_neutral_declared_source _ cert2); [|exact I].
        cbn [normal_atom]. now rw decoded. }
      subst f. exact (I, {| application_equation := eq_refl |}).
  - exact (IHcert1 index shape).
Qed.

Definition template_retained_neutral_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_type_whnf Γ t n _ | C.nj_normal_whnf Γ t n _ _ _ => fun cert => neutral_nf n = true ->
      ∑ T s, ∑ inner : C.deep_neutral Σ Γ t n T s, csize inner < csize cert
  | _ => fun _ => unit
  end cert.

Lemma template_retained_neutral j (cert : C.certified_derivation Σ j) :
  template_retained_neutral_statement j cert.
Proof.
  induction cert; cbn [template_retained_neutral_statement] in *; try exact tt.
  all: intro neutral; cbn [neutral_nf] in neutral; try discriminate neutral.
  - exists (tSort s'), S, cert2. change (csize cert2 < Datatypes.S (csize cert1 + csize cert2)). lia.
  - exists A', s', cert2. change (csize cert2 < Datatypes.S (csize cert1 + csize cert2 + csize cert3)). lia.
Qed.

End RetainedInference.

Arguments app_certificate_head {cf Σ Γ f a} _.
Arguments app_certificate_argument {cf Σ Γ f a} _.
Arguments app_certificate_product {cf Σ Γ f a} _.

Section ExactReader.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_declared_head_type_unique Γ f T U
  (left : template_declared_head_type (Σ := Σ) Γ f T)
  (right : template_declared_head_type (Σ := Σ) Γ f U) : T = U.
Proof.
  destruct left; depelim right.
  - rw e in e0. injection e0 as <-. reflexivity.
  - pose proof (same := declared_constant_inj _ _
      (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
      (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d0)).
    now subst cb0.
Qed.

Lemma template_declared_head_reader universes Γ f T
  (declared : template_declared_head_type (Σ := Σ) Γ f T) :
  eventually (fun fuel => template_infer declarations universes fuel
    (trans_local Γ) (trans f) = Some (trans T)).
Proof.
  destruct declared.
  - exists 1. intros [|fuel] enough; [lia|]. now apply template_infer_trans_rel.
  - exists 1. intros [|fuel] enough; [lia|].
    exact (template_infer_trans_constant wfΣ translated universes fuel Γ kn inst cb d).
Qed.
End ExactReader.

Section RawApplication.
Context (declarations : Ast.Env.global_declarations) (constraints : UnivConstraintSet.t).
Local Abbreviation universes := (template_constraint_universes constraints).

Lemma template_single_application_neutral_progress Γ f a b T na dom cod :
  eventually (fun fuel => template_infer declarations universes fuel Γ f = Some T) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ T = Some (Ast.tProd na dom cod)) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ dom
      (template_relevance_sort na.(binder_relevance)) a b = Some answer) ->
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations universes fuel Γ (Ast.tApp f [a]) (Ast.tApp f [b]) = Some answer).
Proof.
  intros reader head argument.
  destruct (eventually_pair _ _ reader (eventually_pair _ _ head argument)) as [bound complete].
  exists (S bound). intros [|fuel] enough; [lia|].
  destruct (complete fuel ltac:(lia)) as [read [exposed [answer computed]]].
  cbn [template_compare_neutral].
  destruct (TemplateSyntacticComparison.template_syntax_equal (S fuel) _ _);
    [exists true; reflexivity|].
  rw (template_compare_neutral_reflexive declarations universes fuel Γ f).
  change (∑ result, (match template_infer declarations universes fuel Γ f with
    | Some ftype => match template_whnf declarations universes fuel Γ ftype with
      | Some (Ast.tProd name domain _) => template_and
          (template_compare_with fuel (template_compare_worker declarations universes fuel)
            Γ domain (template_relevance_sort name.(binder_relevance)) a b)
          (fun _ => Some true)
      | _ => None end
    | None => None end) = Some result).
  rw read exposed.
  unfold isconv_template_direct, template_compare in computed.
  rw computed. destruct answer; eexists; reflexivity.
Qed.
End RawApplication.

Section RankedApplication.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation progress := (template_task_progress (cf := cf) (Σ := Σ) (declarations := declarations)).

Definition template_declared_spine_reader_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_neutral Γ f _ A s => fun cert => forall parent : template_task (Σ := Σ),
      csize cert <= template_task_certificate parent ->
      (forall child, template_task_lt child parent -> progress child) ->
      template_declared_spine f ->
      ∑ T, ∑ red : C.whred Σ Γ T A,
        (typing Σ Γ T (tSort s) * (csize red < csize cert)) *
        eventually (fun fuel => template_infer declarations universes fuel
          (trans_local Γ) (trans f) = Some (trans T))
  | _ => fun _ => unit
  end cert.

(** Every product query made while reading a declaration-headed spine is
    bounded by an existing head certificate. The reader's result may differ
    from the assigned type; the retained trace records that difference. *)
Theorem template_declared_spine_reader j (cert : C.certified_derivation Σ j) :
  template_declared_spine_reader_statement j cert.
Proof.
  induction cert; cbn [template_declared_spine_reader_statement] in *; try exact tt.
  all: intros parent bounded earlier spine; cbn [template_declared_spine] in spine; try contradiction.
  - exists (lift0 (S i) decl.(decl_type)), (C.dn_red_refl Σ Γ _).
    split; [split; [exact t|]|].
    + change (1 < S (csize cert)). pose proof (certified_derivation_size_positive _ cert). lia.
    + exact (template_declared_head_reader wfΣ translated universes Γ _ _ (declared_head_rel Γ i decl e)).
  - exists decl.(cst_type)@[u], (C.dn_red_refl Σ Γ _).
    split; [split; [exact t0|]|].
    + change (1 < S (csize cert)). pose proof (certified_derivation_size_positive _ cert). lia.
    + exact (template_declared_head_reader wfΣ translated universes Γ _ _ (declared_head_const Γ _ u decl d)).
  - assert (smaller : csize cert2 < template_task_certificate parent).
    { eapply Nat.lt_le_trans; [|exact bounded].
      change (csize cert2 < Datatypes.S (csize cert1 + csize cert2 + csize cert3 +
        csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia. }
    destruct (IHcert2 parent (Nat.lt_le_incl _ _ smaller) earlier spine)
      as [T [trace [[sorted trace_smaller] read]]].
    pose (query := ({| head_task_end := tProd na' sA' sB' A' B'; head_task_red := trace;
      head_task_stop := C.dn_whnf_prod Σ Γ na' sA' sB' A' B' |} : template_head_task (Σ := Σ) Γ T)).
    assert (query_smaller : template_task_lt (task_head Γ T query) parent).
    { left. change (csize trace + 1 < template_task_certificate parent). lia. }
    pose proof (exposed := earlier _ query_smaller _ sorted).
    exists (subst0 [a] B'), (C.dn_red_refl Σ Γ _). split; [split; [exact t0|]|].
    + change (1 < Datatypes.S (csize cert1 + csize cert2 + csize cert3 +
        csize cert4 + csize cert5 + csize cert6 + csize cert7)).
      pose proof (certified_derivation_size_positive _ cert1). lia.
    + destruct (eventually_pair _ _ read exposed) as [bound complete].
      exists (Datatypes.S bound). intros [|fuel] enough; [lia|].
      apply (@template_infer_trans_application declarations universes fuel Γ na sA sB A B f a T na' sA' sB' A' B').
      * destruct (Ast.isApp (trans f)).
        -- exact (complete (Datatypes.S fuel) ltac:(lia)).1.
        -- exact (complete fuel ltac:(lia)).1.
      * exact (complete fuel ltac:(lia)).2.
  - exfalso. pose proof (atomic := template_declared_spine_head _ spine).
    rw head_mkApps in atomic. exact atomic.
  - assert (smaller : csize cert1 <= template_task_certificate parent).
    { eapply Nat.le_trans; [|exact bounded]. change (csize cert1 <= S (csize cert1 + csize cert2)). lia. }
    destruct (IHcert1 parent smaller earlier spine) as [T [prefix [[sorted lower] read]]].
    unfold C.deep_red_type in cert2. depelim cert2.
    destruct (template_compose_red_size _ prefix _ cert2_1) as [combined combined_size].
    exists T, combined. split; [split; [exact sorted|]|exact read].
    change (csize combined < S (csize cert1 + S (csize cert2_1 + csize cert2_2))). lia.
Qed.

(** The comparison's type query and argument query both lie below its
    caller. Product agreement follows from the two retained traces of the
    same declaration type, rather than choosing a fresh normalization. *)
Theorem template_ranked_declared_application (parent : template_task (Σ := Σ)) Γ
  na sa sb A B nb sc sd D E f a b n m T U s r
  (left : C.deep_neutral Σ Γ (tApp na sa sb A B f a) n T s)
  (right : C.deep_neutral Σ Γ (tApp nb sc sd D E f b) m U r)
  (atomic : template_declared_head f)
  (bounded : csize left + csize right <= template_task_certificate parent)
  (earlier : forall child, template_task_lt child parent -> progress child) :
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations universes fuel (trans_local Γ)
      (trans (tApp na sa sb A B f a)) (trans (tApp nb sc sd D E f b)) = Some answer).
Proof.
  destruct (template_retained_declared_application _ left na sa sb A B f a eq_refl atomic)
    as [left_data smaller_left].
  destruct (template_retained_declared_application _ right nb sc sd D E f b eq_refl atomic)
    as [right_data smaller_right].
  destruct left_data as [nameL saL sbL domL codL sortL nfL arg_formL dom_formL prod_formL headL argL prodL].
  destruct right_data as [nameR saR sbR domR codR sortR nfR arg_formR dom_formR prod_formR headR argR prodR].
  cbn [app_certificate_head app_certificate_argument] in smaller_left, smaller_right.
  destruct (template_declared_head_trace _ headL atomic)
    as [TL [traceL [[declaredL sortedL] trace_smallerL]]].
  destruct (template_declared_head_trace _ headR atomic)
    as [TR [traceR [[declaredR sortedR] trace_smallerR]]].
  pose proof (same_type := template_declared_head_type_unique wfΣ Γ f TL TR declaredL declaredR).
  subst TR.
  pose proof (same_product := whnf_reduct_unique wfΣ hNorm hInj traceL
    (C.dn_whnf_prod Σ Γ nameL saL sbL domL codL) traceR
    (C.dn_whnf_prod Σ Γ nameR saR sbR domR codR)).
  injection same_product as names domainsorts codomainsorts domains codomains.
  subst nameR saR sbR domR codR.
  pose (head_task := ({| head_task_end := tProd nameL saL sbL domL codL;
    head_task_red := traceL; head_task_stop := C.dn_whnf_prod Σ Γ nameL saL sbL domL codL |} :
    template_head_task (Σ := Σ) Γ TL)).
  assert (head_smaller : template_task_lt (task_head Γ TL head_task) parent).
  { left. change (csize traceL + 1 < template_task_certificate parent).
    rw Nat.add_1_r. eapply Nat.le_lt_trans; [exact trace_smallerL|].
    eapply Nat.le_lt_trans; [apply Nat.le_add_r|].
    eapply Nat.lt_le_trans; [exact smaller_left|].
    eapply Nat.le_trans; [apply Nat.le_add_r|exact bounded]. }
  pose proof (head_progress := earlier _ head_smaller _ sortedL).
  pose (arguments := ({| value_task_left := argL; value_task_right := argR |} :
    template_value_task (Σ := Σ) Γ a b domL saL)).
  assert (arguments_smaller : template_task_lt (task_values Γ a b domL saL arguments) parent).
  { left. change (csize argL + csize argR < template_task_certificate parent).
    eapply Nat.lt_le_trans; [|exact bounded]. apply Nat.add_lt_mono.
    - eapply Nat.le_lt_trans; [apply Nat.le_add_l|exact smaller_left].
    - eapply Nat.le_lt_trans; [apply Nat.le_add_l|exact smaller_right]. }
  pose proof (arguments_progress := earlier _ arguments_smaller).
  pose proof (product_sorted := C.deep_type_has_type Σ _ _ _ _ prodL).
  pose proof (relevance := template_binder_relevance_sort (inversion_tProd product_sorted).1).
  rw (template_declared_head_application f na sa sb A B a atomic)
    (template_declared_head_application f nb sc sd D E b atomic).
  eapply (template_single_application_neutral_progress declarations Σ (trans_local Γ)
    (trans f) (trans a) (trans b) (trans TL) nameL (trans domL) (trans codL)).
  - exact (template_declared_head_reader wfΣ translated universes Γ f TL declaredL).
  - exact head_progress.
  - destruct arguments_progress as [bound complete]. exists bound. intros fuel enough.
    destruct (complete fuel enough) as [answer computed]. exists answer.
    unfold isconv_template_direct, template_compare in computed |- *.
    rw (template_compare_relevance_only declarations universes fuel _ _
      (template_relevance_sort nameL.(binder_relevance)) saL _ _ relevance).
    exact computed.
Qed.

Theorem template_ranked_atomic_application (parent : template_task (Σ := Σ)) Γ t u n m T U s r
  (left : C.deep_neutral Σ Γ t n T s) (right : C.deep_neutral Σ Γ u m U r) index
  (left_index : template_declared_application_head n = Some index)
  (right_index : template_declared_application_head m = Some index)
  (bounded : csize left + csize right <= template_task_certificate parent)
  (earlier : forall child, template_task_lt child parent -> progress child) :
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations universes fuel (trans_local Γ) (trans t) (trans u) = Some answer).
Proof.
  destruct (template_neutral_declared_application _ left index left_index)
    as [atomic [na sa sb A B a same_left]].
  destruct (template_neutral_declared_application _ right index right_index)
    as [_ [nb sc sd D E b same_right]]. subst t u.
  exact (template_ranked_declared_application parent Γ na sa sb A B nb sc sd D E
    index a b n m T U s r left right atomic bounded earlier).
Qed.
End RankedApplication.
