(* Distributed under the terms of the MIT license. *)
(** A reduction-height order for weak-head evaluation and forced subterms. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICSize PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComplete PCUICNormalComparisonInduction.
From Stdlib Require Import ssreflect ssrbool Lia Arith.Wf_nat.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Lengths.
Context {cf : checker_flags} {Σ : global_env_ext}.

Definition template_reduction_length_statement (j : C.normalization_judgment) : Type :=
 match j with C.nj_red _ _ _ => nat | _ => unit end.

Definition template_reduction_length j (cert : C.certified_derivation Σ j) :
 template_reduction_length_statement j.
Proof.
 induction cert; cbn [template_reduction_length_statement] in *; try exact tt.
 - exact 0.
 - exact (S IHcert2).
Defined.

Definition template_red_length {Γ t u} (red : C.whred Σ Γ t u) : nat :=
 template_reduction_length _ red.

Definition template_head_height_bound Γ t bound : Prop :=
 forall u (red : C.whred Σ Γ t u), template_red_length red <= bound.

Lemma template_head_height_step Γ t u bound (step : C.whred1 Σ Γ t u)
 (bounded : template_head_height_bound Γ t bound) :
 template_head_height_bound Γ u (Nat.pred bound) /\ Nat.pred bound < bound.
Proof.
 assert (positive : 0 < bound).
 { pose proof (bounded u (C.dn_red_step Σ Γ t u u step (C.dn_red_refl Σ Γ u))) as enough.
   change (1 <= bound) in enough. lia. }
 split; [|lia]. intros v red.
 pose proof (bounded v (C.dn_red_step Σ Γ t u v step red)) as enough.
 change (S (template_red_length red) <= bound) in enough. lia.
Qed.

Definition template_mapped_red_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_red Γ t u => fun red => forall F : term -> term,
   (forall x y, C.whred1 Σ Γ x y -> C.whred1 Σ Γ (F x) (F y)) ->
   {mapped : C.whred Σ Γ (F t) (F u) & template_red_length mapped = template_red_length red}
 | _ => fun _ => unit
 end cert.

Lemma template_map_head_reduction j (cert : C.certified_derivation Σ j) :
 template_mapped_red_statement j cert.
Proof.
 induction cert; cbn [template_mapped_red_statement] in *; try exact tt.
 - intros F lift_step. exists (C.dn_red_refl Σ Γ (F t)). reflexivity.
 - intros F lift_step. destruct (IHcert2 F lift_step) as [tail length].
   exists (C.dn_red_step Σ Γ (F t) (F u) (F v) (lift_step _ _ cert1) tail).
   change (S (template_red_length tail) = S (template_red_length cert2)). now rw length.
Qed.

(** Every reduction of a forced subterm lifts to a reduction of its context.
    Such a subterm inherits the parent's height bound even when its syntax
    is erased by deep normalization. *)
Lemma template_head_height_forced_subterm Γ t bound (F : term -> term)
 (lift_step : forall x y, C.whred1 Σ Γ x y -> C.whred1 Σ Γ (F x) (F y)) :
 template_head_height_bound Γ (F t) bound -> template_head_height_bound Γ t bound.
Proof.
 intros bounded u red. destruct (template_map_head_reduction _ red F lift_step) as [mapped length].
 rw -length. exact (bounded _ mapped).
Qed.

Lemma template_head_step_mkApps Γ f g args (step : C.whred1 Σ Γ f g) :
 C.whred1 Σ Γ (mkApps f args) (mkApps g args).
Proof.
 induction args as [|a args ih] in f, g, step |- *; [exact step|].
 cbn [mkApps]. apply ih. destruct a. now apply C.dn_step_app.
Qed.

Definition template_invariant_mapped_red_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_red Γ t u => fun red => forall (P : term -> Type) (F : term -> term),
   P t ->
   (forall x y, P x -> C.whred1 Σ Γ x y -> P y) ->
   (forall x y, P x -> C.whred1 Σ Γ x y -> C.whred1 Σ Γ (F x) (F y)) ->
   {mapped : C.whred Σ Γ (F t) (F u) & template_red_length mapped = template_red_length red}
 | _ => fun _ => unit
 end cert.

Lemma template_map_invariant_head_reduction j (cert : C.certified_derivation Σ j) :
 template_invariant_mapped_red_statement j cert.
Proof.
 induction cert; cbn [template_invariant_mapped_red_statement] in *; try exact tt.
 - intros P F invariant preserve lift_step. exists (C.dn_red_refl Σ Γ (F t)). reflexivity.
 - intros P F invariant preserve lift_step.
   destruct (IHcert2 P F (preserve _ _ invariant cert1) preserve lift_step) as [tail length].
   exists (C.dn_red_step Σ Γ (F t) (F u) (F v) (lift_step _ _ invariant cert1) tail).
   change (S (template_red_length tail) = S (template_red_length cert2)). now rw length.
Qed.

Lemma template_head_height_invariant_subterm Γ t bound (P : term -> Type) (F : term -> term)
 (invariant : P t)
 (preserve : forall x y, P x -> C.whred1 Σ Γ x y -> P y)
 (lift_step : forall x y, P x -> C.whred1 Σ Γ x y -> C.whred1 Σ Γ (F x) (F y)) :
 template_head_height_bound Γ (F t) bound -> template_head_height_bound Γ t bound.
Proof.
 intros bounded u red.
 destruct (template_map_invariant_head_reduction _ red P F invariant preserve lift_step) as [mapped length].
 rw -length. exact (bounded _ mapped).
Qed.

Context (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).

Definition template_normal_trace_bound_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_red Γ t u => fun red => C.whnf Σ Γ u ->
   template_head_height_bound Γ t (template_red_length red)
 | _ => fun _ => unit
 end cert.

Theorem template_normal_trace_bounds_reductions j (cert : C.certified_derivation Σ j) :
 template_normal_trace_bound_statement j cert.
Proof.
 induction cert; cbn [template_normal_trace_bound_statement] in *; try exact tt.
 - intros stopped u red. depelim red.
   + change (0 <= 0). lia.
   + exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj stopped red1).
 - intros stopped w red. depelim red.
   + change (0 <= S (template_red_length cert2)). lia.
   + pose proof (PCUICNormalComplete.weak_head_step_unique wfΣ _ _ _ _ cert1 red1) as same.
     subst u0.
     pose proof (IHcert2 stopped _ red2) as smaller.
     change (S (template_red_length red2) <= S (template_red_length cert2)). lia.
Qed.
End Lengths.

From MetaRocq.SafeChecker Require Import PCUICSafeConversionView.

Section Calls.
Context {cf : checker_flags} {Σ : global_env_ext} (Γ : context).

Record template_ranked_head : Type := {
 ranked_head_term : term;
 ranked_head_height : nat;
 ranked_head_bound : template_head_height_bound (Σ := Σ) Γ ranked_head_term ranked_head_height
}.

Definition template_head_call_lt (child parent : template_ranked_head) : Prop :=
 ranked_head_height child < ranked_head_height parent \/
 (ranked_head_height child = ranked_head_height parent /\
  size (ranked_head_term child) < size (ranked_head_term parent)).

Theorem template_head_call_well_founded : well_founded template_head_call_lt.
Proof.
 assert (ranked : forall height syntax task,
   ranked_head_height task = height -> size (ranked_head_term task) = syntax ->
   Acc template_head_call_lt task).
 { intro height. induction height as [height before_height] using lt_wf_ind.
   intro syntax. induction syntax as [syntax before_syntax] using lt_wf_ind.
   intros task same_height same_syntax. constructor.
   intros child [less_height|[equal_height less_syntax]].
   - exact (before_height (ranked_head_height child) ltac:(lia)
       (size (ranked_head_term child)) child eq_refl eq_refl).
   - exact (before_syntax (size (ranked_head_term child)) ltac:(lia)
       child ltac:(lia) eq_refl). }
 intro task. exact (ranked _ _ task eq_refl eq_refl).
Qed.

Definition template_ranked_head_reduct (parent : template_ranked_head) u
 (step : C.whred1 Σ Γ parent.(ranked_head_term) u) : template_ranked_head :=
 {| ranked_head_term := u; ranked_head_height := Nat.pred parent.(ranked_head_height);
    ranked_head_bound := (proj1 (template_head_height_step _ _ _ _ step parent.(ranked_head_bound))) |}.

Lemma template_ranked_head_reduct_smaller parent u step :
 template_head_call_lt (template_ranked_head_reduct parent u step) parent.
Proof.
 left. exact (proj2 (template_head_height_step _ _ _ _ step parent.(ranked_head_bound))).
Qed.

Definition template_ranked_head_subterm (parent : template_ranked_head) t F
 (source : parent.(ranked_head_term) = F t)
 (lift_step : forall x y, C.whred1 Σ Γ x y -> C.whred1 Σ Γ (F x) (F y)) : template_ranked_head.
Proof.
 refine {| ranked_head_term := t; ranked_head_height := parent.(ranked_head_height) |}.
 apply (template_head_height_forced_subterm _ _ _ _ lift_step).
 rw -source. exact parent.(ranked_head_bound).
Defined.

Definition template_ranked_invariant_subterm (parent : template_ranked_head) t P F
 (source : parent.(ranked_head_term) = F t) (invariant : P t)
 (preserve : forall x y, P x -> C.whred1 Σ Γ x y -> P y)
 (lift_step : forall x y, P x -> C.whred1 Σ Γ x y -> C.whred1 Σ Γ (F x) (F y)) : template_ranked_head.
Proof.
 refine {| ranked_head_term := t; ranked_head_height := parent.(ranked_head_height) |}.
 apply (template_head_height_invariant_subterm _ _ _ _ _ invariant preserve lift_step).
 rw -source. exact parent.(ranked_head_bound).
Defined.

Lemma template_ranked_invariant_subterm_smaller parent t P F source invariant preserve lift_step
 (smaller : size t < size parent.(ranked_head_term)) :
 template_head_call_lt (template_ranked_invariant_subterm parent t P F source invariant preserve lift_step) parent.
Proof. right. exact (conj eq_refl smaller). Qed.

Lemma template_ranked_head_subterm_smaller parent t F source lift_step
 (smaller : size t < size parent.(ranked_head_term)) :
 template_head_call_lt (template_ranked_head_subterm parent t F source lift_step) parent.
Proof. right. exact (conj eq_refl smaller). Qed.

Definition template_ranked_spine_head (parent : template_ranked_head) h args
 (source : parent.(ranked_head_term) = mkApps h args) : template_ranked_head :=
 template_ranked_head_subterm parent h (fun t => mkApps t args) source
   (fun x y step => template_head_step_mkApps Γ x y args step).

Lemma template_ranked_spine_head_smaller parent h args source (nonempty : args <> []) :
 template_head_call_lt (template_ranked_spine_head parent h args source) parent.
Proof.
 apply template_ranked_head_subterm_smaller.
 rw source size_mkApps. destruct args; [contradiction|]. cbn. lia.
Qed.

Definition template_ranked_projection_scrutinee (parent : template_ranked_head) p u params s c
 (source : parent.(ranked_head_term) = tProj p u params s c) : template_ranked_head :=
 template_ranked_head_subterm parent c (fun t => tProj p u params s t) source
   (fun x y step => C.dn_step_proj Σ Γ p u params s x y step).

Lemma template_ranked_projection_scrutinee_smaller parent p u params s c source :
 template_head_call_lt (template_ranked_projection_scrutinee parent p u params s c source) parent.
Proof. apply template_ranked_head_subterm_smaller. rw source. cbn. lia. Qed.

(** Logical normalization supplies the initial height; the running evaluator
    never reads the certificate or this rank. *)
Definition template_ranked_nonproof_head (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : C.DeepNormalizationIn Σ) t A s
 (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s))
 (nonproof : Sort.is_sprop s = false) :
 {task : template_ranked_head & task.(ranked_head_term) = t}.
Proof.
 destruct (@C.deep_type_normalization_in cf Σ hNorm Γ t A s typed sorted) as [nA [n normal]].
 destruct (certified_deep_normal_head normal nonproof) as [endpoint [red stopped]].
 exists {| ranked_head_term := t; ranked_head_height := template_red_length red;
   ranked_head_bound := template_normal_trace_bounds_reductions wfΣ hInj hNorm _ red stopped |}.
 reflexivity.
Defined.
End Calls.

Arguments ranked_head_term {cf Σ Γ} _.
Arguments ranked_head_height {cf Σ Γ} _.
Arguments ranked_head_bound {cf Σ Γ} _.

From MetaRocq.SafeChecker Require Import PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalCertification.

Section TypedCalls.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma template_head_step_preserves_typing {Γ t u A}
 (typed : typing Σ Γ t A) (step : C.whred1 Σ Γ t u) : typing Σ Γ u A.
Proof.
 pose proof (computed := certified_head_derivation_computation wfΣ hNorm hInj
   (certified_type_computation wfΣ hNorm hInj hComparison) _ step A typed).
 exact (ComputationalCertification.computation_step_sound wfΣ hInj computed typed).1.
Qed.

Definition template_ranked_case_scrutinee Γ (parent : template_ranked_head (Σ := Σ) Γ)
 ci p c brs T md id
 (source : parent.(ranked_head_term) = tCase ci p c brs)
 (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
 (typed : typing Σ Γ c T) : template_ranked_head Γ :=
 template_ranked_invariant_subterm Γ parent c (fun t => typing Σ Γ t T)
   (fun t => tCase ci p t brs) source typed
   (fun x y hx step => template_head_step_preserves_typing hx step)
   (fun x y hx step => C.dn_step_case Σ Γ ci p x y brs T md id declared relevant hx step).

Lemma template_ranked_case_scrutinee_smaller Γ parent ci p c brs T md id source declared relevant typed :
 template_head_call_lt Γ
   (template_ranked_case_scrutinee Γ parent ci p c brs T md id source declared relevant typed) parent.
Proof. apply template_ranked_invariant_subterm_smaller. rw source. cbn. lia. Qed.

Definition template_ranked_fix_argument Γ (parent : template_ranked_head (Σ := Σ) Γ)
 ds idx pre (a : app_annot) suffix narg fn Targ
 (source : parent.(ranked_head_term) = mkApps (tFix ds idx) (pre ++ a :: suffix))
 (unfolded : unfold_fix ds idx = Some (narg, fn)) (position : #|pre| = narg)
 (typed : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ) :
 template_ranked_head (Σ := Σ) Γ.
Proof.
 set (F := fun t => mkApps (tFix ds idx)
   (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) t :: suffix)).
 assert (shape : parent.(ranked_head_term) = F a.(aa_arg)).
 { rw source. unfold F. destruct a. reflexivity. }
 refine (template_ranked_invariant_subterm Γ parent a.(aa_arg) (fun t => typing Σ Γ t Targ)
   F shape typed (fun x y hx step => template_head_step_preserves_typing hx step) _).
 intros x y hx step. unfold F.
 exact (C.dn_fix_arg Σ Γ ds idx pre
   (mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) x)
   suffix y narg fn Targ unfolded position hx relevant step).
Defined.

Lemma template_ranked_fix_argument_smaller Γ parent ds idx pre a suffix narg fn Targ
 source unfolded position typed relevant :
 template_head_call_lt Γ
   (template_ranked_fix_argument Γ parent ds idx pre a suffix narg fn Targ
     source unfolded position typed relevant) parent.
Proof.
 right. split; [reflexivity|].
 change (size a.(aa_arg) < size parent.(ranked_head_term)).
 assert (selected : nth_error (pre ++ a :: suffix) #|pre| = Some a).
 { clear -pre a suffix. induction pre; cbn; auto. }
 pose proof (nth_error_size (annot_size size) selected) as included.
 rw source size_mkApps. unfold annot_size in included |- *. lia.
Qed.
End TypedCalls.

From MetaRocq.SafeChecker Require Import TemplateConversionReaderPlan.

Section Queries.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).

Definition template_type_query_head_task {Γ A s} (query : template_type_query (Σ := Σ) Γ A s) :
 template_ranked_head (Σ := Σ) Γ :=
 {| ranked_head_term := A;
    ranked_head_height := template_red_length (template_query_steps query);
    ranked_head_bound := template_normal_trace_bounds_reductions wfΣ hInj hNorm _
      (template_query_steps query) (template_query_head_normal query) |}.

Lemma template_type_query_reduct_smaller {Γ A s B}
 (query : template_type_query (Σ := Σ) Γ A s) (step : C.whred1 Σ Γ A B) :
 template_head_call_lt Γ
   (template_ranked_head_reduct Γ (template_type_query_head_task query) B step)
   (template_type_query_head_task query).
Proof. apply template_ranked_head_reduct_smaller. Qed.
End Queries.
