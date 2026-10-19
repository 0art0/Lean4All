(* Distributed under the terms of the MIT license. *)
(** Eventual weak-head agreement through evaluation contexts. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionInference
 TemplateConversionApplication TemplateConversionHeadReduction TemplateMetadataCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Congruence.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Local Abbreviation head := (template_whnf declarations universes).

Definition template_head_eventually_equal Γ t u : Type :=
 eventually (fun fuel => head fuel Γ t = head fuel Γ u).

(** Include application spines because erasure flattens nested applications.
    Agreement of bare heads alone does not account for that flattening. *)
Definition template_spine_eventually_equal Γ t u : Type :=
 forall args, template_head_eventually_equal Γ (Ast.mkApps t args) (Ast.mkApps u args).

Lemma template_head_eventually_equal_refl Γ t : template_head_eventually_equal Γ t t.
Proof. exists 0. reflexivity. Qed.

Lemma template_head_eventually_equal_sym Γ t u :
 template_head_eventually_equal Γ t u -> template_head_eventually_equal Γ u t.
Proof. intros [bound same]. exists bound. intros fuel enough. symmetry. exact (same fuel enough). Qed.

Lemma template_head_eventually_equal_trans Γ t u v :
 template_head_eventually_equal Γ t u -> template_head_eventually_equal Γ u v ->
 template_head_eventually_equal Γ t v.
Proof.
 intros left right. destruct (eventually_pair _ _ left right) as [bound same].
 exists bound. intros fuel enough. destruct (same fuel enough) as [first second]. congruence.
Qed.

Lemma template_head_eventually_equal_value Γ t u value :
 eventually (fun fuel => head fuel Γ t = Some value) ->
 eventually (fun fuel => head fuel Γ u = Some value) ->
 template_head_eventually_equal Γ t u.
Proof.
 intros left right. destruct (eventually_pair _ _ left right) as [bound same].
 exists bound. intros fuel enough. destruct (same fuel enough) as [first second]. congruence.
Qed.

Lemma template_head_eventually_equal_progress Γ t u value :
 template_head_eventually_equal Γ t u ->
 eventually (fun fuel => head fuel Γ u = Some value) ->
 eventually (fun fuel => head fuel Γ t = Some value).
Proof.
 intros equal ready. destruct (eventually_pair _ _ equal ready) as [bound same].
 exists bound. intros fuel enough. destruct (same fuel enough) as [first second]. congruence.
Qed.

Lemma template_head_eventually_equal_application Γ f g args :
 template_head_eventually_equal Γ f g ->
 template_head_eventually_equal Γ (Ast.tApp f args) (Ast.tApp g args).
Proof.
 intros [bound same]. exists (S bound). intros [|fuel] enough; [lia|].
 rw !template_whnf_application_next (same fuel ltac:(lia)). reflexivity.
Qed.

(** A normalized head may itself contain an application prefix. Exposing
    its atom separately lets the enclosing flattened application use the
    same dispatch as the normalized spine. All bounds are uniform; no fuel
    monotonicity of the untyped evaluator is assumed. *)
Lemma template_flat_application_progress Γ source h prefix args value
 (source_atom : Ast.isApp source = false) (head_atom : Ast.isApp h = false)
 (nonempty : args <> []) :
 eventually (fun fuel => head fuel Γ source = Some (Ast.mkApps h prefix)) ->
 eventually (fun fuel => head fuel Γ h = Some h) ->
 eventually (fun fuel => head fuel Γ (Ast.mkApps h (prefix ++ args)) = Some value) ->
 eventually (fun fuel => head fuel Γ (Ast.mkApps source args) = Some value).
Proof.
 intros source_ready atom_ready continued.
 destruct (eventually_pair _ _ source_ready (eventually_pair _ _ atom_ready continued))
   as [bound complete].
 exists (S bound). intros [|fuel] enough; [lia|].
 destruct (complete fuel ltac:(lia)) as [source_done [atom_done _]].
 pose proof (next := (complete (S fuel) ltac:(lia)).2.2).
 destruct args as [|a args]; [exfalso; apply nonempty; reflexivity|].
 replace (Ast.mkApps source (a :: args)) with (Ast.tApp source (a :: args))
   by (destruct source; reflexivity || discriminate source_atom).
 assert (target_application : Ast.mkApps h (prefix ++ a :: args) =
   Ast.tApp h (prefix ++ a :: args)).
 { destruct prefix; destruct h; try reflexivity; discriminate head_atom. }
 rw target_application template_whnf_application_next atom_done in next.
 rw (AstUtils.atom_decompose_app h ltac:(now rw head_atom)) in next.
 cbn [app] in next.
 rw template_whnf_application_next source_done.
 rw (AstUtils.decompose_app_mkApps h prefix ltac:(now rw head_atom)). exact next.
Qed.

Lemma template_atom_spine_eventually_equal Γ t u :
 Ast.isApp t = false -> Ast.isApp u = false ->
 template_head_eventually_equal Γ t u -> template_spine_eventually_equal Γ t u.
Proof.
 intros atom_t atom_u same [|arg args]; [exact same|].
 replace (Ast.mkApps t (arg :: args)) with (Ast.tApp t (arg :: args))
   by (destruct t; reflexivity || discriminate atom_t).
 replace (Ast.mkApps u (arg :: args)) with (Ast.tApp u (arg :: args))
   by (destruct u; reflexivity || discriminate atom_u).
 exact (template_head_eventually_equal_application Γ t u _ same).
Qed.

Lemma template_spine_eventually_equal_application Γ f g args :
 template_spine_eventually_equal Γ f g ->
 template_spine_eventually_equal Γ (Ast.mkApps f args) (Ast.mkApps g args).
Proof.
 intros same suffix. rw !AstUtils.mkApps_app. exact (same (args ++ suffix)).
Qed.

Lemma template_head_eventually_equal_projection Γ pr t u :
 template_head_eventually_equal Γ t u ->
 template_spine_eventually_equal Γ (Ast.tProj pr t) (Ast.tProj pr u).
Proof.
 intro same. apply template_atom_spine_eventually_equal; try reflexivity.
 destruct same as [bound same]. exists (S bound). intros [|fuel] enough; [lia|].
 rw !template_whnf_projection_next (same fuel ltac:(lia)). reflexivity.
Qed.

Lemma template_head_eventually_equal_relevant_case Γ ci p t u brs md id :
 template_inductive declarations ci.(ci_ind) = Some (md, id) ->
 id.(Ast.Env.ind_relevance) = Relevant ->
 template_head_eventually_equal Γ t u ->
 template_spine_eventually_equal Γ (Ast.tCase ci p t brs) (Ast.tCase ci p u brs).
Proof.
 intros declared relevant same. apply template_atom_spine_eventually_equal; try reflexivity.
 destruct same as [bound same]. exists (S bound). intros [|fuel] enough; [lia|].
 rw !template_whnf_case_next /template_case_step declared relevant (same fuel ltac:(lia)). reflexivity.
Qed.

(** Every frame describes an actual evaluator context. A case frame carries
    relevance metadata: singleton guards also inspect the original scrutinee,
    so agreement of its weak-head evaluations does not suffice there. *)
Inductive template_head_frame : Type :=
| template_application_frame (args : list Ast.term)
| template_projection_frame (pr : projection)
| template_relevant_case_frame ci (p : Ast.predicate Ast.term) (brs : list (Ast.branch Ast.term)) md id
    (declared : template_inductive declarations ci.(ci_ind) = Some (md, id))
    (relevant : id.(Ast.Env.ind_relevance) = Relevant).

Definition template_head_frame_apply frame t : Ast.term :=
 match frame with
 | template_application_frame args => Ast.mkApps t args
 | template_projection_frame pr => Ast.tProj pr t
 | template_relevant_case_frame ci p brs _ _ _ _ => Ast.tCase ci p t brs
 end.

Lemma template_spine_eventually_equal_frame Γ frame t u :
 template_spine_eventually_equal Γ t u ->
 template_spine_eventually_equal Γ (template_head_frame_apply frame t) (template_head_frame_apply frame u).
Proof.
 intro same. destruct frame; cbn [template_head_frame_apply].
 - exact (template_spine_eventually_equal_application Γ t u args same).
 - exact (template_head_eventually_equal_projection Γ pr t u (same [])).
 - exact (template_head_eventually_equal_relevant_case Γ ci p t u brs md id declared relevant (same [])).
Qed.

Definition template_head_frame_inspects frame : Prop :=
 match frame with template_application_frame _ => False | _ => True end.

Lemma template_head_eventually_equal_frame Γ frame t u :
 template_head_frame_inspects frame ->
 template_head_eventually_equal Γ t u ->
 template_spine_eventually_equal Γ (template_head_frame_apply frame t) (template_head_frame_apply frame u).
Proof.
 destruct frame; cbn [template_head_frame_inspects template_head_frame_apply].
 - contradiction.
 - intros _ same. exact (template_head_eventually_equal_projection Γ pr t u same).
 - intros _ same.
   exact (template_head_eventually_equal_relevant_case Γ ci p t u brs md id declared relevant same).
Qed.

Fixpoint template_head_context_apply (frames : list template_head_frame) t : Ast.term :=
 match frames with
 | [] => t
 | frame :: frames => template_head_context_apply frames (template_head_frame_apply frame t)
 end.

Theorem template_spine_eventually_equal_context Γ frames t u :
 template_spine_eventually_equal Γ t u ->
 template_spine_eventually_equal Γ (template_head_context_apply frames t) (template_head_context_apply frames u).
Proof.
 induction frames as [|frame frames ih] in t, u |- *; [exact (fun same => same)|].
 intro same. apply ih. exact (template_spine_eventually_equal_frame Γ frame t u same).
Qed.

Corollary template_head_context_progress Γ frames t u value :
 template_spine_eventually_equal Γ t u ->
 eventually (fun fuel => head fuel Γ (template_head_context_apply frames u) = Some value) ->
 eventually (fun fuel => head fuel Γ (template_head_context_apply frames t) = Some value).
Proof.
 intro same. exact (template_head_eventually_equal_progress Γ _ _ value
   (template_spine_eventually_equal_context Γ frames t u same [])).
Qed.

(** The innermost projection or relevant case evaluates its child directly.
    Outer frames may include arbitrary flattened application spines. *)
Corollary template_head_inspecting_context_progress Γ frame frames t u value :
 template_head_frame_inspects frame ->
 template_head_eventually_equal Γ t u ->
 eventually (fun fuel => head fuel Γ (template_head_context_apply (frame :: frames) u) = Some value) ->
 eventually (fun fuel => head fuel Γ (template_head_context_apply (frame :: frames) t) = Some value).
Proof.
 intros inspected same. exact (template_head_context_progress Γ frames _ _ value
   (template_head_eventually_equal_frame Γ frame t u inspected same)).
Qed.
End Congruence.

From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionContexts.

Section SourceContractions.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

(** A retained primitive reduction trace and its endpoint's head bound suffice
    beneath every inspecting frame, without a global type-head hypothesis. *)
Theorem template_head_contractions_context_progress {Γ t u}
 (steps : template_head_contractions Σ Γ t u) frame frames endpoint value :
 template_head_frame_inspects declarations frame ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans u) = Some endpoint) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (template_head_context_apply declarations (frame :: frames) (trans u)) = Some value) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (template_head_context_apply declarations (frame :: frames) (trans t)) = Some value).
Proof.
 intros inspected ready.
 apply (template_head_inspecting_context_progress declarations universes (trans_local Γ)
   frame frames (trans t) (trans u) value inspected).
 apply (template_head_eventually_equal_value declarations universes (trans_local Γ) _ _ endpoint);
   [|exact ready].
 exact (template_head_contractions_eventually wfΣ translated universes steps endpoint ready).
Qed.
End SourceContractions.
