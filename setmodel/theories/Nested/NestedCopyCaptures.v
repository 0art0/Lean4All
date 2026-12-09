(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.Lists.List MetaRocq.SetModel.SetLogic MetaRocq.SetModel.Nested.NestedFixedPoint.
Require MetaRocq.Utils.utils MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.Syntax.PCUICOnFreeVars.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.SetModel.SetTheory MetaRocq.SetModel.ModelInterp.
Require MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.ModelSound Stdlib.ssr.ssreflect.
Require Stdlib.ssr.ssrbool MetaRocq.Common.config MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Syntax.PCUICClosed.
Require MetaRocq.PCUIC.Conversion.PCUICRenameConv MetaRocq.PCUIC.PCUICSigmaCalculus.
Require MetaRocq.PCUIC.Typing.PCUICClosedTyp MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.PCUIC.PCUICCaseInstantiation MetaRocq.SafeChecker.PCUICNestedPositivitySyntax.
Require MetaRocq.SafeChecker.PCUICNestedPositivityTransport MetaRocq.SetModel.Nested.NestedPositivitySelection.
Require MetaRocq.SetModel.Nested.NestedCapturePruning Stdlib.micromega.Lia.
Require MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedExpansionNumbering.
Require MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedGenericExpansion.
Require MetaRocq.SetModel.Nested.NestedGenericCopyCaptures.
Require MetaRocq.SetModel.Nested.NestedGenericCopyCaptures MetaRocq.SetModel.Nested.NestedCapturePruning.
Require MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.Syntax.PCUICInduction Stdlib.Logic.StrictProp.
Require MetaRocq.SetModel.Nested.NestedGenericHeadCaptures.
Require MetaRocq.SetModel.Nested.NestedGenericMaterialCaptures.
Require MetaRocq.SetModel.Nested.NestedGenericLexicalCaptures MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.Syntax.PCUICUnivSubst MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv.
Require MetaRocq.SetModel.ModelTelescope.

(* ---- run 212: merged from NestedCapturedParameters.v ---- *)
Module NestedCapturedParameters.
(** Captured nonrecursive parameters become indices of a specialized container
    (Lamiaux et al., Section 3.1). Each recursive container call keeps the same
    capture. Fixed [E] excludes inductive-inductive index dependencies.
    This is a semantic specialization theorem, not PCUIC context translation. *)
Import Stdlib.Lists.List.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.Nested.NestedFixedPoint.
Set Default Goal Selector "!".

Lemma nested_lfp_compare {I} (F G : nested_pred I -> nested_pred I)
 (mono : nested_mono G) (incl : forall P, nested_le (F P) (G P)) :
 nested_le (nested_lfp F) (nested_lfp G).
Proof.
 apply nested_lfp_least. intros i h. apply nested_lfp_closed; [exact mono|exact (incl _ i h)].
Qed.

Section Captures.
Context {I E J : Set}
 (G : nested_pred I -> E -> nested_pred J -> nested_pred J)
 (Gmono : forall X X' e Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (G X e Y) (G X' e Y')).
Definition captured_operator X (Y : nested_pred (E * J)) (ej : E * J) : SProp :=
 G X (fst ej) (fun j => Y (fst ej,j)) (snd ej).
Definition captured_local X (ej : E * J) := nested_lfp (G X (fst ej)) (snd ej).
Lemma captured_operator_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (captured_operator X Y) (captured_operator X' Y').
Proof. intros inclX inclY [e j]. apply Gmono; [exact inclX|intros k hk; exact (inclY (e,k) hk)]. Qed.

(** Computing every capture's container simultaneously does not mix fibres. *)
Theorem captured_lfp_slice X e j :
 nested_lfp (G X e) j ↔ nested_lfp (captured_operator X) (e,j).
Proof.
 split.
 - intros h P closed. apply (h (fun j => P (e,j))). intros k hk. exact (closed (e,k) hk).
 - intro h. refine (nested_lfp_least _ (captured_local X) _ (e,j) h).
   intros [e' k] hk. refine (nested_lfp_closed (G X e') _ k hk).
   intros Y Y' incl. apply Gmono; [intros i hi; exact hi|exact incl].
Qed.
Lemma captured_local_mono : nested_mono captured_local.
Proof.
 intros X X' incl [e j]. apply nested_lfp_compare.
 - intros Y Y' le. apply Gmono; [intros i hi; exact hi|exact le].
 - intro Y. apply Gmono; [exact incl|intros k hk; exact hk].
Qed.

(** Substitution/renaming of a capture may be noninjective; fibre locality is
    sufficient. This is the semantic equation needed for captured arguments. *)
Theorem captured_lfp_reindex {E' : Set} (rho : E' -> E) X e j :
 nested_lfp (fun Y ej => G X (rho (fst ej)) (fun k => Y (fst ej,k)) (snd ej)) (e,j) ↔
 nested_lfp (captured_operator X) (rho e,j).
Proof.
 split; intro h.
 - apply captured_lfp_slice.
   refine (nested_lfp_least _ (fun ej => nested_lfp (G X (rho (fst ej))) (snd ej)) _ (e,j) h).
   intros [e' k] hk. refine (nested_lfp_closed (G X (rho e')) _ k hk).
   intros Y Y' le. apply Gmono; [intros i hi; exact hi|exact le].
 - apply captured_lfp_slice in h. intros P closed.
   apply (h (fun k => P (e,k))). intros k hk. exact (closed (e,k) hk).
Qed.

Context (F : nested_pred I -> nested_pred (E * J) -> nested_pred I)
 (Fmono : forall X X' Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (F X Y) (F X' Y')).
Definition captured_source_operator X := F X (captured_local X).
Definition captured_source := nested_lfp captured_source_operator.
Lemma captured_source_operator_mono : nested_mono captured_source_operator.
Proof. intros X X' incl. apply Fmono; [exact incl|exact (captured_local_mono _ _ incl)]. Qed.
Lemma captured_source_global i :
 captured_source i ↔ nested_main F captured_operator i.
Proof.
 split.
 - apply nested_lfp_compare; [exact (nested_operator_mono F captured_operator Fmono captured_operator_mono)|].
   intro X. apply Fmono; [intros k hk; exact hk|]. intros [e j] hj. apply captured_lfp_slice, hj.
 - apply nested_lfp_compare; [exact captured_source_operator_mono|].
   intro X. apply Fmono; [intros k hk; exact hk|]. intros [e j] hj. apply captured_lfp_slice in hj. exact hj.
Qed.
Theorem captured_source_mutual i : captured_source i ↔ mutual_main F captured_operator i.
Proof.
 split; intro h.
 - apply (fstS (nested_mutual_main F captured_operator Fmono captured_operator_mono i)).
   exact (fstS (captured_source_global i) h).
 - apply (sndS (captured_source_global i)).
   exact (sndS (nested_mutual_main F captured_operator Fmono captured_operator_mono i) h).
Qed.
Theorem captured_container_mutual e j :
 nested_lfp (G captured_source e) j ↔ mutual_container F captured_operator (e,j).
Proof.
 split; intro h.
 - apply (fstS (nested_mutual_container F captured_operator Fmono captured_operator_mono (e,j))).
   apply captured_lfp_slice in h.
   refine (nested_container_mono captured_operator captured_operator_mono _ _ _ (e,j) h).
   intros i hi. exact (fstS (captured_source_global i) hi).
 - apply (sndS (nested_mutual_container F captured_operator Fmono captured_operator_mono (e,j))) in h.
   apply captured_lfp_slice.
   refine (nested_container_mono captured_operator captured_operator_mono _ _ _ (e,j) h).
   intros i hi. exact (sndS (captured_source_global i) hi).
Qed.
End Captures.

(** Regression: a field [All (fun a => R (a,return_type)) args] must retain
    [return_type]. Its specialization gives exactly the original All predicate. *)
Section AllCapture.
Context {A E : Set}.
Definition captured_all_step (R : nested_pred (A * E)) e (L : nested_pred (list A)) xs : SProp :=
 match xs with nil => TrueS | cons a tail => R (a,e) ∧ L tail end.
Lemma captured_all_step_mono R R' e L L' : nested_le R R' -> nested_le L L' ->
 nested_le (captured_all_step R e L) (captured_all_step R' e L').
Proof.
 intros inclR inclL [|a tail] h; [exact ttS|]. split; [apply inclR; exact (fstS h)|apply inclL; exact (sndS h)].
Qed.
Fixpoint captured_all (R : nested_pred (A * E)) e xs : SProp :=
 match xs with nil => TrueS | cons a tail => R (a,e) ∧ captured_all R e tail end.
Lemma captured_all_lfp R e xs : nested_lfp (captured_all_step R e) xs ↔ captured_all R e xs.
Proof.
 split.
 - apply nested_lfp_least. intros [|a tail] h; exact h.
 - induction xs as [|a tail ih]; intro h; apply nested_lfp_closed.
   + intros L L' le. apply captured_all_step_mono; [intros i hi; exact hi|exact le].
   + exact ttS.
   + intros L L' le. apply captured_all_step_mono; [intros i hi; exact hi|exact le].
   + split; [exact (fstS h)|exact (ih (sndS h))].
Qed.
Theorem captured_all_specialization R e xs :
 nested_lfp (captured_operator captured_all_step R) (e,xs) ↔ captured_all R e xs.
Proof.
 split; intro h.
 - apply captured_all_lfp. exact (sndS (captured_lfp_slice captured_all_step captured_all_step_mono R e xs) h).
 - apply (fstS (captured_lfp_slice captured_all_step captured_all_step_mono R e xs)).
   apply captured_all_lfp. exact h.
Qed.
Theorem captured_all_singleton R e a :
 nested_lfp (captured_operator captured_all_step R) (e,cons a nil) ↔ R (a,e).
Proof.
 split; intro h.
 - exact (fstS (fstS (captured_all_specialization R e (cons a nil)) h)).
 - apply (sndS (captured_all_specialization R e (cons a nil))). split; [exact h|exact ttS].
Qed.
End AllCapture.
End NestedCapturedParameters.

(* ---- run 212: merged from ModelCapturePruning.v ---- *)
Module ModelCapturePruning.
(** Capture compression preserves set interpretation under the selected
    semantic environment. No well-typedness of the output or source-to-target
    global environment translation is assumed or concluded. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.Syntax.PCUICOnFreeVars.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.ModelInterp MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedFixedPoint NestedCopyCaptures.NestedCapturedParameters.
Module ModelCapturePruning (Import Z : IZFU).
Module Import M := ModelInterp.ModelInterp Z.
Set Default Goal Selector "!".
Definition capture_environment mask (env : nat -> ZFSet) := fun n => env (capture_up mask n).
Lemma capture_interpretation g v env mask t : on_free_vars (capture_selected mask) t ->
 interp g v env t ≡ interp g v (capture_environment mask env) (capture_term mask t).
Proof.
 intro supported.
 refine (match capture_term_restore mask t supported in _ = result return
   interp g v env result ≡ interp g v (capture_environment mask env) (capture_term mask t)
   with eq_refl => _ end).
 exact (interp_rename g v (capture_up mask) (capture_term mask t) env).
Qed.
Theorem capture_prune_interpretation Γ roots protected mask g v env t :
 capture_prune Γ roots protected = Some mask -> In t roots ->
 interp g v env t ≡ interp g v (capture_environment mask env) (capture_term mask t).
Proof.
 intros computed member. pose proof (capture_prune_valid _ _ _ _ computed) as valid.
 unfold capture_check in valid. apply andb_true_iff in valid as [valid _].
 apply andb_true_iff in valid as [_ supported].
 apply capture_interpretation. now apply forallb_forall with (x := t) in supported.
Qed.
Theorem capture_pruned_container {I J : Set}
 (G : nested_pred I -> ZFSet -> nested_pred J -> nested_pred J)
 (Gmono : forall X X' e Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (G X e Y) (G X' e Y'))
 X g v env mask t j : on_free_vars (capture_selected mask) t ->
 nested_lfp (G X (interp g v env t)) j ↔
 nested_lfp (captured_operator G X)
   (interp g v (capture_environment mask env) (capture_term mask t),j).
Proof.
 intro supported.
 refine (transpS (fun e => nested_lfp (G X (interp g v env t)) j ↔
   nested_lfp (captured_operator G X) (e,j))
   (capture_interpretation g v env mask t supported) _).
 apply captured_lfp_slice, Gmono.
Qed.
End ModelCapturePruning.
End ModelCapturePruning.

(* ---- run 212: merged from ModelCaptureContext.v ---- *)
Module ModelCaptureContext.
(** Projecting a satisfying source assignment gives a satisfying assignment for
    the pruned context, including retained local definitions. This is a semantic
    context theorem, not syntactic typing strengthening or an assertion that
    every target assignment extends to the source context. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.Syntax.PCUICOnFreeVars.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.ModelSound NestedCopyCaptures.ModelCapturePruning MetaRocq.SetModel.Nested.NestedCapturePruning.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Module ModelCaptureContext (Import Z : IZFU).
Module Import S := ModelSound.ModelSound Z.
Module C := ModelCapturePruning.ModelCapturePruning Z.
Import L.
Set Default Goal Selector "!".

(** [ModelSound] carries its own included interpreter record; instantiate the
    interpretation equation at that record, not a separate functor instance. *)
Lemma capture_sound_interpretation g v env mask t : on_free_vars (capture_selected mask) t ->
 interp g v env t ≡ interp g v (C.capture_environment mask env) (capture_term mask t).
Proof.
 intro supported.
 refine (match capture_term_restore mask t supported in _ = result return
   interp g v env result ≡ interp g v (C.capture_environment mask env) (capture_term mask t)
   with eq_refl => _ end).
 exact (interp_rename g v (capture_up mask) (capture_term mask t) env).
Qed.
Lemma capture_sound_prune_interpretation Γ roots protected mask g v env t :
 capture_prune Γ roots protected = Some mask -> In t roots ->
 interp g v env t ≡ interp g v (C.capture_environment mask env) (capture_term mask t).
Proof.
 intros computed member. apply capture_sound_interpretation.
 pose proof (capture_prune_valid _ _ _ _ computed) as checked.
 move/andP: checked=> [/andP [_ supported] _].
 now apply forallb_forall with (x := t) in supported.
Qed.

Theorem capture_context_satisfied g v mask Γ env :
 capture_dependencies mask Γ -> sat_ctx g v env Γ ->
 sat_ctx g v (C.capture_environment mask env) (capture_context mask Γ).
Proof.
 induction mask as [|keep rest IH] in Γ,env |- *; destruct Γ as [|d tail];
 cbn [capture_dependencies capture_context]; try discriminate.
 - intros _ _. exact ttS.
 - intro checked. pose proof (proj1 (andb_true_iff _ _) checked) as pair.
   pose proof (proj1 pair) as dependencies. pose proof (proj2 pair) as support.
   intros [tail_sat [type_sat body_sat]].
   destruct keep.
   + cbn [sat_ctx]. split.
     * exact (IH tail (fun n => env (S n)) dependencies tail_sat).
     * split.
       -- assert (supported : on_free_vars (capture_selected rest) d.(decl_type)).
          { destruct d as [na body ty s]; destruct body; cbn in support |- *;
            [now move/andP: support=> [_ h]|exact support]. }
          exact (transpS (fun A => env 0 ∈ A)
            (capture_sound_interpretation g v (fun n => env (S n)) rest d.(decl_type) supported) type_sat).
       -- destruct d as [na body ty s]; destruct body as [b|]; cbn in support, body_sat |- *; [|exact ttS].
          pose proof (proj1 (andb_true_iff _ _) support) as paired.
          pose proof (proj1 paired) as supported.
          exact (trans body_sat (capture_sound_interpretation g v (fun n => env (S n)) rest b supported)).
   + exact (IH tail (fun n => env (S n)) dependencies tail_sat).
Qed.
Theorem capture_prune_context_satisfied Γ roots protected mask g v env :
 capture_prune Γ roots protected = Some mask -> sat_ctx g v env Γ ->
 sat_ctx g v (C.capture_environment mask env) (capture_context mask Γ).
Proof.
 intros computed satisfied. pose proof (capture_prune_valid _ _ _ _ computed) as checked.
 pose proof (proj1 (proj1 (andb_true_iff _ _) checked)) as first.
 pose proof (proj1 (proj1 (andb_true_iff _ _) first)) as dependencies.
 now apply capture_context_satisfied.
Qed.

Theorem capture_prune_typed_value Γ roots protected mask g v env t A :
 capture_prune Γ roots protected = Some mask -> In t roots -> In A roots ->
 sat_ctx g v env Γ -> interp g v env t ∈ interp g v env A ->
 sat_ctx g v (C.capture_environment mask env) (capture_context mask Γ) ∧
 interp g v (C.capture_environment mask env) (capture_term mask t) ∈
 interp g v (C.capture_environment mask env) (capture_term mask A).
Proof.
 intros computed term_member type_member satisfied member. split.
 - exact (capture_prune_context_satisfied _ _ _ _ _ _ _ computed satisfied).
 - exact (transp2S (fun x X => x ∈ X)
    (capture_sound_prune_interpretation _ _ _ _ _ _ _ t computed term_member)
    (capture_sound_prune_interpretation _ _ _ _ _ _ _ A computed type_member) member).
Qed.
End ModelCaptureContext.
End ModelCaptureContext.

(* ---- run 212: merged from NestedCaptureOpening.v ---- *)
Module NestedCaptureOpening.
(** The actual arguments of an opening suffice as capture roots for every
    parameter-scoped abstracted constructor. Compression commutes with opening
    instantiation. For checked
    declarations, abstracted-constructor scope follows from source typing and
    abstraction preservation. Source-context scope is still needed for planning.
    This does not establish removal of required recursive captures. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.Syntax.PCUICOnFreeVars MetaRocq.PCUIC.Conversion.PCUICRenameConv MetaRocq.PCUIC.PCUICSigmaCalculus MetaRocq.PCUIC.Typing.PCUICClosedTyp MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICCaseInstantiation.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SafeChecker.PCUICNestedPositivitySyntax MetaRocq.SafeChecker.PCUICNestedPositivityTransport.
Import MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedPositivitySelection.
Export MetaRocq.SetModel.Nested.NestedCapturePruning.NestedCaptureInstantiation.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Set Default Goal Selector "!".

Section Opening.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
Definition nested_opening_capture (request : nested_opening_request Σ owner md) protected :=
 capture_prune request.(nor_context) request.(nor_arguments) protected.
Theorem nested_opening_capture_total request protected : closedn_ctx 0 request.(nor_context) ->
 ∑ mask, nested_opening_capture request protected = Some mask.
Proof.
 intro context_ok. apply capture_prune_total; [exact context_ok|].
 exact (nor_scoped _ _ _ request).
Qed.
Theorem nested_opening_constructor_capture request protected mask abstracted :
 nested_opening_capture request protected = Some mask ->
 let parameters := firstn request.(nor_block).(ind_npars) request.(nor_arguments) in
 closedn #|parameters| abstracted ->
 capture_instance_certificate mask request.(nor_context) request.(nor_instance) parameters abstracted.
Proof.
 intros computed parameters scoped. unfold capture_instance_certificate.
 set (instance := nested_constructor_instance request.(nor_instance) parameters abstracted).
 pose proof (capture_prune_valid _ _ _ _ computed) as checked.
 move/andP: checked=> [/andP [dependencies arguments_ok] _].
 assert (parameters_ok : forallb (on_free_vars (capture_selected mask)) parameters).
 { apply All_forallb, All_firstn, forallb_All, arguments_ok. }
 pose proof (capture_constructor_support mask request.(nor_instance) parameters abstracted parameters_ok scoped) as support.
 repeat split.
 - now apply capture_context_scoped.
 - now apply capture_term_scoped.
 - now apply capture_term_restore.
 - now apply capture_constructor_instance.
Qed.
End Opening.

Section CheckedOpening.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) (owner : kername) (md : mutual_inductive_body).
Lemma nested_opening_sources_scoped (request : nested_opening_request Σ owner md) :
 All (fun cd => closedn #|firstn request.(nor_block).(ind_npars) request.(nor_arguments)|
   (nested_constructor_source request.(nor_ind).(inductive_mind) request.(nor_block) request.(nor_body) cd))
   request.(nor_body).(ind_ctors).
Proof.
 assert (head : mkInd request.(nor_ind).(inductive_mind) 0 = request.(nor_ind)).
 { pose proof (nor_index _ _ _ request) as zero. destruct (nor_ind request); cbn in *; now subst. }
 assert (declared : declared_inductive Σ (mkInd request.(nor_ind).(inductive_mind) 0)
   request.(nor_block) request.(nor_body)).
 { rw head. exact (nor_declared _ _ _ request). }
 pose proof (nested_declared_body_sources_typed (wfΣ := wfΣ) _ _ _ declared) as typed.
 assert (count : #|firstn request.(nor_block).(ind_npars) request.(nor_arguments)| =
   #|smash_context [] request.(nor_block).(ind_params)|).
 { rw length_firstn smash_context_length -(nor_parameters _ _ _ request).
   apply Nat.min_l. rw (nor_arity _ _ _ request).
   rw (nested_declared_inductive_arity (wfΣ := wfΣ) _ _ _ _ declared).
   rw -(nor_parameters _ _ _ request). cbn. lia. }
 rw count. eapply All_impl; [exact typed|]. intros cd [T checked].
 exact (subject_closed (Σ := (Σ.1, request.(nor_block).(ind_universes))) (wfΣ := wfΣ) checked).
Qed.
Theorem nested_opening_abstracted_scoped (request : nested_opening_request Σ owner md)
 marker cd abstracted :
 In cd request.(nor_body).(ind_ctors) ->
 comparison_abstract_nested_constructor (convSpec0 typing)
   (Σ.1, request.(nor_block).(ind_universes)) request.(nor_ind) marker
   (abstract_ind_instance request.(nor_block)) request.(nor_uniform)
   (firstn request.(nor_uniform) (to_extended_list (smash_context [] request.(nor_block).(ind_params))))
   (smash_context [] request.(nor_block).(ind_params))
   (nested_constructor_source request.(nor_ind).(inductive_mind) request.(nor_block) request.(nor_body) cd)
   abstracted ->
 closedn #|firstn request.(nor_block).(ind_npars) request.(nor_arguments)| abstracted.
Proof.
 intros member abstracted_ok.
 destruct (All_In _ _ _ member (nested_opening_sources_scoped request)) as [closed].
 eapply nested_comparison_abstraction_closed; [exact abstracted_ok|exact closed].
Qed.
Corollary nested_checked_opening_capture (request : nested_opening_request Σ owner md)
 protected mask marker cd abstracted :
 nested_opening_capture Σ owner md request protected = Some mask ->
 In cd request.(nor_body).(ind_ctors) ->
 comparison_abstract_nested_constructor (convSpec0 typing)
   (Σ.1, request.(nor_block).(ind_universes)) request.(nor_ind) marker
   (abstract_ind_instance request.(nor_block)) request.(nor_uniform)
   (firstn request.(nor_uniform) (to_extended_list (smash_context [] request.(nor_block).(ind_params))))
   (smash_context [] request.(nor_block).(ind_params))
   (nested_constructor_source request.(nor_ind).(inductive_mind) request.(nor_block) request.(nor_body) cd)
   abstracted ->
 capture_instance_certificate mask request.(nor_context) request.(nor_instance)
   (firstn request.(nor_block).(ind_npars) request.(nor_arguments)) abstracted.
Proof.
 intros computed member abstraction.
 apply (nested_opening_constructor_capture Σ owner md request protected mask abstracted computed).
 exact (nested_opening_abstracted_scoped request marker cd abstracted member abstraction).
Qed.
End CheckedOpening.
End NestedCaptureOpening.

(* ---- run 212: host file NestedCopyCaptures.v ---- *)
(** Recover the checked source and scoped local context of every numbered copy,
    then prune its captures using the actual opening arguments. This preserves
    instantiated constructor syntax; typing strengthening and removal of
    recursive dependencies are separate obligations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICClosed PCUICOnFreeVars PCUICClosedTyp
 PCUICGuardSpecification PCUICCaseInstantiation PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICLiftSubst.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax PCUICNestedPositivityTransport.
From MetaRocq.SetModel Require Import NestedPositivityExpansion NestedExpansionNumbering NestedCapturePruning NestedCaptureMinimality.
Import MetaRocq.SetModel.Nested.NestedPositivityExpansion.NestedFreshMarkers MetaRocq.SetModel.Nested.NestedCaptureMinimality.NestedCaptureNonrecursive.
Import NestedCopyCaptures.NestedCaptureOpening.
From MetaRocq.SetModel Require Export NestedExpansionNumbering.
Export MetaRocq.SetModel.Nested.NestedExpansionNumbering.NestedCaptureSourceScope.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Lemma nested_assumption_context_All Γ : assumption_context Γ -> All (fun d => d.(decl_body) = None) Γ.
Proof.
 induction Γ as [|d Γ IH]; intro h; constructor.
 - inversion h; subst; reflexivity.
 - apply IH. inversion h; assumption.
Qed.
Lemma nested_open_context_assumptions u container nrec args :
 All (fun d => d.(decl_body) = None) (nested_open_context u container nrec args).
Proof.
 unfold nested_open_context. apply nested_assumption_context_All, assumption_context_subst_ctx.
 pose proof (nested_assumption_context_All _ (assumption_context_smash_nil container.(ind_params))) as smashed.
 apply (All_firstn (n := container.(ind_npars) - nrec)) in smashed.
 move: smashed. generalize (firstn (container.(ind_npars) - nrec) (smash_context [] container.(ind_params))) as L.
 induction 1 as [|d Δ none rest IH]; cbn; [constructor|].
 destruct d as [na [b|] ty sd]; cbn in *; [discriminate|]. constructor. exact IH.
Qed.
Lemma nested_open_context_scoped {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) ind container body u nrec args n :
 declared_inductive Σ ind container body -> container.(ind_npars) = context_assumptions container.(ind_params) ->
 nrec <= container.(ind_npars) -> nrec <= #|args| -> forallb (closedn n) args ->
 closedn_ctx n (nested_open_context u container nrec args).
Proof.
 intros declared parameters prefix enough closed.
 have params_scope : closedn_ctx 0 (smash_context [] container.(ind_params)).
 { apply closedn_smash_context. exact (declared_inductive_closed_params (wfΣ := wfΣ) declared). }
 rw -(firstn_skipn (container.(ind_npars) - nrec) (smash_context [] container.(ind_params))) in params_scope.
 change (firstn ?k ?l ++ skipn ?k ?l) with (skipn k l ,,, firstn k l) in params_scope.
 rw closedn_ctx_app in params_scope. move/andP: params_scope=> [_ top].
 rw length_skipn smash_context_length -parameters in top.
 unfold nested_open_context.
 replace n with (n + 0) by lia. apply closedn_ctx_subst.
 - rw closedn_subst_instance_context List.length_rev length_firstn (Nat.min_l _ _ enough).
   eapply closedn_ctx_upwards; [exact top|]. cbn. lia.
 - rw forallb_rev. apply All_forallb, All_firstn, forallb_All. exact closed.
Qed.

Section Origins.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).

Record nested_copy_origin (copy : nested_numbered_copy) := {
 nco_context : context;
 nco_heads : list nesting_head;
 nco_context_assumptions : All (fun d => d.(decl_body) = None) nco_context;
 nco_context_scoped : closedn_ctx 0 nco_context;
 nco_arguments_scoped : forallb (closedn #|nco_context|) copy.(nncopy_arguments);
 nco_block : mutual_inductive_body;
 nco_body : one_inductive_body;
 nco_uniform : nat;
 nco_declared : declared_inductive Σ copy.(nncopy_ind) nco_block nco_body;
 nco_single : nco_block.(ind_bodies) = [nco_body];
 nco_indices : nested_indices_nonrecursive owner copy.(nncopy_instance) nco_block.(ind_params)
   (firstn nco_block.(ind_npars) copy.(nncopy_arguments)) nco_body;
 nco_constructors : All2 (fun cd child => ∑ abstracted,
   (closedn #|firstn nco_block.(ind_npars) copy.(nncopy_arguments)| abstracted = true) *
   comparison_abstract_nested_constructor (convSpec0 typing)
     (Σ.1,nco_block.(ind_universes)) copy.(nncopy_ind) copy.(nncopy_marker)
     (abstract_ind_instance nco_block) nco_uniform
     (firstn nco_uniform (to_extended_list (smash_context [] nco_block.(ind_params))))
     (smash_context [] nco_block.(ind_params))
     (nested_constructor_source copy.(nncopy_ind).(inductive_mind) nco_block nco_body cd) abstracted *
   nested_container_expansion Σ owner md ((copy.(nncopy_marker),copy.(nncopy_instance))::nco_heads)
     (nco_context ,,, nested_open_context copy.(nncopy_instance) nco_block nco_uniform copy.(nncopy_arguments))
     copy.(nncopy_marker) copy.(nncopy_instance)
     (nested_constructor_instance copy.(nncopy_instance)
       (nested_open_arguments nco_block nco_uniform copy.(nncopy_arguments)) abstracted)
     (nested_numbered_constructor_erase child))%type nco_body.(ind_ctors) copy.(nncopy_constructors);
 nco_capture_free : nested_capture_free Σ nco_context
   (tInd copy.(nncopy_ind) copy.(nncopy_instance) copy.(nncopy_arguments))
}.

Context {gcc : GuardCheckerCorrect} (wfΣ : wf Σ).

(** The same traversal, carrying an invariant [Inv] of the expanded (context,
    term) pairs from the root to every copy origin.  [Inv] is abstract: the
    supported fragment instantiates it with its syntactic restriction
    ([NestedFaithfulExpansion.v]); a later generalisation only has to supply
    another [expansion_invariant]. *)
Section InvariantOrigins.
Context (Inv : context -> term -> Type).
Record expansion_invariant : Type := {
 ei_product {Γ na sA sB A B} : Inv Γ (tProd na sA sB A B) -> Inv (vass na sA A :: Γ) B;
 ei_domain {Γ na sA sB A B} : Inv Γ (tProd na sA sB A B) -> Inv Γ A;
 ei_let {Γ na s b A B T} : Inv Γ (tLetIn na s b A B T) -> Inv Γ (subst [b] 0 B);
 ei_reduction {Γ t reduct} : positivity_red Σ Γ t reduct -> Inv Γ t -> Inv Γ reduct;
 ei_up {Γ s s' A} : Inv Γ (tUp s s' A) -> Inv Γ A;
 ei_upA {Γ T s' f} : Inv Γ (tUpA T s' f) -> Inv Γ f;
 ei_open {heads Γ ind u args container body nrec marker} :
   declared_inductive Σ ind container body ->
   container.(ind_npars) = context_assumptions container.(ind_params) -> nrec <= container.(ind_npars) ->
   #|args| = ind_realargs body ->
   specialization_marker_fresh Σ.1 owner heads args
     (map (nested_constructor_source ind.(inductive_mind) container body) body.(ind_ctors)) marker ->
   Inv Γ (tInd ind u args) ->
   All (fun cd => forall abstracted,
     comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) ind marker
       (abstract_ind_instance container) nrec
       (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
       (smash_context [] container.(ind_params))
       (nested_constructor_source ind.(inductive_mind) container body cd) abstracted ->
     Inv (Γ ,,, nested_open_context u container nrec args)
       (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted)) body.(ind_ctors)
}.
Context (inv : expansion_invariant).
Definition nested_inv_origin copy := ∑ origin : nested_copy_origin copy,
 Inv (nco_context _ origin) (tInd copy.(nncopy_ind) copy.(nncopy_instance) copy.(nncopy_arguments)).
Fixpoint nested_field_copy_origins_inv heads Γ t f
 (expanded : nested_field_expansion Σ owner md heads Γ t f) {struct expanded} :
 All (fun d => d.(decl_body) = None) Γ ->
 closedn_ctx 0 Γ -> closedn #|Γ| t ->
 forall bindings next numbered, nested_field_numbering bindings next f numbered -> Inv Γ t ->
 All (fun entry => nested_inv_origin entry.2) (nested_numbered_field_copies numbered)
with nested_constructor_copy_origins_inv heads Γ marker u t c
 (expanded : nested_container_expansion Σ owner md heads Γ marker u t c) {struct expanded} :
 All (fun d => d.(decl_body) = None) Γ ->
 closedn_ctx 0 Γ -> closedn #|Γ| t ->
 forall bindings next numbered, nested_constructor_numbering bindings next c numbered -> Inv Γ t ->
 All (fun entry => nested_inv_origin entry.2) (nested_numbered_constructor_copies numbered).
Proof.
 - destruct expanded as [heads Γ t absent |heads Γ i args body found count absent |
    heads Γ ind u args member absent |heads Γ na sA sB A B f absent expanded |
    heads Γ na s b A B T f expanded |heads Γ t reduct f reduced expanded |
    heads Γ ind u args container body nrec marker children declared single independent zero foreign parameters prefix count absent closed capture_free fresh children_ok |
    heads Γ s s' A f expanded |heads Γ T s' A f expanded];
    intros assumptions context_scope term_scope bindings next numbered numbering inv_t.
   + inversion numbering; subst. constructor.
   + inversion numbering; subst. constructor.
   + inversion numbering; subst. constructor.
   + inversion numbering; subst. cbn.
     eapply nested_field_copy_origins_inv; [exact expanded|constructor; [reflexivity|exact assumptions]| | |eassumption|exact (ei_product inv inv_t)].
     * rw closedn_ctx_cons. apply/andP; split; [exact context_scope|].
       move/andP: absent=> [scoped _]. exact scoped.
     * cbn in term_scope. move/andP: term_scope=> [_ scoped]. exact scoped.
   + eapply nested_field_copy_origins_inv; [exact expanded|exact assumptions|exact context_scope| |exact numbering|exact (ei_let inv inv_t)].
     exact (nested_capture_let_scoped _ _ _ _ _ _ _ term_scope).
   + eapply nested_field_copy_origins_inv; [exact expanded|exact assumptions|exact context_scope| |exact numbering|exact (ei_reduction inv reduced inv_t)].
     exact (positivity_reduction_closed _ _ _ _ reduced _ term_scope).
   + inversion numbering; subst.
     cbn [nested_numbered_field_copies].
     pose proof (nested_copy_sources_scoped Σ wfΣ _ _ _ _ declared zero parameters count) as sources_scope.
     have enough : container.(ind_npars) <= #|args|.
     { rw count (nested_declared_inductive_arity (wfΣ := wfΣ) _ _ _ _ declared) -parameters. cbn. lia. }
     have open_length : #|firstn container.(ind_npars) args| = #|nested_open_arguments container nrec args|.
     { rw nested_open_arguments_length //. rw length_firstn. lia. }
     have open_assumptions : All (fun d => d.(decl_body) = None) (Γ ,,, nested_open_context u container nrec args).
     { apply All_app_inv; [|exact assumptions]. apply nested_open_context_assumptions. }
     have open_scope : closedn_ctx 0 (Γ ,,, nested_open_context u container nrec args).
     { rw closedn_ctx_app. apply/andP; split; [exact context_scope|].
       eapply nested_open_context_scoped; [exact wfΣ|exact declared|exact parameters|exact prefix|lia|].
       move: closed => /= closed. exact closed. }
     have open_closed : forallb (closedn #|Γ ,,, nested_open_context u container nrec args|)
       (nested_open_arguments container nrec args).
     { rw app_context_length nested_open_context_length //.
       apply nested_open_arguments_closed. move: closed => /= closed. exact closed. }
     (* Traverse source constructors and their numbered expansions together. *)
     pose proof (ei_open inv declared parameters prefix count fresh inv_t) as children_inv.
     assert (children_origins : forall cds cs,
       All (fun cd => closedn #|firstn container.(ind_npars) args|
         (nested_constructor_source ind.(inductive_mind) container body cd)) cds ->
       All (fun cd => forall abstracted,
         comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) ind marker
           (abstract_ind_instance container) nrec
           (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
           (smash_context [] container.(ind_params))
           (nested_constructor_source ind.(inductive_mind) container body cd) abstracted ->
         Inv (Γ ,,, nested_open_context u container nrec args)
           (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted)) cds ->
       All2 (fun cd child => ∑ abstracted,
         comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) ind marker
           (abstract_ind_instance container) nrec
           (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
           (smash_context [] container.(ind_params))
           (nested_constructor_source ind.(inductive_mind) container body cd) abstracted *
         nested_container_expansion Σ owner md ((marker,u)::heads) (Γ ,,, nested_open_context u container nrec args) marker u
           (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted) child)%type cds cs ->
       forall start numbered, nested_constructors_numbering (((marker,u),next)::bindings) start cs numbered ->
       (All2 (fun cd child => ∑ abstracted,
         (closedn #|firstn container.(ind_npars) args| abstracted = true) *
         comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) ind marker
           (abstract_ind_instance container) nrec
           (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
           (smash_context [] container.(ind_params))
           (nested_constructor_source ind.(inductive_mind) container body cd) abstracted *
         nested_container_expansion Σ owner md ((marker,u)::heads) (Γ ,,, nested_open_context u container nrec args) marker u
           (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted)
           (nested_numbered_constructor_erase child))%type cds numbered *
        All (fun entry => nested_inv_origin entry.2) (nested_numbered_constructors_copies numbered))%type).
     { intros cds cs scopes invs checked. revert cds cs checked scopes invs. fix loop 3.
       intros cds cs checked scopes invs start numbered numbered_ok.
       destruct checked as [|cd c cds cs [abstracted [abstraction expanded]] tail].
       - inversion numbered_ok; subst. split; constructor.
       - inversion scopes as [|? ? source_scope scopes_tail]; subst.
         inversion invs as [|? ? inv_head invs_tail]; subst.
         inversion numbered_ok as [|? ? ? ? first others first_numbered others_numbered]; subst.
         destruct (loop _ _ tail scopes_tail invs_tail _ _ others_numbered) as [sources origins].
         split.
         + constructor; [|exact sources]. exists abstracted. split.
           * split; [eapply nested_comparison_abstraction_closed; eassumption|exact abstraction].
           * rw ((proj1 (proj2 nested_numbering_erases)) _ _ _ _ first_numbered). exact expanded.
         + cbn. apply All_app_inv; [|exact origins].
           eapply nested_constructor_copy_origins_inv; [exact expanded|exact open_assumptions|exact open_scope| |exact first_numbered|exact (inv_head abstracted abstraction)].
           eapply nested_comparison_constructor_instance_closed; [exact abstraction| |exact open_closed].
           rw -open_length. exact source_scope.
     }
     match goal with numbered_ok : nested_constructors_numbering _ _ children ?numbered_children |- _ =>
       destruct (children_origins _ _ sources_scope children_inv children_ok _ _ numbered_ok) as [sources origins]
     end.
     constructor; [|exact origins].
     refine (existT _ (@Build_nested_copy_origin
       {| nncopy_ind := ind; nncopy_instance := u; nncopy_arguments := args;
          nncopy_marker := marker; nncopy_constructors := numbered0 |}
       Γ heads assumptions context_scope closed container body nrec declared single independent sources capture_free) inv_t).
   + inversion numbering; subst. cbn.
     eapply nested_field_copy_origins_inv; [exact expanded|exact assumptions|exact context_scope| |eassumption|exact (ei_up inv inv_t)].
     exact term_scope.
   + inversion numbering; subst. cbn.
     eapply nested_field_copy_origins_inv; [exact expanded|exact assumptions|exact context_scope| |eassumption|exact (ei_upA inv inv_t)].
     cbn in term_scope. now move/andP: term_scope=> [_ term_scope].
 - destruct expanded as [heads Γ marker u args absent |
    heads Γ marker u na sA sB A B field rest field_ok rest_ok |
    heads Γ marker u na s b A B T c expanded |heads Γ marker u t reduct c reduced expanded];
    intros assumptions context_scope term_scope bindings next numbered numbering inv_t.
   + inversion numbering; subst. constructor.
   + inversion numbering; subst. cbn.
     apply All_app_inv.
     * eapply nested_field_copy_origins_inv; [exact field_ok|exact assumptions|exact context_scope| |eassumption|exact (ei_domain inv inv_t)].
       cbn in term_scope. move/andP: term_scope=> [scoped _]. exact scoped.
     * eapply nested_constructor_copy_origins_inv; [exact rest_ok|constructor; [reflexivity|exact assumptions]| | |eassumption|exact (ei_product inv inv_t)].
       -- rw closedn_ctx_cons. apply/andP; split; [exact context_scope|].
          cbn in term_scope. move/andP: term_scope=> [scoped _]. exact scoped.
       -- cbn in term_scope. move/andP: term_scope=> [_ scoped]. exact scoped.
   + eapply nested_constructor_copy_origins_inv; [exact expanded|exact assumptions|exact context_scope| |exact numbering|exact (ei_let inv inv_t)].
     exact (nested_capture_let_scoped _ _ _ _ _ _ _ term_scope).
   + eapply nested_constructor_copy_origins_inv; [exact expanded|exact assumptions|exact context_scope| |exact numbering|exact (ei_reduction inv reduced inv_t)].
     exact (positivity_reduction_closed _ _ _ _ reduced _ term_scope).
Defined.
End InvariantOrigins.

Definition nested_unit_invariant : expansion_invariant (fun _ _ => unit).
Proof.
 constructor; intros; try exact tt.
 match goal with |- All _ ?l => generalize l end.
 intro l. induction l as [|? ? IH]; constructor; [intros; exact tt|exact IH].
Defined.

Definition nested_field_copy_origins heads Γ t f
 (expanded : nested_field_expansion Σ owner md heads Γ t f)
 (assumptions : All (fun d => d.(decl_body) = None) Γ)
 (context_scope : closedn_ctx 0 Γ) (term_scope : closedn #|Γ| t)
 bindings next numbered (numbering : nested_field_numbering bindings next f numbered) :
 All (fun entry => nested_copy_origin entry.2) (nested_numbered_field_copies numbered) :=
 All_impl (nested_field_copy_origins_inv _ nested_unit_invariant heads Γ t f expanded assumptions
   context_scope term_scope bindings next numbered numbering tt) (fun _ o => projT1 o).

Definition nested_constructor_copy_origins heads Γ marker u t c
 (expanded : nested_container_expansion Σ owner md heads Γ marker u t c)
 (assumptions : All (fun d => d.(decl_body) = None) Γ)
 (context_scope : closedn_ctx 0 Γ) (term_scope : closedn #|Γ| t)
 bindings next numbered (numbering : nested_constructor_numbering bindings next c numbered) :
 All (fun entry => nested_copy_origin entry.2) (nested_numbered_constructor_copies numbered) :=
 All_impl (nested_constructor_copy_origins_inv _ nested_unit_invariant heads Γ marker u t c expanded
   assumptions context_scope term_scope bindings next numbered numbering tt) (fun _ o => projT1 o).


Definition nested_copy_abstraction copy (origin : nested_copy_origin copy) cd abstracted :=
 comparison_abstract_nested_constructor (convSpec0 typing)
   (Σ.1,(nco_block _ origin).(ind_universes)) copy.(nncopy_ind) copy.(nncopy_marker)
   (abstract_ind_instance (nco_block _ origin)) (nco_uniform _ origin)
   (firstn (nco_uniform _ origin)
     (to_extended_list (smash_context [] (nco_block _ origin).(ind_params))))
   (smash_context [] (nco_block _ origin).(ind_params))
   (nested_constructor_source copy.(nncopy_ind).(inductive_mind)
     (nco_block _ origin) (nco_body _ origin) cd) abstracted.
Definition nested_copy_child_expansion copy (origin : nested_copy_origin copy) child abstracted :=
 nested_container_expansion Σ owner md ((copy.(nncopy_marker),copy.(nncopy_instance))::nco_heads _ origin)
   (nco_context _ origin ,,, nested_open_context copy.(nncopy_instance) (nco_block _ origin)
     (nco_uniform _ origin) copy.(nncopy_arguments))
   copy.(nncopy_marker) copy.(nncopy_instance)
   (nested_constructor_instance copy.(nncopy_instance)
     (nested_open_arguments (nco_block _ origin) (nco_uniform _ origin) copy.(nncopy_arguments)) abstracted)
   (nested_numbered_constructor_erase child).
Definition nested_copy_capture_certificate copy (origin : nested_copy_origin copy) mask :=
 All2 (fun cd child => ∑ abstracted,
   nested_copy_abstraction copy origin cd abstracted *
   nested_copy_child_expansion copy origin child abstracted *
   capture_instance_certificate mask (nco_context _ origin) copy.(nncopy_instance)
     (firstn (nco_block _ origin).(ind_npars) copy.(nncopy_arguments)) abstracted)%type
   (nco_body _ origin).(ind_ctors) copy.(nncopy_constructors).

Theorem nested_copy_capture_correct copy (origin : nested_copy_origin copy) protected mask :
 capture_prune (nco_context _ origin) copy.(nncopy_arguments) protected = Some mask ->
 nested_copy_capture_certificate copy origin mask.
Proof.
 intro computed. pose proof (capture_prune_valid _ _ _ _ computed) as checked.
 move/andP: checked=> [/andP [dependencies roots] protection].
 assert (parameters : forallb (on_free_vars (capture_selected mask))
   (firstn (nco_block _ origin).(ind_npars) copy.(nncopy_arguments))).
 { apply All_forallb, All_firstn, forallb_All, roots. }
 pose proof (nco_constructors _ origin) as sources.
 unfold nested_copy_capture_certificate. eapply All2_impl; [exact sources|].
 intros cd child [abstracted [[scoped abstraction] expanded]].
 exists abstracted. split; [now split|].
 pose proof (capture_constructor_support _ copy.(nncopy_instance) _ _ parameters scoped) as support.
 unfold capture_instance_certificate. repeat split.
 - now apply capture_context_scoped.
 - now apply capture_term_scoped.
 - now apply capture_term_restore.
 - now apply capture_constructor_instance.
Qed.

Definition nested_copy_capture_plan copy protected :=
 ∑ origin : nested_copy_origin copy, ∑ mask,
   (capture_prune (nco_context _ origin) copy.(nncopy_arguments) protected = Some mask) *
   nested_copy_capture_certificate copy origin mask.
Theorem nested_copy_capture_total copy (origin : nested_copy_origin copy) protected :
 nested_copy_capture_plan copy protected.
Proof.
 destruct (capture_prune_total _ _ protected (nco_context_scoped _ origin)
   (nco_arguments_scoped _ origin)) as [mask computed].
 exists origin, mask. split; [exact computed|]. now eapply nested_copy_capture_correct.
Defined.

(** Keep the successful capture plan even when nonrecursion is impossible.
    A negative assessment is a proved obstruction, not a typing rejection. *)
Definition nested_copy_capture_assessment copy (origin : nested_copy_origin copy) mask protected :=
 ((All (fun d => capture_block_free owner d) (capture_context mask (nco_context _ origin))) +
 (forall other, capture_check (nco_context _ origin) copy.(nncopy_arguments) protected other ->
   capture_only (capture_block_free owner) other (nco_context _ origin) = false))%type.
Definition nested_copy_capture_assessed_plan copy protected :=
 ∑ origin : nested_copy_origin copy, ∑ mask,
   (capture_prune (nco_context _ origin) copy.(nncopy_arguments) protected = Some mask) *
   nested_copy_capture_certificate copy origin mask *
   nested_copy_capture_assessment copy origin mask protected.
Theorem nested_copy_capture_assess_plan copy protected :
 nested_copy_capture_plan copy protected -> nested_copy_capture_assessed_plan copy protected.
Proof.
 intros [origin [mask [computed correct]]]. exists origin,mask.
 split; [now split|]. exact (capture_prune_nonrecursive_decision owner _ _ _ _ computed).
Defined.
End Origins.

Section CheckedCaptures.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (base : global_env) (wfbase : wf base) (owner : kername) (md : mutual_inductive_body).
Let Σ := (base,md.(ind_universes)).

Lemma nested_numbered_block_origins expanded numbered next :
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources md) ->
 All2 (fun source c => nested_container_expansion Σ owner md [] []
   (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
   (nested_block_constructor_sources md) expanded ->
 nested_constructors_numbering [] next expanded numbered ->
 All (fun entry => nested_copy_origin Σ owner md entry.2)
   (nested_numbered_constructors_copies numbered).
Proof.
 intros scopes sources. revert next numbered scopes.
 induction sources as [|source c sources cs first rest IH]; intros next numbered scopes numbering.
 - inversion numbering; subst. constructor.
 - inversion scopes as [|? ? first_scope rest_scopes]; subst.
   inversion numbering as [|? ? ? ? first_numbered rest_numbered first_ok rest_ok]; subst.
   cbn. apply All_app_inv.
   + eapply (@nested_constructor_copy_origins cf gc Σ owner md gcc wfbase); [exact first|constructor|reflexivity|exact first_scope|exact first_ok].
   + exact (IH _ _ rest_scopes rest_ok).
Qed.

(** Capture masks are computed for every copy, with independently selectable
    protected variables. The original checked block supplies all scope premises. *)
Theorem nested_capture_checked_block
 (protected : nat -> nat -> bool) :
 fresh_global owner base.(declarations) -> on_udecl base.(universes) md.(ind_universes) ->
 on_inductive (lift_typing typing) Σ owner md ->
 ∑ expanded numbered,
   (All2 (fun source c => nested_container_expansion Σ owner md [] []
      (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
      (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered *
    All (fun entry => nested_copy_capture_plan Σ owner md entry.2 (protected entry.1))
      (nested_numbered_constructors_copies numbered))%type.
Proof.
 intros fresh universes checked.
 destruct (nested_number_checked_block Σ owner md checked) as [expanded [numbered [sources numbering]]].
 exists expanded, numbered. split; [now split|].
 pose proof (nested_checked_constructor_scopes base wfbase owner md fresh universes checked) as scopes.
 pose proof (nested_numbered_block_origins _ _ _ scopes sources numbering) as origins.
 eapply All_impl; [exact origins|]. intros entry origin.
 exact (nested_copy_capture_total Σ owner md entry.2 origin (protected entry.1)).
Defined.

Theorem nested_capture_checked_block_assessed (protected : nat -> nat -> bool) :
 fresh_global owner base.(declarations) -> on_udecl base.(universes) md.(ind_universes) ->
 on_inductive (lift_typing typing) Σ owner md ->
 ∑ expanded numbered,
   (All2 (fun source c => nested_container_expansion Σ owner md [] []
      (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
      (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered *
    All (fun entry => nested_copy_capture_assessed_plan Σ owner md entry.2 (protected entry.1))
      (nested_numbered_constructors_copies numbered))%type.
Proof.
 intros fresh universes checked.
 destruct (nested_capture_checked_block protected fresh universes checked)
   as [expanded [numbered [[sources assigned] plans]]].
 exists expanded,numbered. split; [now split|].
 eapply All_impl; [exact plans|]. intros entry plan. now apply nested_copy_capture_assess_plan.
Defined.
End CheckedCaptures.

(* ---- run 212: merged from ModelCopyCaptures.v ---- *)
Module ModelCopyCaptures.
(** Interpretation of each instantiated constructor is unchanged by its
    computed capture plan. Global-head translation and typing preservation are
    separate: both sides use the same global semantic environment. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory NestedCopyCaptures.ModelCapturePruning MetaRocq.SetModel.Nested.NestedCapturePruning NestedCopyCaptures.NestedCaptureOpening MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedExpansionNumbering.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Module ModelCopyCaptures (Import Z : IZFU).
Include ModelCapturePruning.ModelCapturePruning Z.
Import M.
Set Default Goal Selector "!".

Lemma capture_instance_interpretation mask Γ u parameters abstracted g v env :
 capture_instance_certificate mask Γ u parameters abstracted ->
 interp g v env (nested_constructor_instance u parameters abstracted) ≡
 interp g v (capture_environment mask env)
   (nested_constructor_instance u (map (capture_term mask) parameters) abstracted).
Proof.
 intros [[[context_scope term_scope] restored] commutes].
 refine (match commutes in _ = compressed return
   interp g v env (nested_constructor_instance u parameters abstracted) ≡
   interp g v (capture_environment mask env) compressed with eq_refl => _ end).
 refine (match restored in _ = original return
   interp g v env original ≡ interp g v (capture_environment mask env)
     (capture_term mask (nested_constructor_instance u parameters abstracted)) with eq_refl => _ end).
 exact (interp_rename g v (capture_up mask)
   (capture_term mask (nested_constructor_instance u parameters abstracted)) env).
Qed.

Section Copies.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
Record nested_copy_interpreted_constructor copy
 (origin : nested_copy_origin Σ owner md copy) mask g v env cd child := {
 nci_abstracted : term;
 nci_abstraction : nested_copy_abstraction Σ owner md copy origin cd nci_abstracted;
 nci_expansion : nested_copy_child_expansion Σ owner md copy origin child nci_abstracted;
 nci_interpretation :
   interp g v env (nested_constructor_instance copy.(nncopy_instance)
     (firstn (nco_block _ _ _ _ origin).(ind_npars) copy.(nncopy_arguments)) nci_abstracted) ≡
   interp g v (capture_environment mask env)
     (nested_constructor_instance copy.(nncopy_instance)
       (map (capture_term mask) (firstn (nco_block _ _ _ _ origin).(ind_npars) copy.(nncopy_arguments))) nci_abstracted)
}.
Theorem nested_copy_capture_interpretation copy
 (origin : nested_copy_origin Σ owner md copy) protected mask g v env :
 capture_prune (nco_context _ _ _ _ origin) copy.(nncopy_arguments) protected = Some mask ->
 All2 (nested_copy_interpreted_constructor copy origin mask g v env)
   (nco_body _ _ _ _ origin).(ind_ctors) copy.(nncopy_constructors).
Proof.
 intro computed. pose proof (nested_copy_capture_correct Σ owner md copy origin _ _ computed) as captures.
 eapply All2_impl; [exact captures|]. intros cd child [abstracted [[abstraction expansion] certificate]].
 refine (@Build_nested_copy_interpreted_constructor copy origin mask g v env cd child
   abstracted abstraction expansion _).
 exact (capture_instance_interpretation _ _ _ _ _ _ _ _ certificate).
Qed.
End Copies.

Section CheckedBlock.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (base : global_env) (wfbase : wf base) (owner : kername) (md : mutual_inductive_body).
Let Σ := (base,md.(ind_universes)).
Theorem nested_capture_checked_block_interpreted (protected : nat -> nat -> bool) g v
 (envs : nat -> nat -> ZFSet) :
 fresh_global owner base.(declarations) -> on_udecl base.(universes) md.(ind_universes) ->
 on_inductive (lift_typing typing) Σ owner md ->
 ∑ expanded numbered,
   (All2 (fun source c => nested_container_expansion Σ owner md [] []
      (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
      (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered *
    All (fun entry => ∑ origin : nested_copy_origin Σ owner md entry.2, ∑ mask,
      (capture_prune (nco_context _ _ _ _ origin) entry.2.(nncopy_arguments) (protected entry.1) = Some mask) *
      All2 (nested_copy_interpreted_constructor Σ owner md entry.2 origin mask g v (envs entry.1))
        (nco_body _ _ _ _ origin).(ind_ctors) entry.2.(nncopy_constructors))
      (nested_numbered_constructors_copies numbered))%type.
Proof.
 intros fresh universes checked.
 destruct (nested_capture_checked_block base wfbase owner md protected fresh universes checked)
   as [expanded [numbered [[sources numbering] captures]]].
 exists expanded, numbered. split; [now split|].
 eapply All_impl; [exact captures|]. intros entry [origin [mask [computed certificate]]].
 exists origin, mask. split; [exact computed|]. now eapply nested_copy_capture_interpretation.
Qed.
End CheckedBlock.
End ModelCopyCaptures.
End ModelCopyCaptures.

(* ---- run 212: merged from ModelGenericCopyCaptures.v ---- *)
Module ModelGenericCopyCaptures.
(** Generic constructor capture preserves interpretation of the entire residual
    telescope. Both sides use the same global semantic environment; translation
    of symbolic heads remains a separate obligation. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory NestedCopyCaptures.ModelCapturePruning MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedGenericExpansion MetaRocq.SetModel.Nested.NestedGenericCopyCaptures MetaRocq.SetModel.Nested.NestedGenericCopyCaptures.NestedGenericCaptureInstance.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Module ModelGenericCopyCaptures (Import Z : IZFU).
Include ModelCapturePruning.ModelCapturePruning Z.
Import M.
Set Default Goal Selector "!".

Lemma generic_capture_instance_interpretation mask Γ u nrec args container body abstracted g v env :
 generic_capture_instance_certificate mask Γ u nrec args container body abstracted ->
 interp g v env (nested_generic_constructor_instance u nrec args container body abstracted) ≡
 interp g v (capture_environment mask env)
   (nested_generic_constructor_instance u nrec (map (capture_term mask) args) container body abstracted).
Proof.
 intros [[[context_scope term_scope] restored] commutes].
 refine (match commutes in _ = compressed return
   interp g v env (nested_generic_constructor_instance u nrec args container body abstracted) ≡
   interp g v (capture_environment mask env) compressed with eq_refl => _ end).
 refine (match restored in _ = original return
   interp g v env original ≡ interp g v (capture_environment mask env)
     (capture_term mask (nested_generic_constructor_instance u nrec args container body abstracted)) with eq_refl => _ end).
 exact (interp_rename g v (capture_up mask)
   (capture_term mask (nested_generic_constructor_instance u nrec args container body abstracted)) env).
Qed.

Section Copies.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
Record generic_copy_interpreted_constructor copy
 (origin : generic_copy_origin Σ owner md copy) mask g v env cd child := {
 gci_abstracted : term;
 gci_abstraction : generic_copy_abstraction Σ owner md copy origin cd gci_abstracted;
 gci_expansion : generic_copy_child_expansion Σ owner md copy origin child gci_abstracted;
 gci_interpretation :
   interp g v env (nested_generic_constructor_instance copy.(nncopy_instance)
     (gco_uniform _ _ _ _ origin) copy.(nncopy_arguments)
     (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin) gci_abstracted) ≡
   interp g v (capture_environment mask env)
     (nested_generic_constructor_instance copy.(nncopy_instance) (gco_uniform _ _ _ _ origin)
       (map (capture_term mask) copy.(nncopy_arguments))
       (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin) gci_abstracted)
}.
Theorem generic_copy_capture_interpretation copy
 (origin : generic_copy_origin Σ owner md copy) protected mask g v env :
 capture_prune (gco_context _ _ _ _ origin) (firstn (gco_uniform _ _ _ _ origin) copy.(nncopy_arguments)) protected = Some mask ->
 All2 (generic_copy_interpreted_constructor copy origin mask g v env)
   (gco_body _ _ _ _ origin).(ind_ctors) copy.(nncopy_constructors).
Proof.
 intro computed. pose proof (generic_copy_capture_correct Σ owner md copy origin _ _ computed) as captures.
 eapply All2_impl; [exact captures|]. intros cd child [abstracted [[abstraction expansion] certificate]].
 refine (@Build_generic_copy_interpreted_constructor copy origin mask g v env cd child
   abstracted abstraction expansion _).
 eapply generic_capture_instance_interpretation. exact certificate.
Qed.
End Copies.

Section Block.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) (owner : kername) (md : mutual_inductive_body).
Theorem generic_capture_block_interpreted (protected : nat -> nat -> bool) g v
 (envs : nat -> nat -> ZFSet) :
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources md) ->
 generic_block_positive Σ owner md ->
 ∑ expanded numbered,
   (All2 (fun source c => generic_container_expansion Σ owner md [] []
      (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
      (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered *
    All (fun entry => ∑ origin : generic_copy_origin Σ owner md entry.2, ∑ mask,
      (capture_prune (gco_context _ _ _ _ origin) (firstn (gco_uniform _ _ _ _ origin) entry.2.(nncopy_arguments)) (protected entry.1) = Some mask) *
      All2 (generic_copy_interpreted_constructor Σ owner md entry.2 origin mask g v (envs entry.1))
        (gco_body _ _ _ _ origin).(ind_ctors) entry.2.(nncopy_constructors))
      (nested_numbered_constructors_copies numbered))%type.
Proof.
 intros scopes positive.
 destruct (generic_capture_block Σ wfΣ owner md protected scopes positive)
   as [expanded [numbered [[sources numbering] captures]]].
 exists expanded, numbered. split; [now split|].
 eapply All_impl; [exact captures|]. intros entry [origin [mask [computed certificate]]].
 exists origin, mask. split; [exact computed|]. now eapply generic_copy_capture_interpretation.
Qed.
End Block.
End ModelGenericCopyCaptures.
End ModelGenericCopyCaptures.

(* ---- run 212: merged from ModelHeadCaptureSupport.v ---- *)
Module ModelHeadCaptureSupport.
(** Capture compression preserves interpretation after symbolic arity-head
    translation. Correspondence with the original global environment is separate. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory NestedCopyCaptures.ModelCapturePruning MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport.
Module ModelHeadCaptureSupport (Import Z : IZFU).
Include ModelCapturePruning.ModelCapturePruning Z.
Import M.
Theorem nested_head_capture_interpretation Γ bindings t protected mask g v env :
 capture_prune Γ (t::nested_head_capture_roots bindings) protected = Some mask ->
 interp g v env (nested_translate_heads (nested_lift_head_translation (nested_head_lookup bindings)) 0 t) ≡
 interp g v (capture_environment mask env) (nested_captured_head_translation mask bindings t).
Proof.
 intro computed.
 pose proof (nested_head_capture_correct Γ bindings t protected mask computed) as certificate.
 destruct certificate as [[context_scope term_scope] restored].
 refine (match restored in _ = original return
   interp g v env original ≡ interp g v (capture_environment mask env)
     (nested_captured_head_translation mask bindings t) with eq_refl => _ end).
 exact (interp_rename g v (capture_up mask) (nested_captured_head_translation mask bindings t) env).
Qed.
End ModelHeadCaptureSupport.
End ModelHeadCaptureSupport.

(* ---- run 212: merged from ModelHeadTranslation.v ---- *)
Module ModelHeadTranslation.
(** Interpret a symbolic arity as a target family applied to captured values.
    This proves semantic substitution of arity heads, including occurrences in
    annotations and under binders. Relating these aliases to source declarations
    remains a separate fixed-point and typing obligation. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICInduction.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory NestedCopyCaptures.ModelHeadCaptureSupport MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport.
Import Stdlib.Logic.StrictProp Stdlib.micromega.Lia Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Module ModelHeadTranslation (Import Z : IZFU).
Include ModelHeadCaptureSupport.ModelHeadCaptureSupport Z.
Import M.

Definition nested_head_aliases g root (ρ : inductive -> Instance.t -> option nested_head_target) : genv :=
 {| g_const := g.(g_const);
    g_ind := fun ind u v args => match ρ ind u with
      | None => g.(g_ind) ind u v args
      | Some target => g.(g_ind) target.(nht_inductive) target.(nht_instance) v
         (map (interp g v root) target.(nht_prefix) ++ args)
      end;
    g_ctor := g.(g_ctor); g_branch := g.(g_branch) |}.
Definition nested_outer_assignment k (γ root : nat -> ZFSet) : SProp := forall i, γ (k+i) ≡ root i.
Lemma nested_outer_assignment_cons k γ root a :
 nested_outer_assignment k γ root -> nested_outer_assignment (S k) (scons a γ) root.
Proof. exact (fun h => h). Qed.
Lemma nested_outer_assignment_context k γ root n vals :
 nested_outer_assignment k γ root -> nested_outer_assignment (n+k) (ctx_env n vals γ) root.
Proof.
 intros agrees i. unfold ctx_env. destruct (Nat.ltb_spec (n+k+i) n); [lia|].
 replace (n+k+i-n) with (k+i) by lia. apply agrees.
Qed.

Lemma nested_head_alias_interpretation_box g root ρ v t :
 Box (forall k γ, nested_outer_assignment k γ root ->
 interp (nested_head_aliases g root ρ) v γ t ≡
 interp g v γ (nested_translate_heads (nested_lift_head_translation ρ) k t)).
Proof.
 induction t using term_forall_list_ind; constructor; intros k γ outer;
   cbn [interp nested_translate_heads]; try reflexivity.
 - destruct IHt1 as [domain], IHt2 as [codomain].
   destruct Sort.is_propositional.
   + apply propPi_ext; [now apply domain|]. intros a _. apply codomain. now apply nested_outer_assignment_cons.
   + apply setPi_ext; [now apply domain|]. intros a _. apply codomain. now apply nested_outer_assignment_cons.
 - destruct IHt1 as [domain], IHt3 as [body].
   destruct Sort.is_propositional; [reflexivity|]. apply lam_ext; [now apply domain|].
   intros a _. apply body. now apply nested_outer_assignment_cons.
 - destruct IHt1 as [value], IHt3 as [body].
   refine (trans (body (S k) _ (nested_outer_assignment_cons _ _ _ _ outer)) _).
   apply interp_ext. intros [|i]; [now apply value|reflexivity].
 - destruct IHt3 as [fn], IHt4 as [arg]. destruct Sort.is_propositional; [reflexivity|].
   exact (fequal2 app (fn k γ outer) (arg k γ outer)).
 - assert (arguments : map (interp (nested_head_aliases g root ρ) v γ) args ≡
     map (interp g v γ) (map (nested_translate_heads (nested_lift_head_translation ρ) k) args)).
   { rw map_map. apply map_eqS. eapply All_impl; [exact X|]. intros a [h]. constructor. now apply h. }
   cbn [g_ind nested_head_aliases]. unfold nested_lift_head_translation.
   destruct (ρ i u) as [target|]; cbn [option_map nested_lift_head_target interp nht_inductive nht_instance nht_prefix].
   + rw map_app map_map. apply fequal. apply fequal2; [|exact arguments].
     apply map_eqS. eapply All_impl; [apply All_True|]. intros a _. constructor.
     refine (sym (trans (interp_lift0 g v k a γ) _)). apply interp_ext. exact outer.
   + apply fequal. exact arguments.
 - apply fequal. rw map_map. apply map_eqS. eapply All_impl; [exact X|].
   intros a [h]. constructor. now apply h.
 - destruct X as [params _]. destruct IHt as [scrutinee].
   destruct Sort.is_propositional; [reflexivity|].
   change (case_val (nested_head_aliases g root ρ) v γ ind p l
     (map (interp (nested_head_aliases g root ρ) v γ) (pparams p))
     (interp (nested_head_aliases g root ρ) v γ t) ≡
     case_val g v γ ind p (map_branches_k (nested_translate_heads (nested_lift_head_translation ρ)) id k l)
       (map (interp g v γ) (map (nested_translate_heads (nested_lift_head_translation ρ) k) (pparams p)))
       (interp g v γ (nested_translate_heads (nested_lift_head_translation ρ) k t))).
   refine (trans (case_val_args _ _ _ _ _ _ _
     (map (interp g v γ) (map (nested_translate_heads (nested_lift_head_translation ρ) k) (pparams p))) _
     (interp g v γ (nested_translate_heads (nested_lift_head_translation ρ) k t)) _ _) _).
   + rw map_map. apply map_eqS. eapply All_impl; [exact params|]. intros a [h]. constructor. now apply h.
   + now apply scrutinee.
   + unfold case_val. apply fequal. rw mapi_map. apply mapi_eqS.
     eapply All_impl; [exact X0|]. intros br [_ [h]]. constructor. intros index. cbn.
     apply h. now apply nested_outer_assignment_context.
 - destruct IHt as [value]. destruct Sort.is_propositional; [reflexivity|].
   exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (value k γ outer)).
 - rw length_map !map_map. apply fix_val_ext.
   + apply map_eqS. eapply All_impl; [exact X|]. intros d [[h] _]. constructor. cbn. now apply h.
   + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [h]]. constructor. intros vals. cbn.
     apply h. now apply nested_outer_assignment_context.
 - destruct IHt as [h]. exact (h k γ outer).
 - destruct IHt2 as [h]. exact (h k γ outer).
 - destruct IHt as [h]. exact (h k γ outer).
Qed.

Theorem nested_head_alias_interpretation g root ρ v t :
 interp (nested_head_aliases g root ρ) v root t ≡
 interp g v root (nested_translate_heads (nested_lift_head_translation ρ) 0 t).
Proof.
 destruct (nested_head_alias_interpretation_box g root ρ v t) as [h].
 apply h. intros i. reflexivity.
Qed.
Theorem nested_head_alias_certificate_interpretation Γ bindings t mask g v root :
 nested_head_capture_certificate mask Γ bindings t ->
 interp (nested_head_aliases g root (nested_head_lookup bindings)) v root t ≡
 interp g v (capture_environment mask root) (nested_captured_head_translation mask bindings t).
Proof.
 intros [[context_scope term_scope] restored].
 refine (trans (nested_head_alias_interpretation g root _ v t) _).
 refine (match restored in _ = original return
   interp g v root original ≡ interp g v (capture_environment mask root)
     (nested_captured_head_translation mask bindings t) with eq_refl => _ end).
 exact (interp_rename g v (capture_up mask) (nested_captured_head_translation mask bindings t) root).
Qed.
Theorem nested_head_alias_capture_interpretation Γ bindings t protected mask g v root :
 capture_prune Γ (t::nested_head_capture_roots bindings) protected = Some mask ->
 interp (nested_head_aliases g root (nested_head_lookup bindings)) v root t ≡
 interp g v (capture_environment mask root) (nested_captured_head_translation mask bindings t).
Proof.
 intro computed. exact (trans (nested_head_alias_interpretation g root _ v t)
   (nested_head_capture_interpretation Γ bindings t protected mask g v root computed)).
Qed.
End ModelHeadTranslation.
End ModelHeadTranslation.

(* ---- run 212: merged from ModelGenericHeadCaptures.v ---- *)
Module ModelGenericHeadCaptures.
(** Semantic correspondence for translated generic copy constructors. The source
    side interprets symbolic arities as explicit aliases of target families. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory NestedCopyCaptures.ModelHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport MetaRocq.SetModel.Nested.NestedGenericCopyCaptures MetaRocq.SetModel.Nested.NestedGenericHeadCaptures MetaRocq.SetModel.Nested.NestedGenericMaterialCaptures MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedGenericExpansion.
Module ModelGenericHeadCaptures (Import Z : IZFU).
Include ModelHeadTranslation.ModelHeadTranslation Z.
Import M.
Section Copies.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
Record generic_head_interpreted_constructor copy (origin : generic_copy_origin Σ owner md copy)
 target u mask external g v root cd child := {
 ghi_abstracted : term;
 ghi_abstraction : generic_copy_abstraction Σ owner md copy origin cd ghi_abstracted;
 ghi_expansion : generic_copy_child_expansion Σ owner md copy origin child ghi_abstracted;
 ghi_interpretation :
   interp (nested_head_aliases g root (nested_head_lookup
     (generic_copy_head_bindings copy target u mask external))) v root
     (generic_head_copy_instance Σ owner md copy origin ghi_abstracted) ≡
   interp g v (capture_environment mask root)
     (nested_captured_head_translation mask (generic_copy_head_bindings copy target u mask external)
       (generic_head_copy_instance Σ owner md copy origin ghi_abstracted))
}.
Theorem generic_head_capture_interpretation copy (origin : generic_copy_origin Σ owner md copy)
 target u mask external protected g v root :
 capture_prune (gco_context _ _ _ _ origin) (generic_head_capture_roots Σ owner md copy origin external) protected = Some mask ->
 All2 (generic_head_interpreted_constructor copy origin target u mask external g v root)
   (gco_body _ _ _ _ origin).(ind_ctors) copy.(nncopy_constructors).
Proof.
 intro computed.
 pose proof (generic_head_capture_correct Σ owner md copy origin target u mask external protected computed) as certificates.
 eapply All2_impl; [exact certificates|].
 intros cd child [abstracted [[abstraction expansion] certificate]].
 refine (@Build_generic_head_interpreted_constructor copy origin target u mask external g v root cd child
   abstracted abstraction expansion _).
 now apply (nested_head_alias_certificate_interpretation (gco_context _ _ _ _ origin)).
Qed.
(** Material plans discard fixed parameters that do not occur in the
    constructors. Their own computed support certificate supplies semantics. *)
Record generic_material_interpreted_constructor copy
 (origin : generic_copy_origin Σ owner md copy) target u external protected
 (plan : generic_material_capture_plan Σ owner md copy origin external protected) g v root t := {
 gmi_interpretation :
   interp (nested_head_aliases g root (nested_head_lookup
     (generic_copy_head_bindings copy target u (gmcp_mask _ _ _ _ _ _ _ plan)
       (capture_type_head_bindings external)))) v root t ≡
   interp g v (capture_environment (gmcp_mask _ _ _ _ _ _ _ plan) root)
     (nested_captured_head_translation (gmcp_mask _ _ _ _ _ _ _ plan)
       (generic_copy_head_bindings copy target u (gmcp_mask _ _ _ _ _ _ _ plan)
         (capture_type_head_bindings external)) t)
}.
Theorem generic_material_capture_interpretation copy (origin : generic_copy_origin Σ owner md copy)
 target u external protected (plan : generic_material_capture_plan Σ owner md copy origin external protected) g v root :
 All (generic_material_interpreted_constructor copy origin target u external protected plan g v root)
   (gms_terms _ _ _ _ _ (gmcp_sources _ _ _ _ _ _ _ plan)).
Proof.
 eapply All_impl; [exact (generic_material_constructors_capture Σ owner md copy origin
   target u external protected plan)|].
 intros t certificate. constructor.
 exact (nested_head_alias_certificate_interpretation (gco_context _ _ _ _ origin)
   _ _ _ _ _ _ certificate).
Qed.
End Copies.
Section Blocks.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) (owner : kername) (md : mutual_inductive_body).
Theorem generic_head_capture_block_interpreted target u (protected : nat -> nat -> bool)
 (policy : generic_head_binding_policy Σ owner md) g v (roots : nat -> nat -> ZFSet) :
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources md) ->
 generic_block_positive Σ owner md ->
 ∑ expanded numbered,
   (All2 (fun source c => generic_container_expansion Σ owner md [] []
      (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
      (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered *
    All (fun entry => ∑ origin : generic_copy_origin Σ owner md entry.2, ∑ bindings mask,
      (capture_prune (gco_context _ _ _ _ origin)
         (generic_head_capture_roots Σ owner md entry.2 origin bindings) (protected entry.1) = Some mask) *
      All2 (generic_head_interpreted_constructor Σ owner md entry.2 origin
        (mkInd target (#|md.(ind_bodies)| + entry.1)) u mask bindings g v (roots entry.1))
        (gco_body _ _ _ _ origin).(ind_ctors) entry.2.(nncopy_constructors))
      (nested_numbered_constructors_copies numbered))%type.
Proof.
 intros scopes positive.
 destruct (generic_head_capture_block Σ wfΣ owner md target u protected policy scopes positive)
   as [expanded [numbered [[sources numbering] plans]]].
 exists expanded, numbered. split; [now split|].
 eapply All_impl; [exact plans|]. intros entry [origin [bindings [mask computed constructors]]].
 exists origin, bindings, mask. split; [exact computed|].
 now apply (generic_head_capture_interpretation Σ owner md entry.2 origin _ _ _ _ (protected entry.1)).
Qed.
End Blocks.
End ModelGenericHeadCaptures.
End ModelGenericHeadCaptures.

(* ---- run 212: merged from ModelGenericLexicalCaptures.v ---- *)
Module ModelGenericLexicalCaptures.
(** Semantic correspondence for translated generic copy constructors. The source
    side interprets symbolic arities as explicit aliases of target families. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory NestedCopyCaptures.ModelHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport MetaRocq.SetModel.Nested.NestedGenericCopyCaptures MetaRocq.SetModel.Nested.NestedGenericHeadCaptures MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedGenericExpansion.
Import NestedCopyCaptures.ModelGenericHeadCaptures MetaRocq.SetModel.Nested.NestedGenericLexicalCaptures.
Module ModelGenericLexicalCaptures (Import Z : IZFU).
Include ModelGenericHeadCaptures.ModelGenericHeadCaptures Z.
Section Blocks.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) (owner : kername) (md : mutual_inductive_body).
Theorem generic_lexical_capture_block_interpreted target u (protected : nat -> nat -> bool)
 g v (roots : nat -> nat -> ZFSet) :
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources md) ->
 generic_block_positive Σ owner md ->
 ∑ expanded numbered,
   (All2 (fun source c => generic_container_expansion Σ owner md [] []
      (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
      (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered *
    All (fun entry => ∑ origin : generic_copy_origin Σ owner md entry.2, ∑ bindings mask,
      (capture_prune (gco_context _ _ _ _ origin)
         (generic_head_capture_roots Σ owner md entry.2 origin bindings) (protected entry.1) = Some mask) *
      All2 (generic_head_interpreted_constructor Σ owner md entry.2 origin
        (mkInd target (#|md.(ind_bodies)| + entry.1)) u mask bindings g v (roots entry.1))
        (gco_body _ _ _ _ origin).(ind_ctors) entry.2.(nncopy_constructors))
      (nested_numbered_constructors_copies numbered))%type.
Proof.
 intros scopes positive.
 destruct (generic_lexical_capture_block Σ wfΣ owner target md u protected scopes positive)
   as [expanded [numbered [[sources numbering] plans]]].
 exists expanded, numbered. split; [now split|].
 eapply All_impl; [exact plans|]. intros entry [origin [bindings [mask computed constructors]]].
 exists origin, bindings, mask. split; [exact computed|].
 now apply (generic_head_capture_interpretation Σ owner md entry.2 origin _ _ _ _ (protected entry.1)).
Qed.
End Blocks.
End ModelGenericLexicalCaptures.
End ModelGenericLexicalCaptures.

(* ---- run 212: merged from ModelNestedCapture.v ---- *)
Module ModelNestedCapture.
(** Captured indices interpreted in PCUIC environments. These equations connect
    semantic specialization to the existing substitution interpretation. They
    do not assert that an arbitrary container has the required constructor view. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.Syntax.PCUICUnivSubst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.ModelTelescope NestedCopyCaptures.NestedCapturedParameters MetaRocq.SetModel.Nested.NestedFixedPoint.
Module ModelNestedCapture (Import Z : IZFU).
Module Import M := ModelTelescope.ModelTelescope Z.
Set Default Goal Selector "!".
Section Capture.
Context {I J : Set}
 (G : nested_pred I -> ZFSet -> nested_pred J -> nested_pred J)
 (Gmono : forall X X' e Y Y', nested_le X X' -> nested_le Y Y' -> nested_le (G X e Y) (G X' e Y')).

Lemma interpreted_capture_specialization X g v env capture j :
 nested_lfp (G X (interp g v env capture)) j ↔
 nested_lfp (captured_operator G X) (interp g v env capture,j).
Proof. apply captured_lfp_slice, Gmono. Qed.

Lemma interpreted_capture_substitution X g v env s k capture j :
 nested_lfp (captured_operator G X) (interp g v env (subst s k capture),j) ↔
 nested_lfp (G X (interp g v (subst_env g v s k env) capture)) j.
Proof.
 refine (transpS (fun e => nested_lfp (captured_operator G X) (e,j) ↔
   nested_lfp (G X (interp g v (subst_env g v s k env) capture)) j)
   (sym (interp_subst g v s k capture env)) _).
 split; intro h.
 - exact (sndS (captured_lfp_slice G Gmono X _ j) h).
 - exact (fstS (captured_lfp_slice G Gmono X _ j) h).
Qed.

Lemma interpreted_capture_context_substitution X g v env s capture j :
 nested_lfp (captured_operator G X) (interp g v env (subst0 s capture),j) ↔
 nested_lfp (G X (interp g v (ctx_env #|s| (map (interp g v env) s) env) capture)) j.
Proof.
 refine (transpS (fun e => nested_lfp (captured_operator G X) (e,j) ↔
   nested_lfp (G X (interp g v (ctx_env #|s| (map (interp g v env) s) env) capture)) j)
   (sym (interp_subst_list g v s capture env)) _).
 split; intro h.
 - exact (sndS (captured_lfp_slice G Gmono X _ j) h).
 - exact (fstS (captured_lfp_slice G Gmono X _ j) h).
Qed.

(** Universe substitution changes the capture's valuation. The remaining
    semantic parameters X and index j are held fixed by this equation. *)
Lemma interpreted_capture_universe_substitution X g v env u capture j (hg : genv_ok g) :
 nested_lfp (captured_operator G X) (interp g v env capture@[u],j) ↔
 nested_lfp (G X (interp g (subst_instance_valuation u v) env capture)) j.
Proof.
 refine (transpS (fun e => nested_lfp (captured_operator G X) (e,j) ↔
   nested_lfp (G X (interp g (subst_instance_valuation u v) env capture)) j)
   (sym (interp_subst_instance g v u capture env hg)) _).
 split; intro h.
 - exact (sndS (captured_lfp_slice G Gmono X _ j) h).
 - exact (fstS (captured_lfp_slice G Gmono X _ j) h).
Qed.
End Capture.

(** A typing-style captured result type is evaluated in the substituted
    environment, not discarded or read in the old binder context. *)
Example interpreted_all_capture_substitution {A : Set} (R : nested_pred (A * ZFSet))
 g v env s k capture a :
 nested_lfp (captured_operator captured_all_step R)
   (interp g v env (subst s k capture), [a]) ↔
 R (a, interp g v (subst_env g v s k env) capture).
Proof.
 refine (transpS (fun e => nested_lfp (captured_operator captured_all_step R) (e,[a]) ↔
   R (a, interp g v (subst_env g v s k env) capture))
   (sym (interp_subst g v s k capture env)) _).
 apply captured_all_singleton.
Qed.
End ModelNestedCapture.
End ModelNestedCapture.
