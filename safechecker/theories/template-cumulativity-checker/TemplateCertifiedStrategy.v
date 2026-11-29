(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils PartialFixpoint CertifiedShortcut.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateCertifiedConversionProbe.
From Partial Require Import Util Partial PFix.

(** Exact reference execution. Native extraction may reuse a completed WHNF
    observation only within this fixed request body. The supplied result is
    constrained by equality to the original computational fixed point. *)
Definition template_share_whnf
 (body : forall q, orec template_split_request template_split_response
   (template_split_response q)) (q : template_split_request)
 (checked : { result : partial (template_split_response q) |
    result = computational_pfix body q }) := proj1_sig checked.

Lemma template_share_whnf_exact body q checked :
 template_share_whnf body q checked = computational_pfix body q.
Proof. exact (proj2_sig checked). Qed.

(** Outer execution routing and inner proposal scheduling are independent.
    In particular a declined arithmetic proposal may still need the certified
    executor for recursive requests beneath an ordinary projection. *)
Definition template_reselect_driver declarations universes
 (reference : template_split_driver declarations universes)
 (selected : template_split_request -> bool) :
 template_split_driver declarations universes :=
 {| template_backend_completed := @template_backend_completed _ _ reference;
    template_backend_prefer_split := @template_backend_prefer_split _ _ reference;
    template_backend_execute_selected := selected;
    template_backend_conversion_probe := @template_backend_conversion_probe _ _ reference;
    template_split_body := @template_split_body _ _ reference;
    template_split_execute := @template_split_execute _ _ reference |}.

Definition template_reselect_backend declarations universes
 (reference : template_split_backend declarations universes)
 (selected : template_split_request -> bool) :
 template_split_backend declarations universes.
Proof.
 refine {| template_backend_driver := template_reselect_driver _ _ reference selected |}.
 - exact (@template_split_body_step _ _ reference).
 - exact (@template_split_execute_graph _ _ reference).
 - exact (@template_split_graph_execute _ _ reference).
Defined.

(** A probe changes speculative conversion only; the reference body and its
    certified executor are retained verbatim. Probe soundness is supplied by
    the source contract of the caller. *)
Definition template_reprobe_driver declarations universes
 (reference : template_split_driver declarations universes)
 (probe : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool)) :
 template_split_driver declarations universes :=
 {| template_backend_completed := @template_backend_completed _ _ reference;
    template_backend_prefer_split := @template_backend_prefer_split _ _ reference;
    template_backend_execute_selected := @template_backend_execute_selected _ _ reference;
    template_backend_conversion_probe := probe;
    template_split_body := @template_split_body _ _ reference;
    template_split_execute := @template_split_execute _ _ reference |}.

Definition template_reprobe_backend declarations universes
 (reference : template_split_backend declarations universes)
 (probe : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool)) :
 template_split_backend declarations universes.
Proof.
 refine {| template_backend_driver := template_reprobe_driver _ _ reference probe |}.
 - exact (@template_split_body_step _ _ reference).
 - exact (@template_split_execute_graph _ _ reference).
 - exact (@template_split_graph_execute _ _ reference).
Defined.

Definition template_shortcut_driver declarations universes
 (reference : template_split_driver declarations universes)
 (proposal : forall q, partial (option (template_split_response q)))
 (selected : template_split_request -> bool)
 (selected_terms : T.term -> T.term -> bool) :
 template_split_driver declarations universes :=
 {| template_backend_completed := @template_backend_completed _ _ reference;
    template_backend_prefer_split := false;
    template_backend_execute_selected := selected;
    template_backend_conversion_probe := fun Γ t u =>
      if selected_terms t u then
        template_conversion_proposal_with (@template_split_execute _ _ reference) proposal Γ t u
      else p_ret None;
    template_split_body := @template_split_body _ _ reference;
    template_split_execute := fun q =>
      template_share_whnf
        (shortcut_body (@template_split_body _ _ reference) proposal selected) q
        (@exist _ (fun result => result = computational_pfix
          (shortcut_body (@template_split_body _ _ reference) proposal selected) q)
          (shortcut_run (@template_split_body _ _ reference) proposal selected q) eq_refl) |}.

Definition template_shortcut_backend declarations universes
 (reference : template_split_backend declarations universes)
 (proposal : forall q, partial (option (template_split_response q)))
 (selected : template_split_request -> bool)
 (selected_terms : T.term -> T.term -> bool)
 (sound : proposal_sound (@template_split_body _ _ reference) proposal)
 (total : proposal_total proposal) : template_split_backend declarations universes.
Proof.
 refine {| template_backend_driver := template_shortcut_driver _ _ reference proposal selected selected_terms;
   template_split_body_step := @template_split_body_step _ _ reference |}.
 - intros q witness.
   eapply shortcut_graph_sound; [exact sound|].
   apply computational_pfix_graph.

 - intros q result execution. now apply (proj2 (shortcut_run_reference _ _ selected sound total q result)).
Defined.
