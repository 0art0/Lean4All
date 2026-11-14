(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils PartialFixpoint CertifiedShortcut.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts.
From Partial Require Import Util Partial PFix.

Definition template_shortcut_driver declarations universes
 (reference : template_split_driver declarations universes)
 (proposal : forall q, partial (option (template_split_response q)))
 (selected : template_split_request -> bool) :
 template_split_driver declarations universes :=
 {| template_backend_completed := @template_backend_completed _ _ reference;
    template_backend_prefer_split := true;
    template_split_body := @template_split_body _ _ reference;
    template_split_execute := shortcut_run (@template_split_body _ _ reference) proposal selected |}.

Definition template_shortcut_backend declarations universes
 (reference : template_split_backend declarations universes)
 (proposal : forall q, partial (option (template_split_response q)))
 (selected : template_split_request -> bool)
 (sound : proposal_sound (@template_split_body _ _ reference) proposal)
 (total : proposal_total proposal) : template_split_backend declarations universes.
Proof.
 refine {| template_backend_driver := template_shortcut_driver _ _ reference proposal selected;
   template_split_body_step := @template_split_body_step _ _ reference |}.
 - intros q witness.
   eapply shortcut_graph_sound; [exact sound|].
   apply computational_pfix_graph.

 - intros q result execution. now apply (proj2 (shortcut_run_reference _ _ selected sound total q result)).
Defined.
