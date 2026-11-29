(* Distributed under the terms of the MIT license. *)
(** An inference-mode proposal never falls back to the split comparator. It
    either certifies a Boolean answer or declines, leaving the caller free to
    retain its ordinary comparison policy. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts.
From Partial Require Import Util Partial PFix.

Definition template_conversion_proposal_with
 (run : forall q, partial (template_split_response q))
 (proposal : forall q, partial (option (template_split_response q))) Γ t u :
 partial (option bool) :=
 p_bind (run (split_local (request_infer Γ t))) (fun inferred =>
 match inferred with
 | None => p_ret None
 | Some A => p_bind (run (split_local (request_infer Γ u))) (fun inferred' =>
   match inferred' with
   | None => p_ret None
   | Some B => p_bind (template_join_with run Γ A B) (fun joined =>
     match joined with
     | Some (Some J) => p_bind (run (split_local (request_sort Γ J))) (fun sorted =>
       match sorted with
       | Some sJ => p_bind (proposal (split_compare Γ J sJ Γ J sJ t u))
         (fun proposed => p_ret (match proposed with Some (Some b) => Some b | _ => None end))
       | None => p_ret None
       end)
     | _ => p_ret None
     end)
   end)
 end).

Lemma template_probe_bind_inv {A B} (a : partial A) (f : A -> partial B) v :
 p_bind a f ↦ v -> exists w, a ↦ w /\ f w ↦ v.
Proof.
 intros [d result]. pose proof d as d'. destruct d' as [first second].
 exists (value a first). split.
 - split; [exact first|]. intros witness. f_equal. apply proof_irrelevance.
 - split; [exact second|]. intros witness.
   rewrite <- (result (proof_pair first witness)). reflexivity.
Qed.
Lemma template_probe_return_inv {A} (x y : A) : p_ret x ↦ y -> x = y.
Proof. intros [d result]. exact (result d). Qed.

Lemma template_conversion_proposal_sound run proposal
 (sound : forall q result, proposal q ↦ Some result -> run q ↦ result)
 Γ t u answer :
 template_conversion_proposal_with run proposal Γ t u ↦ Some answer ->
 infer_template_conversion_with run Γ t u ↦ Some answer.
Proof.
 unfold template_conversion_proposal_with.
 intro execution. apply template_probe_bind_inv in execution as [[A|] [left rest]].
 2: { apply template_probe_return_inv in rest. discriminate. }
 apply template_probe_bind_inv in rest as [[B|] [right rest]].
 2: { apply template_probe_return_inv in rest. discriminate. }
 apply template_probe_bind_inv in rest as [[[J|]|] [joined rest]].
 2,3: apply template_probe_return_inv in rest; discriminate.
 apply template_probe_bind_inv in rest as [[s|] [sorted rest]].
 2: { apply template_probe_return_inv in rest. discriminate. }
 apply template_probe_bind_inv in rest as [[[b|]|] [proposed rest]].
 2,3: apply template_probe_return_inv in rest; discriminate.
 apply template_probe_return_inv in rest. injection rest as <-.
 unfold infer_template_conversion_with.
 eapply hasdef_bind; [exact left|].
 eapply hasdef_bind; [exact right|].
 eapply hasdef_bind; [exact joined|].
 eapply hasdef_bind; [exact sorted|].
 exact (sound _ _ proposed).
Qed.

Lemma template_conversion_proposal_total run proposal
 (total : forall q, defined (proposal q)) Γ t u result :
 infer_template_conversion_with run Γ t u ↦ result ->
 exists proposed, template_conversion_proposal_with run proposal Γ t u ↦ proposed.
Proof.
 unfold infer_template_conversion_with, template_conversion_proposal_with.
 intro execution. apply template_probe_bind_inv in execution as [[A|] [left rest]].
 2: { exists None. eapply hasdef_bind; [exact left|apply hasdef_ret]. }
 apply template_probe_bind_inv in rest as [[B|] [right rest]].
 2: { exists None. eapply hasdef_bind; [exact left|].
      eapply hasdef_bind; [exact right|apply hasdef_ret]. }
 apply template_probe_bind_inv in rest as [[[J|]|] [joined rest]].
 2,3: exists None; eapply hasdef_bind; [exact left|];
      eapply hasdef_bind; [exact right|];
      eapply hasdef_bind; [exact joined|apply hasdef_ret].
 apply template_probe_bind_inv in rest as [[s|] [sorted rest]].
 2: { exists None. eapply hasdef_bind; [exact left|].
      eapply hasdef_bind; [exact right|].
      eapply hasdef_bind; [exact joined|].
      eapply hasdef_bind; [exact sorted|apply hasdef_ret]. }
 pose proof (total (split_compare Γ J s Γ J s t u)) as available.
 exists (match value _ available with Some (Some b) => Some b | _ => None end).
 eapply hasdef_bind; [exact left|].
 eapply hasdef_bind; [exact right|].
 eapply hasdef_bind; [exact joined|].
 eapply hasdef_bind; [exact sorted|].
 eapply hasdef_bind; [|apply hasdef_ret].
 split; [exact available|intros other; apply unique_value].
Qed.
