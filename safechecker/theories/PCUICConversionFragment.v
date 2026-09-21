(* Distributed under the terms of the MIT license. *)
(** Decide the declaration restrictions used by conversion. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICTypeJoin PCUICCumulTypingCore PCUICOpenStatementsCore.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal PCUICNormalInjectivity PCUICAlgoConv
  PCUICAlgoConvCompleteness PCUICAlgoConvInversion.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma is_assumption_context_spec Γ :
  is_assumption_context Γ = true <-> assumption_context Γ.
Proof.
  induction Γ as [|[na [b|] A] Γ IH]; cbn.
  - split; constructor.
  - split; [discriminate|intro h; now inversion h].
  - split.
    + intro h. constructor. now apply IH.
    + intro h. apply IH. now inversion h.
Qed.

Definition check_inductive_conversion_telescopes params (idecl : one_inductive_body) : bool :=
  is_assumption_context (params ,,, idecl.(ind_indices)) &&
  forallb (fun cdecl => is_assumption_context cdecl.(cstr_args)) idecl.(ind_ctors).

Definition check_conversion_telescopes (Σ : global_env) : bool :=
  forallb (fun decl =>
    match decl.2 with
    | ConstantDecl _ => true
    | InductiveDecl mdecl =>
      forallb (check_inductive_conversion_telescopes mdecl.(ind_params)) mdecl.(ind_bodies)
    end) Σ.(declarations).

Section Correctness.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma check_conversion_telescopes_sound :
  check_conversion_telescopes Σ.1 = true ->
  ind_telescope_let_free Σ × ctor_args_let_free Σ.
Proof.
  intro h. unfold check_conversion_telescopes in h.
  pose proof (proj1 (forallb_forall _ _) h) as hdecls. split.
  - intros ind mdecl idecl [hm hi].
    pose proof (proj1 (forallb_forall _ _) (hdecls _ hm) _ (nth_error_In _ _ hi)) as hbody.
    move/andP: hbody => [hp _]. now apply is_assumption_context_spec.
  - intros ind k mdecl idecl cdecl [[hm hi] hc].
    pose proof (proj1 (forallb_forall _ _) (hdecls _ hm) _ (nth_error_In _ _ hi)) as hbody.
    move/andP: hbody => [_ hctors].
    apply is_assumption_context_spec.
    exact (proj1 (forallb_forall _ _) hctors _ (nth_error_In _ _ hc)).
Qed.

Lemma check_conversion_telescopes_complete :
  ind_telescope_let_free Σ -> ctor_args_let_free Σ ->
  check_conversion_telescopes Σ.1 = true.
Proof.
  intros hI hC. unfold check_conversion_telescopes. apply (proj2 (forallb_forall _ _)).
  intros [kn [cdecl|mdecl]] hm; cbn; [reflexivity|].
  apply (proj2 (forallb_forall _ _)). intros idecl hi.
  apply In_nth_error in hi as [idx hi].
  unfold check_inductive_conversion_telescopes. apply/andP. split.
  - apply is_assumption_context_spec.
    exact (hI (mkInd kn idx) mdecl idecl (conj hm hi)).
  - apply (proj2 (forallb_forall _ _)). intros cdecl hc.
    apply In_nth_error in hc as [k hc].
    apply is_assumption_context_spec.
    exact (hC (mkInd kn idx) k mdecl idecl cdecl (conj (conj hm hi) hc)).
Qed.

Lemma check_conversion_telescopes_reject :
  check_conversion_telescopes Σ.1 = false ->
  ind_telescope_let_free Σ × ctor_args_let_free Σ -> False.
Proof.
  intros h [hI hC].
  pose proof (check_conversion_telescopes_complete hI hC). congruence.
Qed.
End Correctness.

Section Soundness.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.
(** Endpoint typing is no longer a hypothesis: [sound_closed] now derives it
    from the five reduct-typing obligations through [cumul_typing_deep]. *)
Context (hCase : CaseRightStatement Σ)
        (hIota : IotaRhsStatement Σ)
        (hIotaIrrel : IotaIrrelRhsStatement Σ)
        (hCoFixCase : CoFixCaseRhsStatement Σ)
        (hProjRed : ProjRhsStatement Σ).
Context (hInj : DeepTypeCtorInjStatement Σ).

Theorem sound_checked_telescopes Γ pb t u A :
  check_conversion_telescopes Σ.1 = true ->
  conv_check Σ Γ pb t u A -> cumulSpec0 typing Σ Γ pb t u A.
Proof using wfΣ norm hCase hIota hIotaIrrel hCoFixCase hProjRed hInj.
  intro h. destruct (check_conversion_telescopes_sound h) as [hI hC].
  exact (sound_closed (wfΣ := wfΣ) hI hC
           hCase hIota hIotaIrrel hCoFixCase hProjRed hInj Γ pb t u A).
Qed.

Context (hTypeComplete : DeepTypeComparisonComplete Σ).

Theorem coincidence_checked_telescopes Γ pb t u A :
  check_conversion_telescopes Σ.1 = true ->
  (cumulSpec0 typing Σ Γ pb t u A -> conv_check Σ Γ pb t u A) ×
  (conv_check Σ Γ pb t u A -> cumulSpec0 typing Σ Γ pb t u A).
Proof using wfΣ norm hCase hIota hIotaIrrel hCoFixCase hProjRed hInj
  hTypeComplete.
  intro h. destruct (check_conversion_telescopes_sound h) as [hI hC].
  exact (coincidence (wfΣ := wfΣ) hI hC
           hCase hIota hIotaIrrel hCoFixCase hProjRed hInj hTypeComplete
           Γ pb t u A).
Qed.
End Soundness.
