(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCases PCUICLiftSubst PCUICUnivSubst
  PCUICCumulativitySpec PCUICTyping PCUICEquality PCUICClosedTyp PCUICWfUniverses
  PCUICAlgoConv PCUICAlgoConvSound PCUICRecordEta PCUICAlgoConvHybridRecord
  PCUICAlgoConvHybrid PCUICNormal.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

Local Open Scope type_scope.
Set Default Goal Selector "!".

(** Soundness of the RAW hybrid weak-head step. [PCUICAlgoConvHybridReduction]
    derives this interface from the beta/case-index residues and deep type
    comparison soundness, by induction on typing. It remains an argument here
    to separate that proof from the mutual algorithmic-conversion proof. *)
Definition HybridHeadSound {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ t u A, typing Σ Γ t A -> PCUICNormal.whred1 Σ Γ t u ->
    cumulSpec0 typing Σ Γ Conv t u A.

(** The algorithm consumes typed reduction sequences. This weaker interface
    suffices for the outer proof and admits a direct proof from normalization
    certificates, independently of the per-step preservation obligations. *)
Definition HybridReductionSound {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ A t u, hybrid_red_typed Σ Γ A t u ->
    cumulSpec0 typing Σ Γ Conv t u A.

Section HeadReduction.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hHead : HybridHeadSound Σ).
Lemma hybrid_red_spec Γ A t u :
  hybrid_red_typed Σ Γ A t u -> cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  induction 1 as [t ht|t v u ht r rr IH].
  - now apply cumul_Refl.
  - eapply cumul_Trans; [exact (typing_closed_context ht)| |exact IH].
    now apply hHead.
Qed.

End HeadReduction.

(** A conversion moves to any type its left side inhabits.  This is the
    consequence of uniqueness of types the match rule needs: its scrutinees
    are compared at their INFERRED types, and [cumul_Case] wants them at the
    predicate's.  [PCUICNormalComplete.deep_conv_align] proves it from
    [DeepTypeAgree]. *)
Definition SpecRetypeStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ t u A C,
    typing Σ Γ t A -> cumulSpec0 typing Σ Γ Conv t u C ->
    cumulSpec0 typing Σ Γ Conv t u A.

Section Soundness.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hRed : HybridReductionSound Σ).
Context (hCtorParams : @ctor_param_telescope cf Σ)
        (hRecordProjs : @record_proj_telescope cf Σ).
Context (hRetype : SpecRetypeStatement Σ).

(** All four algorithmic judgments map to cumulSpec. Apart from raw head
    reduction, the two record-telescope obligations are used, and the
    retyping of the scrutinee comparison at a match.  There is no assumed
    algorithm/spec equivalence. *)
Lemma hybrid_impl_spec_all_of_red_sound Γ pb :
  (forall t u A, Σ ;;; Γ ⊢ t ≤H↑[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ≤H↓[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~H↑[pb] u ▹ A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~H↓[pb] u ▹ A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A).
Proof.
  revert Γ pb.
  apply (hybrid_conv_mutrect cf Σ
    (fun Γ pb t u A _ => Σ ;;; Γ ⊢ t ≤S[pb] u : A)
    (fun Γ pb t u A _ => Σ ;;; Γ ⊢ t ≤S[pb] u : A)
    (fun Γ pb t u A _ => Σ ;;; Γ ⊢ t ≤S[pb] u : A)
    (fun Γ pb t u A _ => Σ ;;; Γ ⊢ t ≤S[pb] u : A)).

  (* Proof irrelevance at the checking layer does not evaluate proofs. *)
  1:{ intros Γ' pb' t u A ht hu hi. now eapply cumul_PI. }

  (* --- cc_red --------------------------------------------------------- *)
  1:{ intros Γ' pb' t' u' A' B t'' u'' s hA rA hB rt wt ru wu c IH.
      pose proof (typing_closed_context hA) as h.
      eapply cumul_Cumul with (A := B) (s := s).
      1:{ eapply cumul_Trans;
            [exact h|now apply spec_conv_pb, hRed, rt|].
          eapply cumul_Trans; [exact h|exact IH|].
          now apply spec_sym_pb, hRed, ru. }
      1: exact hA.
      1: now apply spec_sym_pb, hRed, rA. }

  (* --- cnw_red.  The last goal of the combined scheme. ------------------ *)
  19:{ intros Γ' pb' t' u' A' B s c IH hA rA hB.
       eapply cumul_Cumul with (A := A') (s := s).
       1: now apply spec_conv_pb.
       1: (eapply hybrid_red_target; eassumption).
       1: now apply spec_conv_pb, hRed. }


  (* Neutral results are re-indexed by a recursive algorithmic comparison. *)
  1:{ intros Γ' pb' t u A M s hA ht hu hn hnt hnu hc IHc hr IHr.
      eapply cumul_Cumul; [now apply spec_conv_pb|exact hA|exact IHr]. }
  1:{ intros Γ' pb' t u s M S hA ht hu hnt hnu hc IHc hr IHr.
      eapply cumul_Cumul; [now apply spec_conv_pb|exact hA|exact IHr]. }
  1:{ intros Γ' pb' t u i univ args M s hA ht hu hnt hnu hc IHc hr IHr.
      eapply cumul_Cumul; [now apply spec_conv_pb|exact hA|exact IHr]. }

  (* --- cd_PI ---------------------------------------------------------- *)
  1:{ intros Γ' pb' t' u' A' ht hu hi. now eapply cumul_PI. }

  (* --- cd_eta_fun ----------------------------------------------------- *)
  1:{ intros Γ' pb' na t' u' A' B hj ht hu wt wu c IH. now eapply cumul_η_fun. }

  (* --- cd_eta_record -------------------------------------------------- *)
  1:{ intros Γ' pb' t' u' p mdecl idecl cdecl pdecl univ args hd ind nargs
        hlen ht hu wt wu a IHa.
      eapply hybrid_cumul_eta_record_pairwise; try eassumption.
      eapply Alli_all_impl; [exact IHa|]. intros i x r H. exact H. }

  (* --- cd_Sort -------------------------------------------------------- *)
  1:{ intros Γ' pb' s s' S wfΓ ws ws' wS cs cS.
      (* [cumul_Sort] concludes at the pinned [tSort (Sort.super s')]; the
         universe bound carried by [cd_Sort] is exactly what moves it to
         [tSort S], by [cumul_Cumul] over a second [cumul_Sort]. *)
      eapply cumul_Cumul with (A := tSort (Sort.super s')) (s := Sort.super S).
      - now apply cumul_Sort.
      - now apply type_Sort.
      - apply cumul_Sort; tas. now apply wf_sort_super. }

  (* --- cd_Prod -------------------------------------------------------- *)
  1:{ intros Γ' pb' na na' a a' b b' s1 s2 S hna hj hj' wP wS cS ca IHa cb IHb.
      (* Same move as [cd_Sort]: [cumul_Prod] concludes at the pinned
         [tSort (Sort.sort_of_product s1 s2)], and the universe bound carried
         by the rule takes it to [tSort S]. *)
      assert (wfΓ' : wf_local Σ Γ') by exact (typing_wf_local ((hj.2).π2).1).
      eapply cumul_Cumul with (A := tSort (Sort.sort_of_product s1 s2))
                              (s := Sort.super S).
      - now eapply cumul_Prod.
      - now apply type_Sort.
      - apply cumul_Sort; tas. }

  (* --- cd_Ind.  Not a one-to-one map: [cumul_Ind] gives the bare head at
         the declared arity, and the spine is unfolded into a chain of
         [cumul_App]s by [cumul_spine_App]. -------------------------------- *)
  1:{ intros Γ' pb' i u0 u' s S args args' mdecl idecl wfΓ hd hc hc' hu sp IHsp
        ws wS cS ht ht'.
      (* the chain lands at the arity's own sort; the rule's universe bound
         moves it to [tSort S], by [cumul_Cumul] over [cumul_Sort], which is
         the move [cd_Sort]'s case makes for the same reason *)
      assert (wfΓ' : wf_local Σ Γ') by exact wfΓ.
      eapply cumul_Cumul with (A := tSort s) (s := Sort.super S).
      - eapply cumul_spine_App.
        + refine (conv_spine_all_impl IHsp _). intros ? ? ? ? r H. exact H.
        + eapply cumul_Ind; eassumption.
      - now apply type_Sort.
      - now apply cumul_Sort. }

  (* --- cd_Construct.  Same chain, and the rule's own re-indexing premise
         takes it from the spine's end type to the conclusion, exactly the way
         [cd_CoFix]'s does. --------------------------------------------------- *)
  1:{ intros Γ' pb' i k u0 u' A0 T s args args' mdecl idecl cdecl wfΓ hd hc hc' hu
        sp IHsp hA hre IHre ht ht'.
      eapply cumul_Cumul with (A := T) (s := s).
      - eapply cumul_spine_App.
        + refine (conv_spine_all_impl IHsp _). intros ? ? ? ? r H. exact H.
        + eapply cumul_Construct; eassumption.
      - exact hA.
      - exact IHre. }

  (* --- cd_CoFix.  As [cd_Construct]: [cumul_CoFix] at the head, the spine
         as a chain of [cumul_App]s, and the rule's re-indexing premise as
         the third argument of [cumul_Cumul]. ------------------------------ *)
  1:{ intros Γ' pb' mfix mfix' idx decl A0 T s0 args args' hnth wfΓ g g' t1 b1 t2 b2
        wf1 wf2 cm IHcm sp IHsp hAs hre IHre ht ht'.
      eapply cumul_Cumul with (A := T) (s := s0).
      - eapply cumul_spine_App.
        + refine (conv_spine_all_impl IHsp _). intros ? ? ? ? r H. exact H.
        + eapply cumul_CoFix; try eassumption.
          eapply All2_all_impl; [exact IHcm|].
          intros d d' r X. destruct X as [s _ H0 X0].
          destruct X0 as [hty IHty rest IHrest].
          destruct IHrest as [hbod IHbod hr _].
          exact (existT _ s (IHty, (IHbod, hr))).
      - exact hAs.
      - exact IHre. }

  (* --- cn_Rel --------------------------------------------------------- *)
  1:{ intros Γ' pb' n A hn. now apply cumul_Refl. }

  (* --- cn_Const ------------------------------------------------------- *)
  1:{ intros Γ' pb' c decl u0 u' wfΓ hd hc hc' hu. now eapply cumul_Const. }

  (* --- cn_App --------------------------------------------------------- *)
  1:{ intros Γ' pb' t0 t' a a' na A0 B s hprod ht IHt ha IHa hne hne'.
      eapply cumul_App; [eassumption|now apply spec_conv_pb|eassumption]. }

  (* --- cn_Case -------------------------------------------------------- *)
  1:{ intros Γ' pb' ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl C C'
        predctx ptm predctx' ptm' hd hret hside hbrty hret' hside' hbrty'
        hrel hrel' cp IHcp htc htc' hc IHc hc2 IHc2 cb IHcb.
      (* the scrutinee mirror premise is dropped, as the other three mirrors
         already are: [cumul_Case] does not carry them; the comparison at the
         inferred type moves to the predicate's *)
      eapply cumul_Case; try eassumption.
      2:{ exact (hRetype _ _ _ _ _ htc IHc). }
      1:{ destruct IHcp as [par IHpar rest IHrest].
          destruct IHrest as [hu _ rest2 IHrest2].
          destruct IHrest2 as [hctx _ hret2 IHret].
          repeat split.
          1: (eapply All3_all_impl; [exact IHpar|]; intros x y z r H; exact H).
          1: exact hu.
          1: exact hctx.
          1: exact IHret. }
      1:{ eapply All3_all_impl; [exact IHcb|].
          intros br br' ty r X. destruct X as [h1 _ h2 IH2]. exact (h1, IH2). } }

  (* The new blocked irrelevant case uses proof irrelevance for the scrutinee. *)
  1:{ intros Γ' pb' ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl
        predctx ptm predctx' ptm' hd hret hside hbrty hret' hside' hbrty'
        hb hb' hi hc hc' cp IHcp cb IHcb.
      eapply cumul_Case; try eassumption.
      - destruct IHcp as [par IHpar rest IHrest].
        destruct IHrest as [hu _ rest2 IHrest2].
        destruct IHrest2 as [hctx _ hret2 IHret].
        repeat split.
        + eapply All3_all_impl; [exact IHpar|]. intros x y z r H. exact H.
        + exact hu.
        + exact hctx.
        + exact IHret.
      - now apply cumul_PI.
      - eapply All3_all_impl; [exact IHcb|].
        intros br br' ty r X. destruct X as [h1 _ h2 IH2]. exact (h1, IH2). }

  (* --- cn_Proj -------------------------------------------------------- *)
  1:{ intros Γ' pb' p c c' u0 mdecl idecl cdecl pdecl args sp hd hlen hsp
        hc IHc.
      (* one to one: [cn_Proj] and [cumul_Proj] carry the same premises *)
      now eapply cumul_Proj. }

  (* --- cn_Fix --------------------------------------------------------- *)
  1:{ intros Γ' pb' mfix mfix' idx decl hnth wfΓ g g' t1 b1 t2 b2 wf1 wf2 cm IHcm.
      eapply cumul_Fix; try eassumption.
      eapply All2_all_impl; [exact IHcm|].
      intros d d' r X. destruct X as [s _ H0 X0].
      destruct X0 as [hty IHty rest IHrest].
      destruct IHrest as [hbod IHbod hr _].
      exact (existT _ s (IHty, (IHbod, hr))). }

Qed.
Lemma hybrid_impl_spec_of_red_sound Γ pb t u A :
  hybrid_conv_check Σ Γ pb t u A -> cumulSpec0 typing Σ Γ pb t u A.
Proof. exact ((hybrid_impl_spec_all_of_red_sound Γ pb).1 t u A). Qed.
Lemma hybrid_ne_impl_spec_of_red_sound Γ pb t u A :
  hybrid_conv_ne Σ Γ pb t u A -> cumulSpec0 typing Σ Γ pb t u A.
Proof. exact ((hybrid_impl_spec_all_of_red_sound Γ pb).2.2.1 t u A). Qed.
End Soundness.

(** Compatibility with the local, per-step soundness proof. *)
Section FromHeadSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hHead : HybridHeadSound Σ).
Context (hCtorParams : @ctor_param_telescope cf Σ)
        (hRecordProjs : @record_proj_telescope cf Σ).
Context (hRetype : SpecRetypeStatement Σ).

Lemma hybrid_impl_spec_all Γ pb :
  (forall t u A, Σ ;;; Γ ⊢ t ≤H↑[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ≤H↓[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~H↑[pb] u ▹ A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~H↓[pb] u ▹ A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A).
Proof.
  exact (hybrid_impl_spec_all_of_red_sound (hybrid_red_spec hHead)
    hCtorParams hRecordProjs hRetype Γ pb).
Qed.

Lemma hybrid_impl_spec Γ pb t u A :
  hybrid_conv_check Σ Γ pb t u A -> cumulSpec0 typing Σ Γ pb t u A.
Proof. exact ((hybrid_impl_spec_all Γ pb).1 t u A). Qed.

Lemma hybrid_ne_impl_spec Γ pb t u A :
  hybrid_conv_ne Σ Γ pb t u A -> cumulSpec0 typing Σ Γ pb t u A.
Proof. exact ((hybrid_impl_spec_all Γ pb).2.2.1 t u A). Qed.
End FromHeadSoundness.
