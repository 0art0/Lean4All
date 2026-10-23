(* Distributed under the terms of the MIT license. *)
(** Regression examples for computational normalization. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Importing the computational relation does not load the concrete typing
    relation, nor its old typing-certified soundness theorem. *)
Fail Check typing.
Fail Check deep_normal_soundness.

Section ConvertedApplication.
Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker} {Σ : global_env_ext}.
Definition test_na : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition test_U := Sort.super sSProp.
Definition test_PS := Sort.sort_of_product test_U test_U.
Context (hSProp : wf_sort Σ sSProp).
Context (hU : wf_sort Σ test_U) (hPS : wf_sort Σ test_PS).

Definition test_Z := tLetIn test_na (Sort.super test_U)
  (tSort sSProp) (tSort test_U) (tSort sSProp) (tSort test_U).
Definition test_P := tProd test_na test_U test_U (tSort sSProp) test_Z.
Definition test_Γ := [vass test_na test_U (tSort sSProp);
                     vass test_na test_PS test_P].
Definition test_nP := nfProd Relevant test_U test_U (nfSort sSProp) (nfSort sSProp).
Definition test_app := tApp test_na test_U test_U
  (tSort sSProp) (tSort sSProp) (tRel 1) (tRel 0).
Definition test_napp := nfApp Relevant test_U test_U
  (nfRel 1) (nfSort sSProp) (nfSort sSProp) (nfRel 0).

Lemma test_domain_whnf Γ :
  deep_type_whnf Σ Γ (tSort sSProp) (nfSort sSProp) test_U.
Proof.
  apply dn_type_sort; [exact hSProp|exact hU|apply normal_sort_eqb_refl].
Qed.

Lemma test_domain Γ : deep_type Σ Γ (tSort sSProp) (nfSort sSProp) test_U.
Proof.
  eapply dn_type_red; [|apply test_domain_whnf].
  apply dn_red_type; [apply dn_red_refl|apply dn_whnf_sort].
Qed.

Lemma test_codomain Γ : deep_type Σ Γ test_Z (nfSort sSProp) test_U.
Proof.
  eapply dn_type_red; [|apply test_domain_whnf].
  apply dn_red_type; [|apply dn_whnf_sort].
  eapply dn_red_step; [apply dn_zeta|apply dn_red_refl].
Qed.

Lemma test_inferred_type Γ : deep_type Σ Γ test_P test_nP test_PS.
Proof.
  eapply dn_type_red.
  - apply dn_red_type; [apply dn_red_refl|apply dn_whnf_prod].
  - apply dn_type_prod.
    + exact hPS.
    + reflexivity.
    + apply normal_sort_eqb_refl.
    + apply test_domain.
    + apply test_codomain.
Qed.

Lemma test_head : deep_neutral Σ test_Γ (tRel 1) (nfRel 1) test_P test_PS.
Proof.
  eapply dn_neutral_rel with (decl := vass test_na test_PS test_P).
  - reflexivity.
  - apply normal_sort_eqb_refl.
  - apply dn_whne_rel. reflexivity.
  - apply test_inferred_type.
Qed.

Lemma test_argument :
  deep_normal Σ test_Γ (tRel 0) (nfRel 0) (tSort sSProp) (nfSort sSProp) test_U.
Proof.
  eapply dn_normal_red.
  - apply dn_red_type; [apply dn_red_refl|apply dn_whnf_sort].
  - apply dn_red_term; [apply dn_red_refl|].
    apply dn_whnf_ne. apply dn_whne_rel. reflexivity.
  - eapply dn_normal_neutral.
    + apply normal_sort_eqb_refl.
    + apply test_domain_whnf.
    + exact I.
    + intros i u args mdecl idecl e. discriminate e.
    + eapply dn_neutral_rel with (decl := vass test_na test_U (tSort sSProp)).
      * reflexivity.
      * apply normal_sort_eqb_refl.
      * apply dn_whne_rel. reflexivity.
      * apply test_domain.
    + apply test_domain.
    + apply normal_form_eqb_refl.
  - reflexivity.
Qed.

(** The head's declared codomain contains a let while the application's
    stored codomain is [SProp]. Their normalized products compare equal, and
    the result type is the declared codomain, read off the head's type.
    This was the original obstruction to global normalization. *)
Lemma converted_application_neutral :
  deep_neutral Σ test_Γ test_app test_napp test_Z test_U.
Proof.
  unfold test_app, test_napp. change test_Z with (test_Z {0 := tRel 0}).
  eapply dn_neutral_app with (S := test_PS) (nTf := test_nP).
  - apply dn_whne_app; [apply dn_whne_rel; reflexivity|reflexivity|reflexivity].
  - reflexivity.
  - reflexivity.
  (* the head's type IS a product, and its sort IS the product sort the
     application's two stored sorts build *)
  - exact hPS.
  - apply normal_sort_eqb_refl.
  - apply test_head.
  - apply test_inferred_type.
  - apply test_domain.
  - apply test_domain.
  - apply normal_form_eqb_refl.
  - apply test_argument.
  - apply test_argument.
Qed.

Lemma converted_application_normalizes :
  deep_normal Σ test_Γ test_app test_napp (tSort sSProp) (nfSort sSProp) test_U.
Proof.
  eapply dn_normal_red.
  - apply dn_red_type; [apply dn_red_refl|apply dn_whnf_sort].
  - apply dn_red_term; [apply dn_red_refl|].
    apply dn_whnf_ne. apply dn_whne_app;
      [apply dn_whne_rel; reflexivity|reflexivity|reflexivity].
  - eapply dn_normal_neutral.
    + apply normal_sort_eqb_refl.
    + apply test_domain_whnf.
    + exact I.
    + intros i u args mdecl idecl e. discriminate e.
    + apply converted_application_neutral.
    + apply test_codomain.
    + apply normal_form_eqb_refl.
  - reflexivity.
Qed.

End ConvertedApplication.
