(* Distributed under the terms of the MIT license. *)
(** Substitution congruence for conversion. Substitution can turn a neutral
   into a redex, so direct structural transport of algorithmic derivations
   fails. The algorithmic lemmas use declarative substitution together with
   explicit soundness and completeness bridges. Longer notes:
   [proof-commentary-legacy.md#pcuicalgoconvsubst]. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction
     PCUICClosed PCUICClosedTyp PCUICWfUniverses PCUICCumulTyping
     PCUICValidity PCUICSubslet PCUICSubstitution.
(** [PCUICNormal] first: both it and [PCUICNormalLegacy] define [whnf],
    [whne] and [whred1], and this file is about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import
     PCUICNormalLegacy PCUICAlgoConv
     PCUICValidityFull PCUICRecordEta PCUICAlgoConvSound
     PCUICOpenStatements PCUICSoundnessOf
     PCUICValidityProj
     PCUICIndSpine.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

(* ========================================================================== *)
(** * The declarative congruence                                              *)
(*                                                                            *)
(*  Unconditional: [wf Σ] and nothing else.                                    *)
(* ========================================================================== *)

Section SpecSubst.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The residue of the validity lemma, bundled in PCUICCumulTyping.v; every
    client of [cumulSpec0_typing] has to supply it. *)
Context (gaps : CumulTypingStatement Σ).

(** Reading the domain's judgement off the well formedness of the extended
    context.  Every lemma below needs it, because [cumul_beta] and
    [type_Lambda] both ask for [j_vass na A] and the client only ever has the
    extended context. *)
Lemma wf_local_vass_inv {Γ na A} :
  wf_local Σ (Γ ,, vass na A) ->
  wf_local Σ Γ × lift_typing typing Σ Γ (j_vass na A).
Proof using Type.
  intro w. depelim w. split; assumption.
Qed.

(** The beta detour, isolated because it is used at three different arguments
    and once at two different type indices.  It says that a substitution
    instance is the application of the corresponding lambda, in the
    declarative relation, which is the move that replaces the missing
    induction. *)
Lemma cumulSpec0_beta_app {Γ na A T sT B c pb} :
  lift_typing typing Σ Γ (j_vass na A) ->
  Σ ;;; Γ ,, vass na A |- B : T ->
  (* [cumul_beta] carries the sort of the body's type. *)
  Σ ;;; Γ ,, vass na A |- T : tSort sT ->
  Σ ;;; Γ |- c : A ->
  Σ ;;; Γ ⊢ tApp (tLambda na A B) c ≤S[pb] B {0 := c} : T {0 := c}.
Proof using Type.
  intros hj hB hT hc. exact (cumul_beta _ _ _ _ _ _ _ _ _ _ hj hB hT hc).
Qed.

(** ** The one-variable congruence at a SORT index

    The sort is closed under the substitution, so the two sides land at the
    same type index and no re-indexing is needed.  This is the form the
    clients meet, since the comparisons they have to move are comparisons of
    TYPES. *)
Lemma cumulSpec0_subst0_sort {Γ na A B B' a a' pb s} :
  Σ ;;; Γ ,, vass na A ⊢ B ≤S[pb] B' : tSort s ->
  Σ ;;; Γ ⊢ a ≤S[Conv] a' : A ->
  Σ ;;; Γ ⊢ B {0 := a} ≤S[pb] B' {0 := a'} : tSort s.
Proof using wfΣ gaps.
  intros hB ha.
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ hB) as [hBty hB'ty].
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ ha) as [haty ha'ty].
  pose proof (wfΓA := typing_wf_local hBty).
  destruct (wf_local_vass_inv wfΓA) as [wfΓ hjA].
  assert (hcl : is_closed_context Γ)
    by exact (wf_local_closed_context (Σ := Σ) wfΓ).
  (* The same substitution on both sides. *)
  assert (h1 : Σ ;;; Γ ⊢ B {0 := a} ≤S[pb] B' {0 := a} : tSort s).
  { exact (substitution_cumulSpec0_0 (Σ := Σ) (Γ' := [vass na A])
             (subslet_ass_tip haty) wfΓA hB). }
  (* The lambda whose applications the beta detour goes through, and the
     [tProd] typing [cumul_App] asks for.  [validity] is not available on this
     branch (PCUICValidity.v proves it only for an environment with no
     declarations), so the [tProd] is typed by [type_Prod] directly; the sort
     of the domain is the one the context's own judgement already carries,
     which [lift_sorting_extract] exposes. *)
  assert (hlam : Σ ;;; Γ |- tLambda na A B' : tProd na A (tSort s))
    by exact (type_Lambda _ _ _ _ _ _ hjA hB'ty).
  assert (hprodty : ∑ s0, Σ ;;; Γ |- tProd na A (tSort s) : tSort s0).
  { eexists. eapply type_Prod; [exact (lift_sorting_extract hjA)|].
    exact (type_Sort _ _ _ wfΓA (typing_wf_sort wfΣ hB'ty)). }
  destruct hprodty as [sprod hprodty].
  assert (hTs : Σ ;;; Γ ,, vass na A |- tSort s : tSort (Sort.super s))
    by exact (type_Sort _ _ _ wfΓA (typing_wf_sort wfΣ hB'ty)).
  (* Moving the substituted term alone. *)
  assert (h2 : Σ ;;; Γ ⊢ B' {0 := a} ≤S[Conv] B' {0 := a'} : tSort s).
  { eapply cumul_Trans; [exact hcl| |].
    - apply cumul_Sym.
      exact (cumulSpec0_beta_app (T := tSort s) hjA hB'ty hTs haty).
    - eapply cumul_Trans; [exact hcl| |].
      + eapply (cumul_App _ _ _ _ _ _ _ _ _ _ (tSort s) _).
        * exact hprodty.
        * apply cumul_Refl. exact hlam.
        * exact ha.
      + exact (cumulSpec0_beta_app (T := tSort s) hjA hB'ty hTs ha'ty). }
  (* [h2] is at [Conv] and the goal at [pb]; two symmetries turn one into the
     other, which is what [cumul_Sym]'s asymmetric statement is for. *)
  eapply cumul_Trans; [exact hcl|exact h1|].
  apply cumul_Sym, cumul_Sym. exact h2.
Qed.

(** ** The one-variable congruence at an arbitrary index

    Now the two sides land at [T{0:=a}] and [T{0:=a'}], which are only
    convertible, so the second beta has to be re-indexed by [cumul_Cumul].
    The comparison of the two indices is the previous lemma applied to [T]
    itself, at the sort [T] inhabits, which is why that one had to come
    first. *)
Lemma cumulSpec0_subst0 {Γ na A T B B' a a' pb s} :
  Σ ;;; Γ ,, vass na A |- T : tSort s ->
  Σ ;;; Γ ,, vass na A ⊢ B ≤S[pb] B' : T ->
  Σ ;;; Γ ⊢ a ≤S[Conv] a' : A ->
  Σ ;;; Γ ⊢ B {0 := a} ≤S[pb] B' {0 := a'} : T {0 := a}.
Proof using wfΣ gaps.
  intros hT hB ha.
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ hB) as [hBty hB'ty].
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ ha) as [haty ha'ty].
  pose proof (wfΓA := typing_wf_local hBty).
  destruct (wf_local_vass_inv wfΓA) as [wfΓ hjA].
  assert (hcl : is_closed_context Γ)
    by exact (wf_local_closed_context (Σ := Σ) wfΓ).
  assert (h1 : Σ ;;; Γ ⊢ B {0 := a} ≤S[pb] B' {0 := a} : T {0 := a}).
  { exact (substitution_cumulSpec0_0 (Σ := Σ) (Γ' := [vass na A])
             (subslet_ass_tip haty) wfΓA hB). }
  (* The two indices, compared, and the left one typed. *)
  assert (hTT : Σ ;;; Γ ⊢ T {0 := a} ≤S[Conv] T {0 := a'} : tSort s)
    by exact (cumulSpec0_subst0_sort (cumul_Refl _ _ _ _ _ _ hT) ha).
  assert (hTa : Σ ;;; Γ |- T {0 := a} : tSort s)
    by exact (substitution0 (Σ := Σ) hT haty).
  assert (hlam : Σ ;;; Γ |- tLambda na A B' : tProd na A T)
    by exact (type_Lambda _ _ _ _ _ _ hjA hB'ty).
  assert (hprodty : ∑ s0, Σ ;;; Γ |- tProd na A T : tSort s0).
  { eexists. eapply type_Prod; [exact (lift_sorting_extract hjA)|exact hT]. }
  destruct hprodty as [sprod hprodty].
  assert (h2 : Σ ;;; Γ ⊢ B' {0 := a} ≤S[Conv] B' {0 := a'} : T {0 := a}).
  { eapply cumul_Trans; [exact hcl| |].
    - apply cumul_Sym. exact (cumulSpec0_beta_app hjA hB'ty hT haty).
    - eapply cumul_Trans; [exact hcl| |].
      + eapply (cumul_App _ _ _ _ _ _ _ _ _ _ T _).
        * exact hprodty.
        * apply cumul_Refl. exact hlam.
        * exact ha.
      + (* this one concludes at [T{0:=a'}], so it has to be re-indexed *)
        eapply cumul_Cumul; [exact (cumulSpec0_beta_app hjA hB'ty hT ha'ty)
                            |exact hTa|].
        apply cumul_Sym. exact hTT. }
  eapply cumul_Trans; [exact hcl|exact h1|].
  apply cumul_Sym, cumul_Sym. exact h2.
Qed.

End SpecSubst.

(* Algorithmic substitution uses soundness, declarative substitution, and
   completeness to rebuild the normalized checking derivation. *)

Section AlgoSubst.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (gaps : CumulTypingStatement Σ).

(** Dependencies used to instantiate checking-layer soundness from
   [PCUICSoundnessOf]. The algorithmic substitution lemmas also state their
   completeness requirements explicitly. *)
Context (hBeta : beta_obligation Σ)
        (hIotaIdx : iota_irrel_indices_independent Σ).

(** (O10)'s two telescope facts, [ctor_param_telescope] and
    [record_proj_telescope] of PCUICRecordEta.v, and its third half,
    [record_eta_ctor_spine] of Conversion/Legacy/PCUICAlgoConvSound.v. *)
Context (hCtorParams : @ctor_param_telescope cf Σ)
        (hRecordProj : @record_proj_telescope cf Σ)
        (hCtorSpine : record_eta_ctor_spine Σ)
        (** [wh_iota_irrel] guards on the deep test and [cumul_iota_irrel] on
            a declarative conversion; this maps one onto the other. *)
        (hDeepSound : DeepTypeComparisonSound Σ).

(** (O14) of Conversion/Legacy/PCUICAlgoConv.v, in the consequence form [cd_ne]
    consumes: the type at which a NEUTRAL comparison holds may be replaced by
    any type of its left side.  It is the only thing (O3) needs beyond (O2)
    and (O10). *)
Context (hO14 : @ConvTypeIndependenceStatement cf).

(** Instantiate checking-layer soundness as the first projection of
   [algo_impl_spec_all]. *)
Let hO3 : AlgoImpliesSpecCheckStatement Σ :=
  @algo_impl_spec_check_of cf Σ wfΣ hBeta hIotaIdx hDeepSound
    hCtorParams hRecordProj hCtorSpine hO14.

Context (hO8Ty : SpecImpliesAlgoTypeStatement Σ).
Context (hO8 : SpecImpliesAlgoAtStatement Σ).

(** Apply the same substitution to both subjects and their type. The result
   lives at the checking layer because substitution may create redexes. *)
Lemma substitution_conv_check {Γ Γ' Δ s pb M N A} :
  subslet Σ Γ s Γ' ->
  wf_local Σ (Γ ,,, Γ' ,,, Δ) ->
  Σ ;;; Γ ,,, Γ' ,,, Δ ⊢ M ≤A[pb] N : A ->
  Σ ;;; Γ ,,, subst_context s 0 Δ ⊢
    subst s #|Δ| M ≤A[pb] subst s #|Δ| N : subst s #|Δ| A.
Proof using wfΣ gaps hO3 hO8.
  intros hs wf h.
  apply hO8; [now eapply substitution_wf_local|].
  eapply substitution_cumulSpec0; [exact hs|exact wf|exact (hO3 _ _ _ _ _ h)].
Qed.

Corollary substitution_conv_check_0 {Γ Γ' s pb M N A} :
  subslet Σ Γ s Γ' ->
  wf_local Σ (Γ ,,, Γ') ->
  Σ ;;; Γ ,,, Γ' ⊢ M ≤A[pb] N : A ->
  Σ ;;; Γ ⊢ subst0 s M ≤A[pb] subst0 s N : subst0 s A.
Proof using wfΣ gaps hO3 hO8.
  intros hs wf h. exact (substitution_conv_check (Δ := []) hs wf h).
Qed.

(** ** Step 2: the two-substitution congruence

    What the four clients actually need.  The type index is a sort, so both
    sides land at the same one and the [∑ s'] of the original statement is not
    needed: the sort comes back unchanged. *)
Lemma conv_check_subst0_sort {Γ na A B B' a a' pb s} :
  Σ ;;; Γ ,, vass na A ⊢ B ≤A[pb] B' : tSort s ->
  Σ ;;; Γ ⊢ a ≤A[Conv] a' : A ->
  Σ ;;; Γ ⊢ B {0 := a} ≤A[pb] B' {0 := a'} : tSort s.
Proof using wfΣ gaps hO3 hO8Ty.
  intros hB ha.
  pose proof (hBs := hO3 _ _ _ _ _ hB).
  pose proof (has := hO3 _ _ _ _ _ ha).
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ has) as [haty _].
  apply hO8Ty; [exact (typing_wf_local haty)|].
  exact (cumulSpec0_subst0_sort gaps hBs has).
Qed.

(** The same at an arbitrary type index; the index moves with the substituted
    term, which is what [cn_App]'s and [cn_Proj]'s inferred types do. *)
Lemma conv_check_subst0 {Γ na A T B B' a a' pb s} :
  Σ ;;; Γ ,, vass na A |- T : tSort s ->
  Σ ;;; Γ ,, vass na A ⊢ B ≤A[pb] B' : T ->
  Σ ;;; Γ ⊢ a ≤A[Conv] a' : A ->
  Σ ;;; Γ ⊢ B {0 := a} ≤A[pb] B' {0 := a'} : T {0 := a}.
Proof using wfΣ gaps hO3 hO8.
  intros hT hB ha.
  pose proof (hBs := hO3 _ _ _ _ _ hB).
  pose proof (has := hO3 _ _ _ _ _ ha).
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ has) as [haty _].
  apply hO8; [exact (typing_wf_local haty)|].
  exact (cumulSpec0_subst0 gaps hT hBs has).
Qed.

End AlgoSubst.

(* ========================================================================== *)
(** * What is still open                                                      *)
(* ========================================================================== *)

Section OpenStatements.
  Context {cf : checker_flags}.

  (** Iterated substitution congruence follows the telescope's dependent entry
     types. Changing a projection's universe instance additionally requires
     universe-instance congruence, separate from term substitution. *)
  Definition SubstListCongruenceStatement :=
    forall (Σ : global_env_ext) Γ Γ' s s' T u,
      wf Σ ->
      subslet Σ Γ s Γ' -> subslet Σ Γ s' Γ' ->
      All3 (fun a a' B => Σ ;;; Γ ⊢ a ≤S[Conv] a' : B) s s' (map decl_type Γ') ->
      Σ ;;; Γ ,,, Γ' |- T : tSort u ->
      Σ ;;; Γ ⊢ subst0 s T ≤S[Conv] subst0 s' T : tSort u.
  (* The [All3] here is stated at the DECLARED types of [Γ'], which is only
     correct when [Γ'] is closed under [Γ], i.e. when no declaration of [Γ']
     mentions an earlier one.  The general form needs the types instantiated by
     the tail of the substitution, and that is the induction referred to above.
     Stated in the weak form deliberately: it is what the projection client
     meets, [List.rev args] being a spine of parameters. *)

End OpenStatements.
