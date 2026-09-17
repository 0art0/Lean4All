(* Distributed under the terms of the MIT license. *)
(** Typing obligations discharged by deep normalization. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICOpenStatementsCore PCUICValidityFull PCUICIotaTyping PCUICCumulTyping
  PCUICSubstitution PCUICValidity.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal PCUICNormalSound PCUICNormalSpine.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.

Set Default Goal Selector "!".

(** Optional spine facts for reconstructing the older gap record. *)
Record deep_cumul_typing_gaps {cf : checker_flags} (Σ : global_env_ext) : Type := {
  deep_gaps_branch_spine : branch_spine_subst_stmt Σ ;
  deep_gaps_iota_irrel_spine : iota_irrel_rhs_stmt Σ ;
  deep_gaps_proj_arg : proj_arg_typing_stmt Σ ;
  deep_gaps_Case_right : CaseRightStatement Σ
}.

Arguments deep_gaps_branch_spine {cf Σ} _.
Arguments deep_gaps_iota_irrel_spine {cf Σ} _.
Arguments deep_gaps_proj_arg {cf Σ} _.
Arguments deep_gaps_Case_right {cf Σ} _.

Section DeepTyping.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.

(** At a sorted type, binary normalization types both endpoints. *)
Lemma deep_conv_typing_at {Γ pb t u A s} :
  typing Σ Γ A (tSort s) -> cumulSpec0 typing Σ Γ pb t u A ->
  typing Σ Γ t A * typing Σ Γ u A.
Proof using wfΣ norm.
  intros hs hc.
  pose proof (cumulSpec0_change_pb typing Σ Γ pb t u A hc Conv) as hc'.
  destruct (deep_conv_normalization_in Γ t u A s hc' hs)
    as [nA [n [m [hnt [hnu heq]]]]].
  exact ((deep_normal_typing Γ t n A nA s hnt).2,
         (deep_normal_typing Γ u m A nA s hnu).2).
Qed.

(** Sorting follows the conversion rules; recursive endpoints are recovered
    only after the induction hypothesis sorts their comparison type. *)
Lemma deep_cumulSpec0_sorting Γ pb t u A :
  cumulSpec0 typing Σ Γ pb t u A -> ∑ s, typing Σ Γ A (tSort s).
Proof using wfΣ norm.
  revert Γ pb t u A.
  apply (cumulSpec0_ind_all typing Σ
    (fun Γ pb t u A => ∑ s, typing Σ Γ A (tSort s))).
  - intros Γ pb t u v A hcl hc hs hc' hs'. exact hs.
  - intros Γ pb t u A hc hs. exact hs.
  - intros Γ pb t A ht. exact (validity_sort_full ht).
  - intros Γ pb t u A B s hc hs hB hAB hsAB. exists s. exact hB.
  - intros Γ pb i ui ui' mdecl idecl wfl hd hu hu' he.
    exact (validity_sort_full (type_Ind Σ Γ i ui mdecl idecl wfl hd hu)).
  - intros Γ pb i k ui ui' mdecl idecl cdecl wfl hd hu hu' he.
    exact (validity_sort_full (type_Construct Σ Γ i k ui mdecl idecl cdecl wfl hd hu)).
  - intros Γ pb s s' wfl hs hs' he.
    exact (validity_sort_full (type_Sort Σ Γ s' wfl hs')).
  - intros Γ pb c decl ui ui' wfl hd hu hu' he.
    exact (validity_sort_full (type_Const Σ Γ c ui decl wfl hd hu)).
  - intros Γ pb t t' u u' na A B s hProd hc hs hc' [sA hA].
    destruct (inversion_Prod_codom hProd) as [sB hB].
    exists sB. exact (substitution0 hB (deep_conv_typing_at hA hc').1).
  - intros Γ pb na na' A A' B s sB t t' hna hj hc hs hB hc' hs'.
    exists (Sort.sort_of_product s sB). exact (type_Prod Σ Γ na A B s sB hj hB).
  - intros Γ pb na na' A A' B B' sA sB hna hj hc hs hc' [s hS].
    exact (validity_sort_full (type_Prod Σ Γ na A B sA sB hj
      (deep_conv_typing_at hS hc').1)).
  - intros Γ pb na na' t t' A A' B s sB u u' hna hj hc hs hcA hsA hB hcB hsB.
    exact (validity_sort_full (type_LetIn Σ Γ na t A u B
      (lift_sorting_forget_univ hj) (deep_conv_typing_at hB hcB).1)).
  - intros Γ pb ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm' hd hret hside hbrty hret' hside' hbrty'
      hp hc [s hS] hbrs.
    exact (validity_sort_full (type_Case Σ Γ ci p c brs indices ps mdecl idecl
      hd hret (deep_conv_typing_at hS hc).1 hside hbrty)).
  - intros Γ pb p c c' ui mdecl idecl cdecl pdecl args s hd hlen hs hc hsc.
    exists s. exact hs.
  - intros Γ pb mfix mfix' idx decl hnth wfl hg hg' hty hbod hty' hbod' hwf hwf' hmfix.
    exact (validity_sort_full (type_Fix Σ Γ mfix idx decl wfl hg hnth hty hbod hwf)).
  - intros Γ pb mfix mfix' idx decl hnth wfl hg hg' hty hbod hty' hbod' hwf hwf' hmfix.
    exact (validity_sort_full (type_CoFix Σ Γ mfix idx decl wfl hg hnth hty hbod hwf)).
  - intros Γ pb na A t a B sB hj ht hB ha.
    exists sB. exact (substitution0 hB ha).
  - intros Γ pb na A t a B sB hj ht hB.
    exists sB. exact (substitution_let hB).
  - intros Γ pb i body decl wfl hnth hbody.
    exact (validity_sort_full (type_Rel Σ Γ i decl wfl hnth)).
  - intros Γ pb ci mdecl idecl c ui args p ps brs br indices predctx ptm
      hd ht hrel hret hside hbrty hbr hlen.
    exact (validity_sort_full (type_Case Σ Γ ci p _ brs indices ps mdecl idecl
      hd hret ht hside hbrty)).
  - intros Γ pb ci mdecl idecl cdecl indices c p ps brs br s predctx ptm
      hd helim ht hirr hret hside hbrty hcd hbr cbty hc hs ci_br get_proj.
    exact (validity_sort_full (type_Case Σ Γ ci p c brs indices ps mdecl idecl
      hd hret ht hside hbrty)).
  - intros Γ pb mfix idx args narg fn arg Targ T ht hu hc hn ha hr.
    exact (validity_sort_full ht).
  - intros Γ pb ip p mfix idx args narg fn brs T ht hu.
    exact (validity_sort_full ht).
  - intros Γ pb p mfix idx args narg fn T ht hu.
    exact (validity_sort_full ht).
  - intros Γ pb c decl body hd ui ht hbody. exact (validity_sort_full ht).
  - intros Γ pb p args ui arg T ht hnth. exact (validity_sort_full ht).
  - intros Γ pb t u A ht hu hirr. exact (validity_sort_full ht).
  - intros Γ pb na t u A B hj ht hu hc hs. exact (validity_sort_full ht).
  - intros Γ pb t u p mdecl idecl cdecl pdecl ui args hd ind ht hu
      nargs build_record get_proj hc hs. exact (validity_sort_full ht).
Qed.

Theorem deep_cumulSpec0_typing Γ pb t u A :
  cumulSpec0 typing Σ Γ pb t u A -> typing Σ Γ t A * typing Σ Γ u A.
Proof using wfΣ norm.
  intro hc. destruct (deep_cumulSpec0_sorting Γ pb t u A hc) as [s hs].
  exact (deep_conv_typing_at hs hc).
Qed.

(** Binary normalization supplies the right typing from a typed left side. *)
Lemma deep_conv_right_typing {Γ t u A} :
  typing Σ Γ t A -> cumulSpec0 typing Σ Γ Conv t u A -> typing Σ Γ u A.
Proof using wfΣ norm.
  intros ht hc.
  destruct (validity_sort_full ht) as [s hs].
  destruct (deep_conv_normalization_in Γ t u A s hc hs)
    as [nA [n [m [hnt [hnu heq]]]]].
  exact (deep_normal_typing Γ u m A nA s hnu).2.
Qed.

Lemma deep_fix_rhs : FixRhsStatement Σ.
Proof using wfΣ norm.
  intros Γ mfix idx args narg fn arg Targ T ht hu hc hn ha hr.
  eapply deep_conv_right_typing; [exact ht|].
  eapply cumul_fix; eassumption.
Qed.

Lemma deep_cofix_case_rhs : CoFixCaseRhsStatement Σ.
Proof using wfΣ norm.
  intros Γ ip p mfix idx args narg fn brs T ht hu.
  eapply deep_conv_right_typing; [exact ht|].
  eapply cumul_cofix_case; eassumption.
Qed.

Lemma deep_cofix_proj_rhs : CoFixProjRhsStatement Σ.
Proof using wfΣ norm.
  intros Γ p mfix idx args narg fn T ht hu.
  eapply deep_conv_right_typing; [exact ht|].
  eapply cumul_cofix_proj; eassumption.
Qed.

Lemma deep_conv_subst_proj : ConvSubstProjStatement Σ.
Proof using wfΣ norm.
  exact (conv_subst_proj_of_ind_params (deep_ind_params_subslet (Σ := Σ))).
Qed.

(** Supply the generic typing boundary from the four remaining obligations. *)
Definition cumul_typing_gaps_of_deep (gaps : deep_cumul_typing_gaps Σ) :
    cumul_typing_gaps Σ :=
  {| gaps_branch_spine := deep_gaps_branch_spine gaps ;
     gaps_iota_irrel_spine := deep_gaps_iota_irrel_spine gaps ;
     gaps_fix_rhs := deep_fix_rhs ;
     gaps_cofix_case_rhs := deep_cofix_case_rhs ;
     gaps_cofix_proj_rhs := deep_cofix_proj_rhs ;
     gaps_proj_arg := deep_gaps_proj_arg gaps ;
     gaps_conv_subst_proj := deep_conv_subst_proj ;
     gaps_Case_right := deep_gaps_Case_right gaps |}.

End DeepTyping.
