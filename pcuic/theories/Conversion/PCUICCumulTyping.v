(* Distributed under the terms of the MIT license. *)
(** Conversion endpoint typing: every [cumulSpec0] derivation types both of
    its endpoints.

    This file merges what used to be three. Typing/PCUICCumulTypingProof.v
    carried the induction, PCUICCumulTyping.v the public wrappers that
    ASSUMED its conclusion, and Conversion/PCUICCumulTypingAssembly.v the
    application of the obligations that had become theorems. Keeping them
    apart forced the proved obligations to travel as hypotheses across the
    file boundary; merged here, below every one of their proofs, they are
    simply applied.

    [cumul_typing] closes every case of [cumulSpec0]. What it still takes is
    two remaining obligations, [CaseRightStatement] and [ProjRhsStatement],
    together with unary normalization, sorted Property 1 with the coherence
    it is read with, and the two declaration-telescope restrictions the
    conversion development already carries.

    [IotaRhsStatement] is no longer among them. The recursion is now on
    [PCUICCumulSize.cumul_size] rather than on the derivation, so the
    [cumul_iota_rel] case may use endpoint typing at the derivations strictly
    below the one it analyses, which is [PCUICBoundedEndpoint.GapsBelow], and
    [PCUICBoundedIota.iota_rhs_typing_below] types the reduct from it. That
    is the whole reason for the change of induction: no other case needs the
    bound, and each of them takes its premises' endpoint typings just as an
    ordinary induction would have handed them over.

    Everything else is applied rather than assumed. [cumul_fix] uses
    PCUICFixTyping.fix_rhs_typing; the irrelevant iota reduct comes from
    Conversion/PCUICIotaIrrelSubslet.iota_irrel_rhs through
    PCUICIotaTyping.iota_irrel_rhs_typing; the cofixpoint under a projection
    from Conversion/PCUICCoFixTyping.cofix_proj_rhs_typing; the cofixpoint
    under a match from PCUICCoFixCaseTyping.cofix_case_rhs_typing; and the
    projection type's substitution congruence from
    Typing/PCUICSubstCongr.conv_subst_proj_of_ind_params, fed by
    [deep_ind_params_subslet].

    The irrelevant iota obligation takes the sorting of the case's result
    type as a premise rather than proving it, and the [cumul_iota_irrel]
    case below supplies it from the induction hypothesis on the rule's own
    conversion premise. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICCases
  PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICEquality
  PCUICTyping PCUICReduction PCUICGlobalEnv PCUICClosed
  PCUICOnFreeVars PCUICGuardCondition PCUICSigmaCalculus
  PCUICCumulativitySpec PCUICCumulSize
  PCUICWeakeningEnv PCUICWeakeningEnvConv PCUICWeakeningEnvTyp
  PCUICClosedConv PCUICClosedTyp PCUICOnFreeVarsSpec
  PCUICWfUniverses PCUICValidity PCUICOpenStatementsCore
  PCUICSubslet PCUICSubstitution PCUICValidityProj PCUICProjTypeValid
  PCUICContextSubst PCUICCumulTypingCore
  PCUICValidityFull PCUICInstTyp PCUICContextConversionTyp PCUICWeakeningTyp
  PCUICUnivInstanceCongr PCUICSubstCongr PCUICUnivSubstitutionTyp
  PCUICUnivSubstitutionConv PCUICAbstractInstance PCUICValidityCtor
  PCUICRenameTyp
  PCUICCongrRight PCUICIotaTyping PCUICFixTyping PCUICTypeJoin.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal PCUICNormalSpine
  PCUICAlgoConvCompleteness PCUICNormalCumulTyping PCUICCoFixTyping
  PCUICIotaIrrelSubslet.
From MetaRocq.PCUIC Require Import PCUICSortedInjectivity PCUICBoundedEndpoint
  PCUICBoundedIota.

From Equations Require Import Equations.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

Section CumulTypingCases.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(* ========================================================================= *)
(** ** Type change                                                           *)
(* ========================================================================= *)

Lemma ept_Cumul {Γ t u A B s} :
  (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A) ->
  Σ ;;; Γ |- B : tSort s ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
  (Σ ;;; Γ |- t : B) × (Σ ;;; Γ |- u : B).
Proof using Type.
  intros [ht hu] hB hAB.
  split; (eapply type_Cumul; [eassumption|exact hB|exact hAB]).
Qed.

(* ========================================================================= *)
(** ** Sorts                                                                 *)
(*                                                                           *)
(*  [cumul_Sort] concludes at [tSort (Sort.super s')], the RIGHT sort's       *)
(*  successor, so it is the LEFT endpoint that has to move: [type_Sort]      *)
(*  gives it at [tSort (Sort.super s)], and [Sort.super] is monotone.        *)
(* ========================================================================= *)

Lemma ept_Sort {Γ s s'} :
  wf_local Σ Γ -> wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  (Σ ;;; Γ |- tSort s : tSort (Sort.super s'))
  × (Σ ;;; Γ |- tSort s' : tSort (Sort.super s')).
Proof using Type.
  intros wfΓ ws ws' cs.
  split; [|now apply type_Sort].
  eapply type_Cumul with (A := tSort (Sort.super s))
                         (s := Sort.super (Sort.super s')).
  - now apply type_Sort.
  - apply type_Sort; [exact wfΓ|now apply wf_sort_super].
  - apply cumul_Sort; [exact wfΓ|now apply wf_sort_super
                      |now apply wf_sort_super|now apply compare_sort_super].
Qed.

(* ========================================================================= *)
(** ** Declared constants                                                    *)
(*                                                                           *)
(*  The two instances give the constant two different declared types. The    *)
(*  right one moves to the left one by instance congruence on the declared   *)
(*  arity, which is typed in the empty context and then weakened.            *)
(* ========================================================================= *)

Lemma const_type_sorting {Γ c decl u} :
  wf_local Σ Γ ->
  declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  ∑ s, (Σ ;;; Γ |- decl.(cst_type)@[u] : tSort s@[u])
     × ((Σ.1, decl.(cst_universes)) ;;; [] |- decl.(cst_type) : tSort s).
Proof using wfΣ.
  intros wfΓ isdecl cu.
  pose proof (on_declared_constant wfΣ isdecl) as ond.
  destruct ond as (_ & s & hs & _). cbn in hs.
  exists s. split; [|exact hs].
  eapply (weaken_ctx (Γ := []) Γ wfΓ).
  exact (typing_subst_instance_decl Σ [] decl.(cst_type) (tSort s) c
           (ConstantDecl decl) u wfΣ
           (declared_constant_lookup (wfΣ := wfΣ) isdecl) hs cu).
Qed.

Lemma ept_Const {Γ c decl u u'} :
  wf_local Σ Γ ->
  declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  consistent_instance_ext Σ decl.(cst_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  (Σ ;;; Γ |- tConst c u : decl.(cst_type)@[u])
  × (Σ ;;; Γ |- tConst c u' : decl.(cst_type)@[u]).
Proof using wfΣ.
  intros wfΓ isdecl cu cu' hcmp.
  split; [now eapply type_Const|].
  destruct (const_type_sorting wfΓ isdecl cu) as [s [hsu hs]].
  eapply type_Cumul with (A := decl.(cst_type)@[u']) (s := s@[u]).
  - now eapply type_Const.
  - exact hsu.
  - eapply weaken_ctx_cumulSpec0; [exact wfΓ|].
    apply cumul_Sym.
    exact (typing_univ_instance_congr_decl Σ [] decl.(cst_type) (tSort s) c
             (ConstantDecl decl) u u' wfΣ
             (declared_constant_lookup (wfΣ := wfΣ) isdecl) hs cu cu' hcmp).
Qed.

(* ========================================================================= *)
(** ** Application                                                           *)
(*                                                                           *)
(*  [type_App] on the right gives [B {0 := u'}]; the conclusion asks for     *)
(*  [B {0 := u}], and one-hole substitution congruence closes the gap.       *)
(* ========================================================================= *)

Lemma ept_App {Γ t t' u u' na A B s} :
  Σ ;;; Γ |- tProd na A B : tSort s ->
  (Σ ;;; Γ |- t : tProd na A B) × (Σ ;;; Γ |- t' : tProd na A B) ->
  cumulSpec0 typing Σ Γ Conv u u' A ->
  (Σ ;;; Γ |- u : A) × (Σ ;;; Γ |- u' : A) ->
  (Σ ;;; Γ |- tApp t u : B {0 := u}) × (Σ ;;; Γ |- tApp t' u' : B {0 := u}).
Proof using wfΣ.
  intros hP [ht ht'] hc [hu hu'].
  split; [now eapply type_App|].
  destruct (inversion_Prod_codom hP) as [sB hB].
  eapply type_Cumul with (A := B {0 := u'}) (s := sB).
  1: now eapply type_App.
  1: exact (substitution0 (wfΣ := wfΣ) hB hu).
  apply cumul_Sym.
  exact (conv_subst0 (wfΣ := wfΣ) hB hu hu' hc).
Qed.

(* ========================================================================= *)
(** ** Beta, zeta and a let-bound variable                                   *)
(* ========================================================================= *)

(** An unsorted assumption judgement carries a sort; [type_Prod] wants it
    named, while [type_Lambda] takes the judgement as it stands. *)
Lemma j_vass_sorted {Γ} {na : aname} {A} :
  lift_typing typing Σ Γ (j_vass na A) ->
  ∑ s, lift_typing typing Σ Γ (j_vass_s na A s).
Proof using Type.
  intros (_ & s & hA & _ & hrel).
  exists s. exact (tt, existT _ s (hA, conj eq_refl hrel)).
Qed.

Lemma ept_beta {Γ na A t a B sB} :
  lift_typing typing Σ Γ (j_vass na A) ->
  Σ ;;; Γ ,, vass na A |- t : B ->
  Σ ;;; Γ ,, vass na A |- B : tSort sB ->
  Σ ;;; Γ |- a : A ->
  (Σ ;;; Γ |- tApp (tLambda na A t) a : B {0 := a})
  × (Σ ;;; Γ |- t {0 := a} : B {0 := a}).
Proof using wfΣ.
  intros hj ht hB ha.
  split; [|exact (substitution0 (wfΣ := wfΣ) ht ha)].
  destruct (j_vass_sorted hj) as [sA hjs].
  eapply type_App with (s := Sort.sort_of_product sA sB).
  - exact (type_Prod Σ Γ na A B sA sB hjs hB).
  - exact (type_Lambda Σ Γ na A t B hj ht).
  - exact ha.
Qed.

Lemma ept_zeta {Γ na A t a B sB} :
  lift_typing typing Σ Γ (j_vdef na a A) ->
  Σ ;;; Γ ,, vdef na a A |- t : B ->
  Σ ;;; Γ ,, vdef na a A |- B : tSort sB ->
  (Σ ;;; Γ |- tLetIn na a A t : B {0 := a})
  × (Σ ;;; Γ |- t {0 := a} : B {0 := a}).
Proof using wfΣ.
  intros hj ht hB.
  split; [|exact (substitution_let (wfΣ := wfΣ) ht)].
  eapply type_Cumul with (A := tLetIn na a A B) (s := sB).
  - now apply type_LetIn.
  - exact (substitution_let (wfΣ := wfΣ) hB).
  - (* [tLetIn na a A B] zeta-reduces to [B {0 := a}] at [tSort sB]; the
       instance of [cumul_zeta] that says so takes the SORT as the body. *)
    change (tSort sB) with ((tSort sB) {0 := a}).
    eapply cumul_zeta; [exact hj|exact hB|].
    apply type_Sort; [exact (typing_wf_local hB)|].
    exact (typing_wf_sort wfΣ hB).
Qed.

(* ========================================================================= *)
(** ** Binders                                                               *)
(*                                                                           *)
(*  [PCUICValidity] already proves the right endpoint for lambda and let.    *)
(*  The product is the same argument, and simpler: [type_Prod] lands on the  *)
(*  conclusion's sort directly, so no final [type_Cumul] is needed.          *)
(* ========================================================================= *)

Lemma ept_Prod {Γ na na' a a' b b' s1 s2} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na a s1) ->
  cumulSpec0 typing Σ Γ Conv a a' (tSort s1) ->
  (Σ ;;; Γ |- a : tSort s1) × (Σ ;;; Γ |- a' : tSort s1) ->
  (Σ ;;; Γ ,, vass na a |- b : tSort s2)
    × (Σ ;;; Γ ,, vass na a |- b' : tSort s2) ->
  (Σ ;;; Γ |- tProd na a b : tSort (Sort.sort_of_product s1 s2))
  × (Σ ;;; Γ |- tProd na' a' b' : tSort (Sort.sort_of_product s1 s2)).
Proof using wfΣ.
  intros hna hj hcv [ha ha'] [hb hb'].
  pose proof (wfΓ := typing_wf_local ha).
  split; [exact (type_Prod Σ Γ na a b s1 s2 hj hb)|].
  (* the primed binder judgement, at the SAME sort: the relevance moves
     along [eq_binder_annot] and the sort is pinned by the rule *)
  assert (hj' : lift_typing typing Σ Γ (j_vass_s na' a' s1)).
  { destruct hj as (_ & s0 & _ & e & er). cbn in e. subst s0.
    split; [exact tt|]. exists s1. split; [exact ha'|].
    split; [reflexivity|]. cbn in er |- *. now rw -hna. }
  assert (wfΓ' : wf_local Σ (Γ ,, vass na' a')).
  { exact (All_local_env_snoc (decl := vass na' a') wfΓ
             (lift_sorting_forget_univ hj')). }
  assert (hctx : cumul_ctx Σ (Γ ,, vass na' a') (Γ ,, vass na a)).
  { constructor.
    - exact (cumul_ctx_pb_refl wfΓ).
    - eapply all_decls_alpha_vass; [exact (eq_sym hna)|].
      split; [exact (cumul_Sym typing Σ Γ _ a a' (tSort s1) hcv)|exact ha]. }
  exact (type_Prod Σ Γ na' a' b' s1 s2 hj'
           (context_cumulativity_typing hctx wfΓ' hb')).
Qed.

Lemma ept_Lambda {Γ na na' ty ty' codom s s2 t t'} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na ty s) ->
  cumulSpec0 typing Σ Γ Conv ty ty' (tSort s) ->
  (Σ ;;; Γ |- ty : tSort s) × (Σ ;;; Γ |- ty' : tSort s) ->
  Σ ;;; Γ ,, vass na ty |- codom : tSort s2 ->
  (Σ ;;; Γ ,, vass na ty |- t : codom) × (Σ ;;; Γ ,, vass na ty |- t' : codom) ->
  (Σ ;;; Γ |- tLambda na ty t : tProd na ty codom)
  × (Σ ;;; Γ |- tLambda na' ty' t' : tProd na ty codom).
Proof using wfΣ.
  intros hna hj hcv [hty hty'] hcod [ht ht'].
  split.
  - exact (type_Lambda Σ Γ na ty t codom (lift_sorting_forget_univ hj) ht).
  - exact (cumul_Lambda_right hna hj hcv hty hty' ht' hcod).
Qed.

Lemma ept_LetIn {Γ na na' t t' ty ty' codom s s2 u u'} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (Judge (Some t) ty (Some s) (Some na.(binder_relevance))) ->
  cumulSpec0 typing Σ Γ Conv t t' ty ->
  (Σ ;;; Γ |- t : ty) × (Σ ;;; Γ |- t' : ty) ->
  cumulSpec0 typing Σ Γ Conv ty ty' (tSort s) ->
  (Σ ;;; Γ |- ty : tSort s) × (Σ ;;; Γ |- ty' : tSort s) ->
  Σ ;;; Γ ,, vdef na t ty |- codom : tSort s2 ->
  (Σ ;;; Γ ,, vdef na t ty |- u : codom)
    × (Σ ;;; Γ ,, vdef na t ty |- u' : codom) ->
  (Σ ;;; Γ |- tLetIn na t ty u : tLetIn na t ty codom)
  × (Σ ;;; Γ |- tLetIn na' t' ty' u' : tLetIn na t ty codom).
Proof using wfΣ.
  intros hna hj hcvt [ht ht'] hcvty [hty hty'] hcod [hu hu'].
  split.
  - exact (type_LetIn Σ Γ na t ty u codom (lift_sorting_forget_univ hj) hu).
  - exact (cumul_LetIn_right hna hj hcvt hcvty ht ht' hty hty' hu' hcod).
Qed.

(* ========================================================================= *)
(** ** Delta                                                                 *)
(* ========================================================================= *)

Lemma ept_delta {Γ c decl body u} :
  declared_constant Σ c decl ->
  Σ ;;; Γ |- tConst c u : decl.(cst_type)@[u] ->
  decl.(cst_body) = Some body ->
  (Σ ;;; Γ |- tConst c u : decl.(cst_type)@[u])
  × (Σ ;;; Γ |- body@[u] : decl.(cst_type)@[u]).
Proof using wfΣ.
  intros isdecl ht hbody.
  split; [exact ht|].
  destruct (inversion_Const_consistent ht) as [decl' [isdecl' cu]].
  (* the rule carries the declaration, and typing carries the instance's
     consistency; the two declarations agree *)
  pose proof (e := declared_constant_lookup (wfΣ := wfΣ) isdecl).
  pose proof (e' := declared_constant_lookup (wfΣ := wfΣ) isdecl').
  rw e in e'. noconf e'.
  exact (declared_constant_body_typing (typing_wf_local ht) isdecl hbody cu).
Qed.

(* ========================================================================= *)
(** ** Declared inductives and constructors                                  *)
(*                                                                           *)
(*  As for a constant: the two instances give two declared types, and the    *)
(*  right one moves to the left one by instance congruence on the type as    *)
(*  declared, which lives in the empty context.                              *)
(* ========================================================================= *)

Lemma declared_minductive_lookup {i mdecl idecl} :
  declared_inductive Σ i mdecl idecl ->
  lookup_env Σ.1 i.(inductive_mind) = Some (InductiveDecl mdecl).
Proof using wfΣ.
  intro isdecl.
  unshelve eapply declared_inductive_to_gen in isdecl; tea.
  exact isdecl.p1.
Qed.

Lemma ind_type_sorting {i mdecl idecl} :
  declared_inductive Σ i mdecl idecl ->
  ∑ s, (Σ.1, mdecl.(ind_universes)) ;;; [] |- idecl.(ind_type) : tSort s.
Proof using wfΣ.
  intro isdecl.
  destruct (on_declared_inductive (wfΣ := wfΣ) isdecl) as [onmind onind].
  destruct (onArity onind) as (_ & s & hs & _). cbn in hs.
  now exists s.
Qed.

(** One instantiated declared type, at the sort the congruence uses. *)
Lemma decl_type_instance {Γ t s c d u} :
  wf_local Σ Γ ->
  lookup_env Σ.1 c = Some d ->
  (Σ.1, universes_decl_of_decl d) ;;; [] |- t : tSort s ->
  consistent_instance_ext Σ (universes_decl_of_decl d) u ->
  Σ ;;; Γ |- t@[u] : tSort s@[u].
Proof using wfΣ.
  intros wfΓ e hs cu.
  eapply (weaken_ctx (Γ := []) Γ wfΓ).
  exact (typing_subst_instance_decl Σ [] t (tSort s) c d u wfΣ e hs cu).
Qed.

(** And the move from the right instance's declared type to the left's. *)
Lemma decl_type_retype {Γ tm t s c d u u'} :
  wf_local Σ Γ ->
  lookup_env Σ.1 c = Some d ->
  (Σ.1, universes_decl_of_decl d) ;;; [] |- t : tSort s ->
  consistent_instance_ext Σ (universes_decl_of_decl d) u ->
  consistent_instance_ext Σ (universes_decl_of_decl d) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  Σ ;;; Γ |- tm : t@[u'] ->
  Σ ;;; Γ |- tm : t@[u].
Proof using wfΣ.
  intros wfΓ e hs cu cu' hcmp htm.
  eapply type_Cumul with (A := t@[u']) (s := s@[u]).
  - exact htm.
  - exact (decl_type_instance wfΓ e hs cu).
  - eapply weaken_ctx_cumulSpec0; [exact wfΓ|].
    apply cumul_Sym.
    exact (typing_univ_instance_congr_decl Σ [] t (tSort s) c d u u'
             wfΣ e hs cu cu' hcmp).
Qed.

Lemma ept_Ind {Γ i u u' mdecl idecl} :
  wf_local Σ Γ ->
  declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  (Σ ;;; Γ |- tInd i u : idecl.(ind_type)@[u])
  × (Σ ;;; Γ |- tInd i u' : idecl.(ind_type)@[u]).
Proof using wfΣ.
  intros wfΓ isdecl cu cu' hcmp.
  split; [now eapply type_Ind|].
  destruct (ind_type_sorting isdecl) as [s hs].
  eapply (decl_type_retype (c := i.(inductive_mind)) (d := InductiveDecl mdecl));
    try eassumption.
  - exact (declared_minductive_lookup isdecl).
  - now eapply type_Ind.
Qed.

(** The constructor's declared type mentions the instance twice: in the
    universe substitution of [cstr_type] and in the [inds] substitution that
    closes the arities context. Both are recovered at once by reading it as
    the type at the ABSTRACT instance, substituted: that one is typed in the
    empty context, so [decl_type_retype] applies to it unchanged. *)
Lemma ctor_type_abstract {i k mdecl idecl cdecl} :
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  ∑ s, (Σ.1, mdecl.(ind_universes)) ;;; []
       |- type_of_constructor mdecl cdecl (i, k) (uabs mdecl) : tSort s.
Proof using wfΣ.
  intro isdecl.
  pose proof (declm := isdecl.p1.p1).
  destruct (validity_Construct (Σ := (Σ.1, mdecl.(ind_universes)))
              (wfΣ := wfΣ) (Γ := []) localenv_nil isdecl
              (abstract_instance_consistent _ _ declm)) as (_ & s & hs & _).
  cbn in hs. now exists s.
Qed.

(** At a consistent instance the abstract instance is erased. *)
Lemma ctor_type_at_instance {i k mdecl cdecl v} :
  consistent_instance_ext Σ mdecl.(ind_universes) v ->
  (type_of_constructor mdecl cdecl (i, k) (uabs mdecl))@[v]
  = type_of_constructor mdecl cdecl (i, k) v.
Proof using Type.
  intro cv.
  rw subst_instance_type_of_constructor.
  unfold uabs. now rw (subst_instance_id_mdecl Σ v mdecl cv).
Qed.

Lemma ept_Construct {Γ i k u u' mdecl idecl cdecl} :
  wf_local Σ Γ ->
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  (Σ ;;; Γ |- tConstruct i k u : type_of_constructor mdecl cdecl (i, k) u)
  × (Σ ;;; Γ |- tConstruct i k u' : type_of_constructor mdecl cdecl (i, k) u).
Proof using wfΣ.
  intros wfΓ isdecl cu cu' hcmp.
  split; [now eapply type_Construct|].
  destruct (ctor_type_abstract isdecl) as [s hs].
  rw -(ctor_type_at_instance (i := i) (k := k) (cdecl := cdecl) cu).
  eapply (decl_type_retype (c := i.(inductive_mind)) (d := InductiveDecl mdecl)
            (u := u) (u' := u') wfΓ
            (declared_minductive_lookup isdecl.p1) hs cu cu' hcmp).
  rw (ctor_type_at_instance (i := i) (k := k) (cdecl := cdecl) cu').
  now eapply type_Construct.
Qed.

(* ========================================================================= *)
(** ** Fixpoints and cofixpoints                                             *)
(*                                                                           *)
(*  [type_Fix] on the right mfixpoint lands at ITS own declared type; the    *)
(*  pointwise relation supplies the conversion back to the left one's, at a  *)
(*  sort that the conjoined premise has already typed both ends at.          *)
(* ========================================================================= *)

Lemma mfix_nth_retype {Γ mfix mfix' idx decl tm} :
  nth_error mfix idx = Some decl ->
  cumul_mfixpoint
    (fun Δ t u A => (cumulSpec0 typing Σ Δ Conv t u A)
                    * (Σ ;;; Δ |- t : A × Σ ;;; Δ |- u : A)) Γ mfix mfix' ->
  (forall decl', nth_error mfix' idx = Some decl' ->
     Σ ;;; Γ |- tm : decl'.(dtype)) ->
  Σ ;;; Γ |- tm : decl.(dtype).
Proof using Type.
  intros hnth hcm hty. unfold cumul_mfixpoint in hcm.
  destruct (All2_nth_error_Some _ _ hcm hnth)
    as [decl' [hnth' [s [[hc [hd hd']] _]]]].
  eapply type_Cumul with (A := decl'.(dtype)) (s := s).
  - exact (hty decl' hnth').
  - exact hd.
  - exact (cumul_Sym typing Σ Γ Conv _ _ (tSort s) hc).
Qed.

Lemma ept_Fix {Γ mfix mfix' idx decl} :
  nth_error mfix idx = Some decl ->
  wf_local Σ Γ ->
  fix_guard Σ Γ mfix -> fix_guard Σ Γ mfix' ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
  wf_fixpoint Σ mfix -> wf_fixpoint Σ mfix' ->
  cumul_mfixpoint
    (fun Δ t u A => (cumulSpec0 typing Σ Δ Conv t u A)
                    * (Σ ;;; Δ |- t : A × Σ ;;; Δ |- u : A)) Γ mfix mfix' ->
  (Σ ;;; Γ |- tFix mfix idx : decl.(dtype))
  × (Σ ;;; Γ |- tFix mfix' idx : decl.(dtype)).
Proof using Type.
  intros hnth wfΓ hg hg' ht hb ht' hb' hwf hwf' hcm.
  clear -hnth wfΓ hg hg' ht hb ht' hb' hwf hwf' hcm.
  split; [now eapply type_Fix|].
  eapply (mfix_nth_retype hnth hcm).
  intros decl' hnth'. now eapply type_Fix.
Qed.

Lemma ept_CoFix {Γ mfix mfix' idx decl} :
  nth_error mfix idx = Some decl ->
  wf_local Σ Γ ->
  cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix' ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
  wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
  cumul_mfixpoint
    (fun Δ t u A => (cumulSpec0 typing Σ Δ Conv t u A)
                    * (Σ ;;; Δ |- t : A × Σ ;;; Δ |- u : A)) Γ mfix mfix' ->
  (Σ ;;; Γ |- tCoFix mfix idx : decl.(dtype))
  × (Σ ;;; Γ |- tCoFix mfix' idx : decl.(dtype)).
Proof using Type.
  intros hnth wfΓ hg hg' ht hb ht' hb' hwf hwf' hcm.
  split; [now eapply type_CoFix|].
  eapply (mfix_nth_retype hnth hcm).
  intros decl' hnth'. now eapply type_CoFix.
Qed.

(* ========================================================================= *)
(** ** A let-bound variable                                                  *)
(* ========================================================================= *)

Lemma ept_rel {Γ i body decl} :
  wf_local Σ Γ ->
  nth_error Γ i = Some decl ->
  decl.(decl_body) = Some body ->
  (Σ ;;; Γ |- tRel i : lift0 (S i) decl.(decl_type))
  × (Σ ;;; Γ |- lift0 (S i) body : lift0 (S i) decl.(decl_type)).
Proof using wfΣ.
  intros wfΓ hnth hbody. split; [now eapply type_Rel|].
  destruct decl as [dna dbody dty]. cbn in hbody. subst dbody.
  pose proof (od := All_local_env_nth_error wfΓ hnth).
  pose proof (hb := unlift_TermTyp od). cbn in hb. cbn.
  (* weaken the body's typing from the suffix back to the whole context *)
  pose proof (hlen := nth_error_Some_length hnth).
  assert (hfl : S i = #|firstn (S i) Γ|)
    by (rw List.length_firstn; lia).
  assert (hwf : wf_local Σ (skipn (S i) Γ ,,, firstn (S i) Γ)).
  { unfold app_context. rw firstn_skipn. exact wfΓ. }
  pose proof (X := weakening_length Σ (skipn (S i) Γ) (firstn (S i) Γ)
                     body dty (S i) wfΣ hfl hwf hb).
  unfold app_context in X. rw firstn_skipn in X. exact X.
Qed.

(* ========================================================================= *)
(** ** Projection and match                                                  *)
(*                                                                           *)
(*  Both rules retype the right-hand elimination at the LEFT one's result    *)
(*  type. The two moves are the named obligations of                         *)
(*  PCUICOpenStatementsCore.v, so neither is restated here.                  *)
(* ========================================================================= *)

Lemma ept_Proj (hIndParams : @IndParamsStatement cf Σ)
    {Γ p c c' u mdecl idecl cdecl pdecl args s} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  #|args| = ind_npars mdecl ->
  Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s ->
  cumulSpec0 typing Σ Γ Conv c c' (mkApps (tInd p.(proj_ind) u) args) ->
  (Σ ;;; Γ |- c : mkApps (tInd p.(proj_ind) u) args)
    × (Σ ;;; Γ |- c' : mkApps (tInd p.(proj_ind) u) args) ->
  (Σ ;;; Γ |- tProj p c : subst0 (c :: List.rev args) pdecl.(proj_type)@[u])
  × (Σ ;;; Γ |- tProj p c' : subst0 (c :: List.rev args) pdecl.(proj_type)@[u]).
Proof using wfΣ.
  intros isdecl hlen hsort hcv [hc hc'].
  split; [now eapply type_Proj|].
  destruct (conv_subst_proj_of_ind_params hIndParams Γ p mdecl idecl cdecl pdecl
              u args c c' isdecl hlen hc hc' hcv)
    as [s0 [h0 [h0' hconv]]].
  eapply type_Cumul with (A := subst0 (c' :: List.rev args) pdecl.(proj_type)@[u])
                         (s := s0).
  - now eapply type_Proj.
  - exact h0.
  - exact (cumul_Sym typing Σ Γ Conv _ _ (tSort s0) hconv).
Qed.

Lemma ept_Case (hCase : CaseRightStatement Σ)
    {Γ ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
  let ptm' := it_mkLambda_or_LetIn predctx' p'.(preturn) in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices predctx ->
  case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl ptm brs ->
  Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort ps' ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p' ps' mdecl idecl indices' predctx' ->
  case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p' ps' mdecl idecl ptm' brs' ->
  cumul_predicate (fun Δ x y z => cumulSpec0 typing Σ Δ Conv x y z)
    (compare_universe Σ Conv) Γ p p'
    (List.rev ((ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)])) ps ->
  cumulSpec0 typing Σ Γ Conv c c'
    (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  (Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices))
    × (Σ ;;; Γ |- c'
         : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  cumul_branches (fun Δ x y z => cumulSpec0 typing Σ Δ Conv x y z)
    Γ p brs brs' typs ->
  (Σ ;;; Γ |- tCase ci p c brs : mkApps ptm (indices ++ [c]))
  × (Σ ;;; Γ |- tCase ci p' c' brs' : mkApps ptm (indices ++ [c])).
Proof using Type.
  intros predctx ptm predctx' ptm'.
  intros isdecl hret hside hbrs hret' hside' hbrs' hpred hcv [hc _] hbr.
  split; [now eapply type_Case|].
  destruct (hCase Γ ci p p' ps ps' c c' brs brs' typs indices indices'
              mdecl idecl isdecl hret hside hbrs hret' hside' hbrs'
              hpred hcv hbr) as [s [hc' [hsort hconv]]].
  eapply type_Cumul with (A := mkApps ptm' (indices' ++ [c'])) (s := s).
  - now eapply type_Case.
  - exact hsort.
  - exact hconv.
Qed.

End CumulTypingCases.

(* ========================================================================= *)
(** * The induction                                                          *)
(*                                                                           *)
(*  Everything above is used here, together with the reduction obligations   *)
(*  that PCUICOpenStatementsCore.v already names. [cumul_fix] is the only    *)
(*  reduction rule whose reduct typing is a theorem rather than an           *)
(*  obligation ([fix_rhs_typing]), so it takes no hypothesis.                *)
(* ========================================================================= *)

Section Assembly.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.

(** The two declaration-telescope restrictions the conversion development
    carries; they are what the applied theorems below need. *)
Context (hIndLF : ind_telescope_let_free Σ)
        (hCtorLF : ctor_args_let_free Σ).

(** What is still open: the match congruence's right endpoint and the reduct
    typing of a projection. The relevant iota rule's reduct is no longer
    among them: PCUICBoundedIota.iota_rhs_typing_below types it from sorted
    Property 1 and endpoint typing at derivations strictly smaller than the
    one being analysed, which is what the size induction below hands its
    [cumul_iota_rel] case. *)
Context (hCase : CaseRightStatement Σ)
        (hProjRed : ProjRhsStatement Σ).

(** Sorted Property 1 and the sort coherence it is read with, which is what
    the iota case's route through PCUICBoundedIota.v costs. Coherence is not
    a new assumption of the development, being
    Conversion/PCUICDeepTypeJoin.sort_coherence_deep from normalization; it
    is taken here so that a caller with another proof of it may use this
    file. *)
Context (hSorts : SortCoherence Σ)
        (hInj : SortedTypeCtorInjStatement Σ).

(** The obligations that are theorems, applied once here. *)
Let hIndParams : @IndParamsStatement cf Σ := deep_ind_params_subslet (Σ := Σ).

Let hIotaIrrel := iota_irrel_rhs_typing (iota_irrel_rhs hIndLF hCtorLF).

Let hCoFixProj := deep_cofix_proj_rhs (Σ := Σ) hIndLF hCtorLF.

(** The step of the induction: endpoint typing at a bound, given it at every
    smaller bound.

    The recursion is on [PCUICCumulSize.cumul_size] rather than on the
    derivation, so that each case may use endpoint typing at the derivations
    STRICTLY BELOW the one it analyses, which is [GapsBelow]. Only
    [cumul_iota_rel] needs it; every other case takes its premises' endpoint
    typings, which is what an ordinary induction would have given it, and the
    size obligations are all [S] of a maximum over the premises. *)
Lemma cumul_typing_step {n} (IHn : forall m, m < n -> GapsBelow Σ m) :
  GapsBelow Σ n.
Proof using wfΣ norm hIndLF hCtorLF hCase hProjRed hSorts hInj.
  intros Γ pb t u A c hlt.
  (* endpoint typing at every derivation strictly smaller than this one: the
     induction hypothesis, read at this node's own size *)
  pose proof (gaps := IHn (cumul_size c) hlt).
  clear hlt IHn.
  revert gaps.
  destruct c; intro gaps.

  (* reflexivity, proof irrelevance and the two eta rules carry both
     endpoints already *)
  all: try solve [split; assumption].

  (* --- cumul_Trans, cumul_Sym: the two ends of the composite --- *)
  1:{ exact (fst (gaps _ _ _ _ _ c1 ltac:(sz)),
             snd (gaps _ _ _ _ _ c2 ltac:(sz))). }
  1:{ exact (snd (gaps _ _ _ _ _ c ltac:(sz)),
             fst (gaps _ _ _ _ _ c ltac:(sz))). }

  (* --- cumul_Cumul --- *)
  1:{ exact (ept_Cumul (gaps _ _ _ _ _ c1 ltac:(sz)) t0 c2). }

  (* --- the congruences with no recursive premise --- *)
  1:{ eapply ept_Ind; eassumption. }
  1:{ eapply ept_Construct; eassumption. }
  1:{ eapply ept_Sort; eassumption. }
  1:{ eapply ept_Const; eassumption. }

  (* --- cumul_App --- *)
  1:{ eapply ept_App; try eassumption;
      match goal with H : cumulSpec0 _ _ _ _ _ _ _ |- _ =>
        exact (gaps _ _ _ _ _ H ltac:(sz)) end. }

  (* --- cumul_Lambda, cumul_Prod, cumul_LetIn --- *)
  1:{ exact (ept_Lambda e l c1 (gaps _ _ _ _ _ c1 ltac:(sz)) t0
               (gaps _ _ _ _ _ c2 ltac:(sz))). }
  1:{ exact (ept_Prod e l c1 (gaps _ _ _ _ _ c1 ltac:(sz))
               (gaps _ _ _ _ _ c2 ltac:(sz))). }
  1:{ exact (ept_LetIn e l c1 (gaps _ _ _ _ _ c1 ltac:(sz)) c2
               (gaps _ _ _ _ _ c2 ltac:(sz)) t0
               (gaps _ _ _ _ _ c3 ltac:(sz))). }

  (* --- cumul_Case.  The predicate's and the branches' own relations are
         passed as they stand; only the scrutinee's needs its endpoints. --- *)
  1:{ exact (ept_Case hCase d t c0 c1 t0 c2 c3 c4 c5
               (gaps _ _ _ _ _ c5 ltac:(sz)) c6). }

  (* --- cumul_Proj --- *)
  1:{ eapply ept_Proj; try eassumption;
      match goal with H : cumulSpec0 _ _ _ _ _ _ _ |- _ =>
        exact (gaps _ _ _ _ _ H ltac:(sz)) end. }

  (* --- cumul_Fix, cumul_CoFix.  The mutual block's relation carries one
         conversion per definition, and [cumul_mfixpoint_conj] attaches their
         endpoints, the size of each being under the block's own. --- *)
  1:{ exact (ept_Fix e a f f0 a0 a1 a2 a3 i i0
               (cumul_mfixpoint_conj Σ (fun _ _ _ => unit)
                  (fun Γ pb t u A =>
                     ((Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A))%type)
                  _ (fun _ _ _ _ _ => tt) gaps c ltac:(sz))). }
  1:{ exact (ept_CoFix e a c c0 a0 a1 a2 a3 i i0
               (cumul_mfixpoint_conj Σ (fun _ _ _ => unit)
                  (fun Γ pb t u A =>
                     ((Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A))%type)
                  _ (fun _ _ _ _ _ => tt) gaps c1 ltac:(sz))). }

  (* --- cumul_beta, cumul_zeta, cumul_rel --- *)
  1:{ eapply ept_beta; eassumption. }
  1:{ eapply ept_zeta; eassumption. }
  1:{ eapply ept_rel; eassumption. }

  (* --- cumul_iota_rel.  This is the case the size is for: the rule's own
         typing premise for the scrutinee is a sub-derivation, so the reduct
         is typed by PCUICBoundedIota.iota_rhs_typing_below at this node's
         bound. --- *)
  1:{ split; [now eapply type_Case|].
      exact (iota_rhs_typing_below hSorts hInj hIndLF hCtorLF gaps t
               ltac:(sz) d t0 c0 c1 e0 e1). }

  (* --- cumul_iota_irrel.  The obligation asks for the typing of the lifted
         case type, which is the left end of the rule's own conversion
         premise. --- *)
  1:{ pose proof (hlift := fst (gaps _ _ _ _ _ c2 ltac:(sz))).
      split; [now eapply type_Case|].
      eapply hIotaIrrel; try eassumption. now eapply type_Case. }

  (* --- the remaining reductions --- *)
  1:{ split; [assumption|]. eapply unfold_fix_apps_typing; eassumption. }
  1:{ split; [assumption|].
      eapply (deep_cofix_case_rhs hIndLF); eassumption. }
  1:{ split; [assumption|]. now eapply hCoFixProj. }
  1:{ eapply ept_delta; eassumption. }
  1:{ split; [assumption|]. now eapply hProjRed. }
Qed.

(** And the induction itself: [GapsBelow] at every bound, hence at a bound
    above any given derivation. *)
Theorem cumul_typing : CumulTypingStatement Σ.
Proof using wfΣ norm hIndLF hCtorLF hCase hProjRed hSorts hInj.
  assert (h : forall n, GapsBelow Σ n).
  { intro m. induction m using Wf_nat.lt_wf_rect. exact (cumul_typing_step X). }
  intros Γ pb t u A c.
  exact (h (S (cumul_size c)) Γ pb t u A c (le_n _)).
Qed.


(* ========================================================================= *)
(** * Public access                                                          *)
(* ========================================================================= *)

Theorem cumulSpec0_typing Γ pb t u A :
  cumulSpec0 typing Σ Γ pb t u A -> (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A).
Proof using wfΣ norm hIndLF hCtorLF hCase hProjRed hSorts hInj.
  exact (cumul_typing Γ pb t u A).
Qed.

Lemma Conversion_implies_typing Γ t u A :
  Σ ;;; Γ |- t =s u : A -> (Σ ;;; Γ |- t : A) * (Σ ;;; Γ |- u : A).
Proof using wfΣ norm hIndLF hCtorLF hCase hProjRed hSorts hInj.
  intro h. exact (cumulSpec0_typing Γ _ t u A h).
Qed.

Lemma Cumulativity_implies_typing Γ t u A :
  Σ ;;; Γ |- t <=s u : A -> (Σ ;;; Γ |- t : A) * (Σ ;;; Γ |- u : A).
Proof using wfΣ norm hIndLF hCtorLF hCase hProjRed hSorts hInj.
  intro h. exact (cumulSpec0_typing Γ _ t u A h).
Qed.

End Assembly.
