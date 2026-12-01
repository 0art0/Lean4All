(* Distributed under the terms of the MIT license. *)
(** * Alpha-equal well-typed terms are convertible

    Two terms related by [eq_term] and typed at a common type are related by
    [convSpec0] at that type. The proof derives this from the conversion
    congruences rather than assuming a separate alpha-conversion rule.

    The induction follows syntactic equality. A congruence concludes at the
    type built from the left node's annotations; [conv_retarget] moves that
    conclusion to the type in the statement using uniqueness of typing.

    Case comparison is isolated as [AlphaCaseStatement] and discharged in
    [Conversion/PCUICAlphaCase.v], where the predicate contexts can be related
    by typed context conversion. [PCUICAlphaCase.alpha_convSpec0_closed]
    exports the resulting theorem without that hypothesis.

    The syntactic comparison uses the empty global environment, so universe
    instances are compared pointwise. Its induction predicate generalizes
    [napp] to handle application heads at [S napp]. *)

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICUnivSubst PCUICEquality PCUICCases PCUICCumulativitySpec PCUICTyping
  PCUICGlobalEnv PCUICWfUniverses PCUICContextConversionTyp PCUICWeakeningTyp
  PCUICClosed PCUICOnFreeVars PCUICClosedConv PCUICClosedTyp
  PCUICConversionBoundary PCUICCtxInst PCUICAnnotatedTypingBoundary
  PCUICConversionChain PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.


Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

Section AlphaAdmissible.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** A conversion can be read at any type assigned to its left endpoint.
    The conversion boundary supplies the original typing, and uniqueness of
    typing connects the two types by [Chain], including explicit lift
    coherence when needed. *)
Lemma conv_retarget {Γ  t u A B} :
  Σ ⨾ Γ ⊢ t ≡ u : A ->
  Σ ⨾ Γ ⊢ t : B ->
  Σ ⨾ Γ ⊢ t ≡ u : B.
Proof using wfΣ gc gcc positivity_stable.
  intros h hB.
  pose proof (e := conv_typing wfΣ Γ  t u A h).
  exact (conversion_along_conv_path Γ  t u A B
           (typing_unique_path wfΣ Γ t A B (fst e) hB) h).
Qed.

(** The shape of an induction hypothesis.  The two endpoints are typed
    INDEPENDENTLY, at types that need not be the same, and the conversion is
    stated at the LEFT one's.  That is what the cases need: a congruence
    compares two annotations, and each side's annotation is sorted by ITS own
    derivation, at a sort no comparison relates to the other's.  Reading the
    right endpoint at the left type is then a CONSEQUENCE, by the conversion boundary,
    rather than a hypothesis the induction has to be handed. *)
Definition alpha_ih (t u : term) :=
  forall Γ  A B, Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : B ->
    convSpec0 typing Σ Γ  t u A.

(** ** The nodes no typing rule produces *)

Lemma typing_tVar_absurd {Γ i A} : Σ ⨾ Γ ⊢ tVar i : A -> False.
Proof using All. intro h. depind h; eauto. Qed.

Lemma typing_tEvar_absurd {Γ n l A} : Σ ⨾ Γ ⊢ tEvar n l : A -> False.
Proof using All. intro h. depind h; eauto. Qed.

Lemma inversion_tPrim {Γ p T} :
  Σ ⨾ Γ ⊢ tPrim p : T ->
  ∑ prim_ty cdecl, wf_local Σ Γ
    × primitive_constant Σ (prim_val_tag p) = Some prim_ty
    × declared_constant Σ prim_ty cdecl
    × primitive_invariants (prim_val_tag p) cdecl
    × primitive_typing_hyps typing Σ Γ p.
Proof using All.
  intro h. depind h; [|eauto..]. do 2 eexists; eauto.
Qed.

(** ** Inversion of typing, node by node

    Typing is syntax directed, so each node's derivation ends with its own rule
    followed by trailing [type_Conv] steps, and inverting it returns the
    node's OWN data: every variable the rule speaks about is stored on the
    term. *)

Lemma inversion_tConst {Γ c ui T} :
  Σ ⨾ Γ ⊢ tConst c ui : T ->
  ∑ decl, wf_local Σ Γ × declared_constant Σ c decl
          × consistent_instance_ext Σ decl.(cst_universes) ui.
Proof using All.
  intro h. depind h; [|eauto..]. eexists; eauto.
Qed.

Lemma inversion_tProd {Γ na sA sB A B T} :
  Σ ⨾ Γ ⊢ tProd na sA sB A B : T ->
  lift_typing typing Σ Γ (j_vass_s na A sA)
  × (Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort sB).
Proof using Type.
  clear wfΣ gcc positivity_stable positivity_criterion.
  intro h. depind h; [now split|eauto..].
Qed.

Lemma inversion_tLambda {Γ na sA sB A B t T} :
  Σ ⨾ Γ ⊢ tLambda na sA sB A B t : T ->
  lift_typing typing Σ Γ (j_vass_s na A sA)
  × (Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort sB)
  × (Σ ⨾ Γ ,, vass na sA A ⊢ t : B).
Proof using All.
  intro h. depind h; [split; [assumption|split; assumption]|eauto..].
Qed.

Lemma inversion_tApp {Γ na sA sB A B f a T} :
  Σ ⨾ Γ ⊢ tApp na sA sB A B f a : T ->
  lift_typing typing Σ Γ (j_vass_s na A sA)
  × (Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort sB)
  × (Σ ⨾ Γ ⊢ f : tProd na sA sB A B)
  × (Σ ⨾ Γ ⊢ a : A).
Proof using All.
  intro h.
  depind h; [split; [assumption|split; [assumption|split; assumption]]|eauto..].
Qed.

Lemma inversion_tLetIn {Γ na sB b B t T U} :
  Σ ⨾ Γ ⊢ tLetIn na sB b B t T : U ->
  ∑ sT, lift_typing typing Σ Γ
          (Judge (Some b) B (Some sB) (Some na.(binder_relevance)))
        × (Σ ⨾ Γ ,, vdef na sB b B ⊢ T : tSort sT)
        × (Σ ⨾ Γ ,, vdef na sB b B ⊢ t : T).
Proof using Type.
  clear wfΣ gcc positivity_stable positivity_criterion.
  intro h. depind h; [|eauto..].
  eexists; split; [eassumption|split; eassumption].
Qed.

Lemma inversion_tInd {Γ ind ui args T} :
  Σ ⨾ Γ ⊢ tInd ind ui args : T ->
  ∑ mdecl idecl, wf_local Σ Γ × declared_inductive Σ ind mdecl idecl
    × consistent_instance_ext Σ mdecl.(ind_universes) ui
    × ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl ui)).
Proof using Type.
  clear wfΣ gcc positivity_stable positivity_criterion.
  intro h. depind h; [|eauto..].
  do 2 eexists; split; [eauto|split; [eassumption|split; eassumption]].
Qed.

(** A typed inductive node supplies one argument per telescope assumption.
    This fact uses typing alone, independently of positivity. *)
Lemma typing_inductive_argument_count {Γ ind u args T} :
  Σ ⨾ Γ ⊢ tInd ind u args : T ->
  ∑ mib component, declared_inductive Σ ind mib component ×
    (#|args| = (context_assumptions mib.(ind_params) +
      context_assumptions component.(ind_indices))%nat).
Proof using Type.
  clear wfΣ gcc positivity_stable positivity_criterion.
  intro typed.
  destruct (inversion_tInd typed) as [mib [component [_ [declared [_ instantiated]]]]].
  exists mib, component. split; [exact declared|].
  pose proof (ctx_inst_length instantiated) as count.
  rw context_assumptions_rev in count.
  unfold ind_telescope in count.
  rw context_assumptions_subst_instance context_assumptions_app in count.
  lia.
Qed.

Lemma inversion_tConstruct {Γ ind k ui args T} :
  Σ ⨾ Γ ⊢ tConstruct ind k ui args : T ->
  ∑ mdecl idecl cdecl, wf_local Σ Γ
    × declared_constructor Σ (ind, k) mdecl idecl cdecl
    × consistent_instance_ext Σ mdecl.(ind_universes) ui
    × ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind mdecl cdecl ui)).
Proof using All.
  intro h. depind h; [|eauto..].
  do 3 eexists; split; [eauto|split; [eassumption|split; eassumption]].
Qed.

Lemma inversion_tProj {Γ pr u pars s c T} :
  Σ ⨾ Γ ⊢ tProj pr u pars s c : T ->
  ∑ md id cd pd, declared_projection Σ pr md id cd pd
    × consistent_instance_ext Σ md.(ind_universes) u
    × (Σ ⨾ Γ ⊢ c : tInd pr.(proj_ind) u pars)
    × #|pars| = md.(ind_npars)
    × ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u])
    × (Σ ⨾ Γ ⊢ subst0 (c :: List.rev pars) pd.(proj_type)@[u] : tSort s)
    × eq_sort Σ  (subst_instance_sort u pd.(proj_sort)) s.
Proof using All.
  intro h. depind h; [|eauto..].
  do 4 eexists.
  refine (_, (_, (_, (_, (_, (_, _)))))); eassumption.
Qed.

Lemma inversion_tFix {Γ mfix n T} :
  Σ ⨾ Γ ⊢ tFix mfix n : T ->
  ∑ decl, wf_local Σ Γ × fix_guard Σ Γ mfix × nth_error mfix n = Some decl
    × All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix
    × All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix
    × wf_fixpoint Σ mfix
    × All (fun ob => (Σ ⨾ Γ ⊢ ob_lambda ob : ob_pi ob) × (Σ ⨾ Γ ⊢ ob_pi ob : tSort (ob_pi_sort ob))) (guard_obligations Σ mfix).
Proof using All.
  intro h. depind h; [|eauto..]. eexists; repeat split; first [eassumption|eauto].
Qed.

Lemma inversion_tCoFix {Γ mfix n T} :
  Σ ⨾ Γ ⊢ tCoFix mfix n : T ->
  ∑ decl, wf_local Σ Γ × cofix_guard Σ Γ mfix × nth_error mfix n = Some decl
    × All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix
    × All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix
    × wf_cofixpoint Σ mfix.
Proof using All.
  intro h. depind h; [|eauto..]. eexists; repeat split; first [eassumption|eauto].
Qed.

(** ** Reading a conversion at another problem

    Every rule of [convSpec0] concludes at an arbitrary [], and a conversion
    is turned into one by two appeals to symmetry. *)
(** ** Moving the right node's subterms to the left node's annotations

    A congruence states its premises at the LEFT node's annotations and in the
    context the left binder builds, while the right endpoint's typing arrives
    at the right node's own.  The two are related by the comparisons the
    congruence carries, so the conversion-boundary helpers move a judgement from
    one to the other; they are applied here with the two sides SWAPPED, which
    is why each of their premises is read symmetrically. *)

Lemma alpha_vass_cc {Γ} {na na' : aname} {sA sA' A A'} :
  eq_binder_annot na na' -> eq_sort Σ  sA sA' ->
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  lift_typing typing Σ Γ (j_vass_s na' A' sA') ->
  Σ ⨾ Γ ⊢ A ≡ A' : tSort sA ->
  conv_ctx Σ (Γ ,, vass na sA A) (Γ ,, vass na' sA' A')
  × wf_local Σ (Γ ,, vass na sA A).
Proof using wfΣ gc gcc positivity_stable.
  intros eqna es hj hj' cA.
  pose proof (hA := conv_boundary_vass_typ hj).
  pose proof (hA' := conv_boundary_vass_typ hj').
  pose proof (wfΓ := typing_wf_local hA).
  pose proof (ws := typing_wf_sort wfΣ hA).
  pose proof (ws' := typing_wf_sort wfΣ hA').
  eapply conv_boundary_dom_cc_sort.
  - now symmetry.
  - now apply compare_sort_sym'.
  - exact ws.
  - exact hj'.
  - exact (typing_sort_move ws ws' es wfΓ hA).
  - eapply conv_sort_move; [exact ws|exact ws'|exact es|exact wfΓ|].
    eapply conv_Sym. exact cA.
Qed.

Lemma alpha_vass_typ {Γ} {na na' : aname} {sA sA' A A' t T} :
  eq_binder_annot na na' -> eq_sort Σ  sA sA' ->
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  lift_typing typing Σ Γ (j_vass_s na' A' sA') ->
  Σ ⨾ Γ ⊢ A ≡ A' : tSort sA ->
  Σ ⨾ Γ ,, vass na' sA' A' ⊢ t : T ->
  Σ ⨾ Γ ,, vass na sA A ⊢ t : T.
Proof using wfΣ gc gcc positivity_stable.
  intros eqna es hj hj' cA ht.
  destruct (alpha_vass_cc eqna es hj hj' cA) as [hcc wf'].
  exact (context_conversion_typing hcc wf' ht).
Qed.

(** The same for the declaration a let binds: its body is compared too, so the
    swapped appeal carries the left body to the right declaration's type. *)
Lemma alpha_vdef_cc {Γ} {na na' : aname} {sB sB' b b' B B'} :
  eq_binder_annot na na' -> eq_sort Σ  sB sB' ->
  lift_typing typing Σ Γ
    (Judge (Some b) B (Some sB) (Some na.(binder_relevance))) ->
  lift_typing typing Σ Γ
    (Judge (Some b') B' (Some sB') (Some na'.(binder_relevance))) ->
  Σ ⨾ Γ ⊢ B ≡ B' : tSort sB ->
  Σ ⨾ Γ ⊢ b ≡ b' : B ->
  conv_ctx Σ (Γ ,, vdef na sB b B) (Γ ,, vdef na' sB' b' B')
  × wf_local Σ (Γ ,, vdef na sB b B).
Proof using wfΣ gc gcc positivity_stable.
  intros eqna es hj hj' cB cb.
  pose proof (hb := unlift_TermTyp hj).
  pose proof (hjc := hj'). destruct hj as [_ (sb & hB & [[eb hrel]])].
  cbn in hB, eb. subst sb.
  destruct hj' as [hb' (sb' & hB' & [[eb' hrel']])]. cbn in hb', hB', eb'. subst sb'.
  pose proof (wfΓ := typing_wf_local hB).
  pose proof (ws := typing_wf_sort wfΣ hB).
  pose proof (ws' := typing_wf_sort wfΣ hB').
  (* the right declaration's type, read at the sort the LEFT one records *)
  pose proof (hB'l := typing_sort_move ws' ws (compare_sort_sym' es) wfΓ hB').
  eapply conv_boundary_vdef_cc.
  - now symmetry.
  - now apply compare_sort_sym'.
  - exact ws.
  - exact hjc.
  - exact (typing_sort_move ws ws' es wfΓ hB).
  - eapply type_Conv; [exact hb|exact hB'l|exact cB].
  - eapply conv_sort_move; [exact ws|exact ws'|exact es|exact wfΓ|].
    eapply conv_Sym. exact cB.
  - eapply conv_Conv; [|exact hB'l|exact cB]. eapply conv_Sym. exact cb.
Qed.

Lemma alpha_vdef_typ {Γ} {na na' : aname} {sB sB' b b' B B' t T} :
  eq_binder_annot na na' -> eq_sort Σ  sB sB' ->
  lift_typing typing Σ Γ
    (Judge (Some b) B (Some sB) (Some na.(binder_relevance))) ->
  lift_typing typing Σ Γ
    (Judge (Some b') B' (Some sB') (Some na'.(binder_relevance))) ->
  Σ ⨾ Γ ⊢ B ≡ B' : tSort sB ->
  Σ ⨾ Γ ⊢ b ≡ b' : B ->
  Σ ⨾ Γ ,, vdef na' sB' b' B' ⊢ t : T ->
  Σ ⨾ Γ ,, vdef na sB b B ⊢ t : T.
Proof using wfΣ gc gcc positivity_stable.
  intros eqna es hj hj' cB cb ht.
  destruct (alpha_vdef_cc eqna es hj hj' cB cb) as [hcc wf'].
  exact (context_conversion_typing hcc wf' ht).
Qed.

(** The sorting of the type a let's declaration records. *)
Lemma judge_type_sorting {Γ} {na : aname} {s b B} :
  lift_typing typing Σ Γ
    (Judge (Some b) B (Some s) (Some na.(binder_relevance))) ->
  Σ ⨾ Γ ⊢ B : tSort s.
Proof using Type.
  intros [_ (s0 & hB & [[e _]])]. cbn in e. subst s0. exact hB.
Qed.


(** ** The two blocks

    [conv_mfixpoint] compares the two bodies in the LEFT block's own context,
    while the right block's bodies arrive in the RIGHT one.  The two contexts
    are the [fix_context]s of the two blocks, and they are related declaration
    by declaration by the comparison of the declared types, each lifted past
    the definitions that precede it. *)

(** Two local copies.  The tree proves both in [PCUICNormalSound.v], which is
    downstream of this file, and each is a line of context bookkeeping. *)
Lemma alpha_wf_local_fix_context {Γ} {mfix : mfixpoint} :
  wf_local Σ Γ ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  wf_local Σ (Γ ,,, fix_context mfix).
Proof using Type.
  intros hwΓ h. destruct mfix as [|d ds]; [exact hwΓ|].
  depelim h. now eapply lift_typing_wf_local.
Qed.

Lemma alpha_app_context_fix_context_gen_cons Γ k d ds :
  Γ ,,, fix_context_gen k (d :: ds) =
  (Γ ,, vass d.(dname) d.(dsort) (lift0 k d.(dtype)))
    ,,, fix_context_gen (S k) ds.
Proof using Type.
  unfold app_context, fix_context_gen. cbn. now rw -app_assoc.
Qed.

(** One definition at a time, from the outermost in: [Θ] is the part of the
    block's context already built, and it is also the index the next declared
    type is lifted by. *)
Lemma alpha_fix_context_cc_gen Γ :
  forall mfix mfix' Θ Θ',
  conv_ctx Σ (Γ ,,, Θ) (Γ ,,, Θ') ->
  wf_local Σ (Γ ,,, Θ ,,, fix_context_gen #|Θ| mfix) ->
  All2 (fun d d' =>
    (Σ ⨾ Γ ⊢ d.(dtype) ≡ d'.(dtype) : tSort d.(dsort))
    × (Σ ⨾ Γ ⊢ d'.(dtype) : tSort d.(dsort))
    × eq_binder_annot d.(dname) d'.(dname)
    × eq_sort Σ  d.(dsort) d'.(dsort)) mfix mfix' ->
  conv_ctx Σ (Γ ,,, Θ ,,, fix_context_gen #|Θ| mfix)
              (Γ ,,, Θ' ,,, fix_context_gen #|Θ| mfix').
Proof using wfΣ gc gcc positivity_stable.
  induction mfix as [|d ds ih]; intros mfix' Θ Θ' hcc hwL hall.
  - depelim hall. exact hcc.
  - depelim hall. destruct p as (cty & hty' & ename & esort).
    rw alpha_app_context_fix_context_gen_cons in hwL.
    pose proof (hwdL := wf_local_app_l _ _ _ hwL).
    pose proof (hwΓΘ := (All_local_env_tip hwdL).1).
    pose proof (hwΓ := wf_local_app_l _ _ _ hwΓΘ).
    assert (hclΓ : is_closed_context Γ) by exact (wf_local_closed_context hwΓ).
    (* the two declared types are compared in the ambient context, so the
       comparison and the right type's sorting are lifted past [Θ] *)
    assert (cty' : convSpec0 typing Σ (Γ ,,, Θ)
      (lift0 #|Θ| d.(dtype)) (lift0 #|Θ| y.(dtype)) (tSort d.(dsort)))
      by exact (weakening_convSpec0_0 (Γ' := Θ) hwΓΘ hclΓ cty).
    assert (hty'' : Σ ;;; Γ ,,, Θ |- lift0 #|Θ| y.(dtype) : tSort d.(dsort))
      by exact (weakening Σ Γ Θ _ _ wfΣ hwΓΘ hty').
    rw !alpha_app_context_fix_context_gen_cons.
    refine (ih l' (Θ ,, vass d.(dname) d.(dsort) (lift0 #|Θ| d.(dtype)))
              (Θ' ,, vass y.(dname) y.(dsort) (lift0 #|Θ| y.(dtype)))
              _ hwL hall).
    constructor; [exact hcc|].
    (* Compare the declarations' sorts and types using [conv_ctx]. *)
    eapply all_decls_alpha_vass;
      [exact ename|exact esort|exact (cty', hty'')].
Qed.

Lemma alpha_fix_context_cc {Γ mfix mfix'} :
  wf_local Σ (Γ ,,, fix_context mfix) ->
  All2 (fun d d' =>
    (Σ ⨾ Γ ⊢ d.(dtype) ≡ d'.(dtype) : tSort d.(dsort))
    × (Σ ⨾ Γ ⊢ d'.(dtype) : tSort d.(dsort))
    × eq_binder_annot d.(dname) d'.(dname)
    × eq_sort Σ  d.(dsort) d'.(dsort)) mfix mfix' ->
  conv_ctx Σ (Γ ,,, fix_context mfix) (Γ ,,, fix_context mfix').
Proof using wfΣ gc gcc positivity_stable.
  intros hwL hall.
  pose proof (hwΓ := wf_local_app_l _ _ _ hwL).
  exact (alpha_fix_context_cc_gen Γ mfix mfix' [] []
           (conv_ctx_refl hwΓ) hwL hall).
Qed.

(** ** Sorts *)

Lemma alpha_Sort {Γ  s s' A B} :
  eq_sort Σ  s s' ->
  Σ ⨾ Γ ⊢ tSort s : A -> Σ ⨾ Γ ⊢ tSort s' : B ->
  Σ ⨾ Γ ⊢ tSort s ≡ tSort s' : A.
Proof using wfΣ gc gcc positivity_stable.
  intros es hl hr.
  eapply conv_retarget; [|exact hl].
  eapply conv_Sort.
  - exact (typing_wf_local hl).
  - exact (conv_boundary_Sort_wf hl).
  - exact (conv_boundary_Sort_wf hr).
  - exact es.
Qed.

(** ** Constants

    The two nodes name the same constant, so they read the same declaration,
    and each side's typing carries the consistency of the instance IT records:
    an instance comparison does not give declaredness of either side. *)

Lemma alpha_Const {Γ  c ui ui' A B} :
  cmp_universe_instance (eq_universe Σ ) ui ui' ->
  Σ ⨾ Γ ⊢ tConst c ui : A -> Σ ⨾ Γ ⊢ tConst c ui' : B ->
  Σ ⨾ Γ ⊢ tConst c ui ≡ tConst c ui' : A.
Proof using wfΣ gc gcc positivity_stable.
  intros eui hl hr.
  destruct (inversion_tConst hl) as (decl & wfΓ & hdecl & cons).
  destruct (inversion_tConst hr) as (decl' & _ & hdecl' & cons').
  assert (decl' = decl) as ->.
  { unshelve eapply declared_constant_to_gen in hdecl; tea.
    unshelve eapply declared_constant_to_gen in hdecl'; tea.
    exact (declared_constant_inj _ _ hdecl' hdecl). }
  eapply conv_retarget; [|exact hl].
  eapply conv_Const; eassumption.
Qed.

(** ** Products

    The domains are compared at the sort the LEFT node records, and the
    codomains in the context the LEFT binder builds; the right codomain is
    carried into that context by [alpha_vass_typ], keeping ITS own sort, which
    is all the induction hypothesis needs. *)

Lemma alpha_Prod {Γ  na na' sA sA' sB sB' A A' B B' T T'} :
  eq_binder_annot na na' ->
  eq_sort Σ  sA sA' -> eq_sort Σ  sB sB' ->
  alpha_ih A A' -> alpha_ih B B' ->
  Σ ⨾ Γ ⊢ tProd na sA sB A B : T ->
  Σ ⨾ Γ ⊢ tProd na' sA' sB' A' B' : T' ->
  Σ ⨾ Γ ⊢ tProd na sA sB A B ≡ tProd na' sA' sB' A' B' : T.
Proof using wfΣ gc gcc positivity_stable.
  intros eqna esA esB ihA ihB hl hr.
  destruct (inversion_tProd hl) as [hj hB].
  destruct (inversion_tProd hr) as [hj' hB'].
  pose proof (hA := conv_boundary_vass_typ hj).
  pose proof (hA' := conv_boundary_vass_typ hj').
  pose proof (cA := ihA Γ  (tSort sA) (tSort sA') hA hA').
  pose proof (cB := ihB (Γ ,, vass na sA A)  (tSort sB) (tSort sB') hB
    (alpha_vass_typ eqna esA hj hj' cA hB')).
  eapply conv_retarget; [|exact hl].
  eapply conv_Prod; try eassumption.
  - exact (typing_wf_sort wfΣ hA').
  - exact (typing_wf_sort wfΣ hB').
Qed.

(** ** Explicit lifts *)

Lemma alpha_Up {Γ  s s' t t' A A' T T'} :
  eq_sort Σ  s t -> eq_sort Σ  s' t' ->
  alpha_ih A A' ->
  Σ ⨾ Γ ⊢ tUp s s' A : T ->
  Σ ⨾ Γ ⊢ tUp t t' A' : T' ->
  Σ ⨾ Γ ⊢ tUp s s' A ≡ tUp t t' A' : T.
Proof using wfΣ gc gcc positivity_stable.
  intros es es' ihA hl hr.
  destruct (inversion_tUp hl) as (hA & ws' & l).
  destruct (inversion_tUp hr) as (hA' & wt' & l').
  eapply conv_retarget; [|exact hl].
  eapply conv_Up; try eassumption.
  - exact (typing_wf_sort wfΣ hA).
  - exact (typing_wf_sort wfΣ hA').
  - exact (ihA Γ  (tSort s) (tSort t) hA hA').
Qed.

(** A string literal is typed through its expansion. *)
Lemma inversion_tStr {Γ n p e X} :
  Σ ⨾ Γ ⊢ tStr n p e : X ->
  (Σ ⨾ Γ ⊢ e : PCUICEraseAnnotations.string_type n)
    × string_registered Σ.1 n × PCUICEraseAnnotations.string_shape n p e.
Proof using Type.
  intro h. clear wfΣ. remember (tStr n p e) as t eqn:ht. induction h; try discriminate; try exact (IHh1 ht).
  injection ht; intros; subst. repeat split; assumption.
Qed.

(** A typed string literal is convertible with its expansion at any of its
    types. *)
Lemma string_literal_conversion {Γ n p e T} :
  Σ ⨾ Γ ⊢ tStr n p e : T -> Σ ⨾ Γ ⊢ tStr n p e ≡ e : T.
Proof using wfΣ gc gcc positivity_stable.
  intro h. destruct (inversion_tStr h) as [he [hg hs]].
  eapply conv_retarget; [|exact h].
  eapply conv_str_view; [exact (type_Str _ _ _ _ _ he hg hs)|exact he].
Qed.

(** The predicate of the induction below; the arity lift case reads it on
    the domains of its annotation. *)
Definition alpha_pred (t : term) :=
  forall napp u,
    eq_term_upto_univ_napp empty_global_env (eq_universe Σ)
      (eq_sort Σ)  napp t u ->
    alpha_ih t u.

(** An arity lift records a family [f] of codes along an arity [T] and the
    target sort; the node carries no other annotation, and its type
    [arity_up T s'] is built from [T]. *)
Lemma inversion_tUpA {Γ T s' f X} :
  Σ ⨾ Γ ⊢ tUpA T s' f : X ->
  ∑ na sA sB A B s sT sU, (T = tProd na sA sB A B) × (Σ ⨾ Γ ⊢ f : T)
    × (Σ ⨾ Γ ⊢ T : tSort sT) × (arity_concl B = Some s) × wf_sort Σ s'
    × leq_sort (global_ext_constraints Σ) s s'
    × (Σ ⨾ Γ ⊢ arity_up T s' : tSort sU).
Proof using Type.
  intro h. clear wfΣ. remember (tUpA T s' f) as t eqn:e. induction h; try discriminate; try exact (IHh1 e).
  injection e; intros; subst. do 8 eexists. repeat split; eassumption.
Qed.

Lemma alpha_arity_up_sort {B B' s' t'} :
  eq_term_upto_univ_napp empty_global_env (eq_universe Σ)
    (eq_sort Σ) 0 B B' ->
  eq_sort Σ s' t' ->
  eq_sort Σ (arity_up_sort B s') (arity_up_sort B' t').
Proof using cf Σ.
  induction B in B' |- *; intros e es; depelim e; cbn;
    try exact (compare_sort_super' es).
  apply compare_sort_product'; [assumption|eauto].
Qed.

(** The raised arities of two compared arities are compared: the walk goes
    down the binders with [alpha_Prod], reading each domain's comparison off
    the induction hypotheses on the domains, and ends at two target sorts. *)
Lemma alpha_arity_up {T T' s' t'} :
  eq_term_upto_univ_napp empty_global_env (eq_universe Σ)
    (eq_sort Σ) 0 T T' ->
  PCUICInduction.arity_doms alpha_pred T ->
  eq_sort Σ s' t' ->
  alpha_ih (arity_up T s') (arity_up T' t').
Proof using wfΣ gc gcc positivity_stable.
  induction T in T' |- *; intros e hd es; depelim e; cbn [arity_up PCUICInduction.arity_doms] in *;
    try (intros ? ? ? hl hr; exact (alpha_Sort es hl hr)).
  destruct hd as [hA hB]. intros Γ X Y hl hr.
  eapply alpha_Prod;
    [eassumption|eassumption|apply alpha_arity_up_sort; eassumption
    |exact (hA _ _ ltac:(eassumption))|exact (IHT2 _ ltac:(eassumption) hB es)
    |exact hl|exact hr].
Qed.

Lemma alpha_UpA {Γ T T' s' t' f f' X X'} :
  eq_term_upto_univ_napp empty_global_env (eq_universe Σ)
    (eq_sort Σ) 0 T T' ->
  PCUICInduction.arity_doms alpha_pred T ->
  eq_sort Σ s' t' ->
  alpha_ih T T' -> alpha_ih f f' ->
  Σ ⨾ Γ ⊢ tUpA T s' f : X ->
  Σ ⨾ Γ ⊢ tUpA T' t' f' : X' ->
  Σ ⨾ Γ ⊢ tUpA T s' f ≡ tUpA T' t' f' : X.
Proof using wfΣ gc gcc positivity_stable.
  intros eT hd es ihT ihf hl hr.
  destruct (inversion_tUpA hl)
    as (na & sA & sB & A & B & s & sT & sU & -> & hf & hT & hc & ws & le & hU).
  destruct (inversion_tUpA hr)
    as (na' & sA' & sB' & A' & B' & s2 & sT' & sU' & -> & hf' & hT' & hc' & ws' & le' & hU').
  pose proof (dL := type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hf hT hc (PCUICTyping.typing_tUpA_relevant hl) ws le hU).
  pose proof (dR := type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hf' hT' hc' (PCUICTyping.typing_tUpA_relevant hr) ws' le' hU').
  pose proof (cU := alpha_arity_up eT hd es Γ _ _ hU hU').
  pose proof (dR' := type_Conv _ _ _ _ _ _ dR hU (conv_Sym typing Σ Γ _ _ _ cU)).
  eapply conv_retarget; [|exact hl].
  eapply conv_UpA;
    [exact dL|exact dR'|exact (ihT Γ _ _ hT hT')|exact es
    |exact (ihf Γ _ _ hf hf')].
Qed.

(** ** Abstractions *)

Lemma alpha_Lambda {Γ  na na' sA sA' sB sB' A A' B B' t t' T T'} :
  eq_binder_annot na na' ->
  eq_sort Σ  sA sA' -> eq_sort Σ  sB sB' ->
  alpha_ih A A' -> alpha_ih B B' -> alpha_ih t t' ->
  Σ ⨾ Γ ⊢ tLambda na sA sB A B t : T ->
  Σ ⨾ Γ ⊢ tLambda na' sA' sB' A' B' t' : T' ->
  Σ ⨾ Γ ⊢
    tLambda na sA sB A B t ≡ tLambda na' sA' sB' A' B' t' : T.
Proof using wfΣ gc gcc positivity_stable.
  intros eqna esA esB ihA ihB iht hl hr.
  destruct (inversion_tLambda hl) as (hj & hB & ht).
  destruct (inversion_tLambda hr) as (hj' & hB' & ht').
  pose proof (hA := conv_boundary_vass_typ hj).
  pose proof (hA' := conv_boundary_vass_typ hj').
  pose proof (cA := ihA Γ  (tSort sA) (tSort sA') hA hA').
  pose proof (cB := ihB (Γ ,, vass na sA A)  (tSort sB) (tSort sB') hB
    (alpha_vass_typ eqna esA hj hj' cA hB')).
  pose proof (ct := iht (Γ ,, vass na sA A)  B B' ht
    (alpha_vass_typ eqna esA hj hj' cA ht')).
  eapply conv_retarget; [|exact hl].
  eapply conv_Lambda; try eassumption.
  - exact (typing_wf_sort wfΣ hA').
  - exact (typing_wf_sort wfΣ hB').
Qed.

(** ** Applications

    The head is compared at the product the LEFT node stores, which is the type
    its own derivation gives it, and the right head at the product the RIGHT
    node stores: the induction hypothesis asks for nothing more. *)

Lemma alpha_App {Γ  na na' sA sA' sB sB' A A' B B' f f' a a' T T'} :
  eq_binder_annot na na' ->
  eq_sort Σ  sA sA' -> eq_sort Σ  sB sB' ->
  alpha_ih A A' -> alpha_ih B B' -> alpha_ih f f' -> alpha_ih a a' ->
  Σ ⨾ Γ ⊢ tApp na sA sB A B f a : T ->
  Σ ⨾ Γ ⊢ tApp na' sA' sB' A' B' f' a' : T' ->
  Σ ⨾ Γ ⊢
    tApp na sA sB A B f a ≡ tApp na' sA' sB' A' B' f' a' : T.
Proof using wfΣ gc gcc positivity_stable.
  intros eqna esA esB ihA ihB ihf iha hl hr.
  destruct (inversion_tApp hl) as (hj & hB & hf & ha).
  destruct (inversion_tApp hr) as (hj' & hB' & hf' & ha').
  pose proof (hA := conv_boundary_vass_typ hj).
  pose proof (hA' := conv_boundary_vass_typ hj').
  pose proof (cA := ihA Γ  (tSort sA) (tSort sA') hA hA').
  pose proof (cB := ihB (Γ ,, vass na sA A)  (tSort sB) (tSort sB') hB
    (alpha_vass_typ eqna esA hj hj' cA hB')).
  pose proof (cfun := ihf Γ  (tProd na sA sB A B) (tProd na' sA' sB' A' B')
                       hf hf').
  pose proof (carg := iha Γ  A A' ha ha').
  eapply conv_retarget; [|exact hl].
  eapply conv_App; try eassumption.
  - exact (typing_wf_sort wfΣ hA').
  - exact (typing_wf_sort wfΣ hB').
Qed.

(** ** Lets

    The declaration a let binds carries a body as well as a type, so the
    context move needs both their conversions; the two type annotations of the
    let's body are then compared in the LEFT declaration's context, each at the
    sort its own derivation gives it. *)

Lemma alpha_LetIn {Γ  na na' sB sB' b b' B B' t t' T T' U U'} :
  eq_binder_annot na na' -> eq_sort Σ  sB sB' ->
  alpha_ih b b' -> alpha_ih B B' -> alpha_ih t t' -> alpha_ih T T' ->
  Σ ⨾ Γ ⊢ tLetIn na sB b B t T : U ->
  Σ ⨾ Γ ⊢ tLetIn na' sB' b' B' t' T' : U' ->
  Σ ⨾ Γ ⊢
    tLetIn na sB b B t T ≡ tLetIn na' sB' b' B' t' T' : U.
Proof using wfΣ gc gcc positivity_stable.
  intros eqna es ihb ihB iht ihT hl hr.
  destruct (inversion_tLetIn hl) as (sT & hj & hT & ht).
  destruct (inversion_tLetIn hr) as (sT' & hj' & hT' & ht').
  pose proof (hb := unlift_TermTyp hj).
  pose proof (hb' := unlift_TermTyp hj').
  pose proof (hB := judge_type_sorting hj).
  pose proof (hB' := judge_type_sorting hj').
  pose proof (cB := ihB Γ  (tSort sB) (tSort sB') hB hB').
  pose proof (cb := ihb Γ  B B' hb hb').
  pose proof (cT := ihT (Γ ,, vdef na sB b B)  (tSort sT) (tSort sT') hT
    (alpha_vdef_typ eqna es hj hj' cB cb hT')).
  pose proof (ct := iht (Γ ,, vdef na sB b B)  T T' ht
    (alpha_vdef_typ eqna es hj hj' cB cb ht')).
  eapply conv_retarget; [|exact hl].
  eapply conv_LetIn; try eassumption.
  exact (typing_wf_sort wfΣ hB').
Qed.


(** The comparison of two blocks, definition by definition.  The declared types
    are compared at the sort the LEFT definition records, and the bodies in the
    LEFT block's own context, which is where the right bodies are carried. *)
Lemma alpha_mfixpoint {Γ mfix mfix'} :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
  All2 (fun d d' =>
    alpha_ih d.(dtype) d'.(dtype) × alpha_ih d.(dbody) d'.(dbody)
    × d.(rarg) = d'.(rarg) × eq_binder_annot d.(dname) d'.(dname)
    × eq_sort Σ  d.(dsort) d'.(dsort)) mfix mfix' ->
  conv_mfixpoint (fun Δ t u A => Σ ⨾ Δ ⊢ t ≡ u : A)
    (eq_sort Σ ) Γ mfix mfix'.
Proof using wfΣ gc gcc positivity_stable.
  intros wfΓ hty1 hbod1 hty2 hbod2 hall.
  (* the declared types, compared at the sort the left definition records *)
  pose proof (hmix := All2_All_mix_right hty2 (All2_All_mix_left hty1 hall)).
  assert (htypes : All2 (fun d d' =>
      (convSpec0 typing Σ Γ  d.(dtype) d'.(dtype) (tSort d.(dsort)))
      × (Σ ;;; Γ |- d'.(dtype) : tSort d.(dsort))
      × eq_binder_annot d.(dname) d'.(dname)
      × eq_sort Σ  d.(dsort) d'.(dsort)) mfix mfix').
  { eapply All2_impl; [exact hmix|].
    intros d d' ((jty & ihty & _ & _ & ename & esort) & jty').
    destruct jty as [_ (s0 & hdty & [[e _]])]. cbn in hdty, e. subst s0.
    destruct jty' as [_ (s1 & hdty' & [[e' _]])]. cbn in hdty', e'. subst s1.
    pose proof (c := ihty Γ  (tSort d.(dsort)) (tSort d'.(dsort)) hdty hdty').
    exact (c, (snd (conv_typing wfΣ Γ  _ _ _ c), (ename, esort))). }
  (* the two blocks' own contexts, related by those comparisons *)
  pose proof (hwfix := alpha_wf_local_fix_context wfΓ hbod1).
  pose proof (hcc := alpha_fix_context_cc hwfix htypes).
  (* the bodies, in the left block's context *)
  pose proof (hmixb := All2_All_mix_right hbod2 (All2_All_mix_left hbod1 hall)).
  eapply All2_impl; [exact (All2_prod _ _ _ _ hmixb htypes)|].
  intros d d' (((jbod & (_ & ihbod & hrarg & ename & esort)) & jbod') & ctypes).
  pose proof (hbody := unlift_TermTyp jbod).
  pose proof (hbody' := unlift_TermTyp jbod').
  refine (fst ctypes, (_, (box hrarg, (box ename, box esort)))).
  exact (ihbod (Γ ,,, fix_context mfix)  _ _ hbody
           (context_conversion_typing hcc hwfix hbody')).
Qed.

(** ** Fixed and cofixed points

    Both congruences mirror their typing rule on BOTH blocks, so every premise
    but the comparison is read off one side's own typing: the guard condition
    and [wf_fixpoint] are not transportable along conversion, which is why the
    rules ask for them twice. *)

Lemma alpha_Fix {Γ  mfix mfix' idx T T'} :
  All2 (fun d d' =>
    alpha_ih d.(dtype) d'.(dtype) × alpha_ih d.(dbody) d'.(dbody)
    × d.(rarg) = d'.(rarg) × eq_binder_annot d.(dname) d'.(dname)
    × eq_sort Σ  d.(dsort) d'.(dsort)) mfix mfix' ->
  Σ ⨾ Γ ⊢ tFix mfix idx : T -> Σ ⨾ Γ ⊢ tFix mfix' idx : T' ->
  Σ ⨾ Γ ⊢ tFix mfix idx ≡ tFix mfix' idx : T.
Proof using wfΣ gc gcc positivity_stable.
  intros hall hl hr.
  destruct (inversion_tFix hl) as (decl & wfΓ & g1 & hnth & hty1 & hbod1 & hwf1 & hob1).
  destruct (inversion_tFix hr) as (decl' & _ & g2 & _ & hty2 & hbod2 & hwf2 & hob2).
  eapply conv_retarget; [|exact hl].
  eapply conv_Fix; try eassumption.
  exact (alpha_mfixpoint wfΓ hty1 hbod1 hty2 hbod2 hall).
Qed.

Lemma alpha_CoFix {Γ  mfix mfix' idx T T'} :
  All2 (fun d d' =>
    alpha_ih d.(dtype) d'.(dtype) × alpha_ih d.(dbody) d'.(dbody)
    × d.(rarg) = d'.(rarg) × eq_binder_annot d.(dname) d'.(dname)
    × eq_sort Σ  d.(dsort) d'.(dsort)) mfix mfix' ->
  Σ ⨾ Γ ⊢ tCoFix mfix idx : T -> Σ ⨾ Γ ⊢ tCoFix mfix' idx : T' ->
  Σ ⨾ Γ ⊢ tCoFix mfix idx ≡ tCoFix mfix' idx : T.
Proof using wfΣ gc gcc positivity_stable.
  intros hall hl hr.
  destruct (inversion_tCoFix hl) as (decl & wfΓ & g1 & hnth & hty1 & hbod1 & hwf1).
  destruct (inversion_tCoFix hr) as (decl' & _ & g2 & _ & hty2 & hbod2 & hwf2).
  eapply conv_retarget; [|exact hl].
  eapply conv_CoFix; try eassumption.
  exact (alpha_mfixpoint wfΓ hty1 hbod1 hty2 hbod2 hall).
Qed.


(** ** Primitive values

    The two nodes carry the same tag; the array components are compared at the
    types the left node's typing hypotheses give, so the induction hypotheses
    only need the right node's typing of each component. *)
Lemma alpha_Prim {Γ  p p' T T'} :
  onPrims (fun t t' => alpha_ih t t') (eq_universe Σ ) p p' ->
  Σ ⨾ Γ ⊢ tPrim p : T -> Σ ⨾ Γ ⊢ tPrim p' : T' ->
  Σ ⨾ Γ ⊢ tPrim p ≡ tPrim p' : T.
Proof using wfΣ gc gcc positivity_stable.
  intros hp hl hr.
  destruct (inversion_tPrim hl) as (prim_ty & cdecl & wfΓ & hprim & hdecl & hinv & hyps).
  destruct (inversion_tPrim hr) as (prim_ty' & cdecl' & _ & hprim' & hdecl' & hinv' & hyps').
  eapply conv_retarget; [|exact hl].
  eapply conv_Prim; try eassumption.
  destruct hp as [i|f|st|a a' hu ihdef ihty ihvals].
  1-3: constructor.
  depelim hyps. depelim hyps'.
  constructor.
  - exact hu.
  - exact (ihty _ _ _ hty hty0).
  - exact (ihdef _ _ _ hdef hdef0).
  - clear -ihvals hvalue hvalue0.
    induction ihvals as [|x y xs ys ih _ IH]; [constructor|].
    depelim hvalue. depelim hvalue0. constructor.
    + exact (ih _ _ _ t t0).
    + exact (IH hvalue hvalue0).
Qed.


(** ** The saturated nodes

    An inductive type and a constructor carry their arguments, and the two
    lists are compared along the telescope the declaration gives, at the LEFT
    node's instance: that is the very walk [type_Ind] and [type_Construct]
    make, so the left walk drives the comparison and the right one is only
    asked for the well typedness of each of its arguments. *)

(** The empty global environment supplies no variance information, so
    instance comparison reduces to pointwise universe comparison. *)
Lemma alpha_global_instance {cmp_universe  gr napp u u'} :
  cmp_global_instance empty_global_env cmp_universe  gr napp u u' ->
  cmp_universe_instance (cmp_universe ) u u'.
Proof using Type.
  unfold cmp_global_instance_gen.
  rw (global_variance_empty gr napp empty_global_env eq_refl). exact (fun h => h).
Qed.

Lemma ctx_inst_args_typed {Γ args Δ} :
  ctx_inst (typing Σ) Γ args Δ ->
  All (fun a => ∑ A, Σ ⨾ Γ ⊢ a : A) args.
Proof using Type.
  induction 1 as [|na s t i inst Δ0 hi hc ih|na s b t inst Δ0 hc ih];
    [constructor|constructor; [exists t; exact hi|exact ih]|exact ih].
Qed.

Lemma alpha_ctx_inst {Γ args args' Δ} :
  ctx_inst (typing Σ) Γ args Δ ->
  All (fun a => ∑ A, Σ ⨾ Γ ⊢ a : A) args' ->
  All2 alpha_ih args args' ->
  conv_ctx_inst (fun Δ0 t u A => Σ ⨾ Δ0 ⊢ t ≡ u : A)
    Γ args args' Δ.
Proof using Type.
  intro h. revert args'.
  induction h as [|na s t i inst Δ0 hi hc ih|na s b t inst Δ0 hc ih];
    intros args' hall2 hih.
  - depelim hih. constructor.
  - depelim hih. depelim hall2. destruct s0 as (A & hy).
    eapply conv_ctx_inst_ass;
      [exact (a Γ  t A hi hy)|exact (ih _ hall2 hih)].
  - eapply conv_ctx_inst_def. exact (ih _ hall2 hih).
Qed.

Lemma alpha_Ind {Γ  i u u' args args' T T'} :
  cmp_global_instance empty_global_env (eq_universe Σ)
    (IndRef i) #|args| u u' ->
  All2 alpha_ih args args' ->
  Σ ⨾ Γ ⊢ tInd i u args : T -> Σ ⨾ Γ ⊢ tInd i u' args' : T' ->
  Σ ⨾ Γ ⊢ tInd i u args ≡ tInd i u' args' : T.
Proof using wfΣ gc gcc positivity_stable.
  intros eui hih hl hr.
  destruct (inversion_tInd hl) as (md & id & wfΓ & hdecl & cons & hci).
  destruct (inversion_tInd hr) as (md' & id' & _ & hdecl' & cons' & hci').
  assert (e : md' = md × id' = id).
  { unshelve eapply declared_inductive_to_gen in hdecl; tea.
    unshelve eapply declared_inductive_to_gen in hdecl'; tea.
    destruct (declared_inductive_inj hdecl' hdecl) as [-> ->]. now split. }
  destruct e as [-> ->].
  eapply conv_retarget; [|exact hl].
  eapply conv_Ind;
    [exact wfΓ|exact hdecl|exact cons|exact cons'
    |exact (alpha_global_instance eui)
    |exact (alpha_ctx_inst hci (ctx_inst_args_typed hci') hih)].
Qed.

Lemma alpha_Construct {Γ  i k u u' args args' T T'} :
  cmp_global_instance empty_global_env (eq_universe Σ)
    (ConstructRef i k) #|args| u u' ->
  All2 alpha_ih args args' ->
  Σ ⨾ Γ ⊢ tConstruct i k u args : T ->
  Σ ⨾ Γ ⊢ tConstruct i k u' args' : T' ->
  Σ ⨾ Γ ⊢ tConstruct i k u args ≡ tConstruct i k u' args' : T.
Proof using wfΣ gc gcc positivity_stable.
  intros eui hih hl hr.
  destruct (inversion_tConstruct hl) as (md & id & cd & wfΓ & hdecl & cons & hci).
  destruct (inversion_tConstruct hr) as (md' & id' & cd' & _ & hdecl' & cons' & hci').
  assert (e : md' = md × id' = id × cd' = cd).
  { unshelve eapply declared_constructor_to_gen in hdecl; tea.
    unshelve eapply declared_constructor_to_gen in hdecl'; tea.
    destruct (declared_constructor_inj hdecl' hdecl) as [-> [-> ->]].
    now repeat split. }
  destruct e as [-> [-> ->]].
  eapply conv_retarget; [|exact hl].
  eapply conv_Construct;
    [exact wfΓ|exact hdecl|exact cons|exact cons'
    |exact (alpha_global_instance eui)
    |exact (alpha_ctx_inst hci (ctx_inst_args_typed hci') hih)].
Qed.


(** ** Projections

    The node records the scrutinee's instance, its parameters and the sort of
    the instantiated field type, and [conv_Proj] compares all three: the two
    instances since 2026-09-30, the parameters along the inductive's declared
    ones at the LEFT instance, and the sorts.  Each side's typing carries the
    consistency of the instance IT records, which is why [type_Proj] asks for
    it. *)

Lemma alpha_Proj {Γ  pr u u' pars pars' s s' c c' T T'} :
  All2 alpha_ih pars pars' -> alpha_ih c c' ->
  cmp_universe_instance (eq_universe Σ ) u u' ->
  eq_sort Σ  s s' ->
  Σ ⨾ Γ ⊢ tProj pr u pars s c : T ->
  Σ ⨾ Γ ⊢ tProj pr u' pars' s' c' : T' ->
  Σ ⨾ Γ ⊢
    tProj pr u pars s c ≡ tProj pr u' pars' s' c' : T.
Proof using wfΣ gc gcc positivity_stable.
  intros ihpars ihc eui es hl hr.
  destruct (inversion_tProj hl)
    as (md & id & cd & pd & hd & cu & hc & hlen & hi & hfield & hsort).
  destruct (inversion_tProj hr)
    as (md' & id' & cd' & pd' & hd' & cu' & hc' & hlen' & hi' & hfield' & hsort').
  assert (e : md' = md × id' = id × cd' = cd × pd' = pd).
  { unshelve eapply declared_projection_to_gen in hd; tea.
    unshelve eapply declared_projection_to_gen in hd'; tea.
    destruct (declared_projection_inj hd' hd) as [-> [-> [-> ->]]].
    now repeat split. }
  destruct e as [-> [-> [-> ->]]].
  eapply conv_retarget; [|exact hl].
  eapply conv_Proj.
  - exact hd.
  - exact es.
  - exact (typing_wf_sort wfΣ hfield').
  - exact eui.
  - exact cu.
  - exact cu'.
  - exact hlen.
  - exact hfield.
  - exact (alpha_ctx_inst hi (ctx_inst_args_typed hi') ihpars).
  - exact (ihc Γ  _ _ hc hc').
  - exact hsort.
Qed.

(** ** What the induction hands to a node

    [eq_term] compares an application's head at [S napp], so the predicate
    quantifies the count.  Nothing here reads it: variance is looked up in the
    EMPTY environment, where it is [AllEqual] whatever the count. *)

(** ** The one case proved elsewhere

    It is stated as the other cases are proved, with the induction hypotheses
    for the node's subterms explicit, so that discharging it is proving a lemma
    of that exact shape and consumers lose the hypothesis. *)

(** A match.  What it needs beyond the comparisons below is the RIGHT node
    retyped at the LEFT node's result type, which [conv_Case] carries as a
    premise: the two result types are the same motive applied to two compared
    spines, and relating them asks for the two predicate CONTEXTS to be
    related by conversion.  That relation is built in
    [Conversion/PCUICAlphaCase.v], from the substitution congruence and the
    universe instance congruence, and this statement is discharged there. *)
Definition AlphaCaseStatement :=
  forall Γ  ci p p' c c' brs brs' T T',
    tCasePredProp alpha_pred alpha_pred p -> alpha_pred c ->
    tCaseBrsProp alpha_pred brs ->
    eq_predicate (fun x y => eq_term empty_global_env Σ x y)
      (eq_universe Σ ) (eq_sort Σ ) p p' ->
    eq_term empty_global_env Σ c c' ->
    eq_branches (fun x y => eq_term empty_global_env Σ x y) brs brs' ->
    Σ ;;; Γ |- tCase ci p c brs : T ->
    Σ ;;; Γ |- tCase ci p' c' brs' : T' ->
    convSpec0 typing Σ Γ  (tCase ci p c brs) (tCase ci p' c' brs') T.

(** Zipping the induction hypotheses of a list with its comparison. *)
Lemma alpha_All2_ih {args args'} :
  All alpha_pred args ->
  All2 (eq_term empty_global_env Σ) args args' ->
  All2 alpha_ih args args'.
Proof using Type.
  intros hp hq. eapply All2_impl; [exact (All2_All_mix_left hp hq)|].
  intros x y (h1 & h2). exact (h1 0 y h2).
Qed.

Lemma alpha_All2_mfix {mfix mfix'} :
  tFixProp alpha_pred alpha_pred mfix ->
  eq_mfixpoint (eq_term empty_global_env Σ) (eq_sort Σ ) mfix mfix' ->
  All2 (fun d d' =>
    alpha_ih d.(dtype) d'.(dtype) × alpha_ih d.(dbody) d'.(dbody)
    × d.(rarg) = d'.(rarg) × eq_binder_annot d.(dname) d'.(dname)
    × eq_sort Σ  d.(dsort) d'.(dsort)) mfix mfix'.
Proof using Type.
  intros hp hq. eapply All2_impl; [exact (All2_All_mix_left hp hq)|].
  intros d d' ((ihty & ihbod) & (ety & ebod & [erarg] & [ename] & [esort])).
  exact (ihty 0 _ ety, (ihbod 0 _ ebod, (erarg, (ename, esort)))).
Qed.

(** ** The induction *)

Theorem alpha_admissible_pred (hCase : AlphaCaseStatement) :
  forall t, alpha_pred t.
Proof using All.
  intro t. induction t using PCUICInduction.term_forall_list_ind;
    intros napp v he Γ  A B hl hr.
  - depelim he. exact (conv_spec_refl _ _ _  _ _ hl).
  - exact (False_rect _ (typing_tVar_absurd hl)).
  - exact (False_rect _ (typing_tEvar_absurd hl)).
  - depelim he. eapply alpha_Sort; eassumption.
  - depelim he.
    eapply alpha_Prod; [eassumption|eassumption|eassumption| | |exact hl|exact hr].
    + exact (IHt1 _ _ ltac:(eassumption)).
    + exact (IHt2 _ _ ltac:(eassumption)).
  - depelim he.
    eapply alpha_Lambda;
      [eassumption|eassumption|eassumption| | | |exact hl|exact hr].
    + exact (IHt1 _ _ ltac:(eassumption)).
    + exact (IHt2 _ _ ltac:(eassumption)).
    + exact (IHt3 _ _ ltac:(eassumption)).
  - depelim he.
    eapply alpha_LetIn; [eassumption|eassumption| | | | |exact hl|exact hr].
    + exact (IHt1 _ _ ltac:(eassumption)).
    + exact (IHt2 _ _ ltac:(eassumption)).
    + exact (IHt3 _ _ ltac:(eassumption)).
    + exact (IHt4 _ _ ltac:(eassumption)).
  - depelim he.
    eapply alpha_App;
      [eassumption|eassumption|eassumption| | | | |exact hl|exact hr].
    + exact (IHt1 _ _ ltac:(eassumption)).
    + exact (IHt2 _ _ ltac:(eassumption)).
    + exact (IHt3 _ _ ltac:(eassumption)).
    + exact (IHt4 _ _ ltac:(eassumption)).
  - depelim he. exact (alpha_Const ltac:(eassumption) hl hr).
  - depelim he.
    exact (alpha_Ind ltac:(eassumption) (alpha_All2_ih X ltac:(eassumption)) hl hr).
  - depelim he.
    exact (alpha_Construct ltac:(eassumption)
             (alpha_All2_ih X ltac:(eassumption)) hl hr).
  - depelim he. destruct X as (ihpars & ihindices & ihpctx & ihret).
    eapply hCase;
      [| |exact X0|eassumption|eassumption|eassumption|exact hl|exact hr].
    + exact (ihpars, (ihindices, (ihpctx, ihret))).
    + exact IHt.
  - depelim he.
    eapply alpha_Proj;
      [exact (alpha_All2_ih X ltac:(eassumption))
      |exact (IHt _ _ ltac:(eassumption))
      |eassumption|eassumption|exact hl|exact hr].
  - depelim he. exact (alpha_Fix (alpha_All2_mfix X ltac:(eassumption)) hl hr).
  - depelim he. exact (alpha_CoFix (alpha_All2_mfix X ltac:(eassumption)) hl hr).
  - depelim he. eapply alpha_Prim; [|exact hl|exact hr].
    match goal with o : onPrims _ _ p _ |- _ => destruct o as [i|f|st|a a' hu edef ety evals] end.
    1-3: constructor.
    destruct X as (ihty & ihdef & ihvals).
    constructor.
    + exact hu.
    + exact (ihdef 0 _ edef).
    + exact (ihty 0 _ ety).
    + eapply All2_impl; [exact (All2_All_mix_left ihvals evals)|].
      intros x y [ih e]. exact (ih 0 _ e).
  - depelim he. eapply alpha_Up; [eassumption|eassumption|exact (IHt _ _ ltac:(eassumption))|exact hl|exact hr].
  - depelim he.
    eapply alpha_UpA; [eassumption|eassumption|eassumption| | |exact hl|exact hr].
    + exact (IHt1 _ _ ltac:(eassumption)).
    + exact (IHt2 _ _ ltac:(eassumption)).
  - depelim he. apply conv_Refl; exact hl.
  (* string literals: both sides convert to their expansions *)
  - depelim he.
    destruct (inversion_tStr hl) as [hl1 [hg hs]].
    destruct (inversion_tStr hr) as [hr1 [hg' hs']].
    eapply conv_retarget; [|exact hl].
    have hcl := wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local hl1).
    eapply conv_Trans; [exact hcl|eapply conv_str_view; [exact (type_Str _ _ _ _ _ hl1 hg hs)|exact hl1]|].
    eapply conv_Trans; [exact hcl|exact (IHt _ _ ltac:(eassumption) _ _ _ hl1 hr1)|].
    eapply conv_Sym. eapply conv_str_view; [exact (type_Str _ _ _ _ _ hr1 hg' hs')|exact hr1].
Qed.

(** The two endpoints at ONE type, which is the shape the deleted rule had.
    Every use the tree made of that rule is now either this corollary or, more
    often, the node congruence or the universe instance congruence that the use
    actually wanted. *)
Corollary alpha_convSpec0 (hCase : AlphaCaseStatement) {Γ  t u A} :
  Σ ⨾ Γ ⊢ t : A -> Σ ⨾ Γ ⊢ u : A ->
  eq_term empty_global_env Σ t u ->
  Σ ⨾ Γ ⊢ t ≡ u : A.
Proof using All.
  intros hl hr he.
  exact (alpha_admissible_pred hCase t 0 u he Γ  A A hl hr).
Qed.

End AlphaAdmissible.

End AbstractPositivity.

Set Default Goal Selector "!".
