(* Distributed under the terms of the MIT license. *)
(** * The match case of the alpha theorem

    [PCUICAlphaAdmissible.v] proves that two alpha equal well typed terms are
    convertible in fifteen of the sixteen cases and leaves the match as
    [AlphaCaseStatement].  This file discharges it.

    What the case needs beyond the comparisons of the node's components is the
    two PREDICATE CONTEXTS related by conversion, and the same for each pair of
    branch contexts.  Those contexts are one declared context instantiated
    twice, at two parameter lists and at two universe instances, so the
    relation splits into a SUBSTITUTION congruence, which
    [PCUICSubstCongr.conv_ctx_rel_subst] already is, and the UNIVERSE INSTANCE
    congruence, which [Typing/PCUICUnivInstanceCongr.v] proves by induction on
    typing; see the note in [TO_REVIEW.md]. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality
  PCUICCumulativitySpec PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp
  PCUICCases PCUICLiftSubst PCUICUnivSubst PCUICInduction
  PCUICConversionBoundary PCUICContextConversionTyp PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain
  PCUICInstTyp PCUICWeakeningTyp PCUICCtxInst PCUICRenameTyp
  PCUICAnnotatedBeta PCUICSubstCongr PCUICSubstitution
  PCUICContextSubst PCUICSubslet PCUICCaseInstantiation
  PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv
  PCUICNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICUnivInstanceCongr.
From Stdlib Require Import ssreflect ssrbool.

Section AbstractPositivity.
#[local] Remove Hints pcuic_positivity_criterion : typeclass_instances.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.


Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

Section AlphaCase.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** ** Three ways two contexts can be related without any conversion work

    The declared context is instantiated twice, and the two results differ in
    three ways that no comparison of the node's components accounts for: the
    binder NAMES, which the predicate caches from its own [pcontext]; the
    recorded SORTS, which a universe substitution moves; and nothing else.
    Each of the three is a context relation on its own. *)

(** [conv_ctx_rel] keeps a declaration's sort FIXED, so it is the relation
    between two contexts that record the same sorts; reading it as a context
    conversion is [PCUICSubstCongr.conv_ctx_rel_to_cumul_ctx], which is stated
    at [Cumul] although its proof changes the problem by two appeals to
    symmetry. *)
Lemma ctx_rel_to_ctx_pb {pb Γ Ξ0 Ξ1} :
  wf_local Σ Γ -> conv_ctx_rel (Σ := Σ) Γ Ξ0 Ξ1 ->
  cumul_ctx_pb pb Σ (Γ ,,, Ξ0) (Γ ,,, Ξ1).
Proof using Type.
  intros wfΓ h. induction h as [|d0 d1 Ξ0 Ξ1 h ih hd];
    [exact (cumul_ctx_pb_refl wfΓ)|].
  constructor; [exact ih|]. depelim hd.
  - eapply all_decls_alpha_vass;
      [exact eqna|subst; apply compare_sort_refl|].
    destruct eqt as [[c hl] hr]. split; [|exact hr].
    eapply cumul_Sym. eapply cumul_Sym. exact c.
  - eapply all_decls_alpha_vdef;
      [exact eqna|subst; apply compare_sort_refl| |].
    + destruct eqb as [[c hl] hr]. split; [exact c|exact hr].
    + destruct eqt as [[c hl] hr]. split; [|exact hr].
      eapply cumul_Sym. eapply cumul_Sym. exact c.
Qed.

(** Two contexts whose declarations record the same types, the same bodies and
    COMPARABLE sorts, under names that agree on their relevance.  Nothing is
    converted: each comparison is reflexivity at the left declaration's sort,
    which the left context's own well formedness types the declaration at. *)
Definition ctx_data_cmp (Δ Δ' : context) : Type :=
  All2 (fun d d' => eq_binder_annot d.(decl_name) d'.(decl_name)
    × compare_sort Σ Conv d.(decl_sort) d'.(decl_sort)
    × d.(decl_body) = d'.(decl_body) × d.(decl_type) = d'.(decl_type)) Δ Δ'.

Lemma ctx_data_cmp_refl {Δ} : ctx_data_cmp Δ Δ.
Proof using Type.
  induction Δ as [|d Δ ih]; constructor; [|exact ih].
  repeat split; reflexivity.
Qed.

Lemma ctx_data_cmp_app {Δ Δ' Ξ Ξ'} :
  ctx_data_cmp Ξ Ξ' -> ctx_data_cmp Δ Δ' ->
  ctx_data_cmp (Δ ,,, Ξ) (Δ' ,,, Ξ').
Proof using Type. intros h h'. now apply All2_app. Qed.

Lemma ctx_data_cmp_cc {pb Δ Δ'} :
  ctx_data_cmp Δ Δ' -> wf_local Σ Δ -> cumul_ctx_pb pb Σ Δ Δ'.
Proof using Type.
  intro h. induction h as [|d d' Δ Δ' hd h ih]; intro hw; [constructor|].
  apply All_local_env_tip in hw as [hwΔ hjd].
  destruct hd as (ename & esort & ebody & etype).
  constructor; [exact (ih hwΔ)|].
  destruct d as [na [b|] T sd]; destruct d' as [na' [b'|] T' sd'];
    cbn in ename, esort, ebody, etype |- *; try discriminate ebody.
  - injection ebody as <-. subst T'.
    destruct hjd as [hb (s & hT & e & _)]. cbn in hb, hT, e. subst s.
    eapply all_decls_alpha_vdef; [exact ename|exact esort| |].
    + split; [exact (cumul_spec_refl _ _ _ _ _ _ hb)|exact hb].
    + split; [exact (cumul_spec_refl _ _ _ _ _ _ hT)|exact hT].
  - subst T'.
    destruct hjd as [_ (s & hT & e & _)]. cbn in hT, e. subst s.
    eapply all_decls_alpha_vass; [exact ename|exact esort|].
    split; [exact (cumul_spec_refl _ _ _ _ _ _ hT)|exact hT].
Qed.

(** Names alone, which is the shape the predicate's cached context arrives in:
    [eq_decl_upto_names] keeps the type, the body and the sort. *)
Lemma eq_context_upto_names_data_cmp {Δ Δ'} :
  eq_context_upto_names Δ Δ' -> ctx_data_cmp Δ Δ'.
Proof using Type.
  intro h. eapply All2_impl; [exact h|].
  intros d d' hd. depelim hd; cbn; repeat split;
    try reflexivity; try assumption; apply compare_sort_refl.
Qed.

(** Sorts alone, which is the shape [subst_instance_at] produces: it records
    the LEFT instance's sorts beside the RIGHT instance's types, so moving
    from it to the right instance is exactly this relation. *)
Lemma ctx_data_cmp_at {u v} (X : context) :
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  ctx_data_cmp (subst_instance_at u v X) (subst_instance v X).
Proof using Type.
  intro hi. induction X as [|d X ih]; [constructor|].
  constructor; [|exact ih].
  destruct d as [na [b|] T sd]; cbn; repeat split;
    try reflexivity; exact (compare_sort_instances_agree sd hi).
Qed.

Lemma ctx_sorts_eq_app {Δ Δ' Ξ Ξ'} :
  ctx_sorts_eq Ξ Ξ' -> ctx_sorts_eq Δ Δ' ->
  ctx_sorts_eq (Δ ,,, Ξ) (Δ' ,,, Ξ').
Proof using Type. intros h h'. now apply All2_app. Qed.

Lemma ctx_sorts_eq_at_rev {u v} (X : context) :
  ctx_sorts_eq (subst_instance v X) (subst_instance_at u v X).
Proof using Type.
  induction X as [|d X ih]; [constructor|].
  constructor; [|exact ih].
  destruct d as [na [b|] T sd]; cbn; repeat split; reflexivity.
Qed.

(** ** The universe instance congruence, at context level

    Two instantiations of one DECLARED context, the right one's sorts
    re-annotated at the LEFT instance: a declaration comparison is indexed by
    ONE sort, which both declarations must record, so the two instantiations
    are comparable only after that re-annotation, and moving from there to the
    right instance is [ctx_data_cmp_at].

    Each declaration's comparison is [PCUICUnivInstanceCongr.instance_conv_decl_ctx],
    the universe instance congruence read in the declared context.  That
    congruence is proved by induction on typing, one case per typing rule, so
    nothing here appeals to a rule of [cumulSpec0] that the declaration's own
    judgement does not already supply.

    The context comes with an outer block [Δ0] that the declaration is well
    formed over: a declared index block or a declared argument block is well
    formed over the parameters, never on its own. *)
Lemma alpha_inst_ctx_rel {Γ Δ0 c decl u v} (Θ : context) :
  lookup_env Σ.1 c = Some decl ->
  wf_local (Σ.1, universes_decl_of_decl decl) (Δ0 ,,, Θ) ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) v ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  wf_local Σ Γ ->
  conv_ctx_rel (Σ := Σ) (Γ ,,, Δ0@[u]) (Θ@[u]) (subst_instance_at u v Θ).
Proof using wfΣ gc gcc positivity_stable.
  intros look hw cu cv hcmp wfΓ.
  induction Θ as [|d Θ ih]; [constructor|].
  destruct (All_local_env_tip hw) as [hwΘ hjd].
  pose proof (ihh := ih hwΘ).
  rw subst_instance_context_cons. cbn. constructor; [exact ihh|].
  destruct d as [na [b|] ty sd]; cbn in hjd |- *.
  - (* a definition: its body is at the declaration's own type *)
    destruct hjd as [hb (s0 & hty & es & _)]. cbn in hb, hty, es. subst s0.
    pose proof (hTu := conv_boundary_decl_typing look hty cu wfΓ).
    pose proof (hTv := decl_type_at_left look hty cu cv hcmp wfΓ).
    pose proof (cT := instance_conv_decl_ctx look hty cu cv hcmp wfΓ).
    pose proof (hbu := conv_boundary_decl_typing look hb cu wfΓ).
    pose proof (hbv := decl_term_at_left look hb hty cu cv hcmp wfΓ).
    pose proof (cb := instance_conv_decl_ctx look hb cu cv hcmp wfΓ).
    cbn in hTu, hTv, cT, hbu, hbv, cb.
    rw subst_instance_app_ctx app_context_assoc in hTu, hTv, cT, hbu, hbv, cb.
    eapply all_decls_alpha_vdef;
      [reflexivity|reflexivity|exact ((cb, hbu), hbv)|exact ((cT, hTu), hTv)].
  - destruct hjd as [_ (s0 & hty & es & _)]. cbn in hty, es. subst s0.
    pose proof (hTu := conv_boundary_decl_typing look hty cu wfΓ).
    pose proof (hTv := decl_type_at_left look hty cu cv hcmp wfΓ).
    pose proof (cT := instance_conv_decl_ctx look hty cu cv hcmp wfΓ).
    cbn in hTu, hTv, cT.
    rw subst_instance_app_ctx app_context_assoc in hTu, hTv, cT.
    eapply all_decls_alpha_vass;
      [reflexivity|reflexivity|exact ((cT, hTu), hTv)].
Qed.

Lemma ctx_data_cmp_subst {ss k Ξ Ξ'} :
  ctx_data_cmp Ξ Ξ' ->
  ctx_data_cmp (subst_context ss k Ξ) (subst_context ss k Ξ').
Proof using Type.
  intro h. induction h as [|d d' Ξ Ξ' hd h ih]; [constructor|].
  pose proof (elen := All2_length h).
  rw !subst_context_snoc -elen.
  destruct hd as (en & es & eb & et).
  constructor; [|exact ih]. cbn.
  rw et. refine (en, (es, (_, eq_refl))).
  rw eb. reflexivity.
Qed.

(** ** One declared context, instantiated twice

    The two predicate contexts, and the two contexts of a pair of branches,
    are one declared context under two parameter substitutions and at two
    universe instances.  The relation between them factors through the
    re-annotated middle context: the SUBSTITUTION congruence carries the left
    one to it, since the two record the same sorts, and the sorts alone
    separate it from the right one. *)
Theorem alpha_inst_subst_ctx_cc {Γ Δ0 ss ss' c decl u v} (Θ : context) :
  lookup_env Σ.1 c = Some decl ->
  wf_local (Σ.1, universes_decl_of_decl decl) (Δ0 ,,, Θ) ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) v ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  wf_local Σ Γ ->
  conv_subslet2 (Σ := Σ) Γ ss ss' Δ0@[u] Δ0@[v] ->
  conv_ctx Σ (Γ ,,, subst_context ss 0 (Θ@[u]))
             (Γ ,,, subst_context ss' 0 (Θ@[v])).
Proof using wfΣ gc gcc positivity_stable.
  intros look hw cu cv hcmp wfΓ hsub.
  pose proof (hcmpS := hcmp). symmetry in hcmpS.
  pose proof (hwΔ0 := (All_local_env_app_inv hw).1).
  (* the outer block at each instance, and the relation between the two *)
  destruct (ctx_instances_cc look hwΔ0 cu cv hcmp wfΓ) as [hwΔ hccΔ].
  destruct (ctx_instances_cc look hwΔ0 cv cu hcmpS wfΓ) as [hwΔ' hccΔ'].
  (* the whole declared context at each instance *)
  pose proof (hwuΔ := (ctx_instances_cc look hw cu cv hcmp wfΓ).1).
  pose proof (hwvΔ' := (ctx_instances_cc look hw cv cu hcmpS wfΓ).1).
  rw subst_instance_app_ctx app_context_assoc in hwuΔ.
  rw subst_instance_app_ctx app_context_assoc in hwvΔ'.
  (* both instantiations of the declared context, over the LEFT parameters *)
  pose proof (hwvΔ := (context_cumulativity_wf_local hccΔ hwΔ hwvΔ').1).
  pose proof (hwAt := wf_local_subst_instance_at wfΣ (Γ ,,, Δ0@[u]) u v Θ hcmp
                        hwuΔ hwvΔ).
  pose proof (hrel := alpha_inst_ctx_rel (Γ := Γ) (Δ0 := Δ0) Θ
                        look hw cu cv hcmp wfΓ).
  (* the substitution congruence, which the shared sorts make available *)
  pose proof (hrels := conv_ctx_rel_subst (Σ := Σ)
                         (Δ := Δ0@[u]) (Δ' := Δ0@[v])
                         (ss := ss) (ss' := ss')
                         (Θ@[u]) (subst_instance_at u v Θ)
                         wfΓ hwΔ hwΔ' hwuΔ hwAt hccΔ' hsub hrel).
  (* the three contexts are well formed, which transitivity asks for *)
  pose proof (hwAt' := (context_cumulativity_wf_local hccΔ' hwΔ' hwAt).1).
  pose proof (hwC := @substitution_wf_local _ _ _ _ _ _ wfΣ Γ Δ0@[u] ss (Θ@[u])
                       (conv_subslet2_left hsub) hwuΔ).
  pose proof (hwM := @substitution_wf_local _ _ _ _ _ _ wfΣ Γ Δ0@[v] ss'
                       (subst_instance_at u v Θ)
                       (conv_subslet2_right hsub) hwAt').
  eapply conv_ctx_trans; [exact hwC|exact hwM|
    exact (ctx_rel_to_ctx_pb (pb := Conv) wfΓ hrels)|].
  exact (ctx_data_cmp_cc
    (ctx_data_cmp_app (ctx_data_cmp_subst (ctx_data_cmp_at Θ hcmp))
       ctx_data_cmp_refl) hwM).
Qed.

(** The outer block of a substitution relation over two blocks.  It is the
    complement of [PCUICSubstCongr.conv_subslet2_firstn]: the two contexts are
    peeled alongside each other, so nothing relates them but their length. *)
Lemma conv_subslet2_skipn {Γ} (Δ Δ' Ξ Ξ' : context) {s s'} :
  #|Ξ| = #|Ξ'| ->
  conv_subslet2 (Σ := Σ) Γ s s' (Δ ,,, Ξ) (Δ' ,,, Ξ') ->
  conv_subslet2 (Σ := Σ) Γ (skipn #|Ξ| s) (skipn #|Ξ'| s') Δ Δ'.
Proof using Type.
  induction Ξ as [|d Ξ ih] in Ξ', s, s' |- *; intros elen h.
  - destruct Ξ' as [|d' Ξ']; [cbn; exact h|discriminate elen].
  - destruct Ξ' as [|d' Ξ']; [discriminate elen|].
    cbn in elen. injection elen as elen.
    depelim h; cbn [List.length]; rw !skipn_S; exact (ih _ _ _ elen h).
Qed.

(** ** The scrutinee's declaration

    The predicate context ends with the [as] binder, whose type is the
    inductive applied to the extended list of the smashed parameters and of the
    expanded indices.  Under the parameter substitution that application's
    arguments become the parameters themselves, lifted past the index block,
    followed by the index block's own variables: the node is saturated, so this
    is what its comparison has to walk.  It is
    [PCUICCaseInstantiation.case_predicate_head_subst] stopped one substitution
    earlier. *)
Lemma case_predicate_head_args {ind} {ui : Instance.t} {u pars}
    {Δpar Δidx : context} :
  context_assumptions Δpar = #|pars| -> subst_instance_instance u ui = u ->
  subst (List.rev pars) #|Δidx|
    (subst_instance u
       (tInd ind ui (to_extended_list (smash_context [] Δpar ,,, Δidx))))
  = tInd ind u (map (lift0 #|Δidx|) pars ++ to_extended_list Δidx).
Proof using Type.
  intros h eui. cbn.
  rw eui PCUICUnivSubst.map_subst_instance_to_extended_list_k.
  f_equal. rw to_extended_list_k_app_ctx to_extended_list_k_lift !map_app.
  f_equal.
  - transitivity (map (lift0 #|Δidx|)
      (map (subst0 (List.rev pars))
         (to_extended_list_k (smash_context [] Δpar) 0))).
    + rw !map_map_compose. apply map_ext => x.
      rw -(commut_lift_subst_rec _ _ _ 0 0) //=.
    + f_equal.
      exact (context_subst_subst_to_extended_list_k
               (context_subst_assumption_context (smash_context [] Δpar) pars
                  (assumption_context_smash_nil Δpar)
                  (eq_trans (smash_context_length [] Δpar) h))).
  - rw /to_extended_list (map_subst_to_extended_list_k_lt _ _ 0 #|Δidx|);
      [lia|reflexivity].
Qed.

(** ** Two parameter lists, and the halves the declared telescope splits into

    The walk the node carries runs along the whole telescope, parameters and
    indices together; the predicate context is built from the parameters
    alone, so the relation the two parameter lists stand in is the outer block
    of the relation the walk produces. *)
Lemma alpha_case_params_conv_subslet {Γ ind md id u v pars pars' pidx pidx'} :
  wf_local Σ Γ ->
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ (ind_universes md) u ->
  consistent_instance_ext Σ (ind_universes md) v ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  context_assumptions (ind_params md) = #|pars| ->
  context_assumptions (ind_params md) = #|pars'| ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ (pars ++ pidx) (pars' ++ pidx')
    (List.rev (ind_telescope md id u)) ->
  ∑ sp sp',
    context_subst ((ind_params md)@[u]) pars sp ×
    context_subst ((ind_params md)@[v]) pars' sp' ×
    conv_subslet2 (Σ := Σ) Γ sp sp' ((ind_params md)@[u]) ((ind_params md)@[v]).
Proof using wfΣ gc gcc positivity_stable.
  intros wfΓ hd cu cv hi hnp hnp' hargs.
  unfold ind_telescope in hargs.
  destruct (conv_subslet2_instances_decl (conv_boundary_ind_lookup hd) cu cv hi wfΓ
    (conv_boundary_ind_telescope_decl hd) hargs)
    as [_ [ss [ss' [hcss [hcss' hss]]]]].
  rw !subst_instance_app_ctx /app_context in hcss, hcss', hss.
  destruct (context_subst_app hcss) as [hidx hpar].
  destruct (context_subst_app hcss') as [hidx' hpar'].
  assert (hcau : context_assumptions (ind_params md)@[u] = #|pars|)
    by (len; lia).
  assert (hcav : context_assumptions (ind_params md)@[v] = #|pars'|)
    by (len; lia).
  rw hcau (firstn_app_left _ _ _ eq_refl) in hpar.
  rw hcav (firstn_app_left _ _ _ eq_refl) in hpar'.
  assert (elen : #|(ind_indices id)@[u]| = #|(ind_indices id)@[v]|)
    by (len; lia).
  pose proof (hp := conv_subslet2_skipn ((ind_params md)@[u])
    ((ind_params md)@[v]) ((ind_indices id)@[u]) ((ind_indices id)@[v])
    elen hss).
  exists (skipn #|(ind_indices id)@[u]| ss),
         (skipn #|(ind_indices id)@[v]| ss').
  exact (hpar, (hpar', hp)).
Qed.

(** The index block of the two predicate contexts.  Writing it with the
    parameters substituted into the EXPANDED indices, as the predicate context
    is, and with the parameter substitution applied to the declared indices,
    as the walk does, gives the same context, so the general relation above
    applies with the declared indices for the telescope and the declared
    parameters for the block the substitution consumes. *)
Lemma alpha_case_indices_ctx_cc {Γ ind md id u v pars pars' sp sp'} :
  wf_local Σ Γ ->
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ (ind_universes md) u ->
  consistent_instance_ext Σ (ind_universes md) v ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  context_assumptions (ind_params md) = #|pars| ->
  context_assumptions (ind_params md) = #|pars'| ->
  context_subst ((ind_params md)@[u]) pars sp ->
  context_subst ((ind_params md)@[v]) pars' sp' ->
  conv_subslet2 (Σ := Σ) Γ sp sp' ((ind_params md)@[u]) ((ind_params md)@[v]) ->
  conv_ctx Σ
    (Γ ,,, subst_context (List.rev pars) 0
       ((expand_lets_ctx (ind_params md) (ind_indices id))@[u]))
    (Γ ,,, subst_context (List.rev pars') 0
       ((expand_lets_ctx (ind_params md) (ind_indices id))@[v])).
Proof using wfΣ gc gcc positivity_stable.
  intros wfΓ hd cu cv hi hnp hnp' hsp hsp' hsub.
  rw -(subst_context_params_expand_lets u md id pars sp hnp hsp)
     -(subst_context_params_expand_lets v md id pars' sp' hnp' hsp').
  exact (alpha_inst_subst_ctx_cc (Δ0 := ind_params md) (ind_indices id)
           (conv_boundary_ind_lookup hd) (conv_boundary_ind_telescope_decl hd) cu cv hi wfΓ hsub).
Qed.

(** ** Comparing a spine at one context

    [PCUICAlphaAdmissible.alpha_ih] quantifies the context, which the
    induction's subterms are compared at.  The arguments of the scrutinee's
    declaration are not subterms of the node: they are the node's parameters
    LIFTED past the index block, and the block's own variables.  Both are
    compared at one context only, so the walk is zipped with this weaker
    relation. *)
Definition cmp_at (Δ : context) (t t' : term) : Type :=
  forall pb A B, Σ ;;; Δ |- t : A -> Σ ;;; Δ |- t' : B ->
    cumulSpec0 typing Σ Δ pb t t' A.

Lemma ctx_inst_cmp_at {Δ args args' Ξ} :
  ctx_inst (typing Σ) Δ args Ξ ->
  All (fun a => ∑ A, Σ ;;; Δ |- a : A) args' ->
  All2 (cmp_at Δ) args args' ->
  cumul_ctx_inst (fun Δ0 t t' A => cumulSpec0 typing Σ Δ0 Conv t t' A)
    Δ args args' Ξ.
Proof using Type.
  intro h. revert args'.
  induction h as [|na s t i inst Δ0 hi hc ih|na s b t inst Δ0 hc ih];
    intros args' hall2 hih.
  - depelim hih. constructor.
  - depelim hih. depelim hall2. destruct s0 as (A & hy).
    eapply cumul_ctx_inst_ass;
      [exact (c Conv t A hi hy)|exact (ih _ hall2 hih)].
  - eapply cumul_ctx_inst_def. exact (ih _ hall2 hih).
Qed.

Lemma cmp_at_refl {Δ x} : cmp_at Δ x x.
Proof using Type. intros pb A B hl _. exact (cumul_spec_refl _ _ _ _ _ _ hl). Qed.

Lemma cmp_at_lift {Γ Δ a a' A} :
  wf_local Σ (Γ ,,, Δ) ->
  Σ ;;; Γ |- a : A -> cumulSpec0 typing Σ Γ Conv a a' A ->
  cmp_at (Γ ,,, Δ) (lift0 #|Δ| a) (lift0 #|Δ| a').
Proof using wfΣ gc gcc positivity_stable.
  intros hw ha c pb A0 B0 hl hr.
  pose proof (cl := wf_local_closed_context (All_local_env_app_inv hw).1).
  exact (conv_retarget
    (conv_to_pb (weakening_cumulSpec0_0 (wfΣ := wfΣ) hw cl c)) hl).
Qed.

Lemma wf_local_vass_typ {Δ} {na : aname} {s T} :
  wf_local Σ (Δ ,, vass na s T) -> Σ ;;; Δ |- T : tSort s.
Proof using Type.
  intro h. apply All_local_env_tip in h as [_ hj]. exact (conv_boundary_vass_typ hj).
Qed.

(** ** The two predicate contexts

    The index block is the general relation; the [as] binder is a SATURATED
    inductive node, so what relates its two types is [cumul_Ind], and the walk
    that congruence asks for is the node's own parameter comparisons, lifted
    past the index block, followed by that block's variables, which the two
    sides share. *)
Lemma alpha_predicate_ctx_cc {Γ ind md id u v pars pars' sp sp'} :
  wf_local Σ Γ ->
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ (ind_universes md) u ->
  consistent_instance_ext Σ (ind_universes md) v ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  context_assumptions (ind_params md) = #|pars| ->
  context_assumptions (ind_params md) = #|pars'| ->
  context_subst ((ind_params md)@[u]) pars sp ->
  context_subst ((ind_params md)@[v]) pars' sp' ->
  conv_subslet2 (Σ := Σ) Γ sp sp' ((ind_params md)@[u]) ((ind_params md)@[v]) ->
  All2 (fun a a' => ∑ A, (Σ ;;; Γ |- a : A)
          × cumulSpec0 typing Σ Γ Conv a a' A) pars pars' ->
  wf_local Σ (Γ ,,, inst_case_context pars u (ind_predicate_context ind md id)) ->
  wf_local Σ (Γ ,,, inst_case_context pars' v (ind_predicate_context ind md id)) ->
  conv_ctx Σ (Γ ,,, inst_case_context pars u (ind_predicate_context ind md id))
             (Γ ,,, inst_case_context pars' v (ind_predicate_context ind md id)).
Proof using wfΣ gc gcc positivity_stable.
  intros wfΓ hd cu cv hi hnp hnp' hsp hsp' hsub hpars hwP hwP'.
  pose proof (hidx := alpha_case_indices_ctx_cc wfΓ hd cu cv hi hnp hnp'
                        hsp hsp' hsub).
  assert (eui : subst_instance_instance u
                  (abstract_instance (ind_universes md)) = u)
    by exact (subst_instance_id_mdecl Σ u md cu).
  assert (euv : subst_instance_instance v
                  (abstract_instance (ind_universes md)) = v)
    by exact (subst_instance_id_mdecl Σ v md cv).
  rw !inst_case_ind_predicate_context in hwP, hwP' |- *.
  rw (case_predicate_head_args (ind := ind) (u := u) (pars := pars)
        (Δpar := ind_params md)
        (Δidx := expand_lets_ctx (ind_params md) (ind_indices id)) hnp eui)
     in hwP |- *.
  rw (case_predicate_head_args (ind := ind) (u := v) (pars := pars')
        (Δpar := ind_params md)
        (Δidx := expand_lets_ctx (ind_params md) (ind_indices id)) hnp' euv)
     in hwP' |- *.
  set (Θidx := expand_lets_ctx (ind_params md) (ind_indices id)) in *.
  set (Δu := subst_context (List.rev pars) 0 Θidx@[u]) in *.
  set (Δv := subst_context (List.rev pars') 0 Θidx@[v]) in *.
  assert (elu : #|Δu| = #|Θidx|) by (subst Δu; len).
  assert (hwu : wf_local Σ (Γ ,,, Δu))
    by (apply All_local_env_tip in hwP as [h _]; exact h).
  assert (hwv : wf_local Σ (Γ ,,, Δv))
    by (apply All_local_env_tip in hwP' as [h _]; exact h).
  pose proof (hTu := wf_local_vass_typ hwP).
  pose proof (hTv := wf_local_vass_typ hwP').
  pose proof (hTvL := context_cumulativity_typing (conv_ctx_cumul_ctx hidx)
                        hwu hTv).
  pose proof (wsu := typing_wf_sort wfΣ hTu).
  pose proof (wsv := typing_wf_sort wfΣ hTvL).
  assert (ecmp : compare_sort Σ Conv (ind_sort id)@[v] (ind_sort id)@[u])
    by (symmetry; exact (compare_sort_instances_agree (ind_sort id) hi)).
  pose proof (hTvL' := typing_sort_move wsv wsu ecmp hwu hTvL).
  destruct (inversion_tInd hTu) as (md0 & id0 & _ & hd0 & _ & hci).
  destruct (inversion_tInd hTvL) as (md1 & id1 & _ & hd1 & _ & hci').
  assert (e0 : md0 = md × id0 = id).
  { unshelve eapply declared_inductive_to_gen in hd; tea.
    unshelve eapply declared_inductive_to_gen in hd0; tea.
    destruct (declared_inductive_inj hd0 hd) as [-> ->]. now split. }
  destruct e0 as [-> ->].
  assert (hall : All2 (cmp_at (Γ ,,, Δu))
      (map (lift0 #|Θidx|) pars ++ to_extended_list Θidx)
      (map (lift0 #|Θidx|) pars' ++ to_extended_list Θidx)).
  { apply All2_app.
    - rw -elu. apply All2_map. eapply All2_impl; [exact hpars|].
      intros a a' (A & ha & c). exact (cmp_at_lift hwu ha c).
    - apply All2_same. intro x. exact cmp_at_refl. }
  assert (cT : cumulSpec0 typing Σ (Γ ,,, Δu) Conv
      (tInd ind u (map (lift0 #|Θidx|) pars ++ to_extended_list Θidx))
      (tInd ind v (map (lift0 #|Θidx|) pars' ++ to_extended_list Θidx))
      (tSort (ind_sort id)@[u])).
  { eapply cumul_Ind; [exact hwu|exact hd|exact cu|exact cv|exact hi|].
    exact (ctx_inst_cmp_at hci (ctx_inst_args_typed hci') hall). }
  constructor; [exact hidx|].
  eapply all_decls_alpha_vass;
    [reflexivity|exact (compare_sort_instances_agree (ind_sort id) hi)
    |exact (cT, hTvL')].
Qed.

(** ** The two contexts of a pair of branches

    A branch context is the constructor's arguments instantiated the same way,
    so it is the general relation with nothing on top: there is no [as] binder
    to relate, and the constructor's telescope replaces the inductive's. *)
Lemma subst_context_params_expand_lets_gen u (md : mutual_inductive_body)
    (Ξ : context) params sparams :
  context_assumptions (ind_params md) = #|params| ->
  context_subst (subst_instance u (ind_params md)) params sparams ->
  subst_context sparams 0 (subst_instance u Ξ) =
  subst_context (List.rev params) 0
    (subst_instance u (expand_lets_ctx (ind_params md) Ξ)).
Proof using Type.
  intros hnp hsub.
  assert (hcapars : context_assumptions (subst_instance u (ind_params md))
    = #|List.rev params|) by (rw List.length_rev -hnp; len).
  rw (context_subst_subst_extended_subst _ _ _ hsub).
  rw (PCUICSigmaCalculus.subst_context_map_subst_expand_lets _ _ _ hcapars).
  now rw subst_instance_expand_lets_ctx.
Qed.

Lemma alpha_branch_ctx_cc {Γ ind k md id cd u v pars pars' sp sp'} :
  wf_local Σ Γ ->
  declared_constructor Σ (ind, k) md id cd ->
  consistent_instance_ext Σ (ind_universes md) u ->
  consistent_instance_ext Σ (ind_universes md) v ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  context_assumptions (ind_params md) = #|pars| ->
  context_assumptions (ind_params md) = #|pars'| ->
  context_subst ((ind_params md)@[u]) pars sp ->
  context_subst ((ind_params md)@[v]) pars' sp' ->
  conv_subslet2 (Σ := Σ) Γ sp sp' ((ind_params md)@[u]) ((ind_params md)@[v]) ->
  conv_ctx Σ (Γ ,,, inst_case_context pars u (cstr_branch_context ind md cd))
             (Γ ,,, inst_case_context pars' v (cstr_branch_context ind md cd)).
Proof using wfΣ gc gcc positivity_stable.
  intros wfΓ hd cu cv hi hnp hnp' hsp hsp' hsub.
  rw /inst_case_context /cstr_branch_context.
  rw -(subst_context_params_expand_lets_gen u md (cstr_args cd) pars sp hnp hsp)
     -(subst_context_params_expand_lets_gen v md (cstr_args cd) pars' sp'
         hnp' hsp').
  exact (alpha_inst_subst_ctx_cc (Δ0 := ind_params md) (cstr_args cd)
           (conv_boundary_ind_lookup (proj1 hd)) (conv_boundary_cstr_telescope_decl hd)
           cu cv hi wfΓ hsub).
Qed.

(** ** The names the node caches

    A predicate and a branch each cache the declared context they belong to,
    up to binder names, and it is the CACHED context that the typing rules
    instantiate.  Reading the two relations above at the cached contexts is
    therefore a matter of two [eq_context_upto_names] steps, one at each end,
    which relate contexts that differ in nothing a comparison looks at. *)
Lemma eq_decl_upto_names_refl (d : context_decl) : eq_decl_upto_names d d.
Proof using Type. destruct d as [na [b|] T sd]; constructor; reflexivity. Qed.

Lemma eq_context_upto_names_refl (Δ : context) : eq_context_upto_names Δ Δ.
Proof using Type.
  induction Δ as [|d Δ ih]; constructor;
    [apply eq_decl_upto_names_refl|exact ih].
Qed.

Lemma eq_decl_upto_names_sym {d d'} :
  eq_decl_upto_names d d' -> eq_decl_upto_names d' d.
Proof using Type. intro h. depelim h; constructor; now symmetry. Qed.

Lemma eq_context_upto_names_sym {Δ Δ'} :
  eq_context_upto_names Δ Δ' -> eq_context_upto_names Δ' Δ.
Proof using Type.
  intro h. eapply All2_symP; [|exact h].
  intros x y. exact eq_decl_upto_names_sym.
Qed.

Lemma alpha_names_cc {pb Γ Δ Δ'} :
  eq_context_upto_names Δ Δ' -> wf_local Σ (Γ ,,, Δ) ->
  cumul_ctx_pb pb Σ (Γ ,,, Δ) (Γ ,,, Δ').
Proof using Type.
  intros h hw.
  exact (ctx_data_cmp_cc (ctx_data_cmp_app (eq_context_upto_names_data_cmp h)
    ctx_data_cmp_refl) hw).
Qed.

Lemma wf_local_alpha_app {Γ Δ Δ'} :
  eq_context_upto_names Δ Δ' -> wf_local Σ (Γ ,,, Δ) -> wf_local Σ (Γ ,,, Δ').
Proof using wfΣ gc gcc positivity_stable.
  intros h hw.
  refine (PCUICProofSubstitution.wf_local_alpha_context (Γ := Γ ,,, Δ) _ hw).
  apply All2_app; [exact h|apply eq_context_upto_names_refl].
Qed.

Lemma alpha_predicate_ctx_cc_names
    {Γ ind md id u v pars pars' sp sp' pctx pctx'} :
  wf_local Σ Γ ->
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ (ind_universes md) u ->
  consistent_instance_ext Σ (ind_universes md) v ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  context_assumptions (ind_params md) = #|pars| ->
  context_assumptions (ind_params md) = #|pars'| ->
  context_subst ((ind_params md)@[u]) pars sp ->
  context_subst ((ind_params md)@[v]) pars' sp' ->
  conv_subslet2 (Σ := Σ) Γ sp sp' ((ind_params md)@[u]) ((ind_params md)@[v]) ->
  All2 (fun a a' => ∑ A, (Σ ;;; Γ |- a : A)
          × cumulSpec0 typing Σ Γ Conv a a' A) pars pars' ->
  eq_context_upto_names pctx (ind_predicate_context ind md id) ->
  eq_context_upto_names pctx' (ind_predicate_context ind md id) ->
  wf_local Σ (Γ ,,, inst_case_context pars u pctx) ->
  wf_local Σ (Γ ,,, inst_case_context pars' v pctx') ->
  conv_ctx Σ (Γ ,,, inst_case_context pars u pctx)
             (Γ ,,, inst_case_context pars' v pctx').
Proof using wfΣ gc gcc positivity_stable.
  intros wfΓ hd cu cv hi hnp hnp' hsp hsp' hsub hpars hpc hpc' hwA hwA'.
  pose proof (h1 := inst_case_context_alpha pars u _ _ hpc).
  pose proof (h2 := inst_case_context_alpha pars' v _ _ hpc').
  pose proof (hwB := wf_local_alpha_app h1 hwA).
  pose proof (hwB' := wf_local_alpha_app h2 hwA').
  eapply conv_ctx_trans; [exact hwA|exact hwB|exact (alpha_names_cc h1 hwA)|].
  eapply conv_ctx_trans; [exact hwB|exact hwB'|
    exact (alpha_predicate_ctx_cc wfΓ hd cu cv hi hnp hnp' hsp hsp' hsub hpars
             hwB hwB')|].
  exact (alpha_names_cc (eq_context_upto_names_sym h2) hwB').
Qed.

Lemma alpha_branch_ctx_cc_names
    {Γ ind kk md id cd u v pars pars' sp sp' bctx bctx'} :
  wf_local Σ Γ ->
  declared_constructor Σ (ind, kk) md id cd ->
  consistent_instance_ext Σ (ind_universes md) u ->
  consistent_instance_ext Σ (ind_universes md) v ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  context_assumptions (ind_params md) = #|pars| ->
  context_assumptions (ind_params md) = #|pars'| ->
  context_subst ((ind_params md)@[u]) pars sp ->
  context_subst ((ind_params md)@[v]) pars' sp' ->
  conv_subslet2 (Σ := Σ) Γ sp sp' ((ind_params md)@[u]) ((ind_params md)@[v]) ->
  eq_context_upto_names bctx (cstr_branch_context ind md cd) ->
  eq_context_upto_names bctx' (cstr_branch_context ind md cd) ->
  wf_local Σ (Γ ,,, inst_case_context pars u bctx) ->
  wf_local Σ (Γ ,,, inst_case_context pars' v bctx') ->
  conv_ctx Σ (Γ ,,, inst_case_context pars u bctx)
             (Γ ,,, inst_case_context pars' v bctx').
Proof using wfΣ gc gcc positivity_stable.
  intros wfΓ hd cu cv hi hnp hnp' hsp hsp' hsub hbc hbc' hwA hwA'.
  pose proof (h1 := inst_case_context_alpha pars u _ _ hbc).
  pose proof (h2 := inst_case_context_alpha pars' v _ _ hbc').
  pose proof (hwB := wf_local_alpha_app h1 hwA).
  pose proof (hwB' := wf_local_alpha_app h2 hwA').
  eapply conv_ctx_trans; [exact hwA|exact hwB|exact (alpha_names_cc h1 hwA)|].
  eapply conv_ctx_trans; [exact hwB|exact hwB'|
    exact (alpha_branch_ctx_cc wfΓ hd cu cv hi hnp hnp' hsp hsp' hsub)|].
  exact (alpha_names_cc (eq_context_upto_names_sym h2) hwB').
Qed.

(** ** The branches

    [cumul_branches] compares the two bodies in the LEFT branch's context, at
    the LEFT branch's type, so each pair is the relation above plus the
    induction hypothesis for the body.  The walk is over the constructors, and
    the congruence for a branch speaks about the constructor's declaration, so
    each constructor's index has to travel with it. *)
Lemma All_nth_error_self {A} (l : list A) :
  All (fun x => ∑ k, nth_error l k = Some x) l.
Proof using Type.
  induction l as [|x l ih]; constructor.
  - exists 0. reflexivity.
  - eapply All_impl; [exact ih|]. intros y (k & e). exists (S k). exact e.
Qed.

Lemma all_declared_ctors {ind md id} :
  declared_inductive Σ ind md id ->
  All (fun cd => ∑ k, declared_constructor Σ (ind, k) md id cd) id.(ind_ctors).
Proof using Type.
  intro hd. eapply All_impl; [exact (All_nth_error_self id.(ind_ctors))|].
  intros cd (k & e). exists k. split; [exact hd|exact e].
Qed.

Lemma alpha_branches {Γ ind md id p p' ps ps' ptm ptm' sp sp' n ctors brs brs'} :
  wf_local Σ Γ ->
  consistent_instance_ext Σ (ind_universes md) p.(puinst) ->
  consistent_instance_ext Σ (ind_universes md) p'.(puinst) ->
  cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) ->
  context_assumptions (ind_params md) = #|p.(pparams)| ->
  context_assumptions (ind_params md) = #|p'.(pparams)| ->
  context_subst ((ind_params md)@[p.(puinst)]) p.(pparams) sp ->
  context_subst ((ind_params md)@[p'.(puinst)]) p'.(pparams) sp' ->
  conv_subslet2 (Σ := Σ) Γ sp sp'
    ((ind_params md)@[p.(puinst)]) ((ind_params md)@[p'.(puinst)]) ->
  All (fun cd => ∑ k, declared_constructor Σ (ind, k) md id cd) ctors ->
  All2i (fun i cdecl br =>
    eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cdecl) ×
    (let brctxty := case_branch_type ind md id p br ptm i cdecl in
     wf_local Σ (Γ ,,, brctxty.1)
     × typing Σ (Γ ,,, brctxty.1) br.(bbody) brctxty.2
     × typing Σ (Γ ,,, brctxty.1) brctxty.2 (tSort ps))) n ctors brs ->
  All2i (fun i cdecl br =>
    eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cdecl) ×
    (let brctxty := case_branch_type ind md id p' br ptm' i cdecl in
     wf_local Σ (Γ ,,, brctxty.1)
     × typing Σ (Γ ,,, brctxty.1) br.(bbody) brctxty.2
     × typing Σ (Γ ,,, brctxty.1) brctxty.2 (tSort ps'))) n ctors brs' ->
  tCaseBrsProp (alpha_pred (Σ := Σ)) brs ->
  eq_branches (fun x y => eq_term empty_global_env Σ x y) brs brs' ->
  ∑ typs, cumul_branches
    (fun Γ0 t u A => cumulSpec0 typing Σ Γ0 Conv t u A) Γ p brs brs' typs.
Proof using wfΣ gc gcc positivity_stable.
  intros wfΓ cu cv hi hnp hnp' hsp hsp' hsub hdecl hbrs.
  induction hbrs as [|i cdecl br ctors0 brs0 hhead htail ih]
    in brs', hdecl |- *;
    intros hbrs' hprop heq.
  - depelim hbrs'. exists []. constructor.
  - depelim hbrs'. depelim hdecl. depelim hprop. depelim heq.
    destruct (ih _ hdecl hbrs' hprop heq) as [typs ctail].
    destruct hhead as (hbc & hwb & hbody & _).
    destruct p0 as (hbc' & hwb' & hbody' & _).
    destruct p1 as (_ & ihbody). destruct e as (ebc & ebody).
    destruct s as (kk & hdc).
    (* [case_branch_type]'s context is the instantiated branch context, since
       the branch caches the declared one up to names *)
    assert (hwb2 : wf_local Σ (Γ ,,, inst_case_branch_context p br))
      by (rw -(case_branch_context_eq (ci := ind) (mdecl := md)
                 (cdecl := cdecl) (p := p) (br := br) hbc); exact hwb).
    assert (hbody2 : Σ ;;; Γ ,,, inst_case_branch_context p br |- bbody br
                     : (case_branch_type ind md id p br ptm i cdecl).2)
      by (rw -(case_branch_context_eq (ci := ind) (mdecl := md)
                 (cdecl := cdecl) (p := p) (br := br) hbc); exact hbody).
    assert (hwb2' : wf_local Σ (Γ ,,, inst_case_branch_context p' y))
      by (rw -(case_branch_context_eq (ci := ind) (mdecl := md)
                 (cdecl := cdecl) (p := p') (br := y) hbc'); exact hwb').
    assert (hbody2' : Σ ;;; Γ ,,, inst_case_branch_context p' y |- bbody y
                     : (case_branch_type ind md id p' y ptm' i cdecl).2)
      by (rw -(case_branch_context_eq (ci := ind) (mdecl := md)
                 (cdecl := cdecl) (p := p') (br := y) hbc'); exact hbody').
    pose proof (ccb := alpha_branch_ctx_cc_names (Γ := Γ) (ind := ind)
      (kk := kk) (md := md) (id := id) (cd := cdecl)
      (pars := p.(pparams)) (pars' := p'.(pparams)) (sp := sp) (sp' := sp')
      (bctx := br.(bcontext)) (bctx' := y.(bcontext))
      wfΓ hdc cu cv hi hnp hnp' hsp hsp' hsub hbc hbc' hwb2 hwb2').
    pose proof (hbodyL := context_cumulativity_typing
                            (conv_ctx_cumul_ctx ccb) hwb2 hbody2').
    exists ((case_branch_type ind md id p br ptm i cdecl).2 :: typs).
    constructor; [|exact ctail].
    refine (ebc, _).
    exact (ihbody 0 (bbody y) ebody _ Conv _ _ hbody2 hbodyL).
Qed.

(** ** The walk over the node's explicit arguments, with both endpoints typed

    [cumul_Case] compares the parameters and the indices along the declared
    telescope with [typed_cumul], which carries the two typings beside the
    comparison; the right one is what the comparison itself presupposes. *)
Lemma ctx_inst_cmp_at_typed {Δ args args' Ξ} :
  ctx_inst (typing Σ) Δ args Ξ ->
  All (fun a => ∑ A, Σ ;;; Δ |- a : A) args' ->
  All2 (cmp_at Δ) args args' ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Δ args args' Ξ.
Proof using wfΣ gc gcc positivity_stable.
  intro h. revert args'.
  induction h as [|na s t i inst Δ0 hi hc ih|na s b t inst Δ0 hc ih];
    intros args' hall2 hih.
  - depelim hih. constructor.
  - depelim hih. depelim hall2. destruct s0 as (A & hy).
    pose proof (cc := c Conv t A hi hy).
    eapply cumul_ctx_inst_ass;
      [exact (cc, (hi, (cumul_typing wfΣ _ _ _ _ _ cc).2))
      |exact (ih _ hall2 hih)].
  - eapply cumul_ctx_inst_def. exact (ih _ hall2 hih).
Qed.

(** Typing is syntax directed, so a match's derivation hands back the node's
    own data; the indices and the sort it quantifies are pinned to the node by
    the side conditions. *)
Lemma inversion_tCase {Γ ci p c brs T} :
  Σ ;;; Γ |- tCase ci p c brs : T ->
  ∑ md id indices ps,
    declared_inductive Σ ci.(ci_ind) md id
    × (Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) md id p
         |- p.(preturn) : tSort ps)
    × (Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices))
    × case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
        indices (case_predicate_context ci.(ci_ind) md id p)
    × case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p) brs
    × (Σ ;;; Γ |- case_type (case_predicate_context ci.(ci_ind) md id p) p
                    indices c : tSort ps).
Proof using All.
  intro h. depind h; [|eauto].
  do 4 eexists.
  refine (_, (_, (_, (_, (_, _))))); eassumption.
Qed.

(** ** The match case

    Every premise of [cumul_Case] is now either one side's own data, a
    comparison the induction hands over, or one of the two context relations
    above.  [Ξ], the context the right return type is read in, is taken to be
    the RIGHT predicate context itself: the substitution relation
    [case_predicate_conv_subslet] produces already stands between the two
    predicate contexts, and the two [cumul_ctx] it has to be flanked by are the
    predicate relation and its converse. *)
Theorem alpha_case : AlphaCaseStatement (Σ := Σ).
Proof using wfΣ gc gcc positivity_stable.
  intros Γ pb ci p p' c c' brs brs' T T'
    (ihpars & ihindices & ihpctx & ihret) ihc ihbrs
    (epars & eindices & esort & euinst & epctx & eret) ec ebrs hl hr.
  destruct (inversion_tCase hl)
    as (md & id & indices & ps & hd & hret & hc & hside & hbrt & hctype).
  destruct (inversion_tCase hr)
    as (md' & id' & indices' & ps' & hd' & hret' & hc' & hside' & hbrt'
        & hctype').
  assert (e0 : md' = md × id' = id).
  { pose proof (hdg := hd). pose proof (hdg' := hd').
    unshelve eapply declared_inductive_to_gen in hdg; tea.
    unshelve eapply declared_inductive_to_gen in hdg'; tea.
    destruct (declared_inductive_inj hdg' hdg) as [-> ->]. now split. }
  destruct e0 as [-> ->].
  pose proof (hs := hside).
  destruct hs as [eqnp wfpred cu wfpctx convpctx _ _ indinst _ _ eind esrt].
  pose proof (hs' := hside').
  destruct hs' as [eqnp' wfpred' cu' wfpctx' convpctx' _ _ indinst' _ _ eind'
                   esrt'].
  subst indices indices'.
  rw esrt esrt' in esort.
  pose proof (wfΓ := typing_wf_local hc).
  assert (hnp : context_assumptions (ind_params md) = #|p.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
    symmetry. exact (proj1 wfpred). }
  assert (hnp' : context_assumptions (ind_params md) = #|p'.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
    symmetry. exact (proj1 wfpred'). }
  pose proof (hihpars := alpha_All2_ih ihpars epars).
  pose proof (hihidx := alpha_All2_ih ihindices eindices).
  assert (hcmp : All2 (cmp_at Γ) (p.(pparams) ++ p.(pindices))
                   (p'.(pparams) ++ p'.(pindices))).
  { apply All2_app;
      [eapply All2_impl; [exact hihpars|]|eapply All2_impl; [exact hihidx|]];
      intros a a' h pb0 A B ht hu; exact (h Γ pb0 A B ht hu). }
  pose proof (hargs := ctx_inst_cmp_at_typed indinst
                         (ctx_inst_args_typed indinst') hcmp).
  pose proof (cscrut := ihc 0 c' ec Γ Conv _ _ hc hc').
  destruct (alpha_case_params_conv_subslet wfΓ hd cu cu' euinst hnp hnp'
              hargs) as [sp [sp' [hsp [hsp' hsub]]]].
  destruct (All_app (ctx_inst_args_typed indinst)) as [htypars _].
  destruct (All_app (ctx_inst_args_typed indinst')) as [htypars' _].
  assert (hpars : All2 (fun a a' => ∑ A, (Σ ;;; Γ |- a : A)
                    × cumulSpec0 typing Σ Γ Conv a a' A)
                    p.(pparams) p'.(pparams)).
  { eapply All2_impl;
      [exact (All2_All_mix_right htypars'
                (All2_All_mix_left htypars hihpars))|].
    intros a a' (((A & ha) & h) & (B & ha')).
    exists A. exact (ha, h Γ Conv A B ha ha'). }
  pose proof (epc := case_predicate_context_eq (ci := ci.(ci_ind))
                       (mdecl := md) (idecl := id) (p := p) convpctx).
  pose proof (epc' := case_predicate_context_eq (ci := ci.(ci_ind))
                        (mdecl := md) (idecl := id) (p := p') convpctx').
  assert (hwpc : wf_local Σ (Γ ,,, PCUICCases.inst_case_predicate_context p))
    by (rw -epc; exact wfpctx).
  assert (hwpc' : wf_local Σ (Γ ,,, PCUICCases.inst_case_predicate_context p'))
    by (rw -epc'; exact wfpctx').
  pose proof (ccp0 := alpha_predicate_ctx_cc_names (Γ := Γ)
    (ind := ci.(ci_ind)) (md := md) (id := id)
    (u := p.(puinst)) (v := p'.(puinst))
    (pars := p.(pparams)) (pars' := p'.(pparams)) (sp := sp) (sp' := sp')
    (pctx := p.(pcontext)) (pctx' := p'.(pcontext))
    wfΓ hd cu cu' euinst hnp hnp' hsp hsp' hsub hpars convpctx convpctx'
    hwpc hwpc').
  assert (ccp : conv_ctx Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
                         (Γ ,,, case_predicate_context ci.(ci_ind) md id p'))
    by (rw epc epc'; exact ccp0).
  pose proof (hwL := typing_wf_local hret).
  pose proof (hwR := typing_wf_local hret').
  pose proof (hret'L := context_cumulativity_typing
                          (conv_ctx_cumul_ctx ccp) hwL hret').
  pose proof (cret := ihret 0 p'.(preturn) eret _ Conv _ _ hret hret'L).
  pose proof (hbrtc := hbrt). destruct hbrtc as [wfbrs brsty].
  pose proof (hbrtc' := hbrt'). destruct hbrtc' as [wfbrs' brsty'].
  destruct (alpha_branches (Γ := Γ) (ind := ci.(ci_ind)) (md := md) (id := id)
      (p := p) (p' := p') (ps := ps) (ps' := ps') (sp := sp) (sp' := sp')
      wfΓ cu cu' euinst hnp hnp' hsp hsp' hsub (all_declared_ctors hd)
      brsty brsty' ihbrs ebrs) as [typs cbrs].
  pose proof (cpred := case_cumul_predicate hside hside' hargs euinst cret).
  destruct (case_predicate_conv_subslet wfΣ wfΓ hd hside hside' hc hc' euinst
              hargs cscrut) as [sind [sind' [hτ [hτ' hsubp]]]].
  assert (esort' : compare_sort Σ Conv ps' ps) by (symmetry; exact esort).
  pose proof (cstep := case_comparison_step (wfΣ := wfΣ)
    (Ξ := case_predicate_context ci.(ci_ind) md id p')
    hd hret hside hbrt hc hret' hside' hbrt' hc' esort cpred cscrut cbrs
    hτ hτ' hsubp hret'
    (conv_ctx_cumul_ctx (conv_ctx_sym hwL hwR ccp))
    (conv_ctx_cumul_ctx ccp) cret esort').
  exact (conv_retarget (conv_to_pb cstep) hl).
Qed.

(** ** Alpha equal well typed terms are convertible, with no hypothesis left

    Two well typed endpoints at ONE type that are equal up to the universe
    constraints are related by [cumulSpec0].  This is what the deleted rule
    [cumul_Alpha] used to assert. *)
Corollary alpha_cumulSpec0_closed {Γ pb t u A} :
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
  eq_term empty_global_env Σ t u ->
  cumulSpec0 typing Σ Γ pb t u A.
Proof using All. exact (alpha_cumulSpec0 alpha_case). Qed.

End AlphaCase.

End AbstractPositivity.

Set Default Goal Selector "!".
