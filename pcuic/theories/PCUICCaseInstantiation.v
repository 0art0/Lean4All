(* Distributed under the terms of the MIT license. *)
(** Instantiating the fully annotated case predicate context. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICTyping PCUICCumulativitySpec
  PCUICContextSubst PCUICSubslet PCUICCtxInst PCUICGlobalEnv PCUICWeakeningEnvTyp
  PCUICUnivSubstitutionConv PCUICSubstitution PCUICRenameTyp PCUICSigmaCalculus.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

Section AbstractPositivity.
#[local] Remove Hints pcuic_positivity_criterion : typeclass_instances.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).
Set Default Goal Selector "!".
Lemma assumption_context_hd d (Δ : context) :
  assumption_context (d :: Δ) -> decl_body d = None.
Proof. inversion 1; reflexivity. Qed.

Lemma assumption_context_tl d (Δ : context) :
  assumption_context (d :: Δ) -> assumption_context Δ.
Proof. now inversion 1. Qed.

Lemma context_subst_assumption_context (Δ : context) args :
  assumption_context Δ -> #|Δ| = #|args| ->
  context_subst Δ args (List.rev args).
Proof.
  induction Δ as [|d Δ ih] in args |- *; intros ass hlen.
  - destruct args; [constructor|cbn in hlen; discriminate].
  - pose proof (assumption_context_hd _ _ ass) as hb.
    pose proof (assumption_context_tl _ _ ass) as ass'.
    destruct args as [|a args] using rev_ind; [cbn in hlen; lia|].
    rw rev_app_distr /=.
    destruct d as [na [b|] ty sd]; cbn in hb; [discriminate|].
    constructor. apply ih; [assumption|].
    cbn in hlen. rw length_app /= in hlen. lia.
Qed.

(* Telescope and [ctx_inst] lemmas needed for the predicate-spine
   construction, using typed substitution. *)

Lemma eq_decl_upto_names_body {d d'} :
  eq_decl_upto_names d d' -> decl_body d = decl_body d'.
Proof. now destruct 1. Qed.

Lemma eq_decl_upto_names_type {d d'} :
  eq_decl_upto_names d d' -> decl_type d = decl_type d'.
Proof. now destruct 1. Qed.

(** Inversion of [eq_context_upto_names] on a cons, without [depelim] naming
    the pieces. *)
Lemma eq_context_upto_names_cons_r {Δ : context} {d Δ'} :
  eq_context_upto_names Δ (d :: Δ') ->
  ∑ d0 Δ0, ((Δ = d0 :: Δ0) × eq_decl_upto_names d0 d × eq_context_upto_names Δ0 Δ')%type.
Proof.
  intro h. depelim h.
  eexists; eexists; split; [reflexivity|]. split; assumption.
Qed.

Lemma eq_context_upto_names_subst_telescope s k {Δ Δ'} :
  eq_context_upto_names Δ Δ' ->
  eq_context_upto_names (subst_telescope s k Δ) (subst_telescope s k Δ').
Proof.
  induction 1 as [|d d' Δ0 Δ0' r h ih] in k |- *; [constructor|].
  rw !subst_telescope_cons.
  constructor; [|apply ih].
  destruct r; cbn; now constructor.
Qed.

Lemma eq_context_upto_names_to_extended_list_k {Δ Δ'} k :
  eq_context_upto_names Δ Δ' ->
  to_extended_list_k Δ k = to_extended_list_k Δ' k.
Proof.
  intro h. rw /to_extended_list_k !reln_alt_eq.
  f_equal. f_equal.
  induction h as [|d d' Δ0 Δ0' r hr ih] in k |- *; [reflexivity|].
  destruct r; cbn.
  - f_equal. apply ih.
  - apply ih.
Qed.

Section Alpha.
Context {cf : checker_flags} {gc : GuardChecker}.
Context {Σ : global_env_ext}.

Lemma ctx_inst_alpha {Γ args Δ Δ'} :
  eq_context_upto_names Δ Δ' ->
  ctx_inst (typing Σ) Γ args Δ ->
  ctx_inst (typing Σ) Γ args Δ'.
Proof using Type.
  intros e c. induction c in Δ', e |- *; depelim e;
    try match goal with H : eq_decl_upto_names _ _ |- _ => depelim H end.
  - constructor.
  - constructor; [assumption|].
    apply IHc. now apply eq_context_upto_names_subst_telescope.
  - constructor.
    apply IHc. now apply eq_context_upto_names_subst_telescope.
Qed.

Lemma context_subst_alpha {Δ Δ' args s} :
  eq_context_upto_names Δ Δ' ->
  context_subst Δ args s ->
  context_subst Δ' args s.
Proof using Type.
  intros e c. induction c in Δ', e |- *; depelim e;
    try match goal with H : eq_decl_upto_names _ _ |- _ => depelim H end.
  - constructor.
  - constructor. now apply IHc.
  - constructor. now apply IHc.
Qed.

Lemma ctx_inst_app {Γ args Δ} (ci : ctx_inst (typing Σ) Γ args Δ) :
  forall Δ' args', ctx_inst (typing Σ) Γ args'
    (subst_telescope (ctx_inst_sub ci) 0 Δ') ->
  ctx_inst (typing Σ) Γ (args ++ args') (Δ ++ Δ').
Proof using Type.
  induction ci; intros Δ' args' hc; cbn in *.
  - now rw subst_telescope_empty in hc.
  - constructor; [exact t0|]. rw subst_telescope_app.
    apply IHci. rw subst_app_telescope in hc.
    rw ctx_inst_subst_length subst_telescope_length Nat.add_0_r in hc.
    now rw Nat.add_0_r.
  - constructor. rw subst_telescope_app.
    apply IHci. rw subst_app_telescope in hc.
    rw ctx_inst_subst_length subst_telescope_length Nat.add_0_r in hc.
    now rw Nat.add_0_r.
Qed.

End Alpha.

(* ========================================================================== *)
(** * 6. The type of the [as] binder of the case predicate                    *)
(* ========================================================================== *)

(** A smashed context is an assumption context. *)
Lemma assumption_context_subst_ctx s k G :
  assumption_context G -> assumption_context (subst_context s k G).
Proof.
  induction 1 as [|na t G ass ih].
  - constructor.
  - rw subst_context_snoc. cbn. now constructor.
Qed.

Lemma assumption_context_app_vass G na sd t :
  assumption_context G -> assumption_context (G ++ [vass na sd t]).
Proof. induction 1; cbn; now repeat constructor. Qed.

Lemma assumption_context_smash_gen G D :
  assumption_context G -> assumption_context (smash_context G D).
Proof.
  induction D as [|[na [b|] ty sd] D ih] in G |- *; cbn; auto.
  - intro ass. apply ih. now apply assumption_context_subst_ctx.
  - intro ass. apply ih. now apply assumption_context_app_vass.
Qed.

Lemma assumption_context_smash_nil D : assumption_context (smash_context [] D).
Proof. apply assumption_context_smash_gen. constructor. Qed.

(** De Bruijn indices below the cut are untouched by a substitution. *)
Lemma map_subst_to_extended_list_k_lt s (Δ : context) k k' :
  #|Δ| + k <= k' ->
  map (subst s k') (to_extended_list_k Δ k) = to_extended_list_k Δ k.
Proof.
  intro hk.
  pose proof (to_extended_list_k_spec Δ k) as h.
  revert h. generalize (to_extended_list_k Δ k) as l.
  induction l as [|x l ih]; cbn; [reflexivity|].
  intro h. depelim h. destruct H as [n [-> [h1 h2]]].
  rw subst_rel_lt; [lia|]. f_equal. now apply ih.
Qed.

(** The type of the [as] binder of [ind_predicate_context] is the inductive
    applied to the [to_extended_list] of the smashed parameters and of the
    expanded index context.  Substituting the parameter instance for the first
    half and the index instance for the second returns the type of the
    scrutinee.  Upstream this computation is buried inside
    [PCUICInductives.arity_spine_case_predicate]. *)
Lemma case_predicate_head_subst {ind u pars indices sind} {Δpar Δidx : context} :
  context_assumptions Δpar = #|pars| ->
  context_subst (subst_context (List.rev pars) 0 (subst_instance u Δidx)) indices sind ->
  subst0 sind
    (subst (List.rev pars) #|Δidx|
       (tInd ind u (to_extended_list (smash_context [] Δpar ,,, Δidx))))
  = tInd ind u (pars ++ indices).
Proof.
  intros hpars csidx.
  pose proof (context_subst_length csidx) as hlen.
  rw subst_context_length subst_instance_length in hlen.
  cbn.
  f_equal.
  rw /to_extended_list to_extended_list_k_app_ctx.
  rw to_extended_list_k_lift !map_app. f_equal.
  - (* the parameters *)
    transitivity (map (subst0 (List.rev pars)) (to_extended_list_k (smash_context [] Δpar) 0)).
    + rw !map_map_compose. apply map_ext => x.
      rw -(commut_lift_subst_rec _ _ _ 0 0) //=.
      exact (simpl_subst_k sind _ 0 #|Δidx| hlen).
    + exact (context_subst_subst_to_extended_list_k
               (context_subst_assumption_context (smash_context [] Δpar) pars
                  (assumption_context_smash_nil Δpar)
                  (eq_trans (smash_context_length [] Δpar) hpars))).
  - (* the indices *)
    rw (map_subst_to_extended_list_k_lt _ _ 0 #|Δidx|); [lia|].
    rw -(context_subst_subst_to_extended_list_k csidx).
    now rw to_extended_list_k_subst
      PCUICLiftSubst.map_subst_instance_to_extended_list_k.
Qed.

(* ========================================================================== *)
(** * 7. The case predicate context, split in two                             *)
(* ========================================================================== *)

(** [inst_case_context] of [ind_predicate_context] is the instantiated index
    context with the [as] binder on top; this is just unfolding, but the
    substitution level of the [as] binder has to be computed. *)
Lemma inst_case_ind_predicate_context (ind : inductive) mdecl idecl pars u :
  inst_case_context pars u (ind_predicate_context ind mdecl idecl) =
  vass {| binder_name := nNamed (ind_name idecl);
          binder_relevance := ind_relevance idecl |}
       idecl.(ind_sort)@[u]
       (subst (List.rev pars) #|expand_lets_ctx (ind_params mdecl) (ind_indices idecl)|
          (subst_instance u
             (tInd ind (abstract_instance (ind_universes mdecl))
                (to_extended_list
                   (smash_context [] (ind_params mdecl)
                    ,,, expand_lets_ctx (ind_params mdecl) (ind_indices idecl))))))
  :: subst_context (List.rev pars) 0
       (subst_instance u (expand_lets_ctx (ind_params mdecl) (ind_indices idecl))).
Proof.
  rw /inst_case_context /ind_predicate_context /=.
  rw subst_context_snoc /snoc /subst_decl /map_decl /=.
  now rw subst_instance_length Nat.add_0_r.
Qed.

(* ========================================================================== *)
(** * 8. The hypothesis of [PCUICValidityCase.v], discharged                  *)
(* ========================================================================== *)

Section CasePredicate.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.
Context {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The strengthened form: besides the substitution, the SPLIT of the predicate
    context into its index block and the scrutinee's declaration, and the
    identity that makes that declaration's type, under the index substitution,
    the type the ambient judgement gives the scrutinee.  A consumer that has to
    put a CONVERSION at that entry needs the identity, since the entry's type is
    the index of the conversion the relation prescribes; the [spine_subst] alone
    only records that the scrutinee is typed there. *)
Lemma predicate_spine_subst_split {Γ ci p indices mdecl idecl} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  wf_local Σ Γ ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  wf_predicate mdecl idecl p ->
  consistent_instance_ext Σ mdecl.(ind_universes) p.(puinst) ->
  wf_local Σ (Γ ,,, predctx) ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
  ctx_inst (typing Σ) Γ (p.(pparams) ++ indices)
    (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
  ∑ (na : aname) (sd : sort) (ty : term) (Δidx : context) (sind : list term),
    (predctx = Δidx ,, vass na sd ty)
    × context_subst Δidx indices sind
    × ctx_inst (typing Σ) Γ indices (List.rev Δidx)
    × subslet Σ Γ sind Δidx
    × eq_context_upto_names Δidx
        (subst_context (List.rev p.(pparams)) 0
           (subst_instance p.(puinst)
              (expand_lets_ctx (ind_params mdecl) (ind_indices idecl))))
    × (subst0 sind ty
       = tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)).
Proof using wfΣ gc gcc positivity_stable.
  intros predctx.
  intros wfΓ isdecl wfpred cu wfpctx convpctx indinst.
  pose proof wfpctx as wfpctx0.
  (* the declaration has as many parameters as the predicate carries *)
  assert (hnp : context_assumptions (ind_params mdecl) = #|p.(pparams)|).
  { rw (onNpars (on_declared_inductive isdecl).1). symmetry. exact (proj1 wfpred). }
  (* [predctx] is the instantiated [ind_predicate_context] up to binder names *)
  assert (halpha : eq_context_upto_names predctx
    (inst_case_context p.(pparams) p.(puinst)
       (ind_predicate_context ci.(ci_ind) mdecl idecl))).
  { unfold predctx. rw (case_predicate_context_eq convpctx).
    unfold inst_case_predicate_context.
    now apply inst_case_context_alpha. }
  rw inst_case_ind_predicate_context in halpha.
  clearbody predctx.
  apply eq_context_upto_names_cons_r in halpha as [D [Δidx [-> [hD hidx]]]].
  (* [D] is the [as] binder: an assumption, at the type of the scrutinee *)
  pose proof (eq_decl_upto_names_body hD) as hDb.
  pose proof (eq_decl_upto_names_type hD) as hDt.
  destruct D as [na [b|] ty sd]; cbn in hDb, hDt; [discriminate|]. subst ty.
  (* the index part of the predicate context is well formed *)
  apply All_local_env_tip in wfpctx as [wfΓΔ _].
  (* split the [ctx_inst] premise into its parameter and index halves *)
  unfold ind_telescope in indinst.
  rw subst_instance_app_ctx /app_context rev_app_distr in indinst.
  assert (hca : context_assumptions
                  (List.rev (subst_instance p.(puinst) (ind_params mdecl)))
                = #|p.(pparams)|).
  { rw context_assumptions_rev -hnp. len. }
  destruct (ctx_inst_app_split hca indinst) as [sparams [hsub codom]].
  apply make_context_subst_spec in hsub. rw List.rev_involutive in hsub.
  rw subst_telescope_subst_context in codom.
  (* push the parameter substitution through [expand_lets_ctx] *)
  assert (hcapars : context_assumptions (subst_instance p.(puinst) (ind_params mdecl))
                    = #|List.rev p.(pparams)|).
  { rw List.length_rev -hnp. len. }
  assert (heq : subst_context sparams 0 (subst_instance p.(puinst) (ind_indices idecl)) =
    subst_context (List.rev p.(pparams)) 0
      (subst_instance p.(puinst)
         (expand_lets_ctx (ind_params mdecl) (ind_indices idecl)))).
  { rw (context_subst_subst_extended_subst _ _ _ hsub).
    rw (subst_context_map_subst_expand_lets _ _ _ hcapars).
    now rw subst_instance_expand_lets_ctx. }
  rw heq in codom.
  (* transport to the binder names of [predctx] and read off the index spine *)
  assert (hidx' : eq_context_upto_names
    (subst_context (List.rev p.(pparams)) 0
       (subst_instance p.(puinst)
          (expand_lets_ctx (ind_params mdecl) (ind_indices idecl)))) Δidx)
    by (now symmetry).
  apply (ctx_inst_alpha (All2_rev _ _ _ _ _ hidx')) in codom.
  pose (sind := ctx_inst_sub codom).
  pose proof (csind := ctx_inst_context_subst codom).
  pose proof (subind := ctx_inst_subslet wfΓΔ codom).
  (* the type of the [as] binder, under the index substitution *)
  assert (hty : subst0 sind
    (subst (List.rev p.(pparams))
       #|expand_lets_ctx (ind_params mdecl) (ind_indices idecl)|
       (subst_instance p.(puinst)
          (tInd ci.(ci_ind) (abstract_instance (ind_universes mdecl))
             (to_extended_list
                (smash_context [] (ind_params mdecl)
                 ,,, expand_lets_ctx (ind_params mdecl) (ind_indices idecl))))))
    = tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)).
  { cbn -[subst_instance_instance]. rw /to_extended_list
      PCUICUnivSubst.map_subst_instance_to_extended_list_k.
    cbn [subst_instance subst_instance_constr].
    (* [subst_instance_id_mdecl] is stated with the class projection, which the
       [cbn] above has already unfolded, so it is folded back by hand. *)
    assert (huid : subst_instance_instance p.(puinst)
              (Instance.of_level_instance (abstract_instance (ind_universes mdecl)))
              = p.(puinst))
      by exact (subst_instance_id_mdecl Σ p.(puinst) mdecl cu).
    rw huid.
    apply case_predicate_head_subst; [exact hnp|].
    eapply context_subst_alpha; [exact hidx|exact csind]. }
  refine (na; (sd; (_; (Δidx; (sind; _))))).
  split; [reflexivity|]. split; [exact csind|]. split; [exact codom|]. split; [exact subind|].
  split; [exact hidx|]. exact hty.
Qed.

Lemma case_predicate_spine_subst_split {Γ ci p c indices ps mdecl idecl} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  wf_local Σ Γ ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
                       mdecl idecl indices predctx ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  ∑ (na : aname) (sd : sort) (ty : term) (Δidx : context) (sind : list term),
    (predctx = Δidx ,, vass na sd ty)
    × context_subst Δidx indices sind
    × ctx_inst (typing Σ) Γ indices (List.rev Δidx)
    × subslet Σ Γ sind Δidx
    × eq_context_upto_names Δidx
        (subst_context (List.rev p.(pparams)) 0
           (subst_instance p.(puinst)
              (expand_lets_ctx (ind_params mdecl) (ind_indices idecl))))
    × (subst0 sind ty
       = tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)).
Proof using wfΣ gc gcc positivity_stable.
  intros predctx hwΓ declared side typed.
  destruct side.
  eapply predicate_spine_subst_split; eassumption.
Qed.

(** The motive argument walk can be constructed before a complete case
    judgement: elimination constraints and branch typing are not needed. *)
Lemma predicate_ctx_inst {Γ ci p c indices md id} :
  wf_local Σ Γ -> declared_inductive Σ ci.(ci_ind) md id ->
  wf_predicate md id p ->
  consistent_instance_ext Σ md.(ind_universes) p.(puinst) ->
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id) ->
  ctx_inst (typing Σ) Γ (p.(pparams) ++ indices) (List.rev (ind_telescope md id p.(puinst))) ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  ctx_inst (typing Σ) Γ (indices ++ [c])
    (List.rev (case_predicate_context ci.(ci_ind) md id p)).
Proof using wfΣ gc gcc positivity_stable.
  intros hw hd pred instance hwPredicate cache arguments hc.
  destruct (predicate_spine_subst_split hw hd pred instance hwPredicate cache arguments)
    as [na [sd [ty [Δ [s [he [hcs [hci [hs [ha hty]]]]]]]]]].
  rw he. cbn. eapply ctx_inst_app with (ci := hci).
  pose proof (context_subst_fun hcs (ctx_inst_context_subst hci)) as es.
  rw -es subst_telescope_cons. cbn.
  constructor; [now rw hty|constructor].
Qed.

Lemma case_predicate_ctx_inst {Γ ci p c indices ps md id} :
  wf_local Σ Γ -> declared_inductive Σ ci.(ci_ind) md id ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices
    (case_predicate_context ci.(ci_ind) md id p) ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  ctx_inst (typing Σ) Γ (indices ++ [c])
    (List.rev (case_predicate_context ci.(ci_ind) md id p)).
Proof using wfΣ gc gcc positivity_stable.
  intros hw hd hside hc.
  destruct (case_predicate_spine_subst_split hw hd hside hc)
    as [na [sd [ty [Δ [s [he [hcs [hci [hs [ha hty]]]]]]]]]].
  rw he. cbn. eapply ctx_inst_app with (ci := hci).
  pose proof (context_subst_fun hcs (ctx_inst_context_subst hci)) as es.
  rw -es subst_telescope_cons. cbn.
  constructor; [now rw hty|constructor].
Qed.

End CasePredicate.

End AbstractPositivity.

Set Default Goal Selector "!".
