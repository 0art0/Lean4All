(* Distributed under the terms of the MIT license. *)
(** The branch type's arguments instantiate the predicate context as a
   [spine_subst]. The proof substitutes the branch variables, lifted
   parameters, and inductive bodies into the declaration; the parameter,
   index, and argument telescopes are assumed let-free. Longer notes:
   [proof-commentary.md#pcuicbranchspine]. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec PCUICCases
     PCUICValidity PCUICValidityFull PCUICInduction PCUICSubslet PCUICSubstitution
     PCUICUnivSubstitutionTyp PCUICClosedTyp PCUICWeakeningEnvTyp PCUICWeakeningEnv
     PCUICUnivSubstitutionConv PCUICContextSubst PCUICCasePredicate PCUICSigmaCalculus
     PCUICValidityCase PCUICValidityCtor PCUICProjTypeValid PCUICWeakeningTyp
     PCUICClosed PCUICInstConv PCUICConstructSpine PCUICIndSpine PCUICEquality PCUICRenameTyp PCUICRenameConv PCUICWeakeningConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainProdInj.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(** A context's own variables undo a lift of the substitution below them. *)
Lemma subst_idsn_lift_cancel m (s : list term) Y :
  closedn (m + #|s|) Y ->
  subst0 (idsn m) (subst (map (lift0 m) s) m Y) = subst s m Y.
Proof.
  intro hcl.
  assert (pt : forall x, x < m + #|s| ->
    subst0 (idsn m) (subst (map (lift0 m) s) m (tRel x)) = subst s m (tRel x)).
  { intros x hx. destruct (Nat.ltb_spec x m) as [hlt|hge].
    - rw (subst_rel_lt _ x m hlt) (subst_rel_lt _ x m hlt).
      cbn. rw Nat.sub_0_r nth_error_idsn_Some //.
    - cbn. destruct (Nat.leb_spec m x); [|lia].
      rw nth_error_map.
      destruct (nth_error s (x - m)) as [t|] eqn:hn.
      2:{ apply nth_error_None in hn. lia. }
      cbn. rw simpl_lift; try lia.
      rw -(simpl_lift t m 0 m 0); try lia.
      exact (simpl_subst_k (idsn m) (lift0 m t) 0 m (eq_sym (idsn_length m))). }
  rw !subst_inst inst_assoc.
  apply (inst_ext_closed _ _ (m + #|s|)); [|exact hcl].
  intros x hx. specialize (pt x hx). rw !subst_inst inst_assoc in pt.
  exact pt.
Qed.

Lemma extended_subst_assumption_context (Δ : context) k :
  assumption_context Δ -> extended_subst Δ k = map (lift0 k) (idsn #|Δ|).
Proof.
  intro hass. induction hass as [|na t Δ h ih] in k |- *; [reflexivity|].
  cbn [extended_subst decl_body vass length].
  rw ih -idsn_cons_lift /= map_map_compose. f_equal.
  - f_equal; lia.
  - apply map_ext => x. rw simpl_lift; try lia. f_equal. lia.
Qed.

Lemma lift_inst_case_context m pars u (Ξ : context) :
  closedn_ctx #|pars| Ξ ->
  lift_context m 0 (inst_case_context pars u Ξ) = inst_case_context (map (lift0 m) pars) u Ξ.
Proof.
  intro hcl. rw /inst_case_context distr_lift_subst_context List.length_rev Nat.add_0_r.
  rw closed_ctx_lift ?closedn_subst_instance_context // map_rev //.
Qed.

Section BranchSpine.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Lifting the case predicate context lifts the predicate's parameters. *)
Lemma lift_case_predicate_context {ind mdecl idecl p} m :
  declared_inductive Σ ind mdecl idecl -> wf_predicate mdecl idecl p ->
  lift_context m 0 (case_predicate_context ind mdecl idecl p) =
  case_predicate_context_gen ind mdecl idecl (map (lift0 m) p.(pparams)) p.(puinst)
    (forget_types p.(pcontext)).
Proof.
  intros decli wfp.
  rw /case_predicate_context /case_predicate_context_gen /pre_case_predicate_context_gen.
  rw -rename_context_lift_context rename_context_set_binder_name.
  { rw inst_case_context_length ind_predicate_context_length.
    destruct wfp as [_ h]. apply Forall2_length in h. cbn in h. exact h. }
  rw rename_context_lift_context lift_inst_case_context //.
  rw (proj1 wfp) (declared_minductive_ind_npars decli).
  eapply PCUICClosed.closed_ind_predicate_context; tea.
  eapply (declared_minductive_closed (Σ := Σ)). exact (proj1 decli).
Qed.

(** A substitution the declaration types, instantiated and substituted. *)
Lemma subslet_decl_subst {Γ mind mdecl v σ} (Θ : context) :
  lookup_env Σ.1 mind = Some (InductiveDecl mdecl) ->
  consistent_instance_ext Σ (ind_universes mdecl) v ->
  wf_local Σ Γ ->
  subslet Σ Γ σ (Θ@[v]) ->
  forall (Δ : context) s,
    subslet (Σ.1, ind_universes mdecl) Θ s Δ ->
    subslet Σ Γ (map (subst0 σ) (subst_instance v s)) (subst_context σ 0 (Δ@[v])).
Proof.
  intros look cv wfΓ hsl Δ s hs.
  induction hs as [|Δ s na t T hs ih hty|Δ s na b T hs ih hty].
  - constructor.
  - pose proof (elen := subslet_length hs).
    cbn [subst_instance subst_instance_context subst_instance_list map_context map List.map].
    rw !subst_context_snoc0. rw !length_map.
    assert (eb : forall x, subst0 σ ((subst0 s x)@[v])
                   = subst0 (map (subst0 σ) (subst_instance v s)) (subst σ #|Δ| (x@[v]))).
    { intros x. rw subst_instance_subst (distr_subst σ (subst_instance v s)).
      rw Nat.add_0_r. now rw length_map elen. }
    cbn [subst_decl map_decl].
    constructor; [exact ih|].
    cbn. rw -(eb T). exact (decl_term_typed_subst Θ look cv wfΓ hty hsl).
  - pose proof (elen := subslet_length hs).
    cbn [subst_instance subst_instance_context map_context map List.map].
    rw !subst_context_snoc0. rw !length_map.
    assert (eb : forall x, subst0 σ ((subst0 s x)@[v])
                   = subst0 (map (subst0 σ) (subst_instance v s)) (subst σ #|Δ| (x@[v]))).
    { intros x. rw subst_instance_subst (distr_subst σ (subst_instance v s)).
      rw Nat.add_0_r. now rw length_map elen. }
    cbn [subst_instance subst_instance_list List.map map subst_decl map_decl].
    rw (eb b).
    constructor; [exact ih|].
    cbn. rw -(eb b) -(eb T). exact (decl_term_typed_subst Θ look cv wfΓ hty hsl).
Qed.

(** Applying a term typed at a let-free telescope to a spine of it. *)
Lemma type_mkApps_telescope {Γ Δ f C args s} :
  Σ ;;; Γ |- f : it_mkProd_or_LetIn Δ C ->
  assumption_context Δ ->
  context_subst Δ args s ->
  subslet Σ Γ s Δ ->
  Σ ;;; Γ |- mkApps f args : subst0 s C.
Proof.
  revert f C args s.
  induction Δ using ctx_length_rev_ind; intros f C args sub hf hass cs subsl.
  - depelim cs. cbn in hf |- *. now rw subst_empty.
  - rename Γ0 into Δ. rename X into IH.
    apply subslet_app_inv in subsl as [subsld subsl'].
    apply context_subst_app in cs as [cs cs'].
    rw it_mkProd_or_LetIn_app /= /mkProd_or_LetIn /= in hf.
    destruct d as [na [b|] ty].
    { exfalso. apply assumption_context_app in hass as [_ h]. depelim h. }
    cbn in hf, cs, cs', subsld |- *.
    depelim subsld. depelim subsld. rw subst_empty in t0.
    destruct args as [|a args].
    { exfalso. depelim cs'. now destruct args. }
    cbn in cs, cs'.
    depelim cs'. depelim cs'.
    cbn in H. noconf H. rw H0 in H1. noconf H1.
    rw H0 in cs subsl'.
    destruct (validity_mod (validity_global_of (wfΣ := wfΣ)) hf) as (_ & sP & hP & _).
    cbn in hP.
    pose proof (happ := type_App Σ Γ f na ty (it_mkProd_or_LetIn Δ C) sP a hP hf t0).
    cbn [mkApps]. rw /subst1 subst_it_mkProd_or_LetIn /= in happ.
    assert (hass' : assumption_context (subst_context [a] 0 Δ)).
    { apply assumption_context_subst_ctx.
      apply assumption_context_app in hass as [h _]. exact h. }
    specialize (IH (subst_context [a] 0 Δ) ltac:(len; lia) _ _ _ _ happ hass' cs subsl').
    assert (esub : sub = firstn #|Δ| sub ++ [a]) by (rw -H0 firstn_skipn //).
    rw esub subst_app_simpl /=.
    assert (hl : #|firstn #|Δ| sub| = #|Δ|).
    { pose proof (h := context_subst_length cs). len in h. lia. }
    rw hl. rw Nat.add_0_r in IH. exact IH.
Qed.

(** The spine a branch type applies the predicate to: the constructor's
    declared indices, instantiated by the parameters and by the
    constructor's own arguments, and the constructor applied to both.
    Naming them is what lets a caller compare the spines of two branches,
    which the existential form of [branch_type_spine_subst] hid. *)
Definition branch_index_subst ind mdecl cdecl (p : predicate term) : list term :=
  (idsn #|cstr_args cdecl| ++ List.rev (map (lift0 #|cstr_args cdecl|) p.(pparams)))
    ++ inds (inductive_mind ind) p.(puinst) (ind_bodies mdecl).

Definition branch_indices ind mdecl cdecl (p : predicate term) : list term :=
  map (fun t => subst0 (branch_index_subst ind mdecl cdecl p) t@[p.(puinst)])
    (cstr_indices cdecl).

Definition branch_ctor ind k cdecl (p : predicate term) : term :=
  mkApps (tConstruct ind k p.(puinst))
    (map (lift0 #|cstr_args cdecl|) p.(pparams) ++ to_extended_list (cstr_args cdecl)).

Section OneBranch.
Context {Γ : context} {ci : case_info} {mdecl : mutual_inductive_body}
  {idecl : one_inductive_body} {cdecl : constructor_body} {p : predicate term}
  {ps : sort} {indices : list term} {k : nat} {br : branch term}.
Context (hass : assumption_context (ind_params mdecl ,,, ind_indices idecl))
  (hargs : assumption_context (cstr_args cdecl))
  (declc : declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl)
  (hside : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
             indices (case_predicate_context ci.(ci_ind) mdecl idecl p))
  (wb : wf_branch cdecl br)
  (halpha : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl)).

Let m := #|cstr_args cdecl|.
Let Ξb := case_branch_context ci.(ci_ind) mdecl p (forget_types (bcontext br)) cdecl.
Let σ := (idsn m ++ List.rev (map (lift0 m) p.(pparams)))
           ++ inds (inductive_mind ci.(ci_ind)) p.(puinst) (ind_bodies mdecl).
Let idx := map (fun t => subst0 σ (t@[p.(puinst)])) (cstr_indices cdecl).

Lemma branch_npars : #|p.(pparams)| = #|ind_params mdecl|.
Proof.
  pose proof (hside0 := hside). destruct hside0 as [_ wfpred].
  destruct (assumption_context_app _ _ hass) as [_ hassp].
  rw (proj1 wfpred) -(onNpars (on_declared_inductive declc.p1).1).
  exact (assumption_context_len hassp).
Qed.

Lemma branch_ctx_eq : Ξb = inst_case_context p.(pparams) p.(puinst) br.(bcontext).
Proof. exact (case_branch_context_eq halpha). Qed.

Lemma branch_ctx_length : #|Ξb| = m.
Proof. rw branch_ctx_eq inst_case_context_length. exact (wf_branch_length wb). Qed.

Lemma branch_ctx_assumption : assumption_context Ξb.
Proof.
  destruct (assumption_context_app _ _ hass) as [_ hassp].
  rw branch_ctx_eq. apply assumption_context_subst_ctx.
  apply assumption_context_subst_instance.
  apply (assumption_context_alpha (eq_context_upto_names_sym halpha)).
  rw /cstr_branch_context (expand_lets_ctx_assumption_context _ _ hassp).
  apply assumption_context_subst_ctx. exact hargs.
Qed.

(** The case's parameters instantiate the parameter telescope. *)
Lemma branch_params_subslet :
  subslet Σ Γ (List.rev p.(pparams)) ((ind_params mdecl)@[p.(puinst)]).
Proof.
  pose proof (hside0 := hside).
  destruct hside0 as [_ wfpred cu wfpctx _ _ _ indinst _ _ _].
  pose proof (wfΓ := wfpctx). apply All_local_env_app_inv in wfΓ as [wfΓ _].
  pose proof (wfΞ := ind_params_indices_wf_local declc.p1).
  pose proof (wfall := ind_telescope_wf_local declc.p1 cu wfΞ wfΓ).
  destruct (ctx_inst_spine_subst wfall indinst) as [s0 [_ _ cs sub]].
  rw (context_subst_assumption_rev
             (assumption_context_subst_instance _ _ hass) cs) in sub.
  rw List.rev_app_distr subst_instance_app_ctx in sub.
  apply subslet_app_inv in sub as [sub _].
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  assert (hnp : #|pparams p| = #|ind_params mdecl|).
  { rw (proj1 wfpred) -(onNpars (on_declared_inductive declc.p1).1).
    exact (assumption_context_len hassp). }
  assert (hli : #|indices| = #|ind_indices idecl|).
  { pose proof (h := ctx_inst_length indinst).
    rw context_assumptions_rev context_assumptions_subst_instance
      context_assumptions_app length_app (assumption_context_len hassi)
      (assumption_context_len hassp) hnp in h. lia. }
  rw subst_instance_length skipn_all_app_eq in sub; [len|exact sub].
Qed.

(** The branch context supplies a substitution for the declaration's
    context: its own variables, the lifted parameters and the bodies. *)
Lemma branch_decl_subslet :
  wf_local Σ (Γ ,,, Ξb) ->
  subslet Σ (Γ ,,, Ξb) σ
    ((arities_context (ind_bodies mdecl) ,,, ind_params mdecl ,,, cstr_args cdecl)
       @[p.(puinst)]).
Proof.
  intro wfΓ'.
  pose proof (hside0 := hside).
  destruct hside0 as [_ wfpred cu _ _ _ _ _ _ _ _].
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  pose proof (hnp := branch_npars).
  pose proof (hlenΞ := branch_ctx_length).
  pose proof (hassΞ := branch_ctx_assumption).
  assert (hclp : closed_ctx (ind_params mdecl))
    by exact (declared_inductive_closed_params declc.p1).
  (* the outer block: the lifted parameters and the bodies *)
  pose proof (hpars := subslet_lift Γ Ξb _ _ wfΓ' branch_params_subslet).
  rw hlenΞ closed_ctx_lift in hpars.
  { rw closedn_subst_instance_context. exact hclp. }
  pose proof (hinds := subslet_inds declc.p1 cu).
  pose proof (hinds' := subslet_weaken_ctx (Γ := Γ ,,, Ξb) wfΓ' hinds).
  cbn in hinds'.
  assert (houter : subslet Σ (Γ ,,, Ξb)
            (List.rev (map (lift0 m) p.(pparams))
               ++ inds (inductive_mind ci) (puinst p) (ind_bodies mdecl))
            ((arities_context (ind_bodies mdecl) ,,, ind_params mdecl)@[p.(puinst)])).
  { rw subst_instance_app_ctx. apply subslet_app; [|exact hinds'].
    rw closed_ctx_subst.
    { rw closedn_subst_instance_context. exact hclp. }
    rw -map_rev. exact hpars. }
  (* the inner block: the branch context's own variables *)
  pose proof (hvars := subslet_extended_subst Γ Ξb wfΓ').
  rw (smash_context_assumption_context _ hassΞ) (assumption_context_len hassΞ) hlenΞ
    (extended_subst_assumption_context _ _ hassΞ) hlenΞ in hvars.
  cbn [List.app] in hvars.
  replace (map (lift0 0) (idsn m)) with (idsn m) in hvars
    by (rw -{1}(map_id (idsn m)); apply map_ext => x; now rw lift0_id).
  rw /σ -app_assoc subst_instance_app_ctx. apply subslet_app; [|exact houter].
  assert (hclb : closedn_ctx #|pparams p| (cstr_branch_context ci mdecl cdecl)).
  { rw (proj1 wfpred). exact (closed_cstr_branch_context_npars declc). }
  rw branch_ctx_eq in hvars. rw -{1}branch_ctx_eq in hvars.
  eapply subslet_eq_context_alpha; [|exact hvars].
  rw -map_rev subst_app_context length_map List.length_rev hnp.
  rw map_rev (cstr_args_branch_context (map (lift0 m) (pparams p)) declc cu hassp).
  rw -(lift_inst_case_context m (pparams p) (puinst p) _ hclb).
  apply eq_context_upto_names_fold. apply inst_case_context_alpha. exact halpha.
Qed.

(** The declared parameter variables, at the branch's substitution, are the
    lifted parameters. *)
Lemma branch_params_image :
  map (fun x => subst0 σ x@[p.(puinst)]) (to_extended_list_k (ind_params mdecl) m)
  = map (lift0 m) p.(pparams).
Proof.
  destruct (assumption_context_app _ _ hass) as [_ hassp].
  pose proof (hnp := branch_npars).
  rw /m -{1}(Nat.add_0_r #|cstr_args cdecl|) to_extended_list_k_lift map_map_compose.
  transitivity (map (subst0 (List.rev (map (lift0 m) (pparams p))))
                  (to_extended_list_k (ind_params mdecl) 0)).
  2:{ apply context_subst_subst_to_extended_list_k.
      apply (context_subst_assumption hassp). len. }
  apply map_ext_in => x hin.
  pose proof (to_extended_list_k_spec (ind_params mdecl) 0) as hspec.
  rw Forall_forall in hspec. destruct (hspec x hin) as [n [-> [_ hn]]].
  rw /σ -app_assoc.
  replace ((lift0 #|cstr_args cdecl| (tRel n))@[puinst p]) with (lift0 #|idsn m| (tRel n))
    by (rw idsn_length; reflexivity).
  rw subst_app_lift_cancel subst_app_closed_cancel //.
  cbn. rw List.length_rev length_map hnp. apply Nat.ltb_lt. lia.
Qed.

Lemma branch_indices_subslet :
  wf_local Σ (Γ ,,, Ξb) ->
  subslet Σ (Γ ,,, Ξb) (List.rev (map (lift0 m) p.(pparams) ++ idx))
    ((ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)]).
Proof.
  intro wfΓ'.
  pose proof (hside0 := hside).
  destruct hside0 as [_ wfpred cu _ _ _ _ _ _ _ _].
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  assert (look : lookup_env Σ.1 (inductive_mind ci) = Some (InductiveDecl mdecl)).
  { pose proof (hd := declc.p1.p1). unshelve eapply declared_minductive_to_gen in hd; tea. }
  pose proof (wfΞ := ind_params_indices_wf_local declc.p1).
  destruct (cstr_concl_spine declc wfΞ hassp) as (σc & hcs & hsub).
  pose proof (h := subslet_decl_subst _ look cu wfΓ' (branch_decl_subslet wfΓ') _ _ hsub).
  assert (hcl : closed_ctx (ind_params mdecl ,,, ind_indices idecl))
    by exact (closed_wf_local (Σ := (Σ.1, ind_universes mdecl)) wfΣ wfΞ).
  rw closed_ctx_subst in h.
  { rw closedn_subst_instance_context. exact hcl. }
  rw (context_subst_assumption_rev hass hcs) in h.
  rw /subst_instance /subst_instance_list !map_rev map_map_compose map_app in h.
  rw branch_params_image in h. exact h.
Qed.

Lemma branch_ctor_typing :
  wf_local Σ (Γ ,,, Ξb) ->
  Σ ;;; Γ ,,, Ξb |- mkApps (tConstruct ci.(ci_ind) k p.(puinst))
                      (map (lift0 m) p.(pparams) ++ to_extended_list (cstr_args cdecl))
    : mkApps (tInd ci.(ci_ind) p.(puinst)) (map (lift0 m) p.(pparams) ++ idx).
Proof.
  intro wfΓ'.
  pose proof (hside0 := hside).
  destruct hside0 as [_ wfpred cu _ _ _ _ _ _ _ _].
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  pose proof (hnp := branch_npars).
  pose proof (hc := type_Construct Σ (Γ ,,, Ξb) ci k (puinst p) mdecl idecl cdecl wfΓ' declc cu).
  destruct (type_of_constructor_shape (u := puinst p) declc)
    as (Δc & l & ety & _ & hlenl & hfirst & eΔ & hskip).
  rw ety in hc.
  set (vals := map (lift0 m) (pparams p) ++ to_extended_list (cstr_args cdecl)).
  assert (hassΔ : assumption_context Δc).
  { rw eΔ. apply assumption_context_subst_ctx. apply assumption_context_subst_instance.
    apply assumption_context_app_inv; assumption. }
  assert (hlen : #|vals| = #|Δc|).
  { rw /vals eΔ; len. rw (assumption_context_len hargs) hnp. lia. }
  pose proof (cs := context_subst_assumption hassΔ hlen).
  assert (erev : List.rev vals = idsn m ++ List.rev (map (lift0 m) (pparams p))).
  { rw /vals List.rev_app_distr (rev_to_extended_list_idsn _ hargs). reflexivity. }
  assert (sub : subslet Σ (Γ ,,, Ξb) (List.rev vals) Δc).
  { pose proof (h := branch_decl_subslet wfΓ').
    rw -app_context_assoc subst_instance_app_ctx in h.
    apply subslet_app_inv in h as [_ h].
    rw /σ in h. rw subst_instance_length app_context_length in h.
    rw firstn_app_left in h; [len|].
    rw skipn_all_app_eq in h; [len|].
    rw eΔ erev. exact h. }
  pose proof (ht := type_mkApps_telescope hc hassΔ cs sub).
  rw subst_mkApps /= in ht.
  rw -(firstn_skipn (ind_npars mdecl) (map _ l)) (hfirst _ _ cs) (hskip _ _ cs) in ht.
  rw /vals firstn_app_left in ht.
  { rw length_map (proj1 wfpred). reflexivity. }
  rw erev in ht. exact ht.
Qed.

(** [idx] is the index list [case_branch_type] writes. *)
Lemma branch_indices_eq :
  map (subst (List.rev p.(pparams)) m)
    (map (expand_lets_k (ind_params mdecl)@[p.(puinst)] m)
       (map (subst (inds (inductive_mind ci.(ci_ind)) p.(puinst) (ind_bodies mdecl))
                   (#|ind_params mdecl| + m))
          (map (subst_instance p.(puinst)) (cstr_indices cdecl))))
  = idx.
Proof.
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  pose proof (hcl := declared_constructor_closed declc).
  move: hcl. rw /closed_constructor_body => /andb_and [/andb_and [_ hcli] _].
  pose proof (hside0 := hside). destruct hside0 as [_ wfpred].
  assert (hnp : #|pparams p| = #|ind_params mdecl|).
  { rw (proj1 wfpred) -(onNpars (on_declared_inductive declc.p1).1).
    exact (assumption_context_len hassp). }
  assert (einds : map (lift0 m) (inds (inductive_mind ci) (puinst p) (ind_bodies mdecl))
                  = inds (inductive_mind ci) (puinst p) (ind_bodies mdecl)).
  { pose proof (h := @closed_inds ci mdecl (puinst p)).
    rw -{2}(map_id (inds _ _ _)). apply All_map_eq.
    apply forallb_All in h. eapply All_impl; [exact h|].
    intros x hx. now apply lift_closed. }
  rw /idx !map_map_compose. apply map_ext_in => t hin.
  rw (expand_lets_k_assumption_context _ _ _
             (assumption_context_subst_instance _ _ hassp)).
  rw /σ -app_assoc subst_app_simpl idsn_length.
  rw -map_rev -einds -map_app.
  rw subst_idsn_lift_cancel.
  { rw closedn_subst_instance length_app List.length_rev hnp inds_length.
    move/forallb_All: hcli => hcli.
    apply All_Forall in hcli. rw Forall_forall in hcli.
    eapply closed_upwards; [exact (hcli t hin)|rw /m; lia]. }
  rw einds subst_app_simpl List.length_rev hnp. f_equal. f_equal. lia.
Qed.

End OneBranch.

Theorem branch_type_spine_subst {Γ ci mdecl idecl cdecl p ps indices k br ptm} :
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (cstr_args cdecl) ->
  declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl indices
    (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  wf_branch cdecl br ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  let cb := case_branch_type ci.(ci_ind) mdecl idecl p br ptm k cdecl in
  wf_local Σ (Γ ,,, cb.1) ->
  let args := branch_indices ci.(ci_ind) mdecl cdecl p
                ++ [branch_ctor ci.(ci_ind) k cdecl p] in
  ∑ s, (cb.2 = mkApps (lift0 #|cstr_args cdecl| ptm) args)
    × spine_subst (Σ := Σ) (Γ ,,, cb.1) args s
        (lift_context #|cstr_args cdecl| 0
           (case_predicate_context ci.(ci_ind) mdecl idecl p)).
Proof.
  intros hass hargs declc hside wb halpha cb wfΓ' args.
  rw /args /branch_indices /branch_index_subst /branch_ctor.
  pose proof (hside0 := hside).
  destruct hside0 as [eqnpars wfpred cu wfpctx convpctx allowelim elimrel indinst
                      notcofin noprojs indeq].
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  set (m := #|cstr_args cdecl|).
  set (idx := map (fun t => subst0 ((idsn m ++ List.rev (map (lift0 m) (pparams p)))
                     ++ inds (inductive_mind ci) (puinst p) (ind_bodies mdecl)) t@[puinst p])
                (cstr_indices cdecl)).
  set (ctor := mkApps (tConstruct ci k (puinst p))
                 (map (lift0 m) (pparams p) ++ to_extended_list (cstr_args cdecl))).
  set (p' := {| pparams := map (lift0 m) (pparams p); pindices := idx; puinst := puinst p;
                pcontext := pcontext p; preturn := preturn p |}).
  pose proof (hnp := branch_npars hass declc hside).
  pose proof (hsub := branch_indices_subslet hass hargs declc hside wb halpha wfΓ').
  pose proof (hct := branch_ctor_typing hass hargs declc hside wb halpha wfΓ').
  pose proof (wfΞ := ind_params_indices_wf_local declc.p1).
  pose proof (hlenΞ := branch_ctx_length (p := p) wb halpha).
  assert (hli : #|idx| = #|ind_indices idecl|).
  { rw /idx length_map (cstr_indices_length declc).
    exact (assumption_context_len hassi). }
  assert (hlen : #|map (lift0 m) (pparams p) ++ idx|
                 = context_assumptions (ind_params mdecl ,,, ind_indices idecl)).
  { rw (assumption_context_len hass) length_app length_map hnp hli. len. }
  (* the parameters and the constructor's indices instantiate the telescope *)
  pose proof (sp := ind_telescope_spine_subst declc.p1 cu wfΞ hass wfΓ' hsub hlen).
  pose proof (asp := arity_spine_it_mkProd_or_LetIn_sort (ind_sort_wf declc.p1 cu wfΓ') sp).
  assert (hlenu : #|map (lift0 m) (pparams p) ++ idx|
                  = context_assumptions ((ind_params mdecl ,,, ind_indices idecl)@[puinst p]))
    by (rw context_assumptions_subst_instance; exact hlen).
  pose proof (ctxi := arity_spine_ctx_inst _ hlenu asp).
  (* the case side conditions of the lifted predicate, in the branch context *)
  assert (wfp' : wf_predicate mdecl idecl p').
  { split; [rw /p' /= length_map; exact (proj1 wfpred)|exact (proj2 wfpred)]. }
  assert (epred : case_predicate_context ci mdecl idecl p'
                  = lift_context m 0 (case_predicate_context ci mdecl idecl p)).
  { rw (lift_case_predicate_context m declc.p1 wfpred). reflexivity. }
  assert (hside' : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ (Γ ,,, cb.1) ci p'
                     ps mdecl idecl idx (case_predicate_context ci mdecl idecl p')).
  { constructor; try assumption.
    - rw epred. replace m with #|cb.1| by exact hlenΞ.
      exact (weakening_wf_local wfpctx wfΓ').
    - reflexivity. }
  destruct (case_predicate_spine_subst (Γ ,,, cb.1) ci p' ctor idx ps mdecl idecl
              wfΓ' declc.p1 hside' hct) as [s hs].
  exists s. split.
  - rw /cb /case_branch_type /case_branch_type_gen /=.
    rw (branch_indices_eq hass declc hside). reflexivity.
  - rw -epred. exact hs.
Qed.

End BranchSpine.
