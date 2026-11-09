(* Distributed under the terms of the MIT license. *)
(** * Renaming global inductives: the syntax the typing rules compute

    Commutation of [nested_map_names f] with the constructions the typing and
    conversion rules compute from a declaration and a match: application
    spines, the predicate and branch contexts of a case, the branch types,
    the type of a match, iota, the projections of the irrelevant iota rule,
    and record eta.  Everything here is pure syntax. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICCases PCUICTyping
  PCUICCumulativitySpec.
From MetaRocq.PCUIC Require Import PCUICInductiveRenaming.
From MetaRocq.PCUIC Require Import PCUICInductiveRenamingFacts.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section Rename.
Context (f : kername -> kername).
Local Notation rn := (nested_map_names f).
Local Notation rnc := (nested_map_context f).
Local Notation rni := (nested_map_inductive f).

Lemma rename_context_cons d Γ : rnc (d :: Γ) = map_decl rn d :: rnc Γ.
Proof. reflexivity. Qed.

Lemma rename_context_assumptions Γ : context_assumptions (rnc Γ) = context_assumptions Γ.
Proof. apply context_assumptions_map. Qed.

Lemma rename_context_app Γ Δ : rnc (Γ ,,, Δ) = rnc Γ ,,, rnc Δ.
Proof. apply map_app. Qed.

Lemma rename_context_length Γ : #|rnc Γ| = #|Γ|.
Proof. apply length_map. Qed.

Lemma rename_mkProd_or_LetIn d s t :
  rn (mkProd_or_LetIn d s t) = mkProd_or_LetIn (map_decl rn d) s (rn t).
Proof. destruct d as [na [b|] A ds]; reflexivity. Qed.

Lemma rename_sort_of_prod_or_LetIn d s :
  sort_of_prod_or_LetIn (map_decl rn d) s = sort_of_prod_or_LetIn d s.
Proof. destruct d as [na [b|] A ds]; reflexivity. Qed.

Lemma rename_it_sort_of_prod Γ s : it_sort_of_prod (rnc Γ) s = it_sort_of_prod Γ s.
Proof.
  rewrite /it_sort_of_prod /nested_map_context /map_context.
  induction Γ in s |- *; cbn; [reflexivity|]. now rewrite rename_sort_of_prod_or_LetIn IHΓ.
Qed.

Lemma rename_it_mkProd_or_LetIn Γ s t :
  rn (it_mkProd_or_LetIn Γ s t) = it_mkProd_or_LetIn (rnc Γ) s (rn t).
Proof.
  rewrite /it_mkProd_or_LetIn /nested_map_context /map_context.
  enough (forall acc, rn (fst (fold_left (fun acc d => (mkProd_or_LetIn d (snd acc) (fst acc),
                          sort_of_prod_or_LetIn d (snd acc))) Γ acc)) =
     fst (fold_left (fun acc d => (mkProd_or_LetIn d (snd acc) (fst acc),
                          sort_of_prod_or_LetIn d (snd acc))) (map (map_decl rn) Γ) (rn (fst acc), snd acc)))
    as h by exact (h (t, s)).
  induction Γ; intros [t' s']; cbn; [reflexivity|].
  rewrite IHΓ /=. now rewrite rename_mkProd_or_LetIn rename_sort_of_prod_or_LetIn.
Qed.

Lemma rename_it_mkLambda_or_LetIn Γ T s t :
  rn (it_mkLambda_or_LetIn Γ T s t) = it_mkLambda_or_LetIn (rnc Γ) (rn T) s (rn t).
Proof.
  rewrite /it_mkLambda_or_LetIn /nested_map_context /map_context.
  set F := (fun acc d => _).
  set G := (fun acc : term * (term * Sort.t) => (rn acc.1, (rn acc.2.1, acc.2.2))).
  have step : forall acc d, F (G acc) (map_decl rn d) = G (F acc d).
  { intros [t' [T' s']] [na [b|] A ds]; rewrite /F /G /=; [|reflexivity].
    now rewrite (nested_map_names_subst f). }
  enough (forall acc, rn (fst (fold_left F Γ acc)) =
     fst (fold_left F (map (map_decl rn) Γ) (G acc))) as h by exact (h (t, (T, s))).
  induction Γ as [|d Γ ih]; intros acc; cbn; [reflexivity|].
  now rewrite step ih.
Qed.

(** ** Application spines *)
Lemma rename_app_spine_tel Δt s T σ args :
  map (nested_map_annot f) (app_spine_tel Δt s T σ args) =
  app_spine_tel (rnc Δt) s (rn T) (map rn σ) (map rn args).
Proof.
  induction Δt as [|d Δt ih] in σ, args |- *; cbn; [reflexivity|].
  destruct d as [na [b|] A ds]; cbn.
  - rewrite ih /=. now rewrite (nested_map_names_subst f).
  - destruct args as [|a args]; cbn; [reflexivity|]. f_equal.
    + rewrite /nested_map_annot /=. f_equal.
      * rewrite /nested_map_context /map_context -map_rev. symmetry. apply rename_it_sort_of_prod.
      * apply (nested_map_names_subst f).
      * rewrite (nested_map_names_subst f) rename_it_mkProd_or_LetIn.
        rewrite /nested_map_context /map_context map_rev //.
    + exact (ih (a :: σ) args).
Qed.

Lemma rename_app_spine Δ s T args :
  map (nested_map_annot f) (app_spine Δ s T args) = app_spine (rnc Δ) s (rn T) (map rn args).
Proof.
  rewrite /app_spine rename_app_spine_tel /nested_map_context /map_context map_rev //.
Qed.

(** ** Contexts *)
Lemma rename_lift_context n k Γ : rnc (lift_context n k Γ) = lift_context n k (rnc Γ).
Proof.
  rewrite /nested_map_context /map_context !lift_context_alt length_map map_mapi mapi_map.
  apply mapi_ext => i [na [b|] A ds]; rewrite /map_decl /lift_decl /map_decl /=;
    now rewrite !(nested_map_names_lift f).
Qed.

Lemma rename_subst_context s k Γ : rnc (subst_context s k Γ) = subst_context (map rn s) k (rnc Γ).
Proof. apply nested_map_names_subst_context. Qed.

Lemma rename_subst_instance_context u Γ : rnc (subst_instance u Γ) = subst_instance u (rnc Γ).
Proof. apply nested_map_names_instance_context. Qed.

Lemma rename_expand_lets_k_ctx Γ k Δ :
  rnc (expand_lets_k_ctx Γ k Δ) = expand_lets_k_ctx (rnc Γ) k (rnc Δ).
Proof.
  rewrite /expand_lets_k_ctx rename_subst_context rename_lift_context.
  rewrite (nested_map_names_extended_subst f) rename_context_length rename_context_assumptions //.
Qed.

Lemma rename_expand_lets_ctx Γ Δ : rnc (expand_lets_ctx Γ Δ) = expand_lets_ctx (rnc Γ) (rnc Δ).
Proof. apply rename_expand_lets_k_ctx. Qed.

Lemma rename_smash_context Γ Δ : rnc (smash_context Γ Δ) = smash_context (rnc Γ) (rnc Δ).
Proof.
  induction Δ as [|[na [b|] A ds] Δ ih] in Γ |- *; [reflexivity| |];
    rewrite rename_context_cons /=.
  - rewrite ih rename_subst_context //.
  - rewrite ih /nested_map_context /map_context map_app //.
Qed.

Lemma rename_reln l p Γ : map rn (reln l p Γ) = reln (map rn l) p (rnc Γ).
Proof.
  induction Γ as [|[na [b|] A ds] Γ ih] in l, p |- *; [reflexivity| |];
    rewrite rename_context_cons /=.
  - apply ih.
  - rewrite ih //.
Qed.

Lemma rename_to_extended_list_k Γ k : map rn (to_extended_list_k Γ k) = to_extended_list_k (rnc Γ) k.
Proof. apply rename_reln. Qed.

Lemma rename_to_extended_list Γ : map rn (to_extended_list Γ) = to_extended_list (rnc Γ).
Proof. apply rename_reln. Qed.

Lemma rename_forget_types Γ : forget_types (rnc Γ) = forget_types Γ.
Proof. rewrite /forget_types /nested_map_context /map_context map_map //. Qed.

Lemma rename_map2_set_binder_name nas Γ :
  rnc (map2 set_binder_name nas Γ) = map2 set_binder_name nas (rnc Γ).
Proof.
  induction nas in Γ |- *; destruct Γ; cbn; try reflexivity. now rewrite -IHnas.
Qed.

Lemma rename_inst_case_context params u Γ :
  rnc (inst_case_context params u Γ) = inst_case_context (map rn params) u (rnc Γ).
Proof.
  rewrite /inst_case_context rename_subst_context rename_subst_instance_context map_rev //.
Qed.

(** ** The constructions of a match *)
Local Notation rnp := (nested_map_predicate f).
Local Notation rnb := (nested_map_branch f).

Lemma rename_tCase ci p c brs :
  rn (tCase ci p c brs) =
  tCase (mk_case_info (rni ci.(ci_ind)) ci.(ci_npar) ci.(ci_relevance)) (rnp p) (rn c) (map rnb brs).
Proof. reflexivity. Qed.

Section Agree.
Context (m m' : mutual_inductive_body) (agree : rename_mib_agree f m m').

Lemma rename_ind_predicate_context ind b :
  rnc (ind_predicate_context ind m b) = ind_predicate_context (rni ind) m' (rename_oib f b).
Proof.
  rewrite /ind_predicate_context rename_context_cons /=.
  rewrite rename_expand_lets_ctx -(rma_params _ _ _ agree) (rma_universes _ _ _ agree).
  rewrite /map_decl /=. do 3 f_equal.
  rewrite rename_to_extended_list rename_context_app rename_smash_context rename_expand_lets_ctx.
  rewrite -(rma_params _ _ _ agree) //.
Qed.

Lemma rename_cstr_branch_context ind c :
  rnc (cstr_branch_context ind m c) = cstr_branch_context (rni ind) m' (rename_cstr f c).
Proof. rewrite /cstr_branch_context rename_expand_lets_ctx (rma_params _ _ _ agree) //. Qed.

Lemma rename_case_predicate_context_gen ind b params u pctx :
  rnc (case_predicate_context_gen ind m b params u pctx) =
  case_predicate_context_gen (rni ind) m' (rename_oib f b) (map rn params) u pctx.
Proof.
  rewrite /case_predicate_context_gen rename_map2_set_binder_name.
  rewrite /pre_case_predicate_context_gen rename_inst_case_context rename_ind_predicate_context //.
Qed.

Lemma rename_case_predicate_context ind b p :
  rnc (case_predicate_context ind m b p) = case_predicate_context (rni ind) m' (rename_oib f b) (rnp p).
Proof.
  rewrite /case_predicate_context rename_case_predicate_context_gen /= rename_forget_types //.
Qed.

Lemma rename_case_branch_context_gen ind params u bctx c :
  rnc (case_branch_context_gen ind m params u bctx c) =
  case_branch_context_gen (rni ind) m' (map rn params) u bctx (rename_cstr f c).
Proof.
  rewrite /case_branch_context_gen rename_map2_set_binder_name.
  rewrite /pre_case_branch_context_gen rename_inst_case_context rename_cstr_branch_context //.
Qed.

Lemma rename_case_branch_type ind b p br ptm i c :
  let cb := case_branch_type ind m b p br ptm i c in
  let cb' := case_branch_type (rni ind) m' (rename_oib f b) (rnp p) (rnb br) (rn ptm) i (rename_cstr f c) in
  rnc cb.1 = cb'.1 /\ rn cb.2 = cb'.2.
Proof.
  cbn zeta. rewrite /case_branch_type /case_branch_type_gen /=. split.
  - rewrite rename_case_branch_context_gen rename_forget_types //.
  - rewrite (nested_map_names_mkApps f) (nested_map_names_lift f) rename_app_spine.
    rewrite rename_lift_context rename_case_predicate_context_gen rename_forget_types.
    rewrite rename_context_length. f_equal. f_equal.
    rewrite map_app /= map_app !map_map. f_equal.
    + apply map_ext => t. rewrite (nested_map_names_subst f) map_rev.
      rewrite /expand_lets_k (nested_map_names_subst f) (nested_map_names_lift f).
      rewrite (nested_map_names_extended_subst f) (nested_map_names_instance f).
      rewrite -/(nested_map_context _ _) rename_subst_instance_context (rma_params _ _ _ agree).
      rewrite /nested_map_context; now len.
    + do 2 f_equal. f_equal.
      * apply map_ext => t. apply (nested_map_names_lift f).
      * apply rename_to_extended_list.
Qed.
End Agree.

Lemma rename_case_motive predctx p :
  rn (case_motive predctx p) = case_motive (rnc predctx) (rnp p).
Proof. rewrite /case_motive rename_it_mkLambda_or_LetIn //. Qed.

Lemma rename_case_type predctx p indices c :
  rn (case_type predctx p indices c) = case_type (rnc predctx) (rnp p) (map rn indices) (rn c).
Proof.
  rewrite /case_type (nested_map_names_mkApps f) rename_case_motive rename_app_spine map_app //.
Qed.

Lemma rename_iota_red npar p args br :
  rn (iota_red npar p args br) = iota_red npar (rnp p) (map rn args) (rnb br).
Proof.
  rewrite /iota_red (nested_map_names_subst f) (nested_map_names_expand_lets f).
  rewrite map_rev map_skipn. f_equal.
  rewrite /inst_case_branch_context -/(nested_map_context _ _) rename_inst_case_context //.
Qed.

Lemma rename_make_projections ci c pparams pindices u pcontext bctx ctx ctx_args :
  map rn (make_projections ci c pparams pindices u pcontext bctx ctx ctx_args) =
  make_projections (mk_case_info (rni ci.(ci_ind)) ci.(ci_npar) ci.(ci_relevance)) (rn c)
    (map rn pparams) (map rn pindices) u (rnc pcontext) (rnc bctx) (rnc ctx) (rnc ctx_args).
Proof.
  induction ctx_args as [|[na [b|] A ds] ctx_args ih]; [reflexivity| |];
    rewrite rename_context_cons /=; [exact ih|].
  f_equal; [|exact ih].
  cbn. rewrite (nested_map_names_lift f) (nested_map_names_subst f) ih.
  rewrite (nested_map_names_expand_lets f) !rename_context_length //.
Qed.

Lemma rename_record_projections ind m m' b u params x : rename_mib_agree f m m' ->
  map rn (record_projections ind m b u params x) =
  record_projections (rni ind) m' (rename_oib f b) u (map rn params) (rn x).
Proof.
  intros agree. rewrite /record_projections map_mapi /= mapi_map.
  apply mapi_ext => i pd /=. rewrite (rma_npars _ _ _ agree) //.
Qed.

Lemma rename_record_eta ind m m' b c u params x : rename_mib_agree f m m' ->
  rn (record_eta ind m b c u params x) =
  record_eta (rni ind) m' (rename_oib f b) (rename_cstr f c) u (map rn params) (rn x).
Proof.
  intros agree. rewrite /record_eta /= map_app (rename_record_projections _ _ _ _ _ _ _ agree) //.
Qed.

(** ** Decidable side conditions are invariant *)
Lemma rename_eta_record b : eta_record (rename_oib f b) = eta_record b.
Proof.
  rewrite /eta_record /=. destruct (ind_ctors b) as [|c [|]] => //=.
  destruct (ind_indices b) => //=. rewrite length_map rename_context_assumptions //.
Qed.

Lemma rename_constructor_fields_are_proofs c :
  constructor_fields_are_proofs (rename_cstr f c) = constructor_fields_are_proofs c.
Proof.
  rewrite /constructor_fields_are_proofs /= /nested_map_context /map_context forallb_map.
  apply forallb_ext => [[na [bd|] A ds]] //.
Qed.

Lemma rename_wf_predicate m m' b p : rename_mib_agree f m m' ->
  wf_predicate m b p -> wf_predicate m' (rename_oib f b) (rnp p).
Proof.
  intros agree [hl hc]. split.
  - rewrite /= length_map (rma_npars _ _ _ agree) //.
  - rewrite /= rename_forget_types. rewrite /idecl_binder /=.
    revert hc. rewrite /idecl_binder /=. intros hc. inversion hc; subst. constructor; [assumption|].
    rewrite /nested_map_context /map_context. apply Forall2_map_right. eapply Forall2_impl; tea. now intros ? [].
Qed.

Lemma rename_wf_branches b brs : wf_branches b brs -> wf_branches (rename_oib f b) (map rnb brs).
Proof.
  rewrite /wf_branches /=. induction 1; cbn; constructor; [|assumption].
  revert H. rewrite /wf_branch /wf_branch_gen /= rename_forget_types /nested_map_context /map_context.
  intros hb. clear -hb. induction hb; cbn; constructor; auto.
Qed.
End Rename.
