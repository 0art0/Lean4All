(* Distributed under the terms of the MIT license. *)
(** * The zeta pass keeps a block well formed (run 20, stage 2)

    [mvp_zeta_on_inductive]: if [md] is a well-formed block, so is
    [mvp_zeta_block kn md], at the trivial positivity criterion (the one the
    normalizing and stripping passes produce).  The fields, the conclusion
    and the indices are retyped by one single-let substitution per let-in
    field ([PCUICSubstitution.substitution]), following the recursion of
    [smash_context]; the canonical constructor type is rebuilt by
    [type_it_mkProd_or_LetIn]. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses
  PCUICPositivityDefault PCUICSigmaCalculus PCUICSubslet PCUICContextSubst PCUICSubstitution.
From MetaRocq.PCUIC Require PCUICTelescopeWf PCUICAnnotatedSmash PCUICCtxInst.
From MetaRocq.SafeChecker Require Import PCUICTelescopeType.
From MetaRocq.SetModel Require SupportedNestedSpec.
From MetaRocq.SetModel Require Import NestedMvpNormPass NestedMvpZeta.

Set Default Goal Selector "!".

(** ** Syntax *)

(** The telescope of the indices' types, walked like [mvp_zeta_term]. *)
Fixpoint mvp_zeta_tel (acc Γ : context) (T : context) : context :=
  match Γ with
  | [] => T
  | d :: Γ =>
    match d.(decl_body) with
    | Some b => mvp_zeta_tel (subst_context [b] 0 acc) Γ (subst_telescope [b] #|acc| T)
    | None => mvp_zeta_tel (acc ++ [d]) Γ T
    end
  end.

Lemma mvp_subst_telescope_rev_lift s k n X : k + #|s| <= n ->
  subst_telescope s k (List.rev (lift_context n 0 X)) = List.rev (lift_context (n - #|s|) 0 X).
Proof.
  intros hk. induction X as [|d X ih]; [reflexivity|].
  rw !lift_context_snoc /snoc /=. rw PCUICCtxInst.subst_telescope_app ih. f_equal.
  rw /subst_telescope /mapi /= /lift_decl compose_map_decl List.length_rev lift_context_length.
  f_equal. apply map_decl_ext => t. rw !Nat.add_0_r /=.
  replace (n) with (#|s| + (n - #|s|)) at 1 by lia.
  apply simpl_subst_rec; lia.
Qed.

Lemma mvp_zeta_tel_lift Γ : forall acc X,
  mvp_zeta_tel acc Γ (List.rev (lift_context (#|acc| + #|Γ|) 0 X)) =
  List.rev (lift_context (#|acc| + context_assumptions Γ) 0 X).
Proof.
  induction Γ as [|[na [b|] ty ds] Γ ih]; intros acc X; cbn.
  - now rw !Nat.add_0_r.
  - rw mvp_subst_telescope_rev_lift /=; [lia|].
    replace (#|acc| + S #|Γ| - 1) with (#|subst_context [b] 0 acc| + #|Γ|) by (len; lia).
    rw ih. len.
  - replace (#|acc| + S #|Γ|) with (#|acc ++ [vass na ds ty]| + #|Γ|) by (len; cbn; lia).
    rw ih. f_equal. f_equal. len.
Qed.

Lemma mvp_map_subst_to_extended_list_k s k n P : k + #|s| <= n ->
  map (subst s k) (to_extended_list_k P n) = to_extended_list_k P (n - #|s|).
Proof.
  intros hk. replace n with (#|s| + (n - #|s|)) at 1 by lia.
  rw PCUICCtxInst.to_extended_list_k_lift map_map.
  pose proof (to_extended_list_k_spec P (n - #|s|)) as h.
  revert h. generalize (to_extended_list_k P (n - #|s|)) as l.
  induction l as [|x l ih]; cbn; [reflexivity|].
  intro h. inversion h as [|? ? hx hl]; subst. destruct hx as [j [-> [h1 h2]]].
  rw lift_rel_ge; [lia|]. rw subst_rel_gt; [lia|]. f_equal; [f_equal; lia|]. now apply ih.
Qed.

Lemma mvp_zeta_term_sort acc Γ s : mvp_zeta_term acc Γ (tSort s) = tSort s.
Proof. induction Γ as [|[na [b|] ty ds] Γ ih] in acc |- *; cbn; auto. Qed.

Lemma mvp_zeta_term_concl Γ : forall acc ind u P idx,
  mvp_zeta_term acc Γ (tInd ind u (to_extended_list_k P (#|acc| + #|Γ|) ++ idx)) =
  tInd ind u (to_extended_list_k P (#|acc| + context_assumptions Γ) ++ map (mvp_zeta_term acc Γ) idx).
Proof.
  induction Γ as [|[na [b|] ty ds] Γ ih]; intros acc ind u P idx; cbn.
  - rw !Nat.add_0_r map_id. reflexivity.
  - rw map_app mvp_map_subst_to_extended_list_k /=; [lia|].
    replace (#|acc| + S #|Γ| - 1) with (#|subst_context [b] 0 acc| + #|Γ|) by (len; lia).
    rw ih map_map. len.
  - replace (#|acc| + S #|Γ|) with (#|acc ++ [vass na ds ty]| + #|Γ|) by (len; cbn; lia).
    rw ih. len.
Qed.

(** A [ctx_inst] mapped by a term map and a telescope map. *)
Lemma mvp_ctx_inst_hmap {P Q : context -> term -> term -> Type} {Γ Δ args Ξ} {h : term -> term}
  {H H1 : context -> context} :
  ctx_inst P Γ args Ξ ->
  (forall t T, P Γ t T -> Q Δ (h t) (h T)) ->
  H [] = [] ->
  (forall d Ξ', H (d :: Ξ') = map_decl h d :: H1 Ξ') ->
  (forall a Ξ', H (subst_telescope [a] 0 Ξ') = subst_telescope [h a] 0 (H1 Ξ')) ->
  ctx_inst Q Δ (map h args) (H Ξ).
Proof.
  intros X impl hnil hcons hsub.
  induction X as [|na s t i inst Ξ' Hty X ih|na s b t inst Ξ' X ih].
  - rw hnil. constructor.
  - rw hcons. cbn. constructor.
    + exact (impl _ _ Hty).
    + rw -hsub. exact ih.
  - rw hcons. cbn. constructor.
    rw -hsub. exact ih.
Qed.

Lemma mvp_subst_telescope_subst1 b k a Ξ :
  subst_telescope [b] k (subst_telescope [a] 0 Ξ) =
  subst_telescope [subst [b] k a] 0 (subst_telescope [b] (S k) Ξ).
Proof.
  rw /subst_telescope !mapi_mapi. apply mapi_ext => i d.
  rw !compose_map_decl. apply map_decl_ext => t. cbn.
  rw !Nat.add_0_r. rw (distr_subst_rec t [a] [b] k i) /=. now replace (i + 1 + k) with (i + S k) by lia.
Qed.

(** ** Typing along the smashing *)
Section ZetaTyping.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable}.
Context (Σ : global_env_ext) (wfΣ : wf Σ) (Γp : context).

Lemma mvp_zeta_let_tip Γ na ds b ty acc :
  wf_local Σ (Γp ,,, (vdef na ds b ty :: Γ) ,,, acc) -> Σ ;;; Γp ,,, Γ |- b : ty.
Proof.
  intros hw. change (Γp ,,, (vdef na ds b ty :: Γ) ,,, acc) with ((Γp ,,, Γ ,, vdef na ds b ty) ,,, acc) in hw.
  pose proof (hw1 := (All_local_env_app_inv hw).1).
  exact (unlift_TermTyp (All_local_env_tip hw1).2).
Qed.

Lemma mvp_zeta_typing Γ : forall acc t T,
  Σ ;;; Γp ,,, Γ ,,, acc |- t : T ->
  Σ ;;; Γp ,,, smash_context acc Γ |- mvp_zeta_term acc Γ t : mvp_zeta_term acc Γ T.
Proof.
  induction Γ as [|[na [b|] ty ds] Γ ih]; intros acc t T ht; cbn.
  - exact ht.
  - apply ih. pose proof (hb := mvp_zeta_let_tip Γ na ds b ty acc (typing_wf_local ht)).
    change (Γp ,,, (vdef na ds b ty :: Γ) ,,, acc) with (Γp ,,, Γ ,,, [vdef na ds b ty] ,,, acc) in ht.
    exact (substitution (subslet_def_tip hb) ht).
  - apply ih. move: ht. rw /app_context -app_assoc. exact id.
Qed.

Lemma mvp_zeta_wf_local Γ : forall acc,
  wf_local Σ (Γp ,,, Γ ,,, acc) -> wf_local Σ (Γp ,,, smash_context acc Γ).
Proof.
  induction Γ as [|[na [b|] ty ds] Γ ih]; intros acc hw; cbn.
  - exact hw.
  - apply ih. pose proof (hb := mvp_zeta_let_tip Γ na ds b ty acc hw).
    change (Γp ,,, (vdef na ds b ty :: Γ) ,,, acc) with (Γp ,,, Γ ,,, [vdef na ds b ty] ,,, acc) in hw.
    exact (substitution_wf_local (subslet_def_tip hb) hw).
  - apply ih. move: hw. rw /app_context -app_assoc. exact id.
Qed.

Let Pt (Γ : context) (t T : term) := lift_typing typing Σ Γ (TermTyp t T).

Lemma mvp_zeta_ctx_inst Γ : forall acc idx T,
  wf_local Σ (Γp ,,, Γ ,,, acc) ->
  ctx_inst Pt (Γp ,,, Γ ,,, acc) idx T ->
  ctx_inst Pt (Γp ,,, smash_context acc Γ) (map (mvp_zeta_term acc Γ) idx) (mvp_zeta_tel acc Γ T).
Proof.
  induction Γ as [|[na [b|] ty ds] Γ ih]; intros acc idx T hw hc; cbn.
  - rw map_id. exact hc.
  - pose proof (hb := mvp_zeta_let_tip Γ na ds b ty acc hw).
    change (Γp ,,, (vdef na ds b ty :: Γ) ,,, acc) with (Γp ,,, Γ ,,, [vdef na ds b ty] ,,, acc) in hw, hc.
    have hc' := mvp_ctx_inst_hmap (Q := Pt) (Δ := Γp ,,, Γ ,,, subst_context [b] 0 acc)
      (h := subst [b] #|acc|) (H := subst_telescope [b] #|acc|) (H1 := subst_telescope [b] (S #|acc|)) hc
      (fun t T' h => lift_typing_substitution (TermTyp t T') (subslet_def_tip hb) h)
      eq_refl (fun d Ξ' => subst_telescope_cons _ _ d Ξ') (fun a Ξ' => mvp_subst_telescope_subst1 b _ a Ξ').
    specialize (hc' pc pst gcc wfΣ).
    rw -map_map. exact (ih _ _ _ (substitution_wf_local (subslet_def_tip hb) hw) hc').
  - apply ih; move: hw hc; rw /app_context -app_assoc; auto.
Qed.

End ZetaTyping.

Lemma mvp_assumption_sorts_app Δ Δ' : assumption_sorts (Δ ++ Δ') = assumption_sorts Δ ++ assumption_sorts Δ'.
Proof. induction Δ as [|[na [b|] ty ds] Δ ih]; cbn; [reflexivity|exact ih|now rw ih]. Qed.

Lemma mvp_assumption_sorts_subst s k Δ : assumption_sorts (subst_context s k Δ) = assumption_sorts Δ.
Proof.
  induction Δ as [|[na [b|] ty ds] Δ ih]; [reflexivity| |]; rw subst_context_snoc /snoc /=; exact (f_equal _ ih) || exact ih.
Qed.

Lemma mvp_assumption_sorts_smash Γ : forall acc,
  assumption_sorts (smash_context acc Γ) = assumption_sorts acc ++ assumption_sorts Γ.
Proof.
  induction Γ as [|[na [b|] ty ds] Γ ih]; intros acc; cbn.
  - now rw app_nil_r.
  - now rw ih mvp_assumption_sorts_subst.
  - rw ih mvp_assumption_sorts_app /= -app_assoc. reflexivity.
Qed.

Lemma mvp_sorts_local_ctx_sorts P Σ Γ Δ cu :
  sorts_local_ctx P Σ Γ Δ cu -> cu = assumption_sorts Δ.
Proof.
  induction Δ as [|[na [b|] ty ds] Δ ih] in cu |- *; cbn.
  - destruct cu; [reflexivity|]. intros [].
  - intros [h _]. exact (ih _ h).
  - destruct cu as [|u cu]; [intros []|]. intros [h [_ [e]]]. subst u. f_equal. exact (ih _ h).
Qed.

Lemma mvp_inv_letin {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {Σ : global_env_ext}
  {Γ na s b B t A T} :
  Σ ;;; Γ |- tLetIn na s b B t A : T -> Σ ;;; Γ ,, vdef na s b B |- t : A.
Proof. intros H. depind H; eauto. Qed.

Lemma mvp_it_body_sort_any {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ : global_env_ext) (wfΣ : wf Σ) d Δ :
  forall Γ s B T, Σ ;;; Γ |- it_mkProd_or_LetIn (d :: Δ) s B : T -> Σ ;;; Γ ,,, (d :: Δ) |- B : tSort s.
Proof.
  intros Γ s B T h. rw it_mkProd_or_LetIn_cons in h.
  destruct (PCUICTelescopeWf.it_mkProd_or_LetIn_body (Σ := Σ) (wfΣ := wfΣ) _ _ _ _ _ h) as [T' h1].
  destruct d as [na [b|] ty ds]; cbn in h1.
  - exact (mvp_inv_letin h1).
  - exact (PCUICTelescopeWf.inversion_Prod_codom (Σ := Σ) h1).
Qed.

(** ** The zeta pass preserves [on_inductive] (at the trivial positivity criterion) *)

Section ZetaOnInd.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
#[local] Instance mvp_zeta_pst : PositivityStable := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := gcc).
Context (kn : kername) (Σ : global_env_ext) (md md' : mutual_inductive_body).
Let Σa := arities_env Σ kn md.
Context (wfa : wf Σa.1).
Context (hpar : ind_params md' = ind_params md) (huni : ind_universes md' = ind_universes md)
  (har : arities_decl md' = arities_decl md).

Lemma mvp_zeta_on_constructor i b b' c cu :
  ind_sort b' = ind_sort b -> ind_relevance b' = ind_relevance b ->
  relevance_of_sort (ind_sort b) = ind_relevance b ->
  on_constructor (lift_typing typing) Σ kn md i b b.(ind_indices) c cu ->
  on_constructor (pc := mvp_triv_pc) (lift_typing typing) Σ kn md' i b' b.(ind_indices)
    (mvp_zeta_ctor kn md i b c) cu.
Proof.
  intros hs hr hrc oc.
  destruct (on_ctype oc) as [_ [s' [ht hrel]]]. cbn in ht.
  rw (cstr_eq oc) in ht.
  destruct (PCUICTelescopeWf.it_mkProd_or_LetIn_body (Σ := Σa) (wfΣ := wfa) _ [] _ _ _ ht) as [T1 h1].
  pose proof (hw := PCUICTelescopeWf.it_mkProd_or_LetIn_wf_local (Σ := Σa) (wfΣ := wfa) _ _ _ _ _ h1).
  rw app_context_nil_l in hw h1.
  pose proof (hw' := mvp_zeta_wf_local Σa wfa (ind_params md) (cstr_args c) [] hw).
  have hcu := mvp_sorts_local_ctx_sorts _ _ _ _ _ (on_cargs oc).
  have hl : #|smash_context [] (cstr_args c)| = context_assumptions (cstr_args c).
  { rw smash_context_length. reflexivity. }
  assert (ear : arities_env Σ kn md' = Σa) by (unfold Σa, arities_env; now rw har).
  constructor.
  - cbn. rw mvp_zeta_smash_assumptions. exact (cstr_args_length oc).
  - rw hpar hs. unfold mvp_ctor_type, cstr_concl, abstract_ind_instance. cbn. rw hpar huni. reflexivity.
  - rw ear hr. split; [exact tt|]. cbn. unfold mvp_ctor_type.
    destruct (cstr_args c) as [|d0 Δ0] eqn:ea.
    + exists s'. split; [|exact hrel]. cbn. rw map_id. unfold cstr_concl in ht. rw ea in ht. exact ht.
    + have hB := mvp_it_body_sort_any (pst := mvp_zeta_pst) (gcc := gcc) Σa wfa d0 Δ0 _ _ _ _ h1.
      unfold cstr_concl in hB. rw ea in hB.
      have hB' := mvp_zeta_typing (gcc := gcc) (pst := mvp_zeta_pst) Σa wfa (ind_params md) (d0 :: Δ0) [] _ _ hB.
      have e := mvp_zeta_term_concl (d0 :: Δ0) [] (mkInd kn i) (abstract_ind_instance md) (ind_params md) (cstr_indices c).
      cbn [length Nat.add] in e. rw e mvp_zeta_term_sort in hB'. rw hl.
      exists (it_sort_of_prod (ind_params md) (it_sort_of_prod (smash_context [] (d0 :: Δ0)) (ind_sort b))).
      split.
      * refine (type_it_mkProd_or_LetIn wfa (ind_params md) [] _ _ _ _).
        -- rw app_context_nil_l. exact (wf_local_app_l _ _ _ hw').
        -- rw app_context_nil_l. exact (type_it_mkProd_or_LetIn wfa _ _ _ _ hw' hB').
      * constructor; split; [exact I|]. rw !relevance_it_sort_of_prod. exact hrc.
  - rw ear hpar. cbn. have hs2 := sorts_local_ctx_of_wf_local (Σ := Σa) _ hw'.
    rw mvp_assumption_sorts_smash /= -hcu in hs2. exact hs2.
  - rw ear hpar. cbn. rw hl.
    have hc := mvp_zeta_ctx_inst (gcc := gcc) (pst := mvp_zeta_pst) Σa wfa (ind_params md) (cstr_args c) [] _ _ hw (on_cindices oc).
    have e := mvp_zeta_tel_lift (cstr_args c) [] (ind_indices b). cbn [length Nat.add] in e.
    rw e in hc. exact hc.
  - exact tt.
  - exact I.
Qed.

Lemma mvp_zeta_on_body i b b' :
  on_ind_body (lift_typing typing) Σ kn md i b -> mvp_zeta_body kn md i b = Some b' ->
  on_ind_body (pc := mvp_triv_pc) (lift_typing typing) Σ kn md' i b'.
Proof.
  intros ob hb. destruct (mvp_zeta_body_inv _ _ _ _ _ hb) as [hsp [hp ->]].
  refine (@Build_on_ind_body _ _ _ _ _ _ _ _ _ _ (ind_cunivs ob) _ _ _ _); cbn.
  - rw hpar. exact (ind_arity_eq ob).
  - rw hpar. exact (ind_type_sort_eq ob).
  - exact (onArity ob).
  - apply All2_map_left. refine (All2_impl (onConstructors ob) _).
    intros c cu oc. refine (mvp_zeta_on_constructor i b {| ind_name := ind_name b; ind_indices := ind_indices b; ind_sort := ind_sort b; ind_type := ind_type b; ind_type_sort := ind_type_sort b; ind_kelim := ind_kelim b; ind_ctors := map (mvp_zeta_ctor kn md i b) (ind_ctors b); ind_projs := []; ind_relevance := ind_relevance b |} c cu eq_refl eq_refl _ oc).
    exact (ind_relevance_compat ob).
  - exact tt.
  - destruct (ind_sorts ob) as [h1 [h2]]. split; [exact h1|]. constructor.
    destruct (ind_sort b) eqn:es; cbn in hsp |- *; try discriminate; exact h2.
  - exact (ind_relevance_compat ob).
Qed.

End ZetaOnInd.

Theorem mvp_zeta_on_inductive {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  kn (Σ : global_env_ext) md md' :
  wf (arities_env Σ kn md).1 ->
  on_inductive (lift_typing typing) Σ kn md -> mvp_zeta_block kn md = Some md' ->
  on_inductive (pc := mvp_triv_pc) (lift_typing typing) Σ kn md'.
Proof.
  intros wfa oi h. pose proof (har := mvp_zeta_arities _ _ _ h).
  destruct (mvp_zeta_block_inv _ _ _ h) as [e1 [e2 [e3 [e4 [e5 [e6 [hpa [hv e7]]]]]]]].
  constructor.
  - apply forall_nth_error_Alli. intros i b' hb'. cbn.
    destruct (mvp_omapi_nth_rev _ _ _ _ e7 _ _ hb') as [b [hb hbb]]. cbn in hbb.
    exact (mvp_zeta_on_body kn Σ md md' wfa e4 e5 har i b b'
             (Alli_nth_error _ _ _ _ _ _ (onInductives oi) hb) hbb).
  - rw e4. exact (onParams oi).
  - rw e4 e2. exact (onNpars oi).
  - exact hv.
  - rw e3 e2. exact (onNparsRec oi).
Qed.
