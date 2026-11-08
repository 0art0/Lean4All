(* Distributed under the terms of the MIT license. *)
(** Completeness of the spine interpolation of the direct checker (TO_REVIEW
    notes 65 to 67): interpolation against syntactic raises, the base of
    the interpolant, product views and one argument step. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCtxInst
  PCUICConversionBoundary PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping
  PCUICWfUniverses PCUICAlphaAdmissible PCUICSubstitution PCUICSubslet PCUICAnnotatedTypingUnique PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalSound
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse PCUICArityRaise PCUICRaiseJoin
  PCUICErasureNormalDeterminism.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionEnvironmentModel TemplateConversion
  TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversionSimulations
  TemplateDirectCheck TemplateDirectCheckAcceptance TemplateDirectConversionModel
  PCUICSafeConversionElChains PCUICRaiseInterpolation PCUICSyntacticRaise.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TypingCertificates.

Lemma p_bind_inv {A B} (a : partial A) (f : A -> partial B) v :
  p_bind a f ↦ v -> exists w, a ↦ w /\ f w ↦ v.
Proof.
  intros [d hv]. pose proof d as d'. destruct d' as [p q].
  exists (value a p). split.
  - split; [exact p|]. intro p'. f_equal. apply Util.isprop.
  - split; [exact q|]. intro q'. rewrite <- (hv (ex_intro _ p q')). cbn. reflexivity.
Qed.

Lemma p_ret_inv {A} (x y : A) : p_ret x ↦ y -> x = y.
Proof. intros [d hv]. exact (hv d). Qed.

Lemma direct_bind_inv {X Y} (p : partial (option X)) (k : X -> partial (option Y)) y :
  direct_bind p k ↦ Some y -> exists x, p ↦ Some x /\ k x ↦ Some y.
Proof.
  unfold direct_bind. intro h. destruct (p_bind_inv _ _ _ h) as [[x|] [hp hk]].
  - exists x. split; assumption.
  - apply p_ret_inv in hk. discriminate.
Qed.

Lemma direct_bind_exists {X Y Z} (p : partial (option X)) (k : X -> partial (option Y)) x
    (f : Z -> Y) (R : Z -> Prop) :
  p ↦ Some x -> (exists z, k x ↦ Some (f z) /\ R z) -> exists z, direct_bind p k ↦ Some (f z) /\ R z.
Proof. intros hp [z [hk hz]]. exists z. split; [exact (direct_bind_some _ _ _ _ hp hk)|exact hz]. Qed.

Section SpineAlgebra.
Context {declarations universes} `{backend : template_split_backend declarations universes}
  (Γ : list Ast.Env.context_decl).

(** The types a spine walks through: each argument consumes the product
    exposed by the view of the current type. *)
Inductive direct_reaches : Ast.term -> list (Ast.term * (Ast.term -> partial (option unit))) ->
    Ast.term -> Prop :=
| direct_reaches_nil X : direct_reaches X [] X
| direct_reaches_cons X a c rest na E C Y :
    direct_product_view declarations universes Γ X ↦ Some (Ast.tProd na E C) ->
    direct_reaches (Ast.subst0 [a] C) rest Y -> direct_reaches X ((a, c) :: rest) Y.

Lemma direct_reaches_unique X args Y Y' :
  direct_reaches X args Y -> direct_reaches X args Y' -> Y = Y'.
Proof.
  intros h; induction h; intro h'; inversion h'; subst; [reflexivity|].
  match goal with v : direct_product_view _ _ _ X ↦ _, v' : direct_product_view _ _ _ X ↦ _ |- _ =>
    pose proof (direct_hasdef_unique _ _ _ v v') as e; injection e as -> -> -> end.
  auto.
Qed.

Lemma direct_spine_reaches args : forall G Z,
  direct_spine declarations universes Γ args G ↦ Some Z ->
  exists X, G ↦ Some X /\ direct_reaches X args Z.
Proof.
  induction args as [|[a c] rest ih]; intros G Z run; cbn [direct_spine] in run.
  - exists Z. split; [exact run|constructor].
  - destruct (ih _ _ run) as [X1 [app reach]].
    unfold direct_apply, direct_application in app.
    destruct (direct_bind_inv _ _ _ app) as [B [app' ret]]. apply p_ret_inv in ret. injection ret as <-.
    destruct (direct_bind_inv _ _ _ app') as [F [hG view]].
    destruct (direct_bind_inv _ _ _ view) as [H [hv rest']].
    destruct H; try (apply p_ret_inv in rest'; discriminate).
    destruct (direct_bind_inv _ _ _ rest') as [u [_ ret]]. apply p_ret_inv in ret. injection ret as ->.
    exists F. split; [exact hG|]. econstructor; [exact hv|exact reach].
Qed.

(** Appending an argument to a spine: if the last argument's step at the
    reached type yields [S], and the base at that type keeps [S], the
    longer spine's interpolant against [A] is the shorter one's against
    [S]. *)
Lemma direct_spine_interpolant_snoc args a c A S : forall X R,
  (forall Y, direct_reaches X args Y ->
    direct_spine_interpolant declarations universes Γ Y [(a, c)] A ↦ Some S /\
    direct_spine_interpolant declarations universes Γ Y [] S ↦ Some S) ->
  direct_spine_interpolant declarations universes Γ X args S ↦ Some R ->
  direct_spine_interpolant declarations universes Γ X (args ++ [(a, c)]) A ↦ Some R.
Proof.
  induction args as [|[a1 c1] rest ih]; intros X R hyp run.
  - destruct (hyp X (direct_reaches_nil X)) as [step base].
    rewrite (direct_hasdef_unique _ _ _ run base). exact step.
  - cbn [List.app]. cbn [direct_spine_interpolant] in run |- *.
    destruct (direct_bind_inv _ _ _ run) as [H [hv run1]].
    eapply direct_bind_some; [exact hv|].
    destruct H; try (apply p_ret_inv in run1; discriminate).
    destruct (direct_bind_inv _ _ _ run1) as [u [hc run2]].
    eapply direct_bind_some; [exact hc|].
    destruct (direct_bind_inv _ _ _ run2) as [Q [hQ run3]].
    eapply direct_bind_some; [|exact run3].
    apply ih; [|exact hQ].
    intros Y reach. apply hyp. econstructor; [exact hv|exact reach].
Qed.
End SpineAlgebra.

Section Spines.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signature_backend)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).
Local Notation "'let*' x ':=' p 'in' q" :=
  (direct_bind p (fun x => q)) (at level 10, x pattern, p at level 100, q at level 200).
Local Notation head G X := (direct_head declarations universes (trans_local G) X).

(** The head of a sorted type, with its chain and normality. *)
Lemma direct_head_whnf G X sX (sortedX : typing Σ G X (tSort sX)) :
  exists H, head G (trans X) ↦ Some (trans H) /\
    ∥ typing Σ G H (tSort sX) × Chain Σ G X H × whnf Σ G H ∥.
Proof using All.
  destruct (@direct_model_head_complete cf gc pc pst Σ declarations backend conversion G X sX sortedX)
    as [H [exposed [[[typedH converted] normal]]]].
  exists H. split; [exact exposed|]. constructor.
  exact (typedH, (chain_cons (sX; converted) (chain_nil Σ G H), normal)).
Qed.

(** A head that is a sort is a sort the type chains to. *)
Lemma direct_head_sort_chain G X sX c (sortedX : typing Σ G X (tSort sX))
    (run : head G (trans X) ↦ Some (Ast.tSort c)) :
  ∥ Chain Σ G X (tSort c) ∥ /\ wf_sort Σ c.
Proof using All.
  destruct (direct_head_whnf G X sX sortedX) as [H [run' [[typedH [ch _]]]]].
  pose proof (e := direct_hasdef_unique _ _ _ run' run). injection e as e.
  apply template_trans_sort_inv in e.
  destruct (source_surface_core_typing_sort typedH) as [s' hs]. rewrite e in hs.
  pose proof (c' := direct_chain_surface_core G H sX typedH). rewrite e in c'.
  exact (conj (sq (chain_trans ch c')) (typing_sort_wf wfΣ hs)).
Qed.

(** A head that is a product is a product the type chains to. *)
Lemma direct_head_product_chain G X sX na E0 Q0 (sortedX : typing Σ G X (tSort sX))
    (run : head G (trans X) ↦ Some (Ast.tProd na E0 Q0)) :
  exists sE sQ E Q, trans E = E0 /\ trans Q = Q0 /\
    ∥ ∑ sH, typing Σ G (tProd na sE sQ E Q) (tSort sH) × Chain Σ G X (tProd na sE sQ E Q) ∥.
Proof using All.
  destruct (direct_head_whnf G X sX sortedX) as [H [run' [[typedH [ch _]]]]].
  pose proof (e := direct_hasdef_unique _ _ _ run' run). injection e as e.
  destruct (template_trans_product_inv _ _ _ _ e) as [sE [sQ [E [Q [[core eE] eQ]]]]].
  exists sE, sQ, E, Q. split; [exact eE|split; [exact eQ|]].
  destruct (source_surface_core_typing_sort typedH) as [s' hs]. rewrite core in hs.
  pose proof (c' := direct_chain_surface_core G H sX typedH). rewrite core in c'.
  exact (sq (s'; (hs, chain_trans ch c'))).
Qed.

Local Notation Gσ Γ s Δ := (Γ ,,, subst_context s 0 Δ).

Lemma transport_typing {Δ G} (tr : normal_ctx_transport Σ Δ G) {t T} :
  typing Σ G t T -> typing Σ Δ t T.
Proof. exact (tr.2.1 [] t T). Qed.

Lemma transport_chain {Δ G} (tr : normal_ctx_transport Σ Δ G) {X Y} :
  Chain Σ G X Y -> Chain Σ Δ X Y.
Proof. exact (chain_transport tr [] (X := X) (Y := Y)). Qed.

Lemma transport_raise {Δ G} (tr : normal_ctx_transport Σ Δ G) {X Y} :
  Raise Σ G X Y -> Raise Σ Δ X Y.
Proof. exact (raise_transport tr [] (X := X) (A := Y)). Qed.

Lemma subst_context_vass s Δ na sa D :
  subst_context s 0 (Δ ,, vass na sa D) = subst_context s 0 Δ ,, vass na sa (subst s #|Δ| D).
Proof. rewrite subst_context_snoc. cbn. now rewrite Nat.add_0_r. Qed.

(** The binder step of both interpolation lemmas: transports between the
    query context and the substituted context extend under the binders. *)
Lemma transport_vass_pair {Gq Gs na na' sa sE D E}
    (tr : normal_ctx_transport Σ Gq Gs) (tr' : normal_ctx_transport Σ Gs Gq)
    (wq : wf_local Σ (Gq ,, vass na' sE E)) (ws : wf_local Σ (Gs ,, vass na sa D))
    (cD : Chain Σ Gs D E) :
  normal_ctx_transport Σ (Gq ,, vass na' sE E) (Gs ,, vass na sa D) *
  normal_ctx_transport Σ (Gs ,, vass na sa D) (Gq ,, vass na' sE E).
Proof using All.
  split.
  - refine (normal_ctx_transport_trans _ (normal_ctx_transport_snoc tr)).
    exact (normal_ctx_transport_vass_chain wfΣ wq (chain_sym (transport_chain tr cD))).
  - refine (normal_ctx_transport_trans _ (normal_ctx_transport_snoc tr')).
    exact (normal_ctx_transport_vass_chain wfΣ ws cD).
Qed.

Lemma interpolate_leaf_chain Γ Γ' s (hs : subslet Σ Γ s Γ') Δ Gq Cp sC Qp sQ
    (hC : typing Σ (Γ ,,, Γ' ,,, Δ) Cp (tSort sC)) (hQ : typing Σ Gq Qp (tSort sQ))
    (tr' : normal_ctx_transport Σ (Gσ Γ s Δ) Gq)
    (ch : Chain Σ (Gσ Γ s Δ) (subst s #|Δ| Cp) Qp) :
  exists Pb,
    (let* HC := head (Γ ,,, Γ' ,,, Δ) (trans Cp) in
     let* HQ := head Gq (trans Qp) in
     match HC, HQ with
     | Ast.tSort _, Ast.tSort b => p_ret (Some (Ast.tSort b))
     | _, _ => p_ret (Some (trans Cp))
     end) ↦ Some (trans Pb) /\
    ∥ ∑ sPb, typing Σ (Γ ,,, Γ' ,,, Δ) Pb (tSort sPb) × Chain Σ (Γ ,,, Γ' ,,, Δ) Cp Pb ×
      Chain Σ (Gσ Γ s Δ) (subst s #|Δ| Pb) Qp ∥.
Proof using All.
  destruct (direct_head_whnf _ _ _ hC) as [HC [runC _]].
  destruct (direct_head_whnf _ _ _ hQ) as [HQ [runQ _]].
  pose proof (fallback := sq (sC; (hC, (chain_nil Σ _ Cp, ch))) :
    ∥ ∑ sPb, typing Σ (Γ ,,, Γ' ,,, Δ) Cp (tSort sPb) × Chain Σ (Γ ,,, Γ' ,,, Δ) Cp Cp ×
      Chain Σ (Gσ Γ s Δ) (subst s #|Δ| Cp) Qp ∥).
  destruct (trans HC) eqn:shapeC;
    try solve [exists Cp; split; [|exact fallback];
      eapply direct_bind_some; [exact runC|]; eapply direct_bind_some; [exact runQ|];
      apply hasdef_ret].
  destruct (trans HQ) eqn:shapeQ;
    try solve [exists Cp; split; [|exact fallback];
      eapply direct_bind_some; [exact runC|]; eapply direct_bind_some; [exact runQ|];
      apply hasdef_ret].
  rename s0 into c, s1 into b.
  destruct (direct_head_sort_chain _ _ _ c hC runC) as [[cC] wc].
  destruct (direct_head_sort_chain _ _ _ b hQ runQ) as [[cQ] wb].
  pose proof (wG := typing_wf_local hC).
  pose proof (cσ := chain_substitution wfΣ hs cC). cbn in cσ.
  pose proof (cq := transport_chain tr' cQ).
  pose proof (wGσ := typing_wf_local (subst_sorted wfΣ hs hC)).
  pose proof (e := chain_sorts wfΣ hNorm hInj wGσ wc (chain_trans (chain_sym cσ) (chain_trans ch cq))).
  exists (tSort b). split.
  - eapply direct_bind_some; [exact runC|]. eapply direct_bind_some; [exact runQ|]. apply hasdef_ret.
  - apply sq. exists (Sort.super b). split; [exact (type_Sort Σ _ b wG wb)|split].
    + exact (chain_trans cC (chain_sort_eq wG wc wb e)).
    + cbn. exact (chain_sym cq).
Qed.

(** Interpolation against a type chaining to an instance returns a type
    chaining to the source. *)
Lemma direct_interpolate_chain Γ Γ' s (hs : subslet Σ Γ s Γ') C :
  forall Δ Gq Cp sC Qp sQ,
  typing Σ (Γ ,,, Γ' ,,, Δ) Cp (tSort sC) -> typing Σ Gq Qp (tSort sQ) -> trans Cp = C ->
  normal_ctx_transport Σ Gq (Gσ Γ s Δ) -> normal_ctx_transport Σ (Gσ Γ s Δ) Gq ->
  Chain Σ (Gσ Γ s Δ) (subst s #|Δ| Cp) Qp ->
  exists Pb, direct_interpolate declarations universes (trans_local (Γ ,,, Γ' ,,, Δ)) (trans_local Gq) C
      (trans Qp) ↦ Some (trans Pb) /\
    ∥ ∑ sPb, typing Σ (Γ ,,, Γ' ,,, Δ) Pb (tSort sPb) × Chain Σ (Γ ,,, Γ' ,,, Δ) Cp Pb ×
      Chain Σ (Gσ Γ s Δ) (subst s #|Δ| Pb) Qp ∥.
Proof using All.
  induction C; intros Δ Gq Cp sC Qp sQ hC hQ eC tr tr' ch;
    try solve [cbn [direct_interpolate]; rewrite -eC;
      exact (interpolate_leaf_chain Γ Γ' s hs Δ Gq Cp sC Qp sQ hC hQ tr' ch)].
  cbn [direct_interpolate].
  destruct (template_trans_product_inv _ _ _ _ eC) as [sa [sb [D [C' [[coreC eD] eC']]]]].
  destruct (source_surface_core_typing_sort hC) as [sc hcC]. rewrite coreC in hcC.
  pose proof (cCc := direct_chain_surface_core _ Cp sC hC). rewrite coreC in cCc.
  destruct (inversion_tProd (wfΣ := wfΣ) hcC) as [domC sortedC'].
  destruct (direct_head_whnf _ _ _ hQ) as [HQ [runQ _]].
  destruct (trans HQ) eqn:shapeQ;
    try solve [exists Cp; rewrite eC; split; [eapply direct_bind_some; [exact runQ|]; apply hasdef_ret|
      exact (sq (sC; (hC, (chain_nil Σ _ Cp, ch))))]].
  rename na0 into na', t1 into E0, t2 into Q0.
  assert (runQ' : head Gq (trans Qp) ↦ Some (Ast.tProd na' E0 Q0)) by now rewrite -shapeQ.
  destruct (direct_head_product_chain _ _ _ _ _ _ hQ runQ')
    as [sE [sQ' [E [Q' [eE [eQ' [[sH [hH cQH]]]]]]]]].
  pose proof (cσ := chain_substitution wfΣ hs cCc). cbn in cσ.
  pose proof (hσ := subst_sorted wfΣ hs hcC). cbn in hσ.
  pose proof (chP := chain_trans (transport_chain tr (chain_trans (chain_sym cσ) ch)) cQH).
  pose proof (hσq := transport_typing tr hσ).
  destruct (chain_products_domains wfΣ hNorm hInj hσq hH chP) as [annot [_ cD]].
  pose proof (cod := chain_products_codomains wfΣ hNorm hInj hσq chP).
  destruct (inversion_tProd (wfΣ := wfΣ) hH) as [domE sortedQ'].
  pose proof (wq := typing_wf_local sortedQ').
  pose proof (hC'σ := subst_sorted wfΣ hs (Δ := Δ ,, vass na sa D) sortedC').
  rewrite subst_context_vass in hC'σ.
  pose proof (ws := typing_wf_local hC'σ).
  pose proof (cDs := transport_chain tr' cD).
  destruct (transport_vass_pair tr tr' wq ws cDs) as [trv trv'].
  pose proof (IH := IHC2 (Δ ,, vass na sa D) (Gq ,, vass na' sE E) C' sb Q' sQ' sortedC' sortedQ' eC').
  rewrite subst_context_vass in IH.
  destruct (IH trv trv' (transport_chain (normal_ctx_transport_snoc tr') cod))
    as [Pb' [run' [[sPb' [hPb' [cC'P cPQ]]]]]].
  exists (tProd na sa sPb' D Pb'). split.
  - eapply direct_bind_some; [exact runQ'|]. cbv beta iota.
    subst C1 E0 Q0. eapply direct_bind_some; [exact run'|]. apply hasdef_ret.
  - pose proof (hPb := ltac:(now apply type_Prod) :
      typing Σ (Γ ,,, Γ' ,,, Δ) (tProd na sa sPb' D Pb') (tSort (Sort.sort_of_product sa sPb'))).
    apply sq. exists (Sort.sort_of_product sa sPb'). split; [exact hPb|split].
    + exact (chain_trans cCc (product_codomain_chain wfΣ hInj hNorm domC (conv_boundary_vass_typ domC)
        cC'P sb sPb' sortedC' hPb')).
    + pose proof (hPσ := subst_sorted wfΣ hs hPb). cbn in hPσ |- *.
      exact (chain_trans (product_chain_lifted wfΣ hNorm hInj hComparison hPσ (transport_typing tr' hH)
        annot cDs (transport_typing trv' sortedQ') cPQ) (chain_sym (transport_chain tr' cQH))).
Qed.

(** The leaf of interpolation when the source chains to a sort below the
    target's sort. *)
Lemma interpolate_leaf_sort Γ Γ' s (hs : subslet Σ Γ s Γ') Δ Gq Cp sC Bp Qp sQ a b
    (hC : typing Σ (Γ ,,, Γ' ,,, Δ) Cp (tSort sC)) (hQ : typing Σ Gq Qp (tSort sQ))
    (tr : normal_ctx_transport Σ Gq (Gσ Γ s Δ)) (tr' : normal_ctx_transport Σ (Gσ Γ s Δ) Gq)
    (c : Chain Σ (Γ ,,, Γ' ,,, Δ) Cp (tSort a)) (c' : Chain Σ (Γ ,,, Γ' ,,, Δ) (tSort b) Bp)
    (wb : wf_sort Σ b) (lab : leq_sort (global_ext_constraints Σ) a b)
    (r1 : Raise Σ (Gσ Γ s Δ) (subst s #|Δ| Cp) Qp) (r2 : Raise Σ (Gσ Γ s Δ) Qp (subst s #|Δ| Bp)) :
  exists Pb,
    (let* HC := head (Γ ,,, Γ' ,,, Δ) (trans Cp) in
     let* HQ := head Gq (trans Qp) in
     match HC, HQ with
     | Ast.tSort _, Ast.tSort b => p_ret (Some (Ast.tSort b))
     | _, _ => p_ret (Some (trans Cp))
     end) ↦ Some (trans Pb) /\
    ∥ ∑ sPb, typing Σ (Γ ,,, Γ' ,,, Δ) Pb (tSort sPb) × Raise Σ (Γ ,,, Γ' ,,, Δ) Cp Pb ×
      Raise Σ (Γ ,,, Γ' ,,, Δ) Pb Bp × Chain Σ (Gσ Γ s Δ) (subst s #|Δ| Pb) Qp ∥.
Proof using All.
  pose proof (wG := typing_wf_local hC).
  pose proof (hQσ := transport_typing tr' hQ).
  pose proof (wGσ := typing_wf_local hQσ).
  destruct (chain_target_sorted_any wfΣ c _ hC) as [sa ha].
  pose proof (wa := conv_boundary_Sort_wf ha).
  pose proof (cσ := chain_substitution wfΣ hs c). cbn in cσ.
  destruct (raise_from_sort wfΣ hNorm hInj wGσ wa (raise_chain_left Σ (chain_sym cσ) r1))
    as [p [cp [wp lap]]].
  pose proof (c'σ := chain_substitution wfΣ hs c'). cbn in c'σ.
  destruct (raise_to_sort wfΣ hNorm hInj wGσ wb (raise_chain_right Σ r2 (chain_sym c'σ)))
    as [q [cq lqb]].
  pose proof (epq := chain_sorts wfΣ hNorm hInj wGσ wp (chain_trans cp cq)).
  destruct (direct_head_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
    _ Cp sC a hC c) as [a' [runC _]].
  destruct (direct_head_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
    _ Qp sQ p hQ (transport_chain tr (chain_sym cp))) as [p' [runQ [ep wp']]].
  exists (tSort p'). split.
  - eapply direct_bind_some; [exact runC|]. eapply direct_bind_some; [exact runQ|]. apply hasdef_ret.
  - apply sq. exists (Sort.super p').
    split; [exact (type_Sort Σ _ p' wG wp')|split; [|split]].
    + refine (raise_sort _ _ _ _ a p' c (chain_nil _ _ _) wp' _).
      etransitivity; [exact lap|]. apply eq_leq_sort. symmetry. exact ep.
    + refine (raise_sort _ _ _ _ p' b (chain_nil _ _ _) c' wb _).
      etransitivity; [|exact lqb]. apply eq_leq_sort. etransitivity; [exact ep|exact epq].
    + cbn. exact (chain_trans (chain_sort_eq wGσ wp' wp ep) cp).
Qed.

Section RaiseCases.
Context Γ Γ' s (hs : subslet Σ Γ s Γ') Δ Gq Cp sC Bp sB Qp sQ
    (hC : typing Σ (Γ ,,, Γ' ,,, Δ) Cp (tSort sC)) (hB : typing Σ (Γ ,,, Γ' ,,, Δ) Bp (tSort sB))
    (hQ : typing Σ Gq Qp (tSort sQ))
    (tr : normal_ctx_transport Σ Gq (Gσ Γ s Δ)) (tr' : normal_ctx_transport Σ (Gσ Γ s Δ) Gq)
    (r1 : Raise Σ (Gσ Γ s Δ) (subst s #|Δ| Cp) Qp) (r2 : Raise Σ (Gσ Γ s Δ) Qp (subst s #|Δ| Bp)).

Definition interpolate_raise_result C :=
  exists Pb, direct_interpolate declarations universes (trans_local (Γ ,,, Γ' ,,, Δ)) (trans_local Gq) C
      (trans Qp) ↦ Some (trans Pb) /\
    ∥ ∑ sPb, typing Σ (Γ ,,, Γ' ,,, Δ) Pb (tSort sPb) × Raise Σ (Γ ,,, Γ' ,,, Δ) Cp Pb ×
      Raise Σ (Γ ,,, Γ' ,,, Δ) Pb Bp × Chain Σ (Gσ Γ s Δ) (subst s #|Δ| Pb) Qp ∥.

Lemma interpolate_raise_chain_any C (eC : trans Cp = C) (c : Chain Σ (Γ ,,, Γ' ,,, Δ) Cp Bp) :
  interpolate_raise_result C.
Proof using All.
  pose proof (hQσ := transport_typing tr' hQ).
  pose proof (cσ := chain_substitution wfΣ hs c).
  pose proof (ch := interpolate_chain wfΣ hNorm hInj hComparison (subst_sorted wfΣ hs hC) hQσ r1 r2 cσ).
  destruct (direct_interpolate_chain Γ Γ' s hs C Δ Gq Cp sC Qp sQ hC hQ eC tr tr' ch)
    as [Pb [run [[sPb [hPb [cCP cPQ]]]]]].
  exists Pb. split; [exact run|]. apply sq. exists sPb.
  exact (hPb, (raise_chain _ _ _ _ cCP, (raise_chain _ _ _ _ (chain_trans (chain_sym cCP) c), cPQ))).
Qed.

Lemma interpolate_raise_sort_any C (eC : trans Cp = C) a b
    (c : Chain Σ (Γ ,,, Γ' ,,, Δ) Cp (tSort a)) (c' : Chain Σ (Γ ,,, Γ' ,,, Δ) (tSort b) Bp)
    (wb : wf_sort Σ b) (lab : leq_sort (global_ext_constraints Σ) a b) :
  interpolate_raise_result C.
Proof using All.
  unfold interpolate_raise_result.
  destruct C; try solve [cbn [direct_interpolate]; rewrite -eC;
    exact (interpolate_leaf_sort Γ Γ' s hs Δ Gq Cp sC Bp Qp sQ a b hC hQ tr tr' c c' wb lab r1 r2)].
  exfalso.
  destruct (template_trans_product_inv _ _ _ _ eC) as [sa [sb [D [C' [[core _] _]]]]].
  pose proof (cCc := direct_chain_surface_core _ Cp sC hC). rewrite core in cCc.
  destruct (chain_target_sorted_any wfΣ c _ hC) as [sa' ha].
  exact (chain_prod_sort_absurd wfΣ hNorm hInj (typing_wf_local hC) (conv_boundary_Sort_wf ha)
    (chain_trans (chain_sym cCc) c)).
Qed.
End RaiseCases.

(** Interpolation completeness: against a type between an instance of a
    syntactic raise and the instance of its target, interpolation returns a
    type between the raise's two sides whose instance chains to that type. *)
Lemma direct_interpolate_raise Γ Γ' s (hs : subslet Σ Γ s Γ') C :
  forall Δ Gq Cp sC Bp sB Qp sQ,
  typing Σ (Γ ,,, Γ' ,,, Δ) Cp (tSort sC) -> typing Σ (Γ ,,, Γ' ,,, Δ) Bp (tSort sB) ->
  typing Σ Gq Qp (tSort sQ) ->
  normal_ctx_transport Σ Gq (Gσ Γ s Δ) -> normal_ctx_transport Σ (Gσ Γ s Δ) Gq ->
  Raise Σ (Gσ Γ s Δ) (subst s #|Δ| Cp) Qp -> Raise Σ (Gσ Γ s Δ) Qp (subst s #|Δ| Bp) ->
  SynRaise Σ (Γ ,,, Γ' ,,, Δ) Cp Bp -> trans Cp = C ->
  interpolate_raise_result Γ Γ' s Δ Gq Cp Bp Qp C.
Proof using All.
  induction C; intros Δ Gq Cp sC Bp sB Qp sQ hC hB hQ tr tr' r1 r2 syn eC;
    destruct syn as [X A cc|X A sa0 sb0 cs cs' w l|A nP sD sX D X' na' sD' sA D' A' cd cP r];
    try solve [exact (interpolate_raise_chain_any _ _ _ hs _ _ _ _ _ _ _ _ hC hB hQ tr tr' r1 r2 _ eC cc)
      |exact (interpolate_raise_sort_any _ _ _ hs _ _ _ _ _ _ _ _ hC hB hQ tr tr' r1 r2 _ eC sa0 sb0 cs cs' w l)
      |cbn in eC; discriminate].
  cbn [trans] in eC. injection eC as <- eD eX'. subst C1 C2. rename nP into na.
  unfold interpolate_raise_result. cbn [direct_interpolate].
  pose proof (hσ := subst_sorted wfΣ hs hC). cbn in hσ.
  destruct (direct_head_whnf _ _ _ hQ) as [H [runQ [[hH [cQH whH]]]]].
  pose proof (rq := raise_chain_right Σ (transport_raise tr r1) cQH). cbn in rq.
  destruct (raise_prod_source wfΣ hNorm hInj (transport_typing tr hσ) hH whH rq)
    as (nE & sE & sQ' & E & Q' & ->).
  destruct (inversion_tProd (wfΣ := wfΣ) hσ) as [domσ hX'σ].
  pose proof (wsD := typing_wf_local hX'σ).
  destruct (inversion_tProd (wfΣ := wfΣ) hH) as [domE hQ'].
  pose proof (wq := typing_wf_local hQ').
  pose proof (hHσ := transport_typing tr' hH).
  destruct (raise_prod_codomain wfΣ hNorm hInj hσ hHσ wsD (transport_raise tr' rq)) as [cED rXQ].
  pose proof (cBσ := chain_substitution wfΣ hs cP). cbn in cBσ.
  destruct (chain_target_sorted_any wfΣ (chain_sym cP) _ hB) as [s2 h2].
  pose proof (h2σ := subst_sorted wfΣ hs h2). cbn in h2σ.
  pose proof (r2' := raise_chain_right Σ (raise_chain_left Σ (chain_sym (transport_chain tr' cQH)) r2)
    (chain_sym cBσ)).
  pose proof (wPσ := typing_wf_local (snd (inversion_tProd (wfΣ := wfΣ) hHσ))).
  destruct (raise_prod_codomain wfΣ hNorm hInj hHσ h2σ wPσ r2') as [cD'E rQA].
  pose proof (rQA' := raise_move_vass wfΣ wsD (chain_sym cED) rQA).
  destruct (transport_vass_pair tr tr' wq wsD (chain_sym cED)) as [trv trv'].
  destruct (inversion_tProd (wfΣ := wfΣ) hC) as [ltD hX'].
  pose proof (wD := typing_wf_local hX').
  destruct (inversion_tProd (wfΣ := wfΣ) h2) as [ltD' hA'].
  pose proof (hA'D := transport_typing
    (normal_ctx_transport_vass_chain (na' := na') (s' := sD') wfΣ wD (chain_sym cd)) hA').
  pose proof (syn' := syn_move_vass wfΣ wD (chain_sym cd) r).
  pose proof (IH := IHC2 (Δ ,, vass na sD D) (Gq ,, vass nE sE E) X' sX A' sA Q' sQ' hX' hA'D hQ').
  rewrite subst_context_vass in IH.
  destruct (IH trv trv' rXQ rQA' syn' eq_refl) as [Pb' [run' [[sPb' [hPb' [rXP [rPA cPQ]]]]]]].
  exists (tProd na sD sPb' D Pb'). split.
  - eapply direct_bind_some; [exact runQ|]. cbn [trans]. cbv beta iota.
    eapply direct_bind_some; [exact run'|]. apply hasdef_ret.
  - pose proof (hPb := type_Prod Σ _ na D Pb' sD sPb' ltD hPb').
    apply sq. exists (Sort.sort_of_product sD sPb'). split; [exact hPb|split; [|split]].
    + exact (raise_prod _ _ _ _ na sD sX D X' na sD sPb' D Pb'
        (chain_nil _ _ _) (chain_nil _ _ _) (chain_nil _ _ _) rXP).
    + exact (raise_prod _ _ _ _ na sD sPb' D Pb' na' sD' sA D' A'
        (chain_nil _ _ _) cd cP (raise_move_vass wfΣ (typing_wf_local hA') cd rPA)).
    + pose proof (hPσ := subst_sorted wfΣ hs hPb). cbn in hPσ |- *.
      unfold Gσ in cPQ. rewrite subst_context_vass in cPQ. cbn [length] in cPQ.
      exact (chain_trans (product_chain_lifted wfΣ hNorm hInj hComparison hPσ hHσ
        (prod_chain_relevance wfΣ hNorm hInj hPσ hHσ (chain_sym cED)) (chain_sym cED)
        (transport_typing trv' hQ') cPQ) (chain_sym (transport_chain tr' cQH))).
Qed.

(** The base of the interpolant against a target between [X] and [B]. *)
Lemma direct_base_raise G X P B sX sP (hX : typing Σ G X (tSort sX)) (hP : typing Σ G P (tSort sP))
    (r : Raise Σ G X P) (r' : Raise Σ G X B)
    (shape : Raise Σ G P B + {p & Chain Σ G P (tSort p)}) :
  exists Q, direct_spine_interpolant declarations universes (trans_local G) (trans X) [] (trans P)
      ↦ Some (trans Q) /\
    ∥ ∑ sQ, typing Σ G Q (tSort sQ) × Raise Σ G X Q × Raise Σ G Q B ∥.
Proof using All.
  cbn [direct_spine_interpolant].
  pose proof (wΓ := typing_wf_local hX).
  destruct shape as [rPB|[p cP]].
  - destruct (direct_head_whnf _ _ _ hX) as [HX [runX _]].
    destruct (direct_head_whnf _ _ _ hP) as [HP [runP _]].
    eapply (direct_bind_exists _ _ _ trans); [exact runX|].
    eapply (direct_bind_exists _ _ _ trans); [exact runP|].
    destruct (trans HX); try solve [exists P; split; [apply hasdef_ret|exact (sq (sP; (hP, (r, rPB))))]].
    destruct (trans HP); try solve [exists P; split; [apply hasdef_ret|exact (sq (sP; (hP, (r, rPB))))]].
    destruct (template_sort_leq universes _ _) as [[|]|];
      try solve [exists P; split; [apply hasdef_ret|exact (sq (sP; (hP, (r, rPB))))]].
    exists X. split; [apply hasdef_ret|exact (sq (sX; (hX, (raise_refl Σ G X, r'))))].
  - destruct (PCUICArityRaise.chain_target_sorted_any wfΣ cP sP hP) as [sp hp].
    pose proof (wp := typing_sort_wf wfΣ hp).
    destruct (PCUICArityRaise.raise_to_sort wfΣ hNorm hInj wΓ wp (raise_chain_right Σ r cP))
      as [x [cX lx]].
    destruct (direct_head_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
      G X sX x hX cX) as [x' [runX [ex _]]].
    destruct (direct_head_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
      G P sP p hP cP) as [p' [runP [ep _]]].
    assert (l : leq_sort (global_ext_constraints Σ) x' p').
    { transitivity x; [now apply eq_leq_sort|]. transitivity p; [exact lx|].
      apply eq_leq_sort. now symmetry. }
    eapply (direct_bind_exists _ _ _ trans); [exact runX|].
    eapply (direct_bind_exists _ _ _ trans); [exact runP|].
    cbv beta iota.
    rewrite (TemplateConversionSplitInferred.TemplateConversionTwoContextsInferredTotal.template_sort_leq_complete _ _ l).
    exists X. split; [apply hasdef_ret|exact (sq (sX; (hX, (raise_refl Σ G X, r'))))].
Qed.

(** The base keeps a product target. *)
Lemma direct_base_product G X sX na sa sb A B sP (hX : typing Σ G X (tSort sX))
    (hP : typing Σ G (tProd na sa sb A B) (tSort sP)) :
  direct_spine_interpolant declarations universes (trans_local G) (trans X) []
    (trans (tProd na sa sb A B)) ↦ Some (trans (tProd na sa sb A B)).
Proof using All.
  cbn [direct_spine_interpolant].
  destruct (direct_head_whnf _ _ _ hX) as [HX [runX _]].
  destruct (direct_head_whnf _ _ _ hP) as [HP [runP _]].
  eapply direct_bind_some; [exact runX|]. eapply direct_bind_some; [exact runP|].
  destruct (trans HP) eqn:eP; try (destruct (trans HX); apply hasdef_ret).
  exfalso. rewrite -eP in runP. rewrite eP in runP.
  destruct (direct_head_sort_chain _ _ _ _ hP runP) as [[c] wc].
  exact (PCUICArityRaise.chain_prod_sort_absurd wfΣ hNorm hInj (typing_wf_local hP) wc c).
Qed.

(** The product view of a type raised into a product. *)
Lemma direct_view_raise G X sX na sa sb A B sP (hX : typing Σ G X (tSort sX))
    (hP : typing Σ G (tProd na sa sb A B) (tSort sP)) (r : Raise Σ G X (tProd na sa sb A B)) :
  exists nE sE sC E C,
    direct_product_view declarations universes (trans_local G) (trans X)
      ↦ Some (Ast.tProd nE (trans E) (trans C)) /\
    ∥ ∑ sH, typing Σ G (tProd nE sE sC E C) (tSort sH) × Chain Σ G X (tProd nE sE sC E C) ∥.
Proof using All.
  destruct (direct_head_whnf _ _ _ hX) as [H [runH [[hH [cXH wH]]]]].
  destruct (raise_prod_target wfΣ hNorm hInj hH wH (raise_chain_left Σ (chain_sym cXH) r))
    as (nE & sE & sC & E & C & ->).
  unfold direct_product_view.
  destruct (trans X) eqn:eX;
    try solve [exists nE, sE, sC, E, C; split; [exact runH|exact (sq (sX; (hH, cXH)))]].
  destruct (template_trans_product_inv _ _ _ _ eX) as [sa' [sb' [D [C' [[core eD] eC]]]]].
  destruct (source_surface_core_typing_sort hX) as [sc hc]. rewrite core in hc.
  pose proof (cc := direct_chain_surface_core _ X sX hX). rewrite core in cc.
  exists na0, sa', sb', D, C'. split; [rewrite eD eC; apply hasdef_ret|exact (sq (sc; (hc, cc)))].
Qed.

(** The product view of a type syntactically raised into a product. *)
Lemma direct_view_syn G X sX na sa sb A B sP (hX : typing Σ G X (tSort sX))
    (hP : typing Σ G (tProd na sa sb A B) (tSort sP)) (syn : SynRaise Σ G X (tProd na sa sb A B)) :
  exists nE sE sC E C,
    direct_product_view declarations universes (trans_local G) (trans X)
      ↦ Some (Ast.tProd nE (trans E) (trans C)) /\
    ∥ ∑ sH, typing Σ G (tProd nE sE sC E C) (tSort sH) × Chain Σ G X (tProd nE sE sC E C) ×
      Chain Σ G A E × SynRaise Σ (G ,, vass nE sE E) C B ∥.
Proof using All.
  pose proof (wΓ := typing_wf_local hX).
  remember (tProd na sa sb A B) as T eqn:eT.
  destruct syn as [X0 A0 c|X0 A0 a b c c' w l|A0 nP sD sX0 D X' na' sD' sA D' A' cd c' r]; subst A0.
  - destruct (direct_view_raise G X0 sX na sa sb A B sP hX hP (raise_chain _ _ _ _ c))
      as (nE & sE & sC & E & C & run & [[sH [hH cXH]]]).
    pose proof (ch := chain_trans (chain_sym cXH) c).
    destruct (chain_products_domains wfΣ hNorm hInj hH hP ch) as [_ [_ cE]].
    pose proof (cod := chain_products_codomains wfΣ hNorm hInj hH ch).
    exists nE, sE, sC, E, C. split; [exact run|].
    exact (sq (sH; (hH, (cXH, (chain_sym cE, syn_chain _ _ _ _ cod))))).
  - exfalso. exact (PCUICArityRaise.chain_prod_sort_absurd wfΣ hNorm hInj wΓ w (chain_sym c')).
  - destruct (chain_target_sorted_any wfΣ (chain_sym c') _ hP) as [s' h'].
    destruct (chain_products_domains wfΣ hNorm hInj h' hP c') as [_ [_ cD'A]].
    pose proof (cod := chain_products_codomains wfΣ hNorm hInj h' c').
    destruct (inversion_tProd (wfΣ := wfΣ) hX) as [ltD hX'].
    pose proof (wD := typing_wf_local hX').
    pose proof (tr := normal_ctx_transport_vass_chain (na' := na') (s' := sD') wfΣ wD (chain_sym cd)).
    exists nP, sD, sX0, D, X'. split; [apply hasdef_ret|].
    exact (sq (sX; (hX, (chain_nil _ _ _, (chain_trans (chain_sym cD'A) cd,
      syn_chain_right (syn_move_vass wfΣ wD (chain_sym cd) r) (transport_chain tr cod)))))).
Qed.

(** One argument of a spine: against a target between the instance of the
    exposed codomain and the instance of the required codomain, the
    interpolant is a product between the head's type and the required
    product. *)
Lemma direct_spine_step G Bg sg na sA sB A B sP u c Pt sPt nE sE sC E C sH
    (hBg : typing Σ G Bg (tSort sg)) (hP : typing Σ G (tProd na sA sB A B) (tSort sP))
    (hu : typing Σ G u A) (hPt : typing Σ G Pt (tSort sPt))
    (view : direct_product_view declarations universes (trans_local G) (trans Bg)
      ↦ Some (Ast.tProd nE (trans E) (trans C)))
    (hH : typing Σ G (tProd nE sE sC E C) (tSort sH)) (cBg : Chain Σ G Bg (tProd nE sE sC E C))
    (cAE : Chain Σ G A E) (syn : SynRaise Σ (G ,, vass nE sE E) C B)
    (hc : c (trans E) ↦ Some tt)
    (r : Raise Σ G (C {0 := u}) Pt) (shape : Raise Σ G Pt (B {0 := u}) + {p & Chain Σ G Pt (tSort p)}) :
  exists sPb Pb, direct_spine_interpolant declarations universes (trans_local G) (trans Bg)
      [(trans u, c)] (trans Pt) ↦ Some (trans (tProd nE sE sPb E Pb)) /\
    ∥ ∑ sR, typing Σ G (tProd nE sE sPb E Pb) (tSort sR) ×
      Raise Σ G Bg (tProd nE sE sPb E Pb) × Raise Σ G (tProd nE sE sPb E Pb) (tProd na sA sB A B) ∥.
Proof using All.
  pose proof (hu' := chain_retype wfΣ cAE hu).
  destruct (inversion_tProd (wfΣ := wfΣ) hH) as [ltE hC].
  destruct (inversion_tProd (wfΣ := wfΣ) hP) as [ltA hB].
  pose proof (hs := subslet_ass_tip (na := nE) (sT := sE) hu').
  pose proof (hsA := subslet_ass_tip (na := na) (sT := sA) hu).
  pose proof (hCu := subst_sorted wfΣ (Δ := []) hs hC). cbn in hCu.
  pose proof (hBu := subst_sorted wfΣ (Δ := []) hsA hB). cbn in hBu.
  pose proof (synu := syn_substitution0 wfΣ hu' syn).
  destruct (direct_base_raise G _ Pt _ sC sPt hCu hPt r (syn_raise_raise synu) shape)
    as [Q0 [runQ [[sQ [hQ [rQ1 rQ2]]]]]].
  rewrite trans_subst in runQ; cbn [map] in runQ.
  pose proof (hB' := transport_typing
    (normal_ctx_transport_vass_chain (na' := na) (s' := sA) wfΣ (typing_wf_local hC) (chain_sym cAE)) hB).
  destruct (direct_interpolate_raise G [vass nE sE E] [u] hs (trans C) [] G C sC B sB Q0 sQ
      hC hB' hQ normal_ctx_transport_refl normal_ctx_transport_refl rQ1 rQ2 syn eq_refl)
    as [Pb [run' [[sPb [hPb [rCP [rPB cPQ]]]]]]].
  pose proof (hPu := subst_sorted wfΣ (Δ := []) hs hPb). cbn in hPu.
  destruct (@direct_model_types_total cf gc pc pst Σ declarations backend conversion _ _ _ _ _
      hPu hQ) as [answer [compared agrees]].
  rewrite (proj2 agrees (sq cPQ)) in compared.
  rewrite trans_subst in compared. cbn [map] in compared.
  exists sPb, Pb. split.
  - cbn [direct_spine_interpolant].
    eapply direct_bind_some; [exact view|]. cbv beta iota.
    eapply direct_bind_some; [exact hc|].
    eapply direct_bind_some; [exact runQ|].
    eapply direct_bind_some; [exact run'|].
    eapply direct_bind_some; [exact compared|]. apply hasdef_ret.
  - pose proof (hR := type_Prod Σ _ nE E Pb sE sPb ltE hPb).
    apply sq. eexists. split; [exact hR|split].
    + exact (raise_prod _ _ _ _ nE sE sC E C nE sE sPb E Pb cBg (chain_nil _ _ _) (chain_nil _ _ _) rCP).
    + exact (raise_prod _ _ _ _ nE sE sPb E Pb na sA sB A B (chain_nil _ _ _) cAE (chain_nil _ _ _)
        (raise_move_vass wfΣ (typing_wf_local hB) cAE rPB)).
Qed.
End Spines.

(** The zeta conversion behind the let check: under a definition, a type is
    convertible to its lift after substituting the definition's body. *)
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICSigmaCalculus PCUICInstDef PCUICTyping
  PCUICCumulativitySpec PCUICSubstCongr PCUICProofSubstitution PCUICConversionChain PCUICWeakeningTyp PCUICContextConversionTyp.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section Zeta.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma zeta_well_subst {Γ na s b D} :
  wf_local Σ (Γ ,, vdef na s b D) ->
  Σ ;;; Γ ,, vdef na s b D ⊢ ((lift0 1 b) ⋅ ↑) : Γ ,, vdef na s b D.
Proof using All.
  intro hw.
  pose proof (hb := unlift_TermTyp (All_local_env_tip hw).2).
  split.
  - intros [|x] decl hn.
    + cbn in hn. injection hn as <-. cbn.
      pose proof (h := weakening Σ Γ [vdef na s b D] b D wfΣ hw hb). cbn in h.
      eapply meta_conv; [exact h|]. sigma. reflexivity.
    + cbn. eapply meta_conv; [exact (type_Rel Σ _ (S x) decl hw hn)|].
      sigma. apply inst_ext. intro k. reflexivity.
  - intros [|x] decl hn c hc.
    + right. cbn in hn. injection hn as <-. cbn in hc. injection hc as <-.
      cbn. sigma. reflexivity.
    + left. exists (S x), decl. split; [reflexivity|]. split; [exact hn|]. rw hc. cbn. split.
      * f_equal. sigma. apply inst_ext. intro k. reflexivity.
      * sigma. apply inst_ext. intro k. reflexivity.
Qed.

Lemma zeta_chain {Γ na s b D T sT} :
  Σ ;;; Γ ,, vdef na s b D |- T : tSort sT ->
  Chain Σ (Γ ,, vdef na s b D) T (lift0 1 (T {0 := b})).
Proof using All.
  intro hT.
  pose proof (hw := typing_wf_local hT).
  assert (cs : conv_subst (Σ := Σ) (Γ ,, vdef na s b D) (Γ ,, vdef na s b D) ids ((lift0 1 b) ⋅ ↑)
    (Γ ,, vdef na s b D) (Γ ,, vdef na s b D)).
  { refine {| cs_wf := hw; cs_wf' := hw; cs_srcwf := hw;
      cs_left := well_subst_identity hw; cs_right := zeta_well_subst hw;
      cs_cc := cumul_ctx_pb_refl hw; cs_src := cumul_ctx_pb_refl hw |}.
    intros [|x] decl hn.
    - cbn in hn. injection hn as <-. cbn. rw subst_ids.
      eapply cumul_rel with (decl := vdef na s b D); [exact hw|reflexivity|reflexivity].
    - cbn. apply cumul_Refl. rw subst_ids. exact (type_Rel Σ _ (S x) decl hw hn). }
  pose proof (c := typing_subst_congr (wfΣ := wfΣ) hT _ _ _ _ _ cs).
  rw !subst_ids in c. cbn in c.
  assert (e : T.[lift0 1 b ⋅ ↑] = lift0 1 (T {0 := b})).
  { rw /subst1 subst0_inst. sigma. apply inst_ext. intros [|k]; reflexivity. }
  rw e in c.
  eapply chain_cons; [exists sT; exact c|apply chain_nil].
Qed.
End Zeta.
