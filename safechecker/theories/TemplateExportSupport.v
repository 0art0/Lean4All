(* Distributed under the terms of the MIT license. *)
(** * What a checked environment gives the exporter

    The export format has no node for [tVar], [tEvar] and the primitive
    literals [tInt], [tFloat], [tString] and [tArray].  This file shows that
    nothing the checker returns needs one:

    - the export library's [exportable] (of the JSON format,
      [ExportJsonTerm]) is the syntactic test, recursing through every
      subterm a Template term stores and requiring an application to have
      a head that is not an application and at least one argument, and
      [exportable_env] ([ExportJsonEnv]) lifts it to every term of an
      environment's declarations;
    - [Ast.mkApps] keeps that shape of applications ([app_shaped]), and
      so do [trans] ([trans_app_shaped]) and [abstract_inductive_block];
    - a typed PCUIC term has none of the excluded nodes, because no typing rule
      concludes on them ([type_Prim] is commented out), and [trans] keeps it
      so ([typing_trans_supported]);
    - so the Template translation of a well-formed PCUIC environment is
      supported ([wf_trans_global_env_supported]), and the checker
      ([TemplateDirectKernelEnvironment.check_template_kernel_environment])
      returns such a translation. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree PCUICAst PCUICAstUtils PCUICInduction
  PCUICTyping PCUICGuard.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.Export Require ExportJsonTerm ExportJsonEnv TemplateContract.
Import ExportJsonTerm(exportable, is_nil) ExportJsonEnv(exportable_oterm,
  exportable_cdecl, exportable_ctx, exportable_cbody, exportable_pbody,
  exportable_ibody, exportable_decl, exportable_env)
  TemplateContract(app_shaped, not_app_shaped, mkApps_app_shaped, exportable_mkApps).
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** The test, on the PCUIC syntax [trans] keeps

    Only what [trans] retains is tested: an annotation [trans] drops cannot
    reach the output. *)

Fixpoint pcuic_supported (t : term) : bool :=
  match t with
  | tVar _ | tEvar _ _ | tPrim _ => false
  | tRel _ | tSort _ | tConst _ _ => true
  | tProd _ _ _ A B => pcuic_supported A && pcuic_supported B
  | tLambda _ _ _ A _ b => pcuic_supported A && pcuic_supported b
  | tLetIn _ _ b B t _ => pcuic_supported b && pcuic_supported B && pcuic_supported t
  | tApp _ _ _ _ _ f a => pcuic_supported f && pcuic_supported a
  | tInd _ _ args | tConstruct _ _ _ args => forallb pcuic_supported args
  | tCase _ p c brs =>
      forallb pcuic_supported p.(pparams) && pcuic_supported p.(preturn)
      && forallb pcuic_supported p.(pindices) && pcuic_supported c
      && forallb (fun b => pcuic_supported b.(bbody)) brs
  | tProj _ _ _ _ c => pcuic_supported c
  | tFix defs _ | tCoFix defs _ =>
      forallb (fun d => pcuic_supported d.(dtype) && pcuic_supported d.(dbody)) defs
  end.

Definition pcuic_decl_supported (d : context_decl) : bool :=
  option_default pcuic_supported d.(decl_body) true && pcuic_supported d.(decl_type).

Definition pcuic_context_supported (Γ : context) : bool :=
  forallb pcuic_decl_supported Γ.

(** ** Applications

    The format stores an application as a chain of binary applications
    from a head that is not an application, so [exportable] requires the
    head of [tApp f args] not to be an application and [args] to be
    nonempty.  [Ast.mkApps] keeps that shape ([mkApps_app_shaped], in
    [TemplateContract]), and so do [trans] and [abstract_inductive_block]. *)

Lemma trans_app_shaped t : app_shaped (trans t).
Proof.
  induction t; cbn [trans]; try reflexivity.
  - now apply mkApps_app_shaped.
  - now apply mkApps_app_shaped.
  - now apply mkApps_app_shaped.
  - destruct prim as [tag value]. now destruct value.
Qed.

Lemma trans_supported t : exportable (trans t) = pcuic_supported t.
Proof.
  induction t using term_forall_list_ind;
    cbn [trans pcuic_supported exportable];
    try rw exportable_mkApps;
    try solve [reflexivity|apply trans_app_shaped];
    cbn [exportable option_default forallb]; autorewrite with map;
    unfold test_def in *; cbn in *; solve_all; try easy;
    try (repeat (f_equal; solve_all)).
  - now rw andb_true_r IHt4.
  - destruct p as [tag value]. now destruct value.
Qed.

(** An induction principle on Template terms through the lists they store. *)
Lemma template_term_ind (P : Ast.term -> Type) :
  (forall n, P (Ast.tRel n)) ->
  (forall i, P (Ast.tVar i)) ->
  (forall n l, All P l -> P (Ast.tEvar n l)) ->
  (forall s, P (Ast.tSort s)) ->
  (forall t k A, P t -> P A -> P (Ast.tCast t k A)) ->
  (forall na A B, P A -> P B -> P (Ast.tProd na A B)) ->
  (forall na A b, P A -> P b -> P (Ast.tLambda na A b)) ->
  (forall na b A t, P b -> P A -> P t -> P (Ast.tLetIn na b A t)) ->
  (forall f args, P f -> All P args -> P (Ast.tApp f args)) ->
  (forall c u, P (Ast.tConst c u)) ->
  (forall ind u, P (Ast.tInd ind u)) ->
  (forall ind i u, P (Ast.tConstruct ind i u)) ->
  (forall ci p c brs, Ast.tCasePredProp P P p -> P c ->
     All (fun b => P b.(Ast.bbody)) brs -> P (Ast.tCase ci p c brs)) ->
  (forall pr c, P c -> P (Ast.tProj pr c)) ->
  (forall defs n, All (fun d => P d.(TemplateBasicAst.dtype) *
     P d.(TemplateBasicAst.dbody)) defs -> P (Ast.tFix defs n)) ->
  (forall defs n, All (fun d => P d.(TemplateBasicAst.dtype) *
     P d.(TemplateBasicAst.dbody)) defs -> P (Ast.tCoFix defs n)) ->
  (forall i, P (Ast.tInt i)) ->
  (forall f, P (Ast.tFloat f)) ->
  (forall s, P (Ast.tString s)) ->
  (forall u l d ty, All P l -> P d -> P ty -> P (Ast.tArray u l d ty)) ->
  forall t, P t.
Proof.
  intros until t. revert t.
  fix auxt 1. move auxt at top.
  destruct t; match goal with H : _ |- _ => apply H end; try apply auxt.
  all: try (match goal with |- All _ ?l => revert l end;
    fix auxl 1; intros []; constructor; [|apply auxl]; try split; apply auxt).
  split; [|split; [apply auxt|]].
  - generalize (Ast.pparams type_info). fix auxl 1.
    intros []; constructor; [|apply auxl]. apply auxt.
  - destruct (Ast.pinvert type_info) as [l|]; cbn; [|exact I].
    revert l. fix auxl 1. intros []; constructor; [|apply auxl]. apply auxt.
Defined.

Lemma abstract_inductive_block_not_app kn ninds k u t :
  Ast.isApp t = false -> Ast.isApp (abstract_inductive_block kn ninds k u t) = false.
Proof. destruct t; cbn; try easy. now destruct (_ && _ && _). Qed.

Lemma abstract_inductive_block_app_shaped kn ninds k u t :
  app_shaped t -> app_shaped (abstract_inductive_block kn ninds k u t).
Proof.
  destruct t; cbn [abstract_inductive_block]; try reflexivity.
  - move=> /= /andP [/negbTE h _]. now apply mkApps_app_shaped, not_app_shaped,
      abstract_inductive_block_not_app.
  - now destruct (_ && _ && _).
Qed.

(** Abstraction keeps an exportable term exportable.  (The converse fails:
    [abstract_inductive_block] flattens an application whose head is an
    application.) *)
Lemma abstract_inductive_block_supported kn ninds k u t :
  exportable t -> exportable (abstract_inductive_block kn ninds k u t).
Proof.
  induction t in k |- * using template_term_ind;
    cbn [abstract_inductive_block exportable]; intros h; rtoProp; try easy.
  all: try solve [repeat split; eauto].
  - rw exportable_mkApps.
    { apply not_app_shaped, abstract_inductive_block_not_app. now apply negbTE. }
    rw forallb_map. apply/andP; split; [now apply IHt|]. solve_all.
  - now destruct (_ && _ && _).
  - destruct X as [hpar [hret hinv]]. cbn. rw !forallb_map.
    repeat split; eauto.
    + solve_all.
    + destruct (T.pinvert p) as [l|]; cbn in *; [|reflexivity]. rw forallb_map. solve_all.
    + solve_all.
  - rw forallb_map. solve_all.
  - rw forallb_map. solve_all.
Qed.

(** ** Typed terms are supported

    No typing rule concludes on [tVar], [tEvar] or [tPrim], and every
    subterm [trans] keeps is the subject of a premise. *)

Definition supported_judgment (j : judgment) : bool :=
  lift_wfb_term pcuic_supported j.

Lemma ctx_inst_supported {P : context -> term -> term -> Type} {Γ args Δ} :
  (forall Γ t T, P Γ t T -> pcuic_supported t) ->
  ctx_inst P Γ args Δ -> forallb pcuic_supported args.
Proof.
  intros hP inst. induction inst; cbn; [reflexivity| |assumption].
  rw IHinst andb_true_r. exact (hP _ _ _ t0).
Qed.

(** An environment registers no primitive type: no [tPrim] is then
    typable, so the test below holds of every typed term.  (Generalized
    from [primitive_free], an empty retroknowledge, to
    [no_primitive_types]: the [tPrim] case only needs that no primitive
    type is registered, and Lean's environments register the quotient
    interface in the retroknowledge.) *)
Ltac use_primitive_free :=
  repeat match goal with
  | hf : no_primitive_types _, h : no_primitive_types _ -> _ |- _ => specialize (h hf)
  end.

Theorem typing_supported {cf : checker_flags} {gc : GuardChecker} :
  env_prop (fun Σ _ t _ => no_primitive_types Σ.1 -> pcuic_supported t)
    (fun Σ _ j => no_primitive_types Σ.1 -> supported_judgment j) (fun _ _ => unit).
Proof.
  apply typing_ind_env; intros; cbn [pcuic_supported]; rw ?andb_true_r;
    unfold supported_judgment, lift_wfb_term in *; cbn in *; use_primitive_free; rtoProp.
  all: try solve [intuition auto].
  all: try match goal with
    h : primitive_constant _ ?tag = Some _, hf : no_primitive_types _ |- _ =>
      exfalso; rw hf in h; discriminate h end.
  all: match goal with hf : no_primitive_types _ |- _ => rename hf into hfree end.
  - destruct X as (Htm & s & (_ & Hty) & _).
    destruct j as [[tm|] ty u r]; cbn in *; rtoProp.
    + split; [exact (Htm.2 hfree)|exact (Hty hfree)].
    + split; [reflexivity|exact (Hty hfree)].
  - match goal with h : ctx_inst _ _ _ _ |- _ =>
      exact (ctx_inst_supported (fun _ _ _ h => h.2 hfree) h) end.
  - match goal with h : ctx_inst _ _ _ _ |- _ =>
      exact (ctx_inst_supported (fun _ _ _ h => h.2 hfree) h) end.
  - match goal with h : ctx_inst _ _ (_ ++ _) _ |- _ =>
      pose proof (ctx_inst_supported (fun _ _ _ h => h.2 hfree) h) as hargs end.
    rw forallb_app in hargs. rtoProp. subst indices.
    repeat split; try assumption.
    match goal with h : All2i _ _ _ brs |- _ =>
      apply (All2i_All_right (Q := fun b => is_true (pcuic_supported (bbody b)))) in h end.
    + now apply All_forallb.
    + intros i cd br [_ [_ [[_ hb] _]]]. exact (hb hfree).
  - solve_all. unfold on_def_type, on_def_body in *; cbn in *. use_primitive_free. now rtoProp.
  - solve_all. unfold on_def_type, on_def_body in *; cbn in *. use_primitive_free. now rtoProp.
Qed.

Corollary typed_supported {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ t T} :
  wf Σ.1 -> no_primitive_types Σ.1 -> Σ ;;; Γ |- t : T -> pcuic_supported t.
Proof. intros wfΣ hfree ty. exact (env_prop_typing typing_supported Σ wfΣ Γ t T ty hfree). Qed.

Corollary typing_trans_supported {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ t T} :
  wf Σ.1 -> no_primitive_types Σ.1 -> Σ ;;; Γ |- t : T -> exportable (trans t).
Proof. rw trans_supported. apply typed_supported. Qed.

(** ** Substitution, lifting and contexts *)

Lemma lift_supported n k t : pcuic_supported (lift n k t) = pcuic_supported t.
Proof.
  induction t in k |- * using term_forall_list_ind;
    cbn [lift pcuic_supported]; autorewrite with map;
    unfold test_def in *; cbn in *; solve_all; try easy;
    try (repeat (f_equal; solve_all)).
Qed.

Lemma subst_supported s k t :
  forallb pcuic_supported s -> pcuic_supported t -> pcuic_supported (subst s k t).
Proof.
  intros hs. induction t in k |- * using term_forall_list_ind;
    cbn [subst pcuic_supported]; intros ht; try easy.
  1: { destruct (Nat.leb k n); [|reflexivity].
    destruct (nth_error s (n - k)) eqn:e; [|reflexivity].
    rw lift_supported. exact (nth_error_forallb e hs). }
  all: rtoProp; cbn; rw ?forallb_map; unfold test_def in *; cbn in *;
    solve_all.
Qed.

Lemma mapi_rec_context_supported (f : nat -> term -> term) Γ n :
  (forall i t, pcuic_supported t -> pcuic_supported (f i t)) ->
  pcuic_context_supported Γ ->
  pcuic_context_supported (mapi_rec (fun i d => map_decl (f i) d) Γ n).
Proof.
  intros hf. induction Γ as [|[na [b|] ty s] Γ ih] in n |- *; cbn; [easy| |];
    unfold pcuic_decl_supported; cbn; intros h; rtoProp;
    repeat split; auto.
Qed.

Lemma subst_context_supported s k Γ :
  forallb pcuic_supported s -> pcuic_context_supported Γ ->
  pcuic_context_supported (subst_context s k Γ).
Proof.
  intros hs hΓ. rw /subst_context fold_context_k_alt.
  apply mapi_rec_context_supported; [|exact hΓ].
  intros i t ht. now apply subst_supported.
Qed.

Lemma pcuic_context_supported_app Γ Δ :
  pcuic_context_supported (Γ ++ Δ) =
  pcuic_context_supported Γ && pcuic_context_supported Δ.
Proof. apply forallb_app. Qed.

Lemma smash_context_supported Γ Δ :
  pcuic_context_supported Γ -> pcuic_context_supported Δ ->
  pcuic_context_supported (smash_context Γ Δ).
Proof.
  induction Δ as [|[na [b|] ty s] Δ ih] in Γ |- *; cbn; [easy| |];
    unfold pcuic_decl_supported; cbn; intros hΓ h; rtoProp; apply ih; auto.
  - apply subst_context_supported; cbn; [now rw andb_true_r|exact hΓ].
  - rw pcuic_context_supported_app hΓ /=. unfold pcuic_decl_supported. cbn.
    now rw H.
Qed.

Lemma it_mkProd_or_LetIn_supported Γ s t :
  pcuic_supported (it_mkProd_or_LetIn Γ s t) =
  pcuic_context_supported Γ && pcuic_supported t.
Proof.
  induction Γ as [|d Γ ih] in s, t |- *.
  1: reflexivity.
  change (it_mkProd_or_LetIn (d :: Γ) s t) with
    (it_mkProd_or_LetIn Γ (sort_of_prod_or_LetIn d s) (mkProd_or_LetIn d s t)).
  rw ih. change (pcuic_context_supported (d :: Γ)) with
    (pcuic_decl_supported d && pcuic_context_supported Γ).
  generalize (pcuic_context_supported Γ) as c. intros c.
  destruct d as [na [b|] ty ds]; cbn; unfold pcuic_decl_supported; cbn.
  all: destruct c, (pcuic_supported ty), (pcuic_supported t);
    try destruct (pcuic_supported b); reflexivity.
Qed.

Lemma exportable_ctx_trans Γ :
  exportable_ctx (trans_local Γ) = pcuic_context_supported Γ.
Proof.
  induction Γ as [|[na [b|] ty s] Γ ih]; cbn; [reflexivity| |];
    unfold exportable_cdecl, pcuic_decl_supported; cbn;
    rw ?trans_supported; f_equal; exact ih.
Qed.

Lemma exportable_ctx_mapi_rec (f : nat -> Ast.term -> Ast.term) Γ n :
  (forall i t, exportable t -> exportable (f i t)) ->
  exportable_ctx Γ ->
  exportable_ctx (mapi_rec (fun i d => TB.map_decl (f i) d) Γ n).
Proof.
  intros hf. induction Γ as [|[na [b|] ty] Γ ih] in n |- *; cbn; [easy| |];
    unfold exportable_cdecl; cbn; intros h; rtoProp; repeat split; auto.
Qed.

Lemma exportable_ctx_abstract kn ninds base u Γ :
  exportable_ctx Γ ->
  exportable_ctx (abstract_block_context kn ninds base u Γ).
Proof.
  unfold abstract_block_context, mapi.
  apply exportable_ctx_mapi_rec. intros i t.
  apply abstract_inductive_block_supported.
Qed.

Lemma projs_supported ind npars u params sorts k :
  forallb pcuic_supported (projs ind npars u params sorts k).
Proof. induction k as [|k ih]; cbn; [reflexivity|exact ih]. Qed.

(** ** Well-formed environments

    The global part of [typing_supported]: every judgment a well-formed
    environment's declarations carry is supported.  What a declaration
    stores without a judgment is fixed by an equation of [on_ind_body]: the
    indices by [ind_arity_eq], and the projection types by [on_proj_type]. *)

Section Declarations.
Context {cf : checker_flags} {gc : GuardChecker}.

Local Abbreviation Pj := (fun (_ : global_env_ext) (_ : context) (j : judgment) =>
  is_true (supported_judgment j)).

Lemma on_context_supported Σ Γ : on_context Pj Σ Γ -> pcuic_context_supported Γ.
Proof.
  induction 1; cbn; unfold pcuic_decl_supported, supported_judgment, lift_wfb_term in *;
    cbn in *; rtoProp; repeat split; auto.
Qed.

Lemma sorts_local_ctx_supported Σ Γ Δ us :
  sorts_local_ctx Pj Σ Γ Δ us -> pcuic_context_supported Δ.
Proof.
  induction Δ as [|[na [b|] ty s] Δ ih] in us |- *; destruct us as [|u us];
    cbn; try easy; intros h.
  1,2: destruct h as [h hd]; unfold pcuic_decl_supported, supported_judgment,
    lift_wfb_term in *; cbn in *; rtoProp; repeat split; auto; eapply ih; exact h.
  destruct h as [h [hd _]]; unfold pcuic_decl_supported, supported_judgment,
    lift_wfb_term in *; cbn in *; rtoProp; repeat split; auto; eapply ih; exact h.
Qed.

Lemma ctx_inst_judgment_supported Σ Γ args Δ :
  ctx_inst (fun Γ t T => Pj Σ Γ (TermTyp t T)) Γ args Δ ->
  forallb pcuic_supported args.
Proof.
  apply ctx_inst_supported. intros Γ' t T h.
  unfold supported_judgment, lift_wfb_term in h; cbn in h. now rtoProp.
Qed.

Lemma constant_supported Σ kn (d : constant_body) :
  on_constant_decl Pj Σ kn d -> exportable_decl (Ast.Env.ConstantDecl (trans_constant_body d)).
Proof.
  unfold on_constant_decl, supported_judgment, lift_wfb_term; cbn [exportable_decl].
  rw trans_supported. destruct d as [ty [b|] u r q]; cbn;
    rw ?trans_supported; intros [h _]; rtoProp; now repeat split.
Qed.

Lemma constructor_supported Σ kn mdecl i idecl indices cdecl cunivs ninds u :
  on_constructor Pj Σ kn mdecl i idecl indices cdecl cunivs ->
  exportable_cbody
    (trans_constructor_body kn ninds #|mdecl.(ind_params)| u cdecl).
Proof.
  intros oc. unfold exportable_cbody, trans_constructor_body;
    cbn -[exportable_ctx].
  pose proof (sorts_local_ctx_supported _ _ _ _ oc.(on_cargs)) as hargs.
  pose proof (ctx_inst_judgment_supported _ _ _ _ oc.(on_cindices)) as hind.
  pose proof oc.(on_ctype) as hty.
  unfold on_type_rel, supported_judgment, lift_wfb_term in hty; cbn in hty.
  rtoProp. repeat split.
  - apply exportable_ctx_abstract. now rw exportable_ctx_trans.
  - rw forallb_map. solve_all. apply abstract_inductive_block_supported. now rw trans_supported.
  - apply abstract_inductive_block_supported. now rw trans_supported.
Qed.

Lemma projection_supported mdecl idecl mind i cdecl k p :
  pcuic_context_supported mdecl.(ind_params) ->
  pcuic_context_supported cdecl.(cstr_args) ->
  on_projection mdecl idecl mind i cdecl k p ->
  exportable_pbody (trans_projection_body p).
Proof.
  intros hpars hargs op. unfold on_projection in op.
  destruct nth_error as [decl|] eqn:e; [|contradiction].
  unfold exportable_pbody; cbn. rw trans_supported.
  rw (on_proj_type _ _ _ _ _ _ _ op).
  apply subst_supported; [apply projs_supported|].
  rw lift_supported.
  assert (hsmash : pcuic_context_supported
    (smash_context [] (cstr_args cdecl ++ ind_params mdecl))).
  { apply smash_context_supported; [reflexivity|].
    now rw pcuic_context_supported_app hargs hpars. }
  pose proof (nth_error_forallb e hsmash) as hd.
  unfold pcuic_decl_supported in hd. now rtoProp.
Qed.

Lemma one_inductive_supported Σ kn mdecl i idecl ninds u b :
  pcuic_context_supported mdecl.(ind_params) ->
  on_ind_body Pj Σ kn mdecl i idecl ->
  trans_one_ind_body kn ninds #|mdecl.(ind_params)| u idecl = Some b ->
  exportable_ibody b.
Proof.
  intros hpars oib tr. unfold trans_one_ind_body in tr.
  destruct (ind_kelim idecl) as [kelim|]; cbn in tr; [|discriminate].
  injection tr as <-. unfold exportable_ibody;
    cbn -[exportable_ctx].
  pose proof oib.(onArity) as harity.
  unfold on_type_rel, supported_judgment, lift_wfb_term in harity; cbn in harity.
  pose proof harity as hindices.
  rw oib.(ind_arity_eq) !it_mkProd_or_LetIn_supported in hindices.
  rtoProp.
  rw exportable_ctx_trans trans_supported.
  repeat split; try assumption.
  - rw forallb_map. pose proof oib.(onConstructors) as cs.
    unfold on_constructors in cs. apply All_forallb.
    eapply All2_All_left; [exact cs|]. intros cd cu oc.
    exact (constructor_supported _ _ _ _ _ _ _ _ _ _ oc).
  - rw forallb_map. pose proof oib.(onProjections) as ps.
    destruct (ind_projs idecl) as [|p projs] eqn:eprojs; [reflexivity|].
    destruct (ind_ctors idecl) as [|cdecl [|]] eqn:ectors; try contradiction.
    pose proof oib.(onConstructors) as cs. unfold on_constructors in cs.
    rw ectors in cs. depelim cs.
    pose proof (sorts_local_ctx_supported _ _ _ _ o.(on_cargs)) as hargs.
    pose proof (on_projs _ _ _ _ _ _ ps) as hps. rw eprojs in hps.
    eapply Alli_All in hps; [|intros n x h; exact (projection_supported _ _ _ _ _ _ _ hpars hargs (unbox h))].
    now apply All_forallb.
Qed.

Lemma mutual_inductive_supported Σ kn mdecl m :
  on_inductive Pj Σ kn mdecl ->
  trans_minductive_body kn mdecl = Some m ->
  exportable_decl (Ast.Env.InductiveDecl m).
Proof.
  intros oi tr. unfold trans_minductive_body in tr.
  destruct map_option_out as [bodies|] eqn:e; cbn in tr; [|discriminate].
  injection tr as <-. cbn [exportable_decl];
    cbn -[exportable_ctx].
  pose proof (on_context_supported _ _ oi.(onParams)) as hpars.
  rw exportable_ctx_trans hpars /=.
  apply map_option_Some in e. apply All2_map_left_equiv in e.
  pose proof oi.(onInductives) as ois.
  apply (Alli_All (Q := fun x => ∑ n, on_ind_body Pj Σ kn mdecl n x)) in ois;
    [|intros n x h; exact (existT _ n h)].
  apply All_forallb. eapply All2_All_right; [exact (All2_All_mix_left ois e)|].
  intros x y [[n h] tr]. exact (one_inductive_supported _ _ _ _ _ _ _ _ hpars h tr).
Qed.

Lemma global_decl_supported Σ kn d d' :
  on_global_decl Pj Σ kn d ->
  trans_global_decl kn d = Some d' ->
  exportable_decl d'.
Proof.
  destruct d as [c|m]; cbn; intros h tr.
  - injection tr as <-. exact (constant_supported _ _ _ h).
  - destruct trans_minductive_body as [m'|] eqn:e; cbn in tr; [|discriminate].
    injection tr as <-. exact (mutual_inductive_supported _ _ _ _ h e).
Qed.

Local Abbreviation Pj' := (fun (Σ : global_env_ext) (_ : context) (j : judgment) =>
  no_primitive_types Σ.1 -> is_true (supported_judgment j)).

Lemma on_global_decls_supported univs retro decls :
  on_global_univs univs -> no_primitive_types_retro retro ->
  on_global_decls Pj' univs retro decls ->
  forall decls', trans_global_decls decls = Some decls' ->
  forallb (fun kd => exportable_decl kd.2) decls'.
Proof.
  intros cu hretro hdecls decls' tr. unfold trans_global_decls in tr.
  apply (proj2 (no_primitive_types_retro_spec {| universes := univs; declarations := []; retroknowledge := retro |}))
    in hretro.
  apply map_option_Some, All2_map_left_equiv in tr.
  assert (hall : All (fun kd => ∑ Σ, on_global_decl Pj Σ kd.1 kd.2) decls).
  { clear tr. induction hdecls as [|Σ kn d rest ih data]; constructor; [|exact ih].
    eexists.
    eapply on_global_decl_impl_only_config with (4 := on_global_decl_d _ _ _ _ _ _ data).
    - intros Γ j _ h. exact (h hretro).
    - intros mdecl Γ j _ _ h. exact (h hretro).
    - split; [exact (box cu)|exact rest]. }
  apply All_forallb. eapply All2_All_right; [exact (All2_All_mix_left hall tr)|].
  intros [kn d] [kn' d'] [[Σ h] tr']; cbn in *.
  destruct (trans_global_decl kn d) as [d''|] eqn:e; cbn in tr'; [|discriminate].
  injection tr' as <- <-. exact (global_decl_supported _ _ _ _ h e).
Qed.

End Declarations.

(** Every term of the Template translation of a well-formed PCUIC
    environment registering no primitive type is supported by the export
    format. *)
Theorem wf_trans_global_env_supported_noprim {cf : checker_flags} {gc : GuardChecker} (Σ : global_env)
    (Σt : Ast.Env.global_env) :
  wf Σ -> no_primitive_types Σ -> trans_global_env Σ = Some Σt -> exportable_env Σt.
Proof.
  intros wfΣ hfree tr. pose proof (env_prop_sigma typing_supported Σ wfΣ) as [cu hdecls].
  apply no_primitive_types_retro_spec in hfree.
  unfold trans_global_env in tr.
  destruct trans_global_decls as [decls'|] eqn:e; cbn in tr; [|discriminate].
  injection tr as <-. exact (on_global_decls_supported _ _ _ (unbox cu) hfree hdecls _ e).
Qed.

Corollary wf_trans_global_env_supported {cf : checker_flags} {gc : GuardChecker} (Σ : global_env)
    (Σt : Ast.Env.global_env) :
  wf Σ -> primitive_free Σ -> trans_global_env Σ = Some Σt -> exportable_env Σt.
Proof.
  intros wfΣ hfree. apply wf_trans_global_env_supported_noprim; [exact wfΣ|].
  now apply primitive_free_no_primitive_types.
Qed.
