From MetaRocq.PCUIC.Conversion Require PCUICNormalCoreSize.
(* Distributed under the terms of the MIT license. *)
(** * The syntactic restrictions on recursive blocks, on Template syntax

    [type_Fix] and [type_CoFix] ask two things of a recursive block besides
    the typing of its definitions: the guard ([fix_guard], [cofix_guard],
    a parameter of the development) and the syntactic restrictions
    [wf_fixpoint] and [wf_cofixpoint]: every body is a lambda, every
    definition recurses on (or produces) an inductive of the same completed
    block, whose finiteness matches and which has no eta record.  This file
    decides the restrictions on the Template block the direct checker sees,
    reading inductive declarations from the staged environment, independently
    of whatever guard is in force.

    A Template term does not determine its PCUIC source: [trans] flattens an
    application whose head is an inductive node into the node's spine, so
    [tApp (tInd i u l) a] and [tInd i u (l ++ [a])] have one image.  The first
    is never well typed (an inductive node has a sort as its type, not a
    product; [DeepTypeCtorInjStatement] says these are not convertible), and the declared
    types are typed.  This is why soundness assumes [DeepTypeCtorInjStatement].  Completeness
    needs no injectivity: a node translates to a spine.  Both directions use
    the typing of the definitions' types, completeness only to see that the
    kernel's verdict concerns a declared, hence completed, block.

    The oracle at [accept_all_guard] ([TemplateDirectUnguardedGuard]) and the
    combination with a Template guard ([TemplateGuardSpecification]) build
    on this file. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICTelescopeWf PCUICAnnotatedSmash PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
  PCUICNormalSound PCUICComputationalNormalSound PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionAgreements TemplateStaged TemplateDirectInductive TemplateConversionSimulations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** The checks on Template syntax *)

Fixpoint direct_decompose_prod_assum (Γ : Ast.Env.context) (t : Ast.term) : Ast.Env.context * Ast.term :=
  match t with
  | Ast.tProd na A B => direct_decompose_prod_assum (Ast.Env.vass na A :: Γ) B
  | Ast.tLetIn na b B t => direct_decompose_prod_assum (Ast.Env.vdef na b B :: Γ) t
  | _ => (Γ, t)
  end.

(** An inductive node, or a spine of one: the images of [tInd] under [trans]. *)
Definition direct_destInd (t : Ast.term) :=
  match t with
  | Ast.tInd ind u => Some (ind, u)
  | Ast.tApp (Ast.tInd ind u) _ => Some (ind, u)
  | _ => None
  end.

Definition direct_check_one_fix (d : TemplateBasicAst.def Ast.term) :=
  let '(ctx, _) := direct_decompose_prod_assum [] d.(TemplateBasicAst.dtype) in
  match nth_error (List.rev (direct_smash_context [] ctx)) d.(TemplateBasicAst.rarg) with
  | Some argd =>
      match direct_destInd argd.(TemplateBasicAst.decl_type) with
      | Some (mkInd mind _, _) => Some mind
      | None => None
      end
  | None => None
  end.

Definition direct_check_one_cofix (d : TemplateBasicAst.def Ast.term) :=
  let '(_, ty) := direct_decompose_prod_assum [] d.(TemplateBasicAst.dtype) in
  match direct_destInd ty with
  | Some (mkInd ind _, _) => Some ind
  | None => None
  end.

(** Only completed declarations: a pending block has no elimination yet, so
    [check_recursivity_kind] rejects it too. *)
Definition direct_check_recursivity_kind (ds : template_staged_declarations) ind r :=
  match staged_completed_lookup ds ind with
  | Some (Ast.Env.InductiveDecl mib) =>
      eqb mib.(Ast.Env.ind_finite) r &&
      forallb (fun idecl => is_allowed_ind_elimination (Some idecl.(Ast.Env.ind_kelim)) sSProp)
        mib.(Ast.Env.ind_bodies)
  | _ => false
  end.

Definition direct_check_no_projections (ds : template_staged_declarations) ind :=
  match staged_completed_lookup ds ind with
  | Some (Ast.Env.InductiveDecl mib) =>
      forallb (fun idecl => negb (template_eta_record idecl)) mib.(Ast.Env.ind_bodies)
  | _ => false
  end.

Definition direct_wf_fixpoint ds (mfix : TemplateBasicAst.mfixpoint Ast.term) :=
  forallb (fun d => Ast.isLambda d.(TemplateBasicAst.dbody)) mfix &&
  match map_option_out (map direct_check_one_fix mfix) with
  | Some (ind :: inds) =>
      forallb (eqb ind) inds &&
      direct_check_recursivity_kind ds ind Finite &&
      direct_check_no_projections ds ind
  | _ => false
  end.

Definition direct_wf_cofixpoint ds (mfix : TemplateBasicAst.mfixpoint Ast.term) :=
  match map_option_out (map direct_check_one_cofix mfix) with
  | Some (ind :: inds) =>
      forallb (eqb ind) inds && direct_check_recursivity_kind ds ind CoFinite
  | _ => false
  end.

(** ** Translation of the checks *)

Lemma direct_isLambda_mkApps h l : Ast.isLambda h = false -> Ast.isLambda (Ast.mkApps h l) = false.
Proof. intro h0. destruct l; [exact h0|]. cbn [Ast.mkApps]. now destruct h. Qed.

(** Erasure drops root lifts, and the lambda test of a recursive body reads
    through them (TO_REVIEW note 107), so the two tests agree on every term. *)
Lemma direct_isLambda_up t : Ast.isLambda (trans t) = isLambda_up t.
Proof.
  rewrite template_trans_isLambda.
  induction t; cbn [source_surface_core isLambda_up]; try reflexivity; assumption.
Qed.

(** The Template telescope is read after lift erasure, the PCUIC one through
    type lifts only (TO_REVIEW note 57). An arity lift is a function, never a
    type, so no typed telescope holds one; on untyped terms the erasure still
    reads through it, which [direct_decompose_lifts] follows. *)
Fixpoint direct_decompose_lifts (Γ : context) (t : term) : context * term :=
  match t with
  | tUp _ _ A => direct_decompose_lifts Γ A
  | tUpA _ _ f => direct_decompose_lifts Γ f
  | tProd n sA _ A B => direct_decompose_lifts (Γ ,, vass n sA A) B
  | tLetIn na sB b bty b' _ => direct_decompose_lifts (Γ ,, vdef na sB b bty) b'
  | _ => (Γ, t)
  end.

Lemma direct_decompose_prod_assum_lifts Δ t :
  direct_decompose_prod_assum (trans_local Δ) (trans t) =
  let '(ctx, c) := direct_decompose_lifts Δ t in (trans_local ctx, trans c).
Proof.
  induction t in Δ |- *; try reflexivity.
  1: exact (IHt Δ).
  all: try (cbn [trans direct_decompose_lifts direct_decompose_prod_assum trans_prim]; unfold Ast.mkApps;
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
    reflexivity).
  - cbn [trans direct_decompose_prod_assum direct_decompose_lifts].
    exact (IHt2 (Δ ,, vass _ _ _)).
  - cbn [trans direct_decompose_prod_assum direct_decompose_lifts].
    exact (IHt3 (Δ ,, vdef _ _ _ _)).
  - destruct prim as [? v]; destruct v; reflexivity.
  - exact (IHt2 Δ).
Qed.

Lemma direct_decompose_lifts_up Δ t :
  direct_decompose_lifts Δ t =
  let '(ctx, c) := decompose_prod_assum_up Δ t in direct_decompose_lifts ctx c.
Proof.
  induction t in Δ |- *; try reflexivity.
  - exact (IHt Δ).
  - exact (IHt2 _).
  - exact (IHt3 _).
Qed.

Lemma direct_decompose_lifts_ctx ctx t :
  direct_decompose_lifts ctx t =
  let '(ctx', t') := direct_decompose_lifts [] t in (ctx ,,, ctx', t').
Proof.
  induction t in ctx |- *; cbn [direct_decompose_lifts]; try reflexivity.
  - exact (IHt ctx).
  - rewrite IHt2 (IHt2 ([] ,, vass _ _ _)).
    destruct (direct_decompose_lifts [] t2) as [ctx' t']. unfold snoc.
    now rewrite app_context_assoc.
  - rewrite IHt3 (IHt3 ([] ,, vdef _ _ _ _)).
    destruct (direct_decompose_lifts [] t3) as [ctx' t']. unfold snoc.
    now rewrite app_context_assoc.
  - exact (IHt2 ctx).
Qed.

(** Binders past the end of a telescope leave its smashed prefix alone. *)
Lemma direct_smash_prefix (ctx ctx' : context) n d :
  nth_error (List.rev (smash_context [] ctx)) n = Some d ->
  nth_error (List.rev (smash_context [] (ctx ,,, ctx'))) n = Some d.
Proof.
  intro selected. unfold app_context.
  rewrite smash_context_app PCUICSigmaCalculus.smash_context_acc List.rev_app_distr.
  rewrite nth_error_app_lt; [exact (nth_error_Some_length selected)|exact selected].
Qed.

Lemma direct_decompose_lifts_ind ctx c x :
  destInd (strip_up c) = Some x -> direct_decompose_lifts ctx c = (ctx, strip_up c).
Proof.
  induction c; cbn [destInd strip_up direct_decompose_lifts]; try discriminate; [exact IHc|reflexivity].
Qed.

(** A telescope with no arity lift on its spine. *)
Fixpoint telescope_plain (t : term) : Prop :=
  match t with
  | tUp _ _ A => telescope_plain A
  | tProd _ _ _ _ B => telescope_plain B
  | tLetIn _ _ _ _ b' _ => telescope_plain b'
  | tUpA _ _ _ => False
  | _ => True
  end.

Lemma direct_decompose_lifts_plain Δ t :
  telescope_plain t -> direct_decompose_lifts Δ t = decompose_prod_assum_up Δ t.
Proof.
  induction t in Δ |- *; cbn [telescope_plain direct_decompose_lifts decompose_prod_assum_up];
    intro plain; try reflexivity; try contradiction.
  - exact (IHt _ plain).
  - exact (IHt2 _ plain).
  - exact (IHt3 _ plain).
Qed.

Lemma direct_decompose_prod_assum_trans Δ t :
  telescope_plain t ->
  direct_decompose_prod_assum (trans_local Δ) (trans t) =
  let '(ctx, c) := decompose_prod_assum_up Δ t in (trans_local ctx, trans c).
Proof.
  intro plain. now rewrite direct_decompose_prod_assum_lifts (direct_decompose_lifts_plain _ _ plain).
Qed.

(** [telescope_same t u]: the telescope spine of [t] is a prefix of the one
    of [u], as for a substitution instance [u] of [t]. *)
Fixpoint telescope_same (t u : term) {struct t} : Prop :=
  match t with
  | tUp _ _ A => match u with tUp _ _ A' => telescope_same A A' | _ => False end
  | tProd _ _ _ _ B => match u with tProd _ _ _ _ B' => telescope_same B B' | _ => False end
  | tLetIn _ _ _ _ b _ => match u with tLetIn _ _ _ _ b' _ => telescope_same b b' | _ => False end
  | tUpA _ _ _ => match u with tUpA _ _ _ => True | _ => False end
  | _ => True
  end.

Lemma telescope_same_refl t : telescope_same t t.
Proof. induction t; cbn [telescope_same]; auto. Qed.

Lemma telescope_same_subst values t :
  forall target depth, telescope_same t target -> telescope_same t (subst values depth target).
Proof.
  induction t; intros target depth same; try exact I.
  all: destruct target; cbn [telescope_same] in same; try contradiction; cbn [subst telescope_same].
  - exact (IHt _ _ same).
  - exact (IHt2 _ _ same).
  - exact (IHt3 _ _ same).
  - exact I.
Qed.

Lemma direct_destInd_mkApps h l : direct_destInd (Ast.mkApps h l) = direct_destInd h.
Proof.
  destruct l as [|a l]; [reflexivity|]. cbn [Ast.mkApps].
  destruct h; try reflexivity.
Qed.

Lemma direct_map_option_out_forallb {A B} (f : A -> option B) (p : A -> bool) (q : B -> bool) l l' :
  map_option_out (map f l) = Some l' -> (forall x y, f x = Some y -> q y = p x) ->
  forallb q l' = forallb p l.
Proof.
  intros out same. induction l as [|x l ih] in l', out |- *; cbn in out.
  - now injection out as <-.
  - destruct (f x) as [y|] eqn:fx; [|discriminate].
    destruct (map_option_out (map f l)) as [ys|]; [|discriminate].
    injection out as <-. cbn. rw (same _ _ fx) (ih _ eq_refl). reflexivity.
Qed.

(** The declaration a completed staged entry stands for, as a PCUIC block. *)
Lemma direct_completed_inductive_translation {ds : global_declarations} {raw ind rmd} :
  staged_declarations_translation ds raw ->
  staged_completed_lookup raw ind = Some (Ast.Env.InductiveDecl rmd) ->
  exists md, lookup_global ds ind = Some (InductiveDecl md) /\
    rmd.(Ast.Env.ind_finite) = md.(ind_finite) /\
    map_option_out (map (trans_one_ind_body ind #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes)))) md.(ind_bodies)) =
      Some rmd.(Ast.Env.ind_bodies).
Proof.
  intros translated found.
  destruct (staged_completed_lookup_translation _ _ _ _ translated found) as [d [source erased]].
  destruct d as [cb|md]; cbn [trans_global_decl] in erased; [discriminate|].
  destruct (trans_minductive_body ind md) as [b|] eqn:block; cbn in erased; [|discriminate].
  injection erased as <-. unfold trans_minductive_body in block.
  destruct (map_option_out _) as [bs|] eqn:bodies; cbn in block; [|discriminate].
  injection block as <-. exists md. split; [exact source|]. split; [reflexivity|exact bodies].
Qed.

Lemma direct_check_recursivity_kind_sound {Σ0 : global_env} {raw ind r} :
  staged_declarations_translation Σ0.(declarations) raw ->
  direct_check_recursivity_kind raw ind r -> check_recursivity_kind (lookup_env Σ0) ind r.
Proof.
  intros translated. unfold direct_check_recursivity_kind, check_recursivity_kind.
  destruct (staged_completed_lookup raw ind) as [[cb|rmd]|] eqn:found; try discriminate.
  destruct (direct_completed_inductive_translation translated found) as [md [source [finite bodies]]].
  unfold lookup_env. rw source finite. move/andP => [same eliminable].
  apply/andP; split; [exact same|].
  rw -(direct_map_option_out_forallb _ _
    (fun idecl => is_allowed_ind_elimination (Some idecl.(Ast.Env.ind_kelim)) sSProp) _ _ bodies);
    [|exact eliminable].
  intros x y body. unfold trans_one_ind_body in body.
  destruct x.(ind_kelim) as [k|] eqn:kelim; [|discriminate]. injection body as <-. reflexivity.
Qed.

Lemma direct_check_no_projections_sound {Σ0 : global_env} {raw ind} :
  staged_declarations_translation Σ0.(declarations) raw ->
  direct_check_no_projections raw ind -> check_no_projections (lookup_env Σ0) ind.
Proof.
  intros translated. unfold direct_check_no_projections, check_no_projections.
  destruct (staged_completed_lookup raw ind) as [[cb|rmd]|] eqn:found; try discriminate.
  destruct (direct_completed_inductive_translation translated found) as [md [source [finite bodies]]].
  unfold lookup_env. rw source. intro none.
  rw -(direct_map_option_out_forallb _ _ (fun idecl => negb (template_eta_record idecl)) _ _ bodies);
    [|exact none].
  intros x y body. now rw (template_translated_eta_record _ _ _ _ _ _ body).
Qed.

(** ** Typed sources

    A typed term whose image is an inductive spine is an inductive node: an
    application whose head is a node would type the node at a product. *)
Lemma direct_typing_ind_sort {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} {Γ i u l T} :
  Σ ;;; Γ |- tInd i u l : T -> ∑ r, Σ ;;; Γ |- tInd i u l : tSort r.
Proof.
  intro h. depind h.
  1: (eexists; econstructor; eassumption).
  all: assumption.
Qed.


(** ** Completeness of the translation of the checks

    These directions are syntactic: a node translates to a spine, so what the
    kernel's [destInd] sees, [direct_destInd] sees too. *)

Lemma direct_destInd_complete t x : destInd (strip_up t) = Some x -> direct_destInd (trans t) = Some x.
Proof.
  induction t; cbn [destInd strip_up]; try discriminate; [exact IHt|].
  intro e. cbn [trans]. rw direct_destInd_mkApps. exact e.
Qed.

Lemma direct_check_one_fix_complete d mind :
  check_one_fix d = Some mind -> direct_check_one_fix (template_erased_definition d) = Some mind.
Proof.
  destruct d as [na ty b arg s]. unfold direct_check_one_fix, check_one_fix, template_erased_definition.
  cbn [TemplateBasicAst.dtype TemplateBasicAst.rarg dtype rarg].
  change (direct_decompose_prod_assum [] (trans ty)) with (direct_decompose_prod_assum (trans_local []) (trans ty)).
  rw direct_decompose_prod_assum_lifts direct_decompose_lifts_up.
  destruct (decompose_prod_assum_up [] ty) as [ctx c].
  rw direct_decompose_lifts_ctx. destruct (direct_decompose_lifts [] c) as [ctx' c'].
  change (direct_smash_context [] (trans_local (ctx ,,, ctx')))
    with (direct_smash_context (trans_local []) (trans_local (ctx ,,, ctx'))).
  rw direct_smash_context_trans. unfold trans_local. rw -map_rev nth_error_map.
  destruct (nth_error (List.rev (smash_context [] ctx)) arg) as [argd|] eqn:chosen; [|discriminate].
  rw (direct_smash_prefix ctx ctx' _ _ chosen).
  cbn [option_map trans_decl TemplateBasicAst.decl_type].
  destruct (destInd (strip_up argd.(decl_type))) as [[[m i] u]|] eqn:found; [|discriminate].
  rw (direct_destInd_complete _ _ found). trivial.
Qed.

Lemma direct_check_one_cofix_complete d mind :
  check_one_cofix d = Some mind -> direct_check_one_cofix (template_erased_definition d) = Some mind.
Proof.
  destruct d as [na ty b arg s]. unfold direct_check_one_cofix, check_one_cofix, template_erased_definition.
  cbn [TemplateBasicAst.dtype dtype].
  change (direct_decompose_prod_assum [] (trans ty)) with (direct_decompose_prod_assum (trans_local []) (trans ty)).
  rw direct_decompose_prod_assum_lifts direct_decompose_lifts_up.
  destruct (decompose_prod_assum_up [] ty) as [ctx c].
  destruct (destInd (strip_up c)) as [[[m i] u]|] eqn:found; [|discriminate].
  rw (direct_decompose_lifts_ind ctx _ _ found).
  pose proof (found' := found). rewrite -strip_up_idem in found'.
  rw (direct_destInd_complete _ _ found'). trivial.
Qed.

Lemma direct_checks_complete (check : def sort term -> option kername)
    (direct : TemplateBasicAst.def Ast.term -> option kername) mfix inds :
  (forall d mind, check d = Some mind -> direct (template_erased_definition d) = Some mind) ->
  map_option_out (map check mfix) = Some inds ->
  map_option_out (map direct (map template_erased_definition mfix)) = Some inds.
Proof.
  intro complete. induction mfix as [|d mfix ih] in inds |- *; cbn; [easy|].
  destruct (check d) as [m|] eqn:found; [|discriminate].
  rw (complete _ _ found).
  destruct (map_option_out (map check mfix)) as [ms|]; [|discriminate].
  intro same. injection same as <-. now rw (ih _ eq_refl).
Qed.

(** The staged entry a declared block with a nonempty, eliminable body list
    stands for is completed: a pending block has no elimination yet. *)
Lemma direct_inductive_translation_complete {ds : global_declarations} {raw ind md} :
  staged_declarations_translation ds raw ->
  lookup_global ds ind = Some (InductiveDecl md) ->
  forallb (fun idecl => is_allowed_ind_elimination idecl.(ind_kelim) sSProp) md.(ind_bodies) ->
  md.(ind_bodies) <> [] ->
  exists rmd, staged_completed_lookup raw ind = Some (Ast.Env.InductiveDecl rmd) /\
    rmd.(Ast.Env.ind_finite) = md.(ind_finite) /\
    map_option_out (map (trans_one_ind_body ind #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes)))) md.(ind_bodies)) =
      Some rmd.(Ast.Env.ind_bodies).
Proof.
  intros translated source allowed nonempty.
  pose proof (related := staged_lookup_translation _ _ ind translated).
  rw source in related. unfold staged_completed_lookup.
  destruct (staged_lookup raw ind) as [r|]; [|contradiction].
  inversion related; subst.
  - match goal with erased : trans_global_decl _ _ = Some _ |- _ => cbn [trans_global_decl] in erased;
      destruct (trans_minductive_body ind md) as [b|] eqn:block; cbn in erased; [|discriminate];
      injection erased as <- end.
    unfold trans_minductive_body in block.
    destruct (map_option_out _) as [bs|] eqn:bodies; cbn in block; [|discriminate].
    injection block as <-. eexists. split; [reflexivity|]. split; reflexivity.
  - exfalso. cbn [ind_bodies arities_decl] in allowed, nonempty.
    match type of nonempty with map _ ?bs <> [] => destruct bs as [|body bodies] end;
      [exact (nonempty eq_refl)|cbn in allowed; discriminate allowed].
Qed.

Lemma direct_block_checks_complete {Σ0 : global_env} {raw ind r} :
  staged_declarations_translation Σ0.(declarations) raw ->
  (forall md, lookup_env Σ0 ind = Some (InductiveDecl md) -> md.(ind_bodies) <> []) ->
  check_recursivity_kind (lookup_env Σ0) ind r ->
  is_true (direct_check_recursivity_kind raw ind r) /\
  (is_true (check_no_projections (lookup_env Σ0) ind) -> is_true (direct_check_no_projections raw ind)).
Proof.
  intros translated nonempty.
  unfold direct_check_recursivity_kind, check_recursivity_kind, direct_check_no_projections, check_no_projections.
  destruct (lookup_env Σ0 ind) as [[cb|md]|] eqn:source; try discriminate.
  move/andP => [finite eliminable].
  destruct (direct_inductive_translation_complete translated source eliminable (nonempty _ eq_refl))
    as [rmd [found [same bodies]]].
  rw found same. split.
  - apply/andP; split; [exact finite|].
    rw (direct_map_option_out_forallb _
      (fun idecl => is_allowed_ind_elimination idecl.(ind_kelim) sSProp)
      (fun idecl => is_allowed_ind_elimination (Some idecl.(Ast.Env.ind_kelim)) sSProp) _ _ bodies);
      [|exact eliminable].
    intros x y body. unfold trans_one_ind_body in body.
    destruct x.(ind_kelim) as [k|] eqn:kelim; [|discriminate]. injection body as <-. reflexivity.
  - intro projections.
    rw (direct_map_option_out_forallb _ (fun idecl => negb (eta_record idecl))
      (fun idecl => negb (template_eta_record idecl)) _ _ bodies);
      [|exact projections].
    intros x y body. now rw (template_translated_eta_record _ _ _ _ _ _ body).
Qed.

Section Typed.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ).

Lemma direct_sorted_not_product (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
    {Γ t r na sA sB A B} :
  Σ ;;; Γ |- t : tSort r -> Σ ;;; Γ |- t : tProd na sA sB A B -> False.
Proof using wfΣ hInj gcc pc pst.
  intros hS hf.
  pose proof (ch := PCUICAnnotatedTypingUnique.typing_unique wfΣ Γ t _ _ hS hf).
  exact (chain_sort_product_absurd wfΣ hInj hNorm (typing_wf_local hS)
    (PCUICWfUniverses.typing_wf_sort wfΣ hS) ch).
Qed.

Lemma direct_typed_destInd (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
    {Γ t T x} :
  Σ ;;; Γ |- t : T -> direct_destInd (trans t) = Some x -> destInd (strip_up t) = Some x.
Proof using wfΣ hInj gcc pc pst.
  induction t in Γ, T |- *; intros ht found; cbn [trans] in found.
  all: try (rw direct_destInd_mkApps in found).
  all: cbn [direct_destInd trans_prim] in found; try discriminate.
  - destruct (PCUICConversionBoundary.inversion_tUp ht) as [code _].
    exact (IHt _ _ code found).
  - destruct (inversion_App_parts ht) as [_ [_ [hf _]]].
    pose proof (IHt3 _ _ hf found) as head. exfalso.
    destruct t3; cbn [strip_up destInd] in head; try discriminate.
    + destruct (PCUICConversionBoundary.inversion_tUp hf) as (code & target & order).
      exact (direct_sorted_not_product hNorm (type_Up _ _ _ _ _ code target order) hf).
    + destruct (direct_typing_ind_sort hf) as [r hI].
      exact (direct_sorted_not_product hNorm hI hf).
  - exact found.
  - match goal with p : prim_val |- _ => destruct p as [? []]; discriminate end.
  - destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts ht)
      as (na' & sA' & sB' & A' & B' & s0 & sT & sU & eP & hf & _).
    subst. pose proof (IHt2 _ _ hf found) as head. exfalso.
    destruct t2; cbn [strip_up destInd] in head; try discriminate.
    + destruct (PCUICConversionBoundary.inversion_tUp hf) as (code & target & order).
      exact (direct_sorted_not_product hNorm (type_Up _ _ _ _ _ code target order) hf).
    + destruct (direct_typing_ind_sort hf) as [r hI].
      exact (direct_sorted_not_product hNorm hI hf).
Qed.



Lemma direct_decompose_typed {Γ Δ t T} :
  Σ ;;; Γ ,,, Δ |- t : T ->
  let '(ctx, c) := decompose_prod_assum_up Δ t in ∑ T', Σ ;;; Γ ,,, ctx |- c : T'.
Proof using wfΣ gcc pc pst.
  induction t in Δ, T |- *; intro h; cbn [decompose_prod_assum_up]; try (now exists T).
  - destruct (PCUICConversionBoundary.inversion_tUp h) as [code _]. exact (IHt Δ _ code).
  - exact (IHt2 (Δ ,, vass na sA t1) _ (inversion_Prod_codom h)).
  - destruct (inversion_LetIn_body (wfΣ := wfΣ) h) as [A hb].
    exact (IHt3 (Δ ,, vdef na sB t1 t2) _ hb).
Qed.

Lemma direct_inversion_LetIn_exact {Γ} {na : aname} {sd b B t A T} :
  Σ ;;; Γ |- tLetIn na sd b B t A : T -> Σ ;;; Γ ,, vdef na sd b B |- t : A.
Proof using Type.
  clear wfΣ hInj. intros H. depind H.
  1: assumption.
  all: eauto.
Qed.

(** No arity lift sits on the telescope spine of a type: it is a function.
    The statement ranges over the instances of the term so that a let can be
    crossed by substituting its definition. *)
Lemma direct_telescope_plain_typed (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) t :
  forall target Γ T r, telescope_same t target -> Σ ;;; Γ |- target : T ->
    PCUICConversionChain.Chain Σ Γ T (tSort r) -> wf_sort Σ r -> telescope_plain t.
Proof using wfΣ hInj gcc pc pst.
  induction t; intros target Γ0 T0 r0 same typed ch wr; cbn [telescope_plain]; try exact I.
  all: destruct target; cbn [telescope_same] in same; try contradiction.
  - destruct (PCUICConversionBoundary.inversion_tUp typed) as (code & _).
    exact (IHt _ _ _ _ same code ltac:(constructor) (PCUICWfUniverses.typing_wf_sort wfΣ code)).
  - pose proof (code := inversion_Prod_codom typed).
    exact (IHt2 _ _ _ _ same code ltac:(constructor) (PCUICWfUniverses.typing_wf_sort wfΣ code)).
  - destruct (PCUICAnnotatedTypingUnique.typing_head_chain typed) as [X [head chX]]. depelim head.
    pose proof (body := direct_inversion_LetIn_exact typed).
    exact (IHt3 _ _ _ _ (telescope_same_subst [_] _ _ 0 same)
      (PCUICSubstitution.substitution_let body) (PCUICConversionChain.chain_trans chX ch) wr).
  - destruct (PCUICAnnotatedTypingUnique.typing_head_chain typed) as [X [head chX]]. depelim head.
    destruct (ComputationalSoundness.inversion_tUpA_parts typed)
      as (na' & sA' & sB' & A' & B' & s0 & sT & sU & eP & rest).
    rewrite eP in chX. cbn [arity_up] in chX.
    exact (chain_sort_product_absurd wfΣ hInj hNorm (typing_wf_local typed) wr
      (PCUICConversionChain.chain_sym (PCUICConversionChain.chain_trans chX ch))).
Qed.

Lemma direct_smash_typed {Γ ctx c T arg d} :
  Σ ;;; Γ ,,, ctx |- c : T ->
  nth_error (List.rev (smash_context [] ctx)) arg = Some d ->
  ∑ Γ' s, Σ ;;; Γ' |- d.(decl_type) : tSort s.
Proof using wfΣ gcc pc pst.
  intros hc selected.
  pose proof (hw := annotated_wf_smash (wfΣ := wfΣ) (typing_wf_local hc)).
  pose proof (bound := nth_error_Some_length selected). rw List.length_rev in bound.
  rw nth_error_rev_inv in selected; [exact bound|].
  set (k := #|smash_context [] ctx| - S arg) in selected.
  assert (inside : nth_error (Γ ,,, smash_context [] ctx) k = Some d).
  { unfold app_context. rw nth_error_app1; [unfold k; lia|exact selected]. }
  pose proof (hj := All_local_env_nth_error hw inside).
  destruct hj as [_ [s [hs _]]]. exists (skipn (S k) (Γ ,,, smash_context [] ctx)), s. exact hs.
Qed.

Lemma direct_def_typed {Γ d} :
  on_def_type (lift_typing1 (typing Σ)) Γ d -> Σ ;;; Γ ,,, [] |- d.(dtype) : tSort d.(dsort).
Proof using Type. intro h. exact (unlift_TypUniv h). Qed.

Lemma direct_def_plain (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) {Γ d} :
  on_def_type (lift_typing1 (typing Σ)) Γ d -> telescope_plain d.(dtype).
Proof using wfΣ hInj gcc pc pst.
  intro typed. pose proof (sorted := direct_def_typed typed).
  exact (direct_telescope_plain_typed hNorm _ _ _ _ _ (telescope_same_refl _) sorted
    ltac:(constructor) (PCUICWfUniverses.typing_wf_sort wfΣ sorted)).
Qed.

Lemma direct_check_one_fix_sound (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) {Γ d mind} :
  on_def_type (lift_typing1 (typing Σ)) Γ d ->
  direct_check_one_fix (template_erased_definition d) = Some mind -> check_one_fix d = Some mind.
Proof using wfΣ hInj gcc pc pst.
  intro typed. pose proof (decomposed := direct_decompose_typed (direct_def_typed typed)).
  pose proof (plain := direct_def_plain hNorm typed).
  destruct d as [na ty b arg s]. unfold direct_check_one_fix, check_one_fix, template_erased_definition.
  cbn [TemplateBasicAst.dtype TemplateBasicAst.rarg dtype rarg] in *.
  change (direct_decompose_prod_assum [] (trans ty)) with (direct_decompose_prod_assum (trans_local []) (trans ty)).
  rw (direct_decompose_prod_assum_trans _ _ plain).
  destruct (decompose_prod_assum_up [] ty) as [ctx c] eqn:split. destruct decomposed as [T hc].
  change (direct_smash_context [] (trans_local ctx)) with (direct_smash_context (trans_local []) (trans_local ctx)).
  rw direct_smash_context_trans. unfold trans_local. rw -map_rev nth_error_map.
  destruct (nth_error (List.rev (smash_context [] ctx)) arg) as [argd|] eqn:selected; [|discriminate].
  cbn [option_map trans_decl TemplateBasicAst.decl_type].
  destruct (direct_destInd (trans argd.(decl_type))) as [[[m i] u]|] eqn:found; [|discriminate].
  intro same. destruct (direct_smash_typed hc selected) as [Γ' [s' typedArg]].
  now rw (direct_typed_destInd hNorm typedArg found).
Qed.

Lemma direct_check_one_cofix_sound (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) {Γ d mind} :
  on_def_type (lift_typing1 (typing Σ)) Γ d ->
  direct_check_one_cofix (template_erased_definition d) = Some mind -> check_one_cofix d = Some mind.
Proof using wfΣ hInj gcc pc pst.
  intro typed. pose proof (decomposed := direct_decompose_typed (direct_def_typed typed)).
  pose proof (plain := direct_def_plain hNorm typed).
  destruct d as [na ty b arg s]. unfold direct_check_one_cofix, check_one_cofix, template_erased_definition.
  cbn [TemplateBasicAst.dtype dtype] in *.
  change (direct_decompose_prod_assum [] (trans ty)) with (direct_decompose_prod_assum (trans_local []) (trans ty)).
  rw (direct_decompose_prod_assum_trans _ _ plain).
  destruct (decompose_prod_assum_up [] ty) as [ctx c] eqn:split. destruct decomposed as [T hc].
  destruct (direct_destInd (trans c)) as [[[m i] u]|] eqn:found; [|discriminate].
  intro same. now rw (direct_typed_destInd hNorm hc found).
Qed.

Lemma direct_checks_sound {Γ} (check : def sort term -> option kername)
    (direct : TemplateBasicAst.def Ast.term -> option kername) mfix inds :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  (forall d mind, on_def_type (lift_typing1 (typing Σ)) Γ d ->
    direct (template_erased_definition d) = Some mind -> check d = Some mind) ->
  map_option_out (map direct (map template_erased_definition mfix)) = Some inds ->
  map_option_out (map check mfix) = Some inds.
Proof using Type.
  intros typed sound. induction typed as [|d mfix head tail ih] in inds |- *; cbn; [easy|].
  destruct (direct (template_erased_definition d)) as [m|] eqn:found; [|discriminate].
  rw (sound _ _ head found).
  destruct (map_option_out (map direct (map template_erased_definition mfix))) as [ms|]; [|discriminate].
  intro same. injection same as <-. now rw (ih _ eq_refl).
Qed.

Lemma direct_wf_fixpoint_sound (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) {Γ raw mfix} :
  staged_declarations_translation Σ.1.(declarations) raw ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  direct_wf_fixpoint raw (map template_erased_definition mfix) -> wf_fixpoint Σ mfix.
Proof using wfΣ hInj gcc pc pst.
  intros translated typed bodies. unfold direct_wf_fixpoint, wf_fixpoint, wf_fixpoint_gen.
  move/andP => [lambdas rest]. apply/andP; split.
  - rw forallb_map in lambdas. clear -wfΣ hInj hNorm gcc pc pst bodies lambdas.
    set (ctx := fix_context mfix) in bodies. clearbody ctx. revert lambdas.
    induction bodies as [|d mfix' body _ ih]; [reflexivity|].
    cbn [forallb template_erased_definition TemplateBasicAst.dbody] in |- *.
    move/andP => [l ls]. apply/andP; split; [|exact (ih ls)].
    change (is_true (isLambda_up d.(dbody))). rewrite -direct_isLambda_up. exact l.
  - revert rest.
    destruct (map_option_out (map direct_check_one_fix (map template_erased_definition mfix)))
      as [[|ind inds]|] eqn:checks; try discriminate.
    rw (direct_checks_sound _ _ _ _ typed (fun d m => direct_check_one_fix_sound hNorm) checks).
    move/andP => [/andP [same kind] projections].
    apply/andP; split; [apply/andP; split|].
    + exact same.
    + exact (direct_check_recursivity_kind_sound translated kind).
    + exact (direct_check_no_projections_sound translated projections).
Qed.

Lemma direct_wf_cofixpoint_sound (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) {Γ raw mfix} :
  staged_declarations_translation Σ.1.(declarations) raw ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  direct_wf_cofixpoint raw (map template_erased_definition mfix) -> wf_cofixpoint Σ mfix.
Proof using wfΣ hInj gcc pc pst.
  intros translated typed. unfold direct_wf_cofixpoint, wf_cofixpoint, wf_cofixpoint_gen.
  destruct (map_option_out (map direct_check_one_cofix (map template_erased_definition mfix)))
    as [[|ind inds]|] eqn:checks; try discriminate.
  rw (direct_checks_sound _ _ _ _ typed (fun d m => direct_check_one_cofix_sound hNorm) checks).
  move/andP => [same kind]. apply/andP; split; [exact same|].
  exact (direct_check_recursivity_kind_sound translated kind).
Qed.
(** ** Completeness under typing

    The kernel's verdict concerns a declared block, which has a body; the
    staged entry is then completed. *)

Lemma direct_declared_block_nonempty {Γ i u l T} :
  Σ ;;; Γ |- tInd i u l : T ->
  forall md, lookup_env Σ i.(inductive_mind) = Some (InductiveDecl md) -> md.(ind_bodies) <> [].
Proof using wfΣ gcc pc pst.
  intros hI md source.
  destruct (inversion_tInd hI) as (mdecl & idecl & _ & [declared nth] & _).
  pose proof (look := declared_minductive_to_gen (wfΣ := wfΣ) declared).
  unfold declared_minductive_gen in look. rw source in look. injection look as <-.
  intro empty. rw empty in nth. destruct i.(inductive_ind); discriminate nth.
Qed.

Lemma direct_check_one_fix_nonempty {Γ d mind} :
  on_def_type (lift_typing1 (typing Σ)) Γ d -> check_one_fix d = Some mind ->
  forall md, lookup_env Σ mind = Some (InductiveDecl md) -> md.(ind_bodies) <> [].
Proof using wfΣ gcc pc pst.
  intro typed. pose proof (decomposed := direct_decompose_typed (direct_def_typed typed)).
  destruct d as [na ty b arg s]. unfold check_one_fix. cbn [dtype rarg] in *.
  destruct (decompose_prod_assum_up [] ty) as [ctx c]. destruct decomposed as [T hc].
  destruct (nth_error (List.rev (smash_context [] ctx)) arg) as [argd|] eqn:selected; [|discriminate].
  destruct (direct_smash_typed hc selected) as [Γ' [s' typedArg]].
  destruct (PCUICNormalCoreSize.strip_up_typed typedArg) as [T' stripped].
  destruct (strip_up argd.(decl_type)); cbn [destInd]; try discriminate.
  destruct ind as [m k]. intro same. injection same as <-. exact (direct_declared_block_nonempty stripped).
Qed.

Lemma direct_check_one_cofix_nonempty {Γ d mind} :
  on_def_type (lift_typing1 (typing Σ)) Γ d -> check_one_cofix d = Some mind ->
  forall md, lookup_env Σ mind = Some (InductiveDecl md) -> md.(ind_bodies) <> [].
Proof using wfΣ gcc pc pst.
  intro typed. pose proof (decomposed := direct_decompose_typed (direct_def_typed typed)).
  destruct d as [na ty b arg s]. unfold check_one_cofix. cbn [dtype] in *.
  destruct (decompose_prod_assum_up [] ty) as [ctx c]. destruct decomposed as [T hc].
  destruct (PCUICNormalCoreSize.strip_up_typed hc) as [T' stripped].
  destruct (strip_up c); cbn [destInd]; try discriminate.
  destruct ind as [m k]. intro same. injection same as <-. exact (direct_declared_block_nonempty stripped).
Qed.

Lemma direct_wf_fixpoint_complete {Γ raw mfix} :
  staged_declarations_translation Σ.1.(declarations) raw ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  wf_fixpoint Σ mfix -> direct_wf_fixpoint raw (map template_erased_definition mfix).
Proof using wfΣ gcc pc pst.
  intros translated typed. unfold direct_wf_fixpoint, wf_fixpoint, wf_fixpoint_gen.
  move/andP => [lambdas rest]. apply/andP; split.
  - rw forallb_map. clear -lambdas. induction mfix as [|d mfix' ih]; [reflexivity|].
    cbn [forallb template_erased_definition TemplateBasicAst.dbody] in lambdas |- *.
    move/andP: lambdas => [l ls]. apply/andP; split; [rewrite direct_isLambda_up; exact l|exact (ih ls)].
  - revert rest.
    destruct (map_option_out (map check_one_fix mfix)) as [[|ind inds]|] eqn:checks; try discriminate.
    rw (direct_checks_complete _ _ _ _ direct_check_one_fix_complete checks).
    move/andP => [/andP [same kind] projections].
    assert (nonempty : forall md, lookup_env Σ ind = Some (InductiveDecl md) -> md.(ind_bodies) <> []).
    { destruct mfix as [|d mfix']; [discriminate checks|].
      cbn in checks. destruct (check_one_fix d) as [m|] eqn:first; [|discriminate].
      destruct (map_option_out _); [|discriminate]. injection checks as em el. subst ind.
      depelim typed. match goal with o : on_def_type _ _ d |- _ => exact (direct_check_one_fix_nonempty o first) end. }
    destruct (direct_block_checks_complete translated nonempty kind) as [kind' projections'].
    apply/andP; split; [apply/andP; split|].
    + exact same.
    + exact kind'.
    + exact (projections' projections).
Qed.

Lemma direct_wf_cofixpoint_complete {Γ raw mfix} :
  staged_declarations_translation Σ.1.(declarations) raw ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  wf_cofixpoint Σ mfix -> direct_wf_cofixpoint raw (map template_erased_definition mfix).
Proof using wfΣ gcc pc pst.
  intros translated typed. unfold direct_wf_cofixpoint, wf_cofixpoint, wf_cofixpoint_gen.
  destruct (map_option_out (map check_one_cofix mfix)) as [[|ind inds]|] eqn:checks; try discriminate.
  rw (direct_checks_complete _ _ _ _ direct_check_one_cofix_complete checks).
  move/andP => [same kind].
  assert (nonempty : forall md, lookup_env Σ ind = Some (InductiveDecl md) -> md.(ind_bodies) <> []).
  { destruct mfix as [|d mfix']; [discriminate checks|].
    cbn in checks. destruct (check_one_cofix d) as [m|] eqn:first; [|discriminate].
    destruct (map_option_out _); [|discriminate]. injection checks as em el. subst ind.
    depelim typed. match goal with o : on_def_type _ _ d |- _ => exact (direct_check_one_cofix_nonempty o first) end. }
  destruct (direct_block_checks_complete translated nonempty kind) as [kind' _].
  apply/andP; split; [exact same|exact kind'].
Qed.

(** The checks decide the kernel's restrictions on a typed block. *)
Theorem direct_wf_fixpoint_agrees (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) {Γ raw mfix} :
  staged_declarations_translation Σ.1.(declarations) raw ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  direct_wf_fixpoint raw (map template_erased_definition mfix) = true <-> wf_fixpoint Σ mfix.
Proof using wfΣ hInj gcc pc pst.
  intros translated typed bodies. split.
  - exact (direct_wf_fixpoint_sound hNorm translated typed bodies).
  - exact (direct_wf_fixpoint_complete translated typed).
Qed.

Theorem direct_wf_cofixpoint_agrees (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) {Γ raw mfix} :
  staged_declarations_translation Σ.1.(declarations) raw ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  direct_wf_cofixpoint raw (map template_erased_definition mfix) = true <-> wf_cofixpoint Σ mfix.
Proof using wfΣ hInj gcc pc pst.
  intros translated typed. split.
  - exact (direct_wf_cofixpoint_sound hNorm translated typed).
  - exact (direct_wf_cofixpoint_complete translated typed).
Qed.
End Typed.
