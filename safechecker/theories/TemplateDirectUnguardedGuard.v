(* Distributed under the terms of the MIT license. *)
(** * The direct checker's oracle for the unguarded kernel

    At the guard [accept_all_guard] the kernel's guard holds of every block
    and asks for no obligation, so of [direct_recursive_guard_spec] only the
    syntactic restrictions [wf_fixpoint] and [wf_cofixpoint] remain.  The
    oracle below decides them on the Template block it is given, reading
    inductive declarations from the staged environment.

    A Template term does not determine its PCUIC source: [trans] flattens an
    application whose head is an inductive node into the node's spine, so
    [tApp (tInd i u l) a] and [tInd i u (l ++ [a])] have one image.  The first
    is never well typed (an inductive node has a sort as its type, not a
    product; [Property1] says these are not convertible), and the declared
    types are typed.  This is why the oracle's specification below assumes
    [Property1], which [direct_inductive_resources] supplies. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICTelescopeWf PCUICAnnotatedSmash PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
  PCUICNormalSound PCUICComputationalNormalSound PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionAgreements TemplateStagedEnvironment
  TemplateDirectProjectionFields TemplateDirectCheckRecursive TemplateDirectInductiveCheck
  TemplateDirectInductiveCorrectness TemplateDirectKernelEnvironment TemplateGuardSpecification.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
From Partial Require Import Util Partial.
From MetaRocq.SafeChecker Require Import PCUICUncheckedGuard.
#[local] Existing Instances accept_all_guard accept_all_guard_correct.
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

(** The oracle: the kernel's syntactic restrictions on recursive blocks, and
    no guard. *)
Definition direct_unguarded_guard : direct_staged_guard :=
  fun _ _ _ ds is_cofix _ mfix =>
    if is_cofix then direct_wf_cofixpoint ds mfix else direct_wf_fixpoint ds mfix.

(** ** Translation of the checks *)

Lemma direct_isLambda_mkApps h l : Ast.isLambda h = false -> Ast.isLambda (Ast.mkApps h l) = false.
Proof. intro h0. destruct l; [exact h0|]. cbn [Ast.mkApps]. now destruct h. Qed.

Lemma direct_isLambda_trans t : Ast.isLambda (trans t) = isLambda t.
Proof.
  destruct t; cbn [trans isLambda]; try reflexivity.
  all: try (apply direct_isLambda_mkApps; reflexivity).
  - cbn [Ast.mkApps]. destruct (trans t3); reflexivity.
  - match goal with p : prim_val |- _ => destruct p as [? []]; reflexivity end.
Qed.

Lemma direct_decompose_prod_assum_trans Δ t :
  direct_decompose_prod_assum (trans_local Δ) (trans t) =
  let '(ctx, c) := decompose_prod_assum Δ t in (trans_local ctx, trans c).
Proof.
  induction t in Δ |- *; try reflexivity.
  all: try (cbn [trans decompose_prod_assum trans_prim]; unfold Ast.mkApps;
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
    reflexivity).
  - cbn [trans direct_decompose_prod_assum decompose_prod_assum].
    match goal with |- context [decompose_prod_assum (Δ ,, ?d) _] => exact (IHt2 (Δ ,, d)) end.
  - cbn [trans direct_decompose_prod_assum decompose_prod_assum].
    match goal with |- context [decompose_prod_assum (Δ ,, ?d) _] => exact (IHt3 (Δ ,, d)) end.
  - match goal with p : prim_val |- _ => destruct p as [? []]; reflexivity end.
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
Lemma direct_typing_ind_sort {cf : checker_flags} {Σ : global_env_ext} {Γ i u l T} :
  Σ ;;; Γ |- tInd i u l : T -> ∑ r, Σ ;;; Γ |- tInd i u l : tSort r.
Proof.
  intro h. depind h; [eexists; econstructor; eassumption|eauto].
Qed.

Section Typed.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Lemma direct_ind_not_product {Γ i u l na sA sB A B} :
  Σ ;;; Γ |- tInd i u l : tProd na sA sB A B -> False.
Proof using wfΣ hInj.
  intro hf. destruct (direct_typing_ind_sort hf) as [r hI].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hf) as [s hP].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hI) as [s' hS].
  pose proof (ComputationalSoundness.typing_types_comparison wfΣ hf hI hP) as c.
  destruct (property1_product_left hInj Γ Conv na sA sB A B (tSort r) s s' s
    (TypingCertificates.dn_whnf_prod _ _ _ _ _ _ _) (TypingCertificates.dn_whnf_sort _ _ _) hP hS c) as (? & ? & ? & ? & ? & same & _).
  discriminate same.
Qed.

Lemma direct_typed_destInd {Γ t T x} :
  Σ ;;; Γ |- t : T -> direct_destInd (trans t) = Some x -> destInd t = Some x.
Proof using wfΣ hInj.
  induction t in Γ, T |- *; intros ht found; cbn [trans] in found.
  all: try (rw direct_destInd_mkApps in found).
  all: cbn [direct_destInd trans_prim] in found; try discriminate.
  - destruct (inversion_App_parts ht) as [_ [_ [hf _]]].
    pose proof (IHt3 _ _ hf found) as head.
    destruct t3; try discriminate. exfalso. exact (direct_ind_not_product hf).
  - exact found.
  - match goal with p : prim_val |- _ => destruct p as [? []]; discriminate end.
Qed.

Lemma direct_decompose_typed {Γ Δ t T} :
  Σ ;;; Γ ,,, Δ |- t : T ->
  let '(ctx, c) := decompose_prod_assum Δ t in ∑ T', Σ ;;; Γ ,,, ctx |- c : T'.
Proof using wfΣ.
  induction t in Δ, T |- *; intro h; cbn [decompose_prod_assum]; try (now exists T).
  - exact (IHt2 (Δ ,, vass na sA t1) _ (inversion_Prod_codom h)).
  - destruct (inversion_LetIn_body (wfΣ := wfΣ) h) as [A hb].
    exact (IHt3 (Δ ,, vdef na sB t1 t2) _ hb).
Qed.

Lemma direct_smash_typed {Γ ctx c T arg d} :
  Σ ;;; Γ ,,, ctx |- c : T ->
  nth_error (List.rev (smash_context [] ctx)) arg = Some d ->
  ∑ Γ' s, Σ ;;; Γ' |- d.(decl_type) : tSort s.
Proof using wfΣ.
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

Lemma direct_check_one_fix_sound {Γ d mind} :
  on_def_type (lift_typing1 (typing Σ)) Γ d ->
  direct_check_one_fix (template_erased_definition d) = Some mind -> check_one_fix d = Some mind.
Proof using wfΣ hInj.
  intro typed. pose proof (decomposed := direct_decompose_typed (direct_def_typed typed)).
  destruct d as [na ty b arg s]. unfold direct_check_one_fix, check_one_fix, template_erased_definition.
  cbn [TemplateBasicAst.dtype TemplateBasicAst.rarg dtype rarg] in *.
  change (direct_decompose_prod_assum [] (trans ty)) with (direct_decompose_prod_assum (trans_local []) (trans ty)).
  rw direct_decompose_prod_assum_trans.
  destruct (decompose_prod_assum [] ty) as [ctx c] eqn:split. destruct decomposed as [T hc].
  change (direct_smash_context [] (trans_local ctx)) with (direct_smash_context (trans_local []) (trans_local ctx)).
  rw direct_smash_context_trans. unfold trans_local. rw -map_rev nth_error_map.
  destruct (nth_error (List.rev (smash_context [] ctx)) arg) as [argd|] eqn:selected; [|discriminate].
  cbn [option_map trans_decl TemplateBasicAst.decl_type].
  destruct (direct_destInd (trans argd.(decl_type))) as [[[m i] u]|] eqn:found; [|discriminate].
  intro same. destruct (direct_smash_typed hc selected) as [Γ' [s' typedArg]].
  now rw (direct_typed_destInd typedArg found).
Qed.

Lemma direct_check_one_cofix_sound {Γ d mind} :
  on_def_type (lift_typing1 (typing Σ)) Γ d ->
  direct_check_one_cofix (template_erased_definition d) = Some mind -> check_one_cofix d = Some mind.
Proof using wfΣ hInj.
  intro typed. pose proof (decomposed := direct_decompose_typed (direct_def_typed typed)).
  destruct d as [na ty b arg s]. unfold direct_check_one_cofix, check_one_cofix, template_erased_definition.
  cbn [TemplateBasicAst.dtype dtype] in *.
  change (direct_decompose_prod_assum [] (trans ty)) with (direct_decompose_prod_assum (trans_local []) (trans ty)).
  rw direct_decompose_prod_assum_trans.
  destruct (decompose_prod_assum [] ty) as [ctx c] eqn:split. destruct decomposed as [T hc].
  destruct (direct_destInd (trans c)) as [[[m i] u]|] eqn:found; [|discriminate].
  intro same. now rw (direct_typed_destInd hc found).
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

Lemma direct_wf_fixpoint_sound {Γ raw mfix} :
  staged_declarations_translation Σ.1.(declarations) raw ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  direct_wf_fixpoint raw (map template_erased_definition mfix) -> wf_fixpoint Σ mfix.
Proof using wfΣ hInj.
  intros translated typed. unfold direct_wf_fixpoint, wf_fixpoint, wf_fixpoint_gen.
  move/andP => [lambdas rest]. apply/andP; split.
  - rw forallb_map in lambdas. erewrite forallb_ext; [exact lambdas|].
    intro d. cbn [template_erased_definition TemplateBasicAst.dbody]. symmetry. exact (direct_isLambda_trans _).
  - revert rest.
    destruct (map_option_out (map direct_check_one_fix (map template_erased_definition mfix)))
      as [[|ind inds]|] eqn:checks; try discriminate.
    rw (direct_checks_sound _ _ _ _ typed (fun d m => direct_check_one_fix_sound) checks).
    move/andP => [/andP [same kind] projections].
    apply/andP; split; [apply/andP; split|].
    + exact same.
    + exact (direct_check_recursivity_kind_sound translated kind).
    + exact (direct_check_no_projections_sound translated projections).
Qed.

Lemma direct_wf_cofixpoint_sound {Γ raw mfix} :
  staged_declarations_translation Σ.1.(declarations) raw ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  direct_wf_cofixpoint raw (map template_erased_definition mfix) -> wf_cofixpoint Σ mfix.
Proof using wfΣ hInj.
  intros translated typed. unfold direct_wf_cofixpoint, wf_cofixpoint, wf_cofixpoint_gen.
  destruct (map_option_out (map direct_check_one_cofix (map template_erased_definition mfix)))
    as [[|ind inds]|] eqn:checks; try discriminate.
  rw (direct_checks_sound _ _ _ _ typed (fun d m => direct_check_one_cofix_sound) checks).
  move/andP => [same kind]. apply/andP; split; [exact same|].
  exact (direct_check_recursivity_kind_sound translated kind).
Qed.
End Typed.

(** ** The oracle's specification at [accept_all_guard] *)

Lemma direct_unguarded_guard_spec {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) univs udecl retro raw :
  staged_declarations_translation Σ.1.(declarations) raw ->
  direct_recursive_guard_spec (Σ := Σ) (direct_unguarded_guard univs udecl retro raw).
Proof.
  intros translated is_cofix Γ mfix wfΓ types bodies accepted.
  destruct is_cofix; cbn [direct_unguarded_guard] in accepted.
  - split; [exact I|].
    exact (direct_wf_cofixpoint_sound wfΣ hInj translated types accepted).
  - split; [exact I|]. split.
    + exact (direct_wf_fixpoint_sound wfΣ hInj translated types accepted).
    + apply sq. constructor.
Qed.

(** The direct checker's resources at [accept_all_guard] with this oracle, given the
    three metatheoretic properties every certificate of the direct checker
    assumes.  Without a guard condition normalization fails for non-terminating
    fixpoints, so this is a conditional statement and not a closed
    certificate. *)
Lemma direct_unguarded_resources {cf : checker_flags}
    (injectivity : forall Σ : global_env_ext, wf Σ -> ∥ Property1 Σ ∥)
    (normalization : forall Σ : global_env_ext, wf Σ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
    (comparison : forall Σ : global_env_ext, wf Σ -> ∥ DeclarativeComparisonInjectivity Σ ∥) :
  direct_inductive_resources direct_unguarded_guard.
Proof.
  split; try assumption.
  intros Σ raw wfΣ translated. destruct (injectivity Σ wfΣ) as [hInj].
  apply sq. exact (direct_unguarded_guard_spec wfΣ hInj _ _ _ _ translated).
Qed.

(** The direct checker with this oracle is sound at [accept_all_guard], given the
    three properties.  The oracle does not coincide with the guard in the
    sense of [TemplateGuardCoincide] (its soundness needs [Property1]), so
    this is stated for the checker's run rather than as a
    [direct_kernel_environment_certificate]. *)
Lemma direct_unguarded_environment_correct {cf : checker_flags}
    (injectivity : forall Σ : global_env_ext, wf Σ -> ∥ Property1 Σ ∥)
    (normalization : forall Σ : global_env_ext, wf Σ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
    (comparison : forall Σ : global_env_ext, wf Σ -> ∥ DeclarativeComparisonInjectivity Σ ∥) raw :
  exists result, direct_kernel_environment use_sprop direct_unguarded_guard raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ Σ, wf Σ * (trans_global_env Σ = Some checked) ∥
    end.
Proof.
  exact (direct_kernel_environment_correct _
    (direct_unguarded_resources injectivity normalization comparison) raw).
Qed.

(** The oracle as the direct checker's Template guard. *)
Definition direct_unguarded_template_guard : TemplateGuardChecker :=
  {| template_guard := direct_unguarded_guard |}.

(** It vouches for the obligations: there are none. *)
Definition direct_unguarded_guard_obligations {cf : checker_flags} :
  @TemplateGuardObligations cf accept_all_guard direct_unguarded_template_guard :=
  template_guard_obligations_none (fun _ _ => eq_refl).
