From Equations.Prop Require Import DepElim.
(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Common Require Import BasicAst Kernames Universes Primitive StringLit.
From MetaRocq.Utils Require Import ReflectEq.
From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.Export Require TemplateContract.
From MetaRocq.PCUIC Require Import PCUICAlphaAdmissible PCUICConversionBoundary.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateLNReferenceLeaves TemplateLNKernelConversion
  TemplateLNKernelSubstitution TemplateLNKernelReadback.
From Partial Require Import Util Partial.
From MetaRocq.PCUIC.Conversion Require Import PCUICContextSelfInstantiation
  PCUICArityRaise PCUICChainCollapse PCUICRaiseJoin.
From MetaRocq.PCUIC Require Import PCUICConversionChain.
From MetaRocq.UntypedSafeChecker Require UntypedCompletenessSteps UntypedNeutralCompleteness.
From MetaRocq.SafeChecker Require Import TemplateAnnotationSearch TemplateConversionAgreements TemplateBidirectional TemplateRecursiveTyping.
From MetaRocq.SafeChecker Require Import TemplateDirectCheckApplication
  TemplateDirectCheckEliminations TemplateDirectConversionModel.
From MetaRocq.SafeChecker Require TemplateCheckCompleteness TemplateRecovery TemplateDirectCheckCompleteness.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec PCUICPrimitive PCUICPrimitiveFree
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require PCUICRaiseLift.
From MetaRocq.Utils Require Import MRSquash MRProd.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralInference.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaCorrectness
  TemplateConversionSimulations TemplateConversionEnvironmentModel
  TemplateConversionBackend TemplateConversionFoundations.
From MetaRocq.PCUIC.Syntax Require Import PCUICClosed.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivitySoundness.
From MetaRocq.PCUIC Require Import PCUICContextSubst PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICContextSelfInstantiation.
From MetaRocq.SafeChecker Require Import TemplateDirectCheck TemplateConversionAgreements TemplateAnnotationSearch.
From MetaRocq.PCUIC Require Import PCUICCases PCUICEquality PCUICAnnotatedSpine PCUICSubstitution PCUICAnnotatedTypingUnique.
From MetaRocq.Utils Require Import All_Forall.
From MetaRocq.Utils Require MRList.
From Stdlib Require Import Bool.
From MetaRocq.SafeChecker Require Import TemplateCaseTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp.
Import ListNotations.

From MetaRocq.PCUIC Require PCUICProjectionRetyping PCUICAnnotatedProjection.
From MetaRocq.PCUIC Require Import PCUICGlobalEnv.
From MetaRocq.SafeChecker Require TemplateNatContextStage TemplateLNNatShortcut.

Derive Signature for Forall2.

Module TemplateLNKernelTyping.
Module R := TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.
Module C := TemplateLNKernelConversion.
Module H := TemplateLNKernelSubstitution.
Module K := TemplateLNKernelReadback.

Section Algorithm.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison) (unfolds : TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.conversion_policy)
  (valid_sort : sort -> bool)
  (valid_instance : universes_decl -> Instance.t -> bool).

Local Abbreviation head := (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.head declarations universes unfolds).
Local Definition cumulative :=
  match unfolds with
  | TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.custom_unfolding policy =>
      TemplateLNNatShortcut.TemplateLNNatShortcut.run_short_sorted_cumul
        TemplateLNNatShortcut.TemplateLNNatShortcut.shortcut_guard TemplateNatContextStage.arithmetic_oracle_fuel declarations universes policy valid_sort valid_instance
  | TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only leaf_guard =>
      TemplateLNNatShortcut.TemplateLNNatShortcut.run_short_sorted_cumul
        leaf_guard TemplateNatContextStage.arithmetic_oracle_fuel declarations universes (fun _ => true) valid_sort valid_instance
  | _ => TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.cumulative
      declarations universes valid_sort valid_instance unfolds
  end.

Local Definition bind_some {A B} (input : partial (option A))
    (next : A -> partial (option B)) : partial (option B) :=
  p_bind input (fun result => match result with Some a => next a | None => p_ret None end).

(** A type that is already a sort, or already a product, is its own exposed
    head: only the other shapes need a run of the conversion kernel. *)
Local Definition expose_sort locals (ty : K.term) : partial K.term :=
  match K.syntax ty with
  | Ast.tSort _ => p_ret ty
  | _ => head locals Relevant ty
  end.

Local Definition expose_product locals (ty : K.term) : partial K.term :=
  match K.syntax ty with
  | Ast.tProd _ _ _ => p_ret ty
  | _ => head locals Relevant ty
  end.

Local Definition infer_sort locals inferred : partial (option sort) :=
  bind_some inferred (fun ty =>
    p_bind (expose_sort locals ty) (fun result =>
      p_ret (match K.syntax result with Ast.tSort s => Some s | _ => None end))).

Local Definition check (locals : K.context) (inferred : partial (option K.term))
    (expected : K.term) : partial (option unit).
Proof using declarations universes unfolds valid_sort valid_instance.
  exact (bind_some inferred (fun actual =>
    p_bind (cumulative locals actual expected) (fun result =>
      p_ret (match result with Some true => Some tt | _ => None end)))).
Defined.

Local Definition extend (locals : K.context) name (body : option K.term) (domain : K.term) :=
  TemplateBasicAst.mkdecl name body domain :: locals.

Local Definition apply_argument locals arg arg_type inferred :=
  bind_some inferred (fun ty =>
    p_bind (expose_product locals ty) (fun result =>
      match K.syntax result with
      | Ast.tProd _ A B =>
          bind_some (check locals arg_type (K.encode A)) (fun _ =>
            p_ret (Some (TemplateLNKernelSubstitution.instantiate [arg] (K.encode B))))
      | _ => p_ret None
      end)).

Local Fixpoint apply_arguments locals
    (args : list (K.term * partial (option K.term))) (inferred : partial (option K.term)) :=
  match args with
  | [] => inferred
  | (arg, arg_type) :: rest =>
      apply_arguments locals rest (apply_argument locals arg arg_type inferred)
  end.

(** * Applying a spine with one instantiation

    [apply_arguments] instantiates the codomain once per argument.
    [apply_spine] keeps the arguments already applied as a pending
    instantiation of the remaining codomain, and performs it only when the
    codomain is not syntactically a product, or at the end of the spine.
    Both accept the same spines of read arguments ([apply_spine_reads]). *)
Local Definition pending_at depth (values : list K.term) (body : K.term) : K.term :=
  match values with
  | [] => body
  | _ :: _ => TemplateLNKernelSubstitution.instantiate_at depth values body
  end.

Local Abbreviation pending := (pending_at 0).

Local Fixpoint apply_spine_from locals
    (accept : partial (option K.term) -> K.term -> partial (option unit))
    (args : list (K.term * partial (option K.term))) (values : list K.term) (body : K.term)
    : partial (option K.term) :=
  match args with
  | [] => p_ret (Some (pending values body))
  | (arg, arg_type) :: rest =>
      match K.syntax body with
      | Ast.tProd _ A B =>
          bind_some (accept arg_type (pending values (K.encode A))) (fun _ =>
            apply_spine_from locals accept rest (arg :: values) (K.encode B))
      | _ =>
          p_bind (expose_product locals (pending values body)) (fun result =>
            match K.syntax result with
            | Ast.tProd _ A B =>
                bind_some (accept arg_type (K.encode A)) (fun _ =>
                  apply_spine_from locals accept rest [arg] (K.encode B))
            | _ => p_ret None
            end)
      end
  end.

Local Definition apply_spine locals accept
    (args : list (K.term * partial (option K.term))) (inferred : partial (option K.term)) :=
  bind_some inferred (fun ty => apply_spine_from locals accept args [] ty).

Local Definition is_read size (value : K.term) : Prop :=
  exists b, value = K.read size (trans b).

Local Lemma encode_syntax (t : K.term) : K.encode (K.syntax t) = t.
Proof. destruct t; reflexivity. Qed.

Local Lemma product_shape (t : Ast.term) :
  (exists na A B, t = Ast.tProd na A B) \/ (forall na A B, t <> Ast.tProd na A B).
Proof. destruct t; try (right; intros; discriminate). left; eauto. Qed.

Local Lemma pending_product values body na A B :
  K.syntax body = Ast.tProd na A B ->
  K.syntax (pending values body) =
  Ast.tProd na (K.syntax (pending values (K.encode A))) (K.syntax (pending_at 1 values (K.encode B))).
Proof.
  intro shape. destruct values as [|value values]; [exact shape|].
  cbn [pending_at]. unfold TemplateLNKernelSubstitution.instantiate_at. cbn [K.syntax].
  rewrite !shared_subst_exact, shape. reflexivity.
Qed.

Local Lemma pending_cons size arg values body :
  is_read size arg -> Forall (is_read size) values ->
  TemplateLNKernelSubstitution.instantiate [arg] (pending_at 1 values body) =
  pending (arg :: values) body.
Proof.
  intros [a ->] reads. destruct values as [|value values]; [reflexivity|].
  symmetry. apply TemplateLNKernelSubstitution.instantiate_cons. exact reads.
Qed.

Local Lemma bind_some_split {A B} (input : partial (option A))
    (next : A -> partial (option B)) (result : B) :
  bind_some input next ↦ Some result ->
  exists a, (input ↦ Some a) /\ (next a ↦ Some result).
Proof.
  unfold bind_some. intros observed.
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ observed)
    as [[a|] [input_observed continued]].
  - now exists a.
  - apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in continued. discriminate.
Qed.

Local Lemma bind_some_join {A B} (input : partial (option A))
    (next : A -> partial (option B)) a b :
  input ↦ Some a -> next a ↦ Some b -> bind_some input next ↦ Some b.
Proof.
  unfold bind_some. intros observed returned.
  eapply hasdef_bind; [exact observed|exact returned].
Qed.

Local Lemma apply_argument_strict locals arg arg_type inferred result :
  apply_argument locals arg arg_type inferred ↦ Some result <->
  exists ty, (inferred ↦ Some ty) /\
    (apply_argument locals arg arg_type (p_ret (Some ty)) ↦ Some result).
Proof.
  unfold apply_argument. split.
  - intro ran. destruct (bind_some_split _ _ _ ran) as [ty [observed continued]].
    exists ty. split; [exact observed|].
    eapply bind_some_join; [apply hasdef_ret|exact continued].
  - intros [ty [observed ran]].
    destruct (bind_some_split _ _ _ ran) as [ty' [returned continued]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
    injection returned as returned. subst ty'.
    eapply bind_some_join; [exact observed|exact continued].
Qed.

Local Lemma apply_arguments_strict locals args : forall inferred result,
  apply_arguments locals args inferred ↦ Some result <->
  exists ty, (inferred ↦ Some ty) /\
    (apply_arguments locals args (p_ret (Some ty)) ↦ Some result).
Proof.
  induction args as [|[arg arg_type] rest IH]; intros inferred result; cbn [apply_arguments].
  - split.
    + intro ran. exists result. split; [exact ran|apply hasdef_ret].
    + intros [ty [observed ran]].
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in ran.
      injection ran as ran. now subst ty.
  - split.
    + intro ran. apply IH in ran. destruct ran as [mid [stepped ran]].
      apply apply_argument_strict in stepped. destruct stepped as [ty [observed stepped]].
      exists ty. split; [exact observed|]. apply IH. now exists mid.
    + intros [ty [observed ran]]. apply IH in ran. destruct ran as [mid [stepped ran]].
      apply IH. exists mid. split; [|exact ran]. apply apply_argument_strict. now exists ty.
Qed.

Local Lemma apply_spine_from_product locals accept arg arg_type rest values body na A B :
  K.syntax body = Ast.tProd na A B ->
  apply_spine_from locals accept ((arg, arg_type) :: rest) values body =
  bind_some (accept arg_type (pending values (K.encode A))) (fun _ =>
    apply_spine_from locals accept rest (arg :: values) (K.encode B)).
Proof. intro shape. cbn [apply_spine_from]. rewrite shape. reflexivity. Qed.

Local Lemma apply_spine_from_other locals accept arg arg_type rest values body :
  (forall na A B, K.syntax body <> Ast.tProd na A B) ->
  apply_spine_from locals accept ((arg, arg_type) :: rest) values body =
  p_bind (expose_product locals (pending values body)) (fun result =>
    match K.syntax result with
    | Ast.tProd _ A B =>
        bind_some (accept arg_type (K.encode A)) (fun _ =>
          apply_spine_from locals accept rest [arg] (K.encode B))
    | _ => p_ret None
    end).
Proof.
  intro other. cbn [apply_spine_from].
  destruct (K.syntax body) eqn:shape; try reflexivity.
  exfalso. first [exact (other _ _ _ eq_refl)|exact (other _ _ _ shape)].
Qed.

(** One step of [apply_spine_from] is one step of [apply_argument] on the
    pending type. *)
Local Lemma apply_spine_step size locals arg arg_type rest values body result :
  apply_spine_from locals (check locals) ((arg, arg_type) :: rest) values body ↦ Some result ->
  exists stepped values' body',
    (apply_argument locals arg arg_type (p_ret (Some (pending values body))) ↦ Some stepped) /\
    (apply_spine_from locals (check locals) rest values' body' ↦ Some result) /\
    (values' = arg :: values \/ values' = [arg]) /\
    (is_read size arg -> Forall (is_read size) values -> stepped = pending values' body').
Proof.
  destruct (product_shape (K.syntax body)) as [[na [A [B shape]]]|other].
  - rewrite (apply_spine_from_product _ _ _ _ _ _ _ _ _ _ shape). intro ran.
    destruct (bind_some_split _ _ _ ran) as [[] [checked continued]].
    exists (TemplateLNKernelSubstitution.instantiate [arg] (pending_at 1 values (K.encode B))),
      (arg :: values), (K.encode B).
    split; [|split; [exact continued|split; [now left|intros; now apply (pending_cons size)]]].
    pose proof (pending_product values body na A B shape) as shape'.
    unfold apply_argument. eapply bind_some_join; [apply hasdef_ret|].
    unfold expose_product. rewrite shape'.
    eapply hasdef_bind; [apply hasdef_ret|]. cbn beta. rewrite shape', !encode_syntax.
    eapply bind_some_join; [exact checked|apply hasdef_ret].
  - rewrite (apply_spine_from_other _ _ _ _ _ _ _ other). intro ran.
    destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ ran) as [exposed [exposure continued]].
    destruct (product_shape (K.syntax exposed)) as [[na [A [B shape]]]|none].
    + rewrite shape in continued.
      destruct (bind_some_split _ _ _ continued) as [[] [checked rest_ran]].
      exists (TemplateLNKernelSubstitution.instantiate [arg] (K.encode B)), [arg], (K.encode B).
      split; [|split; [exact rest_ran|split; [now right|reflexivity]]].
      unfold apply_argument. eapply bind_some_join; [apply hasdef_ret|].
      eapply hasdef_bind; [exact exposure|]. cbn beta. rewrite shape.
      eapply bind_some_join; [exact checked|apply hasdef_ret].
    + exfalso. destruct (K.syntax exposed) eqn:shape;
        try (apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in continued; discriminate).
      first [exact (none _ _ _ eq_refl)|exact (none _ _ _ shape)].
Qed.

Local Lemma apply_spine_from_reference size locals args : forall values body result,
  Forall (is_read size) (map fst args) -> Forall (is_read size) values ->
  apply_spine_from locals (check locals) args values body ↦ Some result ->
  apply_arguments locals args (p_ret (Some (pending values body))) ↦ Some result.
Proof.
  induction args as [|[arg arg_type] rest IH]; intros values body result reads stable ran.
  - exact ran.
  - cbn [map fst] in reads. apply Forall_cons_iff in reads. destruct reads as [read_arg read_rest].
    destruct (apply_spine_step size _ _ _ _ _ _ _ ran)
      as [stepped [values' [body' [step [continued [shape agrees]]]]]].
    cbn [apply_arguments]. apply apply_arguments_strict. exists stepped. split; [exact step|].
    rewrite (agrees read_arg stable). apply IH; [exact read_rest| |exact continued].
    destruct shape as [-> | ->]; repeat constructor; assumption.
Qed.

Local Lemma apply_spine_from_complete size locals args : forall values body result,
  Forall (is_read size) (map fst args) -> Forall (is_read size) values ->
  apply_arguments locals args (p_ret (Some (pending values body))) ↦ Some result ->
  apply_spine_from locals (check locals) args values body ↦ Some result.
Proof.
  induction args as [|[arg arg_type] rest IH]; intros values body result reads stable ran.
  - exact ran.
  - cbn [map fst] in reads. apply Forall_cons_iff in reads. destruct reads as [read_arg read_rest].
    cbn [apply_arguments] in ran. apply apply_arguments_strict in ran.
    destruct ran as [mid [stepped ran]]. unfold apply_argument in stepped.
    destruct (bind_some_split _ _ _ stepped) as [ty [returned exposed_ran]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
    injection returned as returned. subst ty.
    destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ exposed_ran)
      as [exposed [exposure continued]].
    destruct (product_shape (K.syntax body)) as [[na [A [B shape]]]|other].
    + rewrite (apply_spine_from_product _ _ _ _ _ _ _ _ _ _ shape).
      pose proof (pending_product values body na A B shape) as shape'.
      unfold expose_product in exposure. rewrite shape' in exposure.
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in exposure. subst exposed.
      rewrite shape', !encode_syntax in continued.
      destruct (bind_some_split _ _ _ continued) as [[] [checked returned]].
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
      injection returned as returned. subst mid.
      eapply bind_some_join; [exact checked|].
      apply IH; [exact read_rest|now constructor|].
      rewrite <- (pending_cons size) by assumption. exact ran.
    + rewrite (apply_spine_from_other _ _ _ _ _ _ _ other).
      eapply hasdef_bind; [exact exposure|]. cbn beta.
      destruct (product_shape (K.syntax exposed)) as [[na [A [B shape]]]|none].
      * rewrite shape in continued |- *.
        destruct (bind_some_split _ _ _ continued) as [[] [checked returned]].
        apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
        injection returned as returned. subst mid.
        eapply bind_some_join; [exact checked|].
        apply IH; [exact read_rest|now repeat constructor|exact ran].
      * exfalso. destruct (K.syntax exposed) eqn:shape;
          try (apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in continued; discriminate).
        first [exact (none _ _ _ eq_refl)|exact (none _ _ _ shape)].
Qed.

Local Lemma apply_spine_reads size locals args inferred result :
  Forall (is_read size) (map fst args) ->
  apply_spine locals (check locals) args inferred ↦ Some result <->
  apply_arguments locals args inferred ↦ Some result.
Proof.
  intro reads. unfold apply_spine. split.
  - intro ran. destruct (bind_some_split _ _ _ ran) as [ty [observed continued]].
    apply apply_arguments_strict. exists ty. split; [exact observed|].
    exact (apply_spine_from_reference size locals args [] ty result reads (Forall_nil _) continued).
  - intro ran. apply apply_arguments_strict in ran. destruct ran as [ty [observed ran]].
    eapply bind_some_join; [exact observed|].
    exact (apply_spine_from_complete size locals args [] ty result reads (Forall_nil _) ran).
Qed.

Local Definition infer_lambda locals name A domain (body : unit -> partial (option K.term)) :=
  bind_some (infer_sort locals domain) (fun sa =>
    if ReflectEq.eqb (relevance_of_sort sa) (binder_relevance name) then
      bind_some (body tt) (fun ty =>
        p_ret (Some (K.encode (Ast.tProd name (K.syntax A)
          (K.syntax (K.abstract_binder (length locals) ty))))))
    else p_ret None).

Local Definition infer_product locals (name : aname) domain
    (body_sort : unit -> partial (option sort)) :=
  bind_some (infer_sort locals domain) (fun sa =>
    if ReflectEq.eqb (relevance_of_sort sa) (binder_relevance name) then
      bind_some (body_sort tt) (fun sb =>
        p_ret (Some (K.encode (Ast.tSort (Sort.sort_of_product sa sb)))))
    else p_ret None).

Local Definition infer_let locals (name : aname) A value domain value_type
    (body : unit -> partial (option K.term)) :=
  bind_some (infer_sort locals domain) (fun sa =>
    if ReflectEq.eqb (relevance_of_sort sa) (binder_relevance name) then
      bind_some (check locals value_type A) (fun _ =>
        bind_some (body tt) (fun ty =>
          p_ret (Some (TemplateLNKernelSubstitution.instantiate [value] (K.abstract_binder (length locals) ty)))))
    else p_ret None).

Local Definition relative_name size depth index :=
  if index <? depth then size + depth - index else
  let name := index - depth in
  if name <=? size then name else depth + name.

Local Definition infer_constant locals name instance : partial (option K.term) :=
  p_ret (match template_lookup declarations name with
  | Some (Ast.Env.ConstantDecl cb) =>
      if valid_instance cb.(Ast.Env.cst_universes) instance then
        Some (K.read (length (locals : K.context))
          (TemplateSyntaxSharing.shared_instance instance cb.(Ast.Env.cst_type)))
      else None
  | _ => None
  end).

Local Definition projection_result size p receiver reduced :=
  let '(head, args) := AstUtils.decompose_app (K.syntax reduced) in
  match head with
  | Ast.tInd ind inst =>
    if andb (ReflectEq.eqb ind p.(proj_ind)) (Nat.eqb (length args) p.(proj_npars)) then
      option_map (fun pd =>
        let values := receiver :: map K.encode (List.rev args) in
        TemplateLNKernelSubstitution.instantiate values
          (K.read_at size (length values) (subst_instance inst pd.(Ast.Env.proj_type))))
        (direct_projection_decl declarations p)
    else None
  | _ => None
  end.

Local Definition infer_projection locals p receiver inferred :=
  bind_some inferred (fun ty =>
    p_bind (head locals Relevant ty) (fun reduced =>
      p_ret (projection_result (length locals) p receiver reduced))).

Local Definition primitive_registration tag :=
  let knowledge := template_retroknowledge universes in
  match tag with
  | primInt => MetaRocq.Common.Environment.Retroknowledge.retro_int63 knowledge
  | primFloat => MetaRocq.Common.Environment.Retroknowledge.retro_float64 knowledge
  | primString => MetaRocq.Common.Environment.Retroknowledge.retro_string knowledge
  | primArray => MetaRocq.Common.Environment.Retroknowledge.retro_array knowledge
  end.

Local Definition primitive_type_name tag :=
  match primitive_registration tag with
  | Some name =>
    match template_lookup declarations name with
    | Some (Ast.Env.ConstantDecl _) => Some name
    | _ => None
    end
  | None => None
  end.

Local Definition infer_scalar tag : partial (option K.term) :=
  p_ret (option_map (fun name => K.encode (Ast.tConst name [])) (primitive_type_name tag)).

Local Fixpoint check_elements locals expected elements : partial (option unit) :=
  match elements with
  | [] => p_ret (Some tt)
  | element :: rest => bind_some (check locals element expected) (fun _ =>
      check_elements locals expected rest)
  end.

Local Definition infer_array locals u A type_of default values : partial (option K.term) :=
  match primitive_type_name primArray with
  | Some name =>
    if valid_sort (sType u) then
      bind_some (check locals type_of (K.encode (Ast.tSort (sType u)))) (fun _ =>
      bind_some (check locals default A) (fun _ =>
      bind_some (check_elements locals A values) (fun _ =>
        p_ret (Some (K.encode (Ast.tApp (Ast.tConst name [u]) [K.syntax A]))))))
    else p_ret None
  | None => p_ret None
  end.

Local Fixpoint check_telescope locals (fields : Ast.Env.context) (values : list K.term)
    (inputs : list (K.term * partial (option K.term))) : partial (option unit) :=
  let instantiate_field raw :=
    TemplateLNKernelSubstitution.instantiate values (K.read_at (length locals) (length values) raw) in
  match fields with
  | [] => match inputs with [] => p_ret (Some tt) | _ => p_ret None end
  | field :: rest =>
    match field.(TemplateBasicAst.decl_body), inputs with
    | Some body, _ => check_telescope locals rest (instantiate_field body :: values) inputs
    | None, (value, inferred) :: tail =>
      bind_some (check locals inferred (instantiate_field field.(TemplateBasicAst.decl_type)))
        (fun _ => check_telescope locals rest (value :: values) tail)
    | None, [] => p_ret None
    end
  end.

Local Abbreviation constructor_type := TemplateLNKernelConversion.constructor_type.

Local Definition infer_inductive locals ind inst inputs :=
  match template_inductive declarations ind with
  | Some (md, id) =>
    if valid_instance md.(Ast.Env.ind_universes) inst then
      bind_some (check_telescope locals (template_inductive_telescope inst md id) [] inputs)
        (fun _ => p_ret (Some (K.encode (Ast.tSort (subst_instance_sort inst id.(Ast.Env.ind_sort))))))
    else p_ret None
  | None => p_ret None
  end.

Local Definition infer_constructor locals ind index inst inputs :=
  match template_constructor declarations ind index with
  | Some (md, cd) =>
    if valid_instance md.(Ast.Env.ind_universes) inst then
      let fields := template_constructor_telescope ind inst md cd in
      bind_some (check_telescope locals fields [] inputs)
        (fun _ => p_ret (Some (constructor_type (length locals) ind inst md cd fields (map fst inputs))))
    else p_ret None
  | None => p_ret None
  end.

Local Definition infer_spine locals f inputs inferred :=
  match f with
  | Ast.tApp _ _ => p_ret None
  | Ast.tInd ind inst => infer_inductive locals ind inst inputs
  | Ast.tConstruct ind index inst => infer_constructor locals ind index inst inputs
  | _ => apply_spine locals (check locals) inputs inferred
  end.

Local Definition recursive_guard :=
  bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool.

Local Fixpoint check_recursive_types locals (defs : TemplateBasicAst.mfixpoint Ast.term) types : partial (option unit) :=
  match defs, types with
  | [], [] => p_ret (Some tt)
  | d :: ds, inferred :: rest =>
      bind_some (infer_sort locals inferred) (fun s =>
        if ReflectEq.eqb (relevance_of_sort s) d.(TemplateBasicAst.dname).(binder_relevance)
        then check_recursive_types locals ds rest else p_ret None)
  | _, _ => p_ret None
  end.

Local Fixpoint check_recursive_bodies locals outer added (defs : TemplateBasicAst.mfixpoint Ast.term) bodies : partial (option unit) :=
  match defs, bodies with
  | [], [] => p_ret (Some tt)
  | d :: ds, body :: rest =>
      bind_some (check locals body (K.weaken outer added (K.encode d.(TemplateBasicAst.dtype))))
        (fun _ => check_recursive_bodies locals outer added ds rest)
  | _, _ => p_ret None
  end.

Local Definition finish_recursive (guard : recursive_guard) locals cofix_flag (defs : TemplateBasicAst.mfixpoint Ast.term) original index :=
  if guard cofix_flag (K.close_context locals) original then
    p_ret (option_map (fun d => K.encode d.(TemplateBasicAst.dtype)) (nth_error defs index))
  else p_ret None.

Local Definition infer_recursive guard locals cofix_flag defs original index types bodies :=
  bind_some (check_recursive_types locals (defs : TemplateBasicAst.mfixpoint Ast.term) types) (fun _ =>
  bind_some (check_recursive_bodies (K.recursive_context locals defs) (length locals)
    (length defs) defs bodies) (fun _ =>
    finish_recursive guard locals cofix_flag defs original index)).

Local Definition open_signatures size depth :=
  map (TemplateBasicAst.map_def (fun A => K.syntax (K.open_binders size depth (K.encode A))) (fun _ => Ast.tRel 0)).

Local Definition guard_definitions size depth defs :=
  map (TemplateBasicAst.map_def
    (fun A => K.close_at size depth (K.encode A))
    (fun b => K.close_at size (length defs + depth) (K.encode b))) defs.

Variable guard : recursive_guard.

Local Definition open_case_predicate size depth (pred : Ast.predicate Ast.term) :=
  Ast.map_predicate id
    (fun t => K.syntax (K.open_binders size depth (K.encode t)))
    (fun t => K.syntax (K.open_binders_at size depth (length pred.(Ast.pcontext)) (K.encode t))) pred.

Local Fixpoint check_case_branches locals ci md id pred index constructors
    (branches : list (list aname * (K.context -> partial (option K.term))))
    : partial (option unit) :=
  match constructors, branches with
  | [], [] => p_ret (Some tt)
  | cd :: constructors, (names, body) :: branches =>
      if direct_case_names names cd.(Ast.Env.cstr_args) then
        match TemplateLNKernelSubstitution.case_branch_type (length locals) ci md id pred cd index names with
        | Some (fields, expected) =>
            let branch_locals := TemplateLNKernelSubstitution.extend_telescope (length locals) fields locals in
            bind_some (check branch_locals (body branch_locals)
              (K.open_binders (length locals) (length fields) (K.encode expected)))
              (fun _ => check_case_branches locals ci md id pred (S index) constructors branches)
        | None => p_ret None
        end
      else p_ret None
  | _, _ => p_ret None
  end.

Local Definition infer_case locals ci pred receiver params indices motive scrutinee branches :=
  match pred.(Ast.pinvert), template_inductive declarations ci.(ci_ind) with
  | Some inversion, Some (md, id) =>
      if andb (andb (valid_instance md.(Ast.Env.ind_universes) pred.(Ast.puinst))
        (Nat.eqb (length pred.(Ast.pparams)) md.(Ast.Env.ind_npars)))
        (direct_case_names pred.(Ast.pcontext)
          (Ast.Env.vass (mkBindAnn nAnon id.(Ast.Env.ind_relevance)) (Ast.tSort Sort.type0)
            :: id.(Ast.Env.ind_indices))) then
        bind_some (check_telescope locals
          (template_inductive_telescope pred.(Ast.puinst) md id) [] (params ++ indices)) (fun _ =>
        match TemplateLNKernelSubstitution.case_predicate (length locals) ci md id pred with
        | Some fields =>
            let motive_locals := TemplateLNKernelSubstitution.extend_telescope (length locals) fields locals in
            bind_some (infer_sort motive_locals (motive motive_locals)) (fun s =>
            if direct_case_shape ci md id pred s then
              bind_some (check locals scrutinee (K.encode
                (Ast.mkApps (Ast.tInd ci.(ci_ind) pred.(Ast.puinst))
                  (pred.(Ast.pparams) ++ inversion)))) (fun _ =>
              bind_some (check_case_branches locals ci md id pred 0 id.(Ast.Env.ind_ctors) branches)
                (fun _ => p_ret (option_map K.encode
                  (TemplateLNKernelSubstitution.case_motive_application (length locals) ci md id pred inversion receiver))))
            else p_ret None)
        | None => p_ret None
        end)
      else p_ret None
  | _, _ => p_ret None
  end.

Local Definition string_inductive_known (ind : inductive) :=
  match template_inductive declarations ind with
  | Some _ => true
  | None => false
  end.

Local Definition infer_string locals names payload expansion inferred :=
  let raw_type := Ast.tInd names.(sn_string) [] in
  let expected := K.encode raw_type in
  if TemplateSyntaxEquality.eqb_template_term (K.close (length locals) expansion)
       (Ast.string_expansion names payload) &&
     closedu_string 0 names && forallb string_inductive_known (string_names_inductives names) then
    bind_some (infer_sort locals (infer_inductive locals names.(sn_string) [] [])) (fun _ =>
      bind_some (check locals inferred expected) (fun _ => p_ret (Some expected)))
  else p_ret None.

Fixpoint infer_at size depth (raw : Ast.term) (locals : K.context) {struct raw}
    : partial (option K.term) :=
  let here subject := infer_at size depth subject locals in
  let opened subject := K.open_binders size depth (K.encode subject) in
  let under name body domain := extend locals name body (opened domain) in
  match raw with
  | Ast.tRel i => p_ret (option_map TemplateBasicAst.decl_type
      (K.lookup locals (relative_name size depth i)))
  | Ast.tSort s => p_ret (if valid_sort s then Some (K.encode (Ast.tSort (Sort.super s))) else None)
  | Ast.tProd name A B =>
      infer_product locals name (here A) (fun _ =>
        let body_locals := under name None A in
        infer_sort body_locals (infer_at size (S depth) B body_locals))
  | Ast.tLambda name A b =>
      infer_lambda locals name (opened A) (here A)
        (fun _ => infer_at size (S depth) b (under name None A))
  | Ast.tLetIn name b A t =>
      infer_let locals name (opened A) (opened b) (here A) (here b)
        (fun _ => infer_at size (S depth) t (under name (Some (opened b)) A))
  | Ast.tConst name instance => infer_constant locals name instance
  | Ast.tFix defs index =>
      let opened_defs := open_signatures size depth defs in
      let types := map (fun d => here d.(TemplateBasicAst.dtype)) defs in
      let inner := K.recursive_context locals opened_defs in
      let bodies := map (fun d => infer_at size (length defs + depth)
        d.(TemplateBasicAst.dbody) inner) defs in
      infer_recursive guard locals false opened_defs (guard_definitions size depth defs) index types bodies
  | Ast.tCoFix defs index =>
      let opened_defs := open_signatures size depth defs in
      let types := map (fun d => here d.(TemplateBasicAst.dtype)) defs in
      let inner := K.recursive_context locals opened_defs in
      let bodies := map (fun d => infer_at size (length defs + depth)
        d.(TemplateBasicAst.dbody) inner) defs in
      infer_recursive guard locals true opened_defs (guard_definitions size depth defs) index types bodies
  | Ast.tCase ci pred receiver branches =>
      let inputs args := map (fun t => (opened t, here t)) args in
      let motive inner := infer_at size (length pred.(Ast.pcontext) + depth) pred.(Ast.preturn) inner in
      let branch_inputs := map (fun br =>
        (br.(Ast.bcontext), fun inner => infer_at size (length br.(Ast.bcontext) + depth) br.(Ast.bbody) inner)) branches in
      let indices := match pred.(Ast.pinvert) with
        | Some terms => inputs terms
        | None => []
        end in
      infer_case locals ci (open_case_predicate size depth pred) (K.syntax (opened receiver))
        (inputs pred.(Ast.pparams)) indices motive (here receiver) branch_inputs
  | Ast.tProj p c => infer_projection locals p (opened c) (here c)
  | Ast.tInt _ => infer_scalar primInt
  | Ast.tFloat _ => infer_scalar primFloat
  | Ast.tString _ => infer_scalar primString
  | Ast.tStr names payload expansion =>
      infer_string locals names payload (opened expansion) (here expansion)
  | Ast.tArray u values default A => infer_array locals u (opened A)
      (here A) (here default) (map here values)
  | Ast.tNat ind _ => p_ret (option_map (K.read (length locals))
      (template_nat_literal_type declarations ind))
  | Ast.tInd ind inst => infer_inductive locals ind inst []
  | Ast.tConstruct ind index inst => infer_constructor locals ind index inst []
  | Ast.tApp f ((_ :: _) as args) =>
      infer_spine locals f (map (fun arg => (opened arg, here arg)) args) (here f)
  | _ => p_ret None
  end.

(** * The closed context kept along the inference

    The shortcut layer closes the context of a comparison it fires on, once
    per run, and a run starts at each checked argument.  The inference
    below keeps the closed context next to the context, extending it at
    each binder, and hands it to the runs as a hint.  A hint changes no
    answer: the hinted definitions are the definitions above
    ([infer_spine_hinted_exact]). *)
Local Definition closing (locals : K.context) :=
  option (sig (fun closed : Ast.Env.context => closed = K.close_context locals)).

Local Definition closing_hint locals (closed : closing locals)
    : TemplateLNNatShortcut.TemplateLNNatShortcut.close_memo :=
  match closed with
  | Some known => Some (locals, proj1_sig known)
  | None => None
  end.

Local Lemma closing_hint_valid locals closed :
  TemplateLNNatShortcut.TemplateLNNatShortcut.close_memo_valid (closing_hint locals closed).
Proof. destruct closed as [[closed same]|]; [exact same|exact I]. Qed.

Local Definition extend_closing locals (closed : closing locals) name body domain
    : closing (extend locals name body domain) :=
  match closed with
  | Some known =>
      Some (@exist _ _
        (TemplateBasicAst.map_decl (K.close (length locals)) (TemplateBasicAst.mkdecl name body domain)
          :: proj1_sig known)
        (f_equal (cons _) (proj2_sig known)))
  | None => None
  end.

Local Definition check_hinted (locals : K.context) (closed : closing locals)
    (inferred : partial (option K.term)) (expected : K.term) : partial (option unit) :=
  bind_some inferred (fun actual =>
    p_bind (match unfolds with
      | TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.custom_unfolding policy =>
          TemplateLNNatShortcut.TemplateLNNatShortcut.run_short_sorted_cumul_hinted
            TemplateLNNatShortcut.TemplateLNNatShortcut.shortcut_guard TemplateNatContextStage.arithmetic_oracle_fuel declarations universes policy valid_sort valid_instance
            (closing_hint locals closed) (closing_hint_valid locals closed)
      | TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only leaf_guard =>
          TemplateLNNatShortcut.TemplateLNNatShortcut.run_short_sorted_cumul_hinted
            leaf_guard TemplateNatContextStage.arithmetic_oracle_fuel declarations universes (fun _ => true) valid_sort valid_instance
            (closing_hint locals closed) (closing_hint_valid locals closed)
      | _ => TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.cumulative
          declarations universes valid_sort valid_instance unfolds
      end locals actual expected) (fun result =>
      p_ret (match result with Some true => Some tt | _ => None end))).

Local Fixpoint check_telescope_hinted locals closed (fields : Ast.Env.context) (values : list K.term)
    (inputs : list (K.term * partial (option K.term))) : partial (option unit) :=
  let instantiate_field raw :=
    TemplateLNKernelSubstitution.instantiate values (K.read_at (length locals) (length values) raw) in
  match fields with
  | [] => match inputs with [] => p_ret (Some tt) | _ => p_ret None end
  | field :: rest =>
    match field.(TemplateBasicAst.decl_body), inputs with
    | Some body, _ => check_telescope_hinted locals closed rest (instantiate_field body :: values) inputs
    | None, (value, inferred) :: tail =>
      bind_some (check_hinted locals closed inferred (instantiate_field field.(TemplateBasicAst.decl_type)))
        (fun _ => check_telescope_hinted locals closed rest (value :: values) tail)
    | None, [] => p_ret None
    end
  end.

Local Definition infer_inductive_hinted locals closed ind inst inputs :=
  match template_inductive declarations ind with
  | Some (md, id) =>
    if valid_instance md.(Ast.Env.ind_universes) inst then
      bind_some (check_telescope_hinted locals closed (template_inductive_telescope inst md id) [] inputs)
        (fun _ => p_ret (Some (K.encode (Ast.tSort (subst_instance_sort inst id.(Ast.Env.ind_sort))))))
    else p_ret None
  | None => p_ret None
  end.

Local Definition infer_constructor_hinted locals closed ind index inst inputs :=
  match template_constructor declarations ind index with
  | Some (md, cd) =>
    if valid_instance md.(Ast.Env.ind_universes) inst then
      let fields := template_constructor_telescope ind inst md cd in
      bind_some (check_telescope_hinted locals closed fields [] inputs)
        (fun _ => p_ret (Some (constructor_type (length locals) ind inst md cd fields (map fst inputs))))
    else p_ret None
  | None => p_ret None
  end.

Local Definition infer_spine_hinted locals closed f inputs inferred :=
  match f with
  | Ast.tApp _ _ => p_ret None
  | Ast.tInd ind inst => infer_inductive_hinted locals closed ind inst inputs
  | Ast.tConstruct ind index inst => infer_constructor_hinted locals closed ind index inst inputs
  | _ => apply_spine locals (check_hinted locals closed) inputs inferred
  end.

Local Lemma check_hinted_exact locals closed inferred expected :
  check_hinted locals closed inferred expected = check locals inferred expected.
Proof. destruct unfolds; reflexivity. Qed.

Local Lemma check_telescope_hinted_exact locals closed fields : forall values inputs,
  check_telescope_hinted locals closed fields values inputs = check_telescope locals fields values inputs.
Proof.
  induction fields as [|field rest IH]; intros values inputs; [reflexivity|].
  cbn [check_telescope_hinted check_telescope].
  destruct (TemplateBasicAst.decl_body field); [apply IH|].
  destruct inputs as [|[value inferred] tail]; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Local Lemma infer_spine_hinted_exact locals closed f inputs inferred :
  infer_spine_hinted locals closed f inputs inferred = infer_spine locals f inputs inferred.
Proof.
  unfold infer_spine_hinted, infer_spine, infer_inductive_hinted, infer_inductive,
    infer_constructor_hinted, infer_constructor.
  destruct f; try reflexivity.
  - destruct (template_inductive declarations _) as [[md id]|]; [|reflexivity].
    destruct (valid_instance _ _); [|reflexivity]. now rewrite check_telescope_hinted_exact.
  - destruct (template_constructor declarations _ _) as [[md cd]|]; [|reflexivity].
    destruct (valid_instance _ _); [|reflexivity]. now rewrite check_telescope_hinted_exact.
Qed.

(** Linear opening.  [infer_at] opens every argument afresh at every node.
    [infer_open] carries the already opened form of its subject and hands
    the opened children to the recursive calls; only a change of depth asks
    for a new traversal.  [infer_at] stays the specification. *)
Section PairInputs.
Context {X : Type} (handle : Ast.term -> option Ast.term -> X).

Fixpoint pair_inputs (args opened_args : list Ast.term) : list (K.term * X) :=
  match args, opened_args with
  | arg :: args, opened_arg :: opened_args =>
      (K.encode opened_arg, handle arg (Some opened_arg)) :: pair_inputs args opened_args
  | _, _ => []
  end.
End PairInputs.

Local Definition opened_form size depth (carried : option Ast.term) (raw : Ast.term) :=
  match carried with
  | Some opened => opened
  | None => K.syntax (K.open_binders size depth (K.encode raw))
  end.

(** The extraction hook keys the completed answer by the full input,
    including the opening information and local context. *)
Definition share_ln_inference (declarations : Ast.Env.global_declarations)
    (universes : template_universe_comparison)
    (policy : TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.conversion_policy)
    (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (guard : recursive_guard) (size depth : nat) (raw : Ast.term)
    (carried : option Ast.term) (locals : K.context) (closed : closing locals)
    (run : unit -> partial (option K.term)) : partial (option K.term) := run tt.

Fixpoint infer_open size depth (raw : Ast.term) (carried : option Ast.term)
    (locals : K.context) (closed : closing locals) {struct raw} : partial (option K.term) :=
  share_ln_inference declarations universes unfolds valid_sort valid_instance guard
    size depth raw carried locals closed (fun _ =>
  let here subject opened := infer_open size depth subject opened locals closed in
  let whole := opened_form size depth carried in
  let fresh subject := K.syntax (K.open_binders size depth (K.encode subject)) in
  match raw with
  | Ast.tRel i => p_ret (option_map TemplateBasicAst.decl_type
      (K.lookup locals (relative_name size depth i)))
  | Ast.tSort s => p_ret (if valid_sort s then Some (K.encode (Ast.tSort (Sort.super s))) else None)
  | Ast.tProd name A B =>
      let A' := match carried with Some (Ast.tProd _ A' _) => A' | _ => fresh A end in
      infer_product locals name (here A (Some A')) (fun _ =>
        let body_locals := extend locals name None (K.encode A') in
        infer_sort body_locals (infer_open size (S depth) B None body_locals
          (extend_closing locals closed name None (K.encode A'))))
  | Ast.tLambda name A b =>
      let A' := match carried with Some (Ast.tLambda _ A' _) => A' | _ => fresh A end in
      infer_lambda locals name (K.encode A') (here A (Some A'))
        (fun _ => infer_open size (S depth) b None (extend locals name None (K.encode A'))
          (extend_closing locals closed name None (K.encode A')))
  | Ast.tLetIn name b A t =>
      let A' := match carried with Some (Ast.tLetIn _ _ A' _) => A' | _ => fresh A end in
      let b' := match carried with Some (Ast.tLetIn _ b' _ _) => b' | _ => fresh b end in
      infer_let locals name (K.encode A') (K.encode b') (here A (Some A')) (here b (Some b'))
        (fun _ => infer_open size (S depth) t None
          (extend locals name (Some (K.encode b')) (K.encode A'))
          (extend_closing locals closed name (Some (K.encode b')) (K.encode A')))
  | Ast.tConst name instance => infer_constant locals name instance
  | Ast.tFix defs index =>
      let opened_defs := open_signatures size depth defs in
      let types := map (fun d => here d.(TemplateBasicAst.dtype) None) defs in
      let inner := K.recursive_context locals opened_defs in
      let bodies := map (fun d => infer_open size (length defs + depth)
        d.(TemplateBasicAst.dbody) None inner None) defs in
      infer_recursive guard locals false opened_defs (guard_definitions size depth defs) index types bodies
  | Ast.tCoFix defs index =>
      let opened_defs := open_signatures size depth defs in
      let types := map (fun d => here d.(TemplateBasicAst.dtype) None) defs in
      let inner := K.recursive_context locals opened_defs in
      let bodies := map (fun d => infer_open size (length defs + depth)
        d.(TemplateBasicAst.dbody) None inner None) defs in
      infer_recursive guard locals true opened_defs (guard_definitions size depth defs) index types bodies
  | Ast.tCase ci pred receiver branches =>
      match whole (Ast.tCase ci pred receiver branches) with
      | Ast.tCase _ pred' receiver' _ =>
          let motive inner := infer_open size (length pred.(Ast.pcontext) + depth)
            pred.(Ast.preturn) None inner None in
          let branch_inputs := map (fun br =>
            (br.(Ast.bcontext), fun inner => infer_open size (length br.(Ast.bcontext) + depth)
              br.(Ast.bbody) None inner None)) branches in
          let indices := match pred.(Ast.pinvert), pred'.(Ast.pinvert) with
            | Some terms, Some terms' => pair_inputs here terms terms'
            | _, _ => []
            end in
          infer_case locals ci pred' receiver'
            (pair_inputs here pred.(Ast.pparams) pred'.(Ast.pparams)) indices motive
            (here receiver (Some receiver')) branch_inputs
      | _ => p_ret None
      end
  | Ast.tProj p c =>
      match whole (Ast.tProj p c) with
      | Ast.tProj _ c' => infer_projection locals p (K.encode c') (here c (Some c'))
      | _ => p_ret None
      end
  | Ast.tInt _ => infer_scalar primInt
  | Ast.tFloat _ => infer_scalar primFloat
  | Ast.tString _ => infer_scalar primString
  | Ast.tStr names payload expansion =>
      match whole (Ast.tStr names payload expansion) with
      | Ast.tStr _ _ expansion' =>
          infer_string locals names payload (K.encode expansion') (here expansion (Some expansion'))
      | _ => p_ret None
      end
  | Ast.tArray u values default A =>
      match whole (Ast.tArray u values default A) with
      | Ast.tArray _ values' default' A' =>
          infer_array locals u (K.encode A') (here A (Some A')) (here default (Some default'))
            (map snd (pair_inputs here values values'))
      | _ => p_ret None
      end
  | Ast.tNat ind _ => p_ret (option_map (K.read (length locals))
      (template_nat_literal_type declarations ind))
  | Ast.tInd ind inst => infer_inductive locals ind inst []
  | Ast.tConstruct ind index inst => infer_constructor locals ind index inst []
  | Ast.tApp f ((_ :: _) as args) =>
      match whole (Ast.tApp f args) with
      | Ast.tApp f' args' =>
          infer_spine_hinted locals closed f (pair_inputs here args args') (here f (Some f'))
      | _ => p_ret None
      end
  | _ => p_ret None
  end).

(** One traversal describes every opening, including the empty one. *)
Local Lemma open_binders_at_exact size count depth body :
  K.open_binders_at size count depth body =
  K.encode (K.map_free (K.open_telescope_name size count) depth (K.syntax body)).
Proof.
  replace (K.open_binders_at size count depth body)
    with (K.open_binders_reference size count depth body)
    by (destruct count; reflexivity).
  now rewrite K.open_binders_reference_exact.
Qed.

Local Definition opened_term size depth raw :=
  K.map_free (K.open_telescope_name size depth) 0 raw.

Local Lemma open_binders_opened_term size depth raw :
  K.open_binders size depth (K.encode raw) = K.encode (opened_term size depth raw).
Proof. unfold K.open_binders. now rewrite open_binders_at_exact. Qed.

Local Definition carried_valid size depth raw (carried : option Ast.term) :=
  carried = None \/ carried = Some (opened_term size depth raw).

Local Lemma opened_form_valid size depth raw carried :
  carried_valid size depth raw carried ->
  opened_form size depth carried raw = opened_term size depth raw.
Proof.
  intros [->| ->]; cbn [opened_form]; [|reflexivity].
  now rewrite open_binders_opened_term.
Qed.

Local Lemma pair_inputs_exact {X} (handle : Ast.term -> option Ast.term -> X)
    (reference : Ast.term -> X) size depth args :
  Forall (fun arg => handle arg (Some (opened_term size depth arg)) = reference arg) args ->
  pair_inputs handle args (map (opened_term size depth) args) =
  map (fun arg => (K.open_binders size depth (K.encode arg), reference arg)) args.
Proof.
  induction 1 as [|arg args same _ IH]; [reflexivity|].
  cbn [pair_inputs map]. now rewrite same, IH, open_binders_opened_term.
Qed.

Local Lemma open_case_predicate_opened size depth pred :
  open_case_predicate size depth pred =
  Ast.map_predicate_k id (K.map_free (K.open_telescope_name size depth)) 0 pred.
Proof.
  unfold open_case_predicate, Ast.map_predicate, Ast.map_predicate_k. f_equal.
  - apply map_ext. intro t. now rewrite open_binders_opened_term.
  - rewrite open_binders_at_exact. cbn [K.syntax]. now rewrite Nat.add_0_r.
  - destruct (Ast.pinvert pred) as [terms|]; [|reflexivity]. cbn [option_map]. f_equal.
    apply map_ext. intro t. now rewrite open_binders_opened_term.
Qed.

Local Lemma check_case_branches_ext locals ci md id pred constructors :
  forall index branches branches',
  Forall2 (fun br br' => fst br = fst br' /\ forall inner, snd br inner = snd br' inner)
    branches branches' ->
  check_case_branches locals ci md id pred index constructors branches =
  check_case_branches locals ci md id pred index constructors branches'.
Proof.
  induction constructors as [|cd constructors IH]; intros index branches branches' same.
  - destruct same; reflexivity.
  - destruct same as [|[names body] [names' body'] branches branches' [same_names same_body] same];
      [reflexivity|].
    cbn [fst snd] in same_names, same_body. subst names'. cbn [check_case_branches].
    destruct (direct_case_names names (Ast.Env.cstr_args cd)); [|reflexivity].
    destruct (TemplateLNKernelSubstitution.case_branch_type (length locals) ci md id pred cd index names)
      as [[fields expected]|]; [|reflexivity].
    cbv zeta. now rewrite same_body, (IH (S index) branches branches' same).
Qed.

Local Lemma infer_case_ext locals ci pred receiver params indices motive motive' scrutinee
    branches branches' :
  (forall inner, motive inner = motive' inner) ->
  Forall2 (fun br br' => fst br = fst br' /\ forall inner, snd br inner = snd br' inner)
    branches branches' ->
  infer_case locals ci pred receiver params indices motive scrutinee branches =
  infer_case locals ci pred receiver params indices motive' scrutinee branches'.
Proof.
  intros same_motive same_branches. unfold infer_case.
  destruct (Ast.pinvert pred) as [inversion|]; [|reflexivity].
  destruct (template_inductive declarations (ci_ind ci)) as [[md id]|]; [|reflexivity].
  destruct (andb _ _); [|reflexivity].
  destruct (TemplateLNKernelSubstitution.case_predicate (length locals) ci md id pred)
    as [fields|]; [|reflexivity].
  cbv zeta. rewrite same_motive.
  now rewrite (check_case_branches_ext locals ci md id pred (Ast.Env.ind_ctors id) 0
    branches branches' same_branches).
Qed.

Theorem infer_open_exact : forall raw size depth carried locals closed,
  carried_valid size depth raw carried ->
  infer_open size depth raw carried locals closed = infer_at size depth raw locals.
Proof.
  fix IH 1. intros raw size depth carried locals closed valid.
  pose (all_same := fun args => Forall (fun arg => infer_open size depth arg (Some (opened_term size depth arg)) locals closed =
      infer_at size depth arg locals) args).
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na b A t|f args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default A|ind n|names payload expansion];
    try reflexivity.
  - (* tProd *)
    cbn [infer_open infer_at share_ln_inference].
    replace (match carried with Some (Ast.tProd _ A' _) => A' | _ => K.syntax (K.open_binders size depth (K.encode A)) end)
      with (opened_term size depth A)
      by (destruct valid as [->| ->]; [now rewrite open_binders_opened_term|reflexivity]).
    rewrite open_binders_opened_term.
    rewrite (IH A size depth _ locals closed (or_intror eq_refl)).
    now rewrite (IH B size (S depth) None _ _ (or_introl eq_refl)).
  - (* tLambda *)
    cbn [infer_open infer_at share_ln_inference].
    replace (match carried with Some (Ast.tLambda _ A' _) => A' | _ => K.syntax (K.open_binders size depth (K.encode A)) end)
      with (opened_term size depth A)
      by (destruct valid as [->| ->]; [now rewrite open_binders_opened_term|reflexivity]).
    rewrite open_binders_opened_term.
    rewrite (IH A size depth _ locals closed (or_intror eq_refl)).
    now rewrite (IH b size (S depth) None _ _ (or_introl eq_refl)).
  - (* tLetIn *)
    cbn [infer_open infer_at share_ln_inference].
    replace (match carried with Some (Ast.tLetIn _ _ A' _) => A' | _ => K.syntax (K.open_binders size depth (K.encode A)) end)
      with (opened_term size depth A)
      by (destruct valid as [->| ->]; [now rewrite open_binders_opened_term|reflexivity]).
    replace (match carried with Some (Ast.tLetIn _ b' _ _) => b' | _ => K.syntax (K.open_binders size depth (K.encode b)) end)
      with (opened_term size depth b)
      by (destruct valid as [->| ->]; [now rewrite open_binders_opened_term|reflexivity]).
    rewrite !open_binders_opened_term.
    rewrite (IH A size depth _ locals closed (or_intror eq_refl)), (IH b size depth _ locals closed (or_intror eq_refl)).
    now rewrite (IH t size (S depth) None _ _ (or_introl eq_refl)).
  - (* tApp *)
    destruct args as [|arg args]; [reflexivity|].
    change (match opened_form size depth carried (Ast.tApp f (arg :: args)) with
      | Ast.tApp f' args' => infer_spine_hinted locals closed f
          (pair_inputs (fun subject opened => infer_open size depth subject opened locals closed) (arg :: args) args')
          (infer_open size depth f (Some f') locals closed)
      | _ => p_ret None
      end = infer_spine locals f
        (map (fun a => (K.open_binders size depth (K.encode a), infer_at size depth a locals)) (arg :: args))
        (infer_at size depth f locals)).
    rewrite (opened_form_valid _ _ _ _ valid).
    change (opened_term size depth (Ast.tApp f (arg :: args))) with
      (Ast.tApp (opened_term size depth f) (map (opened_term size depth) (arg :: args))).
    cbv beta iota. rewrite infer_spine_hinted_exact.
    assert (lists : all_same (arg :: args)).
    { exact ((fix lists (l : list Ast.term) : all_same l :=
        match l with
        | [] => Forall_nil _
        | x :: rest => Forall_cons x (IH x size depth _ locals closed (or_intror eq_refl)) (lists rest)
        end) (arg :: args)). }
    rewrite (pair_inputs_exact _ (fun a => infer_at size depth a locals) size depth (arg :: args) lists).
    now rewrite (IH f size depth _ locals closed (or_intror eq_refl)).
  - (* tCase *)
    cbn [infer_open infer_at share_ln_inference].
    rewrite (opened_form_valid _ _ _ _ valid).
    unfold opened_term. cbn [K.map_free K.map_free_step].
    rewrite open_case_predicate_opened, open_binders_opened_term.
    cbn [K.syntax Ast.pparams Ast.pinvert Ast.map_predicate_k].
    change (K.map_free (K.open_telescope_name size depth) 0) with (opened_term size depth).
    assert (params : all_same (Ast.pparams p)).
    { exact ((fix lists (l : list Ast.term) : all_same l :=
        match l with
        | [] => Forall_nil _
        | x :: rest => Forall_cons x (IH x size depth _ locals closed (or_intror eq_refl)) (lists rest)
        end) (Ast.pparams p)). }
    rewrite (pair_inputs_exact _ (fun a => infer_at size depth a locals) size depth _ params).
    rewrite (IH c size depth (Some (opened_term size depth c)) locals closed (or_intror eq_refl)).
    assert (indices : match Ast.pinvert p with Some terms => all_same terms | None => True end).
    { exact (match Ast.pinvert p as o return match o with Some terms => all_same terms | None => True end with
        | Some terms => (fix lists (l : list Ast.term) : all_same l :=
        match l with
        | [] => Forall_nil _
        | x :: rest => Forall_cons x (IH x size depth _ locals closed (or_intror eq_refl)) (lists rest)
        end) terms
        | None => I
        end). }
    assert (same_indices : forall o : option (list Ast.term),
      match o with Some terms => all_same terms | None => True end ->
      match o with
      | Some terms =>
          match option_map (map (opened_term size depth)) o with
          | Some terms' => pair_inputs (fun subject opened =>
              infer_open size depth subject opened locals closed) terms terms'
          | None => []
          end
      | None => []
      end = match o with
      | Some terms => map (fun t => (K.open_binders size depth (K.encode t), infer_at size depth t locals)) terms
      | None => []
      end).
    { intros [terms|] same; [|reflexivity]. cbn [option_map].
      exact (pair_inputs_exact _ (fun a => infer_at size depth a locals) size depth _ same). }
    rewrite (same_indices _ indices).
    apply infer_case_ext.
    * intro inner. exact (IH _ size _ None inner None (or_introl eq_refl)).
    * pose (same_branches := fun l : list (Ast.branch Ast.term) =>
        Forall2 (fun br br' : list aname * (K.context -> partial (option K.term)) =>
            fst br = fst br' /\ forall inner, snd br inner = snd br' inner)
          (map (fun br : Ast.branch Ast.term => (Ast.bcontext br, fun inner =>
            infer_open size (length (Ast.bcontext br) + depth) (Ast.bbody br) None inner None)) l)
          (map (fun br : Ast.branch Ast.term => (Ast.bcontext br, fun inner =>
            infer_at size (length (Ast.bcontext br) + depth) (Ast.bbody br) inner)) l)).
      refine ((fix same (l : list (Ast.branch Ast.term)) : same_branches l :=
        match l as l0 return same_branches l0 with
        | [] => _
        | br :: rest => _
        end) branches).
      { constructor. }
      { unfold same_branches. cbn [map]. constructor; [split; [reflexivity|]|exact (same rest)].
        intro inner. exact (IH (Ast.bbody br) size _ None inner None (or_introl eq_refl)). }
  - (* tProj *)
    cbn [infer_open infer_at share_ln_inference].
    rewrite (opened_form_valid _ _ _ _ valid).
    unfold opened_term. cbn [K.map_free K.map_free_step].
    change (K.map_free (K.open_telescope_name size depth) 0) with (opened_term size depth).
    rewrite open_binders_opened_term.
    now rewrite (IH c size depth (Some (opened_term size depth c)) locals closed (or_intror eq_refl)).
  - (* tFix *)
    cbn [infer_open infer_at share_ln_inference].
    f_equal.
    + exact ((fix types (l : list (TemplateBasicAst.def Ast.term)) :
        map (fun d => infer_open size depth (TemplateBasicAst.dtype d) None locals closed) l =
        map (fun d => infer_at size depth (TemplateBasicAst.dtype d) locals) l :=
        match l with
        | [] => eq_refl
        | d :: rest => f_equal2 cons
            (IH (TemplateBasicAst.dtype d) size depth None locals closed (or_introl eq_refl)) (types rest)
        end) defs).
    + generalize (K.recursive_context locals (open_signatures size depth defs)).
      generalize (length defs + depth). intros inner_depth inner.
      exact ((fix bodies (l : list (TemplateBasicAst.def Ast.term)) :
        map (fun d => infer_open size inner_depth (TemplateBasicAst.dbody d) None inner None) l =
        map (fun d => infer_at size inner_depth (TemplateBasicAst.dbody d) inner) l :=
        match l with
        | [] => eq_refl
        | d :: rest => f_equal2 cons
            (IH (TemplateBasicAst.dbody d) size inner_depth None inner None (or_introl eq_refl)) (bodies rest)
        end) defs).
  - (* tCoFix *)
    cbn [infer_open infer_at share_ln_inference].
    f_equal.
    + exact ((fix types (l : list (TemplateBasicAst.def Ast.term)) :
        map (fun d => infer_open size depth (TemplateBasicAst.dtype d) None locals closed) l =
        map (fun d => infer_at size depth (TemplateBasicAst.dtype d) locals) l :=
        match l with
        | [] => eq_refl
        | d :: rest => f_equal2 cons
            (IH (TemplateBasicAst.dtype d) size depth None locals closed (or_introl eq_refl)) (types rest)
        end) defs).
    + generalize (K.recursive_context locals (open_signatures size depth defs)).
      generalize (length defs + depth). intros inner_depth inner.
      exact ((fix bodies (l : list (TemplateBasicAst.def Ast.term)) :
        map (fun d => infer_open size inner_depth (TemplateBasicAst.dbody d) None inner None) l =
        map (fun d => infer_at size inner_depth (TemplateBasicAst.dbody d) inner) l :=
        match l with
        | [] => eq_refl
        | d :: rest => f_equal2 cons
            (IH (TemplateBasicAst.dbody d) size inner_depth None inner None (or_introl eq_refl)) (bodies rest)
        end) defs).
  - (* tArray *)
    cbn [infer_open infer_at share_ln_inference].
    rewrite (opened_form_valid _ _ _ _ valid).
    unfold opened_term. cbn [K.map_free K.map_free_step].
    change (K.map_free (K.open_telescope_name size depth) 0) with (opened_term size depth).
    assert (lists : all_same values).
    { exact ((fix lists (l : list Ast.term) : all_same l :=
        match l with
        | [] => Forall_nil _
        | x :: rest => Forall_cons x (IH x size depth _ locals closed (or_intror eq_refl)) (lists rest)
        end) values). }
    rewrite (pair_inputs_exact _ (fun a => infer_at size depth a locals) size depth _ lists).
    rewrite map_map. cbn [snd].
    rewrite open_binders_opened_term.
    rewrite (IH A size depth (Some (opened_term size depth A)) locals closed (or_intror eq_refl)).
    now rewrite (IH default size depth (Some (opened_term size depth default)) locals closed (or_intror eq_refl)).
  - (* tStr *)
    cbn [infer_open infer_at share_ln_inference].
    rewrite (opened_form_valid _ _ _ _ valid).
    unfold opened_term. cbn [K.map_free K.map_free_step].
    change (K.map_free (K.open_telescope_name size depth) 0) with (opened_term size depth).
    rewrite open_binders_opened_term.
    now rewrite (IH expansion size depth (Some (opened_term size depth expansion)) locals closed (or_intror eq_refl)).
Qed.

Definition infer_with_policy locals (subject : K.term) :=
  infer_open (length locals) 0 (K.syntax subject) None locals
    (match locals as known return closing known with
     | [] => Some (@exist _ _ [] eq_refl)
     | _ :: _ => None
     end).

Lemma infer_with_policy_exact locals subject :
  infer_with_policy locals subject = infer_at (length locals) 0 (K.syntax subject) locals.
Proof. apply infer_open_exact. now left. Qed.

Definition sort_term_with_policy locals subject := infer_sort locals (infer_with_policy locals subject).

Definition check_term_with_policy locals subject expected := check locals (infer_with_policy locals subject) expected.

Local Definition check_declaration_from_inference locals relevance A inferred body :=
  bind_some (infer_sort locals inferred) (fun s =>
    if ReflectEq.eqb (relevance_of_sort s) relevance then
      match body with
      | None => p_ret (Some s)
      | Some inferred_body => bind_some (check locals inferred_body A) (fun _ => p_ret (Some s))
      end
    else p_ret None).

Definition check_declaration_with_policy locals relevance A (body : option K.term) :=
  check_declaration_from_inference locals relevance A (infer_with_policy locals A) (option_map (infer_with_policy locals) body).

Local Abbreviation cast_view := (direct_cast_view declarations valid_instance).

(** Check original cast targets and use adapted subterms in dependent
    local contexts. The other constructors use encoded inference once
    their input has been checked for casts. *)
Local Fixpoint infer_casts locals (raw : Ast.term) : partial (option K.term) :=
  let read_view t := K.read (length locals) (cast_view t) in
  let here t := infer_casts locals t in
  let under name body domain := extend locals name body (read_view domain) in
  match raw with
  | Ast.tCast subject _ target =>
      bind_some (infer_sort locals (here target)) (fun _ =>
        let expected := read_view target in
        bind_some (check locals (here subject) expected) (fun _ => p_ret (Some expected)))
  | Ast.tProd name A B =>
      infer_product locals name (here A) (fun _ =>
        let inner := under name None A in
        infer_sort inner (infer_casts inner B))
  | Ast.tLambda name A b =>
      infer_lambda locals name (read_view A) (here A)
        (fun _ => infer_casts (under name None A) b)
  | Ast.tLetIn name b A t =>
      infer_let locals name (read_view A) (read_view b) (here A) (here b)
        (fun _ => infer_casts (under name (Some (read_view b)) A) t)
  | Ast.tApp f ((_ :: _) as args) =>
      if Ast.isApp f then p_ret None else
      let inputs := map (fun a => (read_view a, here a)) args in
      if direct_saturated declarations f (length args) then
        infer_spine locals (K.syntax (K.read (length locals) f)) inputs (p_ret None)
      else apply_arguments locals inputs (here f)
  | Ast.tApp _ [] => p_ret None
  | Ast.tCase ci p c branches =>
      infer_case locals ci
        (Ast.map_predicate_k id (K.map_free (K.name_index (length locals))) 0
          (Ast.map_predicate id cast_view cast_view p))
        (K.syntax (read_view c))
        (map (fun a => (read_view a, here a)) p.(Ast.pparams))
        (match p.(Ast.pinvert) with
         | Some indices => map (fun a => (read_view a, here a)) indices
         | None => []
         end)
        (fun inner => infer_casts inner p.(Ast.preturn)) (here c)
        (map (fun br => (br.(Ast.bcontext), fun inner => infer_casts inner br.(Ast.bbody))) branches)
  | Ast.tFix defs index =>
      let adapted := map (TemplateBasicAst.map_def cast_view cast_view) defs in
      let signatures := map (TemplateBasicAst.map_def
        (fun ty => K.syntax (K.read (length locals) ty)) (fun _ => Ast.tRel 0)) adapted in
      infer_recursive guard locals false signatures adapted index
        (map (fun d => here d.(TemplateBasicAst.dtype)) defs)
        (map (fun d => infer_casts (K.recursive_context locals signatures) d.(TemplateBasicAst.dbody)) defs)
  | Ast.tCoFix defs index =>
      let adapted := map (TemplateBasicAst.map_def cast_view cast_view) defs in
      let signatures := map (TemplateBasicAst.map_def
        (fun ty => K.syntax (K.read (length locals) ty)) (fun _ => Ast.tRel 0)) adapted in
      infer_recursive guard locals true signatures adapted index
        (map (fun d => here d.(TemplateBasicAst.dtype)) defs)
        (map (fun d => infer_casts (K.recursive_context locals signatures) d.(TemplateBasicAst.dbody)) defs)
  | Ast.tProj p t => infer_projection locals p (read_view t) (here t)
  | Ast.tArray u values default A =>
      infer_array locals u (read_view A) (here A) (here default) (map here values)
  | _ => if TemplateContract.cast_free raw then infer_with_policy locals (read_view raw) else p_ret None
  end.

Definition infer_original_with_policy locals raw :=
  if TemplateContract.cast_free raw then infer_with_policy locals (K.read (length locals) (cast_view raw))
  else infer_casts locals raw.

Definition check_cast_declaration_with_policy locals relevance A body :=
  check_declaration_from_inference locals relevance (K.read (length locals) (cast_view A))
    (infer_original_with_policy locals A) (option_map (infer_original_with_policy locals) body).

End Algorithm.

Definition infer decls univs unfolds := infer_with_policy decls univs (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.custom_unfolding unfolds).
Lemma infer_exact decls univs unfolds valid_sort valid_instance guard locals subject :
  infer decls univs unfolds valid_sort valid_instance guard locals subject =
  infer_at decls univs (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.custom_unfolding unfolds) valid_sort valid_instance guard
    (length locals) 0 (K.syntax subject) locals.
Proof. apply infer_with_policy_exact. Qed.
Definition sort_term decls univs unfolds := sort_term_with_policy decls univs (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.custom_unfolding unfolds).
Definition check_term decls univs unfolds := check_term_with_policy decls univs (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.custom_unfolding unfolds).
Definition check_declaration decls univs unfolds := check_declaration_with_policy decls univs (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.custom_unfolding unfolds).
Definition infer_original decls univs unfolds := infer_original_with_policy decls univs (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.custom_unfolding unfolds).
Definition check_declaration_with_casts decls univs unfolds := check_cast_declaration_with_policy decls univs (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.custom_unfolding unfolds).

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (declarations : Ast.Env.global_declarations)
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations)
  (unfolds : TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.conversion_policy)
  (unfolds_valid : TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.policy_valid (Σ := Σ) unfolds).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation encoded_context Γ := (K.read_context (trans_local Γ)).
Local Abbreviation quoted Γ t := (K.read (length (trans_local Γ)) (trans t)).

Local Definition positive_inference Γ raw inferred :=
  forall encoded, inferred ↦ Some encoded ->
  ∥ { t : term & { A : term & (Σ ⨾ Γ ⊢ t : A) × (trans t = raw) ×
      (encoded = quoted Γ A) } } ∥.

Local Lemma bind_some_observation {A B} (input : partial (option A))
    (next : A -> partial (option B)) (result : B) :
  bind_some input next ↦ Some result ->
  exists arg, (input ↦ Some arg) /\ (next arg ↦ Some result).
Proof.
  unfold bind_some. intros observed.
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ observed)
    as [[arg|] [input_observed continued]].
  - now exists arg.
  - apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in continued. discriminate.
Qed.

Lemma check_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ raw inferred A s :
  positive_inference Γ raw inferred ->
  Σ ⨾ Γ ⊢ A : tSort s ->
  check declarations universes unfolds valid_sort valid_instance (encoded_context Γ) inferred (quoted Γ A) ↦ Some tt ->
  ∥ { t : term & (Σ ⨾ Γ ⊢ t : A) × (trans t = raw) } ∥.
Proof.
  intros inference sorted observation.
  unfold check in observation.
  destruct (bind_some_observation _ _ _ observation) as [encoded [computed compared]].
  destruct (inference _ computed) as [[t [B [typed [erased ->]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sB sortedB].
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ compared)
    as [[accepted|] [observed returned]]; try (destruct accepted);
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned; try discriminate.
  assert (lifted : ∥ PCUICArityRaise.Raise Σ Γ B A ∥).
  { destruct unfolds as [policy|leaf_guard|leaf_guard].
    - exact (TemplateLNNatShortcut.TemplateLNNatShortcut.run_short_sorted_cumul_sound TemplateLNNatShortcut.TemplateLNNatShortcut.shortcut_guard wfΣ hInj hHeads hNorm
        hComparison translated policy _ valid_sort valid_instance valid_sort_spec valid_instance_spec
        Γ B A sB s sortedB sorted observed).
    - exact (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.cumulative_sound wfΣ hInj hHeads hNorm hComparison translated
        valid_sort valid_instance valid_sort_spec valid_instance_spec (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.reference_leaves leaf_guard)
        Γ B A sB s unfolds_valid sortedB sorted observed).
    - exact (TemplateLNNatShortcut.TemplateLNNatShortcut.run_short_sorted_cumul_sound leaf_guard wfΣ hInj hHeads hNorm
        hComparison translated (fun _ => true) _ valid_sort valid_instance valid_sort_spec valid_instance_spec
        Γ B A sB s sortedB sorted observed). }
  destruct lifted as [raised].
  destruct (PCUICRaiseLift.raise_lift wfΣ hNorm hInj hComparison typed sorted raised)
    as [t' [typed' same]].
  apply sq. exists t'. split; [exact typed'|].
  rewrite <- erased. destruct same as [->|[P [b ->]]]; [reflexivity|].
  apply TemplateConversionSimulations.TemplateConversionReduction.trans_up_at.
Qed.


Local Lemma expose_sort_sound Γ source A s result :
  Σ ⨾ Γ ⊢ source : A -> Σ ⨾ Γ ⊢ A : tSort s -> Sort.is_sprop s = false ->
  expose_sort declarations universes unfolds (K.read_context (trans_local Γ))
    (K.read (length Γ) (trans source)) ↦ result ->
  ∥ { head : term & (result = K.read (length Γ) (trans head)) × (Σ ⨾ Γ ⊢ source ≡ head : A) } ∥.
Proof.
  intros typed sorted relevant observed. unfold expose_sort in observed.
  destruct (K.syntax (K.read (length Γ) (trans source)));
    try exact (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.head_sound wfΣ hInj hHeads hNorm hComparison translated
      unfolds Γ source A s result typed sorted relevant observed).
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. subst result.
  apply sq. exists source. split; [reflexivity|]. now apply conv_Refl.
Qed.

Local Lemma expose_product_sound Γ source A s result :
  Σ ⨾ Γ ⊢ source : A -> Σ ⨾ Γ ⊢ A : tSort s -> Sort.is_sprop s = false ->
  expose_product declarations universes unfolds (K.read_context (trans_local Γ))
    (K.read (length Γ) (trans source)) ↦ result ->
  ∥ { head : term & (result = K.read (length Γ) (trans head)) × (Σ ⨾ Γ ⊢ source ≡ head : A) } ∥.
Proof.
  intros typed sorted relevant observed. unfold expose_product in observed.
  destruct (K.syntax (K.read (length Γ) (trans source)));
    try exact (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.head_sound wfΣ hInj hHeads hNorm hComparison translated
      unfolds Γ source A s result typed sorted relevant observed).
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. subst result.
  apply sq. exists source. split; [reflexivity|]. now apply conv_Refl.
Qed.

Lemma infer_sort_sound Γ raw inferred s :
  positive_inference Γ raw inferred ->
  infer_sort declarations universes unfolds (encoded_context Γ) inferred ↦ Some s ->
  ∥ { t : term & (Σ ⨾ Γ ⊢ t : tSort s) × (trans t = raw) } ∥.
Proof.
  intros inference observation.
  unfold infer_sort in observation.
  destruct (bind_some_observation _ _ _ observation) as [encoded [computed exposed]].
  destruct (inference _ computed) as [[t [A [typed [erased ->]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sA sorted].
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ exposed)
    as [residual [observed returned]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
  pose proof (type_Sort Σ Γ sA (typing_wf_local sorted)
    (PCUICWfUniverses.typing_wf_sort wfΣ sorted)) as sort_sorted.
  assert (relevant : Sort.is_sprop (Sort.super sA) = false) by (destruct sA; reflexivity).
  rewrite trans_local_length in observed.
  destruct (expose_sort_sound Γ A (tSort sA) (Sort.super sA) residual
    sorted sort_sorted relevant observed) as [[head [encoded_head converted]]].
  rewrite encoded_head in returned.
  destruct (trans head) eqn:shape; try discriminate.
  injection returned as <-.
  apply TemplateConversionSimulation.template_trans_sort_inv in shape.
  apply sq. exists t. split; [|exact erased].
  rewrite <- shape.
  eapply (TemplateConversionSimulation.typing_source_surface_core wfΣ hInj hNorm).
  - eapply type_Conv; [exact typed|exact (snd (conv_typing wfΣ _ _ _ _ converted))|exact converted].
  - exact (snd (conv_typing wfΣ _ _ _ _ converted)).
Qed.


Local Lemma closed_lookup_type (Γ : context) :
  PCUICAst.closed_ctx Γ = true ->
  forall n d, nth_error Γ n = Some d ->
  PCUICAst.closedn (length Γ - S n) d.(decl_type) = true.
Proof.
  induction Γ as [|head tail IH]; intros closed [|n] d found; try discriminate found.
  all: rewrite PCUICClosed.closedn_ctx_cons in closed.
  all: apply Bool.andb_true_iff in closed as [tail_closed head_closed].
  - injection found as <-. unfold test_decl in head_closed.
    replace (length (head :: tail) - 1) with (length tail) by (cbn [length]; lia).
    cbn [Nat.add] in head_closed.
    destruct (decl_body head) in head_closed.
    + exact (proj2 (proj1 (Bool.andb_true_iff _ _) head_closed)).
    + exact head_closed.
  - apply (IH tail_closed n d found).
Qed.

Local Lemma relative_lookup_sound Γ index :
  wf_local Σ Γ ->
  positive_inference Γ (Ast.tRel index)
    (p_ret (option_map TemplateBasicAst.decl_type (K.lookup (encoded_context Γ)
      (K.name_index (length (trans_local Γ)) index)))).
Proof.
  intros wfΓ result observation.
  destruct (nth_error Γ index) as [d|] eqn:found.
  2: {
    rewrite K.lookup_read_context in observation.
    unfold trans_local in observation. rewrite nth_error_map, found in observation.
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observation. discriminate.
  }
  assert (scoped : Ast.closedn (length (trans_local Γ) - S index)
    (TemplateBasicAst.decl_type (trans_decl d)) = true).
  { rewrite trans_local_length. cbn [trans_decl TemplateBasicAst.decl_type].
    apply nested_trans_closed.
    now apply (closed_lookup_type Γ (PCUICClosedTyp.closed_wf_local wfΣ wfΓ) index d). }
  assert (lookup : nth_error (trans_local Γ) index = Some (trans_decl d))
    by (unfold trans_local; now rewrite nth_error_map, found).
  rewrite (K.lookup_read_type _ _ _ lookup scoped) in observation.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observation.
  injection observation as <-.
  apply sq. exists (tRel index), (lift (S index) 0 (decl_type d)).
  split; [eapply type_Rel; eauto using wf_local_c_of_wf_local|].
  split; [reflexivity|now rewrite trans_lift].
Qed.


Lemma infer_lambda_sound Γ na rawA rawb domain body :
  positive_inference Γ rawA domain ->
  (forall s A, Σ ⨾ Γ ⊢ A : tSort s -> trans A = rawA ->
    isSortRel s na.(binder_relevance) ->
    positive_inference (vass na s A :: Γ) rawb (body tt)) ->
  positive_inference Γ (Ast.tLambda na rawA rawb)
    (infer_lambda declarations universes unfolds (encoded_context Γ) na
      (K.read (length (trans_local Γ)) rawA) domain body).
Proof.
  intros domain_sound body_sound result observation.
  unfold infer_lambda in observation.
  destruct (bind_some_observation _ _ _ observation) as [s [exposed next]].
  destruct (infer_sort_sound _ _ _ _ domain_sound exposed) as [[A [sorted erased]]].
  destruct (ReflectEq.eqb (relevance_of_sort s) na.(binder_relevance)) eqn:relevance.
  2: { apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in next. discriminate. }
  apply ReflectEq.eqb_eq in relevance.
  destruct (bind_some_observation _ _ _ next) as [ty [inferred returned]].
  destruct (body_sound s A sorted erased relevance _ inferred)
    as [[b [B [typed [erased_body ->]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sb sortedB].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
  apply sq. exists (tLambda na s sb A B b), (tProd na s sb A B).
  split.
  - apply type_Lambda; [|exact sortedB|exact typed].
    split; [exact tt|]. exists s. split; [exact sorted|].
    constructor. now split.
  - split.
    + cbn [trans]. now rewrite erased, erased_body.
    + injection returned as <-.
      change (K.encode (Ast.tProd na (K.syntax (K.read (length (trans_local Γ)) rawA))
         (K.syntax (K.abstract_binder (length (encoded_context Γ))
           (K.read (S (length (trans_local Γ))) (trans B))))) = quoted Γ (tProd na s sb A B)).
      rewrite K.read_context_length, K.abstract_binder_read, <- erased.
      reflexivity.
Qed.


Lemma infer_product_sound Γ na rawA rawB domain body_sort :
  positive_inference Γ rawA domain ->
  (forall s A sb, Σ ⨾ Γ ⊢ A : tSort s -> trans A = rawA ->
    isSortRel s na.(binder_relevance) -> body_sort tt ↦ Some sb ->
    ∥ { B : term & (Σ ⨾ (vass na s A :: Γ) ⊢ B : tSort sb) × (trans B = rawB) } ∥) ->
  positive_inference Γ (Ast.tProd na rawA rawB)
    (infer_product declarations universes unfolds (encoded_context Γ) na domain body_sort).
Proof.
  intros domain_sound body_sound result observation.
  unfold infer_product in observation.
  destruct (bind_some_observation _ _ _ observation) as [s [exposed next]].
  destruct (infer_sort_sound _ _ _ _ domain_sound exposed) as [[A [sorted erased]]].
  destruct (ReflectEq.eqb (relevance_of_sort s) na.(binder_relevance)) eqn:relevance.
  2: { apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in next. discriminate. }
  apply ReflectEq.eqb_eq in relevance.
  destruct (bind_some_observation _ _ _ next) as [sb [inferred returned]].
  destruct (body_sound s A sb sorted erased relevance inferred) as [[B [sortedB erasedB]]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  apply sq. exists (tProd na s sb A B), (tSort (Sort.sort_of_product s sb)).
  split.
  - apply type_Prod; [|exact sortedB].
    split; [exact tt|]. exists s. split; [exact sorted|].
    constructor. now split.
  - split; [cbn [trans]; now rewrite erased, erasedB|reflexivity].
Qed.

Lemma infer_let_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ na rawA rawb rawt domain value_type body :
  positive_inference Γ rawA domain ->
  positive_inference Γ rawb value_type ->
  (forall s A b, Σ ⨾ Γ ⊢ A : tSort s -> trans A = rawA ->
    Σ ⨾ Γ ⊢ b : A -> trans b = rawb -> isSortRel s na.(binder_relevance) ->
    positive_inference (vdef na s b A :: Γ) rawt (body tt)) ->
  positive_inference Γ (Ast.tLetIn na rawb rawA rawt)
    (infer_let declarations universes unfolds valid_sort valid_instance (encoded_context Γ) na
      (K.read (length (trans_local Γ)) rawA) (K.read (length (trans_local Γ)) rawb)
      domain value_type body).
Proof.
  intros domain_sound value_sound body_sound result observation.
  unfold infer_let in observation.
  destruct (bind_some_observation _ _ _ observation) as [s [exposed next]].
  destruct (infer_sort_sound _ _ _ _ domain_sound exposed) as [[A [sorted erased]]].
  destruct (ReflectEq.eqb (relevance_of_sort s) na.(binder_relevance)) eqn:relevance.
  2: { apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in next. discriminate. }
  apply ReflectEq.eqb_eq in relevance.
  destruct (bind_some_observation _ _ _ next) as [[] [checked continuation]].
  rewrite <- erased in checked.
  destruct (check_sound _ _ valid_instance_spec valid_sort_spec _ _ _ _ _ value_sound sorted checked) as [[b [typedb erasedb]]].
  destruct (bind_some_observation _ _ _ continuation) as [ty [inferred returned]].
  destruct (body_sound s A b sorted erased typedb erasedb relevance _ inferred)
    as [[t [B [typed [erasedt ->]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sb sortedB].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  apply sq. exists (tLetIn na s b A t B), (subst0 [b] B).
  split.
  - eapply type_LetIn; [|exact sortedB|exact typed].
    split; [exact typedb|]. exists s. split; [exact sorted|].
    constructor. now split.
  - split.
    + cbn [trans]. now rewrite erasedb, erased, erasedt.
    + change (H.instantiate [K.read (length (trans_local Γ)) rawb]
        (K.abstract_binder (length (encoded_context Γ))
          (K.read (S (length (trans_local Γ))) (trans B))) = quoted Γ (subst0 [b] B)).
      rewrite K.read_context_length, K.abstract_binder_read.
      etransitivity; [exact (H.instantiate_read _ [rawb] (trans B))|].
      rewrite trans_subst.
      cbn [map]. now rewrite erasedb.
Qed.


Lemma apply_argument_sound_strong valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ rawf rawa function_type argument_type :
  positive_inference Γ rawf function_type ->
  positive_inference Γ rawa argument_type ->
  forall result,
  apply_argument declarations universes unfolds valid_sort valid_instance (encoded_context Γ)
      (K.read (length (trans_local Γ)) rawa) argument_type function_type ↦ Some result ->
  (exists a, trans a = rawa) /\
  positive_inference Γ (Ast.mkApps rawf [rawa]) (p_ret (Some result)).
Proof.
  intros function_sound argument_sound result observation.
  unfold apply_argument in observation.
  destruct (bind_some_observation _ _ _ observation) as [ty [inferred exposed]].
  destruct (function_sound _ inferred) as [[f [X [typed [erased ->]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sX sorted].
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ exposed)
    as [residual [observed continued]].
  pose proof (type_Sort Σ Γ sX (typing_wf_local sorted)
    (PCUICWfUniverses.typing_wf_sort wfΣ sorted)) as sort_sorted.
  assert (relevant : Sort.is_sprop (Sort.super sX) = false) by (destruct sX; reflexivity).
  rewrite trans_local_length in observed.
  destruct (expose_product_sound Γ X (tSort sX) (Sort.super sX) residual
    sorted sort_sorted relevant observed) as [[head [encoded_head converted]]].
  rewrite encoded_head in continued.
  destruct (trans head) eqn:shape; try solve [
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in continued; discriminate].
  destruct (TemplateConversionSimulation.template_trans_product_inv _ _ _ _ shape)
    as [sa [sb [A [B [[shapeH erasedA] erasedB]]]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as typedH.
  assert (typedf : Σ ⨾ Γ ⊢ f : tProd na sa sb A B).
  { rewrite <- shapeH. eapply (TemplateConversionSimulation.typing_source_surface_core wfΣ hInj hNorm).
    - eapply type_Conv; eassumption.
    - exact typedH. }
  destruct (TemplateConversionSimulation.source_surface_core_typing_sort wfΣ hInj hNorm typedH)
    as [sc typedC].
  rewrite shapeH in typedC.
  destruct (inversion_tProd typedC) as [domain sortedB].
  destruct (bind_some_observation _ _ _ continued) as [[] [checked returned]].
  change (check declarations universes unfolds valid_sort valid_instance (encoded_context Γ) argument_type
    (K.read (length Γ) t1) ↦ Some tt) in checked.
  rewrite <- trans_local_length, <- erasedA in checked.
  destruct (check_sound _ _ valid_instance_spec valid_sort_spec _ _ _ _ _ argument_sound (unlift_TypUniv domain) checked)
    as [[a [typeda eraseda]]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  split; [now exists a|].
  intros encoded returned.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  apply sq. exists (tApp na sa sb A B f a), (subst0 [a] B).
  split.
  - eapply type_App; eassumption.
  - split.
    + cbn [trans]. now rewrite erased, eraseda.
    + change (H.instantiate [K.read (length (trans_local Γ)) rawa]
        (K.read_at (length Γ) 1 t2) = quoted Γ (subst0 [a] B)).
      rewrite trans_local_length, <- eraseda, <- erasedB.
      etransitivity; [exact (H.instantiate_read _ [trans a] (trans B))|].
      rewrite trans_subst.
      reflexivity.
Qed.

Lemma apply_argument_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ rawf rawa function_type argument_type :
  positive_inference Γ rawf function_type ->
  positive_inference Γ rawa argument_type ->
  positive_inference Γ (Ast.mkApps rawf [rawa])
    (apply_argument declarations universes unfolds valid_sort valid_instance (encoded_context Γ)
      (K.read (length (trans_local Γ)) rawa) argument_type function_type).
Proof.
  intros function_sound argument_sound result observation.
  destruct (apply_argument_sound_strong _ _ valid_instance_spec valid_sort_spec Γ rawf rawa _ _
    function_sound argument_sound result observation) as [_ sound].
  apply sound, hasdef_ret.
Qed.

Lemma apply_arguments_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ rawf rawargs encoded function_type :
  positive_inference Γ rawf function_type ->
  Forall2 (fun raw '(encoded, inferred) =>
    encoded = K.read (length (trans_local Γ)) raw /\ positive_inference Γ raw inferred)
    rawargs encoded ->
  positive_inference Γ (Ast.mkApps rawf rawargs)
    (apply_arguments declarations universes unfolds valid_sort valid_instance (encoded_context Γ) encoded function_type).
Proof.
  intros sound arguments. revert rawf function_type sound.
  induction arguments as [|a [encoded inferred] args rest [-> argument_sound] _ IH];
    intros rawf function_type sound.
  - exact sound.
  - cbn [apply_arguments].
    replace (Ast.mkApps rawf (a :: args)) with (Ast.mkApps (Ast.mkApps rawf [a]) args)
      by (rewrite AstUtils.mkApps_app; reflexivity).
    apply IH. now apply (apply_argument_sound _ _ valid_instance_spec valid_sort_spec).
Qed.

Lemma apply_spine_from_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ rawargs encoded :
  Forall2 (fun raw '(encoded, inferred) =>
    encoded = K.read (length (trans_local Γ)) raw /\ positive_inference Γ raw inferred)
    rawargs encoded ->
  forall rawf values body,
  Forall (is_read (length (trans_local Γ))) values ->
  positive_inference Γ rawf (p_ret (Some (pending_at 0 values body))) ->
  positive_inference Γ (Ast.mkApps rawf rawargs)
    (apply_spine_from declarations universes unfolds (encoded_context Γ)
      (check declarations universes unfolds valid_sort valid_instance (encoded_context Γ))
      encoded values body).
Proof.
  intros arguments.
  induction arguments as [|a [encoded inferred] args rest [-> argument_sound] _ IH];
    intros rawf values body stable sound.
  - exact sound.
  - intros result ran.
    destruct (apply_spine_step _ _ _ _ _ (length (trans_local Γ)) _ _ _ _ _ _ _ ran)
      as [stepped [values' [body' [step [continued [shape agrees]]]]]].
    destruct (apply_argument_sound_strong _ _ valid_instance_spec valid_sort_spec Γ rawf a _ _
      sound argument_sound stepped step) as [[b erased] sound_step].
    assert (read_arg : is_read (length (trans_local Γ)) (K.read (length (trans_local Γ)) a))
      by (exists b; now rewrite erased).
    replace (Ast.mkApps rawf (a :: args)) with (Ast.mkApps (Ast.mkApps rawf [a]) args)
      by (rewrite AstUtils.mkApps_app; reflexivity).
    apply (IH (Ast.mkApps rawf [a]) values' body'); [| |exact continued].
    + destruct shape as [-> | ->]; repeat constructor; assumption.
    + rewrite <- (agrees read_arg stable). exact sound_step.
Qed.

Lemma apply_spine_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ rawf rawargs encoded function_type :
  positive_inference Γ rawf function_type ->
  Forall2 (fun raw '(encoded, inferred) =>
    encoded = K.read (length (trans_local Γ)) raw /\ positive_inference Γ raw inferred)
    rawargs encoded ->
  positive_inference Γ (Ast.mkApps rawf rawargs)
    (apply_spine declarations universes unfolds (encoded_context Γ)
      (check declarations universes unfolds valid_sort valid_instance (encoded_context Γ))
      encoded function_type).
Proof.
  intros sound arguments result ran. unfold apply_spine in ran.
  destruct (bind_some_observation _ _ _ ran) as [ty [observed continued]].
  refine (apply_spine_from_sound _ _ valid_instance_spec valid_sort_spec Γ rawargs encoded arguments
    rawf [] ty (Forall_nil _) _ result continued).
  intros returned_type returned.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  exact (sound _ observed).
Qed.


Local Lemma relative_name_read size depth index :
  relative_name size depth
    (if index <? depth then index else depth + K.name_index size (index - depth)) =
  K.name_index (depth + size) index.
Proof.
  unfold relative_name. destruct (index <? depth) eqn:bound.
  - rewrite bound. unfold K.name_index.
    apply Nat.ltb_lt in bound.
    rewrite (proj2 (Nat.ltb_lt index (depth + size)) ltac:(lia)).
    lia.
  - rewrite (proj2 (Nat.ltb_ge (depth + K.name_index size (index - depth)) depth) ltac:(lia)).
    replace (depth + K.name_index size (index - depth) - depth) with (K.name_index size (index - depth)) by lia.
    unfold K.name_index.
    apply Nat.ltb_ge in bound.
    destruct (index - depth <? size) eqn:scoped.
    + apply Nat.ltb_lt in scoped.
      rewrite (proj2 (Nat.ltb_lt index (depth + size)) ltac:(lia)).
      rewrite (proj2 (Nat.leb_le (size - (index - depth)) size) ltac:(lia)).
      lia.
    + apply Nat.ltb_ge in scoped.
      rewrite (proj2 (Nat.ltb_ge index (depth + size)) ltac:(lia)).
      rewrite (proj2 (Nat.leb_gt (S (index - depth)) size) ltac:(lia)).
      lia.
Qed.

Context (guard : recursive_guard) (sound_guard : direct_recursive_guard_spec (Σ := Σ) guard).

Local Lemma infer_at_relative_sound valid_sort valid_instance Γ size depth index :
  depth + size = length (trans_local Γ) ->
  wf_local Σ Γ ->
  positive_inference Γ (Ast.tRel index)
    (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
      (K.syntax (K.read_at size depth (Ast.tRel index))) (encoded_context Γ)).
Proof.
  intros length_eq wfΓ.
  change (positive_inference Γ (Ast.tRel index)
    (p_ret (option_map TemplateBasicAst.decl_type
      (K.lookup (encoded_context Γ)
        (relative_name size depth
          (if index <? depth then index else depth + K.name_index size (index - depth))))))).
  rewrite relative_name_read, length_eq.
  exact (relative_lookup_sound Γ index wfΓ).
Qed.

Local Lemma opened_assumption Γ size depth na s A :
  depth + size = length (trans_local Γ) ->
  extend (encoded_context Γ) na None (K.open_binders size depth (K.read_at size depth (trans A))) =
  encoded_context (vass na s A :: Γ).
Proof.
  intros lengths. rewrite K.open_binders_read, lengths. reflexivity.
Qed.

Local Lemma opened_definition Γ size depth na s b A :
  depth + size = length (trans_local Γ) ->
  extend (encoded_context Γ) na
    (Some (K.open_binders size depth (K.read_at size depth (trans b))))
    (K.open_binders size depth (K.read_at size depth (trans A))) =
  encoded_context (vdef na s b A :: Γ).
Proof.
  intros lengths. rewrite !K.open_binders_read, lengths. reflexivity.
Qed.

Local Lemma infer_constant_sound valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    Γ name inst (wfΓ : wf_local Σ Γ) :
  positive_inference Γ (Ast.tConst name inst)
    (infer_constant declarations valid_instance (encoded_context Γ) name inst).
Proof.
  intros result observed. unfold infer_constant in observed.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed.
  destruct (template_lookup declarations name) as [[cb|block]|] eqn:lookup; try discriminate.
  destruct (snd (template_constants_of_translation wfΣ translated) name cb lookup)
    as [original [declared ->]].
  cbn [trans_constant_body Ast.Env.cst_universes Ast.Env.cst_type] in observed.
  destruct (valid_instance original.(cst_universes) inst) eqn:valid; try discriminate.
  injection observed as <-.
  apply sq. exists (tConst name inst), (subst_instance inst original.(cst_type)).
  split.
  - eapply type_Const; [exact wfΓ|exact declared|now apply valid_instance_spec].
  - split; [reflexivity|]. now rewrite K.read_context_length, trans_subst_instance.
Qed.

Local Lemma infer_nat_sound Γ ind n :
  wf_local Σ Γ ->
  positive_inference Γ (Ast.tNat ind n)
    (p_ret (option_map (K.read (length (encoded_context Γ)))
      (template_nat_literal_type declarations ind))).
Proof.
  intros wfΓ result returned.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
  destruct (template_nat_literal_type declarations ind) as [A|] eqn:found;
    cbn [option_map] in returned; [|discriminate].
  injection returned as <-.
  destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations Γ ind n A
    translated wfΓ found) as [[typed erased]].
  apply sq. exists (tNat ind n), (tInd ind [] []).
  split; [exact typed|]. split; [reflexivity|].
  now rewrite K.read_context_length, erased.
Qed.

Local Lemma projection_result_read size p receiver reduced :
  projection_result declarations size p (K.read size receiver) (K.read size reduced) =
  option_map (K.read size) (direct_projection_result declarations p receiver reduced).
Proof.
  unfold projection_result, direct_projection_result.
  destruct (AstUtils.decompose_app reduced) as [head args] eqn:decomposed.
  assert (encoded :
    AstUtils.decompose_app (K.syntax (K.read size reduced)) =
    (K.syntax (K.read size head), map (K.map_free (K.name_index size) 0) args)).
  { destruct reduced; cbn [AstUtils.decompose_app] in decomposed;
      injection decomposed as <- <-; reflexivity. }
  rewrite encoded.
  destruct head as [| | | | | | | | | |ind inst| | | | | | | | | | | names payload expansion];
    try reflexivity.
  cbn [K.read K.read_at K.syntax K.map_free_shared syntax_equal K.map_free K.map_free_step].
  rewrite length_map.
  destruct (andb (ReflectEq.eqb ind p.(proj_ind)) (Nat.eqb (length args) p.(proj_npars)));
    [|reflexivity].
  destruct (direct_projection_decl declarations p) as [pd|]; [|reflexivity].
  cbn [option_map]. unfold template_projection_type.
  rewrite <- map_rev, map_map.
  change (Some (H.instantiate
    (map (K.read size) (receiver :: List.rev args))
    (K.read_at size (length (map (K.read size) (receiver :: List.rev args)))
      (subst_instance inst pd.(Ast.Env.proj_type)))) =
    Some (K.read size (Ast.subst (receiver :: List.rev args) 0
      (subst_instance inst pd.(Ast.Env.proj_type))))).
  rewrite length_map. now rewrite H.instantiate_read.
Qed.

Local Lemma infer_projection_sound Γ p raw inferred :
  positive_inference Γ raw inferred ->
  positive_inference Γ (Ast.tProj p raw)
    (infer_projection declarations universes unfolds (encoded_context Γ)
      p (K.read (length (trans_local Γ)) raw) inferred).
Proof.
  intros source_sound result observation.
  unfold infer_projection in observation.
  destruct (bind_some_observation _ _ _ observation) as [ty [computed next]].
  destruct (source_sound _ computed) as [[c [A [typed [erased ->]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ next)
    as [residual [head_observed returned]].
  pose proof (type_Sort Σ Γ s (typing_wf_local sorted)
    (PCUICWfUniverses.typing_wf_sort wfΣ sorted)) as sort_sorted.
  assert (relevant : Sort.is_sprop (Sort.super s) = false)
    by (destruct s; reflexivity).
  rewrite trans_local_length in head_observed.
  destruct (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.head_sound wfΣ hInj hHeads hNorm hComparison translated
    unfolds Γ A (tSort s) (Sort.super s) residual
    sorted sort_sorted relevant head_observed) as [[H0 [read_head converted]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as sorted_head.
  assert (typed_head : Σ ⨾ Γ ⊢ c : H0) by (eapply type_Conv; eassumption).
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
  rewrite read_head, K.read_context_length, trans_local_length, <- erased,
    projection_result_read in returned.
  destruct (direct_projection_result declarations p (trans c) (trans H0))
    as [T|] eqn:computed_type; [|discriminate].
  cbn [option_map] in returned. injection returned as <-.
  destruct (direct_projection_result_sound wfΣ hInj hNorm
    (completed_direct_environment_contract wfΣ declarations translated)
    Γ p c H0 s T typed_head sorted_head computed_type)
    as [[t [B [[typed_projected erased_projected] erased_type]]]].
  apply sq. exists t, B.
  split; [exact typed_projected|]. split.
  - now rewrite erased_projected, erased.
  - now rewrite trans_local_length, erased_type.
Qed.

Local Lemma primitive_type_name_sound tag name :
  primitive_type_name declarations universes tag = Some name ->
  exists cb, primitive_constant Σ tag = Some name /\
    declared_constant Σ name cb /\ primitive_invariants tag cb.
Proof.
  unfold primitive_type_name.
  assert (registration : primitive_registration universes tag = primitive_constant Σ tag).
  { destruct tag; reflexivity. }
  rewrite registration. destruct (primitive_constant Σ tag) as [c|] eqn:registered;
    [|discriminate].
  destruct (template_lookup declarations c) as [[raw|]|] eqn:found;
    [|discriminate|discriminate].
  intro selected. injection selected as <-.
  destruct (snd (template_constants_of_translation wfΣ translated) _ _ found)
    as [cb [declared _]].
  exists cb. split; [reflexivity|]. split; [exact declared|].
  exact (proj1 (retroknowledge_wellformed _ _ _ registered declared)).
Qed.

Local Lemma infer_scalar_sound Γ (wfΓ : wf_local Σ Γ) (p : prim_val term)
    (scalar : match prim_val_tag p with primArray => False | _ => True end) :
  positive_inference Γ (trans (tPrim p)) (infer_scalar declarations universes (prim_val_tag p)).
Proof.
  intros result observed.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed.
  destruct (primitive_type_name declarations universes (prim_val_tag p))
    as [name|] eqn:selected; [|discriminate].
  cbn [option_map] in observed. injection observed as <-.
  destruct (primitive_type_name_sound _ _ selected) as [cb [registered [declared inv]]].
  assert (hypotheses : primitive_typing_hyps typing Σ Γ p).
  { destruct p as [tag value]. destruct value; cbn in scalar; [constructor|constructor|constructor|contradiction]. }
  apply sq. exists (tPrim p), (prim_type p name).
  split; [exact (type_Prim _ _ p _ _ wfΓ registered declared inv hypotheses)|].
  split; [reflexivity|].
  destruct p as [tag value]; destruct value; cbn in scalar; [reflexivity|reflexivity|reflexivity|contradiction].
Qed.

Local Lemma check_elements_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ A s (sorted : Σ ⨾ Γ ⊢ A : tSort s) raw elements :
  Forall2 (positive_inference Γ) raw elements ->
  check_elements declarations universes unfolds valid_sort valid_instance (encoded_context Γ) (quoted Γ A) elements ↦ Some tt ->
  ∥ { values : list term & All_Forall.All (fun value => Σ ⨾ Γ ⊢ value : A) values ×
      (map trans values = raw) } ∥.
Proof.
  intros aligned. induction aligned as [|x input xs rest source aligned IH]; intro checked.
  - apply sq. exists []; split; constructor.
  - cbn [check_elements] in checked.
    destruct (bind_some_observation _ _ _ checked) as [[] [first_checked rest_checked]].
    destruct (check_sound _ _ valid_instance_spec valid_sort_spec _ _ _ _ _ source sorted first_checked) as [[a [typed erased]]].
    destruct (IH rest_checked) as [[args [typed_args erased_args]]].
    apply sq. exists (a :: args). split; [now constructor|].
    cbn [map]. now rewrite erased, erased_args.
Qed.

Local Lemma infer_array_sound valid_sort
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s) valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    Γ (wfΓ : wf_local Σ Γ) u rawA rawd rawxs type_of default values :
  positive_inference Γ rawA type_of ->
  positive_inference Γ rawd default ->
  Forall2 (positive_inference Γ) rawxs values ->
  positive_inference Γ (Ast.tArray u rawxs rawd rawA)
    (infer_array declarations universes unfolds valid_sort valid_instance (encoded_context Γ) u
      (K.read (length (trans_local Γ)) rawA) type_of default values).
Proof.
  intros type_sound default_sound values_sound result observed.
  unfold infer_array in observed.
  destruct (primitive_type_name declarations universes primArray) as [name|] eqn:selected;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct (valid_sort (sType u)) eqn:valid;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  pose proof (wfu := proj1 (valid_sort_spec _) valid).
  destruct (primitive_type_name_sound _ _ selected) as [cb [registered [declared inv]]].
  destruct (bind_some_observation _ _ _ observed) as [[] [type_checked next]].
  destruct (check_sound _ _ valid_instance_spec valid_sort_spec Γ rawA type_of (tSort (sType u)) _
    type_sound (type_Sort _ _ _ wfΓ wfu) type_checked) as [[A [typedA erasedA]]].
  rewrite <- erasedA in next.
  destruct (bind_some_observation _ _ _ next) as [[] [default_checked rest]].
  destruct (check_sound _ _ valid_instance_spec valid_sort_spec _ _ _ _ _ default_sound typedA default_checked) as [[d [typedd eras_d]]].
  destruct (bind_some_observation _ _ _ rest) as [[] [values_checked returned]].
  destruct (check_elements_sound _ _ valid_instance_spec valid_sort_spec _ _ _ typedA _ _ values_sound values_checked)
    as [[xs [typedxs erasedxs]]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  set (a := {| array_universe := u; array_type := A; array_default := d; array_value := xs |}).
  apply sq. exists (tPrim (prim_array a)), (prim_type (prim_array a) name).
  split.
  - apply (type_Prim _ _ (prim_array a) _ _ wfΓ registered declared inv).
    exact (prim_array_hyps _ _ _ a wfu typedA typedd typedxs).
  - split.
    + change (Ast.tArray u (map trans xs) (trans d) (trans A) = Ast.tArray u rawxs rawd rawA).
      now rewrite erasedA, eras_d, erasedxs.
    + reflexivity.
Qed.

Local Definition checked_argument Γ raw input :=
  let '(encoded, inferred) := input in
  encoded = K.read (length (trans_local Γ)) raw /\ positive_inference Γ raw inferred.

Local Lemma check_telescope_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ Δ subs raw inputs
    (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope subs 0 Δ))) :
  Forall2 (checked_argument Γ) raw inputs ->
  check_telescope declarations universes unfolds valid_sort valid_instance (encoded_context Γ)
    (trans_local Δ) (map (fun t => quoted Γ t) subs) inputs ↦ Some tt ->
  ∥ { args : list term & ctx_inst (typing Σ) Γ args (subst_telescope subs 0 Δ) ×
      (map trans args = raw) } ∥.
Proof.
  induction Δ as [|[na [b|] A sd] rest IH] in subs, raw, inputs, wfΔ |- *;
    intros aligned checked.
  - destruct aligned.
    + apply sq. exists []. split; [constructor|reflexivity].
    + apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in checked. discriminate.
  - rewrite subst_telescope_cons in wfΔ. cbn [map_decl] in wfΔ.
    pose proof (wfRest := telescope_definition_context wfΣ wfΔ).
    change (wf_local Σ (Γ ,,, List.rev
      (subst_telescope [subst0 subs b] 0 (subst_telescope subs (1 + 0) rest)))) in wfRest.
    rewrite <- subst_app_telescope in wfRest.
    cbn [trans_local map trans_decl check_telescope TemplateBasicAst.decl_body option_map decl_body] in checked.
    rewrite K.read_context_length in checked.
    rewrite <- (map_map trans (K.read (length (trans_local Γ))) subs) in checked.
    rewrite (length_map (K.read (length (trans_local Γ))) (map trans subs)) in checked.
    change (check_telescope declarations universes unfolds valid_sort valid_instance (encoded_context Γ)
      (trans_local rest)
      (H.instantiate (map (K.read (length (trans_local Γ))) (map trans subs))
        (K.read_at (length (trans_local Γ)) (length (map trans subs)) (trans b))
        :: map (K.read (length (trans_local Γ))) (map trans subs)) inputs ↦ Some tt) in checked.
    rewrite H.instantiate_read, <- trans_subst, map_map in checked.
    destruct (IH (subst0 subs b :: subs) _ _ wfRest aligned checked)
      as [[args [typed erased]]].
    apply sq. exists args. split; [|exact erased].
    rewrite subst_telescope_cons. constructor. now rewrite <- subst_app_telescope.
  - rewrite subst_telescope_cons in wfΔ. cbn [map_decl] in wfΔ.
    destruct aligned as [|x [a inferred] xs args [read_arg source] aligned].
    { apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in checked. discriminate. }
    cbn [fst snd] in read_arg, source.
    cbn [trans_local map trans_decl check_telescope TemplateBasicAst.decl_body
      TemplateBasicAst.decl_type option_map decl_type decl_body] in checked.
    rewrite K.read_context_length in checked.
    rewrite <- (map_map trans (K.read (length (trans_local Γ))) subs) in checked.
    rewrite (length_map (K.read (length (trans_local Γ))) (map trans subs)) in checked.
    change (bind_some (check declarations universes unfolds valid_sort valid_instance (encoded_context Γ) inferred
      (H.instantiate (map (K.read (length (trans_local Γ))) (map trans subs))
        (K.read_at (length (trans_local Γ)) (length (map trans subs)) (trans A)))) (fun _ => check_telescope declarations universes unfolds valid_sort valid_instance (encoded_context Γ) (trans_local rest) (a :: map (K.read (length (trans_local Γ))) (map trans subs)) args) ↦ Some tt) in checked.
    rewrite H.instantiate_read, <- trans_subst, map_map in checked.
    pose proof (sorted := unlift_TypUniv (All_local_env_tip (telescope_head wfΔ)).2).
    destruct (bind_some_observation _ _ _ checked) as [[] [value_checked continued]].
    destruct (check_sound _ _ valid_instance_spec valid_sort_spec _ _ _ _ _ source sorted value_checked) as [[arg [typed erased]]].
    pose proof (wfRest := telescope_argument_context wfΣ wfΔ typed).
    change (wf_local Σ (Γ ,,, List.rev
      (subst_telescope [arg] 0 (subst_telescope subs (1 + 0) rest)))) in wfRest.
    rewrite <- subst_app_telescope in wfRest.
    rewrite read_arg, <- erased in continued.
    destruct (IH (arg :: subs) _ _ wfRest aligned continued) as [[tail [tail_typed tail_erased]]].
    apply sq. exists (arg :: tail). split.
    + rewrite subst_telescope_cons. constructor; [exact typed|now rewrite <- subst_app_telescope].
    + cbn [map]. now rewrite erased, tail_erased.
Qed.


Local Lemma infer_inductive_sound valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst) valid_sort
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ ind inst raw inputs :
  wf_local Σ Γ ->
  Forall2 (checked_argument Γ) raw inputs ->
  positive_inference Γ (Ast.mkApps (Ast.tInd ind inst) raw)
    (infer_inductive declarations universes unfolds valid_sort valid_instance (encoded_context Γ) ind inst inputs).
Proof.
  intros wfΓ aligned result observed.
  unfold infer_inductive in observed.
  destruct (template_inductive declarations ind) as [[md id]|] eqn:found;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct (valid_instance md.(Ast.Env.ind_universes) inst) eqn:valid;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct (direct_inductive_lookup (completed_direct_environment_contract wfΣ declarations translated)
    _ _ _ found) as [M [I [[declared block] body]]].
  rewrite (direct_translated_universes _ _ _ block) in valid.
  apply valid_instance_spec in valid.
  pose proof (boundary := fst (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared valid)).
  assert (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (List.rev (ind_telescope M I inst))))).
  { now rewrite subst_telescope_empty, List.rev_involutive. }
  destruct (bind_some_observation _ _ _ observed) as [[] [checked returned]].
  rewrite (template_inductive_telescope_trans _ _ _ _ _ _ block body) in checked.
  destruct (check_telescope_sound _ _ valid_instance_spec valid_sort_spec Γ _ [] _ _ wfΔ aligned checked) as [[args [typed erased]]].
  rewrite subst_telescope_empty in typed.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  apply sq. exists (tInd ind inst args), (tSort (subst_instance_sort inst I.(ind_sort))).
  split; [eapply type_Ind; eauto using wf_local_c_of_wf_local|]. split.
  - cbn [trans]. now rewrite erased.
  - rewrite (template_translated_sort _ _ _ _ _ _ body). reflexivity.
  (*
    destruct (map_option_out _) eqn:indices; [|discriminate].
    injection body as <-. reflexivity. *)
Qed.

Local Lemma checked_arguments_read Γ raw inputs :
  Forall2 (checked_argument Γ) raw inputs ->
  map fst inputs = map (K.read (length (trans_local Γ))) raw.
Proof.
  intros aligned. induction aligned as [|term [encoded inferred] raw inputs [read_input _] _ IH];
    cbn [map fst]; [reflexivity|now rewrite read_input, IH].
Qed.

Local Lemma infer_constructor_sound valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst) valid_sort
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ ind index inst raw inputs :
  wf_local Σ Γ ->
  Forall2 (checked_argument Γ) raw inputs ->
  positive_inference Γ (Ast.mkApps (Ast.tConstruct ind index inst) raw)
    (infer_constructor declarations universes unfolds valid_sort valid_instance (encoded_context Γ) ind index inst inputs).
Proof.
  intros wfΓ aligned result observed.
  unfold infer_constructor in observed.
  destruct (template_constructor declarations ind index) as [[md cd]|] eqn:found;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct (valid_instance md.(Ast.Env.ind_universes) inst) eqn:valid;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct (direct_constructor_lookup (completed_direct_environment_contract wfΣ declarations translated)
    _ _ _ _ found) as [M [I [D [[declared block] body]]]].
  rewrite (direct_translated_universes _ _ _ block) in valid.
  apply valid_instance_spec in valid. subst cd.
  pose proof (boundary := conv_boundary_cstr_telescope (wfΣ := wfΣ) wfΓ declared valid).
  assert (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (List.rev (cstr_telescope ind M D inst))))).
  { now rewrite subst_telescope_empty, List.rev_involutive. }
  destruct (bind_some_observation _ _ _ observed) as [[] [checked returned]].
  pose proof (fields := template_constructor_telescope_trans ind M D md inst block valid).
  rewrite fields in checked.
  destruct (check_telescope_sound _ _ valid_instance_spec valid_sort_spec Γ _ [] _ _ wfΔ aligned checked) as [[args [typed erased]]].
  rewrite subst_telescope_empty in typed.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  apply sq. exists (tConstruct ind index inst args), (cstr_node_type ind M D inst args).
  split; [eapply type_Construct; eauto using wf_local_c_of_wf_local|]. split.
  - cbn [trans]. now rewrite erased.
  - rewrite K.read_context_length, (checked_arguments_read _ _ _ aligned), C.constructor_type_read.
    rewrite fields, direct_telescope_trans, <- erased.
    now rewrite (direct_constructor_result_trans ind inst M md D args block valid).
Qed.

Local Lemma infer_spine_sound valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst) valid_sort
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ f a rest inputs inferred :
  wf_local Σ Γ ->
  positive_inference Γ f inferred ->
  Forall2 (checked_argument Γ) (a :: rest) inputs ->
  positive_inference Γ (Ast.tApp f (a :: rest))
    (infer_spine declarations universes unfolds valid_sort valid_instance (encoded_context Γ)
      (K.syntax (K.read (length (trans_local Γ)) f)) inputs inferred).
Proof.
  intros wfΓ fun_sound args_sound.
  pose proof (ordinary := apply_spine_sound _ _ valid_instance_spec valid_sort_spec Γ f (a :: rest) inputs inferred
    fun_sound args_sound).
  destruct f; cbn [K.read K.read_at K.syntax K.map_free_shared syntax_equal
    K.map_free K.map_free_step infer_spine] in *;
    try exact ordinary.
  - intros result observed.
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. discriminate.
  - exact (infer_inductive_sound _ valid_instance_spec _ valid_sort_spec Γ ind u (a :: rest) inputs wfΓ args_sound).
  - exact (infer_constructor_sound _ valid_instance_spec _ valid_sort_spec Γ ind idx u (a :: rest) inputs wfΓ args_sound).
Qed.

Local Definition read_signatures Γ :=
  map (TemplateBasicAst.map_def (fun ty => K.syntax (K.read (length (trans_local Γ)) ty)) (fun _ => Ast.tRel 0)).

Local Lemma check_recursive_types_sound Γ defs types :
  Forall2 (fun d inferred => positive_inference Γ d.(TemplateBasicAst.dtype) inferred) defs types ->
  check_recursive_types declarations universes unfolds (encoded_context Γ)
    (read_signatures Γ defs) types ↦ Some tt ->
  ∥ { ds : mfixpoint & All_Forall.All2 direct_recursive_signature defs ds ×
        All_Forall.All (on_def_type (lift_typing1 (typing Σ)) Γ) ds } ∥.
Proof.
  intro aligned. induction aligned as [|d inferred ds rest typed aligned IH]; intro checked.
  - apply sq. exists []; split; constructor.
  - cbn [read_signatures map check_recursive_types] in checked.
    destruct (bind_some_observation _ _ _ checked) as [s [sorted continued]].
    destruct (infer_sort_sound _ _ _ _ typed sorted) as [[A [typedA erased]]].
    change ((if ReflectEq.eqb (relevance_of_sort s) d.(TemplateBasicAst.dname).(binder_relevance)
      then check_recursive_types declarations universes unfolds
        (encoded_context Γ) (read_signatures Γ ds) rest else p_ret None) ↦ Some tt) in continued.
    destruct (ReflectEq.eqb (relevance_of_sort s) d.(TemplateBasicAst.dname).(binder_relevance))
      eqn:relevance; [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in continued; discriminate].
    apply ReflectEq.eqb_eq in relevance.
    destruct (IH continued) as [[out [aligned_out types]]].
    apply sq. exists ({| dname := d.(TemplateBasicAst.dname); dtype := A; dsort := s;
      dbody := tRel 0; rarg := d.(TemplateBasicAst.rarg) |} :: out).
    split; constructor; try assumption.
    + apply box. split; [reflexivity|]. split; [symmetry; exact erased|reflexivity].
    + exact (recovered_assumption typedA relevance).
Qed.

Local Lemma check_recursive_bodies_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ Ξ defs signatures bodies
    (wfΞ : wf_local Σ (Γ ,,, Ξ))
    (same : All_Forall.All2 direct_recursive_signature defs signatures)
    (types : All_Forall.All (on_def_type (lift_typing1 (typing Σ)) Γ) signatures)
    (correct : Forall2 (fun d body => positive_inference (Γ ,,, Ξ)
      d.(TemplateBasicAst.dbody) body) defs bodies) :
  check_recursive_bodies declarations universes unfolds
    valid_sort valid_instance (encoded_context (Γ ,,, Ξ)) (length Γ) (length Ξ)
    (read_signatures Γ defs) bodies ↦ Some tt ->
  ∥ { out : mfixpoint &
      (map template_erased_definition out = defs) ×
      (All_Forall.All2 recursive_signature signatures out ×
       (All_Forall.All (on_def_type (lift_typing1 (typing Σ)) Γ) out ×
        All_Forall.All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) out)) } ∥.
Proof.
  revert signatures types same.
  induction correct as [|raw inferred defs bodies source correct IH];
    intros signatures types same checked.
  - destruct signatures; [|inversion same].
    apply sq. exists []. split; [reflexivity|]. split; [constructor|]. split; constructor.
  - inversion same as [|? declared ? rest signature same_rest]; subst.
    inversion types as [|? ? declared_type rest_types]; subst.
    destruct (unbox signature) as [names [erased argument]].
    cbn [read_signatures map check_recursive_bodies] in checked.
    destruct (bind_some_observation _ _ _ checked) as [[] [head_checked tail_checked]].
    pose proof (sorted := recursive_lifted_type wfΣ wfΞ declared_type).
    assert (expected :
      K.weaken (length Γ) (length Ξ)
        (K.read (length (trans_local Γ)) raw.(TemplateBasicAst.dtype)) =
      quoted (Γ ,,, Ξ) (lift0 (length Ξ) declared.(dtype))).
    { rewrite erased, !trans_local_length, K.weaken_read_encoded, trans_lift.
      unfold app_context. now rewrite length_app. }
    change (check declarations universes unfolds valid_sort valid_instance (encoded_context (Γ ,,, Ξ)) inferred
      (K.weaken (length Γ) (length Ξ)
        (K.read (length (trans_local Γ)) raw.(TemplateBasicAst.dtype))) ↦ Some tt) in head_checked.
    rewrite expected in head_checked.
    destruct (check_sound _ _ valid_instance_spec valid_sort_spec _ _ _ _ _ source sorted head_checked) as [[b [typed erased_body]]].
    destruct (IH _ rest_types same_rest tail_checked)
      as [[out [erased_out [out_signatures [out_types out_bodies]]]]].
    apply sq. exists ({| dname := declared.(dname); dtype := declared.(dtype);
      dsort := declared.(dsort); dbody := b; rarg := declared.(rarg) |} :: out).
    split.
    + cbn [map]. rewrite erased_out.
      f_equal. unfold template_erased_definition. destruct raw; cbn in *.
      now rewrite <- names, <- erased, <- argument, erased_body.
    + split; [constructor; [repeat split; reflexivity|exact out_signatures]|].
      split; constructor; try assumption.
      exact (recovered_body sorted (recursive_declaration_relevance declared_type) typed).
Qed.

Local Lemma infer_recursive_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
   
    Γ (wfΓ : wf_local Σ Γ) (is_cofix : bool) raw index types
    (bodies : K.context -> list (partial (option K.term))) :
  Forall2 (fun d inferred => positive_inference Γ d.(TemplateBasicAst.dtype) inferred) raw types ->
  (forall Ξ, wf_local Σ (Γ ,,, Ξ) -> length Ξ = length raw ->
    Forall2 (fun d inferred => positive_inference (Γ ,,, Ξ) d.(TemplateBasicAst.dbody) inferred)
      raw (bodies (encoded_context (Γ ,,, Ξ)))) ->
  positive_inference Γ (if is_cofix then Ast.tCoFix raw index else Ast.tFix raw index)
    (infer_recursive declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ) is_cofix
      (read_signatures Γ raw) raw index types
      (bodies (K.recursive_context (encoded_context Γ) (read_signatures Γ raw)))).
Proof.
  intros typed_signatures typed_bodies result observed.
  unfold infer_recursive in observed.
  destruct (bind_some_observation _ _ _ observed) as [[] [sorted continued]].
  destruct (check_recursive_types_sound _ _ _ typed_signatures sorted) as [[defs [same def_types]]].
  pose proof (wfΞ := recursive_context_certificate wfΣ Γ defs def_types wfΓ).
  assert (rec_context : K.recursive_context (encoded_context Γ) (read_signatures Γ raw) =
    encoded_context (Γ ,,, fix_context defs)).
  { unfold read_signatures, encoded_context.
    rewrite K.recursive_context_read, (direct_recursive_context _ _ same).
    unfold trans_local, app_context. now rewrite map_app. }
  assert (len : length raw = length (fix_context defs)).
  { unfold fix_context. rewrite length_rev, MRList.mapi_length.
    now apply All_Forall.All2_length in same. }
  rewrite rec_context, K.read_context_length, trans_local_length in continued.
  unfold read_signatures at 1 in continued. rewrite length_map, len in continued.
  destruct (bind_some_observation _ _ _ continued) as [[] [checked returned]].
  destruct (check_recursive_bodies_sound _ _ valid_instance_spec valid_sort_spec _ _ _ _ _ wfΞ same def_types
    (typed_bodies _ wfΞ (eq_sym len)) checked) as [[out [erased [out_sig [out_types out_bodies]]]]].
  assert (body_types : All_Forall.All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ) out).
  { now rewrite <- (recursive_signature_context _ _ out_sig). }
  unfold finish_recursive in returned.
  rewrite K.close_read_context in returned.
  destruct (guard is_cofix (trans_local Γ) raw) eqn:accepted;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned; discriminate].
  rewrite <- erased in accepted, returned.
  pose proof (valid := sound_guard is_cofix Γ out wfΓ out_types body_types accepted).
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
  unfold read_signatures in returned. rewrite !nth_error_map in returned.
  destruct (nth_error out index) as [d|] eqn:selected; [|discriminate].
  cbn in returned. injection returned as <-.
  rewrite <- erased. destruct is_cofix; cbn in valid;
    [destruct valid as [guarded wellformed]|destruct valid as [guarded [wellformed [obligations]]]];
    apply sq.
  - exists (tCoFix out index), d.(dtype). split; [eapply type_CoFix; first [eassumption|eauto]|].
    split; reflexivity.
  - exists (tFix out index), d.(dtype). split; [eapply type_Fix; first [eassumption|eauto]|].
    split; reflexivity.
Qed.


Local Lemma opened_recursive_read Γ size depth defs :
  depth + size = length (trans_local Γ) ->
  open_signatures size depth
    (map (TemplateBasicAst.map_def
      (K.map_free (K.name_index size) depth)
      (K.map_free (K.name_index size) (length defs + depth))) defs) =
  map (TemplateBasicAst.map_def
    (fun A => K.syntax (K.read (length (trans_local Γ)) A))
    (fun _ => Ast.tRel 0)) defs.
Proof.
  intros lengths. unfold open_signatures. rewrite map_map.
  apply map_ext. intros [na A b index]; cbn [TemplateBasicAst.map_def].
  change (TemplateBasicAst.mkdef Ast.term na
    (K.syntax (K.open_binders size depth (K.read_at size depth A))) (Ast.tRel 0) index =
    TemplateBasicAst.mkdef Ast.term na (K.syntax (K.read (length (trans_local Γ)) A))
      (Ast.tRel 0) index).
  now rewrite K.open_binders_read, lengths.
Qed.

Local Lemma guard_definitions_read size depth defs :
  guard_definitions size depth
    (map (TemplateBasicAst.map_def
      (K.map_free (K.name_index size) depth)
      (K.map_free (K.name_index size) (length defs + depth))) defs) = defs.
Proof.
  unfold guard_definitions. rewrite length_map, map_map.
  transitivity (map id defs); [|apply map_id].
  apply map_ext. intros [na A b index]; cbn [TemplateBasicAst.map_def id].
  change (TemplateBasicAst.mkdef Ast.term na
    (K.close_at size depth (K.read_at size depth A))
    (K.close_at size (length defs + depth) (K.read_at size (length defs + depth) b)) index =
    TemplateBasicAst.mkdef Ast.term na A b index).
  now rewrite !K.close_read_at.
Qed.


Local Definition case_input_names (input : Ast.branch Ast.term * (K.context -> partial (option K.term))) :=
  (Ast.bcontext (fst input), snd input).

Local Lemma encoded_extension Γ Δ :
  H.extend_telescope (length (trans_local Γ)) (H.read_telescope (length (trans_local Γ)) 0 (trans_local Δ))
    (encoded_context Γ) = encoded_context (Γ ,,, Δ).
Proof.
  unfold encoded_context. rewrite H.extend_telescope_read.
  unfold app_context, trans_local. now rewrite map_app.
Qed.

Local Lemma case_branches_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ ci md ind_body p rawmd rawid cds (k : nat)
    (inputs : list (Ast.branch Ast.term * (K.context -> partial (option K.term))))
    (wfΓ : wf_local Σ Γ)
    (declared : declared_inductive Σ ci.(ci_ind) md ind_body)
    (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md ind_body p.(pindices)
      (case_predicate_context ci.(ci_ind) md ind_body p))
    (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
    (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) (length md.(ind_bodies)) (length md.(ind_params))
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) ind_body = Some rawid)
    (returns : Σ ⨾ Γ ,,, case_predicate_context ci.(ci_ind) md ind_body p ⊢ p.(preturn) : tSort p.(psort))
    (constructors : forall j cd, nth_error cds j = Some cd ->
      declared_constructor Σ (ci.(ci_ind), k + j) md ind_body cd)
    (correct : All (fun i => forall Δ, wf_local Σ (Γ ,,, Δ) ->
      length Δ = length (Ast.bcontext (fst i)) ->
      positive_inference (Γ ,,, Δ) (Ast.bbody (fst i)) (snd i (encoded_context (Γ ,,, Δ)))) inputs) :
  check_case_branches declarations universes unfolds valid_sort valid_instance (encoded_context Γ) ci rawmd rawid
    (Ast.map_predicate_k id (K.map_free (K.name_index (length (trans_local Γ)))) 0 (template_erased_predicate p))
    k (map (trans_constructor_body ci.(ci_ind).(inductive_mind) (length md.(ind_bodies)) (length md.(ind_params))
      (Instance.of_level_instance (abstract_instance md.(ind_universes)))) cds) (map case_input_names inputs) ↦ Some tt ->
  ∥ { brs : list (branch term) &
    (All2i (metadata_branch_condition (Σ := Σ) Γ ci p p.(psort) md ind_body
       (case_motive (case_predicate_context ci.(ci_ind) md ind_body p) p)) k cds brs *
     All2 (fun cd br => wf_branch cd br) cds brs) *
    (map template_erased_branch brs = map fst inputs) } ∥.
Proof.
  induction cds as [|cd cds IH] in k, inputs, constructors, correct |- *;
    destruct inputs as [|[rawbr infer_with_policy] inputs]; cbn [map case_input_names check_case_branches fst snd];
    try solve [intro rejected; apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in rejected; discriminate].
  - intros _. apply sq. exists []. repeat split; constructor.
  - inversion correct as [|input rest head_correct tail_correct]; subst input rest.
    destruct (direct_case_names rawbr.(Ast.bcontext)
      (trans_constructor_body ci.(ci_ind).(inductive_mind) (length md.(ind_bodies)) (length md.(ind_params))
        (abstract_instance md.(ind_universes)) cd).(Ast.Env.cstr_args)) eqn:names;
      [|intro rejected; apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in rejected; discriminate].
    destruct (direct_branch_names_certificate ci.(ci_ind) md cd _ names) as [[cache erased_names] shape].
    pose (br := {| bcontext := MRList.map2 set_binder_name rawbr.(Ast.bcontext) (cstr_branch_context ci.(ci_ind) md cd);
      bbody := tRel 0 |}).
    pose proof (parameters := template_case_parameters wfΣ declared side).
    pose proof side as side0. destruct side0 as [_ predicate_shape instance _ predcache _ _ _ _ _ _ _].
    assert (declared_cd : declared_constructor Σ (ci.(ci_ind), k) md ind_body cd).
    { replace k with (k + 0) by lia. apply constructors. reflexivity. }
    pose proof (wfBranch := recovered_constructor_context_wf wfΣ wfΓ declared_cd instance parameters (br := br) cache).
    pose proof (sorted := direct_branch_type_sorting wfΣ Γ ci md ind_body p k cd br wfΓ declared_cd
      predicate_shape instance predcache parameters returns cache wfBranch).
    pose proof (computed := template_case_branch_application wfΣ declared_cd side block body (br := br) cache).
    change (forget_types br.(bcontext) = rawbr.(Ast.bcontext)) in erased_names.
    change (template_branch_application ci rawmd rawid (template_erased_predicate p)
      (trans_constructor_body ci.(ci_ind).(inductive_mind) (length md.(ind_bodies)) (length md.(ind_params))
        (abstract_instance md.(ind_universes)) cd) k (forget_types br.(bcontext)) =
      Some (trans_local (inst_case_branch_context p br),
        trans (case_branch_type ci.(ci_ind) md ind_body p br
          (case_motive (case_predicate_context ci.(ci_ind) md ind_body p) p) k cd).2)) in computed.
    rewrite erased_names, <- (case_branch_context_eq (p := p) (br := br) cache) in computed.
    rewrite K.read_context_length, H.case_branch_type_read, computed.
    cbn [option_map].
    rewrite encoded_extension, H.read_telescope_length.
    rewrite trans_local_length.
    assert (field_length : length (case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd) = length rawbr.(Ast.bcontext)).
    { rewrite (case_branch_context_length (br := br)) by
        (change (wf_branch_gen cd (forget_types br.(bcontext))); now rewrite erased_names).
      rewrite <- erased_names. unfold forget_types. now rewrite length_map. }
    intros observed.
    destruct (bind_some_observation _ _ _ observed) as [[] [checked tail]].
    assert (typed_body := head_correct _ wfBranch field_length).
    set (Δ := case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd) in *.
    set (B := (case_branch_type ci.(ci_ind) md ind_body p br
          (case_motive (case_predicate_context ci.(ci_ind) md ind_body p) p) k cd).2) in *.
    rewrite trans_local_length in checked.
    change (check declarations universes unfolds valid_sort valid_instance (encoded_context (Γ ,,, Δ)) (infer_with_policy (encoded_context (Γ ,,, Δ)))
      (K.open_binders (length Γ) (length Δ) (K.read_at (length Γ) (length Δ) (trans B))) ↦ Some tt) in checked.
    rewrite K.open_binders_read in checked.
    assert (size_eq : length Δ + length Γ = length (trans_local (Γ ,,, Δ))).
    { rewrite trans_local_length. unfold app_context. apply eq_sym, length_app. }
    rewrite size_eq in checked.
    destruct (check_sound _ _ valid_instance_spec valid_sort_spec _ _ _ _ _ typed_body sorted checked) as [[b [typed erased]]].
    assert (constructors_tail : forall j cd', nth_error cds j = Some cd' ->
      declared_constructor Σ (ci.(ci_ind), S k + j) md ind_body cd').
    { intros j cd' found. replace (S k + j) with (k + S j) by lia. exact (constructors (S j) cd' found). }
    rewrite <- (trans_local_length Γ) in tail.
    destruct (IH (S k) inputs constructors_tail tail_correct tail) as [[brs [[conditions shapes] erased_brs]]].
    apply sq. exists ({| bcontext := br.(bcontext); bbody := b |} :: brs). split; [split|].
    + constructor; [split; [exact cache|split; [exact wfBranch|split; assumption]]|exact conditions].
    + constructor; [change (wf_branch_gen cd (forget_types br.(bcontext))); now rewrite erased_names|exact shapes].
    + change ({| Ast.bcontext := forget_types br.(bcontext); Ast.bbody := trans b |} :: map template_erased_branch brs =
        rawbr :: map fst inputs).
      rewrite erased, erased_names, erased_brs. now destruct rawbr.
Qed.

Local Lemma infer_case_sound valid_instance
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u) valid_sort
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ ci rawp rawc params indices motive scrutinee branches
    (wfΓ : wf_local Σ Γ)
    (params_checked : Forall2 (checked_argument Γ) rawp.(Ast.pparams) params)
    (indices_checked : forall inversion, rawp.(Ast.pinvert) = Some inversion ->
      Forall2 (checked_argument Γ) inversion indices)
    (motive_checked : forall Δ, wf_local Σ (Γ ,,, Δ) ->
      length Δ = length rawp.(Ast.pcontext) ->
      positive_inference (Γ ,,, Δ) rawp.(Ast.preturn) (motive (encoded_context (Γ ,,, Δ))))
    (scrutinee_checked : positive_inference Γ rawc scrutinee)
    (branches_checked : All (fun i => forall Δ, wf_local Σ (Γ ,,, Δ) ->
      length Δ = length (Ast.bcontext (fst i)) ->
      positive_inference (Γ ,,, Δ) (Ast.bbody (fst i)) (snd i (encoded_context (Γ ,,, Δ)))) branches) :
  positive_inference Γ (Ast.tCase ci rawp rawc (map fst branches))
    (infer_case declarations universes unfolds valid_sort valid_instance (encoded_context Γ) ci
      (Ast.map_predicate_k id (K.map_free (K.name_index (length (trans_local Γ)))) 0 rawp)
      (K.syntax (K.read (length (trans_local Γ)) rawc)) params indices motive scrutinee
      (map case_input_names branches)).
Proof.
  intros result observed. unfold infer_case in observed.
  cbn [Ast.map_predicate_k Ast.pinvert Ast.puinst Ast.pparams Ast.pcontext id] in observed.
  destruct (template_inductive declarations ci.(ci_ind)) as [[rmd rid]|] eqn:lookup;
    destruct rawp.(Ast.pinvert) as [inversion|] eqn:inverted;
    try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  cbn [option_map] in observed. unfold id in observed.
  rewrite length_map in observed.
  destruct (andb (andb (valid_instance rmd.(Ast.Env.ind_universes) rawp.(Ast.puinst))
    (Nat.eqb (length rawp.(Ast.pparams)) rmd.(Ast.Env.ind_npars)))
    (direct_case_names rawp.(Ast.pcontext)
      (Ast.Env.vass (mkBindAnn nAnon rid.(Ast.Env.ind_relevance)) (Ast.tSort Sort.type0)
       :: rid.(Ast.Env.ind_indices)))) eqn:prechecked;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  apply andb_true_iff in prechecked as [prechecked names].
  apply andb_true_iff in prechecked as [valid count].
  destruct (direct_inductive_lookup (completed_direct_environment_contract wfΣ declarations translated) _ _ _ lookup)
    as [md [ind_body [[declared block] body]]].
  rewrite (direct_translated_universes _ _ _ block) in valid. apply valid_instance_spec in valid.
  rewrite (template_translated_npars _ _ _ block) in count. apply Nat.eqb_eq in count.
  pose proof (boundary := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared valid).1).
  assert (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (List.rev (ind_telescope md ind_body rawp.(Ast.puinst)))))).
  { now rewrite subst_telescope_empty, List.rev_involutive. }
  destruct (bind_some_observation _ _ _ observed) as [[] [checked_arguments continued]].
  rewrite (template_inductive_telescope_trans _ _ _ _ _ _ block body) in checked_arguments.
  assert (aligned : Forall2 (checked_argument Γ) (rawp.(Ast.pparams) ++ inversion) (params ++ indices)).
  { apply Forall2_app; [exact params_checked|now apply indices_checked]. }
  destruct (check_telescope_sound _ _ valid_instance_spec valid_sort_spec _ _ [] _ _ wfΔ aligned checked_arguments) as [[args [typed_args erased_args]]].
  rewrite subst_telescope_empty in typed_args.
  destruct (direct_case_arguments wfΣ declared typed_args erased_args count)
    as [pars [inds [[[args_split erased_pars] erased_inds] typed_pars]]].
  destruct (direct_predicate_names_certificate ci.(ci_ind) md ind_body rid rawp.(Ast.pcontext) Sort.type0
    _ _ _ _ body names) as [cache erased_names].
  pose (p0 := {| pparams := pars; pindices := inds; psort := Sort.type0; puinst := rawp.(Ast.puinst);
    pcontext := MRList.map2 set_binder_name rawp.(Ast.pcontext) (ind_predicate_context ci.(ci_ind) md ind_body);
    preturn := tRel 0 |}).
  pose proof (wfPred := recovered_cached_predicate_context_wf wfΣ
    (direct_predicate_context_wf wfΣ Γ ci.(ci_ind) md ind_body rawp.(Ast.puinst) pars wfΓ declared valid typed_pars) cache).
  change (wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md ind_body p0)) in wfPred.
  pose proof (computed_context := direct_predicate_context_trans declared (p := p0) valid cache typed_pars block body).
  assert (same_context : template_predicate_context ci rmd rid rawp =
    template_predicate_context ci rmd rid (template_erased_predicate p0)).
  { unfold template_predicate_context. cbn [p0 template_erased_predicate Ast.pparams Ast.puinst Ast.pcontext pparams puinst pcontext].
    unfold forget_types in erased_names. now rewrite erased_pars, erased_names. }
  assert (pred_len : length (case_predicate_context ci.(ci_ind) md ind_body p0) = length rawp.(Ast.pcontext)).
  { apply (f_equal (@length _)) in erased_names.
    unfold forget_types in erased_names. rewrite length_map in erased_names.
    rewrite (case_predicate_context_eq (p := p0) cache).
    now rewrite inst_case_predicate_context_length. }
  rewrite K.read_context_length, H.case_predicate_read, same_context, computed_context in continued.
  cbn [option_map] in continued. rewrite encoded_extension in continued.
  destruct (bind_some_observation _ _ _ continued) as [s [sorted_motive continued']].
  destruct (infer_sort_sound _ _ _ _ (motive_checked _ wfPred pred_len) sorted_motive)
    as [[P [typed_motive erased_motive]]].
  pose (p := {| pparams := pars; pindices := inds; psort := s; puinst := rawp.(Ast.puinst);
    pcontext := p0.(pcontext); preturn := P |}).
  assert (erased_p : template_erased_predicate p = rawp).
  { unfold template_erased_predicate. cbn [p p0 pparams pindices psort puinst pcontext preturn].
    change (forget_types p0.(pcontext) = rawp.(Ast.pcontext)) in erased_names.
    change ({| Ast.puinst := rawp.(Ast.puinst); Ast.pparams := map trans pars;
      Ast.pcontext := forget_types p0.(pcontext); Ast.preturn := trans P; Ast.pinvert := Some (map trans inds) |} = rawp).
    rewrite erased_pars, erased_names, erased_motive, erased_inds, <- inverted. now destruct rawp. }
  assert (shape_agrees : direct_case_shape ci rmd rid
    (Ast.map_predicate_k id (K.map_free (K.name_index (length (trans_local Γ)))) 0 rawp) s =
    direct_case_shape ci rmd rid rawp s).
  { unfold direct_case_shape. cbn [Ast.map_predicate_k Ast.pparams Ast.pcontext]. now rewrite length_map. }
  cbn [Ast.map_predicate_k Ast.pparams Ast.pinvert Ast.puinst Ast.pcontext] in shape_agrees.
  unfold id in shape_agrees.
  rewrite shape_agrees in continued'.
  destruct (direct_case_shape ci rmd rid rawp s) eqn:shape;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in continued'; discriminate].
  assert (annotations : case_annotation_constraints (Σ := Σ) ci p s md ind_body inds).
  { eapply direct_case_shape_sound; [exact block|exact body|exact valid|exact cache|]. now rewrite erased_p. }
  assert (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s md ind_body inds
    (case_predicate_context ci.(ci_ind) md ind_body p)).
  { destruct annotations. constructor; try assumption. cbn [p pparams]. now rewrite <- args_split. }
  assert (sorted_head : typing Σ Γ (tInd ci.(ci_ind) rawp.(Ast.puinst) (pars ++ inds))
    (tSort (subst_instance_sort rawp.(Ast.puinst) ind_body.(ind_sort)))).
  { eapply type_Ind; try first [eassumption|now apply wf_local_c_of_wf_local].
    now rewrite <- args_split. }
  destruct (bind_some_observation _ _ _ continued') as [[] [checked_scrutinee continued'']].
  assert (scrutinee_type : K.encode (Ast.mkApps (Ast.tInd ci.(ci_ind) rawp.(Ast.puinst))
    (map (K.map_free (K.name_index (length (trans_local Γ))) 0) rawp.(Ast.pparams) ++
     map (K.map_free (K.name_index (length (trans_local Γ))) 0) inversion)) =
    quoted Γ (tInd ci.(ci_ind) rawp.(Ast.puinst) (pars ++ inds))).
  { unfold K.read, K.read_at, K.map_free_shared, syntax_equal.
    cbn [trans]. rewrite H.map_free_mkApps, !map_app, erased_pars, erased_inds. reflexivity. }
  rewrite scrutinee_type in checked_scrutinee.
  destruct (check_sound _ _ valid_instance_spec valid_sort_spec _ _ _ _ _ scrutinee_checked sorted_head checked_scrutinee)
    as [[c [typed_scrutinee erased_c]]].
  assert (constructors : forall j cd, nth_error ind_body.(ind_ctors) j = Some cd ->
    declared_constructor Σ (ci.(ci_ind), 0 + j) md ind_body cd).
  { intros j cd found. split; assumption. }
  destruct (bind_some_observation _ _ _ continued'') as [[] [checked_branches returned]].
  rewrite <- erased_p, (template_translated_inductive_constructors _ _ _ _ _ _ body) in checked_branches.
  destruct (case_branches_sound _ _ valid_instance_spec valid_sort_spec _ _ _ _ _ _ _ _ _ _ wfΓ declared side block body typed_motive
    constructors branches_checked checked_branches) as [[brs [[typed_branches shapes] erased_branches]]].
  pose proof (result_type := template_case_motive_application wfΣ declared (p := p) (indices := inds)
    typed_scrutinee side block body).
  rewrite erased_p, erased_inds, erased_c in result_type.
  assert (encoded_result := H.case_motive_application_read (length (trans_local Γ)) ci rmd rid rawp inversion rawc).
  cbn [Ast.map_predicate_k] in encoded_result. unfold id in encoded_result.
  unfold K.read, K.read_at, K.map_free_shared, syntax_equal in returned. cbn [K.syntax] in returned.
  rewrite encoded_result, result_type in returned.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. cbn [option_map] in returned.
  injection returned as <-.
  apply sq. exists (tCase ci p c brs), (case_type (case_predicate_context ci.(ci_ind) md ind_body p) p inds c).
  split.
  - eapply type_Case;
      try first [eassumption|now apply wf_local_c_of_wf_local|now apply case_side_conditions_c_of].
    + apply case_branch_typing_c_of. constructor; [|exact typed_branches].
      unfold wf_branches, wf_branches_gen.
      exact (All2_Forall2 shapes (fun _ _ shape => shape)).
    + exact (case_type_sorting (wfΣ := wfΣ) (p := p) declared typed_motive side typed_scrutinee).
  - split; [|reflexivity].
    change (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs) =
      Ast.tCase ci rawp rawc (map fst branches)).
    now rewrite erased_p, erased_c, erased_branches.
Qed.
Local Lemma open_case_predicate_read size depth (p : Ast.predicate Ast.term) :
  open_case_predicate size depth (Ast.map_predicate_k id (K.map_free (K.name_index size)) depth p) =
  Ast.map_predicate_k id (K.map_free (K.name_index (depth + size))) 0 p.
Proof.
  destruct p as [u params names ret inv].
  unfold open_case_predicate, Ast.map_predicate_k, Ast.map_predicate.
  cbn [Ast.puinst Ast.pparams Ast.pcontext Ast.preturn Ast.pinvert id].
  assert (arguments : forall t, K.syntax (K.open_binders size depth
      (K.encode (K.map_free (K.name_index size) depth t))) =
      K.map_free (K.name_index (depth + size)) 0 t).
  { intro. exact (f_equal K.syntax (K.open_binders_read size depth t)). }
  assert (motive : K.syntax (K.open_binders_at size depth (length names)
      (K.encode (K.map_free (K.name_index size) (length names + depth) ret))) =
      K.map_free (K.name_index (depth + size)) (length names + 0) ret).
  { rewrite Nat.add_0_r, (Nat.add_comm (length names) depth).
    exact (f_equal K.syntax (K.open_binders_at_read size depth (length names) ret)). }
  rewrite motive, map_map.
  assert (mapped : forall xs,
    map (fun t => K.syntax (K.open_binders size depth
      (K.encode (K.map_free (K.name_index size) depth t)))) xs =
    map (K.map_free (K.name_index (depth + size)) 0) xs).
  { intro. now apply map_ext. }
  rewrite mapped. destruct inv; cbn [option_map]; [rewrite map_map, mapped|]; reflexivity.
Qed.

Local Lemma infer_string_sound valid_instance
    (valid_instance_spec : forall u i,
       valid_instance u i = true <-> consistent_instance_ext Σ u i) valid_sort
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ names payload expansion inferred :
  wf_local Σ Γ ->
  positive_inference Γ expansion inferred ->
  positive_inference Γ (Ast.tStr names payload expansion)
    (infer_string declarations universes unfolds valid_sort valid_instance (encoded_context Γ)
      names payload (K.read (length (trans_local Γ)) expansion) inferred).
Proof.
  intros wfΓ inference result observed.
  unfold infer_string in observed.
  rewrite K.read_context_length, K.close_read in observed.
  destruct (TemplateSyntaxEquality.eqb_template_term_spec expansion
      (Ast.string_expansion names payload)) as [shape|];
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct (closedu_string 0 names) eqn:closed;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct (forallb (string_inductive_known declarations) (string_names_inductives names))
    eqn:known; [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  cbn [andb] in observed.
  destruct (bind_some_observation _ _ _ observed) as [s [sorted continu]].
  assert (signature : positive_inference Γ (Ast.tInd names.(sn_string) [])
    (infer_inductive declarations universes unfolds valid_sort valid_instance (encoded_context Γ) names.(sn_string) [] [])).
  { exact (infer_inductive_sound valid_instance valid_instance_spec valid_sort valid_sort_spec Γ names.(sn_string)
      [] [] [] wfΓ (@Forall2_nil _ _ _)). }
  destruct (infer_sort_sound _ _ _ _ signature sorted) as [[S [typedS erasedS]]].
  assert (spine : AstUtils.decompose_app (trans S) = (Ast.tInd names.(sn_string) [], []))
    by (rewrite erasedS; reflexivity).
  destruct (TemplateConversionSimulation.template_trans_inductive_inv wfΣ hInj hNorm typedS spine)
    as [args [core erased_args]].
  destruct args; [|discriminate].
  destruct (TemplateConversionSimulation.source_surface_core_typing_sort wfΣ hInj hNorm typedS)
    as [r sorted_core].
  rewrite core in sorted_core.
  destruct (bind_some_observation _ _ _ continu) as [[] [checked returned]].
  change (check declarations universes unfolds valid_sort valid_instance (encoded_context Γ) inferred
    (quoted Γ (PCUICEraseAnnotations.string_type names)) ↦ Some tt) in checked.
  destruct (check_sound _ _ valid_instance_spec valid_sort_spec _ _ _ _ _ inference sorted_core checked) as [[t [typed erased]]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  apply sq. exists (tStr names payload t), (PCUICEraseAnnotations.string_type names).
  split.
  - apply type_Str; [exact typed| |].
    + unfold string_registered. rewrite closed. cbn [andb].
      apply forallb_forall. intros ind member.
      pose proof (proj1 (forallb_forall _ _) known ind member) as found.
      unfold string_inductive_known in found.
      destruct (template_inductive declarations ind) as [[md id]|] eqn:lookup; [|discriminate].
      destruct (direct_inductive_lookup (completed_direct_environment_contract wfΣ declarations translated)
        _ _ _ lookup) as [M [I [[declared _] _]]].
      apply (declared_inductive_to_gen (wfΣ := wfΣ)) in declared.
      destruct declared as [hl hn]. unfold declared_minductive_gen in hl.
      unfold registered_inductive.
      change (lookup_env Σ.1 (inductive_mind ind) = Some (InductiveDecl M)) in hl.
      now rewrite hl, hn.
    + apply trans_string_shape_inv. now rewrite erased.
  - split; [cbn [trans]; now rewrite erased|reflexivity].
Qed.

Theorem infer_at_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s) :
  forall raw Γ size depth,
  depth + size = length (trans_local Γ) ->
  wf_local Σ Γ ->
  positive_inference Γ raw (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
    (K.syntax (K.read_at size depth raw)) (encoded_context Γ)).
Proof.
  fix IH 1. intros raw Γ size depth lengths wfΓ.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na b A t|f args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default A|ind n|names payload expansion];
    try solve [apply infer_at_relative_sound; assumption];
    cbn [K.read_at K.syntax K.map_free_shared syntax_equal K.map_free K.map_free_step infer_at];
    try solve [intros result returned;
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned; discriminate].
  - intros result returned. destruct (valid_sort s) eqn:valid;
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned; [|discriminate].
    injection returned as <-.
    apply sq. exists (tSort s), (tSort (Sort.super s)).
    split; [apply type_Sort; [exact wfΓ|now apply valid_sort_spec]|].
    split; reflexivity.
  - apply infer_product_sound.
    + now apply IH.
    + intros sa X sb sorted erasure relevance body.
      change (infer_sort declarations universes unfolds
        (extend (encoded_context Γ) na None (K.open_binders size depth (K.read_at size depth A)))
        (infer_at declarations universes unfolds valid_sort valid_instance guard size (S depth)
          (K.syntax (K.read_at size (S depth) B))
          (extend (encoded_context Γ) na None (K.open_binders size depth (K.read_at size depth A))))
        ↦ Some sb) in body.
      rewrite <- erasure, opened_assumption with (s := sa) in body by exact lengths.
      eapply infer_sort_sound; [|exact body].
      apply IH.
      * now cbn [Nat.add trans_local map length]; rewrite lengths.
      * apply All_local_env_snoc; [exact wfΓ|].
        exact (tt, (sa; (sorted, box (conj eq_refl relevance)))).
  - change (positive_inference Γ (Ast.tLambda na A b)
      (infer_lambda declarations universes unfolds (encoded_context Γ) na
        (K.open_binders size depth (K.read_at size depth A))
        (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth A)) (encoded_context Γ))
        (fun _ => infer_at declarations universes unfolds valid_sort valid_instance guard size (S depth)
          (K.syntax (K.read_at size (S depth) b))
          (extend (encoded_context Γ) na None (K.open_binders size depth (K.read_at size depth A)))))).
    rewrite (K.open_binders_read size depth A), lengths.
    apply infer_lambda_sound; [now apply IH|].
    intros sa X sorted erasure relevance.
    rewrite <- erasure.
    change (positive_inference (vass na sa X :: Γ) b
      (infer_at declarations universes unfolds valid_sort valid_instance guard size (S depth)
        (K.syntax (K.read_at size (S depth) b)) (encoded_context (vass na sa X :: Γ)))).
    apply IH.
    + now cbn [Nat.add trans_local map length]; rewrite lengths.
    + apply All_local_env_snoc; [exact wfΓ|].
      exact (tt, (sa; (sorted, box (conj eq_refl relevance)))).
  - change (positive_inference Γ (Ast.tLetIn na b A t)
      (infer_let declarations universes unfolds valid_sort valid_instance (encoded_context Γ) na
        (K.open_binders size depth (K.read_at size depth A))
        (K.open_binders size depth (K.read_at size depth b))
        (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth A)) (encoded_context Γ))
        (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth b)) (encoded_context Γ))
        (fun _ => infer_at declarations universes unfolds valid_sort valid_instance guard size (S depth)
          (K.syntax (K.read_at size (S depth) t))
          (extend (encoded_context Γ) na
            (Some (K.open_binders size depth (K.read_at size depth b)))
            (K.open_binders size depth (K.read_at size depth A)))))).
    rewrite (K.open_binders_read size depth A), (K.open_binders_read size depth b), lengths.
    apply (infer_let_sound _ _ valid_instance_spec valid_sort_spec); [now apply IH|now apply IH|].
    intros sa X v sorted erasure typed erased relevance.
    rewrite <- erasure, <- erased.
    change (positive_inference (vdef na sa v X :: Γ) t
      (infer_at declarations universes unfolds valid_sort valid_instance guard size (S depth)
        (K.syntax (K.read_at size (S depth) t)) (encoded_context (vdef na sa v X :: Γ)))).
    apply IH.
    + now cbn [Nat.add trans_local map length]; rewrite lengths.
    + apply All_local_env_snoc; [exact wfΓ|].
      exact (typed, (sa; (sorted, box (conj eq_refl relevance)))).
  - destruct args as [|arg args].
    + intros result returned. apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
      discriminate.
    + cbn [map]. rewrite map_map.
      change (positive_inference Γ (Ast.tApp f (arg :: args))
        (infer_spine declarations universes unfolds valid_sort valid_instance (encoded_context Γ)
          (K.syntax (K.read_at size depth f))
          (map (fun a => (K.open_binders size depth (K.read_at size depth a),
            infer_at declarations universes unfolds valid_sort valid_instance guard size depth
              (K.syntax (K.read_at size depth a)) (encoded_context Γ))) (arg :: args))
          (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
            (K.syntax (K.read_at size depth f)) (encoded_context Γ)))).
      assert (dispatch : forall inputs inferred,
        infer_spine declarations universes unfolds valid_sort valid_instance (encoded_context Γ)
          (K.syntax (K.read_at size depth f)) inputs inferred =
        infer_spine declarations universes unfolds valid_sort valid_instance (encoded_context Γ)
          (K.syntax (K.read (length (trans_local Γ)) f)) inputs inferred).
      { intros inputs inferred. destruct f; reflexivity. }
      rewrite dispatch. eapply infer_spine_sound; [exact valid_instance_spec|exact valid_sort_spec|exact wfΓ|now apply IH|].
      induction (arg :: args) as [|a rest recursion]; cbn [map].
      * constructor.
      * constructor; [|exact recursion].
        split; [now rewrite K.open_binders_read, lengths|now apply IH].
  - now apply infer_constant_sound.
  - apply (infer_inductive_sound _ valid_instance_spec _ valid_sort_spec Γ ind u [] [] wfΓ). constructor.
  - apply (infer_constructor_sound _ valid_instance_spec _ valid_sort_spec Γ ind n u [] [] wfΓ). constructor.
  - rewrite open_case_predicate_read.
    cbn [Ast.map_predicate_k Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn].
    rewrite !map_map.
    cbn [Ast.map_branch Ast.bcontext Ast.bbody].
    lazymatch goal with
    | |- context [match option_map (map ?encode_arg) ?inversion with
                  | Some args => map ?callback args | None => [] end] =>
      replace (match option_map (map encode_arg) inversion with
               | Some args => map callback args | None => [] end)
        with (match inversion with
              | Some args => map (fun a => callback (encode_arg a)) args | None => [] end)
        by (destruct inversion; cbn [option_map]; [now rewrite map_map|reflexivity])
    end.
    change (positive_inference Γ (Ast.tCase ci p c branches)
      (infer_case declarations universes unfolds valid_sort valid_instance (encoded_context Γ) ci
        (Ast.map_predicate_k id (K.map_free (K.name_index (depth + size))) 0 p)
        (K.syntax (K.open_binders size depth (K.read_at size depth c)))
        (map (fun a => (K.open_binders size depth (K.read_at size depth a),
          infer_at declarations universes unfolds valid_sort valid_instance guard size depth
            (K.syntax (K.read_at size depth a)) (encoded_context Γ))) p.(Ast.pparams))
        (match p.(Ast.pinvert) with
        | Some terms => map (fun a => (K.open_binders size depth (K.read_at size depth a),
            infer_at declarations universes unfolds valid_sort valid_instance guard size depth
              (K.syntax (K.read_at size depth a)) (encoded_context Γ))) terms
        | None => []
        end)
        (fun inner => infer_at declarations universes unfolds valid_sort valid_instance guard size
          (length p.(Ast.pcontext) + depth)
          (K.syntax (K.read_at size (length p.(Ast.pcontext) + depth) p.(Ast.preturn))) inner)
        (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth c)) (encoded_context Γ))
        (map (fun br =>
          (br.(Ast.bcontext), fun inner => infer_at declarations universes unfolds valid_sort valid_instance guard size
            (length br.(Ast.bcontext) + depth)
            (K.syntax (K.read_at size (length br.(Ast.bcontext) + depth) br.(Ast.bbody))) inner)) branches))).
    rewrite K.open_binders_read, lengths.
    lazymatch goal with
    | |- positive_inference _ _ (infer_case _ _ _ _ _ _ _ _ _ _ _ _ _ (map ?callback branches)) =>
      let raw_callback := (eval cbv beta iota zeta delta [snd] in
        (fun br : Ast.branch Ast.term => (br, snd (callback br)))) in
      replace (map callback branches) with (map case_input_names (map raw_callback branches))
        by (rewrite map_map; reflexivity);
      replace branches with (map fst (map raw_callback branches)) at 1
        by (rewrite map_map; first [apply List.map_id | symmetry; apply List.map_id])
    end.
    eapply infer_case_sound; [exact valid_instance_spec|exact valid_sort_spec|exact wfΓ| | | |now apply IH|].
    + destruct p as [instance params names motive inversion].
      induction params as [|a rest IHrest]; cbn [Ast.pparams map]; constructor.
      * split; [now rewrite K.open_binders_read, lengths|now apply IH].
      * exact IHrest.
    + destruct p as [instance params names motive [indices|]]; cbn [Ast.pinvert];
        intros inversion selected; [injection selected as <-|discriminate].
      induction indices as [|a rest IHrest]; cbn [map]; constructor.
      * split; [now rewrite K.open_binders_read, lengths|now apply IH].
      * exact IHrest.
    + destruct p as [instance params names motive inversion].
      intros Δ wfΔ length_context. apply IH; [|exact wfΔ].
      rewrite trans_local_length. unfold app_context. rewrite length_app, length_context.
      rewrite trans_local_length in lengths. cbn [fst]. lia.
    + induction branches as [|[names body] rest IHrest]; cbn [map]; constructor; [|exact IHrest].
      intros Δ wfΔ length_context. apply IH; [|exact wfΔ].
      rewrite trans_local_length. unfold app_context. rewrite length_app, length_context.
      rewrite trans_local_length in lengths. cbn [fst]. lia.
  - change (positive_inference Γ (Ast.tProj p c)
      (infer_projection declarations universes unfolds (encoded_context Γ) p
        (K.open_binders size depth (K.read_at size depth c))
        (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth c)) (encoded_context Γ)))).
    rewrite K.open_binders_read, lengths.
    apply infer_projection_sound. now apply IH.
  - cbn [K.map_free K.map_free_step] in *.
    rewrite (opened_recursive_read Γ size depth defs lengths), guard_definitions_read, !map_map, length_map.
    change (positive_inference Γ (if false then Ast.tCoFix defs n else Ast.tFix defs n)
      (infer_recursive declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ) false
        (read_signatures Γ defs) defs n
        (map (fun d => infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth d.(TemplateBasicAst.dtype))) (encoded_context Γ)) defs)
        ((fun locals => map (fun d =>
          infer_at declarations universes unfolds valid_sort valid_instance guard size (length defs + depth)
            (K.syntax (K.read_at size (length defs + depth) d.(TemplateBasicAst.dbody))) locals)
          defs) (K.recursive_context (encoded_context Γ) (read_signatures Γ defs))))).
    apply (infer_recursive_sound _ _ valid_instance_spec valid_sort_spec Γ wfΓ false).
    + induction defs as [|d rest IHrest]; cbn [map]; constructor; [now apply IH|exact IHrest].
    + intros Ξ wfΞ align.
      remember (length defs) as block_size in *.
      assert (inner_lengths : block_size + depth + size = length (trans_local (Γ ,,, Ξ))).
      { rewrite !trans_local_length in lengths |- *.
         unfold app_context. rewrite length_app. lia. }
      clear align Heqblock_size.
      induction defs as [|d rest IHrest]; cbn [map]; constructor.
      * apply IH; [exact inner_lengths|exact wfΞ].
      * exact IHrest.
  - cbn [K.map_free K.map_free_step] in *.
    rewrite (opened_recursive_read Γ size depth defs lengths), guard_definitions_read, !map_map, length_map.
    change (positive_inference Γ (if true then Ast.tCoFix defs n else Ast.tFix defs n)
      (infer_recursive declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ) true
        (read_signatures Γ defs) defs n
        (map (fun d => infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth d.(TemplateBasicAst.dtype))) (encoded_context Γ)) defs)
        ((fun locals => map (fun d =>
          infer_at declarations universes unfolds valid_sort valid_instance guard size (length defs + depth)
            (K.syntax (K.read_at size (length defs + depth) d.(TemplateBasicAst.dbody))) locals)
          defs) (K.recursive_context (encoded_context Γ) (read_signatures Γ defs))))).
    apply (infer_recursive_sound _ _ valid_instance_spec valid_sort_spec Γ wfΓ true).
    + induction defs as [|d rest IHrest]; cbn [map]; constructor; [now apply IH|exact IHrest].
    + intros Ξ wfΞ align.
      remember (length defs) as block_size in *.
      assert (inner_lengths : block_size + depth + size = length (trans_local (Γ ,,, Ξ))).
      { rewrite !trans_local_length in lengths |- *.
         unfold app_context. rewrite length_app. lia. }
      clear align Heqblock_size.
      induction defs as [|d rest IHrest]; cbn [map]; constructor.
      * apply IH; [exact inner_lengths|exact wfΞ].
      * exact IHrest.
  - exact (infer_scalar_sound Γ wfΓ (prim_int w) I).
  - exact (infer_scalar_sound Γ wfΓ (prim_float x) I).
  - exact (infer_scalar_sound Γ wfΓ (prim_string str) I).
  - cbn [K.map_free K.map_free_step] in *.
    rewrite map_map.
    change (positive_inference Γ (Ast.tArray u values default A)
      (infer_array declarations universes unfolds valid_sort valid_instance (encoded_context Γ) u
        (K.open_binders size depth (K.read_at size depth A))
        (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth A)) (encoded_context Γ))
        (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth default)) (encoded_context Γ))
        (map (fun value => infer_at declarations universes unfolds valid_sort valid_instance guard
          size depth (K.syntax (K.read_at size depth value)) (encoded_context Γ)) values))).
    rewrite K.open_binders_read, lengths.
    apply infer_array_sound; try assumption; try now apply IH.
    induction values as [|value rest rest_IH]; constructor; [now apply IH|exact rest_IH].
  - now apply infer_nat_sound.
  - change (positive_inference Γ (Ast.tStr names payload expansion)
      (infer_string declarations universes unfolds valid_sort valid_instance (encoded_context Γ)
        names payload (K.open_binders size depth (K.read_at size depth expansion))
        (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth expansion)) (encoded_context Γ)))).
    rewrite K.open_binders_read, lengths.
    apply infer_string_sound; [exact valid_instance_spec|exact valid_sort_spec|exact wfΓ|now apply IH].
Qed.

Theorem infer_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s) Γ raw :
  wf_local Σ Γ ->
  positive_inference Γ raw
    (infer_with_policy declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ)
      (K.read (length (trans_local Γ)) raw)).
Proof.
  rewrite infer_with_policy_exact. rewrite K.read_context_length.
  now apply infer_at_sound.
Qed.

Corollary sort_term_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s) Γ raw s :
  wf_local Σ Γ ->
  sort_term_with_policy declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ)
    (K.read (length (trans_local Γ)) raw) ↦ Some s ->
  ∥ { t : term & (Σ ⨾ Γ ⊢ t : tSort s) × (trans t = raw) } ∥.
Proof.
  intros wfΓ observed.
  eapply infer_sort_sound; [|exact observed].
  now apply infer_sound.
Qed.

Corollary check_term_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s) Γ raw A s :
  Σ ⨾ Γ ⊢ A : tSort s ->
  check_term_with_policy declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ)
    (K.read (length (trans_local Γ)) raw) (quoted Γ A) ↦ Some tt ->
  ∥ { t : term & (Σ ⨾ Γ ⊢ t : A) × (trans t = raw) } ∥.
Proof.
  intros sorted observed.
  eapply (check_sound _ _ valid_instance_spec valid_sort_spec); [|exact sorted|exact observed].
  apply infer_sound; [exact valid_instance_spec|exact valid_sort_spec|now eapply typing_wf_local].
Qed.

Local Lemma check_declaration_from_inference_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ relevance rawA rawb inferred inferred_body s :
  positive_inference Γ rawA inferred ->
  (match rawb, inferred_body with
  | Some raw, Some body => positive_inference Γ raw body
  | None, None => True
  | _, _ => False
  end) ->
  check_declaration_from_inference declarations universes unfolds valid_sort valid_instance (encoded_context Γ)
    relevance (K.read (length (trans_local Γ)) rawA) inferred inferred_body ↦ Some s ->
  ∥ { A : term & { b : option term &
      (Σ ⨾ Γ ⊢ A : tSort s) ×
      (match b with Some t => Σ ⨾ Γ ⊢ t : A | None => True end) ×
      (relevance_of_sort s = relevance) ×
      (trans A = rawA) × (option_map trans b = rawb) } } ∥.
Proof.
  intros type_sound body_sound observed.
  unfold check_declaration_from_inference in observed.
  destruct (bind_some_observation _ _ _ observed) as [sa [sorted next]].
  destruct (infer_sort_sound _ _ _ _ type_sound sorted) as [[A [typedA erasedA]]].
  destruct (ReflectEq.eqb (relevance_of_sort sa) relevance) eqn:relevant.
  2: { apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in next. discriminate. }
  apply ReflectEq.eqb_eq in relevant.
  destruct rawb as [rawb|], inferred_body as [body|]; try contradiction.
  - destruct (bind_some_observation _ _ _ next) as [[] [checked returned]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
    injection returned as <-.
    rewrite <- erasedA in checked.
    destruct (check_sound _ _ valid_instance_spec valid_sort_spec _ _ _ _ _ body_sound typedA checked) as [[b [typedb erasedb]]].
    apply sq. exists A, (Some b). repeat split; try assumption.
    cbn [option_map]. now rewrite erasedb.
  - apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in next.
    injection next as <-.
    apply sq. exists A, None. repeat split; assumption.
Qed.

Corollary check_declaration_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ relevance rawA rawb s :
  wf_local Σ Γ ->
  check_declaration_with_policy declarations universes unfolds valid_sort valid_instance guard
    (encoded_context Γ) relevance (K.read (length (trans_local Γ)) rawA)
    (option_map (K.read (length (trans_local Γ))) rawb) ↦ Some s ->
  ∥ { A : term & { b : option term &
      (Σ ⨾ Γ ⊢ A : tSort s) ×
      (match b with Some t => Σ ⨾ Γ ⊢ t : A | None => True end) ×
      (relevance_of_sort s = relevance) ×
      (trans A = rawA) × (option_map trans b = rawb) } } ∥.
Proof.
  intros wfΓ observed.
  unfold check_declaration_with_policy in observed.
  destruct rawb as [raw|]; cbn [option_map] in observed.
  - eapply (check_declaration_from_inference_sound _ _ valid_instance_spec valid_sort_spec); [| |exact observed]; now apply infer_sound.
  - eapply (check_declaration_from_inference_sound _ _ valid_instance_spec valid_sort_spec); [| |exact observed].
    + now apply infer_sound.
    + exact I.
Qed.

Local Lemma infer_casts_sound valid_sort valid_instance
    (valid_instance_spec : forall u i,
       valid_instance u i = true <-> consistent_instance_ext Σ u i)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s) :
  let view := direct_cast_view declarations valid_instance in
  forall raw Γ, wf_local Σ Γ ->
  positive_inference Γ (view raw)
    (infer_casts declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ) raw).
Proof.
  cbv zeta. fix IH 1. intros raw Γ wfΓ.
  destruct raw as [i|id|key subs|s|subject kind target|na A B|na A b|na b A t|f args
    |c u|ind u|ind n u|ci pred receiver branches|p receiver|defs n|defs n|w|x|str|u values default A|ind n|names payload expansion];
    cbn [infer_casts];
    try solve [
      destruct (TemplateContract.cast_free _) eqn:cast_free;
      [rewrite K.read_context_length; now apply infer_sound|];
      intros result declined;
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in declined; discriminate].
  - cbn [direct_cast_view].
    intros result observed.
    destruct (bind_some_observation _ _ _ observed) as [s [sorted next]].
    destruct (infer_sort_sound _ _ _ _ (IH target Γ wfΓ) sorted) as [[A [typedA erasedA]]].
    destruct (bind_some_observation _ _ _ next) as [[] [checked returned]].
    rewrite K.read_context_length, <- erasedA in checked, returned.
    destruct (check_sound _ _ valid_instance_spec valid_sort_spec _ _ _ _ _ (IH subject Γ wfΓ) typedA checked) as [[t [typed erased]]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
    injection returned as <-.
    apply sq. exists t, A. repeat split; assumption.
  - cbn [direct_cast_view].
    apply infer_product_sound; [now apply IH|].
    intros sa X sb sorted erasure relevance body.
    rewrite K.read_context_length, <- erasure in body.
    change (infer_sort declarations universes unfolds (encoded_context (vass na sa X :: Γ))
      (infer_casts declarations universes unfolds valid_sort valid_instance guard
        (encoded_context (vass na sa X :: Γ)) B) ↦ Some sb) in body.
    eapply infer_sort_sound; [|exact body].
    apply IH, All_local_env_snoc; [exact wfΓ|].
    exact (tt, (sa; (sorted, box (conj eq_refl relevance)))).
  - cbn [direct_cast_view].
    rewrite K.read_context_length.
    apply infer_lambda_sound; [now apply IH|].
    intros sa X sorted erasure relevance.
    rewrite <- erasure.
    change (positive_inference (vass na sa X :: Γ) (direct_cast_view declarations valid_instance b)
      (infer_casts declarations universes unfolds valid_sort valid_instance guard
        (encoded_context (vass na sa X :: Γ)) b)).
    apply IH, All_local_env_snoc; [exact wfΓ|].
    exact (tt, (sa; (sorted, box (conj eq_refl relevance)))).
  - cbn [direct_cast_view].
    rewrite K.read_context_length.
    apply (infer_let_sound _ _ valid_instance_spec valid_sort_spec); [now apply IH|now apply IH|].
    intros sa X v sorted erasure typed erased relevance.
    rewrite <- erasure, <- erased.
    change (positive_inference (vdef na sa v X :: Γ) (direct_cast_view declarations valid_instance t)
      (infer_casts declarations universes unfolds valid_sort valid_instance guard
        (encoded_context (vdef na sa v X :: Γ)) t)).
    apply IH, All_local_env_snoc; [exact wfΓ|].
    exact (typed, (sa; (sorted, box (conj eq_refl relevance)))).
  - cbn [direct_cast_view].
    destruct args as [|arg args].
    { intros result declined.
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in declined; discriminate. }
    destruct (Ast.isApp f) eqn:head_shape.
    { intros result declined.
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in declined; discriminate. }
    cbn beta iota zeta. rewrite K.read_context_length.
    assert (inputs : Forall2 (checked_argument Γ)
      (map (direct_cast_view declarations valid_instance) (arg :: args))
      (map (fun a => (K.read (length (trans_local Γ)) (direct_cast_view declarations valid_instance a),
        infer_casts declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ) a))
        (arg :: args))).
    { induction (arg :: args) as [|a rest IHrest]; cbn [map]; constructor; [|exact IHrest].
      split; [reflexivity|now apply IH]. }
    destruct (direct_saturated declarations f (length (arg :: args))) eqn:saturated.
    + destruct (map (direct_cast_view declarations valid_instance) (arg :: args))
        as [|raw_arg raw_args] eqn:adapted; [discriminate|].
      assert (shape : Ast.mkApps f (raw_arg :: raw_args) = Ast.tApp f (raw_arg :: raw_args)).
      { destruct f; try discriminate head_shape; reflexivity. }
      rewrite shape.
      eapply infer_spine_sound; [exact valid_instance_spec|exact valid_sort_spec|exact wfΓ| |exact inputs].
      intros result declined.
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in declined; discriminate.
    + apply (apply_arguments_sound _ _ valid_instance_spec valid_sort_spec) with (rawargs := map (direct_cast_view declarations valid_instance)
        (arg :: args)); [now apply IH|exact inputs].
  - cbn [direct_cast_view]. rewrite K.read_context_length.
    lazymatch goal with
    | |- positive_inference _ _ (infer_case _ _ _ _ _ _ _ _ _ _ _ _ _ (map ?callback branches)) =>
      let paired := (eval cbv beta iota zeta delta [snd] in
        (fun br : Ast.branch Ast.term =>
          (Ast.map_branch (direct_cast_view declarations valid_instance) br, snd (callback br)))) in
      replace (map callback branches) with (map case_input_names (map paired branches))
        by (rewrite map_map; reflexivity);
      replace (map (Ast.map_branch (direct_cast_view declarations valid_instance)) branches)
        with (map fst (map paired branches)) at 1 by (rewrite map_map; reflexivity)
    end.
    eapply infer_case_sound; [exact valid_instance_spec|exact valid_sort_spec|exact wfΓ| | | |now apply IH|].
    + destruct pred as [instance params names motive inversion].
      induction params as [|a rest IHrest]; cbn [Ast.map_predicate Ast.pparams map]; constructor.
      * split; [reflexivity|now apply IH].
      * exact IHrest.
    + destruct pred as [instance params names motive [indices|]];
        cbn [Ast.map_predicate Ast.pinvert option_map]; intros inversion selected;
        [injection selected as <-|discriminate].
      induction indices as [|a rest IHrest]; cbn [map]; constructor.
      * split; [reflexivity|now apply IH].
      * exact IHrest.
    + intros Δ wfΔ _. now apply IH.
    + induction branches as [|[names body] rest IHrest]; cbn [map]; constructor; [|exact IHrest].
      intros Δ wfΔ _. now apply IH.
  - cbn [direct_cast_view]. rewrite K.read_context_length.
    now apply infer_projection_sound, IH.
  - cbn [direct_cast_view]. rewrite K.read_context_length.
    pose (adapt := TemplateBasicAst.map_def
      (direct_cast_view declarations valid_instance) (direct_cast_view declarations valid_instance)).
    pose (infer_in := infer_casts declarations universes unfolds valid_sort valid_instance guard).
    change (positive_inference Γ (if false then Ast.tCoFix (map adapt defs) n else Ast.tFix (map adapt defs) n)
      (infer_recursive declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ) false
        (read_signatures Γ (map adapt defs)) (map adapt defs) n
        (map (fun d => infer_in (encoded_context Γ) d.(TemplateBasicAst.dtype)) defs)
        ((fun inner => map (fun d => infer_in inner d.(TemplateBasicAst.dbody)) defs)
          (K.recursive_context (encoded_context Γ) (read_signatures Γ (map adapt defs)))))).
    apply (infer_recursive_sound _ _ valid_instance_spec valid_sort_spec Γ wfΓ false (map adapt defs) n _
      (fun inner => map (fun d => infer_in inner d.(TemplateBasicAst.dbody)) defs)).
    + induction defs as [|d rest IHrest]; cbn [map]; constructor; [now apply IH|exact IHrest].
    + intros Ξ wfΞ _. induction defs as [|d rest IHrest]; cbn [map]; constructor;
        [now apply IH|exact IHrest].
  - cbn [direct_cast_view]. rewrite K.read_context_length.
    pose (adapt := TemplateBasicAst.map_def
      (direct_cast_view declarations valid_instance) (direct_cast_view declarations valid_instance)).
    pose (infer_in := infer_casts declarations universes unfolds valid_sort valid_instance guard).
    change (positive_inference Γ (if true then Ast.tCoFix (map adapt defs) n else Ast.tFix (map adapt defs) n)
      (infer_recursive declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ) true
        (read_signatures Γ (map adapt defs)) (map adapt defs) n
        (map (fun d => infer_in (encoded_context Γ) d.(TemplateBasicAst.dtype)) defs)
        ((fun inner => map (fun d => infer_in inner d.(TemplateBasicAst.dbody)) defs)
          (K.recursive_context (encoded_context Γ) (read_signatures Γ (map adapt defs)))))).
    apply (infer_recursive_sound _ _ valid_instance_spec valid_sort_spec Γ wfΓ true (map adapt defs) n _
      (fun inner => map (fun d => infer_in inner d.(TemplateBasicAst.dbody)) defs)).
    + induction defs as [|d rest IHrest]; cbn [map]; constructor; [now apply IH|exact IHrest].
    + intros Ξ wfΞ _. induction defs as [|d rest IHrest]; cbn [map]; constructor;
        [now apply IH|exact IHrest].
  - cbn [direct_cast_view]. rewrite K.read_context_length.
    apply infer_array_sound; try assumption; try now apply IH.
    induction values as [|value rest rest_IH]; constructor; [now apply IH|exact rest_IH].
Qed.

Local Lemma infer_original_sound valid_sort valid_instance
    (valid_instance_spec : forall u i,
       valid_instance u i = true <-> consistent_instance_ext Σ u i)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s) Γ raw :
  wf_local Σ Γ ->
  positive_inference Γ (direct_cast_view declarations valid_instance raw)
    (infer_original_with_policy declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ) raw).
Proof.
  intros wfΓ. unfold infer_original_with_policy.
  destruct (TemplateContract.cast_free raw).
  - rewrite K.read_context_length. now apply infer_sound.
  - now apply infer_casts_sound.
Qed.

Corollary check_declaration_with_casts_sound valid_sort valid_instance
    (valid_instance_spec : forall u i,
       valid_instance u i = true <-> consistent_instance_ext Σ u i)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ relevance rawA rawb s :
  wf_local Σ Γ ->
  check_cast_declaration_with_policy declarations universes unfolds valid_sort valid_instance guard
    (encoded_context Γ) relevance rawA rawb ↦ Some s ->
  ∥ { A : term & { b : option term &
      (Σ ⨾ Γ ⊢ A : tSort s) ×
      (match b with Some t => Σ ⨾ Γ ⊢ t : A | None => True end) ×
      (relevance_of_sort s = relevance) ×
      (trans A = direct_cast_view declarations valid_instance rawA) ×
      (option_map trans b = option_map (direct_cast_view declarations valid_instance) rawb) } } ∥.
Proof.
  intros wfΓ observed.
  unfold check_cast_declaration_with_policy in observed.
  rewrite K.read_context_length in observed.
  eapply (check_declaration_from_inference_sound _ _ valid_instance_spec valid_sort_spec); [| |exact observed].
  - now apply infer_original_sound.
  - destruct rawb; cbn [option_map]; [now apply infer_original_sound|exact I].
Qed.

End Soundness.

Lemma translated_term_cast_free t : TemplateContract.cast_free (trans t) = true.
Proof.
  unfold TemplateContract.cast_free.
  revert t.
  fix IH 1.
  intros t. destruct t; cbn [trans trans_prim]; try reflexivity;
    try (rewrite TemplateContract.term_forall_mkApps by reflexivity);
    cbn [TemplateContract.term_forall Ast.pparams Ast.preturn Ast.pinvert];
    repeat (apply andb_true_intro; split); try apply IH; try reflexivity.
  all: try match goal with
  | |- forallb _ (map _ ?xs) = true =>
    induction xs; cbn [map forallb]; [reflexivity|];
    apply andb_true_intro; split; [cbn [Ast.bbody TemplateBasicAst.dtype TemplateBasicAst.dbody]
      ; repeat (apply andb_true_intro; split); apply IH|assumption]
  end.
  destruct prim as [tag payload]. destruct payload; cbn [trans_prim projT2 TemplateContract.term_forall];
    try reflexivity.
  repeat (apply andb_true_intro; split); try apply IH; try reflexivity.
  induction a.(array_value); cbn [map forallb]; [reflexivity|].
  apply andb_true_intro. split; [apply IH|assumption].
Qed.

Section DeclarationAcceptance.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations).

Local Abbreviation universes := (template_universes Σ).
Context (certificates : C.ln_certificates_exist (Σ := Σ) (declarations := declarations)).
Context (leaf_guard : recursive_guard)
  (leaf_guard_valid : direct_recursive_guard_spec (Σ := Σ) leaf_guard).
Local Abbreviation transparent := (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only leaf_guard).
Local Abbreviation locals Γ := (K.read_context (trans_local Γ)).
Local Abbreviation quote Γ t := (K.read (length (trans_local Γ)) (trans t)).
Local Abbreviation infer_read valid_sort valid_instance guard Γ size depth raw :=
  (infer_at declarations universes transparent valid_sort valid_instance guard size depth
    (K.syntax (K.read_at size depth raw)) (locals Γ)).
Local Abbreviation opened_read size depth raw :=
  (K.open_binders size depth (K.read_at size depth raw)).
Local Abbreviation read_inputs valid_sort valid_instance guard Γ size depth raws :=
  (map (fun raw => (opened_read size depth raw,
    infer_read valid_sort valid_instance guard Γ size depth raw)) raws).

Lemma infer_original_translated valid_sort valid_instance guard Γ t :
  direct_cast_view declarations valid_instance (trans t) = trans t ->
  infer_original_with_policy declarations universes transparent valid_sort valid_instance guard
    (locals Γ) (trans t) =
  infer_read valid_sort valid_instance guard Γ (length (trans_local Γ)) 0 (trans t).
Proof.
  intro view. unfold infer_original_with_policy. rewrite ?infer_with_policy_exact.
  now rewrite translated_term_cast_free, view, K.read_context_length.
Qed.

Lemma infer_at_relative_accepts valid_sort valid_instance guard Γ size depth index d :
  depth + size = length (trans_local Γ) ->
  wf_local Σ Γ -> nth_error Γ index = Some d ->
  infer_read valid_sort valid_instance guard Γ size depth (Ast.tRel index)
    ↦ Some (quote Γ (lift (S index) 0 d.(decl_type))).
Proof.
  intros lengths wfΓ found.
  assert (scoped : Ast.closedn (length (trans_local Γ) - S index)
    (TemplateBasicAst.decl_type (trans_decl d)) = true).
  { rewrite trans_local_length. cbn [trans_decl TemplateBasicAst.decl_type].
    apply nested_trans_closed.
    now apply (closed_lookup_type Γ (PCUICClosedTyp.closed_wf_local wfΣ wfΓ) index d). }
  assert (lookup : nth_error (trans_local Γ) index = Some (trans_decl d))
    by (unfold trans_local; now rewrite nth_error_map, found).
  change (p_ret (option_map TemplateBasicAst.decl_type
    (K.lookup (locals Γ) (relative_name size depth
      (if index <? depth then index else depth + K.name_index size (index - depth))))) ↦
    Some (quote Γ (lift (S index) 0 (decl_type d)))).
  rewrite relative_name_read, lengths, (K.lookup_read_type _ _ _ lookup scoped).
  cbn [trans_decl TemplateBasicAst.decl_type option_map].
  rewrite trans_lift. apply hasdef_ret.
Qed.

Lemma infer_at_sort_accepts valid_sort valid_instance guard Γ size depth s :
  valid_sort s = true ->
  infer_read valid_sort valid_instance guard Γ size depth (Ast.tSort s)
    ↦ Some (quote Γ (tSort (Sort.super s))).
Proof.
  intros valid.
  cbn [K.read_at K.map_free_shared
    syntax_equal K.syntax K.map_free K.map_free_step infer_at].
  rewrite valid. apply hasdef_ret.
Qed.

Lemma infer_at_constant_accepts valid_sort valid_instance guard Γ size depth name instance cb :
  declared_constant Σ name cb -> valid_instance cb.(cst_universes) instance = true ->
  infer_read valid_sort valid_instance guard Γ size depth (Ast.tConst name instance)
    ↦ Some (quote Γ (subst_instance instance cb.(cst_type))).
Proof.
  intros declared valid.
  cbn [K.read_at K.map_free_shared
    syntax_equal K.syntax K.map_free K.map_free_step infer_at].
  unfold infer_constant.
  rewrite (template_declared_constant wfΣ translated _ _ declared).
  cbn [trans_constant_body Ast.Env.cst_universes Ast.Env.cst_type].
  rewrite valid, K.read_context_length, trans_subst_instance. apply hasdef_ret.
Qed.

Lemma infer_original_relative_accepts valid_sort valid_instance guard Γ index d :
  wf_local Σ Γ -> nth_error Γ index = Some d ->
  infer_original_with_policy declarations universes transparent valid_sort valid_instance guard (locals Γ)
    (Ast.tRel index) ↦ Some (quote Γ (lift (S index) 0 d.(decl_type))).
Proof.
  unfold infer_original_with_policy. rewrite ?infer_with_policy_exact. cbn [TemplateContract.cast_free direct_cast_view].
  rewrite K.read_context_length.
  apply infer_at_relative_accepts. reflexivity.
Qed.

Lemma infer_original_sort_accepts valid_sort valid_instance guard Γ s :
  valid_sort s = true ->
  infer_original_with_policy declarations universes transparent valid_sort valid_instance guard (locals Γ)
    (Ast.tSort s) ↦ Some (quote Γ (tSort (Sort.super s))).
Proof.
  unfold infer_original_with_policy. cbn [TemplateContract.cast_free direct_cast_view].
  rewrite infer_with_policy_exact. apply infer_at_sort_accepts.
Qed.

Lemma infer_original_constant_accepts valid_sort valid_instance guard Γ name instance cb :
  declared_constant Σ name cb -> valid_instance cb.(cst_universes) instance = true ->
  infer_original_with_policy declarations universes transparent valid_sort valid_instance guard (locals Γ)
    (Ast.tConst name instance) ↦ Some (quote Γ (subst_instance instance cb.(cst_type))).
Proof.
  unfold infer_original_with_policy. cbn [TemplateContract.cast_free direct_cast_view].
  rewrite infer_with_policy_exact. apply infer_at_constant_accepts.
Qed.

Local Lemma bind_some_accepts {A B} (input : partial (option A))
  (next : A -> partial (option B)) a b :
  input ↦ Some a -> next a ↦ Some b -> bind_some input next ↦ Some b.
Proof.
  unfold bind_some. intros observed returned.
  eapply hasdef_bind; [exact observed|exact returned].
Qed.

Context
  {retro : RetroknowledgeWellformed Σ}.

Local Lemma read_sort_shape n raw u :
  K.syntax (K.read n raw) = Ast.tSort u -> raw = Ast.tSort u.
Proof.
  destruct raw; cbn [K.read K.read_at K.syntax K.map_free_shared syntax_equal K.map_free
    K.map_free_step]; try discriminate.
  exact (fun same => same).
Qed.

Local Lemma read_product_shape n raw na A B :
  K.syntax (K.read n raw) = Ast.tProd na A B -> exists A' B', raw = Ast.tProd na A' B'.
Proof.
  destruct raw; cbn [K.read K.read_at K.syntax K.map_free_shared syntax_equal K.map_free
    K.map_free_step]; try discriminate.
  intros [= <- _ _]. eauto.
Qed.

Local Lemma expose_sort_other locals ty result :
  (forall u, K.syntax ty <> Ast.tSort u) ->
  TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.head declarations universes transparent locals Relevant ty ↦ result ->
  expose_sort declarations universes transparent locals ty ↦ result.
Proof.
  intros other observed. unfold expose_sort.
  destruct (K.syntax ty); try exact observed. now destruct (other _ eq_refl).
Qed.

Local Lemma expose_product_other locals ty result :
  (forall na A B, K.syntax ty <> Ast.tProd na A B) ->
  TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.head declarations universes transparent locals Relevant ty ↦ result ->
  expose_product declarations universes transparent locals ty ↦ result.
Proof.
  intros other observed. unfold expose_product.
  destruct (K.syntax ty); try exact observed. now destruct (other _ _ _ eq_refl).
Qed.

(** A sorted type is joined to its core below the lifts. *)
Local Lemma surface_core_chain Γ X s :
  typing Σ Γ X (tSort s) ->
  { s' : sort & (typing Σ Γ (TemplateConversionSimulations.TemplateConversionReduction.source_surface_core X) (tSort s') *
    Chain Σ Γ X (TemplateConversionSimulations.TemplateConversionReduction.source_surface_core X))%type }.
Proof.
  revert s. induction X; intros s0 typed;
    try (exists s0; split; [exact typed|apply chain_nil]).
  - destruct (PCUICConversionBoundary.inversion_tUp typed) as [inner [valid le]].
    destruct (IHX _ inner) as [score [core chain]].
    exists score. split; [exact core|].
    exact (chain_trans (chain_sym (chain_raise inner valid le (chain_nil _ _ _))) chain).
  - exfalso. exact (TemplateConversionSimulations.TemplateConversionReduction.arity_lift_not_sorted wfΣ hInj hNorm typed).
Qed.

Local Lemma infer_sort_accepts_from_raise Γ inferred kind r s :
  typing Σ Γ kind (tSort r) -> wf_sort Σ s -> Raise Σ Γ kind (tSort s) ->
  inferred ↦ Some (quote Γ kind) ->
  exists actual, leq_sort (global_ext_constraints Σ) actual s /\
    relevance_of_sort actual = relevance_of_sort s /\
    wf_sort Σ actual /\
    infer_sort declarations universes transparent (locals Γ) inferred ↦ Some actual.
Proof.
  intros sorted valid raised observed.
  pose proof (local := typing_wf_local sorted).
  destruct (raise_to_sort wfΣ hNorm hInj local valid raised) as [a [source levels]].
  pose proof (sort_r := type_Sort _ _ r local (typing_wf_sort wfΣ sorted)).
  assert (decide : (exists u, K.syntax (quote Γ kind) = Ast.tSort u) \/
    (forall u, K.syntax (quote Γ kind) <> Ast.tSort u)).
  { destruct (K.syntax (quote Γ kind)); try (right; intros ? ?; discriminate). left. eauto. }
  destruct decide as [[u shape]|other].
  { pose proof (core_shape := TemplateConversionSimulation.template_trans_sort_inv _ _
      (read_sort_shape _ _ _ shape)).
    destruct (surface_core_chain _ _ _ sorted) as [rc [core chain]].
    rewrite core_shape in core, chain.
    pose proof (equal := chain_sorts wfΣ hNorm hInj local (typing_sort_wf wfΣ core)
      (chain_trans (chain_sym chain) source)).
    exists u.
    assert (le : leq_sort (global_ext_constraints Σ) u a) by now apply eq_leq_sort.
    assert (lower : leq_sort (global_ext_constraints Σ) u s) by (etransitivity; eassumption).
    split; [exact lower|]. split; [exact (leq_relevance_eq lower)|].
    split; [exact (typing_sort_wf wfΣ core)|].
    unfold infer_sort. eapply bind_some_accepts; [exact observed|].
    unfold expose_sort. rewrite shape.
    eapply hasdef_bind; [apply hasdef_ret|]. rewrite shape. apply hasdef_ret. }
  destruct (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_head_from_certificates certificates leaf_guard
      Γ kind (tSort r) (Sort.super r) sorted sort_r
      ltac:(destruct r; reflexivity)) as [[result [head [reduced normal]]]].
  pose proof (typed := snd (conv_typing wfΣ _ _ _ _ reduced)).
  destruct (lift_core_typing typed) as [rc core].
  destruct (UntypedCompletenessSteps.lift_core_whnf Γ result normal
    (UntypedCompletenessSteps.sorted_not_upA wfΣ hInj hNorm Γ result r typed)) as [stopped flat].
  pose proof (chain := chain_trans (chain_sym (lift_core_chain typed))
    (chain_trans (chain_sym (chain_cons (r; reduced) (chain_nil _ _ _))) source)).
  pose proof (shape := chain_to_sort_head wfΣ hNorm hInj core stopped flat chain).
  remember (lift_core result) as reduct eqn:reduct_shape in core, chain, shape.
  destruct reduct; try discriminate shape.
  match type of core with typing _ _ (tSort ?actual) _ =>
    exists actual;
    pose proof (equal := chain_sorts wfΣ hNorm hInj local (typing_sort_wf wfΣ core) chain)
  end.
  assert (le : leq_sort (global_ext_constraints Σ) u a) by now apply eq_leq_sort.
  assert (lower : leq_sort (global_ext_constraints Σ) u s) by (etransitivity; eassumption).
  split; [exact lower|]. split; [exact (leq_relevance_eq lower)|].
  split; [exact (typing_sort_wf wfΣ core)|].
  rewrite <- (UntypedCompletenessSteps.trans_lift_core result), <- reduct_shape in head.
    rewrite <- !trans_local_length in head.
    unfold infer_sort. eapply bind_some_accepts; [exact observed|].
    eapply hasdef_bind; [exact (expose_sort_other _ _ _ other head)|apply hasdef_ret].
Qed.

Local Lemma check_accepts_from_raise valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ inferred actual expected s r :
  typing Σ Γ actual (tSort s) -> typing Σ Γ expected (tSort r) ->
  Raise Σ Γ actual expected -> inferred ↦ Some (quote Γ actual) ->
  check declarations universes transparent valid_sort valid_instance (locals Γ) inferred (quote Γ expected) ↦ Some tt.
Proof.
  intros sorted_actual sorted_expected raised observed.
  unfold check. eapply bind_some_accepts; [exact observed|].
  eapply hasdef_bind.
  - pose proof (C.debruijn_head_progress_from_ln_certificates wfΣ hInj hHeads hNorm hComparison
      translated certificates) as head_progress.
    apply (TemplateLNNatShortcut.TemplateLNNatShortcut.run_short_sorted_cumul_of_cached
      leaf_guard wfΣ hInj hHeads hNorm hComparison translated _ valid_sort valid_instance
      valid_sort_spec valid_instance_spec head_progress leaf_guard_valid).
    rewrite trans_local_length. exact (C.run_cached_sorted_cumul_complete_from_ln_certificates wfΣ hInj hNorm
      certificates Γ actual expected s r sorted_actual sorted_expected raised).
  - apply hasdef_ret.
Qed.

Local Definition accepted_argument valid_sort valid_instance Γ a (input : K.term * partial (option K.term)) :=
  fst input = quote Γ a /\
  forall A s, typing Σ Γ a A -> typing Σ Γ A (tSort s) ->
    check declarations universes transparent valid_sort valid_instance (locals Γ) (snd input) (quote Γ A) ↦ Some tt.

Local Lemma check_telescope_accepts valid_sort valid_instance Γ Δ subs args inputs
    (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope subs 0 Δ))) :
  ctx_inst (typing Σ) Γ args (subst_telescope subs 0 Δ) ->
  Forall2 (accepted_argument valid_sort valid_instance Γ) args inputs ->
  check_telescope declarations universes transparent valid_sort valid_instance (locals Γ)
    (trans_local Δ) (map (fun t => quote Γ t) subs) inputs ↦ Some tt.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in subs, args, inputs, wfΔ |- *;
    intros typed accepted.
  - cbn [subst_telescope] in typed. depelim typed. depelim accepted. apply hasdef_ret.
  - rewrite subst_telescope_cons in typed, wfΔ. cbn [map_decl] in typed, wfΔ.
    depelim typed.
    pose proof (wfRest := telescope_definition_context wfΣ wfΔ).
    change (wf_local Σ (Γ ,,, List.rev
      (subst_telescope [subst0 subs b] 0 (subst_telescope subs (1 + 0) Δ)))) in wfRest.
    rewrite <- subst_app_telescope in wfRest.
    cbn [trans_local map trans_decl check_telescope TemplateBasicAst.decl_body option_map decl_body].
    rewrite <- (map_map trans (K.read (length (trans_local Γ))) subs).
    rewrite K.read_context_length, length_map.
    rewrite H.instantiate_read, <- trans_subst, map_map.
    apply (ih (subst0 subs b :: subs) args inputs wfRest); [now rewrite <- subst_app_telescope in typed|exact accepted].
  - rewrite subst_telescope_cons in typed, wfΔ. cbn [map_decl] in typed, wfΔ.
    depelim typed. depelim accepted.
    destruct y as [raw inferred].
    lazymatch goal with H : accepted_argument valid_sort valid_instance Γ _ (raw, inferred) |- _ => destruct H as [read_arg accepted_head] end. cbn [fst snd] in read_arg, accepted_head.
    pose proof (sorted := unlift_TypUniv (All_local_env_tip (telescope_head wfΔ)).2).
    pose proof (wfRest := telescope_argument_context wfΣ wfΔ t0).
    change (wf_local Σ (Γ ,,, List.rev
      (subst_telescope [i] 0 (subst_telescope subs (1 + 0) Δ)))) in wfRest.
    rewrite <- subst_app_telescope in wfRest.
    cbn [trans_local map trans_decl check_telescope TemplateBasicAst.decl_body TemplateBasicAst.decl_type
      decl_body decl_type option_map].
    rewrite <- (map_map trans (K.read (length (trans_local Γ))) subs).
    rewrite K.read_context_length, length_map.
    rewrite H.instantiate_read, <- trans_subst, map_map.
    eapply bind_some_accepts.
    + exact (accepted_head _ _ t0 sorted).
    + rewrite read_arg.
      apply (ih (i :: subs) inst l' wfRest); [now rewrite <- subst_app_telescope in typed|exact accepted].
Qed.

Local Lemma accepted_arguments_read valid_sort valid_instance Γ args inputs :
  Forall2 (accepted_argument valid_sort valid_instance Γ) args inputs ->
  map fst inputs = map (fun t => quote Γ t) args.
Proof.
  induction 1 as [|a input args rest [erased _] _ earlier].
  - reflexivity.
  - cbn [map]. now rewrite erased, earlier.
Qed.

Local Lemma infer_inductive_accepts valid_instance valid_sort Γ ind inst md id args inputs :
  wf_local Σ Γ -> declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) inst ->
  valid_instance md.(ind_universes) inst = true ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id inst)) ->
  Forall2 (accepted_argument valid_sort valid_instance Γ) args inputs ->
  infer_inductive declarations universes transparent valid_sort valid_instance (locals Γ) ind inst inputs
    ↦ Some (quote Γ (tSort (subst_instance_sort inst id.(ind_sort)))).
Proof.
  intros wfΓ declared consistent valid typed accepted.
  destruct (template_declared_inductive wfΣ translated declared)
    as [raw [body [[block body_trans] found]]].
  unfold infer_inductive.
  rewrite found, (direct_translated_universes _ _ _ block), valid.
  eapply bind_some_accepts.
  - rewrite (template_inductive_telescope_trans _ _ _ _ _ _ block body_trans).
    pose proof (boundary := fst (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared consistent)).
    exact (check_telescope_accepts _ _ Γ (List.rev (ind_telescope md id inst)) [] args inputs
      ltac:(now rewrite subst_telescope_empty, List.rev_involutive)
      ltac:(now rewrite subst_telescope_empty) accepted).
  - rewrite (template_translated_sort _ _ _ _ _ _ body_trans).
    apply hasdef_ret.
Qed.

Local Lemma infer_constructor_accepts valid_instance valid_sort Γ ind k inst md id cd args inputs :
  wf_local Σ Γ -> declared_constructor Σ (ind, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) inst ->
  valid_instance md.(ind_universes) inst = true ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd inst)) ->
  Forall2 (accepted_argument valid_sort valid_instance Γ) args inputs ->
  infer_constructor declarations universes transparent valid_sort valid_instance (locals Γ) ind k inst inputs
    ↦ Some (quote Γ (cstr_node_type ind md cd inst args)).
Proof.
  intros wfΓ declared consistent valid typed accepted.
  destruct (template_declared_constructor wfΣ translated
    declared) as [raw [block found]].
  unfold infer_constructor.
  rewrite found, (direct_translated_universes _ _ _ block), valid.
  rewrite (template_constructor_telescope_trans ind md cd raw inst block consistent).
  eapply bind_some_accepts.
  - pose proof (boundary := conv_boundary_cstr_telescope (wfΣ := wfΣ) wfΓ declared consistent).
    exact (check_telescope_accepts _ _ Γ (List.rev (cstr_telescope ind md cd inst)) [] args inputs
      ltac:(now rewrite subst_telescope_empty, List.rev_involutive)
      ltac:(now rewrite subst_telescope_empty) accepted).
  - rewrite (accepted_arguments_read _ _ _ _ _ accepted), K.read_context_length.
    rewrite <- (map_map trans (K.read (length (trans_local Γ))) args), C.constructor_type_read.
    rewrite direct_telescope_trans.
    now rewrite (direct_constructor_result_trans ind inst md raw cd args block consistent);
      apply hasdef_ret.
Qed.

Local Definition original_argument_ready valid_sort valid_instance guard Γ a raw :=
  trans a = direct_cast_view declarations valid_instance raw /\
  exists A T s,
    ∥ typing Σ Γ a A × typing Σ Γ T (tSort s) × Raise Σ Γ T A ∥ /\
    infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ) raw
      ↦ Some (quote Γ T).

Local Definition original_argument_inputs valid_sort valid_instance guard Γ raws :=
  map (fun raw => (K.read (length (locals Γ)) (direct_cast_view declarations valid_instance raw),
    infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ) raw)) raws.

Local Lemma original_arguments_accept valid_sort valid_instance guard
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ args raws :
  Forall2 (original_argument_ready valid_sort valid_instance guard Γ) args raws ->
  Forall2 (accepted_argument valid_sort valid_instance Γ) args
    (original_argument_inputs valid_sort valid_instance guard Γ raws).
Proof.
  induction 1 as [|a raw args raws [erased ready] aligned earlier]; cbn [map].
  - constructor.
  - constructor; [|exact earlier].
    split.
    + cbn [fst]. now rewrite K.read_context_length, erased.
    + cbn [snd]. intros A s typed sorted.
      destruct ready as [B [T [t [[witness] observed]]]].
      destruct witness as [typed_B [sorted_T raised]].
      eapply (check_accepts_from_raise _ _ valid_instance_spec valid_sort_spec).
      * exact sorted_T.
      * exact sorted.
      * exact (raise_chain_right Σ raised
          (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ typed_B typed)).
      * exact observed.
Qed.

Lemma infer_casted_inductive_accepts_from_subterms valid_sort valid_instance guard
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
   
    Γ ind inst md id args argument arguments :
  wf_local Σ Γ -> declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) inst ->
  valid_instance md.(ind_universes) inst = true ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id inst)) ->
  direct_saturated declarations (Ast.tInd ind inst) (length (argument :: arguments)) = true ->
  Forall2 (original_argument_ready valid_sort valid_instance guard Γ) args (argument :: arguments) ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ)
    (Ast.tApp (Ast.tInd ind inst) (argument :: arguments))
    ↦ Some (quote Γ (tSort (subst_instance_sort inst id.(ind_sort)))).
Proof.
  intros wfΓ declared consistent valid typed saturated ready.
  cbn [infer_casts Ast.isApp]. rewrite saturated.
  change (infer_inductive declarations universes transparent valid_sort valid_instance (locals Γ)
      ind inst (original_argument_inputs valid_sort valid_instance guard Γ (argument :: arguments)) ↦ Some (quote Γ (tSort (subst_instance_sort inst id.(ind_sort))))).
  eapply infer_inductive_accepts; [exact wfΓ|exact declared|exact consistent|exact valid|exact typed|].
  now apply original_arguments_accept.
Qed.

Lemma infer_casted_constructor_accepts_from_subterms valid_sort valid_instance guard
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
   
    Γ ind k inst md id cd args argument arguments :
  wf_local Σ Γ -> declared_constructor Σ (ind, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) inst ->
  valid_instance md.(ind_universes) inst = true ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd inst)) ->
  direct_saturated declarations (Ast.tConstruct ind k inst) (length (argument :: arguments)) = true ->
  Forall2 (original_argument_ready valid_sort valid_instance guard Γ) args (argument :: arguments) ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ)
    (Ast.tApp (Ast.tConstruct ind k inst) (argument :: arguments))
    ↦ Some (quote Γ (cstr_node_type ind md cd inst args)).
Proof.
  intros wfΓ declared consistent valid typed saturated ready.
  cbn [infer_casts Ast.isApp]. rewrite saturated.
  change (infer_constructor declarations universes transparent valid_sort valid_instance (locals Γ)
      ind k inst (original_argument_inputs valid_sort valid_instance guard Γ (argument :: arguments)) ↦ Some (quote Γ (cstr_node_type ind md cd inst args))).
  eapply infer_constructor_accepts; [exact wfΓ|exact declared|exact consistent|exact valid|exact typed|].
  now apply original_arguments_accept.
Qed.

Local Lemma infer_at_arguments_accept valid_sort valid_instance guard
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ size depth args :
  depth + size = length (trans_local Γ) ->
  Forall (fun a => exists A T s,
    ∥ typing Σ Γ a A × typing Σ Γ T (tSort s) × Raise Σ Γ T A ∥ /\
    infer_read valid_sort valid_instance guard Γ size depth (trans a) ↦ Some (quote Γ T))
    args ->
  Forall2 (accepted_argument valid_sort valid_instance Γ) args
    (read_inputs valid_sort valid_instance guard Γ size depth (map trans args)).
Proof.
  intros lengths ready.
  induction ready as [|a args [A [T [s [[witness] observed]]]] ready IH]; cbn [map].
  - constructor.
  - constructor; [|exact IH]. split.
    + cbn [fst]. now rewrite K.open_binders_read, lengths.
    + cbn [snd]. intros B r typed sorted.
      destruct witness as [typedA [sortedT raised]].
      exact (check_accepts_from_raise _ _ valid_instance_spec valid_sort_spec Γ _ T B s r sortedT sorted
        (raise_chain_right Σ raised
          (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ typedA typed)) observed).
Qed.

Lemma infer_at_inductive_accepts_from_subterms valid_sort valid_instance guard Γ size depth ind inst md id args :
  wf_local Σ Γ -> declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) inst ->
  valid_instance md.(ind_universes) inst = true ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id inst)) ->
  Forall2 (accepted_argument valid_sort valid_instance Γ) args
    (read_inputs valid_sort valid_instance guard Γ size depth (map trans args)) ->
  infer_read valid_sort valid_instance guard Γ size depth (trans (tInd ind inst args))
    ↦ Some (quote Γ (tSort (subst_instance_sort inst id.(ind_sort)))).
Proof.
  intros wfΓ declared consistent valid typed ready.
  eapply (infer_inductive_accepts valid_instance _ Γ ind inst md id args
    (read_inputs valid_sort valid_instance guard Γ size depth (map trans args))) in ready;
    [|exact wfΓ|exact declared|exact consistent|exact valid|exact typed].
  destruct args as [|arg args].
  - exact ready.
  - cbn [trans map Ast.mkApps K.read_at K.syntax K.map_free_shared syntax_equal
      K.map_free K.map_free_step infer_at infer_spine].
    now rewrite map_map.
Qed.

Lemma infer_at_constructor_accepts_from_subterms valid_sort valid_instance guard Γ size depth ind k inst md id cd args :
  wf_local Σ Γ -> declared_constructor Σ (ind, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) inst ->
  valid_instance md.(ind_universes) inst = true ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd inst)) ->
  Forall2 (accepted_argument valid_sort valid_instance Γ) args
    (read_inputs valid_sort valid_instance guard Γ size depth (map trans args)) ->
  infer_read valid_sort valid_instance guard Γ size depth (trans (tConstruct ind k inst args))
    ↦ Some (quote Γ (cstr_node_type ind md cd inst args)).
Proof.
  intros wfΓ declared consistent valid typed ready.
  pose proof (ran := infer_constructor_accepts valid_instance _ Γ ind k inst md id cd args
    _ wfΓ declared consistent valid typed ready).
  destruct args as [|arg args].
  - exact ran.
  - cbn [trans map Ast.mkApps K.read_at K.syntax K.map_free_shared syntax_equal
      K.map_free K.map_free_step infer_at infer_spine].
    now rewrite map_map.
Qed.

Lemma infer_at_nat_accepts valid_sort valid_instance guard Γ size depth ind value T :
  typing Σ Γ (tNat ind value) T ->
  infer_read valid_sort valid_instance guard Γ size depth (Ast.tNat ind value)
    ↦ Some (K.read (length (trans_local Γ)) (Ast.tInd ind [])).
Proof.
  intro typed.
  cbn [K.read_at K.map_free_shared
    syntax_equal K.syntax K.map_free K.map_free_step infer_at].
  rewrite (template_nat_literal_type_complete Σ declarations Γ ind value T translated typed).
  rewrite K.read_context_length. apply hasdef_ret.
Qed.

Lemma infer_original_nat_accepts valid_sort valid_instance guard Γ ind value T :
  typing Σ Γ (tNat ind value) T ->
  infer_original_with_policy declarations universes transparent valid_sort valid_instance guard (locals Γ)
    (Ast.tNat ind value) ↦ Some (K.read (length (trans_local Γ)) (Ast.tInd ind [])).
Proof.
  unfold infer_original_with_policy. cbn [TemplateContract.cast_free direct_cast_view].
  rewrite infer_with_policy_exact. apply infer_at_nat_accepts.
Qed.

Local Lemma primitive_type_name_accepts tag name cb :
  primitive_constant Σ tag = Some name ->
  declared_constant Σ name cb ->
  primitive_type_name declarations universes tag = Some name.
Proof.
  intros registered declared. unfold primitive_type_name.
  assert (registration : primitive_registration universes tag = primitive_constant Σ tag)
    by (destruct tag; reflexivity).
  now rewrite registration, registered, (template_declared_constant wfΣ translated _ _ declared).
Qed.

Lemma infer_at_scalar_accepts valid_sort valid_instance guard Γ size depth (p : prim_val term) name cb :
  (match prim_val_tag p with primArray => False | _ => True end) ->
  primitive_constant Σ (prim_val_tag p) = Some name -> declared_constant Σ name cb ->
  infer_read valid_sort valid_instance guard Γ size depth (trans (tPrim p))
    ↦ Some (quote Γ (prim_type p name)).
Proof.
  intros scalar registered declared.
  pose proof (selected := primitive_type_name_accepts _ _ _ registered declared).
  destruct p as [tag payload]. destruct payload; cbn in scalar; try contradiction.
  all: cbn [trans trans_prim projT2 K.read_at K.map_free_shared syntax_equal K.syntax K.map_free
      K.map_free_step infer_at];
    unfold infer_scalar;
    cbn [prim_val_tag projT1] in selected;
    rewrite selected; apply hasdef_ret.
Qed.

Lemma infer_original_scalar_accepts valid_sort valid_instance guard Γ (p : prim_val term) name cb :
  (match prim_val_tag p with primArray => False | _ => True end) ->
  primitive_constant Σ (prim_val_tag p) = Some name -> declared_constant Σ name cb ->
  infer_original_with_policy declarations universes transparent valid_sort valid_instance guard (locals Γ)
    (trans (tPrim p)) ↦ Some (quote Γ (prim_type p name)).
Proof.
  intros scalar registered declared.
  rewrite infer_original_translated.
  - now apply (infer_at_scalar_accepts _ _ _ _ _ _ _ _ _ scalar registered declared).
  - destruct p as [tag payload]. destruct payload; cbn in scalar; try contradiction; reflexivity.
Qed.

Local Lemma check_elements_accepts valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ A s inputs :
  typing Σ Γ A (tSort s) ->
  Forall (fun inferred => exists B r, ∥ typing Σ Γ B (tSort r) × Raise Σ Γ B A ∥ /\
    inferred ↦ Some (quote Γ B)) inputs ->
  check_elements declarations universes transparent valid_sort valid_instance (locals Γ) (quote Γ A) inputs ↦ Some tt.
Proof.
  intros sorted ready.
  induction ready as [|input inputs [B [r [[witness] observed]]] ready earlier];
    cbn [check_elements]; [apply hasdef_ret|].
  destruct witness as [sorted_input raised].
  eapply bind_some_accepts.
  - exact (check_accepts_from_raise _ _ valid_instance_spec valid_sort_spec Γ input B A r s sorted_input sorted raised observed).
  - exact earlier.
Qed.

Lemma infer_casted_array_accepts_from_subterms valid_sort valid_instance guard
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ u raw_type raw_default values
    name cb A B D s r sd :
  primitive_constant Σ primArray = Some name -> declared_constant Σ name cb ->
  wf_sort Σ (sType u) -> valid_sort (sType u) = true ->
  typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) -> typing Σ Γ D (tSort sd) ->
  Raise Σ Γ B (tSort (sType u)) -> Raise Σ Γ D A ->
  trans A = direct_cast_view declarations valid_instance raw_type ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ) raw_type
    ↦ Some (quote Γ B) ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ) raw_default
    ↦ Some (quote Γ D) ->
  Forall (fun raw => exists T t, ∥ typing Σ Γ T (tSort t) × Raise Σ Γ T A ∥ /\
    infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ) raw
      ↦ Some (quote Γ T)) values ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ)
    (Ast.tArray u values raw_default raw_type)
    ↦ Some (K.read (length (trans_local Γ)) (Ast.mkApps (Ast.tConst name [u]) [trans A])).
Proof.
  intros registered declared wfu valid sorted sortedB sortedD raisedB raisedD erased observedB observedD ready.
  cbn [infer_casts]. unfold infer_array.
  rewrite (primitive_type_name_accepts _ _ _ registered declared), valid.
  rewrite K.read_context_length, <- erased.
  eapply bind_some_accepts.
  - exact (check_accepts_from_raise _ _ valid_instance_spec valid_sort_spec Γ _ B (tSort (sType u)) r _
      sortedB (type_Sort _ _ _ (typing_wf_local sorted) wfu) raisedB observedB).
  - eapply bind_some_accepts.
    + exact (check_accepts_from_raise _ _ valid_instance_spec valid_sort_spec Γ _ D A sd s sortedD sorted raisedD observedD).
    + eapply bind_some_accepts.
      * apply (check_elements_accepts _ _ valid_instance_spec valid_sort_spec _ _ _ _ sorted).
        apply Forall_map. exact ready.
      * apply hasdef_ret.
Qed.

Lemma infer_at_array_accepts_from_subterms valid_sort valid_instance guard
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ size depth u values default
    name cb A B D s r sd :
  depth + size = length (trans_local Γ) ->
  primitive_constant Σ primArray = Some name -> declared_constant Σ name cb ->
  wf_sort Σ (sType u) -> valid_sort (sType u) = true ->
  typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) -> typing Σ Γ D (tSort sd) ->
  Raise Σ Γ B (tSort (sType u)) -> Raise Σ Γ D A ->
  infer_read valid_sort valid_instance guard Γ size depth (trans A) ↦ Some (quote Γ B) ->
  infer_read valid_sort valid_instance guard Γ size depth (trans default) ↦ Some (quote Γ D) ->
  Forall (fun value => exists T t, ∥ typing Σ Γ T (tSort t) × Raise Σ Γ T A ∥ /\
    infer_read valid_sort valid_instance guard Γ size depth (trans value) ↦ Some (quote Γ T)) values ->
  infer_read valid_sort valid_instance guard Γ size depth
    (Ast.tArray u (map trans values) (trans default) (trans A))
    ↦ Some (K.read (length (trans_local Γ)) (Ast.mkApps (Ast.tConst name [u]) [trans A])).
Proof.
  intros lengths registered declared wfu valid sorted sortedB sortedD raisedB raisedD observedB observedD ready.
  cbn [K.read_at K.syntax K.map_free_shared syntax_equal K.map_free K.map_free_step infer_at].
  rewrite map_map.
  change (infer_array declarations universes transparent valid_sort valid_instance (locals Γ) u
    (opened_read size depth (trans A))
    (infer_read valid_sort valid_instance guard Γ size depth (trans A))
    (infer_read valid_sort valid_instance guard Γ size depth (trans default))
    (map (fun raw => infer_read valid_sort valid_instance guard Γ size depth raw) (map trans values))
    ↦ Some (K.read (length (trans_local Γ)) (Ast.mkApps (Ast.tConst name [u]) [trans A]))).
  unfold infer_array.
  rewrite (primitive_type_name_accepts _ _ _ registered declared), valid.
  rewrite K.open_binders_read, lengths, ?K.read_context_length.
  eapply bind_some_accepts.
  - exact (check_accepts_from_raise _ _ valid_instance_spec valid_sort_spec Γ _ B (tSort (sType u)) r _
      sortedB (type_Sort _ _ _ (typing_wf_local sorted) wfu) raisedB observedB).
  - eapply bind_some_accepts.
    + exact (check_accepts_from_raise _ _ valid_instance_spec valid_sort_spec Γ _ D A sd s sortedD sorted raisedD observedD).
    + eapply bind_some_accepts.
      * apply (check_elements_accepts _ _ valid_instance_spec valid_sort_spec _ _ _ _ sorted). rewrite map_map.
        now apply Forall_map.
      * apply hasdef_ret.
Qed.

Local Lemma apply_argument_accepts_from_raise valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ inferred argument_type a
    X x Y y na sa sb A B p :
  typing Σ Γ X (tSort x) ->
  typing Σ Γ Y (tSort y) ->
  typing Σ Γ (tProd na sa sb A B) (tSort p) ->
  typing Σ Γ a A ->
  Raise Σ Γ X (tProd na sa sb A B) ->
  Raise Σ Γ Y A ->
  inferred ↦ Some (quote Γ X) ->
  argument_type ↦ Some (quote Γ Y) ->
  exists result,
    apply_argument declarations universes transparent valid_sort valid_instance (locals Γ)
      (quote Γ a) argument_type inferred ↦ Some (quote Γ result) /\
    ∥ {s : sort & (typing Σ Γ result (tSort s) × Raise Σ Γ result (subst0 [a] B))%type} ∥.
Proof.
  intros sortedX sortedY product typed raisedX raisedY observedX observedY.
  assert (exposure : exists nb sc sd D E s,
    expose_product declarations universes transparent (locals Γ) (quote Γ X) ↦
      quote Γ (tProd nb sc sd D E) /\
    ∥ typing Σ Γ (tProd nb sc sd D E) (tSort s) ×
      Raise Σ Γ (tProd nb sc sd D E) (tProd na sa sb A B) ∥).
  { assert (decide : (exists nb A' B', K.syntax (quote Γ X) = Ast.tProd nb A' B') \/
      (forall nb A' B', K.syntax (quote Γ X) <> Ast.tProd nb A' B')).
    { destruct (K.syntax (quote Γ X)); try (right; intros ? ? ? ?; discriminate).
      left. eauto. }
    destruct decide as [[nb [A' [B' shape]]]|other].
    { destruct (read_product_shape _ _ _ _ _ shape) as [A0 [B0 raw_shape]].
      destruct (TemplateConversionSimulation.template_trans_product_inv _ _ _ _ raw_shape)
        as [sc [sd [D [E [[core_shape _] _]]]]].
      destruct (surface_core_chain _ _ _ sortedX) as [s [core chain]].
      rewrite core_shape in core, chain.
      exists nb, sc, sd, D, E, s. split.
      - unfold expose_product. rewrite shape.
        rewrite <- (TemplateConversionSimulation.template_trans_source_surface_core X), core_shape.
        apply hasdef_ret.
      - constructor. split; [exact core|].
        exact (raise_chain_left Σ (chain_sym chain) raisedX). }
    pose proof (sort_x := type_Sort _ _ x (typing_wf_local sortedX) (typing_wf_sort wfΣ sortedX)).
    destruct (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_head_from_certificates certificates leaf_guard
        Γ X (tSort x) (Sort.super x) sortedX sort_x
        ltac:(destruct x; reflexivity)) as [[result [head [reduced normal]]]].
    pose proof (typed_head := snd (conv_typing wfΣ _ _ _ _ reduced)).
    destruct (lift_core_typing typed_head) as [s core].
    destruct (UntypedCompletenessSteps.lift_core_whnf Γ result normal
      (UntypedCompletenessSteps.sorted_not_upA wfΣ hInj hNorm Γ result x typed_head)) as [stopped flat].
    pose proof (raised := raise_chain_left Σ
      (chain_trans (chain_sym (lift_core_chain typed_head))
        (chain_sym (chain_cons (x; reduced) (chain_nil _ _ _)))) raisedX).
    destruct (raise_prod_target wfΣ hNorm hInj core stopped raised)
      as [nb [sc [sd [D [E shape]]]]].
    rewrite shape in core, raised.
    rewrite <- (UntypedCompletenessSteps.trans_lift_core result), shape in head.
    rewrite <- !trans_local_length in head.
    exists nb, sc, sd, D, E, s. split; [exact (expose_product_other _ _ _ other head)|].
    constructor. split; assumption. }
  destruct exposure as [nb [sc [sd [D [E [s [head [[core raised]]]]]]]]].
  destruct (raise_prod_inv wfΣ hNorm hInj core product raised)
    as [domain codomain].
  destruct (inversion_tProd core) as [sortedD sortedE].
  exists (subst0 [a] E). split.
  2: { constructor. exists sd. split.
    - change (typing Σ Γ (subst0 [a] E) (subst0 [a] (tSort sd))).
      exact (substitution0 (wfΣ := wfΣ) sortedE
        (chain_retype wfΣ domain typed)).
    - exact (codomain a typed). }
  unfold apply_argument. eapply bind_some_accepts; [exact observedX|].
  eapply hasdef_bind; [exact head|].
  change (bind_some
    (check declarations universes transparent valid_sort valid_instance (locals Γ) argument_type (quote Γ D))
    (fun _ => p_ret (Some (H.instantiate [quote Γ a]
      (K.read_at (length (trans_local Γ)) 1 (trans E)))))
    ↦ Some (quote Γ (subst0 [a] E))).
  eapply bind_some_accepts.
  - eapply (check_accepts_from_raise _ _ valid_instance_spec valid_sort_spec); [exact sortedY|exact (unlift_TypUniv sortedD)|
      exact (raise_chain_right Σ raisedY domain)|exact observedY].
  - assert (readback : H.instantiate [quote Γ a]
        (K.read_at (length (trans_local Γ)) 1 (trans E)) = quote Γ (subst0 [a] E)).
    { etransitivity; [exact (H.instantiate_read _ [trans a] (trans E))|].
      now rewrite trans_subst. }
    now rewrite readback; apply hasdef_ret.
Qed.

(** Original argument observations are checked at the domains recorded in the
    annotated spine. The inferred type can differ by an arity raise. *)
Local Lemma apply_arguments_accepts_from_raise valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ inferred head X x Y result
    args inputs :
  typing Σ Γ X (tSort x) ->
  typing Σ Γ head Y ->
  typing Σ Γ (mkApps head args) result ->
  Raise Σ Γ X Y ->
  inferred ↦ Some (quote Γ X) ->
  Forall2 (fun a (input : K.term * partial (option K.term)) =>
    fst input = quote Γ a.(aa_arg) /\
    exists T t, ∥ typing Σ Γ T (tSort t) ∥ /\
      ∥ Raise Σ Γ T a.(aa_dom) ∥ /\ snd input ↦ Some (quote Γ T))
    args inputs ->
  exists actual,
    apply_arguments declarations universes transparent valid_sort valid_instance (locals Γ) inputs inferred
      ↦ Some (quote Γ actual) /\
      ∥ {s : sort & typing Σ Γ actual (tSort s) × Raise Σ Γ actual result} ∥.
Proof.
  revert inputs inferred head X x Y.
  induction args as [|a args IH]; intros inputs inferred head X x Y sortedX typed_head typed raised observed checked.
  - inversion checked; subst. exists X. split; [exact observed|].
    constructor. exists x. split; [exact sortedX|].
    exact (raise_chain_right Σ raised
      (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ typed_head typed)).
  - inversion checked as [|arg input tail rest observed_input observations]; subst.
    destruct input as [arg arg_type].
    cbn [fst snd] in observed_input.
    destruct observed_input as [-> [T [t [[sortedT] [[raisedT] observedT]]]]].
    cbn [mkApps] in typed.
    destruct (UntypedNeutralCompleteness.typing_spine_head _ _ _ _ typed) as [R typed_application].
    destruct a as [na sa sb A B a].
    unfold mkApp in typed_application.
    destruct (PCUICNormalSound.inversion_App_parts typed_application) as (domain & codomain & fn & arg_typed).
    destruct (annotated_typing_boundary (wfΣ := wfΣ) fn) as [p sorted_product].
    pose proof (typedApp := type_App Σ Γ head na A B sa sb a domain codomain fn arg_typed).
    pose proof (raised_fn := raise_chain_right Σ raised
      (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ typed_head fn)).
    destruct (apply_argument_accepts_from_raise _ _ valid_instance_spec valid_sort_spec Γ inferred arg_type a
      X x T t na sa sb A B p sortedX sortedT sorted_product arg_typed raised_fn raisedT observed observedT)
      as [actual [observed_actual [[z [sorted_actual raised_actual]]]]].
    cbn [apply_arguments].
    exact (IH _ _ _ actual z _ sorted_actual typedApp typed raised_actual observed_actual observations).
Qed.

Lemma infer_casted_spine_accepts_from_subterms valid_sort valid_instance guard
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
   
    Γ function argument arguments head X x Y result args :
  Ast.isApp function = false ->
  direct_saturated declarations function (length (argument :: arguments)) = false ->
  typing Σ Γ X (tSort x) ->
  typing Σ Γ head Y ->
  typing Σ Γ (mkApps head args) result ->
  Raise Σ Γ X Y ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ) function
    ↦ Some (quote Γ X) ->
  Forall2 (fun a raw =>
    trans a.(aa_arg) = direct_cast_view declarations valid_instance raw /\
    exists T t, ∥ typing Σ Γ T (tSort t) ∥ /\
      ∥ Raise Σ Γ T a.(aa_dom) ∥ /\
      infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ) raw
        ↦ Some (quote Γ T))
    args (argument :: arguments) ->
  exists actual,
    infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ)
      (Ast.tApp function (argument :: arguments)) ↦ Some (quote Γ actual) /\
    ∥ Raise Σ Γ actual result ∥.
Proof.
  intros flat ordinary sortedX typed_head typed raised observed checked.
  cbn [infer_casts]. rewrite flat, ordinary.
  assert (inputs : Forall2 (fun a (input : K.term * partial (option K.term)) =>
      fst input = quote Γ a.(aa_arg) /\
      exists T t, ∥ typing Σ Γ T (tSort t) ∥ /\
        ∥ Raise Σ Γ T a.(aa_dom) ∥ /\ snd input ↦ Some (quote Γ T))
      args (original_argument_inputs valid_sort valid_instance guard Γ (argument :: arguments))).
  { clear ordinary typed.
    induction checked as [|a raw args raws [erased observation] checked IH].
    - constructor.
    - cbn [map]. constructor; [|exact IH]. split; [|exact observation].
      cbn [fst]. rewrite K.read_context_length. now rewrite erased. }
  destruct (apply_arguments_accepts_from_raise _ _ valid_instance_spec valid_sort_spec _ _ _ _ _ _ _ _ _
    sortedX typed_head typed raised observed inputs) as [actual [ran [[s [sorted raised']]]]].
  exists actual. exact (conj ran (sq raised')).
Qed.

Local Lemma annotated_inputs_read Γ P args (inputs : list (K.term * partial (option K.term))) :
  Forall2 (fun a input => fst input = quote Γ a.(aa_arg) /\ P a input) args inputs ->
  Forall (is_read (length (trans_local Γ))) (map fst inputs).
Proof.
  induction 1 as [|a input args inputs [read _] _ IH]; cbn [map]; constructor; [|exact IH].
  exists a.(aa_arg). exact read.
Qed.

Lemma infer_at_spine_accepts_from_subterms valid_sort valid_instance guard
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
   
    Γ size depth function argument arguments head X x Y result args :
  depth + size = length (trans_local Γ) ->
  (match function with Ast.tApp _ _ | Ast.tInd _ _ | Ast.tConstruct _ _ _ => False | _ => True end) ->
  typing Σ Γ X (tSort x) ->
  typing Σ Γ head Y ->
  typing Σ Γ (mkApps head args) result ->
  Raise Σ Γ X Y ->
  infer_read valid_sort valid_instance guard Γ size depth function ↦ Some (quote Γ X) ->
  Forall2 (fun a raw =>
    trans a.(aa_arg) = raw /\
    exists T t, ∥ typing Σ Γ T (tSort t) ∥ /\
      ∥ Raise Σ Γ T a.(aa_dom) ∥ /\
      infer_read valid_sort valid_instance guard Γ size depth raw ↦ Some (quote Γ T))
    args (argument :: arguments) ->
  exists actual,
    infer_read valid_sort valid_instance guard Γ size depth (Ast.tApp function (argument :: arguments))
      ↦ Some (quote Γ actual) /\
    ∥ {s : sort & typing Σ Γ actual (tSort s) × Raise Σ Γ actual result} ∥.
Proof.
  intros lengths ordinary sortedX typed_head typed raised observed checked.
  cbn [K.read_at K.syntax K.map_free_shared syntax_equal K.map_free K.map_free_step infer_at map].
  rewrite map_map.
  change (exists actual, infer_spine declarations universes transparent valid_sort valid_instance (locals Γ)
    (K.syntax (K.read_at size depth function))
    (map (fun raw => (opened_read size depth raw,
      infer_read valid_sort valid_instance guard Γ size depth raw)) (argument :: arguments))
    (infer_read valid_sort valid_instance guard Γ size depth function)
    ↦ Some (quote Γ actual) /\
      ∥ {s : sort & typing Σ Γ actual (tSort s) × Raise Σ Γ actual result} ∥).
  assert (spine : forall inputs inferred,
    infer_spine declarations universes transparent valid_sort valid_instance (locals Γ)
      (K.syntax (K.read_at size depth function)) inputs inferred =
    apply_spine declarations universes transparent (locals Γ)
      (check declarations universes transparent valid_sort valid_instance (locals Γ)) inputs inferred).
  { destruct function; try contradiction; reflexivity. }
  rewrite spine.
  assert (inputs : Forall2 (fun a (input : K.term * partial (option K.term)) =>
      fst input = quote Γ a.(aa_arg) /\
      exists T t, ∥ typing Σ Γ T (tSort t) ∥ /\
        ∥ Raise Σ Γ T a.(aa_dom) ∥ /\ snd input ↦ Some (quote Γ T))
      args (map (fun raw => (opened_read size depth raw,
        infer_read valid_sort valid_instance guard Γ size depth raw)) (argument :: arguments))).
  { clear typed spine.
    induction checked as [|a raw args raws [erased observation] checked IH].
    - constructor.
    - cbn [map]. constructor; [|exact IH]. split; [|exact observation].
      cbn [fst]. now rewrite <- erased, K.open_binders_read, lengths. }
  destruct (apply_arguments_accepts_from_raise _ _ valid_instance_spec valid_sort_spec _ _ _ _ _ _ _ _ _
    sortedX typed_head typed raised observed inputs) as [actual [ran sorted]].
  exists actual. split; [|exact sorted].
  apply (apply_spine_reads _ _ _ _ _ (length (trans_local Γ))); [|exact ran].
  exact (annotated_inputs_read Γ (fun a (input : K.term * partial (option K.term)) =>
    exists T t, ∥ typing Σ Γ T (tSort t) ∥ /\
      ∥ Raise Σ Γ T a.(aa_dom) ∥ /\ snd input ↦ Some (quote Γ T)) _ _ inputs).
Qed.

Local Lemma infer_read_spine valid_sort valid_instance guard Γ size depth f a args :
  infer_read valid_sort valid_instance guard Γ size depth (Ast.tApp f (a :: args)) =
  infer_spine declarations universes transparent valid_sort valid_instance (locals Γ)
    (K.syntax (K.read_at size depth f))
    (read_inputs valid_sort valid_instance guard Γ size depth (a :: args))
    (infer_read valid_sort valid_instance guard Γ size depth f).
Proof.
  cbn [K.read_at K.syntax K.map_free_shared syntax_equal K.map_free K.map_free_step infer_at map].
  now rewrite map_map.
Qed.

Local Lemma infer_spine_ordinary valid_instance valid_sort Γ size depth f inputs inferred :
  Ast.isApp f = false -> TemplateRecovery.ordinary_template_head f = true ->
  infer_spine declarations universes transparent valid_sort valid_instance (locals Γ)
    (K.syntax (K.read_at size depth f)) inputs inferred =
  apply_spine declarations universes transparent (locals Γ)
    (check declarations universes transparent valid_sort valid_instance (locals Γ)) inputs inferred.
Proof.
  destruct f; cbn [Ast.isApp TemplateRecovery.ordinary_template_head];
    intros flat ordinary; try discriminate; reflexivity.
Qed.

Local Lemma apply_arguments_snoc valid_sort valid_instance Γ inputs inferred argument :
  apply_arguments declarations universes transparent valid_sort valid_instance (locals Γ) (inputs ++ [argument]) inferred =
  apply_argument declarations universes transparent valid_sort valid_instance (locals Γ) argument.1 argument.2
    (apply_arguments declarations universes transparent valid_sort valid_instance (locals Γ) inputs inferred).
Proof.
  destruct argument as [argument inferred_argument].
  induction inputs as [|[a observed] rest IH] in inferred |- *.
  - reflexivity.
  - cbn [List.app apply_arguments fst snd]. apply IH.
Qed.

Local Lemma trans_application_arguments t : forall h l,
  trans t = Ast.tApp h l -> Forall (fun raw => exists b, raw = trans b) l.
Proof.
  revert t. fix ih 1. intro t. destruct t as [n|i|n args|s|S S' A|na sA sB A B|na sA sB A B b|
    na s b A body B|na sA sB A B f a|c u|ind u args|ind k u args|
    ci p c brs|pr u args s c|ds n|ds n|p|T s' f|ind value | ];
    cbn [trans]; intros h l shape; try discriminate shape.
  - exact (ih A _ _ shape).
  - destruct (trans f) eqn:function; cbn [Ast.mkApps] in shape; injection shape as <- <-;
      try (constructor; [now exists a|constructor]).
    apply Stdlib.Lists.List.Forall_app; split; [exact (ih f _ _ function)|constructor; [now exists a|constructor]].
  - destruct (map trans args) eqn:mapped; cbn [Ast.mkApps] in shape; [discriminate shape|].
    injection shape as <- <-. rewrite <- mapped. apply Forall_forall. intros raw member.
    apply in_map_iff in member. destruct member as [b [<- _]]. now exists b.
  - destruct (map trans args) eqn:mapped; cbn [Ast.mkApps] in shape; [discriminate shape|].
    injection shape as <- <-. rewrite <- mapped. apply Forall_forall. intros raw member.
    apply in_map_iff in member. destruct member as [b [<- _]]. now exists b.
  - destruct p as [tag value]. destruct value; discriminate shape.
  - exact (ih f _ _ shape).
Qed.

Local Lemma read_inputs_read valid_sort valid_instance guard Γ size depth raws :
  depth + size = length (trans_local Γ) ->
  Forall (fun raw => exists b, raw = trans b) raws ->
  Forall (is_read (length (trans_local Γ)))
    (map fst (read_inputs valid_sort valid_instance guard Γ size depth raws)).
Proof.
  intros lengths reads.
  induction reads as [|raw raws [b ->] _ IH]; cbn [map fst]; constructor; [|exact IH].
  exists b. now rewrite K.open_binders_read, lengths.
Qed.

(** The reference spine and the single-instantiation spine agree on
    applications of read terms, so one more argument is one more
    [apply_argument] step. *)
Local Lemma infer_read_application valid_sort valid_instance guard Γ size depth f a result :
  depth + size = length (trans_local Γ) ->
  TemplateCheckCompleteness.application_shape (trans f) ->
  TemplateRecovery.ordinary_template_head (TemplateCheckCompleteness.application_head (trans f)) = true ->
  apply_argument declarations universes transparent valid_sort valid_instance (locals Γ)
    (opened_read size depth (trans a))
    (infer_read valid_sort valid_instance guard Γ size depth (trans a))
    (infer_read valid_sort valid_instance guard Γ size depth (trans f)) ↦ Some result ->
  infer_read valid_sort valid_instance guard Γ size depth (Ast.mkApps (trans f) [trans a]) ↦ Some result.
Proof.
  intro lengths. pose proof (trans_application_arguments f) as reads. revert reads.
  generalize (trans f) as raw. intros raw reads shape ordinary ran.
  assert (read_a : Forall (fun raw => exists b, raw = trans b) [trans a])
    by (constructor; [now exists a|constructor]).
  destruct raw;
    try solve [cbn [Ast.mkApps]; rewrite infer_read_spine, infer_spine_ordinary;
      [apply (apply_spine_reads _ _ _ _ _ (length (trans_local Γ)));
         [exact (read_inputs_read _ _ _ Γ size depth _ lengths read_a)|exact ran]
      |reflexivity|exact ordinary]];
    try discriminate ordinary.
  match type of shape with
  | TemplateCheckCompleteness.application_shape (Ast.tApp ?h ?l) =>
      revert reads shape ordinary ran; generalize l; generalize h
  end.
  intros head spine reads shape ordinary ran.
  pose proof (reads _ _ eq_refl) as read_spine.
  destruct shape as [flat nonempty]. destruct spine as [|first others]; [cbn in nonempty; lia|].
  change (TemplateRecovery.ordinary_template_head (TemplateCheckCompleteness.application_head head) = true)
    in ordinary.
  rewrite (TemplateCheckCompleteness.application_head_nonapp _ flat) in ordinary.
  rewrite infer_read_spine, infer_spine_ordinary in ran by assumption.
  apply apply_argument_strict in ran. destruct ran as [ty [inner ran]].
  apply (apply_spine_reads _ _ _ _ _ (length (trans_local Γ))) in inner;
    [|exact (read_inputs_read _ _ _ Γ size depth _ lengths read_spine)].
  change (Ast.mkApps (Ast.tApp head (first :: others)) [trans a])
    with (Ast.tApp head (first :: (others ++ [trans a]))).
  rewrite infer_read_spine, infer_spine_ordinary by assumption.
  apply (apply_spine_reads _ _ _ _ _ (length (trans_local Γ))).
  { apply (read_inputs_read _ _ _ Γ size depth (first :: others ++ [trans a]) lengths).
    change (first :: others ++ [trans a]) with ((first :: others) ++ [trans a]).
    apply Stdlib.Lists.List.Forall_app; split; assumption. }
  change (first :: others ++ [trans a]) with ((first :: others) ++ [trans a]). rewrite map_app.
  cbn [map].
  rewrite (apply_arguments_snoc _ _ Γ _ _
    (opened_read size depth (trans a), infer_read valid_sort valid_instance guard Γ size depth (trans a))).
  apply apply_argument_strict. exists ty. split; [exact inner|exact ran].
Qed.

Lemma infer_at_application_accepts_from_subterms valid_sort valid_instance guard
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
   
    Γ size depth f a X x Y y na sa sb A B p :
  depth + size = length (trans_local Γ) ->
  typing Σ Γ f (tProd na sa sb A B) ->
  typing Σ Γ X (tSort x) ->
  typing Σ Γ Y (tSort y) ->
  typing Σ Γ (tProd na sa sb A B) (tSort p) ->
  typing Σ Γ a A ->
  Raise Σ Γ X (tProd na sa sb A B) ->
  Raise Σ Γ Y A ->
  infer_read valid_sort valid_instance guard Γ size depth (trans f) ↦ Some (quote Γ X) ->
  infer_read valid_sort valid_instance guard Γ size depth (trans a) ↦ Some (quote Γ Y) ->
  exists result,
    infer_read valid_sort valid_instance guard Γ size depth (Ast.mkApps (trans f) [trans a])
      ↦ Some (quote Γ result) /\
    ∥ {s : sort & typing Σ Γ result (tSort s) × Raise Σ Γ result (subst0 [a] B)} ∥.
Proof.
  intros lengths typedf sortedX sortedY product typed raisedX raisedY observedX observedY.
  destruct (apply_argument_accepts_from_raise _ _ valid_instance_spec valid_sort_spec Γ _ _ a X x Y y na sa sb A B p
      sortedX sortedY product typed raisedX raisedY observedX observedY)
    as [result [ran sorted]].
  exists result. split; [|exact sorted].
  apply infer_read_application;
    [exact lengths|apply TemplateCheckCompleteness.erased_application_shape|exact (TemplateRecovery.typed_function_ordinary_head wfΣ hInj hHeads hNorm typedf na sa sb A B typedf)|].
  rewrite K.open_binders_read, lengths. exact ran.
Qed.

Lemma infer_casted_application_accepts_from_subterms valid_sort valid_instance guard
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
   
    Γ function argument a X x Y y na sa sb A B p :
  Ast.isApp function = false ->
  direct_saturated declarations function 1 = false ->
  typing Σ Γ X (tSort x) ->
  typing Σ Γ Y (tSort y) ->
  typing Σ Γ (tProd na sa sb A B) (tSort p) ->
  typing Σ Γ a A ->
  Raise Σ Γ X (tProd na sa sb A B) ->
  Raise Σ Γ Y A ->
  trans a = direct_cast_view declarations valid_instance argument ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ) function
    ↦ Some (quote Γ X) ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ) argument
    ↦ Some (quote Γ Y) ->
  exists result,
    infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ)
      (Ast.tApp function [argument]) ↦ Some (quote Γ result) /\
    ∥ Raise Σ Γ result (subst0 [a] B) ∥.
Proof.
  intros flat ordinary sortedX sortedY product typed raisedX raisedY erased observedX observedY.
  cbn [infer_casts length]. rewrite flat, ordinary.
  cbn [map apply_arguments]. rewrite K.read_context_length, <- erased.
  destruct (apply_argument_accepts_from_raise _ _ valid_instance_spec valid_sort_spec Γ _ _ a X x Y y na sa sb A B p
    sortedX sortedY product typed raisedX raisedY observedX observedY)
    as [actual [observed [[_ [_ raised]]]]].
  exists actual. exact (conj observed (sq raised)).
Qed.

Lemma infer_casted_product_accepts_from_subterms valid_sort valid_instance guard
    Γ name raw_domain raw_codomain A sA sB kindA rA kindB rB :
  wf_sort Σ sA -> wf_sort Σ sB ->
  relevance_of_sort sA = binder_relevance name ->
  trans A = direct_cast_view declarations valid_instance raw_domain ->
  typing Σ Γ kindA (tSort rA) -> Raise Σ Γ kindA (tSort sA) ->
  typing Σ (Γ ,, vass name sA A) kindB (tSort rB) ->
  Raise Σ (Γ ,, vass name sA A) kindB (tSort sB) ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ) raw_domain
    ↦ Some (quote Γ kindA) ->
  infer_casts declarations universes transparent valid_sort valid_instance guard
    (locals (Γ ,, vass name sA A)) raw_codomain ↦ Some (quote (Γ ,, vass name sA A) kindB) ->
  exists actual,
    leq_sort (global_ext_constraints Σ) actual (Sort.sort_of_product sA sB) /\
    infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ)
      (Ast.tProd name raw_domain raw_codomain) ↦ Some (quote Γ (tSort actual)).
Proof.
  intros wfA wfB relevant erased sortedA raisedA sortedB raisedB ranA ranB.
  destruct (infer_sort_accepts_from_raise Γ _ kindA rA sA sortedA wfA raisedA ranA)
    as [a [lowerA [relA [wfActualA exposedA]]]].
  destruct (infer_sort_accepts_from_raise (Γ ,, vass name sA A) _ kindB rB sB
    sortedB wfB raisedB ranB) as [b [lowerB [_ [wfActualB exposedB]]]].
  exists (Sort.sort_of_product a b). split; [now apply leq_sort_product_mon|].
  cbn [infer_casts]. unfold infer_product.
  eapply bind_some_accepts; [exact exposedA|].
  rewrite relA, relevant, ReflectEq.eqb_refl. cbn beta.
  rewrite K.read_context_length, <- erased.
  eapply bind_some_accepts; [exact exposedB|apply hasdef_ret].
Qed.

Lemma infer_at_product_accepts_from_subterms valid_sort valid_instance guard
    Γ size depth name A B sA sB kindA rA kindB rB :
  depth + size = length (trans_local Γ) ->
  wf_sort Σ sA -> wf_sort Σ sB ->
  relevance_of_sort sA = binder_relevance name ->
  typing Σ Γ kindA (tSort rA) -> Raise Σ Γ kindA (tSort sA) ->
  typing Σ (Γ ,, vass name sA A) kindB (tSort rB) ->
  Raise Σ (Γ ,, vass name sA A) kindB (tSort sB) ->
  infer_read valid_sort valid_instance guard Γ size depth (trans A) ↦ Some (quote Γ kindA) ->
  infer_read valid_sort valid_instance guard (Γ ,, vass name sA A) size (S depth) (trans B)
    ↦ Some (quote (Γ ,, vass name sA A) kindB) ->
  exists actual,
    leq_sort (global_ext_constraints Σ) actual (Sort.sort_of_product sA sB) /\
    wf_sort Σ actual /\
    infer_read valid_sort valid_instance guard Γ size depth (Ast.tProd name (trans A) (trans B))
      ↦ Some (quote Γ (tSort actual)).
Proof.
  intros lengths wfA wfB relevant sortedA raisedA sortedB raisedB ranA ranB.
  destruct (infer_sort_accepts_from_raise Γ _ kindA rA sA sortedA wfA raisedA ranA)
    as [a [lowerA [relA [wfActualA exposedA]]]].
  destruct (infer_sort_accepts_from_raise (Γ ,, vass name sA A) _ kindB rB sB
    sortedB wfB raisedB ranB) as [b [lowerB [_ [wfActualB exposedB]]]].
  exists (Sort.sort_of_product a b). split; [now apply leq_sort_product_mon|].
  split; [now apply wf_sort_product|].
  change (infer_product declarations universes transparent (locals Γ) name
    (infer_read valid_sort valid_instance guard Γ size depth (trans A))
    (fun _ =>
      let inner := extend (locals Γ) name None (K.open_binders size depth (K.read_at size depth (trans A))) in
      infer_sort declarations universes transparent inner
        (infer_at declarations universes transparent valid_sort valid_instance guard size (S depth)
          (K.syntax (K.read_at size (S depth) (trans B))) inner))
    ↦ Some (quote Γ (tSort (Sort.sort_of_product a b)))).
  rewrite (opened_assumption Γ size depth name sA A lengths).
  unfold infer_product.
  eapply bind_some_accepts; [exact exposedA|].
  rewrite relA, relevant, ReflectEq.eqb_refl. cbn beta.
  eapply bind_some_accepts; [exact exposedB|apply hasdef_ret].
Qed.

Lemma infer_casted_lambda_accepts_from_subterms valid_sort valid_instance guard
    Γ name raw_domain raw_body A sA B sB kind r :
  wf_sort Σ sA -> relevance_of_sort sA = binder_relevance name ->
  trans A = direct_cast_view declarations valid_instance raw_domain ->
  typing Σ Γ kind (tSort r) -> Raise Σ Γ kind (tSort sA) ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ) raw_domain
    ↦ Some (quote Γ kind) ->
  infer_casts declarations universes transparent valid_sort valid_instance guard
    (locals (Γ ,, vass name sA A)) raw_body ↦ Some (quote (Γ ,, vass name sA A) B) ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ)
    (Ast.tLambda name raw_domain raw_body) ↦ Some (quote Γ (tProd name sA sB A B)).
Proof.
  intros wfA relevant erased sorted raised ranA ranB.
  destruct (infer_sort_accepts_from_raise Γ _ kind r sA sorted wfA raised ranA)
    as [actual [_ [rel [_ exposed]]]].
  cbn [infer_casts]. unfold infer_lambda.
  eapply bind_some_accepts; [exact exposed|].
  rewrite rel, relevant, ReflectEq.eqb_refl. cbn beta.
  rewrite K.read_context_length, <- erased.
  eapply bind_some_accepts; [exact ranB|].
  change (p_ret (Some (K.encode (Ast.tProd name (K.syntax (quote Γ A))
    (K.syntax (K.abstract_binder (length (trans_local Γ))
      (K.read (S (length (trans_local Γ))) (trans B))))))) ↦ Some (quote Γ (tProd name sA sB A B))).
  rewrite K.abstract_binder_read.
  apply hasdef_ret.
Qed.

Lemma infer_at_lambda_accepts_from_subterms valid_sort valid_instance guard
    Γ size depth name A b sA B sB kind r :
  depth + size = length (trans_local Γ) ->
  wf_sort Σ sA -> relevance_of_sort sA = binder_relevance name ->
  typing Σ Γ kind (tSort r) -> Raise Σ Γ kind (tSort sA) ->
  infer_read valid_sort valid_instance guard Γ size depth (trans A) ↦ Some (quote Γ kind) ->
  infer_read valid_sort valid_instance guard (Γ ,, vass name sA A) size (S depth) (trans b)
    ↦ Some (quote (Γ ,, vass name sA A) B) ->
  infer_read valid_sort valid_instance guard Γ size depth (Ast.tLambda name (trans A) (trans b))
    ↦ Some (quote Γ (tProd name sA sB A B)).
Proof.
  intros lengths wfA relevant sorted raised ranA ranB.
  destruct (infer_sort_accepts_from_raise Γ _ kind r sA sorted wfA raised ranA)
    as [actual [_ [rel [_ exposed]]]].
  change (infer_lambda declarations universes transparent (locals Γ) name
    (K.open_binders size depth (K.read_at size depth (trans A)))
    (infer_read valid_sort valid_instance guard Γ size depth (trans A))
    (fun _ => infer_at declarations universes transparent valid_sort valid_instance guard size (S depth)
      (K.syntax (K.read_at size (S depth) (trans b)))
      (extend (locals Γ) name None (K.open_binders size depth (K.read_at size depth (trans A)))))
    ↦ Some (quote Γ (tProd name sA sB A B))).
  rewrite (opened_assumption Γ size depth name sA A lengths), K.open_binders_read, lengths.
  unfold infer_lambda.
  eapply bind_some_accepts; [exact exposed|].
  rewrite rel, relevant, ReflectEq.eqb_refl. cbn beta.
  eapply bind_some_accepts; [exact ranB|].
  rewrite K.read_context_length.
  change (p_ret (Some (K.encode (Ast.tProd name (K.syntax (quote Γ A))
    (K.syntax (K.abstract_binder (length (trans_local Γ))
      (K.read (S (length (trans_local Γ))) (trans B))))))) ↦ Some (quote Γ (tProd name sA sB A B))).
  rewrite K.abstract_binder_read. apply hasdef_ret.
Qed.

Lemma infer_casted_let_accepts_from_subterms valid_sort valid_instance guard
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
   
    Γ name raw_value raw_domain raw_body v A s B kind r V q :
  typing Σ Γ A (tSort s) -> relevance_of_sort s = binder_relevance name ->
  trans A = direct_cast_view declarations valid_instance raw_domain ->
  trans v = direct_cast_view declarations valid_instance raw_value ->
  typing Σ Γ kind (tSort r) -> Raise Σ Γ kind (tSort s) ->
  typing Σ Γ V (tSort q) -> Raise Σ Γ V A ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ) raw_domain
    ↦ Some (quote Γ kind) ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ) raw_value
    ↦ Some (quote Γ V) ->
  infer_casts declarations universes transparent valid_sort valid_instance guard
    (locals (Γ ,, vdef name s v A)) raw_body ↦ Some (quote (Γ ,, vdef name s v A) B) ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ)
    (Ast.tLetIn name raw_value raw_domain raw_body) ↦ Some (quote Γ (subst0 [v] B)).
Proof.
  intros sortedA relevant erasedA erasedV sortedK raisedK sortedV raisedV ranA ranV ranB.
  destruct (infer_sort_accepts_from_raise Γ _ kind r s sortedK
    (typing_wf_sort wfΣ sortedA) raisedK ranA) as [actual [_ [rel [_ exposed]]]].
  cbn [infer_casts]. unfold infer_let.
  eapply bind_some_accepts; [exact exposed|].
  rewrite rel, relevant, ReflectEq.eqb_refl. cbn beta.
  rewrite K.read_context_length, <- erasedA, <- erasedV.
  eapply bind_some_accepts.
  - exact (check_accepts_from_raise _ _ valid_instance_spec valid_sort_spec Γ _ V A q s sortedV sortedA raisedV ranV).
  - eapply bind_some_accepts; [exact ranB|].
    change (p_ret (Some (H.instantiate [quote Γ v] (K.abstract_binder (length (trans_local Γ))
      (K.read (S (length (trans_local Γ))) (trans B))))) ↦ Some (quote Γ (subst0 [v] B))).
    rewrite K.abstract_binder_read.
    assert (readback : H.instantiate [quote Γ v]
        (K.read_at (length (trans_local Γ)) 1 (trans B)) = quote Γ (subst0 [v] B)).
    { etransitivity; [exact (H.instantiate_read _ [trans v] (trans B))|].
      now rewrite trans_subst. }
    now rewrite readback; apply hasdef_ret.
Qed.

Lemma infer_at_let_accepts_from_subterms valid_sort valid_instance guard
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
   
    Γ size depth name v A s body B kind r V q :
  depth + size = length (trans_local Γ) ->
  typing Σ Γ A (tSort s) -> relevance_of_sort s = binder_relevance name ->
  typing Σ Γ kind (tSort r) -> Raise Σ Γ kind (tSort s) ->
  typing Σ Γ V (tSort q) -> Raise Σ Γ V A ->
  infer_read valid_sort valid_instance guard Γ size depth (trans A) ↦ Some (quote Γ kind) ->
  infer_read valid_sort valid_instance guard Γ size depth (trans v) ↦ Some (quote Γ V) ->
  infer_read valid_sort valid_instance guard (Γ ,, vdef name s v A) size (S depth) (trans body)
    ↦ Some (quote (Γ ,, vdef name s v A) B) ->
  infer_read valid_sort valid_instance guard Γ size depth
    (Ast.tLetIn name (trans v) (trans A) (trans body))
    ↦ Some (quote Γ (subst0 [v] B)).
Proof.
  intros lengths sortedA relevant sortedK raisedK sortedV raisedV ranA ranV ranB.
  destruct (infer_sort_accepts_from_raise Γ _ kind r s sortedK
    (typing_wf_sort wfΣ sortedA) raisedK ranA) as [actual [_ [rel [_ exposed]]]].
  change (infer_let declarations universes transparent valid_sort valid_instance (locals Γ) name
    (opened_read size depth (trans A)) (opened_read size depth (trans v))
    (infer_read valid_sort valid_instance guard Γ size depth (trans A))
    (infer_read valid_sort valid_instance guard Γ size depth (trans v))
    (fun _ => infer_at declarations universes transparent valid_sort valid_instance guard size (S depth)
      (K.syntax (K.read_at size (S depth) (trans body)))
      (extend (locals Γ) name (Some (opened_read size depth (trans v)))
        (opened_read size depth (trans A))))
    ↦ Some (quote Γ (subst0 [v] B))).
  rewrite (opened_definition Γ size depth name s v A lengths).
  unfold infer_let.
  eapply bind_some_accepts; [exact exposed|].
  rewrite rel, relevant, ReflectEq.eqb_refl. cbn beta.
  rewrite !K.open_binders_read, lengths.
  eapply bind_some_accepts.
  - exact (check_accepts_from_raise _ _ valid_instance_spec valid_sort_spec Γ _ V A q s sortedV sortedA raisedV ranV).
  - eapply bind_some_accepts; [exact ranB|].
    rewrite K.read_context_length.
    change (p_ret (Some (H.instantiate [quote Γ v] (K.abstract_binder (length (trans_local Γ))
      (K.read (S (length (trans_local Γ))) (trans B))))) ↦ Some (quote Γ (subst0 [v] B))).
    rewrite K.abstract_binder_read.
    assert (readback : H.instantiate [quote Γ v]
        (K.read_at (length (trans_local Γ)) 1 (trans B)) = quote Γ (subst0 [v] B)).
    { etransitivity; [exact (H.instantiate_read _ [trans v] (trans B))|].
      now rewrite trans_subst. }
    now rewrite readback; apply hasdef_ret.
Qed.

Lemma infer_casts_accepts_from_subterms valid_sort valid_instance guard
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
   
    Γ subject cast_kind target A s kind r B u :
  typing Σ Γ A (tSort s) ->
  typing Σ Γ kind (tSort r) -> Raise Σ Γ kind (tSort s) ->
  typing Σ Γ B (tSort u) -> Raise Σ Γ B A ->
  trans A = direct_cast_view declarations valid_instance target ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ) target
    ↦ Some (quote Γ kind) ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ) subject
    ↦ Some (quote Γ B) ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ)
    (Ast.tCast subject cast_kind target) ↦ Some (quote Γ A).
Proof.
  intros sorted sorted_kind raised sorted_body raised_body erased target_run subject_run.
  destruct (infer_sort_accepts_from_raise Γ _ kind r s sorted_kind
    (typing_wf_sort wfΣ sorted) raised target_run) as [actual [_ [_ [_ observed_sort]]]].
  cbn [infer_casts]. eapply bind_some_accepts; [exact observed_sort|].
  rewrite K.read_context_length, <- erased.
  eapply bind_some_accepts; [|apply hasdef_ret].
  exact (check_accepts_from_raise _ _ valid_instance_spec valid_sort_spec Γ _ B A u s sorted_body sorted raised_body subject_run).
Qed.

Local Lemma direct_projection_no_variance p md id cd pd md' id'
    (declared : declared_projection Σ p md id cd pd)
    (family : declared_inductive Σ p.(proj_ind) md' id') :
  ind_var p.(proj_ind) md' id' = None.
Proof.
  destruct declared as [[original _] [at_projection _]].
  destruct (declared_inductive_inj
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) original)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) family)) as [same_md same_id].
  subst md' id'.
  destruct (ind_var p.(proj_ind) md id) as [v|] eqn:variance; [|reflexivity].
  rewrite (PCUICCumulativitySpec.ind_movable_no_projs _ _ _
    (PCUICChainCollapse.ind_var_movable _ _ _ _ variance).1) in at_projection.
  destruct (proj_arg p); discriminate at_projection.
Qed.

Local Lemma infer_projection_accepts_from_receiver
    Γ p u args s c md id cd pd inferred X sx
    (declared : declared_projection Σ p md id cd pd) :
  typing Σ Γ c (tInd p.(proj_ind) u args) ->
  typing Σ Γ (tProj p u args s c) (subst0 (c :: List.rev args) pd.(proj_type)@[u]) ->
  typing Σ Γ (subst0 (c :: List.rev args) pd.(proj_type)@[u]) (tSort s) ->
  typing Σ Γ X (tSort sx) ->
  Raise Σ Γ X (tInd p.(proj_ind) u args) ->
  inferred ↦ Some (quote Γ X) ->
  exists result,
    infer_projection declarations universes transparent (locals Γ) p (quote Γ c) inferred
      ↦ Some (quote Γ result) /\
    ∥ typing Σ Γ result (tSort s) × Raise Σ Γ result (subst0 (c :: List.rev args) pd.(proj_type)@[u]) ∥.
Proof.
  intros typedc typed sorted sortedX raised observed.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typedc) as [si sortedI].
  pose proof (cXI := PCUICArityRaise.raise_ind_chain wfΣ hNorm hInj sortedI raised).
  pose proof (sortX := type_Sort _ _ sx (typing_wf_local sortedX) (typing_wf_sort wfΣ sortedX)).
  destruct (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_head_from_certificates certificates leaf_guard
      Γ X (tSort sx) (Sort.super sx) sortedX sortX
      ltac:(destruct sx; reflexivity)) as [[H' [exposed [converted normal]]]].
  pose proof (typedH := snd (conv_typing wfΣ _ _ _ _ converted)).
  pose proof (cIC := chain_trans (chain_sym cXI)
    (chain_trans (chain_cons (sx; converted) (chain_nil Σ Γ H')) (lift_core_chain typedH))).
  destruct (lift_core_typing typedH) as [sc typedC].
  destruct (PCUICErasureNormalDeterminism.whnf_lift_core normal) as [whC flat].
  pose proof (agree := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj sortedI
    (TypingCertificates.dn_whnf_ind Σ Γ p.(proj_ind) u args) whC cIC).
  depelim agree.
  2: { exfalso.
       match goal with e : lift_core (tInd _ _ _) = tInd _ _ _ |- _ =>
         cbn [lift_core] in e; injection e as <- <- <- end.
       pose proof (direct_projection_no_variance _ _ _ _ _ _ _ declared d).
       congruence. }
  lazymatch goal with h : context [lift_core (lift_core H')] |- _ => rename h into convIC end.
  rewrite (PCUICErasureNormalDeterminism.not_up_core
    ltac:(eapply PCUICErasureNormalDeterminism.not_up_of_type; eassumption)) in convIC.
  cbn [lift_core] in convIC.
  destruct (type_ctor_inj_ind_left hInj Γ p.(proj_ind) u args _ si sc _
    (TypingCertificates.dn_whnf_ind Σ Γ p.(proj_ind) u args) whC sortedI typedC convIC)
    as [ordinary|movable].
  2: { exfalso. destruct movable as (v & bs & md' & id' & variance & family & mask & _).
       pose proof (direct_projection_no_variance _ _ _ _ _ _ _ declared family).
       congruence. }
  destruct ordinary as [v [bs [md' [id' [shape [family [cons [cons' [instances arguments]]]]]]]]].
  pose proof (receiver := PCUICChainCollapse.chain_retype wfΣ cIC typedc).
  rewrite shape in receiver.
  destruct (PCUICProjectionRetyping.projection_retyping_sorted wfΣ hNorm hInj typed sorted declared receiver)
    as [retyped sortedB].
  rewrite <- (UntypedCompletenessSteps.trans_lift_core H'), shape in exposed.
  assert (count : length args = md.(ind_npars)).
  { destruct (inversion_tProj typed) as [md0 [id0 [cd0 [pd0 [declared0 [_ [_ [count0 _]]]]]]]].
    destruct (PCUICAnnotatedProjection.annotated_projection_unique (wfΣ := wfΣ) declared declared0)
      as [-> _]. exact count0. }
  assert (count' : length bs = md.(ind_npars)).
  { assert (sizes : length args = length bs)
      by (clear -arguments; induction arguments; cbn; congruence).
    lia. }
  exists (subst0 (c :: List.rev bs) pd.(proj_type)@[v]). split.
  - unfold infer_projection.
    eapply bind_some_accepts; [exact observed|].
    rewrite K.read_context_length, trans_local_length.
    eapply hasdef_bind.
    + exact exposed.
    + rewrite projection_result_read.
      rewrite (direct_projection_result_complete (completed_direct_environment_contract wfΣ declarations translated) _ _ _ _ _ _ _ _ declared count').
      cbn [option_map]. rewrite <- trans_local_length. apply hasdef_ret.
  - constructor. split; [exact sortedB|].
    exact (PCUICArityRaise.raise_chain_left Σ (typing_unique wfΣ _ _ _ _ retyped typed)
      (PCUICArityRaise.raise_refl Σ Γ _)).
Qed.

Lemma infer_casted_projection_accepts_from_subterms valid_sort valid_instance guard
    Γ p u args s c md id cd pd raw X sx
    (declared : declared_projection Σ p md id cd pd) :
  typing Σ Γ c (tInd p.(proj_ind) u args) ->
  typing Σ Γ (tProj p u args s c) (subst0 (c :: List.rev args) pd.(proj_type)@[u]) ->
  typing Σ Γ (subst0 (c :: List.rev args) pd.(proj_type)@[u]) (tSort s) ->
  typing Σ Γ X (tSort sx) ->
  Raise Σ Γ X (tInd p.(proj_ind) u args) ->
  trans c = direct_cast_view declarations valid_instance raw ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ) raw ↦
    Some (quote Γ X) ->
  exists result,
    infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ)
      (Ast.tProj p raw) ↦ Some (quote Γ result) /\
    ∥ typing Σ Γ result (tSort s) × Raise Σ Γ result (subst0 (c :: List.rev args) pd.(proj_type)@[u]) ∥.
Proof.
  intros typedc typed sorted sortedX raised erased observed.
  cbn [infer_casts]. rewrite K.read_context_length, <- erased.
  exact (infer_projection_accepts_from_receiver _ _ _ _ _ _ _ _ _ _ _ _ _ declared
    typedc typed sorted sortedX raised observed).
Qed.

Lemma infer_at_projection_accepts_from_subterms valid_sort valid_instance guard
    Γ size depth p u args s c md id cd pd X sx
    (declared : declared_projection Σ p md id cd pd) :
  depth + size = length (trans_local Γ) ->
  typing Σ Γ c (tInd p.(proj_ind) u args) ->
  typing Σ Γ (tProj p u args s c) (subst0 (c :: List.rev args) pd.(proj_type)@[u]) ->
  typing Σ Γ (subst0 (c :: List.rev args) pd.(proj_type)@[u]) (tSort s) ->
  typing Σ Γ X (tSort sx) ->
  Raise Σ Γ X (tInd p.(proj_ind) u args) ->
  infer_read valid_sort valid_instance guard Γ size depth (trans c) ↦ Some (quote Γ X) ->
  exists result,
    infer_read valid_sort valid_instance guard Γ size depth (Ast.tProj p (trans c))
      ↦ Some (quote Γ result) /\
    ∥ typing Σ Γ result (tSort s) × Raise Σ Γ result (subst0 (c :: List.rev args) pd.(proj_type)@[u]) ∥.
Proof.
  intros lengths typedc typed sorted sortedX raised observed.
  change (exists result, infer_projection declarations universes transparent (locals Γ) p
    (opened_read size depth (trans c)) (infer_read valid_sort valid_instance guard Γ size depth (trans c))
    ↦ Some (quote Γ result) /\
    ∥ typing Σ Γ result (tSort s) × Raise Σ Γ result (subst0 (c :: List.rev args) pd.(proj_type)@[u]) ∥).
  rewrite K.open_binders_read, lengths.
  exact (infer_projection_accepts_from_receiver _ _ _ _ _ _ _ _ _ _ _ _ _ declared
    typedc typed sorted sortedX raised observed).
Qed.

Local Lemma check_recursive_types_accepts Γ (defs : mfixpoint) inputs :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  Forall2 (fun d input => exists A r, ∥ typing Σ Γ A (tSort r) × Raise Σ Γ A (tSort d.(dsort)) ∥ /\
    input ↦ Some (quote Γ A)) defs inputs ->
  check_recursive_types declarations universes transparent (locals Γ)
    (read_signatures Γ (map template_erased_definition defs)) inputs ↦ Some tt.
Proof.
  intros types ready. induction ready as [|d input defs inputs [A [r [[witness] observed]]] ready earlier].
  - apply hasdef_ret.
  - inversion types as [|? ? declared types']; subst.
    pose proof (sorted := recursive_declaration_type declared).
    pose proof (relevance := recursive_declaration_relevance declared).
    destruct witness as [sortedA raised].
    destruct (infer_sort_accepts_from_raise Γ input A r d.(dsort)
      sortedA (typing_wf_sort wfΣ sorted) raised observed)
      as [actual [_ [same [_ exposed]]]].
    cbn [map read_signatures check_recursive_types].
    eapply bind_some_accepts; [exact exposed|].
    change ((if ReflectEq.eqb (relevance_of_sort actual) d.(dname).(binder_relevance)
      then check_recursive_types declarations universes transparent (locals Γ)
        (read_signatures Γ (map template_erased_definition defs)) inputs
      else p_ret None) ↦ Some tt).
    rewrite same, <- relevance, ReflectEq.eqb_refl. now apply earlier.
Qed.

Local Lemma check_recursive_bodies_accepts valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ Ξ (defs : mfixpoint) inputs :
  wf_local Σ (Γ ,,, Ξ) ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  Forall2 (fun d input => exists A r, ∥ typing Σ (Γ ,,, Ξ) A (tSort r) ×
    Raise Σ (Γ ,,, Ξ) A (lift0 (length Ξ) d.(dtype)) ∥ /\
    input ↦ Some (quote (Γ ,,, Ξ) A)) defs inputs ->
  check_recursive_bodies declarations universes transparent valid_sort valid_instance (locals (Γ ,,, Ξ))
    (length Γ) (length Ξ) (read_signatures Γ (map template_erased_definition defs)) inputs ↦ Some tt.
Proof.
  intros wfΞ types ready.
  induction ready as [|d input defs inputs [A [r [[witness] observed]]] ready earlier].
  - apply hasdef_ret.
  - inversion types as [|? ? declared types']; subst.
    pose proof (sorted := recursive_lifted_type wfΣ wfΞ declared).
    destruct witness as [sortedA raised].
    cbn [map read_signatures check_recursive_bodies].
    change (bind_some (check declarations universes transparent valid_sort valid_instance (locals (Γ ,,, Ξ)) input
      (K.weaken (length Γ) (length Ξ) (K.read (length (trans_local Γ)) (trans d.(dtype)))))
      (fun _ => check_recursive_bodies declarations universes transparent valid_sort valid_instance (locals (Γ ,,, Ξ))
        (length Γ) (length Ξ) (read_signatures Γ (map template_erased_definition defs)) inputs) ↦ Some tt).
    rewrite trans_local_length, K.weaken_read_encoded, <- trans_lift.
    assert (len : length (Γ ,,, Ξ) = length Ξ + length Γ) by (unfold app_context; rewrite length_app; lia).
    rewrite <- len, <- (trans_local_length (Γ ,,, Ξ)).
    eapply bind_some_accepts.
    + exact (check_accepts_from_raise _ _ valid_instance_spec valid_sort_spec _ input _ _ _ _ sortedA sorted raised observed).
    + now apply earlier.
Qed.

Lemma infer_recursive_accepts_from_subterms valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ (defs : mfixpoint) index d
    guard is_cofix types (bodies : K.context -> list (partial (option K.term))) :
  nth_error defs index = Some d ->
  guard is_cofix (trans_local Γ) (map template_erased_definition defs) = true ->
  wf_local Σ (Γ ,,, fix_context defs) ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  Forall2 (fun d input => exists A r, ∥ typing Σ Γ A (tSort r) × Raise Σ Γ A (tSort d.(dsort)) ∥ /\
    input ↦ Some (quote Γ A)) defs types ->
  Forall2 (fun d input => exists A r, ∥ typing Σ (Γ ,,, fix_context defs) A (tSort r) ×
    Raise Σ (Γ ,,, fix_context defs) A (lift0 (length defs) d.(dtype)) ∥ /\
    input ↦ Some (quote (Γ ,,, fix_context defs) A)) defs (bodies (locals (Γ ,,, fix_context defs))) ->
  infer_recursive declarations universes transparent valid_sort valid_instance guard (locals Γ) is_cofix
    (read_signatures Γ (map template_erased_definition defs))
    (map template_erased_definition defs) index types
    (bodies (K.recursive_context (locals Γ) (read_signatures Γ (map template_erased_definition defs))))
    ↦ Some (quote Γ d.(dtype)).
Proof.
  intros selected guarded wfΞ decl_types type_inputs body_inputs.
  assert (scope : K.recursive_context (locals Γ) (read_signatures Γ (map template_erased_definition defs)) =
      locals (Γ ,,, fix_context defs)).
  { unfold read_signatures. rewrite K.recursive_context_read, <- trans_fix_context.
    unfold trans_local, app_context. now rewrite map_app. }
  assert (len : length (fix_context defs) = length defs).
  { unfold fix_context. now rewrite length_rev, MRList.mapi_length. }
  unfold infer_recursive. eapply bind_some_accepts.
  - now apply check_recursive_types_accepts.
  - rewrite scope, K.read_context_length, trans_local_length.
    assert (signatures : length (read_signatures Γ (map template_erased_definition defs)) = length defs).
    { unfold read_signatures. now rewrite !length_map. }
    rewrite signatures, <- len. rewrite <- len in body_inputs.
    eapply bind_some_accepts.
    + now apply check_recursive_bodies_accepts.
    + unfold finish_recursive. rewrite K.close_read_context, guarded.
      unfold read_signatures. rewrite !nth_error_map, selected.
      cbn [option_map TemplateBasicAst.dtype template_erased_definition TemplateBasicAst.map_def].
      rewrite trans_local_length. apply hasdef_ret.
Qed.

Lemma infer_casted_recursive_accepts_from_subterms valid_sort valid_instance guard
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ
    is_cofix original (defs : mfixpoint) index selected :
  map (TemplateBasicAst.map_def (direct_cast_view declarations valid_instance)
    (direct_cast_view declarations valid_instance)) original = map template_erased_definition defs ->
  nth_error defs index = Some selected ->
  guard is_cofix (trans_local Γ) (map template_erased_definition defs) = true ->
  wf_local Σ (Γ ,,, fix_context defs) ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  Forall2 (fun d raw => exists A r, ∥ typing Σ Γ A (tSort r) × Raise Σ Γ A (tSort d.(dsort)) ∥ /\
    infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ)
      raw.(TemplateBasicAst.dtype) ↦ Some (quote Γ A)) defs original ->
  Forall2 (fun d raw => exists A r, ∥ typing Σ (Γ ,,, fix_context defs) A (tSort r) ×
    Raise Σ (Γ ,,, fix_context defs) A (lift0 (length defs) d.(dtype)) ∥ /\
    infer_casts declarations universes transparent valid_sort valid_instance guard
      (locals (Γ ,,, fix_context defs)) raw.(TemplateBasicAst.dbody)
      ↦ Some (quote (Γ ,,, fix_context defs) A)) defs original ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ)
    (if is_cofix then Ast.tCoFix original index else Ast.tFix original index)
    ↦ Some (quote Γ selected.(dtype)).
Proof.
  intros erased selected_def guarded wfΞ decl_types type_inputs body_inputs.
  pose (read_types := fun d : TemplateBasicAst.def Ast.term =>
    infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ)
      d.(TemplateBasicAst.dtype)).
  pose (read_bodies := fun inner (d : TemplateBasicAst.def Ast.term) =>
    infer_casts declarations universes transparent valid_sort valid_instance guard inner
      d.(TemplateBasicAst.dbody)).
  assert (types : Forall2 (fun (d : def sort term) input => exists A r,
      ∥ typing Σ Γ A (tSort r) × Raise Σ Γ A (tSort d.(dsort)) ∥ /\
      input ↦ Some (quote Γ A)) defs (map read_types original)).
  { clear -type_inputs. induction type_inputs; cbn [map]; constructor; assumption. }
  assert (bodies : Forall2 (fun (d : def sort term) input => exists A r,
      ∥ typing Σ (Γ ,,, fix_context defs) A (tSort r) ×
        Raise Σ (Γ ,,, fix_context defs) A (lift0 (length defs) d.(dtype)) ∥ /\
      input ↦ Some (quote (Γ ,,, fix_context defs) A))
      defs (map (read_bodies (locals (Γ ,,, fix_context defs))) original)).
  { exact (proj2 (All_Forall.Forall2_map_right _ _ _ _) body_inputs). }
  destruct is_cofix;
    cbn [infer_casts]; rewrite K.read_context_length, erased;
    fold (read_signatures Γ (map template_erased_definition defs));
    apply (infer_recursive_accepts_from_subterms _ _ valid_instance_spec valid_sort_spec Γ defs index selected guard _
      (map read_types original) (fun inner => map (read_bodies inner) original)
      selected_def guarded wfΞ decl_types types bodies).
Qed.

Lemma infer_at_recursive_accepts_from_subterms valid_sort valid_instance guard
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ size depth
    is_cofix (defs : mfixpoint) index selected :
  depth + size = length (trans_local Γ) ->
  nth_error defs index = Some selected ->
  guard is_cofix (trans_local Γ) (map template_erased_definition defs) = true ->
  wf_local Σ (Γ ,,, fix_context defs) ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  Forall (fun d => exists A r,
    ∥ typing Σ Γ A (tSort r) × Raise Σ Γ A (tSort d.(dsort)) ∥ /\
    infer_read valid_sort valid_instance guard Γ size depth (trans d.(dtype)) ↦ Some (quote Γ A)) defs ->
  Forall (fun d => exists A r,
    ∥ typing Σ (Γ ,,, fix_context defs) A (tSort r) ×
      Raise Σ (Γ ,,, fix_context defs) A (lift0 (length defs) d.(dtype)) ∥ /\
    infer_read valid_sort valid_instance guard (Γ ,,, fix_context defs) size (length defs + depth)
      (trans d.(dbody)) ↦ Some (quote (Γ ,,, fix_context defs) A)) defs ->
  infer_read valid_sort valid_instance guard Γ size depth
    (if is_cofix then trans (tCoFix defs index) else trans (tFix defs index))
    ↦ Some (quote Γ selected.(dtype)).
Proof.
  intros lengths selected_def guarded wfΞ decl_types type_ready body_ready.
  set (raw := map template_erased_definition defs).
  pose (read_types := fun d : TemplateBasicAst.def Ast.term =>
    infer_read valid_sort valid_instance guard Γ size depth d.(TemplateBasicAst.dtype)).
  pose (read_bodies := fun inner (d : TemplateBasicAst.def Ast.term) =>
    infer_at declarations universes transparent valid_sort valid_instance guard size (length defs + depth)
      (K.syntax (K.read_at size (length defs + depth) d.(TemplateBasicAst.dbody))) inner).
  assert (types : Forall2 (fun (d : def sort term) input => exists A r,
      ∥ typing Σ Γ A (tSort r) × Raise Σ Γ A (tSort d.(dsort)) ∥ /\
      input ↦ Some (quote Γ A)) defs (map read_types raw)).
  { unfold raw, read_types. rewrite map_map. clear -type_ready.
    induction type_ready; cbn [map].
    - apply Forall2_nil.
    - apply Forall2_cons; assumption. }
  assert (bodies : Forall2 (fun (d : def sort term) input => exists A r,
      ∥ typing Σ (Γ ,,, fix_context defs) A (tSort r) ×
        Raise Σ (Γ ,,, fix_context defs) A (lift0 (length defs) d.(dtype)) ∥ /\
      input ↦ Some (quote (Γ ,,, fix_context defs) A))
      defs (map (read_bodies (locals (Γ ,,, fix_context defs))) raw)).
  { unfold raw, read_bodies. rewrite map_map.
    remember (Γ ,,, fix_context defs) as inner in *.
    remember (length defs) as block_size in *.
    clear -body_ready.
    induction body_ready; cbn [map].
    - apply Forall2_nil.
    - apply Forall2_cons; assumption. }
  assert (raw_length : length raw = length defs) by (unfold raw; apply length_map).
  assert (shape : (if is_cofix then trans (tCoFix defs index) else trans (tFix defs index)) =
    (if is_cofix then Ast.tCoFix raw index else Ast.tFix raw index))
    by (destruct is_cofix; reflexivity).
  rewrite shape.
  destruct is_cofix;
    cbn [K.read_at K.syntax K.map_free_shared syntax_equal K.map_free K.map_free_step infer_at];
    rewrite (opened_recursive_read Γ size depth raw lengths), guard_definitions_read, !map_map, length_map, raw_length;
    fold (read_signatures Γ raw);
    apply (infer_recursive_accepts_from_subterms _ _ valid_instance_spec valid_sort_spec Γ defs index selected guard _
      (map read_types raw) (fun inner => map (read_bodies inner) raw)
      selected_def guarded wfΞ decl_types types bodies).
Qed.

Local Definition case_branch_ready Γ p (br : branch term) input :=
  input.1 = forget_types br.(bcontext) /\
  exists T s,
    ∥ typing Σ (Γ ,,, inst_case_branch_context p br) T (tSort s) ×
      (forall B, typing Σ (Γ ,,, inst_case_branch_context p br) br.(bbody) B ->
        Raise Σ (Γ ,,, inst_case_branch_context p br) T B) ∥ /\
    input.2 (locals (Γ ,,, inst_case_branch_context p br))
      ↦ Some (quote (Γ ,,, inst_case_branch_context p br) T).

Local Lemma infer_case_branches_accept valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ ci md id rawmd rawid p cds brs inputs k
    (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
      (case_predicate_context ci.(ci_ind) md id p))
    (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
    (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) (length md.(ind_bodies)) (length md.(ind_params))
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
    (declared : Alli (fun i cd => declared_constructor Σ (ci.(ci_ind), i) md id cd) k cds)
    (shapes : All2 wf_branch cds brs)
    (typed : All2i (metadata_branch_condition (Σ := Σ) Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) k cds brs)
    (accepted : Forall2 (case_branch_ready Γ p) brs inputs) :
  check_case_branches declarations universes transparent valid_sort valid_instance (locals Γ) ci rawmd rawid
    (Ast.map_predicate_k Datatypes.id (K.map_free (K.name_index (length (trans_local Γ)))) 0
      (template_erased_predicate p)) k
    (map (trans_constructor_body ci.(ci_ind).(inductive_mind) (length md.(ind_bodies)) (length md.(ind_params))
      (Instance.of_level_instance (abstract_instance md.(ind_universes)))) cds)
    inputs ↦ Some tt.
Proof.
  induction typed as [k|k cd br cds brs [cache [wfBr [typedbr sorted]]] tail ih]
    in inputs, declared, shapes, accepted |- *.
  - depelim accepted. apply hasdef_ret.
  - depelim accepted. depelim declared. depelim shapes.
    lazymatch goal with H : case_branch_ready _ _ _ _ |- _ =>
      destruct H as [names [T [s [[ready] observed]]]] end.
    destruct ready as [sortedT raised].
    destruct y as [raw infer_with_policy]. cbn [fst snd] in names, observed. subst raw.
    cbn [check_case_branches map]. unfold forget_types.
    rewrite (TemplateDirectCheckCompleteness.direct_branch_names_complete ci md cd br w).
    rewrite K.read_context_length, H.case_branch_type_read.
    pose proof (computed := template_case_branch_application wfΣ d side block body cache).
    rewrite computed. cbn [option_map].
    rewrite encoded_extension, H.read_telescope_length.
    rewrite case_branch_type_fst, (case_branch_context_eq (p := p) cache) in typedbr, sorted.
    set (Δ := inst_case_branch_context p br) in *.
    set (B := (case_branch_type ci.(ci_ind) md id p br
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2) in *.
    rewrite (trans_local_length Δ).
    assert (len : length Δ + length (trans_local Γ) = length (trans_local (Γ ,,, Δ))).
    { rewrite !trans_local_length. unfold app_context. symmetry. apply length_app. }
    change (bind_some (check declarations universes transparent valid_sort valid_instance (locals (Γ ,,, Δ))
        (infer_with_policy (locals (Γ ,,, Δ)))
        (K.open_binders (length (trans_local Γ)) (length Δ)
          (K.read_at (length (trans_local Γ)) (length Δ) (trans B))))
      (fun _ => check_case_branches declarations universes transparent valid_sort valid_instance (locals Γ) ci rawmd rawid
        (Ast.map_predicate_k Datatypes.id (K.map_free (K.name_index (length (trans_local Γ)))) 0
          (template_erased_predicate p)) (S k)
        (map (trans_constructor_body ci.(ci_ind).(inductive_mind) (length md.(ind_bodies)) (length md.(ind_params))
          (Instance.of_level_instance (abstract_instance md.(ind_universes)))) cds)
        l') ↦ Some tt).
    rewrite K.open_binders_read, len.
    eapply bind_some_accepts.
    + exact (check_accepts_from_raise _ _ valid_instance_spec valid_sort_spec _ (infer_with_policy (locals (Γ ,,, Δ))) _ _ _ _ sortedT sorted (raised _ typedbr) observed).
    + exact (ih _ declared shapes accepted).
Qed.

Lemma infer_indexed_case_accepts_from_subterms valid_instance valid_sort
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ ci p c brs md id
    params indices motive scrutinee branches T r U t
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
      (case_predicate_context ci.(ci_ind) md id p))
    (returns : Σ ⨾ Γ ,,, case_predicate_context ci.(ci_ind) md id p ⊢ p.(preturn) : tSort p.(psort))
    (typedc : Σ ⨾ Γ ⊢ c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    (typedbrs : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) brs)
    (valid : valid_instance md.(ind_universes) p.(puinst) = true)
    (args_ready : Forall2 (accepted_argument valid_sort valid_instance Γ) (p.(pparams) ++ p.(pindices)) (params ++ indices))
    (sorted_motive : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) T (tSort r))
    (raised_motive : Raise Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) T (tSort p.(psort)))
    (motive_ready : motive (locals (Γ ,,, case_predicate_context ci.(ci_ind) md id p))
      ↦ Some (quote (Γ ,,, case_predicate_context ci.(ci_ind) md id p) T))
    (sorted_scrutinee : typing Σ Γ U (tSort t))
    (raised_scrutinee : Raise Σ Γ U (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (scrutinee_ready : scrutinee ↦ Some (quote Γ U))
    (branches_ready : Forall2 (case_branch_ready Γ p) brs branches) :
  infer_case declarations universes transparent valid_sort valid_instance (locals Γ) ci
    (Ast.map_predicate_k Datatypes.id (K.map_free (K.name_index (length (trans_local Γ)))) 0
      (template_erased_predicate p)) (K.syntax (quote Γ c))
    params indices motive scrutinee branches ↦
    Some (quote Γ (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c)).
Proof.
  destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup]]].
  pose proof side as side0.
  destruct side0 as [npars pred consistent wfPred cache elimination rel typedargs finite eta unused unused'].
  pose proof (wfΓ := typing_wf_local typedc).
  rewrite <- (direct_translated_universes _ _ _ block) in valid.
  unfold infer_case. cbn [Ast.map_predicate_k template_erased_predicate Ast.pinvert Ast.pparams Ast.puinst Ast.pcontext].
  unfold Datatypes.id.
  rewrite lookup, valid, (template_translated_npars _ _ _ block), !length_map, (proj1 pred), Nat.eqb_refl.
  rewrite (TemplateDirectCheckCompleteness.direct_predicate_names_complete ci md id rawid p Sort.type0 body pred).
  cbn [andb].
  eapply bind_some_accepts.
  - rewrite (template_inductive_telescope_trans _ _ _ _ _ _ block body).
    apply (check_telescope_accepts _ _ Γ (List.rev (ind_telescope md id p.(puinst))) [] (p.(pparams) ++ p.(pindices))).
    + rewrite subst_telescope_empty, List.rev_involutive.
      exact (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared consistent).1.
    + now rewrite subst_telescope_empty.
    + exact args_ready.
  - rewrite K.read_context_length, H.case_predicate_read.
    rewrite (template_predicate_context_source wfΣ declared side block body).
    cbn [option_map]. rewrite encoded_extension.
    destruct (infer_sort_accepts_from_raise _ _ _ _ _ sorted_motive (typing_wf_sort wfΣ returns)
      raised_motive motive_ready) as [s [le [_ [_ exposed]]]].
    eapply bind_some_accepts; [exact exposed|].
    assert (shape : direct_case_shape ci rawmd rawid
      (Ast.map_predicate_k Datatypes.id (K.map_free (K.name_index (length (trans_local Γ)))) 0
        (template_erased_predicate p)) s = true).
    { pose proof (original := TemplateDirectCheckCompleteness.direct_case_shape_complete
        Γ ci md id rawmd rawid p s block body side le).
      unfold direct_case_shape in *. cbn [Ast.map_predicate_k Ast.pparams Ast.pcontext Ast.puinst].
      now rewrite length_map. }
    cbn [Ast.map_predicate_k template_erased_predicate] in shape. unfold Datatypes.id in shape. rewrite shape.
    eapply bind_some_accepts.
    + assert (expected : K.encode (Ast.mkApps (Ast.tInd ci.(ci_ind) p.(puinst))
        (map (K.map_free (K.name_index (length (trans_local Γ))) 0) (map trans p.(pparams)) ++
         map (K.map_free (K.name_index (length (trans_local Γ))) 0) (map trans p.(pindices)))) =
        quote Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))).
      { unfold K.read, K.read_at, K.map_free_shared, syntax_equal.
        cbn [trans]. now rewrite H.map_free_mkApps, !map_app. }
      rewrite expected.
      eapply (check_accepts_from_raise _ _ valid_instance_spec valid_sort_spec); [exact sorted_scrutinee| |exact raised_scrutinee|exact scrutinee_ready].
      exact (type_Ind Σ Γ ci.(ci_ind) p.(puinst) _ md id wfΓ declared consistent typedargs).
    + eapply bind_some_accepts.
      * rewrite (template_translated_inductive_constructors _ _ _ _ _ _ body).
        destruct typedbrs as [shapes typedbrs].
        eapply infer_case_branches_accept; try eassumption.
        -- apply forall_nth_error_Alli. intros i cd found. split; assumption.
        -- exact (Forall2_All2 _ _ shapes (fun _ _ shape => shape)).
      * change (p_ret (option_map K.encode
          (H.case_motive_application (length (trans_local Γ)) ci rawmd rawid
            (Ast.map_predicate_k Datatypes.id (K.map_free (K.name_index (length (trans_local Γ)))) 0
              (template_erased_predicate p))
            (map (K.map_free (K.name_index (length (trans_local Γ))) 0) (map trans p.(pindices)))
            ((K.map_free (K.name_index (length (trans_local Γ))) 0) (trans c))))
          ↦ Some (quote Γ (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c))).
        rewrite H.case_motive_application_read.
        rewrite (template_case_motive_application wfΣ declared typedc side block body).
        apply hasdef_ret.
Qed.

Lemma infer_casted_case_accepts_from_subterms valid_sort valid_instance guard
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ ci
    raw_predicate raw_scrutinee raw_branches raw_indices p c brs md id T r U t
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
      (case_predicate_context ci.(ci_ind) md id p))
    (returns : Σ ⨾ Γ ,,, case_predicate_context ci.(ci_ind) md id p ⊢ p.(preturn) : tSort p.(psort))
    (typedc : Σ ⨾ Γ ⊢ c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    (typedbrs : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) brs)
    (valid : valid_instance md.(ind_universes) p.(puinst) = true) :
  Ast.map_predicate Datatypes.id (direct_cast_view declarations valid_instance)
    (direct_cast_view declarations valid_instance) raw_predicate = template_erased_predicate p ->
  raw_predicate.(Ast.pinvert) = Some raw_indices ->
  direct_cast_view declarations valid_instance raw_scrutinee = trans c ->
  Forall2 (original_argument_ready valid_sort valid_instance guard Γ)
    p.(pparams) raw_predicate.(Ast.pparams) ->
  Forall2 (original_argument_ready valid_sort valid_instance guard Γ) p.(pindices) raw_indices ->
  typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) T (tSort r) ->
  Raise Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) T (tSort p.(psort)) ->
  infer_casts declarations universes transparent valid_sort valid_instance guard
    (locals (Γ ,,, case_predicate_context ci.(ci_ind) md id p)) raw_predicate.(Ast.preturn)
    ↦ Some (quote (Γ ,,, case_predicate_context ci.(ci_ind) md id p) T) ->
  typing Σ Γ U (tSort t) ->
  Raise Σ Γ U (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ) raw_scrutinee
    ↦ Some (quote Γ U) ->
  Forall2 (case_branch_ready Γ p) brs
    (map (fun br => (br.(Ast.bcontext), fun inner =>
      infer_casts declarations universes transparent valid_sort valid_instance guard inner br.(Ast.bbody)))
      raw_branches) ->
  infer_casts declarations universes transparent valid_sort valid_instance guard (locals Γ)
    (Ast.tCase ci raw_predicate raw_scrutinee raw_branches) ↦
    Some (quote Γ (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c)).
Proof.
  intros pred_view stored receiver_view params indices motive_sorted motive_raise motive
    receiver_sorted receiver_raise receiver branches.
  cbn [infer_casts].
  rewrite K.read_context_length, pred_view, stored, receiver_view.
  eapply infer_indexed_case_accepts_from_subterms; try eassumption.
  pose proof (params_ready := original_arguments_accept valid_sort valid_instance guard valid_instance_spec valid_sort_spec Γ _ _ params).
  pose proof (indices_ready := original_arguments_accept valid_sort valid_instance guard valid_instance_spec valid_sort_spec Γ _ _ indices).
  unfold original_argument_inputs in params_ready, indices_ready.
  rewrite K.read_context_length in params_ready, indices_ready.
  now apply Forall2_app.
Qed.

Lemma infer_at_case_accepts_from_subterms valid_sort valid_instance guard
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ size depth ci
    p c brs md id T r U t
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
      (case_predicate_context ci.(ci_ind) md id p))
    (returns : Σ ⨾ Γ ,,, case_predicate_context ci.(ci_ind) md id p ⊢ p.(preturn) : tSort p.(psort))
    (typedc : Σ ⨾ Γ ⊢ c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    (typedbrs : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) brs)
    (valid : valid_instance md.(ind_universes) p.(puinst) = true) :
  depth + size = length (trans_local Γ) ->
  Forall2 (accepted_argument valid_sort valid_instance Γ) p.(pparams)
    (read_inputs valid_sort valid_instance guard Γ size depth (map trans p.(pparams))) ->
  Forall2 (accepted_argument valid_sort valid_instance Γ) p.(pindices)
    (read_inputs valid_sort valid_instance guard Γ size depth (map trans p.(pindices))) ->
  typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) T (tSort r) ->
  Raise Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) T (tSort p.(psort)) ->
  infer_read valid_sort valid_instance guard (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    size (length p.(pcontext) + depth) (trans p.(preturn))
    ↦ Some (quote (Γ ,,, case_predicate_context ci.(ci_ind) md id p) T) ->
  typing Σ Γ U (tSort t) ->
  Raise Σ Γ U (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  infer_read valid_sort valid_instance guard Γ size depth (trans c) ↦ Some (quote Γ U) ->
  Forall2 (case_branch_ready Γ p) brs
    (map (fun br => (forget_types br.(bcontext), fun inner =>
      let inner_depth := length br.(bcontext) + depth in
      infer_at declarations universes transparent valid_sort valid_instance guard size inner_depth
        (K.syntax (K.read_at size inner_depth (trans br.(bbody)))) inner)) brs) ->
  infer_read valid_sort valid_instance guard Γ size depth (trans (tCase ci p c brs))
    ↦ Some (quote Γ (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c)).
Proof.
  intros lengths params indices motive_sorted motive_raise motive receiver_sorted receiver_raise receiver branches.
  change (infer_read valid_sort valid_instance guard Γ size depth
    (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs))
    ↦ Some (quote Γ (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c))).
  cbn [K.read_at K.syntax K.map_free_shared syntax_equal K.map_free K.map_free_step infer_at].
  rewrite open_case_predicate_read.
  cbn [Ast.map_predicate_k template_erased_predicate Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn option_map].
  rewrite !map_map.
  cbn [Ast.map_branch Ast.bcontext Ast.bbody].
  unfold template_erased_branch, forget_types.
  cbn [Ast.bcontext Ast.bbody].
  rewrite !length_map.
  rewrite map_map in params, indices.
  assert (branch_inputs :
    map (fun br : branch term => (map decl_name br.(bcontext), fun inner =>
      let inner_depth := length (map decl_name br.(bcontext)) + depth in
      infer_at declarations universes transparent valid_sort valid_instance guard size inner_depth
        (K.syntax (K.read_at size inner_depth (trans br.(bbody)))) inner)) brs =
    map (fun br : branch term => (forget_types br.(bcontext), fun inner =>
      let inner_depth := length br.(bcontext) + depth in
      infer_at declarations universes transparent valid_sort valid_instance guard size inner_depth
        (K.syntax (K.read_at size inner_depth (trans br.(bbody)))) inner)) brs).
  { apply map_ext. intro br. now rewrite length_map. }
  change (infer_case declarations universes transparent valid_sort valid_instance (locals Γ) ci
    (Ast.map_predicate_k Datatypes.id (K.map_free (K.name_index (depth + size))) 0
      (template_erased_predicate p)) (K.syntax (opened_read size depth (trans c)))
    (map (fun a => (opened_read size depth (trans a),
      infer_read valid_sort valid_instance guard Γ size depth (trans a))) p.(pparams))
    (map (fun a => (opened_read size depth (trans a),
      infer_read valid_sort valid_instance guard Γ size depth (trans a))) p.(pindices))
    (fun inner =>
      let inner_depth := length p.(pcontext) + depth in
      infer_at declarations universes transparent valid_sort valid_instance guard size inner_depth
        (K.syntax (K.read_at size inner_depth (trans p.(preturn)))) inner)
    (infer_read valid_sort valid_instance guard Γ size depth (trans c))
    (map (fun br => (map decl_name br.(bcontext), fun inner =>
      let inner_depth := length (map decl_name br.(bcontext)) + depth in
      infer_at declarations universes transparent valid_sort valid_instance guard size inner_depth
        (K.syntax (K.read_at size inner_depth (trans br.(bbody)))) inner)) brs)
    ↦ Some (quote Γ (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c))).
  rewrite branch_inputs, K.open_binders_read, lengths.
  eapply infer_indexed_case_accepts_from_subterms; try eassumption.
  now apply Forall2_app.
Qed.

Theorem check_declaration_with_casts_accepts_from_inference valid_sort valid_instance guard
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
   
  Γ relevance rawA rawb A s kind r :
  typing Σ Γ A (tSort s) -> typing Σ Γ kind (tSort r) -> Raise Σ Γ kind (tSort s) ->
  relevance_of_sort s = relevance ->
  trans A = direct_cast_view declarations valid_instance rawA ->
  infer_original_with_policy declarations universes transparent valid_sort valid_instance guard (locals Γ) rawA
    ↦ Some (quote Γ kind) ->
  (match rawb with
   | None => True
   | Some raw => exists B u,
        ∥ typing Σ Γ B (tSort u) ∥ /\ ∥ Raise Σ Γ B A ∥ /\
        infer_original_with_policy declarations universes transparent valid_sort valid_instance guard (locals Γ) raw
          ↦ Some (quote Γ B)
   end) ->
  exists actual, check_cast_declaration_with_policy declarations universes transparent
    valid_sort valid_instance guard (locals Γ) relevance rawA rawb ↦ Some actual.
Proof.
  intros sorted sorted_kind raised <- erased inferred body.
  destruct (infer_sort_accepts_from_raise Γ _ kind r s sorted_kind
    (typing_wf_sort wfΣ sorted) raised inferred) as [actual [_ [relevant [_ observed_sort]]]].
  exists actual. unfold check_cast_declaration_with_policy, check_declaration_from_inference.
  eapply bind_some_accepts; [exact observed_sort|].
  rewrite relevant, ReflectEq.eqb_refl. destruct rawb as [raw|]; [|apply hasdef_ret].
  cbn [option_map] in *.
  destruct body as [B [u [[sortedB] [[body_raise] inferredB]]]].
  rewrite K.read_context_length, <- erased.
  eapply bind_some_accepts; [|apply hasdef_ret].
  exact (check_accepts_from_raise _ _ valid_instance_spec valid_sort_spec Γ _ B A u s sortedB sorted body_raise inferredB).
Qed.
Local Lemma infer_at_string_accepts valid_sort valid_instance guard Γ size depth names payload expansion :
  (forall u i, consistent_instance_ext Σ u i -> valid_instance u i = true) ->
  depth + size = length (trans_local Γ) ->
  typing Σ Γ expansion (PCUICEraseAnnotations.string_type names) ->
  string_registered Σ.1 names = true ->
  PCUICEraseAnnotations.string_shape names payload expansion ->
  (forall s, typing Σ Γ (PCUICEraseAnnotations.string_type names) (tSort s) ->
      check declarations universes transparent valid_sort valid_instance (locals Γ)
        (infer_read valid_sort valid_instance guard Γ size depth (trans expansion))
        (quote Γ (PCUICEraseAnnotations.string_type names)) ↦ Some tt) ->
  infer_read valid_sort valid_instance guard Γ size depth (trans (tStr names payload expansion))
    ↦ Some (quote Γ (PCUICEraseAnnotations.string_type names)).
Proof.
  intros instances lengths typed registered shape accepted.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
  pose proof (sortedS := sorted).
  unfold PCUICEraseAnnotations.string_type in sortedS.
  destruct (inversion_tInd sortedS) as [md [id [wfΓ [declared [consistent typedargs]]]]].
  pose proof (observed := infer_inductive_accepts valid_instance valid_sort Γ names.(sn_string) [] md id [] []
    wfΓ declared consistent (instances _ _ consistent) typedargs (@Forall2_nil _ _ _)).
  pose proof (typedI := type_Ind Σ Γ names.(sn_string) [] [] md id
    wfΓ declared consistent typedargs).
  pose proof (valid := typing_wf_sort wfΣ typedI).
  pose proof (typed_sort := type_Sort _ _ _ (typing_wf_local typedI) valid).
  destruct (infer_sort_accepts_from_raise Γ _
    (tSort (subst_instance_sort [] id.(ind_sort))) _ _ typed_sort valid
    (raise_refl Σ Γ _) observed) as [r [_ [_ [_ inferS]]]].
  destruct (andb_prop _ _ registered) as [closed known].
  assert (known_raw : forallb (string_inductive_known declarations) (string_names_inductives names) = true).
  { eapply forallb_impl; [|exact known]. intros ind _ found.
    unfold registered_inductive in found.
    destruct (lookup_env Σ.1 (inductive_mind ind)) as [[cb|block]|] eqn:lookup; try discriminate.
    destruct (nth_error (ind_bodies block) (inductive_ind ind)) as [body|] eqn:selected;
      try discriminate.
    assert (declared_block : declared_inductive Σ ind block body).
    { apply declared_inductive_from_gen. split; assumption. }
    destruct (template_declared_inductive wfΣ translated declared_block)
      as [raw [raw_body [[_ _] here]]].
    unfold string_inductive_known. now rewrite here. }
  cbn [trans K.read_at K.map_free_shared syntax_equal K.syntax K.map_free K.map_free_step infer_at].
  change (infer_string declarations universes transparent valid_sort valid_instance (locals Γ)
    names payload (K.open_binders size depth (K.read_at size depth (trans expansion)))
    (infer_read valid_sort valid_instance guard Γ size depth (trans expansion))
    ↦ Some (quote Γ (PCUICEraseAnnotations.string_type names))).
  rewrite K.open_binders_read, lengths.
  unfold infer_string. rewrite K.read_context_length, K.close_read.
  rewrite (trans_string_shape names payload expansion shape) at 1.
  rewrite (TemplateSyntaxEquality.eqb_template_term_physical _ _ eq_refl), closed, known_raw.
  cbn [andb].
  eapply bind_some_accepts; [exact inferS|].
  eapply bind_some_accepts; [exact (accepted s sorted)|apply hasdef_ret].
Qed.
End DeclarationAcceptance.

Section InferenceCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}.

Record inference_resources (Σ : global_env_ext) := {
  inference_wf : wf Σ;
  inference_injectivity : DeepTypeCtorInjStatement Σ;
  inference_normalization : TypingCertificates.DeepNormalizationIn Σ;
  inference_comparison : DeclarativeComparisonInjectivity Σ;
  inference_declarations : Ast.Env.global_declarations;
  inference_translation : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) =
    Some inference_declarations;
  inference_ln_certificates : C.ln_certificates_exist (Σ := Σ)
    (declarations := inference_declarations);
  inference_valid_sort : sort -> bool;
  inference_valid_instance : universes_decl -> Instance.t -> bool;
  inference_guard : recursive_guard;
  inference_guard_sound : direct_recursive_guard_spec (Σ := Σ) inference_guard;
  inference_sorts : forall s, wf_sort Σ s -> inference_valid_sort s = true;
  inference_instances : forall u i, consistent_instance_ext Σ u i -> inference_valid_instance u i = true;
  inference_guards : TemplateDirectCheckCompleteness.direct_recursive_guard_complete (Σ := Σ) inference_guard;
  inference_retro : RetroknowledgeWellformed Σ;
  inference_sorts_valid : forall s, inference_valid_sort s = true -> wf_sort Σ s;
  inference_instances_valid : forall u i, inference_valid_instance u i = true -> consistent_instance_ext Σ u i
}.

Arguments inference_declarations {Σ} _.
Arguments inference_valid_sort {Σ} _.
Arguments inference_valid_instance {Σ} _.
Arguments inference_guard {Σ} _.

Local Definition run {Σ} (resources : inference_resources Σ) Γ size depth t :=
  infer_at resources.(inference_declarations) (template_universes Σ) (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only resources.(inference_guard))
    resources.(inference_valid_sort) resources.(inference_valid_instance) resources.(inference_guard)
    size depth (K.syntax (K.read_at size depth (trans t))) (K.read_context (trans_local Γ)).
Local Abbreviation quote Γ t := (K.read (length (trans_local Γ)) (trans t)).

Local Definition inference_ready {Σ} (resources : inference_resources Σ) Γ t A size depth : Prop :=
  exists B s, ∥ typing Σ Γ B (tSort s) × Raise Σ Γ B A ∥ /\
    run resources Γ size depth t ↦ Some (quote Γ B).

Local Definition inference_complete Σ Γ t A : Type :=
  forall (resources : inference_resources Σ) size depth,
    depth + size = length (trans_local Γ) ->
    inference_ready resources Γ t A size depth.

Local Definition inference_judgment Σ Γ (j : judgment) : Type :=
  {s : sort & typing Σ Γ j.(j_typ) (tSort s) * inference_complete Σ Γ j.(j_typ) (tSort s)} *
  (match j.(j_term) with Some t => inference_complete Σ Γ t j.(j_typ) | None => unit end).

Local Lemma inference_ready_exact {Σ} (resources : inference_resources Σ) Γ t A size depth :
  typing Σ Γ t A ->
  run resources Γ size depth t ↦ Some (quote Γ A) ->
  inference_ready resources Γ t A size depth.
Proof.
  intros typed observed. destruct (annotated_typing_boundary (wfΣ := inference_wf _ resources) typed)
    as [s sorted].
  exists A, s. split; [exact (sq (sorted, raise_refl Σ Γ A))|exact observed].
Qed.

Local Lemma inference_ready_chain {Σ} (resources : inference_resources Σ) Γ t A B size depth :
  Chain Σ Γ A B ->
  inference_ready resources Γ t A size depth ->
  inference_ready resources Γ t B size depth.
Proof.
  intros chain [T [s [[[sorted raised]] observed]]].
  exists T, s. split; [exact (sq (sorted, raise_chain_right Σ raised chain))|exact observed].
Qed.

Local Lemma inference_under_binder Γ (decl : context_decl) size depth :
  depth + size = length (trans_local Γ) ->
  S depth + size = length (trans_local (decl :: Γ)).
Proof. rewrite !trans_local_length. change (depth + size = length Γ -> S (depth + size) = S (length Γ)); now intros ->. Qed.

Local Lemma inference_under_context Γ Δ size depth :
  depth + size = length (trans_local Γ) ->
  length Δ + depth + size = length (trans_local (Γ ,,, Δ)).
Proof. rewrite !trans_local_length. unfold app_context. rewrite length_app. lia. Qed.

Local Lemma inference_argument_readiness {Σ} (resources : inference_resources Σ) Γ args Δ size depth :
  depth + size = length (trans_local Γ) ->
  ctx_inst (fun Γ t A => (typing Σ Γ t A * inference_complete Σ Γ t A)%type) Γ args Δ ->
  Forall (fun a => exists A T s,
    ∥ typing Σ Γ a A × typing Σ Γ T (tSort s) × Raise Σ Γ T A ∥ /\
    run resources Γ size depth a ↦ Some (quote Γ T)) args.
Proof.
  intros lengths typed. induction typed as [|na s A a args Δ [typed ready] tail IH|na s b A args Δ tail IH].
  - constructor.
  - constructor; [|exact IH]. destruct (ready resources size depth lengths)
      as [T [r [[[sorted raised]] observed]]].
    exists A, T, r. exact (conj (sq (typed, (sorted, raised))) observed).
  - assumption.
Qed.

Local Lemma inference_recursive_inputs {Σ} (resources : inference_resources Σ)
    Γ ds size depth
    (decl_types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (types : All (on_def_type (inference_judgment Σ) Γ) ds)
    (bodies : All (on_def_body (inference_judgment Σ) (fix_context ds) Γ) ds)
    (lengths : depth + size = length (trans_local Γ)) :
  Forall (fun (d : def sort term) => inference_ready resources Γ d.(dtype) (tSort d.(dsort)) size depth) ds /\
  Forall (fun (d : def sort term) => inference_ready resources (Γ ,,, fix_context ds) d.(dbody)
    (lift0 (length ds) d.(dtype)) size (length ds + depth)) ds.
Proof.
  split.
  - clear bodies.
    induction types as [|d ds [[s [sorted ready]] unused] rest IH]; [constructor|].
    depelim decl_types.
    constructor; [|now apply IH].
    pose proof (wellformed := inference_wf _ resources).
    eapply inference_ready_chain; [|exact (ready resources size depth lengths)].
    eapply typing_unique; [exact wellformed|exact sorted|].
    now apply TemplateRecursiveTyping.recursive_declaration_type.
  - pose proof (inner_length := inference_under_context Γ (fix_context ds) size depth lengths).
    rewrite fix_context_length in inner_length.
    remember (fix_context ds) as inner in *.
    remember (length ds) as block_size in *.
    assert (context_size : length inner = block_size) by (subst; apply fix_context_length).
    clear Heqinner Heqblock_size types decl_types.
    induction bodies as [|d ds [unused ready] rest IH]; [constructor|].
    constructor; [|exact IH]. cbn in ready. rewrite context_size in ready.
    exact (ready resources size (block_size + depth) inner_length).
Qed.

Local Ltac inference_facts resources :=
  pose (wellformed := inference_wf _ resources);
  pose (injectivity := inference_injectivity _ resources);
  pose (normalization := inference_normalization _ resources);
  pose (comparison := inference_comparison _ resources);
  pose (heads := comparison_neutral_injectivity comparison);
  pose (translated := inference_translation _ resources);
  pose (certificates := inference_ln_certificates _ resources);
  pose (retro := inference_retro _ resources);
  pose (vispec := fun u i => conj (inference_instances_valid _ resources u i)
    (inference_instances _ resources u i));
  pose (vsspec := fun s => conj (inference_sorts_valid _ resources s) (inference_sorts _ resources s)).

Local Lemma inference_complete_env :
  env_prop inference_complete inference_judgment (fun _ _ => unit).
Proof.
  apply typing_ind_env.
  - intros Σ wfΣ Γ [raw A s rel] [term_info [u [type_info conditions]]].
    destruct raw; split; try exact tt; try exact term_info.2;
      exists u; exact type_info.
  - intros. exact tt.
  - intros Σ wfΣ Γ hw n decl lookup ready resources size depth lengths.
    eapply inference_ready_exact; [now apply type_Rel|].
    now apply infer_at_relative_accepts.
  - intros Σ wfΣ Γ hw s ready valid resources size depth lengths.
    eapply inference_ready_exact; [now apply type_Sort|].
    apply infer_at_sort_accepts. now apply (inference_sorts _ resources).
  - intros Σ wfΣ Γ hw na A B sa sb ready hdecl [[u [hu domain]] unused] hB codomain
      resources size depth lengths.
    destruct hdecl as [unused' [sd [hA [[equal rel]]]]]. cbn in equal, rel. subst sd.
    inference_facts resources.
    destruct (domain resources size depth lengths) as [kindA [rA [[[sortedA raiseA]] runA]]].
    pose proof (raiseA' := raise_chain_right Σ raiseA (typing_unique wfΣ _ _ _ _ hu hA)).
    destruct (codomain resources size (S depth) (inference_under_binder _ _ _ _ lengths))
      as [kindB [rB [[[sortedB raiseB]] runB]]].
    pose proof (wfA := typing_wf_sort wfΣ hA).
    pose proof (wfB := typing_wf_sort wfΣ hB).
    destruct (infer_at_product_accepts_from_subterms wellformed injectivity normalization certificates resources.(inference_guard)
      _ _ _ Γ size depth na A B sa sb kindA rA kindB rB
      lengths wfA wfB rel sortedA raiseA' sortedB raiseB runA runB)
      as [actual [lower [valid observed]]].
    exists (tSort actual), (Sort.super actual). split; [|exact observed].
    constructor. split; [now apply type_Sort|].
    eapply raise_sort; [apply chain_nil|apply chain_nil|now apply wf_sort_product|exact lower].
  - intros Σ wfΣ Γ hw na A b B sa sb ready hdecl [[u [hu domain]] unused] hB codomain hb bodies
      resources size depth lengths.
    pose proof (declaration := hdecl).
    destruct hdecl as [unused' [sd [hA [[equal rel]]]]]. cbn in equal, rel. subst sd.
    inference_facts resources.
    destruct (domain resources size depth lengths) as [kindA [rA [[[sortedA raiseA]] runA]]].
    pose proof (raiseA' := raise_chain_right Σ raiseA (typing_unique wfΣ _ _ _ _ hu hA)).
    destruct (bodies resources size (S depth) (inference_under_binder _ _ _ _ lengths))
      as [T [sT [[[sortedT raisedT]] runT]]].
    exists (tProd na sa sT A T), (Sort.sort_of_product sa sT). split.
    + constructor. split; [now apply type_Prod|].
      eapply raise_prod; try apply chain_nil. exact raisedT.
    + eapply (infer_at_lambda_accepts_from_subterms wellformed injectivity normalization certificates); try eassumption.
      exact (typing_wf_sort wfΣ hA).
  - intros Σ wfΣ Γ hw na v A t B sa sb ready hdecl [[u [hu domain]] values] hB codomain hb bodies
      resources size depth lengths.
    destruct hdecl as [hv [sd [hA [[equal rel]]]]]. cbn in equal, rel. subst sd.
    inference_facts resources.
    destruct (domain resources size depth lengths) as [kindA [rA [[[sortedA raiseA]] runA]]].
    pose proof (raiseA' := raise_chain_right Σ raiseA (typing_unique wfΣ _ _ _ _ hu hA)).
    destruct (values resources size depth lengths) as [V [sV [[[sortedV raisedV]] runV]]].
    destruct (bodies resources size (S depth) (inference_under_binder _ _ _ _ lengths))
      as [T [sT [[[sortedT raisedT]] runT]]].
    exists (subst0 [v] T), sT. split.
    + constructor. split; [exact (substitution_let sortedT)|].
      exact (raise_substitution wfΣ (Γ' := [vdef na sa v A]) (Δ := [])
        (PCUICSubslet.subslet_def_tip hv) raisedT).
    + exact (infer_at_let_accepts_from_subterms wellformed injectivity heads normalization comparison translated certificates resources.(inference_guard) (inference_guard_sound _ resources) resources.(inference_valid_sort) resources.(inference_valid_instance) resources.(inference_guard) vispec vsspec
        Γ size depth na v A sa t T kindA rA V sV
        lengths hA rel sortedA raiseA' sortedV raisedV runA runV runT).
  - intros Σ wfΣ Γ hw f na A B sa sb a ready hdecl domain hB codomain hf hhead ha arguments
      resources size depth lengths.
    inference_facts resources.
    destruct (hhead resources size depth lengths) as [X [x [[[sortedX raisedX]] runX]]].
    destruct (arguments resources size depth lengths) as [Y [y [[[sortedY raisedY]] runY]]].
    destruct (infer_at_application_accepts_from_subterms wellformed injectivity heads normalization comparison translated certificates resources.(inference_guard) (inference_guard_sound _ resources) _ _ _ vispec vsspec Γ size depth f a X x Y y na sa sb A B _
      lengths hf sortedX sortedY (type_Prod Σ Γ na A B sa sb hdecl hB) ha raisedX raisedY runX runY)
      as [T [observed [[s [sorted raised]]]]].
    exists T, s. exact (conj (sq (sorted, raised)) observed).
  - intros Σ wfΣ Γ hw kn u decl global ready declared instance resources size depth lengths.
    eapply inference_ready_exact; [now apply type_Const|].
    eapply (infer_at_constant_accepts wfΣ (inference_translation _ resources)); [exact declared|].
    now apply (inference_instances _ resources).
  - intros Σ wfΣ Γ hw ind u args md id declared global ready instance typed
      resources size depth lengths.
    assert (typedargs : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u))).
    { eapply ctx_inst_impl; [exact typed|]. intros t A pair. exact pair.1. }
    inference_facts resources.
    apply (inference_ready_exact resources _ _ _ _ _ (type_Ind Σ Γ ind u args md id hw declared instance typedargs)).
    apply (infer_at_inductive_accepts_from_subterms wellformed translated resources.(inference_guard)
      resources.(inference_valid_sort) resources.(inference_valid_instance) resources.(inference_guard)
      Γ size depth ind u md id args hw declared instance (inference_instances _ resources _ _ instance) typedargs).
    eapply (infer_at_arguments_accept wellformed injectivity heads normalization comparison translated certificates resources.(inference_guard) (inference_guard_sound _ resources) _ _ _ vispec vsspec); [exact lengths|].
    exact (inference_argument_readiness resources _ _ _ _ _ lengths typed).
  - intros Σ wfΣ Γ hw ind k u args md id cd declared global ready instance typed
      resources size depth lengths.
    assert (typedargs : ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd u))).
    { eapply ctx_inst_impl; [exact typed|]. intros t A pair. exact pair.1. }
    inference_facts resources.
    apply (inference_ready_exact resources _ _ _ _ _ (type_Construct Σ Γ ind k u args md id cd hw declared instance typedargs)).
    apply (infer_at_constructor_accepts_from_subterms wellformed translated resources.(inference_guard)
      resources.(inference_valid_sort) resources.(inference_valid_instance) resources.(inference_guard)
      Γ size depth ind k u md id cd args hw declared instance (inference_instances _ resources _ _ instance) typedargs).
    eapply (infer_at_arguments_accept wellformed injectivity heads normalization comparison translated certificates resources.(inference_guard) (inference_guard_sound _ resources) _ _ _ vispec vsspec); [exact lengths|].
    exact (inference_argument_readiness resources _ _ _ _ _ lengths typed).
  - intros Σ wfΣ Γ hw ci p c brs indices ps md id declared global ready npars names predctx
      predicate instance hwPred hret returns pred_ready elimination relevance typed_args hc scrutinees
      finite ptm wfBrs typed_brs eta index_equal sort_equal hresult results resources size depth lengths.
    subst indices ps. inference_facts resources.
    assert (typedargs : ctx_inst (typing Σ) Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope md id p.(puinst)))).
    { eapply ctx_inst_impl; [exact typed_args|]. intros t A pair. exact pair.1. }
    assert (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
      (case_predicate_context ci.(ci_ind) md id p)).
    { constructor; assumption || reflexivity. }
    pose proof (motive_length := inference_under_context Γ (case_predicate_context ci.(ci_ind) md id p)
      size depth lengths).
    rewrite (case_predicate_context_length (ci := ci) predicate) in motive_length.
    destruct (returns resources size (length p.(pcontext) + depth) motive_length)
      as [T [r [[[sortedT raisedT]] runT]]].
    destruct (scrutinees resources size depth lengths) as [U [t [[[sortedU raisedU]] runU]]].
    pose proof (allargs := inference_argument_readiness resources _ _ _ _ _ lengths typed_args).
    apply Forall_app in allargs as [params indices].
    assert (typedBranches : All2i (metadata_branch_condition (Σ := Σ) Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) 0 id.(ind_ctors) brs).
    { clear -typed_brs. induction typed_brs as [k|k cd br cds brs [cache [unused [[hb body] [hT ty]]]] tail IH].
      - constructor.
      - constructor; [|exact IH]. split; [exact cache|].
        split; [exact (typing_wf_local hb)|split; assumption]. }
    assert (branches : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) brs).
    { constructor; assumption. }
    assert (source : typing Σ Γ (tCase ci p c brs)
      (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c)).
    { eapply type_Case; first [eassumption|eauto]. }
    apply (inference_ready_exact resources _ _ _ _ _ source).
    eapply (infer_at_case_accepts_from_subterms wellformed injectivity heads normalization comparison translated certificates resources.(inference_guard) (inference_guard_sound _ resources) _ _ _ vispec vsspec); try eassumption.
    + now apply (inference_instances _ resources).
    + eapply (infer_at_arguments_accept wellformed injectivity heads normalization comparison translated certificates resources.(inference_guard) (inference_guard_sound _ resources)); eassumption.
    + eapply (infer_at_arguments_accept wellformed injectivity heads normalization comparison translated certificates resources.(inference_guard) (inference_guard_sound _ resources)); eassumption.
    + clear -wfΣ resources lengths typed_brs.
      induction typed_brs as [k|k cd br cds brs [cache [unused [[hb body] [hT ty]]]] tail IH].
      * constructor.
      * constructor; [|exact IH]. split; [reflexivity|].
        rewrite case_branch_type_fst, (case_branch_context_eq (p := p) cache) in hb, body.
        pose proof (branch_length := inference_under_context Γ (inst_case_branch_context p br)
          size depth lengths).
        rewrite inst_case_branch_context_length in branch_length.
        destruct (body resources size (length br.(bcontext) + depth) branch_length)
          as [V [sV [[[sortedV raisedV]] runV]]].
        exists V, sV. split; [|exact runV].
        constructor. split; [exact sortedV|]. intros B typed.
        exact (raise_chain_right Σ raisedV (typing_unique wfΣ _ _ _ _ hb typed)).
  - intros Σ wfΣ Γ hw p c u md id cd pd declared args s global ready instance hc scrutinees
      count typed_args hT types sorts_equal resources size depth lengths.
    inference_facts resources.
    pose proof (typedP := type_Proj Σ Γ p c u md id cd pd args s declared instance hc count
      ltac:(eapply ctx_inst_impl; [exact typed_args|]; intros t A pair; exact pair.1) hT sorts_equal).
    destruct (scrutinees resources size depth lengths) as [X [sx [[[sortedX raisedX]] runX]]].
    destruct (infer_at_projection_accepts_from_subterms wellformed injectivity normalization translated certificates resources.(inference_guard) _ _ _ Γ size depth p u args s c md id cd pd X sx declared
      lengths hc typedP hT sortedX raisedX runX)
      as [result [observed [[sorted raised]]]].
    exists result, s. exact (conj (sq (sorted, raised)) observed).
  - intros Σ wfΣ Γ hw ds n decl Ξ guarded lookup ready types type_ready bodies body_ready checked
      obligations obligations_ready resources size depth lengths.
    inference_facts resources.
    destruct (inference_recursive_inputs resources Γ ds size depth types type_ready body_ready lengths)
      as [readyTypes readyBodies].
    pose proof (guarded' := inference_guards _ resources false Γ ds hw types bodies (conj guarded checked)).
    pose proof (local := recursive_context_certificate wfΣ Γ ds types hw).
    eapply inference_ready_exact; [eapply type_Fix; first [eassumption|eauto]|].
    exact (infer_at_recursive_accepts_from_subterms wellformed injectivity heads normalization comparison translated certificates resources.(inference_guard) (inference_guard_sound _ resources) _ _ _ vispec vsspec Γ size depth false ds n decl
      lengths lookup guarded' local types readyTypes readyBodies).
  - intros Σ wfΣ Γ hw ds n decl Ξ guarded lookup ready types type_ready bodies body_ready checked
      resources size depth lengths.
    inference_facts resources.
    destruct (inference_recursive_inputs resources Γ ds size depth types type_ready body_ready lengths)
      as [readyTypes readyBodies].
    pose proof (guarded' := inference_guards _ resources true Γ ds hw types bodies (conj guarded checked)).
    pose proof (local := recursive_context_certificate wfΣ Γ ds types hw).
    eapply inference_ready_exact; [eapply type_CoFix; first [eassumption|eauto]|].
    exact (infer_at_recursive_accepts_from_subterms wellformed injectivity heads normalization comparison translated certificates resources.(inference_guard) (inference_guard_sound _ resources) _ _ _ vispec vsspec Γ size depth true ds n decl
      lengths lookup guarded' local types readyTypes readyBodies).
  - intros Σ wfΣ Γ wfΓ p c cd _ hc hd hinv hyps hypsP resources size depth lengths.
    pose proof (typedP := type_Prim Σ Γ p c cd wfΓ hc hd hinv hyps).
    inference_facts resources. apply (inference_ready_exact resources _ _ _ _ _ typedP).
    destruct p as [tag payload]; destruct payload as [i|fl|st|a].
    1-3: eapply (infer_at_scalar_accepts wellformed translated); [exact I|exact hc|exact hd].
    depelim hypsP.
    destruct (hty resources size depth lengths) as [B [r [[[sortedB raisedB]] runB]]].
    destruct (hdef resources size depth lengths) as [D [sd [[[sortedD raisedD]] runD]]].
    assert (typed_array_type : typing Σ Γ a.(array_type) (tSort (sType a.(array_universe)))) by (depelim hyps; assumption).
    pose proof (array_type_wf := typing_wf_sort wfΣ typed_array_type).
    change (run resources Γ size depth (tPrim (primArray; primArrayModel a))
      ↦ Some (K.read (length (trans_local Γ))
        (Ast.mkApps (Ast.tConst c [a.(array_universe)]) [trans a.(array_type)]))).
    eapply (infer_at_array_accepts_from_subterms wellformed injectivity heads normalization comparison translated certificates resources.(inference_guard) (inference_guard_sound _ resources) resources.(inference_valid_sort) resources.(inference_valid_instance) resources.(inference_guard) vispec vsspec
      Γ size depth a.(array_universe) a.(array_value) a.(array_default)
      c cd a.(array_type) B D (sType a.(array_universe)) r sd
      lengths hc hd array_type_wf (inference_sorts _ resources _ array_type_wf)
      typed_array_type sortedB sortedD raisedB raisedD runB runD).
    clear -hvalue resources lengths. induction hvalue as [|x xs ready rest IH]; [constructor|].
    constructor; [exact (ready resources size depth lengths)|exact IH].
  - intros Σ wfΣ Γ hw t A B s ready ht accepted hB types conv resources size depth lengths.
    apply (inference_ready_chain resources Γ t A B size depth (chain_cons (s; conv) (chain_nil _ _ _))).
    exact (accepted resources size depth lengths).
  - intros Σ wfΣ Γ hw A s s' ready hA accepted ws' l resources size depth lengths.
    inference_facts resources.
    destruct (accepted resources size depth lengths) as [T [r [[[sorted raised]] observed]]].
    exists T, r. split; [|exact observed].
    constructor. split; [exact sorted|].
    exact (PCUICArityRaise.raise_up wellformed normalization injectivity hw
      (typing_wf_sort wfΣ hA) ws' l (chain_nil _ _ _) raised).
  - intros Σ wfΣ Γ hw t A s s' ready ht accepted hA readyA ws' l resources size depth lengths.
    exact (inference_ready_chain resources Γ t A (tUp s s' A) size depth
      (chain_raise hA ws' l (chain_nil _ _ _)) (accepted resources size depth lengths)).
  - intros Σ wfΣ Γ hw t A s s' ready ht accepted hA readyA ws' l resources size depth lengths.
    exact (inference_ready_chain resources Γ t (tUp s s' A) A size depth
      (chain_lower hA ws' l (chain_nil _ _ _)) (accepted resources size depth lengths)).
  - intros Σ wfΣ Γ hw na sA sB A B s s' sT sU f ready hf readyf hT readyT concl hrel ws' l hU readyU
      resources size depth lengths.
    inference_facts resources.
    destruct (readyf resources size depth lengths) as [T [r [[[sorted raised]] observed]]].
    exists T, r. split; [|exact observed].
    constructor. split; [exact sorted|].
    exact (PCUICRaiseLift.raise_arity_up wellformed normalization injectivity (tProd na sA sB A B)
      Γ T s s' r sT sorted hT concl ws' l raised).
  - intros Σ wfΣ Γ hw key value md view globals ready found resources size depth lengths.
    pose proof (typedN := type_Nat Σ Γ key value md view hw found).
    apply (inference_ready_exact resources _ _ _ _ _ typedN).
    eapply infer_at_nat_accepts; [exact (inference_translation _ resources)|exact typedN].
  - intros Σ wfΣ Γ hw names payload expansion local_ready typed ready registered shape resources size depth lengths.
    inference_facts resources.
    eapply inference_ready_exact; [eapply type_Str; eassumption|].
    eapply infer_at_string_accepts;
      [exact wellformed|exact injectivity|exact normalization|
        exact translated|exact certificates|exact (inference_instances _ resources)|
        exact lengths|exact typed|exact registered|exact shape|].
    intros s sorted.
    destruct (ready resources size depth lengths) as [T [r [[[actual raised]] observed]]].
    eapply check_accepts_from_raise;
      first [eassumption|exact (inference_guard_sound _ resources)].
Qed.

(** Completeness for translated terms, including terms read beneath binders. *)
Theorem infer_at_complete {Σ} (resources : inference_resources Σ) Γ t A size depth :
  typing Σ Γ t A ->
  depth + size = length (trans_local Γ) ->
  exists B s, ∥ typing Σ Γ B (tSort s) × Raise Σ Γ B A ∥ /\
    infer_at resources.(inference_declarations) (template_universes Σ) (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only resources.(inference_guard))
      resources.(inference_valid_sort) resources.(inference_valid_instance) resources.(inference_guard)
      size depth (K.syntax (K.read_at size depth (trans t))) (K.read_context (trans_local Γ))
    ↦ Some (quote Γ B).
Proof.
  intros typed lengths.
  exact (env_prop_typing inference_complete_env Σ (inference_wf Σ resources)
    Γ t A typed resources size depth lengths).
Qed.

Corollary infer_original_complete {Σ} (resources : inference_resources Σ) Γ t A :
  typing Σ Γ t A ->
  direct_cast_view resources.(inference_declarations) resources.(inference_valid_instance) (trans t) = trans t ->
  exists B s, ∥ typing Σ Γ B (tSort s) × Raise Σ Γ B A ∥ /\
    infer_original_with_policy resources.(inference_declarations) (template_universes Σ) (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only resources.(inference_guard))
      resources.(inference_valid_sort) resources.(inference_valid_instance) resources.(inference_guard)
      (K.read_context (trans_local Γ)) (trans t) ↦ Some (quote Γ B).
Proof.
  intros typed view.
  rewrite (infer_original_translated (Σ := Σ) (declarations := resources.(inference_declarations))
    resources.(inference_guard)
    resources.(inference_valid_sort) resources.(inference_valid_instance) resources.(inference_guard)
    Γ t view).
  exact (infer_at_complete resources Γ t A (length (trans_local Γ)) 0 typed eq_refl).
Qed.

(** Type and body acceptance for declarations in the image of translation. *)
Theorem check_translated_declaration_complete {Σ} (resources : inference_resources Σ) Γ A rawb s relevance :
  typing Σ Γ A (tSort s) ->
  (match rawb with Some b => typing Σ Γ b A | None => unit end) ->
  relevance_of_sort s = relevance ->
  direct_cast_view resources.(inference_declarations) resources.(inference_valid_instance) (trans A) = trans A ->
  (forall b, rawb = Some b ->
    direct_cast_view resources.(inference_declarations) resources.(inference_valid_instance) (trans b) = trans b) ->
  exists actual, check_cast_declaration_with_policy resources.(inference_declarations) (template_universes Σ)
    (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only resources.(inference_guard)) resources.(inference_valid_sort) resources.(inference_valid_instance) resources.(inference_guard)
    (K.read_context (trans_local Γ)) relevance (trans A) (option_map trans rawb) ↦ Some actual.
Proof.
  intros sorted typed relevant view body_view.
  destruct (infer_original_complete resources Γ A (tSort s) sorted view)
    as [kind [r [[[sorted_kind raised]] observed]]].
  inference_facts resources.
  eapply (check_declaration_with_casts_accepts_from_inference wellformed injectivity heads normalization comparison translated certificates resources.(inference_guard) (inference_guard_sound _ resources) _ _ _ vispec vsspec Γ relevance (trans A) (option_map trans rawb) A s kind r);
    try eassumption.
  - symmetry. exact view.
  - destruct rawb as [b|]; [|exact I].
    destruct (infer_original_complete resources Γ b A typed (body_view b eq_refl))
      as [B [u [[[sortedB raisedB]] observedB]]].
    exists B, u. exact (conj (sq sortedB) (conj (sq raisedB) observedB)).
Qed.
End InferenceCompleteness.

End TemplateLNKernelTyping.
