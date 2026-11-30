(* Distributed under the terms of the MIT license. *)
(** Conversion requests carry encoded operands and immutable free declarations.
    Head reduction and binder opening keep the operands in that representation. *)
From Stdlib Require Import List Bool PeanoNat Lia.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedConversionStepSoundness UntypedNeutralSoundness
  UntypedSource UntypedCaseAssembly.
From MetaRocq.UntypedSafeChecker Require UntypedRecordSoundness.
From MetaRocq.SafeChecker Require Import TemplateConversionAgreements.
From MetaRocq.PCUIC Require Import PCUICCtxInst.
From MetaRocq.PCUIC.Syntax Require PCUICClosed.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivitySoundness.
From MetaRocq.PCUIC.Typing Require PCUICSubstCongr.
From MetaRocq.SafeChecker Require PCUICConversionCongruence.
From MetaRocq.Common Require Import BasicAst Kernames Universes Reflect config.
From MetaRocq.Utils Require Import MRSquash PartialFixpoint.
From MetaRocq.Utils Require MRList.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateLNKernelReadback TemplateLNKernelSubstitution
  TemplateConversion TemplateConversionTwoContexts TemplateConversionSplitNeutrals
  TemplateConversionFoundations TemplateConversionBackend
  TemplateConversionEnvironmentModel.
From MetaRocq.Utils Require Import All_Forall.
From MetaRocq.SafeChecker Require Import TemplateConversionCumulSound TemplateConversionCumul
  PCUICSafeConversionElChains TemplateConversionSplitTotality.
From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaCorrectness.
From MetaRocq.SafeChecker Require Import TemplateConversionSplitInferred.
From MetaRocq.PCUIC Require Import PCUICAlphaAdmissible PCUICConversionChain PCUICWfUniverses PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICArityRaise PCUICNormalSound PCUICChainCollapse PCUICFixArgumentRelevance
  PCUICRaiseJoin PCUICNormalStructuralComplete.
From MetaRocq.PCUIC.Conversion Require Import PCUICErasureNormalDeterminism.
From MetaRocq.Utils Require Import MRProd.
From Partial Require Import Util Partial PFix.
Import ListNotations.

From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFreeWork TemplateConversionDeltaFreeFusion
  TemplateConversionDeltaFreeTotality TemplateConversionPartial.
From Stdlib Require Import Arith.Wf_nat.

Module TemplateLNKernelConversion.
Module K := TemplateLNKernelReadback.
Module H := TemplateLNKernelSubstitution.

Inductive request :=
| compare (locals : K.context) (left right : K.term)
| compare_neutral (locals : K.context) (left right : K.term).

Local Definition comparison_tree := orec request (fun _ => option bool) (option bool).

Local Definition compare_child locals left right : comparison_tree :=
  o_rec (compare locals left right) o_ret.

Local Definition under_binder locals name domain left right : comparison_tree :=
  let size := length locals in
  compare_child (TemplateBasicAst.mkdecl name None (K.encode domain) :: locals)
    (K.open_binder size (K.encode left)) (K.open_binder size (K.encode right)).

Local Definition and_then (first : request) (next : unit -> comparison_tree) : comparison_tree :=
  o_rec first (fun result =>
    match result with
    | Some true => next tt
    | _ => o_ret result
    end).

Local Fixpoint compare_arguments locals (left right : list Ast.term) : comparison_tree :=
  match left, right with
  | [], [] => o_ret (Some true)
  | x :: xs, y :: ys =>
      and_then (compare locals (K.encode x) (K.encode y))
        (fun _ => compare_arguments locals xs ys)
  | _, _ => o_ret (Some false)
  end.

Local Definition after (first : comparison_tree) (next : unit -> comparison_tree) :=
  orec_bind first (fun answer =>
    match answer with Some true => next tt | _ => o_ret answer end).

Local Fixpoint compare_signatures locals
    (left right : TemplateBasicAst.mfixpoint Ast.term) : comparison_tree :=
  match left, right with
  | [], [] => o_ret (Some true)
  | d :: ds, e :: es =>
      if Nat.eqb (TemplateBasicAst.rarg d) (TemplateBasicAst.rarg e) &&
          ReflectEq.eqb (binder_relevance (TemplateBasicAst.dname d))
            (binder_relevance (TemplateBasicAst.dname e)) then
        and_then (compare locals (K.encode (TemplateBasicAst.dtype d))
          (K.encode (TemplateBasicAst.dtype e))) (fun _ => compare_signatures locals ds es)
      else o_ret (Some false)
  | _, _ => o_ret (Some false)
  end.

Local Definition compare_recursive locals left right :=
  if Nat.eqb (length left) (length right) then
    after (compare_signatures locals left right) (fun _ =>
      let under := K.recursive_context locals left in
      let size := length locals in
      compare_arguments under
        (map (fun d => K.syntax (K.open_binders size (length left)
          (K.encode (TemplateBasicAst.dbody d)))) left)
        (map (fun d => K.syntax (K.open_binders size (length right)
          (K.encode (TemplateBasicAst.dbody d)))) right))
  else o_ret (Some false).

Local Definition case_under locals (names : list aname) fields lhs rhs :=
  let size := length locals in
  compare (TemplateLNKernelSubstitution.extend_telescope size fields locals)
    (K.open_binders size (length names) (K.encode lhs))
    (K.open_binders size (length names) (K.encode rhs)).

Local Fixpoint compare_branches locals ci md id (p : Ast.predicate Ast.term)
    index (lhs rhs : list (Ast.branch Ast.term)) : comparison_tree :=
  match lhs, rhs with
  | [], [] => o_ret (Some true)
  | b :: lefts, b' :: rights =>
    if Untyped.context_relevances (Ast.bcontext b) (Ast.bcontext b') then
      match nth_error id.(Ast.Env.ind_ctors) index with
      | None => o_ret None
      | Some constructor =>
        match TemplateLNKernelSubstitution.case_fields (length locals) ci.(ci_ind) (Ast.puinst p) md constructor
                (Ast.pparams p) (Ast.bcontext b) with
        | None => o_ret None
        | Some fields =>
          and_then (case_under locals (Ast.bcontext b) fields (Ast.bbody b) (Ast.bbody b'))
            (fun _ => compare_branches locals ci md id p (S index) lefts rights)
        end
      end
    else o_ret (Some false)
  | _, _ => o_ret (Some false)
  end.

Local Definition compare_case declarations universes locals ci (p q : Ast.predicate Ast.term)
    lhs rhs lefts rights :=
  match template_inductive declarations ci.(ci_ind) with
  | None => o_ret None
  | Some (md,id) =>
    after (o_ret (template_instance_compare universes (Ast.puinst p) (Ast.puinst q))) (fun _ =>
    after (compare_arguments locals (Ast.pparams p) (Ast.pparams q)) (fun _ =>
    after (match Ast.pinvert p, Ast.pinvert q with
           | None, None => o_ret (Some true)
           | Some indices, Some indices' => compare_arguments locals indices indices'
           | _, _ => o_ret None end) (fun _ =>
    and_then (compare locals (K.encode lhs) (K.encode rhs)) (fun _ =>
      if Untyped.context_relevances (Ast.pcontext p) (Ast.pcontext q) then
        match TemplateLNKernelSubstitution.case_predicate (length locals) ci md id p with
        | None => o_ret None
        | Some fields =>
          and_then (case_under locals (Ast.pcontext p) fields (Ast.preturn p) (Ast.preturn q))
            (fun _ => compare_branches locals ci md id p 0 lefts rights)
        end
      else o_ret (Some false)))))
  end.

Local Definition compare_neutral_step declarations universes locals (lhs rhs : K.term) : comparison_tree :=
  match K.syntax lhs, K.syntax rhs with
  | Ast.tRel i, Ast.tRel j => o_ret (Some (Nat.eqb i j))
  | Ast.tConst kn u, Ast.tConst kn' u' =>
      o_ret (if ReflectEq.eqb kn kn' then template_instance_compare universes u u' else Some false)
  | Ast.tInd i u, Ast.tInd j v =>
      o_ret (if ReflectEq.eqb i j then template_masked_compare universes i u v else Some false)
  | Ast.tConstruct i k u, Ast.tConstruct j l v =>
      o_ret (if ReflectEq.eqb i j && Nat.eqb k l
        then template_masked_compare universes i u v else Some false)
  | Ast.tProj p lhs, Ast.tProj q rhs =>
      if ReflectEq.eqb p q then o_rec (compare_neutral locals (K.encode lhs) (K.encode rhs)) o_ret
      else o_ret (Some false)
  | Ast.tApp f xs, Ast.tApp g ys =>
      if Nat.eqb (length xs) (length ys) then
        match Untyped.global_heads universes f g with
        | Some (Some true) => compare_arguments locals xs ys
        | Some answer => o_ret answer
        | None => and_then (compare_neutral locals (K.encode f) (K.encode g))
                    (fun _ => compare_arguments locals xs ys)
        end
      else o_ret (Some false)
  | Ast.tCase ci p c bs, Ast.tCase cj q d cs =>
      if ReflectEq.eqb ci cj then compare_case declarations universes locals ci p q c d bs cs
      else o_ret (Some false)
  | Ast.tFix ds i, Ast.tFix es j
  | Ast.tCoFix ds i, Ast.tCoFix es j =>
      if Nat.eqb i j then compare_recursive locals ds es else o_ret (Some false)
  | Ast.tInt i, Ast.tInt j => o_ret (Some (ReflectEq.eqb i j))
  | Ast.tFloat x, Ast.tFloat y => o_ret (Some (ReflectEq.eqb x y))
  | Ast.tString s, Ast.tString t => o_ret (Some (ReflectEq.eqb s t))
  | Ast.tArray u xs d A, Ast.tArray v ys e B =>
      match template_instance_compare universes [u] [v] with
      | Some true =>
          and_then (compare locals (K.encode A) (K.encode B)) (fun _ =>
          and_then (compare locals (K.encode d) (K.encode e)) (fun _ =>
            compare_arguments locals xs ys))
      | answer => o_ret answer
      end
  | _, _ => o_ret None
  end.

Local Definition local_record_fields declarations locals (subject : K.term) :=
  match K.syntax subject with
  | Ast.tRel name =>
      match option_map TemplateBasicAst.decl_type (K.lookup locals name) with
      | Some ty => Untyped.record_projections_of declarations
          (K.syntax ty)
      | None => None
      end
  | _ => None
  end.

Local Definition compare_record_fields locals (fields : list Ast.term -> Ast.term -> list Ast.term) (lhs rhs : K.term) :=
  compare_arguments locals (fields [] (K.syntax lhs)) (fields [] (K.syntax rhs)).

Local Definition compare_other declarations universes locals lhs rhs : comparison_tree :=
  match local_record_fields declarations locals lhs with
  | Some fields => compare_record_fields locals fields lhs rhs
  | None =>
      match local_record_fields declarations locals rhs with
      | Some fields => compare_record_fields locals fields rhs lhs
      | None => compare_neutral_step declarations universes locals lhs rhs
      end
  end.

Local Definition compare_residuals declarations universes locals (left right : K.term) : comparison_tree :=
  if eqb_template_term (K.syntax left) (K.syntax right) then o_ret (Some true)
  else match K.syntax left, K.syntax right with
  | Ast.tSort s, Ast.tSort t => o_ret (template_sort_compare universes s t)
  | Ast.tProd na A B, Ast.tProd nb C D =>
      if ReflectEq.eqb na.(binder_relevance) nb.(binder_relevance) then
        and_then (compare locals (K.encode A) (K.encode C))
          (fun _ => under_binder locals na A B D)
      else o_ret (Some false)
  | Ast.tLambda na A b, Ast.tLambda _ _ c => under_binder locals na A b c
  | Ast.tLambda na A b, _ => under_binder locals na A b (TemplateLNKernelSubstitution.eta_body right)
  | _, Ast.tLambda na A c => under_binder locals na A (TemplateLNKernelSubstitution.eta_body left) c
  | _, _ => compare_other declarations universes locals left right
  end.

Local Definition dispatch_comparison {A} declarations universes (q : request)
    (finish : comparison_tree -> A) (expose : K.context -> K.term -> K.term -> A) : A :=
  match q with
  | compare_neutral locals lhs rhs => finish (compare_neutral_step declarations universes locals lhs rhs)
  | compare locals lhs rhs =>
      match TemplateLNKernelSubstitution.term_relevance declarations locals lhs with
      | Some Irrelevant => finish (o_ret (Some true))
      | None => finish (o_ret None)
      | Some Relevant =>
          if eqb_template_term (K.syntax lhs) (K.syntax rhs) then finish (o_ret (Some true))
          else if template_native_disjoint (K.syntax lhs) (K.syntax rhs) then finish (o_ret (Some false))
          else match TemplateLNKernelSubstitution.term_relevance declarations locals rhs with
          | Some Relevant =>
            expose locals lhs rhs
          | _ => finish (o_ret None)
          end
      end
  end.


Local Definition compare_step declarations universes
  (head : K.context -> relevance -> K.term -> partial K.term) (q : request) : comparison_tree :=
  dispatch_comparison declarations universes q id (fun locals lhs rhs =>
    let left_head := head locals Relevant lhs in
    let right_head := head locals Relevant rhs in
    o_grd (defined left_head) (fun l =>
    o_grd (defined right_head) (fun r =>
    compare_residuals declarations universes locals (value left_head l) (value right_head r)))).

Local Definition run_with_head declarations universes head locals lhs rhs : partial (option bool) :=
  @computational_pfix request (fun _ => option bool)
    (compare_step declarations universes head) (compare locals lhs rhs).

(** [None] leaves the comparison unresolved. This entry records individual
    conversion calls and never executes a Template comparison. *)
Definition run declarations universes unfolds locals left right : partial (option bool) :=
  run_with_head declarations universes (TemplateLNKernelSubstitution.reduce_head declarations universes unfolds) locals left right.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}.
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation completed := (template_completed_backend declarations universes).

Local Definition reply_sound (q : request) (r : option bool) : Prop :=
  match q with
  | compare locals lhs rhs =>
      forall Γ t u, locals = K.read_context Γ ->
        lhs = K.read (length Γ) t -> rhs = K.read (length Γ) u ->
        comparison_sound (Σ := Σ) Γ t u r
  | compare_neutral locals lhs rhs =>
      forall Γ t u, locals = K.read_context Γ ->
        lhs = K.read (length Γ) t -> rhs = K.read (length Γ) u ->
        neutral_sound (Σ := Σ) Γ t u r
  end.

Inductive conversion_returns : comparison_tree -> option bool -> Prop :=
| conversion_ret r : conversion_returns (o_ret r) r
| conversion_guard (P : hProp) next result (evidence : P) :
    conversion_returns (next evidence) result ->
    conversion_returns (o_grd P next) result
| conversion_call q next answer result :
    reply_sound q answer ->
    conversion_returns (next answer) result ->
    conversion_returns (o_rec q next) result.

Derive Signature for conversion_returns.

Local Lemma equal_read_sound Γ t u :
  eqb_template_term (K.syntax (K.read (length Γ) t))
    (K.syntax (K.read (length Γ) u)) = true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  intro equal.
  pose proof (ReflectEq.eqb_eq (H := template_term_reflect) _ _ equal) as same.
  apply (f_equal K.encode) in same.
  change (K.read (length Γ) t = K.read (length Γ) u) in same.
  apply (f_equal (K.close (length Γ))) in same.
  rewrite !K.close_read in same. subst u.
  apply (shortcut_sound wfΣ hInj hHeads hNorm hComparison).
  apply TemplateConversionTwoContextsProgress.template_partial_shortcut_reflexive.
Qed.

Local Lemma return_sound_value (v result : option bool) :
  conversion_returns (o_ret v) result -> v = result.
Proof. intro execution. now depelim execution. Qed.

Local Lemma guard_returns (P : hProp) next result :
  conversion_returns (o_grd P next) result ->
  exists evidence : P, conversion_returns (next evidence) result.
Proof. intro execution. depelim execution. eauto. Qed.

Local Lemma binder_reply Γ na domain lhs rhs result :
  conversion_returns
    (under_binder (K.read_context Γ) na (K.syntax (K.read (length Γ) domain))
      (K.syntax (K.read_at (length Γ) 1 lhs))
      (K.syntax (K.read_at (length Γ) 1 rhs))) result ->
  comparison_sound (Σ := Σ) (Ast.Env.vass na domain :: Γ) lhs rhs result.
Proof.
  unfold under_binder, compare_child.
  rewrite K.read_context_length.
  change (conversion_returns
    (o_rec (compare (K.read_context (Ast.Env.vass na domain :: Γ))
      (K.open_binder (length Γ) (K.read_at (length Γ) 1 lhs))
      (K.open_binder (length Γ) (K.read_at (length Γ) 1 rhs))) o_ret) result -> comparison_sound (Σ := Σ) (Ast.Env.vass na domain :: Γ) lhs rhs result).
  rewrite !K.open_binder_read.
  intro evaluated. depelim evaluated.
  apply return_sound_value in evaluated. subst result.
  exact (H (Ast.Env.vass na domain :: Γ) lhs rhs eq_refl eq_refl eq_refl).
Qed.

Local Lemma argument_replies Γ xs ys :
  conversion_returns (compare_arguments (K.read_context Γ)
    (map (K.map_free (K.name_index (length Γ)) 0) xs)
    (map (K.map_free (K.name_index (length Γ)) 0) ys)) (Some true) ->
  returns_under declarations universes (sound_request (Σ := Σ) (declarations := declarations)) (Untyped.all_conv Γ xs ys) (Some true).
Proof.
  induction xs as [|x xs IH] in ys |- *; destruct ys as [|y ys];
    cbn [map compare_arguments Untyped.all_conv]; intro execution.
  - constructor.
  - apply return_sound_value in execution. discriminate.
  - apply return_sound_value in execution. discriminate.
  - unfold and_then in execution. depelim execution.
    destruct answer as [[|]|]; try (apply return_sound_value in execution; discriminate).
    unfold Untyped.and_then, Untyped.conv, Untyped.bind.
    eapply under_call.
    + exact (H Γ x y eq_refl eq_refl eq_refl).
    + now apply IH.
Qed.

Context (translated :
  trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations).

Local Lemma names_compare (Γ : Ast.Env.context) i j :
  Nat.eqb (K.name_index (length Γ) i) (K.name_index (length Γ) j) = Nat.eqb i j.
Proof.
  destruct (Nat.eqb i j) eqn:equal.
  - apply Nat.eqb_eq in equal. subst. apply Nat.eqb_refl.
  - apply Nat.eqb_neq in equal. apply Nat.eqb_neq. intro same.
    apply (f_equal (K.relative_index (length Γ))) in same.
    now rewrite !K.relative_name_index in same.
Qed.

Local Lemma after_returns tree next :
  conversion_returns (after tree next) (Some true) ->
  conversion_returns tree (Some true) /\ conversion_returns (next tt) (Some true).
Proof.
  unfold after.
  induction tree as [[[|]|]|P continuation IH|q continuation IH]; cbn [orec_bind]; intro run.
  - split; [constructor|exact run].
  - apply return_sound_value in run. discriminate.
  - apply return_sound_value in run. discriminate.
  - apply guard_returns in run as [evidence tail].
    destruct (IH evidence tail) as [first last].
    split; [econstructor; exact first|exact last].
  - depelim run. destruct (IH answer ltac:(assumption)) as [first last].
    split; [econstructor; eassumption|exact last].
Qed.

Local Abbreviation semantic :=
  (returns_under declarations universes
    (sound_request (Σ := Σ) (declarations := declarations))).

Local Lemma semantic_after tree next :
  semantic tree (Some true) -> semantic (next tt) (Some true) ->
  semantic (Untyped.and_then tree next) (Some true).
Proof.
  unfold Untyped.and_then, returns_under.
  induction tree as [value|P continuation IH|q continuation IH];
    cbn [Untyped.bind]; intros first last.
  - depelim first. exact last.
  - depelim first. econstructor. eapply IH; eassumption.
  - depelim first. econstructor; [eassumption|]. eapply IH; eassumption.
Qed.

Local Definition read_signatures size depth (ds : TemplateBasicAst.mfixpoint Ast.term) :=
  map (TemplateBasicAst.map_def (K.map_free (K.name_index size) 0)
    (K.map_free (K.name_index size) depth)) ds.

Local Lemma signature_replies Γ dl dr ds es :
  conversion_returns (compare_signatures (K.read_context Γ)
    (read_signatures (length Γ) dl ds) (read_signatures (length Γ) dr es)) (Some true) ->
  semantic (Untyped.all_pairs (fun d e =>
    if Nat.eqb (TemplateBasicAst.rarg d) (TemplateBasicAst.rarg e) &&
      ReflectEq.eqb (binder_relevance (TemplateBasicAst.dname d))
        (binder_relevance (TemplateBasicAst.dname e)) then
      Untyped.conv Γ (TemplateBasicAst.dtype d) (TemplateBasicAst.dtype e)
    else Untyped.pure (Some false)) ds es) (Some true).
Proof.
  induction ds as [|d ds IH] in es |- *; destruct es as [|e es];
    cbn [read_signatures map compare_signatures TemplateBasicAst.map_def
      TemplateBasicAst.rarg TemplateBasicAst.dname TemplateBasicAst.dtype Untyped.all_pairs];
    intro execution.
  - constructor.
  - apply return_sound_value in execution. discriminate.
  - apply return_sound_value in execution. discriminate.
  - destruct (_ && _); [|apply return_sound_value in execution; discriminate].
    unfold and_then in execution. depelim execution.
    destruct answer as [[|]|]; try (apply return_sound_value in execution; discriminate).
    unfold Untyped.and_then, Untyped.conv, Untyped.bind.
    eapply under_call.
    + exact (H Γ (TemplateBasicAst.dtype d) (TemplateBasicAst.dtype e) eq_refl eq_refl eq_refl).
    + now apply IH.
Qed.

Local Lemma read_fix_context_length Γ ds :
  length (template_fix_context ds ++ Γ) = length ds + length Γ.
Proof. unfold template_fix_context. rewrite length_app, length_rev, MRList.mapi_length. reflexivity. Qed.

Local Lemma body_replies Γ ds es :
  conversion_returns (compare_arguments (K.read_context Γ)
    (map (fun d => K.map_free (K.name_index (length Γ)) 0 (TemplateBasicAst.dbody d)) ds)
    (map (fun d => K.map_free (K.name_index (length Γ)) 0 (TemplateBasicAst.dbody d)) es))
    (Some true) ->
  semantic (Untyped.all_pairs (fun d e =>
    Untyped.conv Γ (TemplateBasicAst.dbody d) (TemplateBasicAst.dbody e)) ds es) (Some true).
Proof.
  induction ds as [|d ds IH] in es |- *; destruct es as [|e es];
    cbn [map compare_arguments Untyped.all_pairs]; intro execution.
  - constructor.
  - apply return_sound_value in execution. discriminate.
  - apply return_sound_value in execution. discriminate.
  - unfold and_then in execution. depelim execution.
    destruct answer as [[|]|]; try (apply return_sound_value in execution; discriminate).
    unfold Untyped.and_then, Untyped.conv, Untyped.bind.
    eapply under_call.
    + exact (H Γ (TemplateBasicAst.dbody d) (TemplateBasicAst.dbody e) eq_refl eq_refl eq_refl).
    + now apply IH.
Qed.

Local Lemma recursive_replies Γ ds es :
  conversion_returns (compare_recursive (K.read_context Γ)
    (read_signatures (length Γ) (length ds) ds)
    (read_signatures (length Γ) (length es) es)) (Some true) ->
  semantic (Untyped.recursive_block Γ ds es) (Some true).
Proof.
  unfold compare_recursive, Untyped.recursive_block.
  unfold read_signatures at 1 2. rewrite !length_map, K.read_context_length.
  destruct (Nat.eqb (length ds) (length es)) eqn:count; intro execution.
  2: apply return_sound_value in execution; discriminate.
  apply after_returns in execution as [signatures bodies].
  apply Nat.eqb_eq in count.
  cbv beta zeta in bodies.
  assert (context_read : K.recursive_context (K.read_context Γ)
    (map (TemplateBasicAst.map_def (K.map_free (K.name_index (length Γ)) 0)
      (K.map_free (K.name_index (length Γ)) (length ds))) ds) =
    K.read_context (template_fix_context ds ++ Γ)).
  { apply K.recursive_context_read. }
  unfold read_signatures in bodies.
  rewrite context_read, !map_map, !length_map in bodies.
  assert (opened : forall depth (defs : TemplateBasicAst.mfixpoint Ast.term),
    length defs = depth ->
    map (fun x => K.syntax (K.open_binders (length Γ) depth
      (K.encode (TemplateBasicAst.dbody
        (TemplateBasicAst.map_def (K.map_free (K.name_index (length Γ)) 0)
          (K.map_free (K.name_index (length Γ)) (length defs)) x))))) defs =
    map (fun d => K.map_free (K.name_index (depth + length Γ)) 0
      (TemplateBasicAst.dbody d)) defs).
  { intros depth defs <-. apply map_ext. intro d. cbn [TemplateBasicAst.map_def TemplateBasicAst.dbody].
    change (K.syntax (K.open_binders (length Γ) (length defs)
      (K.read_at (length Γ) (length defs) (TemplateBasicAst.dbody d))) =
      K.map_free (K.name_index (length defs + length Γ)) 0 (TemplateBasicAst.dbody d)).
    now rewrite K.open_binders_read. }
  rewrite opened in bodies by reflexivity.
  rewrite opened in bodies by reflexivity.
  rewrite <- count in bodies.
  apply semantic_after.
  - now apply signature_replies in signatures.
  - apply body_replies. now rewrite read_fix_context_length.
Qed.

Local Lemma relevances_length xs ys :
  Untyped.context_relevances xs ys = true -> length xs = length ys.
Proof.
  unfold Untyped.context_relevances. rewrite lazy_forallb2_forallb2.
  apply forallb2_length.
Qed.

Local Lemma case_under_reply Γ names fields lhs rhs answer :
  length fields = length names ->
  reply_sound
    (case_under (K.read_context Γ) names (H.read_telescope (length Γ) 0 fields)
      (K.map_free (K.name_index (length Γ)) (length names) lhs)
      (K.map_free (K.name_index (length Γ)) (length names) rhs)) answer ->
  comparison_sound (Σ := Σ) (fields ++ Γ) lhs rhs answer.
Proof.
  intros len certified. unfold case_under in certified. rewrite K.read_context_length in certified.
  rewrite H.extend_telescope_read in certified.
  rewrite <- len in certified.
  change (reply_sound (compare (K.read_context (fields ++ Γ))
    (K.open_binders (length Γ) (length fields) (K.read_at (length Γ) (length fields) lhs))
    (K.open_binders (length Γ) (length fields) (K.read_at (length Γ) (length fields) rhs)))
    answer) in certified.
  rewrite !K.open_binders_read, <- length_app in certified.
  exact (certified (fields ++ Γ) lhs rhs eq_refl eq_refl eq_refl).
Qed.

Local Lemma branches_replies Γ ci md body p predctx index lhs rhs :
  template_predicate_context ci md body p = Some predctx ->
  conversion_returns
    (compare_branches (K.read_context Γ) ci md body
      (Ast.map_predicate_k id (K.map_free (K.name_index (length Γ))) 0 p)
      index (Ast.map_branches_k (K.map_free (K.name_index (length Γ))) 0 lhs)
      (Ast.map_branches_k (K.map_free (K.name_index (length Γ))) 0 rhs)) (Some true) ->
  semantic (Untyped.case_branches Γ ci md body p index lhs rhs) (Some true).
Proof.
  intro motive. induction lhs as [|[left_names left_body] lhs IH] in index, rhs |- *;
    destruct rhs as [|[right_names right_body] rhs];
    cbn [map compare_branches Untyped.case_branches Ast.map_branch Ast.bcontext Ast.bbody];
    intro execution.
  - constructor.
  - apply return_sound_value in execution. discriminate.
  - apply return_sound_value in execution. discriminate.
  - destruct (Untyped.context_relevances left_names right_names) eqn:relevances;
      [|apply return_sound_value in execution; discriminate].
    destruct (nth_error (Ast.Env.ind_ctors body) index) as [constructor|];
      [|apply return_sound_value in execution; discriminate].
    unfold Ast.map_predicate_k in execution.
    cbn [Ast.pparams Ast.puinst id] in execution.
    unfold id in execution. rewrite !Nat.add_0_r in execution.
    rewrite K.read_context_length, H.case_fields_read in execution.
    unfold template_branch_application.
    destruct (template_fields_context ci.(ci_ind) (Ast.puinst p) md constructor
      (Ast.pparams p) left_names) as [fields|] eqn:field_map;
      [|apply return_sound_value in execution; discriminate].
    cbn [option_map] in execution.
    assert (parameter_values : exists values,
      template_parameter_values md (Ast.puinst p) (Ast.pparams p) = Some values).
    { unfold template_fields_context in field_map.
      destruct (template_parameter_values md (Ast.puinst p) (Ast.pparams p)) as [values|];
        [now exists values|discriminate]. }
    destruct parameter_values as [values parameters]. rewrite parameters.
    unfold template_motive. rewrite motive.
    assert (len : length fields = length left_names).
    { unfold template_fields_context in field_map. rewrite parameters in field_map.
      exact (proj1 (H.context_names_length _ _ _ field_map)). }
    unfold and_then in execution. depelim execution.
    destruct answer as [[|]|]; try (apply return_sound_value in execution; discriminate).
    unfold Untyped.and_then, Untyped.conv, Untyped.bind.
    eapply under_call.
    + eapply case_under_reply; [exact len|].
      replace (length right_names) with (length left_names) in H
        by (now apply relevances_length).
      exact H.
    + apply IH. unfold Ast.map_predicate_k.
      unfold id. rewrite Nat.add_0_r. exact execution.
Qed.

Local Lemma case_replies Γ ci p q lhs rhs lefts rights :
  conversion_returns
    (compare_case declarations universes (K.read_context Γ) ci
      (Ast.map_predicate_k id (K.map_free (K.name_index (length Γ))) 0 p)
      (Ast.map_predicate_k id (K.map_free (K.name_index (length Γ))) 0 q)
      (K.map_free (K.name_index (length Γ)) 0 lhs)
      (K.map_free (K.name_index (length Γ)) 0 rhs)
      (Ast.map_branches_k (K.map_free (K.name_index (length Γ))) 0 lefts)
      (Ast.map_branches_k (K.map_free (K.name_index (length Γ))) 0 rights)) (Some true) ->
  semantic (Untyped.case_step declarations universes Γ ci p q lhs rhs lefts rights) (Some true).
Proof.
  unfold compare_case, Untyped.case_step.
  destruct (template_inductive declarations (ci_ind ci)) as [[md body]|];
    [|intro execution; apply return_sound_value in execution; discriminate].
  intro execution.
  apply after_returns in execution as [instances execution].
  apply after_returns in execution as [parameters execution].
  apply after_returns in execution as [indices execution].
  apply semantic_after; [apply return_sound_value in instances; rewrite <- instances; constructor|].
  apply semantic_after; [apply argument_replies; exact parameters|].
  apply semantic_after.
  { cbn [Ast.map_predicate_k Ast.pinvert] in indices.
    destruct (Ast.pinvert p), (Ast.pinvert q);
      cbn [option_map] in indices; try solve [apply return_sound_value in indices; discriminate].
    - apply argument_replies; exact indices.
    - constructor. }
  unfold and_then in execution. depelim execution.
  destruct answer as [[|]|]; try (apply return_sound_value in execution; discriminate).
  unfold Untyped.and_then, Untyped.conv, Untyped.bind.
  eapply under_call.
  - match goal with
    | certified : reply_sound _ _ |- _ =>
      exact (certified Γ lhs rhs eq_refl eq_refl eq_refl)
    end.
  - cbn [Ast.map_predicate_k Ast.pcontext] in execution.
    destruct (Untyped.context_relevances (Ast.pcontext p) (Ast.pcontext q)) eqn:relevances;
      [|apply return_sound_value in execution; discriminate].
    rewrite K.read_context_length in execution.
    rewrite H.case_predicate_read in execution.
    destruct (template_predicate_context ci md body p) as [fields|] eqn:field_map;
      [|apply return_sound_value in execution; discriminate].
    cbn [option_map] in execution.
    assert (len : length fields = length (Ast.pcontext p)).
    { unfold template_predicate_context in field_map.
      destruct (template_indices_context (Ast.puinst p) md body (Ast.pparams p)) as [raw_indices|];
        [|discriminate].
      destruct (Ast.pcontext p) as [|self names]; [discriminate|].
      destruct (template_context_names names raw_indices) as [named|] eqn:names_map;
        [|discriminate].
      injection field_map as <-. cbn [length]. f_equal.
      exact (proj1 (H.context_names_length _ _ _ names_map)). }
    unfold and_then in execution. depelim execution.
    destruct answer as [[|]|]; try (apply return_sound_value in execution; discriminate).
    eapply under_call.
    + eapply case_under_reply; [exact len|].
      rewrite !Nat.add_0_r in H0.
      replace (length (Ast.pcontext q)) with (length (Ast.pcontext p)) in H0
        by (now apply relevances_length).
      exact H0.
    + eapply branches_replies; eassumption.
Qed.

Local Lemma neutral_replies Γ t u :
  conversion_returns
    (compare_neutral_step declarations universes (K.read_context Γ)
      (K.read (length Γ) t) (K.read (length Γ) u)) (Some true) ->
  returns_under declarations universes
    (sound_request (Σ := Σ) (declarations := declarations))
    (Untyped.neutral_step declarations universes Γ t u) (Some true).
Proof.
  unfold Untyped.neutral_step, compare_neutral_step.
  destruct (_ && _ && _) eqn:shortcut; [intro; constructor|].
  destruct t as [n|name|key es|s|t kind T|na T B|na T b|na v T b|f xs
    |kn uu|ii uu|ii idx uu|ci pr recv branches|p t|defs k|defs k|w|x|str|uu xs d T|ii numeral];
  destruct u as [n0|name0|key0 es0|s0|u kind0 U|nb U D|nb U c|nb v0 U c|g ys
    |kn0 vv|jj vv|jj idx0 vv|ci0 pr0 recv0 branches0|p0 u|defs0 l|defs0 l|w0|x0|str0|vv ys e U|jj numeral0];
    cbn [compare_neutral_step K.read K.read_at K.syntax K.map_free_shared syntax_equal
      K.map_free K.map_free_step];
    try (intros execution; apply return_sound_value in execution; discriminate).
  - rewrite !Nat.sub_0_r.
    rewrite (proj2 (Nat.ltb_ge n 0) (Nat.le_0_l n)),
      (proj2 (Nat.ltb_ge n0 0) (Nat.le_0_l n0)).
    cbn [Nat.add]. rewrite names_compare.
    intro execution. apply return_sound_value in execution. rewrite execution. constructor.
  - rewrite !length_map.
    destruct (Nat.eqb (length xs) (length ys)); [|intro execution; inversion execution].
    (* Head classification does not inspect binder indices. *)
    assert (heads : Untyped.global_heads universes
      (K.map_free (K.name_index (length Γ)) 0 f) (K.map_free (K.name_index (length Γ)) 0 g) =
      Untyped.global_heads universes f g) by (destruct f, g; reflexivity).
    rewrite heads.
    destruct (Untyped.global_heads universes f g) as [[[|]|]|];
      try solve [intro execution; apply return_sound_value in execution; discriminate].
    + apply argument_replies.
    + unfold and_then. intro execution. depelim execution.
      destruct answer as [[|]|]; try (apply return_sound_value in execution; discriminate).
      unfold Untyped.and_then, Untyped.neutral, Untyped.bind.
      eapply under_call.
      * exact (H Γ f g eq_refl eq_refl eq_refl).
      * now apply argument_replies.
  - intro execution. apply return_sound_value in execution. rewrite execution. constructor.
  - intro execution. apply return_sound_value in execution. rewrite execution. constructor.
  - intro execution. apply return_sound_value in execution. rewrite execution. constructor.
  - destruct (ReflectEq.eqb ci ci0) eqn:info;
      [apply case_replies|intro execution; inversion execution].
  - destruct (ReflectEq.eqb p p0); [|intro execution; inversion execution].
    intro execution. depelim execution. apply return_sound_value in execution. subst answer.
    unfold Untyped.neutral. eapply under_call.
    + exact (H Γ t u eq_refl eq_refl eq_refl).
    + constructor.
  - rewrite !Nat.add_0_r.
    change (conversion_returns
      (if Nat.eqb k l then compare_recursive (K.read_context Γ)
        (read_signatures (length Γ) (length defs) defs)
        (read_signatures (length Γ) (length defs0) defs0)
       else o_ret (Some false)) (Some true) ->
      semantic (if Nat.eqb k l then Untyped.recursive_block Γ defs defs0
                else Untyped.pure (Some false)) (Some true)).
    destruct (Nat.eqb k l); [apply recursive_replies|intro run; inversion run].
  - rewrite !Nat.add_0_r.
    change (conversion_returns
      (if Nat.eqb k l then compare_recursive (K.read_context Γ)
        (read_signatures (length Γ) (length defs) defs)
        (read_signatures (length Γ) (length defs0) defs0)
       else o_ret (Some false)) (Some true) ->
      semantic (if Nat.eqb k l then Untyped.recursive_block Γ defs defs0
                else Untyped.pure (Some false)) (Some true)).
    destruct (Nat.eqb k l); [apply recursive_replies|intro run; inversion run].
  - intro execution. apply return_sound_value in execution. rewrite execution. constructor.
  - intro execution. apply return_sound_value in execution. rewrite execution. constructor.
  - intro execution. apply return_sound_value in execution. rewrite execution. constructor.
  - destruct (template_instance_compare universes [uu] [vv]) as [[|]|] eqn:instances;
      try solve [intro execution; apply return_sound_value in execution; discriminate].
    unfold and_then. intro execution. depelim execution.
    destruct answer as [[|]|]; try (apply return_sound_value in execution; discriminate).
    depelim execution.
    destruct answer as [[|]|]; try (apply return_sound_value in execution; discriminate).
    unfold Untyped.and_then, Untyped.conv, Untyped.bind, Untyped.pure.
    eapply under_call; [eapply H; reflexivity|].
    eapply under_call; [eapply H0; reflexivity|].
    now apply argument_replies.
Qed.

Local Lemma neutral_step_reply Γ t u result :
  conversion_returns
    (compare_neutral_step declarations universes (K.read_context Γ)
      (K.read (length Γ) t) (K.read (length Γ) u)) result ->
  neutral_sound (Σ := Σ) Γ t u result.
Proof.
  intros execution ->.
  refine (neutral_step_sound wfΣ hInj hHeads hNorm hComparison
    (declarations := declarations) (backend := completed) _ Γ t u (Some true) _ eq_refl).
  - apply (untyped_case_sound wfΣ hInj hHeads hNorm hComparison).
    exact (completed_untyped_source wfΣ hInj hHeads hNorm hComparison declarations translated).
  - now apply neutral_replies.
Qed.

Local Lemma closed_lookup_type (Γ : context) index decl :
  PCUICAst.closed_ctx Γ = true -> nth_error Γ index = Some decl ->
  PCUICAst.closedn (length Γ - S index) decl.(decl_type) = true.
Proof.
  induction Γ as [|d rest IH] in index |- *; intros closed found.
  - destruct index; discriminate.
  - rewrite PCUICClosed.closedn_ctx_cons in closed.
    apply andb_true_iff in closed as [tail head].
    destruct index as [|index].
    + injection found as <-. unfold test_decl in head.
      replace (length (d :: rest) - 1) with (length rest) by (cbn [length]; lia).
      cbn [Nat.add] in head.
      destruct (decl_body d) in head; auto using andb_true_iff.
    + exact (IH index tail found).
Qed.

Local Lemma record_fields_read (Γ : Ast.Env.context) carrier :
  Untyped.record_projections_of declarations (K.syntax (K.read (length Γ) carrier)) =
  Untyped.record_projections_of declarations carrier.
Proof.
  unfold Untyped.record_projections_of, K.read, K.read_at, K.map_free_shared, syntax_equal.
  cbn [K.syntax]. rewrite H.map_free_decompose.
  destruct (AstUtils.decompose_app carrier) as [head args].
  destruct head; cbn [K.map_free K.map_free_step]; try reflexivity.
Qed.

Local Lemma local_record_source Γ subject assigned fields :
  typing Σ Γ subject assigned ->
  local_record_fields declarations (K.read_context (trans_local Γ))
    (K.read (length (trans_local Γ)) (trans subject)) = Some fields ->
  ∥ { principal : term & PCUICArityRaise.Raise Σ Γ principal assigned ×
    { s : sort & typing Σ Γ principal (tSort s) ×
      (Untyped.record_projections_of declarations (trans principal) = Some fields) } } ∥.
Proof.
  intros typed selected.
  destruct (trans subject) eqn:erased;
    cbn [local_record_fields K.read K.read_at K.map_free_shared syntax_equal
      K.syntax K.map_free K.map_free_step] in selected; try discriminate.
  rewrite (proj2 (Nat.ltb_ge n 0) (Nat.le_0_l n)), Nat.sub_0_r in selected.
  cbn [Nat.add] in selected.
  destruct (nth_error Γ n) as [decl|] eqn:found.
  2: { rewrite K.lookup_read_context in selected.
       unfold trans_local in selected. now rewrite nth_error_map, found in selected. }
  assert (lookup : nth_error (trans_local Γ) n = Some (trans_decl decl))
    by (unfold trans_local; now rewrite nth_error_map, found).
  assert (scoped : Ast.closedn (length (trans_local Γ) - S n)
    (TemplateBasicAst.decl_type (trans_decl decl)) = true).
  { rewrite trans_local_length. cbn [trans_decl TemplateBasicAst.decl_type].
    apply nested_trans_closed.
    exact (closed_lookup_type Γ n decl (PCUICClosedTyp.closed_wf_local wfΣ (typing_wf_local typed)) found). }
  rewrite (K.lookup_read_type _ _ _ lookup scoped) in selected.
  cbn [TemplateBasicAst.decl_type trans_decl] in selected.
  rewrite record_fields_read in selected.
  pose proof (source := completed_untyped_source wfΣ hInj hHeads hNorm hComparison declarations translated).
  destruct (source_infer_total _ _ _ source _ _ _ typed) as [w [principal [[[same proof] raised] observed]]].
  pose proof (direct := TemplateConversionTwoContextsReader.template_split_infer_source_rel
    (backend := completed) universes Γ n decl found).
  rewrite erased in observed.
  pose proof (agrees := PFix.graph_functional (@template_split_body declarations universes completed)
    _ _ _ observed direct).
  injection agrees as agrees. rewrite <- trans_lift, <- agrees in selected.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) proof) as [s sorted].
  constructor. exists principal. split; [exact raised|].
  exists s. now split.
Qed.

Local Lemma record_argument_pairs Γ (fields : list Ast.term -> Ast.term -> list Ast.term)
    ind md id rmd rid ui parameters lhs rhs kn count npars instance :
  trans_minductive_body kn md = Some rmd ->
  trans_one_ind_body kn count npars instance id = Some rid ->
  fields = (fun _ x => template_record_projections ind rmd.(Ast.Env.ind_npars) rid.(Ast.Env.ind_projs) x) ->
  conversion_returns (compare_record_fields (K.read_context (trans_local Γ)) fields
    (K.read (length (trans_local Γ)) (trans lhs)) (K.read (length (trans_local Γ)) (trans rhs))) (Some true) ->
  ∥ All2 (untyped_convertible (Σ := Σ) Γ)
     (PCUICCumulativitySpec.record_projections ind md id ui parameters lhs)
     (PCUICCumulativitySpec.record_projections ind md id ui parameters rhs) ∥.
Proof.
  intros block one -> observed.
  unfold compare_record_fields in observed.
  unfold template_record_projections at 1 2 in observed.
  assert (projects : forall raw, MRList.mapi
    (fun i d => Ast.tProj {| proj_ind := ind; proj_npars := rmd.(Ast.Env.ind_npars); proj_arg := i |}
      (K.syntax (K.read (length (trans_local Γ)) raw))) rid.(Ast.Env.ind_projs) =
    map (K.map_free (K.name_index (length (trans_local Γ))) 0)
      (template_record_projections ind rmd.(Ast.Env.ind_npars) rid.(Ast.Env.ind_projs) raw)).
  { intro raw. unfold template_record_projections. rewrite MRList.map_mapi.
    apply MRList.mapi_ext. reflexivity. }
  rewrite !projects in observed.
  apply argument_replies in observed.
  rewrite <- (template_record_projections_trans ind md id rmd rid ui parameters lhs _ _ _ _ block one),
    <- (template_record_projections_trans ind md id rmd rid ui parameters rhs _ _ _ _ block one) in observed.
  apply under_all_conv_true in observed. apply Forall2_map_inv in observed.
  constructor. apply Forall2_All2. eapply Forall2_impl; [exact observed|].
  intros p q h. exact (h eq_refl Γ p q eq_refl eq_refl eq_refl).
Qed.

Local Lemma record_local_join Γ lhs rhs X Y fields
    (related : comparable_types (Σ := Σ) Γ X Y) :
  typing Σ Γ lhs X -> typing Σ Γ rhs Y ->
  local_record_fields declarations (K.read_context (trans_local Γ))
    (K.read (length (trans_local Γ)) (trans lhs)) = Some fields ->
  conversion_returns (compare_record_fields (K.read_context (trans_local Γ)) fields
    (K.read (length (trans_local Γ)) (trans lhs)) (K.read (length (trans_local Γ)) (trans rhs))) (Some true) ->
  TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ lhs rhs.
Proof.
  intros left right selected observed.
  destruct (local_record_source _ _ _ _ left selected) as [[P [raised [s [sorted found]]]]].
  unfold Untyped.record_projections_of in found.
  destruct (AstUtils.decompose_app (trans P)) as [head arguments] eqn:decomposed.
  destruct head; try discriminate.
  match goal with instance : Instance.t |- _ => rename instance into ui end.
  destruct (template_inductive declarations ind) as [[rmd rid]|] eqn:lookup; try discriminate.
  destruct (template_eta_record rid) eqn:record; try discriminate.
  injection found as fields_eq.
  destruct (TemplateConversionSimulations.TemplateConversionSimulation.template_trans_inductive_inv
    wfΣ hInj hNorm sorted decomposed) as [parameters [core _]].
  rewrite (UntypedRecordSoundness.surface_core_strip_up_sorted wfΣ hInj hNorm _ sorted) in core.
  destruct (UntypedRecordSoundness.chain_strip_up _ _ _ sorted) as [sI [sortedI chI]].
  rewrite core in sortedI, chI.
  pose proof (chIX := UntypedRecordSoundness.raise_from_ind wfΣ hInj hNorm sortedI
    (PCUICArityRaise.raise_chain_left Σ (chain_sym chI) raised)).
  pose proof (left_ind := chain_retype wfΣ (chain_sym chIX) left).
  assert (right_ind : typing Σ Γ rhs (tInd ind ui parameters)).
  { destruct related as [[chain|(s1 & s2 & -> & ->)]|arity].
    - exact (chain_retype wfΣ (chain_sym (PCUICConversionChain.chain_trans chIX chain)) right).
    - exfalso. eapply (TemplateConversionSimulations.TemplateConversionSimulation.chain_sort_inductive_absurd
        wfΣ hInj hNorm (typing_wf_local left) (PCUICWfUniverses.typing_wf_sort wfΣ left)).
      exact (chain_sym chIX).
    - exfalso. destruct arity as (na & sA & sB & D & B & na' & sA' & sB' & D' & B' & l & l' & [[[[eX _] _] _] _]).
      destruct (annotated_typing_boundary (wfΣ := wfΣ) left) as [sX sortedX].
      exact (ind_chain_arity_absurd wfΣ hInj hNorm sortedI sortedX eX chIX). }
  destruct (inversion_tInd sortedI) as [md [id [_ [declared _]]]].
  pose proof (environment := template_completed_environment_view wfΣ declarations translated).
  assert (eta : eta_record id = true).
  { destruct (eta_record id) eqn:eligible; [reflexivity|].
    pose proof (template_view_nonrecord _ _ environment _ _ _ declared eligible) as no.
    rewrite lookup in no. cbn in no. congruence. }
  destruct (eta_record_inv eta) as [cd [ctors _]].
  assert (constructor_declared : declared_constructor Σ (ind, 0) md id cd).
  { split; [exact declared|cbn; now rewrite ctors]. }
  destruct (template_view_constructor _ _ environment ind 0 md id cd constructor_declared)
    as [rmd' [rid' [[block one] found']]].
  rewrite found' in lookup. injection lookup as block_eq body_eq. subst rmd' rid'.
  destruct (record_argument_pairs Γ fields ind md id rmd rid ui parameters lhs rhs _ _ _ _
    block one (eq_sym fields_eq) observed) as [pairs].
  destruct (PCUICConversionCongruence.record_eta_walk (sq wfΣ) constructor_declared eta (sq left_ind)) as [walkL].
  destruct (PCUICConversionCongruence.record_eta_walk (sq wfΣ) constructor_declared eta (sq right_ind)) as [walkR].
  destruct (PCUICConversionCongruence.record_eta_telescope_wf (sq wfΣ) constructor_declared (sq left_ind))
    as [local].
  destruct (UntypedRecordSoundness.untyped_telescope_walk wfΣ hInj hHeads hNorm hComparison
    Γ (List.rev (cstr_telescope ind md cd ui)) [] [] [] _ _ local
    (PCUICSubstCongr.conv_subslet2_nil Γ) ltac:(rewrite subst_telescope_empty; exact walkL)
    ltac:(rewrite subst_telescope_empty; exact walkR)
    (All2_app _ _ _ _ _ _ _
      (UntypedRecordSoundness.all2_untyped_refl wfΣ hInj hHeads hNorm hComparison Γ parameters) pairs))
    as [walk].
  rewrite subst_telescope_empty in walk.
  destruct (PCUICConversionCongruence.record_eta_conversion_walk (sq wfΣ) constructor_declared eta
    (sq left_ind) (sq right_ind) (sq walk)) as [converted].
  exact (conversion_join wfΣ converted).
Qed.

Local Lemma flip_comparable Γ X Y :
  comparable_types (Σ := Σ) Γ X Y -> comparable_types (Σ := Σ) Γ Y X.
Proof.
  intros [[chain|(sx & sy & ex & ey)]|
    (na & sA & sB & D & B & na' & sA' & sB' & D' & B' & l & l' & [[[[eX eB] eY] eB'] chain])].
  - exact (inl (inl (chain_sym chain))).
  - left; right. exists sy, sx. now split.
  - right. exists na', sA', sB', D', B', na, sA, sB, D, B, l', l.
    repeat split; try assumption. exact (chain_sym chain).
Qed.

Local Lemma compare_other_sound Γ t u result :
  conversion_returns (compare_other declarations universes (K.read_context Γ)
    (K.read (length Γ) t) (K.read (length Γ) u)) result ->
  comparison_sound (Σ := Σ) Γ t u result.
Proof.
  unfold compare_other.
  destruct (local_record_fields declarations (K.read_context Γ) (K.read (length Γ) t)) as [fields|] eqn:left.
  2: destruct (local_record_fields declarations (K.read_context Γ) (K.read (length Γ) u)) as [fields|] eqn:right.
  3: { intro observed. exact (neutral_convertible_sound wfΣ hInj hHeads hNorm hComparison
    (neutral_step_reply _ _ _ _ observed)). }
  all: intros observed -> Δ lhs rhs -> -> -> X Y typedL typedR related.
  all: refine (convertible_of_joins wfΣ hInj hHeads hNorm hComparison _ X Y typedL typedR related).
  - exact (record_local_join _ _ _ _ _ _ related typedL typedR left observed).
  - pose proof (join := record_local_join _ _ _ _ _ _ (flip_comparable _ _ _ related) typedR typedL right observed).
    intros A B atA atB. destruct (join _ _ atB atA) as [(v & w & cR & cL & same)].
    constructor. exists w, v. split; [exact cL|]. split; [exact cR|now symmetry].
Qed.

Local Lemma residuals_sound Γ t u result :
  conversion_returns
    (compare_residuals declarations universes (K.read_context Γ)
      (K.read (length Γ) t) (K.read (length Γ) u)) result ->
  comparison_sound (Σ := Σ) Γ t u result.
Proof.
  unfold compare_residuals.
  destruct (eqb_template_term (K.syntax (K.read (length Γ) t))
    (K.syntax (K.read (length Γ) u))) eqn:equal.
  { intro execution. apply return_sound_value in execution. subst result.
    now apply equal_read_sound. }
  destruct t, u; cbn [K.read K.read_at K.syntax K.map_free_shared syntax_equal
    K.map_free K.map_free_step];
    try (intros execution; apply return_sound_value in execution; subst result; discriminate).
  all: try solve [
    intro execution; apply return_sound_value in execution; subst result;
    apply (sort_head_sound wfΣ hInj hHeads hNorm hComparison
      (declarations := declarations) (backend := completed)); constructor].
  all: try solve [
    destruct (ReflectEq.eqb na.(binder_relevance) na0.(binder_relevance)) eqn:relevance;
    [|intros execution; apply return_sound_value in execution; subst result; discriminate];
    unfold and_then; intro execution; depelim execution;
    destruct answer as [[|]|]; try (apply return_sound_value in execution; subst result; discriminate);
    eapply (product_head_sound wfΣ hInj hNorm hComparison
      (declarations := declarations) (backend := completed));
    cbn [Untyped.head_step]; rewrite relevance;
    unfold Untyped.and_then, Untyped.conv, Untyped.bind;
    eapply under_call;
      [cbn [sound_request]; exact (H Γ t1 u1 eq_refl eq_refl eq_refl)
      |eapply under_call; [cbn [sound_request]; eapply binder_reply; exact execution|constructor]]].
  all: try solve [
    intros execution;
    exact (compare_other_sound _ _ _ _ execution)].
  all: intros execution;
    apply (lambda_head_sound wfΣ hInj hHeads hNorm hComparison
      (declarations := declarations) (backend := completed)); [reflexivity|];
    cbn [Untyped.head_step Untyped.conv];
    eapply under_call;
      [cbn [sound_request]; eapply binder_reply;
        try rewrite <- H.eta_body_read; exact execution
      |constructor].
Qed.

Local Definition head_certificate
  (head : K.context -> relevance -> K.term -> partial K.term) :=
  forall Γ subject A s result,
    typing Σ Γ subject A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
    head (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans subject)) ↦ result ->
    ∥ { target : term & (result = K.read (length Γ) (trans target)) ×
      (Σ ⨾ Γ ⊢ subject ≡ target : A) } ∥.

Local Lemma step_sound head q result :
  head_certificate head ->
  conversion_returns (compare_step declarations universes head q) result ->
  reply_sound q result.
Proof.
  intro head_sound. destruct q as [locals lhs rhs|locals lhs rhs].
  2: { intros execution Γ t u -> -> ->. now apply neutral_step_reply. }
  intros execution Γ t u -> -> -> accepted Γ' left right -> -> ->.
  subst result. intros A B left_typed right_typed comparable.
  pose proof (template_completed_environment_view wfΣ declarations translated) as view.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) left_typed) as [sA sorted_left].
  change (conversion_returns (compare_step declarations universes head
    (compare (K.read_context (trans_local Γ')) (K.read (length (trans_local Γ')) (trans left))
      (K.read (length (trans_local Γ')) (trans right)))) (Some true)) in execution.
  unfold trans_local at 2 3 in execution. rewrite !length_map in execution.
  cbn [compare_step dispatch_comparison id] in execution.
  rewrite (H.term_relevance_typed wfΣ hInj hNorm declarations Γ' left A sA view
    left_typed sorted_left) in execution.
  destruct (relevance_of_sort sA) eqn:left_relevance.
  2: {
    assert (proof_sort : Sort.is_sprop sA = true) by (destruct sA; cbn [relevance_of_sort relevance_of_family Sort.to_family Sort.is_sprop] in *; congruence).
    exact (irrelevance_sound wfΣ hInj hNorm hComparison Γ' left right A B A sA
      left_typed right_typed comparable left_typed sorted_left proof_sort). }
  destruct (eqb_template_term (K.syntax (K.read (length Γ') (trans left)))
    (K.syntax (K.read (length Γ') (trans right)))) eqn:equal.
  { pose proof (equal_read_sound (trans_local Γ') (trans left) (trans right)) as sound.
    rewrite trans_local_length in sound.
    exact (sound equal eq_refl Γ' left right eq_refl eq_refl eq_refl
      A B left_typed right_typed comparable). }
  destruct (template_native_disjoint (K.syntax (K.read (length Γ') (trans left)))
    (K.syntax (K.read (length Γ') (trans right)))).
  { apply return_sound_value in execution. discriminate. }
  destruct (annotated_typing_boundary (wfΣ := wfΣ) right_typed) as [sB sorted_right].
  rewrite (H.term_relevance_typed wfΣ hInj hNorm declarations Γ' right B sB view
    right_typed sorted_right) in execution.
  destruct (relevance_of_sort sB) eqn:right_relevance.
  2: { apply return_sound_value in execution. discriminate. }
  assert (relevant_left : Sort.is_sprop sA = false) by (destruct sA; cbn [relevance_of_sort relevance_of_family Sort.to_family Sort.is_sprop] in *; congruence).
  assert (relevant_right : Sort.is_sprop sB = false) by (destruct sB; cbn [relevance_of_sort relevance_of_family Sort.to_family Sort.is_sprop] in *; congruence).
  apply guard_returns in execution as [lhs_ready execution].
  apply guard_returns in execution as [rhs_ready execution].
  assert (lhs_observed : _ ↦ value _ lhs_ready)
    by exact (conj lhs_ready (fun ready => unique_value _ ready lhs_ready)).
  assert (rhs_observed : _ ↦ value _ rhs_ready)
    by exact (conj rhs_ready (fun ready => unique_value _ ready rhs_ready)).
  destruct (head_sound Γ' left A sA _ left_typed sorted_left relevant_left lhs_observed)
    as [[lhs [lhs_encoded lhs_conversion]]].
  destruct (head_sound Γ' right B sB _ right_typed sorted_right relevant_right rhs_observed)
    as [[rhs [rhs_encoded rhs_conversion]]].
  rewrite lhs_encoded, rhs_encoded in execution.
  eapply (comparable_join_conversions wfΣ hInj hNorm comparable left_typed right_typed
    lhs_conversion rhs_conversion).
  assert (sound : comparison_sound (Σ := Σ) (trans_local Γ') (trans lhs) (trans rhs) (Some true)).
  { apply residuals_sound. now rewrite trans_local_length. }
  exact (sound eq_refl Γ' lhs rhs eq_refl eq_refl eq_refl A B
    (snd (conv_typing wfΣ _ _ _ _ lhs_conversion)) (snd (conv_typing wfΣ _ _ _ _ rhs_conversion)) comparable).
Qed.

Local Lemma graph_replies_sound head q tree result :
  head_certificate head ->
  @orec_graph request (fun _ => option bool) (compare_step declarations universes head)
    q tree result -> conversion_returns tree result.
Proof.
  intros head_sound execution. induction execution.
  - constructor.
  - econstructor. eassumption.
  - econstructor; [eapply step_sound|]; eassumption.
Qed.

Local Lemma run_with_head_sound head Γ lhs rhs result :
  head_certificate head ->
  run_with_head declarations universes head (K.read_context Γ)
    (K.read (length Γ) lhs) (K.read (length Γ) rhs) ↦ result ->
  comparison_sound (Σ := Σ) Γ lhs rhs result.
Proof.
  intros head_sound execution. unfold run_with_head in execution.
  set (q := compare (K.read_context Γ) (K.read (length Γ) lhs) (K.read (length Γ) rhs)) in *.
  pose proof (proj2 (computational_pfix_graph_iff
    (compare_step declarations universes head) q result) execution) as evaluated.
  pose proof (step_sound head q result head_sound (graph_replies_sound head q _ result head_sound evaluated)) as sound.
  exact (sound Γ lhs rhs eq_refl eq_refl eq_refl).
Qed.

Theorem run_sound unfolds Γ lhs rhs result :
  run declarations universes unfolds (K.read_context Γ)
    (K.read (length Γ) lhs) (K.read (length Γ) rhs) ↦ result ->
  comparison_sound (Σ := Σ) Γ lhs rhs result.
Proof.
  unfold run. apply run_with_head_sound.
  intros Δ t A s answer typed sorted relevant observed.
  exact (H.reduce_head_typed_result wfΣ hInj hHeads hNorm declarations universes
    unfolds Δ t A s answer (template_constants_of_translation wfΣ translated)
      (template_completed_environment_view wfΣ declarations translated)
      typed sorted relevant observed).
Qed.

Theorem run_sorted_sound unfolds Γ lhs rhs sLeft sRight :
  typing Σ Γ lhs (tSort sLeft) -> typing Σ Γ rhs (tSort sRight) ->
  run declarations universes unfolds (K.read_context (trans_local Γ))
    (K.read (length Γ) (trans lhs)) (K.read (length Γ) (trans rhs)) ↦ Some true ->
  ∥ PCUICConversionChain.Chain Σ Γ lhs rhs ∥.
Proof.
  intros left_sorted right_sorted execution.
  assert (observed : run declarations universes unfolds (K.read_context (trans_local Γ))
    (K.read (length (trans_local Γ)) (trans lhs))
    (K.read (length (trans_local Γ)) (trans rhs)) ↦ Some true).
  { now rewrite trans_local_length. }
  pose proof (run_sound unfolds _ _ _ _ observed) as sound.
  refine (sound eq_refl Γ lhs rhs eq_refl eq_refl eq_refl
    (tSort sLeft) (tSort sRight) left_sorted right_sorted (inl (inr _))).
  exists sLeft, sRight. exact (eq_refl, eq_refl).
Qed.

(** These cases decide conversion before any recursive comparison. *)
Theorem run_irrelevant_complete unfolds Γ lhs rhs A s :
  typing Σ Γ lhs A -> typing Σ Γ A (tSort s) ->
  Sort.is_sprop s = true ->
  run declarations universes unfolds (K.read_context (trans_local Γ))
    (K.read (length Γ) (trans lhs)) (K.read (length Γ) (trans rhs)) ↦ Some true.
Proof.
  intros typed sorted irrelevant.
  pose proof (template_completed_environment_view wfΣ declarations translated) as view.
  pose proof (H.term_relevance_typed wfΣ hInj hNorm declarations Γ lhs A s view
    typed sorted) as marked.
  assert (relevance_of_sort s = Irrelevant) as proof_relevance
    by (destruct s; cbn [relevance_of_sort relevance_of_family Sort.to_family Sort.is_sprop] in *; congruence).
  rewrite proof_relevance in marked.
  unfold run, run_with_head.
  apply (proj1 (computational_pfix_graph_iff
    (compare_step declarations universes (H.reduce_head declarations universes unfolds))
    (compare (K.read_context (trans_local Γ))
      (K.read (length Γ) (trans lhs)) (K.read (length Γ) (trans rhs))) (Some true))).
  unfold graph. cbn [compare_step dispatch_comparison id]. rewrite marked. constructor.
Qed.

End Soundness.

(** Guarded singleton contraction calls encoded type conversion, leaving the
    irrelevant scrutinee untouched. *)
Definition run_singleton declarations universes unfolds locals rel subject :=
  TemplateLNKernelSubstitution.contract_singleton_in_head declarations universes (run declarations universes unfolds) locals rel subject.

Section SingletonSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ)
  (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

Theorem run_singleton_sound declarations unfolds Γ source result :
  trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations ->
  OracleWhnfAtoms.typed_relevant (Σ := Σ) Γ source ->
  run_singleton declarations (template_universes Σ) unfolds
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans source)) ↦ Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  OracleWhnfStatement.reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated typed observed.
  eapply (H.contract_singleton_in_head_reaches wfΣ hInj hNorm); [| |exact typed|exact observed].
  - exact (template_completed_environment_view wfΣ declarations translated).
  - intros Δ X Y s left right guard.
    destruct (run_sorted_sound wfΣ hInj hHeads hNorm hComparison
      (declarations := declarations) translated unfolds Δ X Y s s left right guard) as [chain].
    constructor.
    eapply (chain_conversion_at_sort wfΣ hNorm hInj hComparison);
      eauto using PCUICNormalForms.normal_sort_eqb_refl.
Qed.

End SingletonSoundness.

Section SingletonHead.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison) (unfolds : kername -> bool)
  (locals : K.context).

Local Definition singleton_head_step (subject : K.term) : orec K.term (fun _ => K.term) K.term :=
  orec_bind (o_lift (TemplateLNKernelSubstitution.reduce_head declarations universes unfolds locals Relevant subject))
    (fun exposed =>
      orec_bind (o_lift (run_singleton declarations universes unfolds locals Relevant exposed))
        (fun answer =>
          match answer with Some target => o_rec target o_ret | None => o_ret exposed end)).

(** Run ordinary encoded head steps, then attempt the guarded rule on the
    exposed term. Each successful guard restarts encoded head reduction. *)
Definition reduce_with_singleton (rel : relevance) (subject : K.term) : partial K.term :=
  match rel with
  | Irrelevant => p_ret subject
  | Relevant => computational_pfix singleton_head_step subject
  end.
Local Lemma singleton_head_observe subject exposed answer result :
  H.reduce_head declarations universes unfolds locals Relevant subject ↦ exposed ->
  run_singleton declarations universes unfolds locals Relevant exposed ↦ answer ->
  orec_returns singleton_head_step
    (match answer with Some target => o_rec target o_ret | None => o_ret exposed end) result ->
  reduce_with_singleton Relevant subject ↦ result.
Proof.
  intros head contracted continuation.
  apply (proj1 (computational_pfix_graph_iff singleton_head_step subject result)).
  apply orec_returns_graph. unfold singleton_head_step at 2.
  eapply orec_returns_bind.
  - exact (TemplateConversionTwoContextsInferredTotal.o_lift_returns singleton_head_step _ _ head).
  - eapply orec_returns_bind.
    + exact (TemplateConversionTwoContextsInferredTotal.o_lift_returns singleton_head_step _ _ contracted).
    + exact continuation.
Qed.

Lemma reduce_with_singleton_stop subject exposed :
  H.reduce_head declarations universes unfolds locals Relevant subject ↦ exposed ->
  run_singleton declarations universes unfolds locals Relevant exposed ↦ None ->
  reduce_with_singleton Relevant subject ↦ exposed.
Proof.
  intros head contracted.
  eapply singleton_head_observe; [exact head | exact contracted | constructor].
Qed.

Lemma reduce_with_singleton_advance subject exposed target result :
  H.reduce_head declarations universes unfolds locals Relevant subject ↦ exposed ->
  run_singleton declarations universes unfolds locals Relevant exposed ↦ Some target ->
  reduce_with_singleton Relevant target ↦ result ->
  reduce_with_singleton Relevant subject ↦ result.
Proof.
  intros head contracted continued.
  apply (proj2 (computational_pfix_graph_iff singleton_head_step target result)) in continued.
  eapply singleton_head_observe; [exact head | exact contracted |].
  econstructor; [exact continued | constructor].
Qed.

Local Definition singleton_head_stable (_ : K.term) result :=
  H.head_step declarations universes unfolds locals Relevant result = None /\
  (run_singleton declarations universes unfolds locals Relevant result ↦ None).

Local Opaque H.reduce_head run_singleton.
Local Lemma singleton_head_step_stable :
  funind singleton_head_step (fun _ => True) singleton_head_stable.
Proof.
  intros input _. unfold singleton_head_step.
  cbn [orec_bind o_lift orec_ind_step].
  intros head_ready contraction_ready.
  destruct (value _ contraction_ready) as [next|] eqn:next_result; cbn [orec_ind_step].
  - split; [exact Logic.I|]. intros result stable. exact stable.
  - split.
    + eapply H.reduce_head_stable.
      exact (conj head_ready (fun witness => unique_value _ witness head_ready)).
    + exact (conj contraction_ready (fun witness =>
        eq_trans (unique_value _ witness contraction_ready) next_result)).
Qed.

Theorem reduce_with_singleton_stable subject result :
  reduce_with_singleton Relevant subject ↦ result ->
  H.head_step declarations universes unfolds locals Relevant result = None /\
  (run_singleton declarations universes unfolds locals Relevant result ↦ None).
Proof.
  intro observed. cbn [reduce_with_singleton] in observed.
  apply (proj2 (computational_pfix_graph_iff singleton_head_step subject result)) in observed.
  exact (funind_graph _ _ _ _ _ singleton_head_step_stable Logic.I observed).
Qed.
Local Transparent H.reduce_head run_singleton.

End SingletonHead.

Section SingletonHeadSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations)
  (unfolds : kername -> bool) (Γ : context).

Local Abbreviation universes := (template_universes Σ).
Local Abbreviation locals := (K.read_context (trans_local Γ)).
Local Abbreviation quoted a := (K.read (length Γ) (trans a)).

Local Definition singleton_head_post input result :=
  forall source A s, input = quoted source ->
    typing Σ Γ source A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
    ∥ { target : term & (result = quoted target) × (Σ ⨾ Γ ⊢ source ≡ target : A) } ∥.

Local Opaque H.reduce_head run_singleton.
Local Lemma singleton_head_step_sound :
  funind (singleton_head_step declarations universes unfolds locals) (fun _ => True) singleton_head_post.
Proof.
  intros input _. unfold singleton_head_step.
  cbn [orec_bind o_lift orec_ind_step].
  intros head_ready contraction_ready.
  destruct (value _ contraction_ready) as [next|] eqn:next_result; cbn [orec_ind_step].
  - split; [exact Logic.I|].
    intros result IH source A s encoded typed sorted relevant. subst input.
    assert (head_observed : _ ↦ value _ head_ready)
      by exact (conj head_ready (fun witness => unique_value _ witness head_ready)).
    destruct (H.reduce_head_typed_result wfΣ hInj hHeads hNorm declarations universes
      unfolds Γ source A s _ (template_constants_of_translation wfΣ translated)
      (template_completed_environment_view wfΣ declarations translated)
      typed sorted relevant head_observed) as [[exposed [head_encoding head_conversion]]].
    pose proof (snd (conv_typing wfΣ _ _ _ _ head_conversion)) as exposed_typed.
    assert (exposed_relevant : OracleWhnfAtoms.typed_relevant (Σ := Σ) Γ exposed)
      by (exists A, s; exact (exposed_typed, (sorted, relevant))).
    assert (contraction_observed : run_singleton declarations universes unfolds locals Relevant
      (value (H.reduce_head declarations universes unfolds locals Relevant (quoted source)) head_ready)
        ↦ Some next).
    { exact (conj contraction_ready (fun witness => eq_trans
        (unique_value _ witness contraction_ready) next_result)). }
    rewrite head_encoding in contraction_observed.
    destruct (run_singleton_sound wfΣ hInj hHeads hNorm hComparison declarations unfolds
      Γ exposed next translated exposed_relevant contraction_observed) as [next_encoding reached].
    destruct (reached A exposed_typed) as [[reduct [closed_reduct contracted]]].
    rewrite <- closed_reduct in next_encoding.
    pose proof (snd (conv_typing wfΣ _ _ _ _ contracted)) as reduct_typed.
    destruct (IH reduct A s next_encoding reduct_typed sorted relevant) as [[target [read_target tail]]].
    apply sq. exists target. split; [exact read_target|].
    eapply conv_Trans; [exact (PCUICClosedTyp.typing_closed_context typed)|exact head_conversion|].
    eapply conv_Trans; [exact (PCUICClosedTyp.typing_closed_context typed)|exact contracted|exact tail].
  - intros source A s encoded typed sorted relevant. subst input.
    assert (head_observed : _ ↦ value _ head_ready)
      by exact (conj head_ready (fun witness => unique_value _ witness head_ready)).
    exact (H.reduce_head_typed_result wfΣ hInj hHeads hNorm declarations universes
      unfolds Γ source A s _ (template_constants_of_translation wfΣ translated)
      (template_completed_environment_view wfΣ declarations translated)
      typed sorted relevant head_observed).
Qed.

Theorem reduce_with_singleton_sound source A s result :
  typing Σ Γ source A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
  reduce_with_singleton declarations universes unfolds locals Relevant (quoted source) ↦ result ->
  ∥ { target : term & (result = quoted target) × (Σ ⨾ Γ ⊢ source ≡ target : A) } ∥.
Proof.
  intros typed sorted relevant observed. cbn [reduce_with_singleton] in observed.
  apply (proj2 (computational_pfix_graph_iff
    (singleton_head_step declarations universes unfolds locals) (quoted source) result)) in observed.
  exact (funind_graph _ _ _ _ _ singleton_head_step_sound Logic.I observed
    source A s eq_refl typed sorted relevant).
Qed.
End SingletonHeadSoundness.

Definition run_with_singleton declarations universes unfolds :=
  run_with_head declarations universes (reduce_with_singleton declarations universes unfolds).

Section SingletonComparisonSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations).

Theorem run_with_singleton_sound unfolds Γ lhs rhs result :
  run_with_singleton declarations (template_universes Σ) unfolds (K.read_context Γ)
    (K.read (length Γ) lhs) (K.read (length Γ) rhs) ↦ result ->
  comparison_sound (Σ := Σ) Γ lhs rhs result.
Proof.
  unfold run_with_singleton.
  apply (run_with_head_sound wfΣ hInj hHeads hNorm hComparison translated).
  intros Δ t A s answer.
  exact (reduce_with_singleton_sound wfΣ hInj hHeads hNorm hComparison translated
     unfolds Δ t A s answer).
Qed.
Theorem run_with_singleton_sorted_sound unfolds Γ lhs rhs sLeft sRight :
  typing Σ Γ lhs (tSort sLeft) -> typing Σ Γ rhs (tSort sRight) ->
  run_with_singleton declarations (template_universes Σ) unfolds (K.read_context (trans_local Γ))
    (K.read (length Γ) (trans lhs)) (K.read (length Γ) (trans rhs)) ↦ Some true ->
  ∥ PCUICConversionChain.Chain Σ Γ lhs rhs ∥.
Proof.
  intros left_sorted right_sorted execution.
  assert (observed : run_with_singleton declarations (template_universes Σ) unfolds (K.read_context (trans_local Γ))
    (K.read (length (trans_local Γ)) (trans lhs))
    (K.read (length (trans_local Γ)) (trans rhs)) ↦ Some true).
  { now rewrite trans_local_length. }
  pose proof (run_with_singleton_sound unfolds _ _ _ _ observed) as sound.
  refine (sound eq_refl Γ lhs rhs eq_refl eq_refl eq_refl
    (tSort sLeft) (tSort sRight) left_sorted right_sorted (inl (inr _))).
  exists sLeft, sRight. exact (eq_refl, eq_refl).
Qed.

End SingletonComparisonSoundness.

(** The caller of this entry supplies the common carrier and its sort.
    Record projection terms are constructed and checked in the encoding. *)
Section CarrierComparison.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison) (unfolds : kername -> bool).

Local Fixpoint run_fields locals (lhs rhs : list Ast.term) : partial (option bool) :=
  match lhs, rhs with
  | [], [] => p_ret (Some true)
  | x :: xs, y :: ys =>
      p_bind (run declarations universes unfolds locals (K.encode x) (K.encode y))
        (fun answer =>
           match answer with Some true => run_fields locals xs ys | _ => p_ret answer end)
  | _, _ => p_ret (Some false)
  end.

Local Definition typed_eta_body (subject : K.term) :=
  match K.syntax subject with
  | Ast.tLambda _ _ body => body
  | _ => TemplateLNKernelSubstitution.eta_body subject
  end.

Local Definition run_product locals name domain (lhs rhs : K.term) :=
  let size := length locals in
  run declarations universes unfolds (TemplateBasicAst.mkdecl name None (K.encode domain) :: locals)
    (K.open_binder size (K.encode (typed_eta_body lhs)))
    (K.open_binder size (K.encode (typed_eta_body rhs))).

Local Definition run_nonproduct locals (carrier lhs rhs : K.term) : partial (option bool) :=
  match Untyped.record_projections_of declarations (K.syntax carrier) with
  | Some fields => run_fields locals (fields [] (K.syntax lhs)) (fields [] (K.syntax rhs))
  | None => run declarations universes unfolds locals lhs rhs
  end.

Definition run_at_carrier locals (s : sort) (carrier lhs rhs : K.term) : partial (option bool) :=
  if Sort.is_sprop s then p_ret (Some true)
  else match K.syntax carrier with
  | Ast.tProd name domain _ => run_product locals name domain lhs rhs
  | _ => run_nonproduct locals carrier lhs rhs
  end.
End CarrierComparison.

Local Lemma typed_eta_body_read size subject :
  typed_eta_body (K.read size subject) =
  K.syntax (K.read_at size 1
    (match subject with
     | Ast.tLambda _ _ body => body
     | _ => Ast.mkApps (Ast.lift 1 0 subject) [Ast.tRel 0]
     end)).
Proof.
  unfold typed_eta_body.
  destruct subject; try (apply H.eta_body_read).
  reflexivity.
Qed.

Local Lemma read_record_projections size ind npars fields raw :
  template_record_projections ind npars fields (K.syntax (K.read size raw)) =
  map (fun t => K.syntax (K.read size t)) (template_record_projections ind npars fields raw).
Proof.
  unfold template_record_projections. rewrite MRList.map_mapi.
  apply MRList.mapi_ext. reflexivity.
Qed.

Section CarrierSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation quoted Γ a := (K.read (length Γ) (trans a)).

Local Lemma run_fields_sound unfolds Γ lhs rhs :
  run_fields declarations universes unfolds (K.read_context (trans_local Γ))
    (map (fun t => K.syntax (quoted Γ t)) lhs)
    (map (fun t => K.syntax (quoted Γ t)) rhs) ↦ Some true ->
  ∥ All2 (untyped_convertible (Σ := Σ) Γ) lhs rhs ∥.
Proof.
  revert rhs. induction lhs as [|x xs IH]; intros [|y ys] observed; cbn [map run_fields] in observed.
  - exact (sq All2_nil).
  - apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. discriminate.
  - apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. discriminate.
  - apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in observed as [answer [first rest]].
    destruct answer as [[|]|]; try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in rest; discriminate].
    destruct (IH ys rest) as [tail].
    constructor. constructor; [|exact tail].
    + rewrite <- (trans_local_length Γ) in first.
      exact (run_sound wfΣ hInj hHeads hNorm hComparison translated unfolds _ _ _ _
        first eq_refl Γ x y eq_refl eq_refl eq_refl).
Qed.

Theorem run_at_carrier_sound unfolds Γ P lhs rhs s :
  typing Σ Γ P (tSort s) -> typing Σ Γ lhs P -> typing Σ Γ rhs P ->
  run_at_carrier declarations universes unfolds (K.read_context (trans_local Γ)) s
    (quoted Γ P) (quoted Γ lhs) (quoted Γ rhs) ↦ Some true ->
  ∥ Σ ⨾ Γ ⊢ lhs ≡ rhs : P ∥.
Proof.
  intros sorted left right. unfold run_at_carrier.
  destruct (Sort.is_sprop s) eqn:relevance.
  { intros _. constructor. eapply conv_PI; [exact left|exact right|].
    exists s. split; [exact sorted|].
    constructor. destruct s; try discriminate relevance; reflexivity. }
  assert (ordinary : run declarations universes unfolds (K.read_context (trans_local Γ))
    (quoted Γ lhs) (quoted Γ rhs) ↦ Some true -> ∥ Σ ⨾ Γ ⊢ lhs ≡ rhs : P ∥).
  { intro observed. rewrite <- (trans_local_length Γ) in observed.
    pose proof (run_sound wfΣ hInj hHeads hNorm hComparison translated unfolds _ _ _ _
      observed) as sound.
    pose proof (same := PCUICConversionChain.chain_nil Σ Γ P).
    exact (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erased_join_conversion
      wfΣ hInj hHeads hNorm hComparison
      (sound eq_refl Γ lhs rhs eq_refl eq_refl eq_refl P P left right (inl (inl same)))
      left right same). }
  assert (nonprod : forall raw, trans P = raw ->
    (match raw with Ast.tProd _ _ _ => true | _ => false end) = false ->
    let locals := K.read_context (trans_local Γ) in
    let compare := run_nonproduct declarations universes unfolds locals in
    (match K.syntax (quoted Γ P) with
    | Ast.tProd name domain _ => run_product declarations universes unfolds
        locals name domain (quoted Γ lhs) (quoted Γ rhs)
    | _ => compare (quoted Γ P) (quoted Γ lhs) (quoted Γ rhs)
    end) = compare (quoted Γ P) (quoted Γ lhs) (quoted Γ rhs)).
  { intros raw erased shape. rewrite erased. destruct raw; try discriminate; reflexivity. }
  destruct ((match trans P with Ast.tProd _ _ _ => true | _ => false end)) eqn:is_product.
  { destruct (trans P) eqn:erased; try discriminate.
    cbn [K.read K.read_at K.map_free_shared syntax_equal K.syntax K.map_free K.map_free_step].
    intro observed.
    destruct (TemplateConversionSimulations.TemplateConversionSimulation.template_trans_product_inv
      _ _ _ _ erased) as (sa & sb & C0 & D & [[core dom] _]).
    destruct (TemplateConversionVerdicts.TemplateConversionErasureCoherence.core_typed sorted)
      as [k product]. rewrite core in product.
    destruct (inversion_tProd product) as [domain codomain].
    pose proof (product_sorted := type_Prod Σ Γ _ _ _ _ _ domain codomain).
    destruct (surface_product_sorted wfΣ hInj hNorm sorted core) as [_ [_ chain]].
    pose proof (left_core := chain_retype wfΣ (chain_sym chain) left).
    pose proof (right_core := chain_retype wfΣ (chain_sym chain) right).
    unfold run_product in observed. rewrite K.read_context_length, trans_local_length in observed.
    rewrite !typed_eta_body_read in observed.
    rewrite <- (eta_body_trans wfΣ hInj hNorm _ _ na sa sb C0 D lhs left),
      <- (eta_body_trans wfΣ hInj hNorm _ _ na sa sb C0 D rhs right) in observed.
    change (run declarations universes unfolds
      (TemplateBasicAst.mkdecl na None (K.read (length Γ) t1) :: K.read_context (trans_local Γ))
      (K.open_binder (length Γ) (K.read_at (length Γ) 1 (trans (eta_body na sa sb C0 D lhs))))
      (K.open_binder (length Γ) (K.read_at (length Γ) 1 (trans (eta_body na sa sb C0 D rhs))))
      ↦ Some true) in observed.
    rewrite !K.open_binder_read in observed. rewrite <- dom in observed.
    set (Δ := Γ ,, vass na sa C0).
    assert (context_read : K.read_context (trans_local Δ) =
      TemplateBasicAst.mkdecl na None (quoted Γ C0) :: K.read_context (trans_local Γ)).
    { change (K.read_context (Ast.Env.vass na (trans C0) :: trans_local Γ) =
        TemplateBasicAst.mkdecl na None (quoted Γ C0) :: K.read_context (trans_local Γ)).
      cbn [K.read_context TemplateBasicAst.map_decl].
      now rewrite trans_local_length. }
    rewrite <- context_read in observed.
    change (run declarations universes unfolds (K.read_context (trans_local Δ))
      (quoted Δ (eta_body na sa sb C0 D lhs)) (quoted Δ (eta_body na sa sb C0 D rhs))
      ↦ Some true) in observed.
    rewrite <- (trans_local_length Δ) in observed.
    pose proof (sound := run_sound wfΣ hInj hHeads hNorm hComparison translated unfolds _ _ _ _ observed
      eq_refl Δ _ _ eq_refl eq_refl eq_refl).
    pose proof (left_eta := snd (conv_typing wfΣ _ _ _ _
      (eta_body_conversion wfΣ hInj hNorm _ _ _ _ _ _ _ _ product_sorted left_core))).
    pose proof (right_eta := snd (conv_typing wfΣ _ _ _ _
      (eta_body_conversion wfΣ hInj hNorm _ _ _ _ _ _ _ _ product_sorted right_core))).
    destruct (eta_sound wfΣ hInj hHeads hNorm hComparison _ _ _ _ _ _ _ _ _
      product_sorted left_core right_core
      (sound D D left_eta right_eta (inl (inl (chain_nil _ _ _))))) as [converted].
    exact (sq (conversion_retype wfΣ converted left)). }
  rewrite (nonprod _ eq_refl is_product). clear nonprod.
  unfold run_nonproduct, Untyped.record_projections_of.
  destruct (AstUtils.decompose_app (trans P)) as [head args] eqn:decomposed.
  assert (encoded :
    AstUtils.decompose_app (K.syntax (quoted Γ P)) =
      (K.syntax (K.read (length Γ) head), map (fun t => K.syntax (K.read (length Γ) t)) args)).
  { unfold K.read, K.read_at, K.map_free_shared, syntax_equal. cbn [K.syntax].
    now rewrite H.map_free_decompose, decomposed. }
  rewrite encoded. destruct head; try exact ordinary.
  match goal with u : Instance.t |- _ => rename u into ui end.
  replace (K.syntax (K.read (length Γ) (Ast.tInd ind ui))) with
    (Ast.tInd ind ui) by reflexivity.
  destruct (template_inductive declarations ind) as [[rmd rid]|] eqn:found; [|exact ordinary].
  destruct (template_eta_record rid) eqn:record; [|exact ordinary].
  intro observed.
  rewrite !read_record_projections in observed.
  pose proof (environment := template_completed_environment_view wfΣ declarations translated).
  destruct (TemplateConversionSimulations.TemplateConversionSimulation.template_trans_inductive_inv
    wfΣ hInj hNorm sorted decomposed) as [parameters [core _]].
  rewrite (UntypedRecordSoundness.surface_core_strip_up_sorted wfΣ hInj hNorm _ sorted) in core.
  destruct (UntypedRecordSoundness.chain_strip_up _ _ _ sorted) as [r [ind_sorted chain]].
  rewrite core in ind_sorted, chain.
  pose proof (left_ind := chain_retype wfΣ chain left).
  pose proof (right_ind := chain_retype wfΣ chain right).
  destruct (inversion_tInd ind_sorted) as [md [id [_ [declared _]]]].
  assert (eta : eta_record id = true).
  { destruct (eta_record id) eqn:eligible; [reflexivity|].
    pose proof (template_view_nonrecord _ _ environment _ _ _ declared eligible) as no.
    rewrite found in no. cbn in no. congruence. }
  destruct (eta_record_inv eta) as [cd [ctors _]].
  assert (constructor_declared : declared_constructor Σ (ind, 0) md id cd).
  { split; [exact declared|cbn; now rewrite ctors]. }
  destruct (template_view_constructor _ _ environment ind 0 md id cd constructor_declared)
    as [rmd' [rid' [[block one] found']]].
  rewrite found' in found. injection found as block_eq body_eq. subst rmd' rid'.
  rewrite <- (template_record_projections_trans ind md id rmd rid ui parameters lhs _ _ _ _ block one),
    <- (template_record_projections_trans ind md id rmd rid ui parameters rhs _ _ _ _ block one),
    !map_map in observed.
  destruct (run_fields_sound unfolds Γ _ _ observed) as [pairs].
  destruct (PCUICConversionCongruence.record_eta_walk (sq wfΣ) constructor_declared eta (sq left_ind)) as [walkL].
  destruct (PCUICConversionCongruence.record_eta_walk (sq wfΣ) constructor_declared eta (sq right_ind)) as [walkR].
  destruct (PCUICConversionCongruence.record_eta_telescope_wf (sq wfΣ) constructor_declared (sq left_ind))
    as [local].
  destruct (UntypedRecordSoundness.untyped_telescope_walk wfΣ hInj hHeads hNorm hComparison
    Γ (List.rev (cstr_telescope ind md cd ui)) [] [] [] _ _ local
    (PCUICSubstCongr.conv_subslet2_nil Γ) ltac:(rewrite subst_telescope_empty; exact walkL)
    ltac:(rewrite subst_telescope_empty; exact walkR)
    (All2_app _ _ _ _ _ _ _
      (UntypedRecordSoundness.all2_untyped_refl wfΣ hInj hHeads hNorm hComparison Γ parameters) pairs))
    as [walk].
  rewrite subst_telescope_empty in walk.
  destruct (PCUICConversionCongruence.record_eta_conversion_walk (sq wfΣ) constructor_declared eta
    (sq left_ind) (sq right_ind) (sq walk)) as [converted].
  exact (sq (conversion_retype wfΣ converted left)).
Qed.
End CarrierSoundness.

(** Inspect the carrier only after ruling out SProp. *)
Definition run_at_type declarations universes unfolds locals (s : sort) carrier lhs rhs :=
  if Sort.is_sprop s then p_ret (Some true)
  else p_bind (TemplateLNKernelSubstitution.reduce_head declarations universes unfolds locals Relevant carrier)
    (fun exposed => run_at_carrier declarations universes unfolds locals s exposed lhs rhs).

Section ExposedCarrierSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation quoted Γ a := (K.read (length Γ) (trans a)).

Theorem run_at_type_sound unfolds Γ P lhs rhs s :
  typing Σ Γ P (tSort s) -> typing Σ Γ lhs P -> typing Σ Γ rhs P ->
  run_at_type declarations universes unfolds (K.read_context (trans_local Γ)) s
    (quoted Γ P) (quoted Γ lhs) (quoted Γ rhs) ↦ Some true ->
  ∥ Σ ⨾ Γ ⊢ lhs ≡ rhs : P ∥.
Proof.
  intros sorted left right. unfold run_at_type.
  destruct (Sort.is_sprop s) eqn:proof_sort.
  { intros _. apply sq. eapply conv_PI; [exact left|exact right|].
    exists s. split; [exact sorted|].
    constructor. destruct s; try discriminate proof_sort; reflexivity. }
  intro observed.
  apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in observed
    as [exposed [head compared]].
  pose proof (type_Sort Σ Γ s (typing_wf_local sorted)
    (PCUICWfUniverses.typing_wf_sort wfΣ sorted)) as sorted_sort.
  assert (relevant : Sort.is_sprop (Sort.super s) = false) by (destruct s; reflexivity).
  destruct (H.reduce_head_typed_result wfΣ hInj hHeads hNorm declarations universes
    unfolds Γ P (tSort s) (Sort.super s) exposed
    (template_constants_of_translation wfΣ translated)
    (template_completed_environment_view wfΣ declarations translated)
    sorted sorted_sort relevant head) as [[P' [encoded converted]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as sorted'.
  assert (left' : typing Σ Γ lhs P') by (eapply type_Conv; eassumption).
  assert (right' : typing Σ Γ rhs P') by (eapply type_Conv; eassumption).
  rewrite encoded in compared.
  destruct (run_at_carrier_sound wfΣ hInj hHeads hNorm hComparison translated unfolds
     Γ P' lhs rhs s sorted' left' right' compared) as [done].
  exact (sq (conversion_retype wfΣ done left)).
Qed.
End ExposedCarrierSoundness.

Section EncodedCumulativity.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison) (unfolds : kername -> bool).

Record cumul_request := cumul
  { cumul_locals : K.context; cumul_left : K.term; cumul_right : K.term }.

Local Definition cumul_tree := orec cumul_request (fun _ => option bool) (option bool).

Definition cumul_step_with
    (head : K.context -> relevance -> K.term -> partial K.term)
    (conversion : K.context -> K.term -> K.term -> partial (option bool))
    (q : cumul_request) : cumul_tree :=
  let '(cumul locals lhs rhs) := q in
  if eqb_template_term (K.syntax lhs) (K.syntax rhs) then o_ret (Some true)
  else
  orec_bind (o_lift (head locals Relevant lhs)) (fun left =>
  orec_bind (o_lift (head locals Relevant rhs)) (fun right =>
  match template_cumul_heads (K.syntax left) (K.syntax right) with
  | cumul_heads_sorts b a => o_ret (template_sort_leq universes b a)
  | cumul_heads_prods na D B na' D' A =>
      if ReflectEq.eqb (binder_relevance na) (binder_relevance na') then
        orec_bind (o_lift (conversion locals (K.encode D) (K.encode D'))) (fun domains =>
        match domains with
        | Some true =>
            let size := length locals in
            let locals' := TemplateBasicAst.mkdecl na' None (K.encode D') :: locals in
            o_rec (cumul locals' (K.open_binder size (K.encode B))
              (K.open_binder size (K.encode A))) o_ret
        | other => o_ret other
        end)
      else o_ret (Some false)
  | cumul_heads_other => o_lift (conversion locals lhs rhs)
  end)).

Definition cumul_step :=
  cumul_step_with (reduce_with_singleton declarations universes unfolds)
    (run_with_singleton declarations universes unfolds).

Definition run_cumul locals lhs rhs : partial (option bool) :=
  computational_pfix cumul_step (cumul locals lhs rhs).
End EncodedCumulativity.

Section CumulativitySoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (declarations : Ast.Env.global_declarations)
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations)
  (unfolds : kername -> bool).
Local Abbreviation universes := (template_universes Σ).

Local Lemma sorted_encoded_head head Γ A s ready :
  head_certificate (Σ := Σ) head ->
  Σ ⨾ Γ ⊢ A : tSort s ->
  ∥ { H0 : term & { s0 : sort &
     (value (head (K.read_context (trans_local Γ))
       Relevant (K.read (length (trans_local Γ)) (trans A))) ready =
       K.read (length (trans_local Γ)) (trans H0)) ×
     (Σ ⨾ Γ ⊢ H0 : tSort s0) × Chain Σ Γ A H0 ×
      (strip_up H0 = H0) × arity_unlifted H0 } } ∥.
Proof.
  intros certified typed.
  pose proof (type_Sort Σ Γ s (typing_wf_local typed)
    (PCUICWfUniverses.typing_wf_sort wfΣ typed)) as sorted.
  set (reduction := head (K.read_context (trans_local Γ))
    Relevant (K.read (length (trans_local Γ)) (trans A))) in *.
  assert (observed : reduction ↦ value reduction ready).
  { exact (conj ready (fun witness => unique_value _ witness ready)). }
  assert (at_size : head (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans A)) ↦ value reduction ready)
    by (now rewrite <- trans_local_length).
  assert (relevant : Sort.is_sprop (Sort.super s) = false) by (destruct s; reflexivity).
  destruct (certified Γ A (tSort s) (Sort.super s) _ typed sorted relevant at_size)
    as [[residual [encoded conversion]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ conversion)) as checked.
  destruct (strip_up_chain checked) as [s0 [core chain]].
  assert (plain : strip_up (strip_up residual) = strip_up residual)
    by (clear; induction residual; cbn; auto).
  apply sq. exists (strip_up residual), s0.
  split; [|split; [|split; [|split]]].
  - rewrite trans_strip_up, trans_local_length. exact encoded.
  - exact core.
  - exact (chain_cons (s; conversion) chain).
  - exact plain.
  - unfold arity_unlifted. rewrite plain.
    destruct (strip_up residual) eqn:kind; try exact Logic.I.
    exact (PCUICErasureNormalDeterminism.upA_not_type wfΣ hNorm hInj core).
Qed.

Local Definition encoded_cumul_post q (answer : option bool) : Prop :=
  forall Γ B A sB sA,
    q = cumul (K.read_context (trans_local Γ))
      (K.read (length (trans_local Γ)) (trans B))
      (K.read (length (trans_local Γ)) (trans A)) ->
    Σ ⨾ Γ ⊢ B : tSort sB -> Σ ⨾ Γ ⊢ A : tSort sA ->
    answer = Some true -> ∥ Raise Σ Γ B A ∥.

(* Keep the two evaluators folded during kernel checking of the
   dependent transports in this proof. *)
Local Opaque reduce_with_singleton run_with_singleton.

Local Definition sorted_conversion_certificate conversion :=
  forall Γ X Y sX sY,
    typing Σ Γ X (tSort sX) -> typing Σ Γ Y (tSort sY) ->
    conversion (K.read_context (trans_local Γ)) (K.read (length Γ) (trans X))
      (K.read (length Γ) (trans Y)) ↦ Some true -> ∥ Chain Σ Γ X Y ∥.

Local Lemma encoded_cumul_step_sound head conversion :
  head_certificate (Σ := Σ) head ->
  sorted_conversion_certificate conversion ->
  funind (cumul_step_with universes head conversion) (fun _ => True) encoded_cumul_post.
Proof.
  intros head_sound conversion_sound [locals lhs rhs] _.
  unfold cumul_step_with.
  destruct (eqb_template_term (K.syntax lhs) (K.syntax rhs)) eqn:equal.
  { cbn [orec_ind_step].
    intros Γ B A sB sA source hB hA _.
    injection source as -> -> ->.
    pose proof (equal_read_sound wfΣ hInj hHeads hNorm hComparison
      (trans_local Γ) (trans B) (trans A) equal eq_refl Γ B A eq_refl eq_refl eq_refl
      (tSort sB) (tSort sA) hB hA (inl (inr (sB; (sA; (eq_refl, eq_refl)))))) as chain.
    destruct chain as [chain]. exact (sq (raise_chain _ _ _ _ chain)). }
  cbn [orec_bind o_lift orec_ind_step].
  intros bReady aReady.
  (* Recover typed original head representatives before reasoning about
     any plans. The executable comparison works only with their encoding. *)
  remember (value _ bReady) as lhs_head eqn:bComputed.
  remember (value _ aReady) as rhs_head eqn:aComputed.
  destruct (cumul_heads_cases (K.syntax lhs_head) (K.syntax rhs_head))
    as [[(b & a & lhs_sort & rhs_sort) |
         (na & D & B' & na' & D' & A' & lhs_prod & rhs_prod)] | other].
  - rewrite lhs_sort, rhs_sort. cbn [orec_ind_step template_cumul_heads].
    intros Γ B A sB sA source hB hA accepted.
    injection source as -> -> ->.
    destruct (sorted_encoded_head head _ _ _ bReady head_sound hB)
      as [(HB & s & eB & hHB & chB & sHB & pB)].
    destruct (sorted_encoded_head head _ _ _ aReady head_sound hA)
      as [(HA & r & eA & hHA & chA & sHA & pA)].
    assert (closeB : trans HB = Ast.tSort b).
    { rewrite <- (K.close_read (length (trans_local Γ)) (trans HB)).
      rewrite <- eB, <- bComputed.
      unfold K.close, K.close_at. rewrite lhs_sort. reflexivity. }
    assert (closeA : trans HA = Ast.tSort a).
    { rewrite <- (K.close_read (length (trans_local Γ)) (trans HA)).
      rewrite <- eA, <- aComputed.
      unfold K.close, K.close_at. rewrite rhs_sort. reflexivity. }
    rewrite (trans_strip_up_sort _ _ pB closeB) in sHB.
    rewrite (trans_strip_up_sort _ _ pA closeA) in sHA. subst HB HA.
    constructor. exact (raise_sort _ _ _ _ b a chB (chain_sym chA)
      (typing_sort_wf wfΣ hHA) (template_sort_leq_sound _ _ _ accepted)).
  - rewrite lhs_prod, rhs_prod. cbn [orec_ind_step template_cumul_heads].
    destruct (ReflectEq.eqb (binder_relevance na) (binder_relevance na')) eqn:relevance;
      cbn [orec_bind o_lift orec_ind_step]; [|intros ????? ??? [=]].
    intro domains_ready.
    destruct (value _ domains_ready) as [[|]|] eqn:domains;
      cbn [orec_ind_step]; try (intros ????? ??? [=]).
    split; [exact Logic.I|]. intros answer IH Γ B A sB sA source hB hA accepted.
    injection source as -> -> ->.
    destruct (sorted_encoded_head head _ _ _ bReady head_sound hB)
      as [(HB & s & eB & hHB & chB & sHB & pB)].
    destruct (sorted_encoded_head head _ _ _ aReady head_sound hA)
      as [(HA & r & eA & hHA & chA & sHA & pA)].
    pose proof (f_equal K.syntax eB) as encodedB.
    pose proof (f_equal K.syntax eA) as encodedA.
    rewrite <- bComputed, lhs_prod in encodedB.
    rewrite <- aComputed, rhs_prod in encodedA.
    assert (closeB : trans HB = Ast.tProd na (K.map_free (K.relative_index (length (trans_local Γ))) 0 D)
      (K.map_free (K.relative_index (length (trans_local Γ))) 1 B')).
    { pose proof (f_equal (K.close (length (trans_local Γ)))
        (f_equal K.encode encodedB)) as eq.
      change (K.close (length (trans_local Γ)) (K.encode (Ast.tProd na D B')) =
        K.close (length (trans_local Γ)) (K.read (length (trans_local Γ)) (trans HB))) in eq.
      rewrite K.close_read in eq. symmetry. exact eq. }
    assert (closeA : trans HA = Ast.tProd na' (K.map_free (K.relative_index (length (trans_local Γ))) 0 D')
      (K.map_free (K.relative_index (length (trans_local Γ))) 1 A')).
    { pose proof (f_equal (K.close (length (trans_local Γ)))
        (f_equal K.encode encodedA)) as eq.
      change (K.close (length (trans_local Γ)) (K.encode (Ast.tProd na' D' A')) =
        K.close (length (trans_local Γ)) (K.read (length (trans_local Γ)) (trans HA))) in eq.
      rewrite K.close_read in eq. symmetry. exact eq. }
    destruct (trans_strip_up_prod _ _ _ _ pB closeB) as (sD & sX & D0 & X0 & e & eD & eX).
    rewrite sHB in e. subst HB.
    destruct (trans_strip_up_prod _ _ _ _ pA closeA) as (sD' & sY & D0' & Y0 & e & eD' & eY).
    rewrite sHA in e. subst HA.
    change (Ast.tProd na D B' = K.map_free (K.name_index (length (trans_local Γ))) 0
      (Ast.tProd na (trans D0) (trans X0))) in encodedB.
    change (Ast.tProd na' D' A' = K.map_free (K.name_index (length (trans_local Γ))) 0
      (Ast.tProd na' (trans D0') (trans Y0))) in encodedA.
    cbn [K.map_free K.map_free_step] in encodedB, encodedA.
    injection encodedB as eDenc eXenc. injection encodedA as eD'enc eYenc.
    subst D B' D' A'.
    destruct (inversion_tProd hHB) as [hD0 hX0].
    destruct (inversion_tProd hHA) as [hD0' hY0].
    apply (proj2 (hasdef_equiv _ _ domains_ready)) in domains.
    rewrite trans_local_length in domains.
    destruct (conversion_sound _ _ _ _ _ (conv_boundary_vass_typ hD0) (conv_boundary_vass_typ hD0') domains) as [cd].
    pose proof (normal_ctx_transport_vass_chain (na := na') (na' := na) (s' := sD) wfΣ
      (typing_wf_local hY0) (chain_sym cd)) as tr.
    pose proof (tr.2.1 [] _ _ hX0) as hX0'. cbn in hX0'.
    assert (request : cumul (TemplateBasicAst.mkdecl na' None (K.read (length (trans_local Γ)) (trans D0')) ::
      K.read_context (trans_local Γ))
      (K.open_binder (length (K.read_context (trans_local Γ))) (K.read_at (length (trans_local Γ)) 1 (trans X0)))
      (K.open_binder (length (K.read_context (trans_local Γ))) (K.read_at (length (trans_local Γ)) 1 (trans Y0))) =
      cumul (K.read_context (trans_local (Γ ,, vass na' sD' D0')))
        (K.read (length (trans_local (Γ ,, vass na' sD' D0'))) (trans X0))
        (K.read (length (trans_local (Γ ,, vass na' sD' D0'))) (trans Y0))).
    { rewrite K.read_context_length, !K.open_binder_read. reflexivity. }
    destruct (IH _ _ _ _ _ request hX0' hY0 accepted) as [raised].
    constructor. exact (raise_prod _ _ _ _ na sD sX D0 X0 na' sD' sY D0' Y0
      chB (chain_sym cd) (chain_sym chA) raised).
  - rewrite other. cbn [o_lift orec_ind_step].
    intros ready Γ B A sB sA source hB hA accepted.
    injection source as -> -> ->.
    apply (proj2 (hasdef_equiv _ _ ready)) in accepted.
    rewrite trans_local_length in accepted.
    destruct (conversion_sound _ _ _ _ _ hB hA accepted) as [chain].
    exact (sq (raise_chain _ _ _ _ chain)).
Qed.

Theorem run_cumul_with_sound head conversion Γ B A sB sA :
  head_certificate (Σ := Σ) head ->
  sorted_conversion_certificate conversion ->
  Σ ⨾ Γ ⊢ B : tSort sB -> Σ ⨾ Γ ⊢ A : tSort sA ->
  computational_pfix (cumul_step_with universes head conversion)
    (cumul (K.read_context (trans_local Γ))
      (K.read (length (trans_local Γ)) (trans B))
      (K.read (length (trans_local Γ)) (trans A))) ↦ Some true ->
  ∥ Raise Σ Γ B A ∥.
Proof.
  intros head_sound conversion_sound left right observation.
  set (q := cumul (K.read_context (trans_local Γ))
    (K.read (length (trans_local Γ)) (trans B))
    (K.read (length (trans_local Γ)) (trans A))) in observation.
  apply (proj2 (computational_pfix_graph_iff (cumul_step_with universes head conversion)
    q (Some true))) in observation.
  exact (funind_graph _ _ _ _ _ (encoded_cumul_step_sound head conversion head_sound conversion_sound) Logic.I observation
    _ _ _ _ _ eq_refl left right eq_refl).
Qed.
Theorem run_cumul_sound Γ B A sB sA :
  Σ ⨾ Γ ⊢ B : tSort sB -> Σ ⨾ Γ ⊢ A : tSort sA ->
  run_cumul declarations universes unfolds (K.read_context (trans_local Γ))
      (K.read (length (trans_local Γ)) (trans B))
      (K.read (length (trans_local Γ)) (trans A)) ↦ Some true ->
  ∥ Raise Σ Γ B A ∥.
Proof.
  unfold run_cumul, cumul_step.
  apply run_cumul_with_sound.
  - intros Δ t P s result typed sorted relevant.
    exact (reduce_with_singleton_sound wfΣ hInj hHeads hNorm hComparison translated
      unfolds Δ t P s result typed sorted relevant).
  - exact (run_with_singleton_sorted_sound wfΣ hInj hHeads hNorm hComparison
      translated unfolds).
Qed.
End CumulativitySoundness.


Section SingletonHeadDefinedness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations)
  (unfolds : kername -> bool) (Γ : context).

Local Abbreviation universes := (template_universes Σ).
Local Abbreviation raw := (trans_local Γ).
Local Abbreviation locals := (K.read_context raw).
Local Abbreviation quoted a := (K.read (length Γ) (trans a)).
Local Abbreviation completed := (template_completed_backend declarations universes).
Local Abbreviation work := (@TemplateDeltaFreeFusion.head_work declarations universes completed raw).

Local Lemma singleton_head_replays_using
  (compare_guard : K.context -> K.term -> K.term -> partial (option bool))
  (expose : K.term -> partial K.term) A s residual :
  (forall Δ X Y guard_sort,
    typing Σ Δ X (tSort guard_sort) -> typing Σ Δ Y (tSort guard_sort) ->
    compare_guard (K.read_context (trans_local Δ)) (K.read (length Δ) (trans X))
      (K.read (length Δ) (trans Y)) ↦ Some true -> ∥ Chain Σ Δ X Y ∥) ->
  (forall subject exposed (next : option K.term),
    H.reduce_head declarations universes unfolds locals Relevant subject ↦ exposed ->
    H.contract_singleton_in_head declarations universes compare_guard locals Relevant exposed ↦ next ->
    match next with
    | None => expose subject ↦ exposed
    | Some target => forall result, expose target ↦ result -> expose subject ↦ result
    end) ->
  typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
  (forall Δ X Y s0,
    typing Σ Δ X (tSort s0) -> typing Σ Δ Y (tSort s0) ->
    defined (compare_guard (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)))) ->
  forall cost source, typing Σ Γ source A -> work (trans source) residual cost ->
  exists result remaining,
    (expose (quoted source) ↦ result) /\
    work (K.close (length Γ) result) residual remaining /\ remaining <= cost /\
    H.head_step declarations universes unfolds locals Relevant result = None /\
    (H.contract_singleton_in_head declarations universes compare_guard locals Relevant result ↦ None).
Proof.
  intros guard_sound expose_observe sorted relevant guard_defined cost.
  induction cost as [cost IH] using lt_wf_ind.
  intros source typed execution.
  pose proof (H.reduce_head_typed_defined wfΣ hInj hHeads hNorm hComparison
    translated unfolds Γ source A s typed sorted relevant) as head_done.
  pose proof (conj head_done (fun witness => unique_value _ witness head_done)) as head_observed.
  destruct (H.reduce_head_typed_result wfΣ hInj hHeads hNorm declarations universes
    unfolds Γ source A s _ (template_constants_of_translation wfΣ translated)
      (template_completed_environment_view wfΣ declarations translated)
      typed sorted relevant head_observed) as [[exposed [encoding converted]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as exposed_typed.
  pose proof (H.reduce_head_typed_replays wfΣ translated unfolds Γ source A _ residual cost
    typed execution head_observed) as replay.
  rewrite encoding, K.close_read in replay.
  destruct replay as [remaining [replayed bounded]].
  assert (exposed_relevant : OracleWhnfAtoms.typed_relevant (Σ := Σ) Γ exposed)
    by (exists A, s; exact (exposed_typed, (sorted, relevant))).
  assert (guard_ready : defined (H.contract_singleton_in_head declarations universes compare_guard locals Relevant (quoted exposed))).
  { eapply (H.contract_singleton_in_head_defined wfΣ hInj hNorm).
    - exact (template_completed_environment_view wfΣ declarations translated).
    - exact exposed_relevant.
    - exact guard_defined. }
  destruct (value _ guard_ready) as [next|] eqn:contracted.
  - assert (guard_observed : H.contract_singleton_in_head declarations universes compare_guard locals Relevant
        (quoted exposed) ↦ Some next)
      by exact (conj guard_ready (fun witness => eq_trans (unique_value _ witness guard_ready) contracted)).
    assert (contracted_reaches :
      next = K.read (length Γ) (K.close (length Γ) next) /\
      OracleWhnfStatement.reaches (Σ := Σ) Γ exposed (K.close (length Γ) next)).
    { eapply (H.contract_singleton_in_head_reaches wfΣ hInj hNorm);
        [exact (template_completed_environment_view wfΣ declarations translated)| |exact exposed_relevant|exact guard_observed].
      intros Δ X Y guard_sort hX hY observation.
      destruct (guard_sound Δ X Y guard_sort hX hY observation) as [chain].
      constructor. eapply (chain_conversion_at_sort wfΣ hNorm hInj hComparison);
        eauto using PCUICNormalForms.normal_sort_eqb_refl. }
    destruct contracted_reaches as [next_encoding reached].
    destruct (reached A exposed_typed) as [[reduct [closed_reduct conversion]]].
    pose proof (snd (conv_typing wfΣ _ _ _ _ conversion)) as reduct_typed.
    assert (decreased :
      exists count, work (K.close (length Γ) next) residual count /\ count < remaining).
    { eapply (H.contract_singleton_in_head_typed_work_decreases wfΣ hInj hHeads hNorm hComparison
        translated _ _ _ _ _ _ exposed_relevant); [|exact guard_observed|exact replayed].
      exact guard_sound. }
    destruct decreased as [count [decreased strict]].
    rewrite <- closed_reduct in next_encoding.
    rewrite <- closed_reduct in decreased.
    destruct (IH count ltac:(lia) reduct reduct_typed decreased)
      as [result [final_count [continued [final_work final_bound]]]].
    rewrite encoding in head_observed.
    rewrite <- next_encoding in continued.
    exists result, final_count. split.
    + exact (expose_observe _ _ (Some next) head_observed guard_observed result continued).
    + split; [exact final_work|].
      destruct final_bound as [bound stable]. split; [lia|exact stable].
  - assert (guard_observed : H.contract_singleton_in_head declarations universes compare_guard locals Relevant
        (quoted exposed) ↦ None)
      by exact (conj guard_ready (fun witness => eq_trans (unique_value _ witness guard_ready) contracted)).
    rewrite encoding in head_observed.
    exists (quoted exposed), remaining. split.
    + exact (expose_observe _ _ None head_observed guard_observed).
    + rewrite K.close_read. split; [exact replayed|].
      split; [exact bounded|]. split; [|exact guard_observed].
      eapply H.reduce_head_stable; exact head_observed.
Qed.
Local Lemma singleton_head_replays_from_work A s residual :
  typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
  (forall Δ X Y s0,
    typing Σ Δ X (tSort s0) -> typing Σ Δ Y (tSort s0) ->
    defined (run declarations universes unfolds (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)))) ->
  forall cost source, typing Σ Γ source A -> work (trans source) residual cost ->
  exists result remaining,
    (reduce_with_singleton declarations universes unfolds locals Relevant (quoted source) ↦ result) /\
    work (K.close (length Γ) result) residual remaining /\ remaining <= cost.
Proof.
  intros sorted relevant guard_defined cost source typed execution.
  assert (guard_sound : forall Δ X Y guard_sort,
    typing Σ Δ X (tSort guard_sort) -> typing Σ Δ Y (tSort guard_sort) ->
    run declarations universes unfolds (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)) ↦ Some true ->
    ∥ Chain Σ Δ X Y ∥).
  { intros Δ X Y guard_sort hX hY observed.
    exact (run_sorted_sound wfΣ hInj hHeads hNorm hComparison
      translated unfolds Δ X Y guard_sort guard_sort hX hY observed). }
  assert (observe : forall subject exposed (next : option K.term),
    H.reduce_head declarations universes unfolds locals Relevant subject ↦ exposed ->
    run_singleton declarations universes unfolds locals Relevant exposed ↦ next ->
    match next with
    | None => reduce_with_singleton declarations universes unfolds locals Relevant subject ↦ exposed
    | Some target => forall result,
        reduce_with_singleton declarations universes unfolds locals Relevant target ↦ result ->
        reduce_with_singleton declarations universes unfolds locals Relevant subject ↦ result
    end).
  { intros subject exposed [next|] observed contracted.
    - exact (fun result => reduce_with_singleton_advance declarations universes unfolds locals
        subject exposed next result observed contracted).
    - exact (reduce_with_singleton_stop declarations universes unfolds locals
        subject exposed observed contracted). }
  destruct (singleton_head_replays_using (run declarations universes unfolds)
    (reduce_with_singleton declarations universes unfolds locals Relevant)
    A s residual guard_sound observe sorted relevant guard_defined cost source typed execution)
    as [result [remaining [observed [replayed [bounded _]]]]].
  exists result, remaining. exact (conj observed (conj replayed bounded)).
Qed.
Theorem reduce_with_singleton_typed_defined source A s :
  typing Σ Γ source A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
  (forall Δ X Y s0,
    typing Σ Δ X (tSort s0) -> typing Σ Δ Y (tSort s0) ->
    defined (run declarations universes unfolds (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)))) ->
  defined (reduce_with_singleton declarations universes unfolds locals Relevant (quoted source)).
Proof.
  intros typed sorted relevant guard_defined.
  destruct (H.typed_head_has_work wfΣ hInj hHeads hNorm hComparison translated Γ source A s
     typed sorted relevant) as [residual [cost execution]].
  destruct (singleton_head_replays_from_work A s residual sorted relevant guard_defined
    cost source typed execution) as [result [remaining [observed _]]].
  exact (proj1 observed).
Qed.
Theorem reduce_with_singleton_typed_replays source A s result residual cost :
  typing Σ Γ source A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
  (forall Δ X Y guard_sort,
    typing Σ Δ X (tSort guard_sort) -> typing Σ Δ Y (tSort guard_sort) ->
    defined (run declarations universes unfolds (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)))) ->
  work (trans source) residual cost ->
  reduce_with_singleton declarations universes unfolds locals Relevant (quoted source) ↦ result ->
  exists remaining, work (K.close (length Γ) result) residual remaining /\ remaining <= cost.
Proof.
  intros typed sorted relevant guard_defined execution observed.
  destruct (singleton_head_replays_from_work A s residual sorted relevant guard_defined
    cost source typed execution) as [output [remaining [agrees replayed]]].
  destruct observed as [ready observed], agrees as [_ agrees].
  rewrite <- (observed ready), (agrees ready).
  now exists remaining.
Qed.
End SingletonHeadDefinedness.


Section HeadAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations)
  (unfolds : kername -> bool).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation quote Γ t := (K.read (length Γ) (trans t)).
Local Abbreviation locals Γ := (K.read_context (trans_local Γ)).
Local Abbreviation completed := (template_completed_backend declarations universes).
Local Abbreviation work Γ := (@TemplateDeltaFreeFusion.head_work declarations universes completed (trans_local Γ)).

Definition encoded_guard_defined :=
  forall Γ X Y s, typing Σ Γ X (tSort s) -> typing Σ Γ Y (tSort s) ->
    defined (run declarations universes unfolds (locals Γ) (quote Γ X) (quote Γ Y)).

(** Agreement is only needed after both encoded reduction routes have
    stopped. The counted execution is a proof witness for the raw residual. *)
Definition encoded_head_stopping_agrees :=
  forall Γ R s (k : K.term) residual cost,
    typing Σ Γ R (tSort s) -> k = quote Γ R ->
    H.head_step declarations universes unfolds (locals Γ) Relevant k = None ->
    run_singleton declarations universes unfolds (locals Γ) Relevant k ↦ None ->
    work Γ (K.close (length Γ) k) residual cost ->
    K.close (length Γ) k = residual.

Theorem sorted_head_complete_from_stopping Γ X s :
  encoded_guard_defined -> encoded_head_stopping_agrees ->
  typing Σ Γ X (tSort s) ->
  ∥ {head : term & {r : sort &
    (reduce_with_singleton declarations universes unfolds (locals Γ) Relevant (quote Γ X) ↦ quote Γ head) ×
    typing Σ Γ head (tSort r) × TypingCertificates.whnf Σ Γ head × not_up head × Chain Σ Γ X head}} ∥.
Proof.
  intros guard_defined stopping typed.
  pose proof (typing_wf_local typed) as wfΓ.
  pose proof (type_Sort Σ Γ s wfΓ (typing_wf_sort wfΣ typed)) as sorted.
  assert (relevant : Sort.is_sprop (Sort.super s) = false) by (destruct s; reflexivity).
  destruct (TemplateConversionTwoContextsReaderTotal.template_split_type_head_total
    wfΣ hInj hHeads hNorm hComparison (declarations := declarations) translated Γ X s typed)
    as [head [[converted normal] graph_head]].
  change (graph (@template_split_body declarations universes completed)
    (split_local (request_whnf (trans_local Γ) (trans X))) (Some (trans head))) in graph_head.
  apply TemplateDeltaFreeTotality.finite_graph_has_work in graph_head as [cost measured].
  pose proof (reduce_with_singleton_typed_defined wfΣ hInj hHeads hNorm hComparison
    translated unfolds Γ X (tSort s) (Sort.super s) typed sorted relevant guard_defined) as ready.
  set (result := value _ ready).
  assert (observed : reduce_with_singleton declarations universes unfolds (locals Γ) Relevant (quote Γ X) ↦ result)
    by (exact (conj ready (fun witness => unique_value _ witness ready))).
  destruct (reduce_with_singleton_typed_replays wfΣ hInj hHeads hNorm hComparison
    translated unfolds Γ X (tSort s) (Sort.super s) result (trans head) cost
    typed sorted relevant guard_defined measured observed) as [remaining [replayed _]].
  destruct (reduce_with_singleton_stable declarations universes unfolds
    (locals Γ) (quote Γ X) result observed) as [stable singleton].
  destruct (reduce_with_singleton_sound wfΣ hInj hHeads hNorm hComparison
    translated unfolds Γ X (tSort s) (Sort.super s) result
    typed sorted relevant observed) as [[R [read_R converted_R]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ converted_R)) as typed_R.
  pose proof (stopping Γ R s result (trans head) remaining typed_R read_R stable singleton replayed) as closed.
  assert (result_head : result = quote Γ head).
  { rewrite read_R in closed. rewrite K.close_read in closed.
    now rewrite read_R, closed. }
  pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as head_typed.
  pose proof (chain_cons (s; converted) (chain_nil Σ Γ head)) as chain.
  destruct (lift_core_typing head_typed) as [r sorted_core].
  destruct (whnf_lift_core normal) as [normal_core plain_core].
  assert (unlifted : not_up (lift_core head)).
  { eapply PCUICErasureNormalDeterminism.not_up_of_type; eassumption. }
  constructor. exists (lift_core head), r.
  split; [|exact (sorted_core, (normal_core, (unlifted, chain_trans chain (lift_core_chain head_typed))))].
  rewrite TemplateConversionTwoContextsInferredTotal.trans_lift_core, <- result_head. exact observed.
Qed.
Definition encoded_guard_complete :=
  forall Δ A B r,
    typing Σ Δ A (tSort r) -> typing Σ Δ B (tSort r) -> ∥ Chain Σ Δ A B ∥ ->
    run declarations universes unfolds (locals Δ) (quote Δ A) (quote Δ B) ↦ Some true.

Theorem value_head_complete_from_typed_stopping Γ X A s :
  unfolds = (fun _ => true) ->
  encoded_guard_defined -> encoded_guard_complete ->
  typing Σ Γ X A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
  ∥ {head : term &
    (reduce_with_singleton declarations universes unfolds (locals Γ) Relevant (quote Γ X) ↦ quote Γ head) ×
    (Σ ⨾ Γ ⊢ X ≡ head : A) × TypingCertificates.whnf Σ Γ head} ∥.
Proof.
  intros policy guard_defined guard_complete typed sorted relevant.
  destruct (TemplateConversionTwoContextsReaderTotal.template_split_value_head_total
    wfΣ hInj hHeads hNorm hComparison (declarations := declarations) translated Γ X A s
    typed sorted relevant) as [head [[converted normal] graph_head]].
  change (graph (@template_split_body declarations universes completed)
    (split_local (request_whnf (trans_local Γ) (trans X))) (Some (trans head))) in graph_head.
  apply TemplateDeltaFreeTotality.finite_graph_has_work in graph_head as [cost measured].
  pose proof (reduce_with_singleton_typed_defined wfΣ hInj hHeads hNorm hComparison
    translated unfolds Γ X A s typed sorted relevant guard_defined) as ready.
  set (result := value _ ready).
  assert (observed : reduce_with_singleton declarations universes unfolds (locals Γ) Relevant (quote Γ X) ↦ result)
    by (exact (conj ready (fun witness => unique_value _ witness ready))).
  destruct (reduce_with_singleton_typed_replays wfΣ hInj hHeads hNorm hComparison
    translated unfolds Γ X A s result (trans head) cost
    typed sorted relevant guard_defined measured observed) as [remaining [replayed _]].
  destruct (reduce_with_singleton_stable declarations universes unfolds
    (locals Γ) (quote Γ X) result observed) as [ordinary singleton].
  destruct (reduce_with_singleton_sound wfΣ hInj hHeads hNorm hComparison
    translated unfolds Γ X A s result typed sorted relevant observed) as [[R [read_R converted_R]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ converted_R)) as typed_R.
  assert (relevant_R : OracleWhnfAtoms.typed_relevant (Σ := Σ) Γ R).
  { exists A, s. split; [exact typed_R|]. exact (sorted, relevant). }
  rewrite read_R in observed, ordinary, singleton, replayed.
  rewrite K.close_read in replayed.
  rewrite policy in ordinary.
  pose proof (H.typed_head_stopping_agrees wfΣ hInj hHeads hNorm hComparison
    translated (run declarations universes unfolds) Γ R (trans head) remaining
    relevant_R guard_complete ordinary singleton replayed) as same.
  rewrite same in observed.
  constructor. exists head. exact (observed, (converted, normal)).
Qed.

Corollary sorted_head_complete_from_typed_stopping Γ X s :
  unfolds = (fun _ => true) ->
  encoded_guard_defined -> encoded_guard_complete ->
  typing Σ Γ X (tSort s) ->
  ∥ {head : term & {r : sort &
    (reduce_with_singleton declarations universes unfolds (locals Γ) Relevant (quote Γ X) ↦ quote Γ head) ×
    typing Σ Γ head (tSort r) × TypingCertificates.whnf Σ Γ head × not_up head × Chain Σ Γ X head}} ∥.
Proof.
  intros policy guard_defined guard_complete typed.
  pose proof (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed)) as sorted.
  assert (relevant : Sort.is_sprop (Sort.super s) = false) by (destruct s; reflexivity).
  destruct (value_head_complete_from_typed_stopping Γ X (tSort s) (Sort.super s)
    policy guard_defined guard_complete typed sorted relevant) as [[head [observed [converted normal]]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as head_typed.
  destruct (lift_core_typing head_typed) as [r sorted_core].
  destruct (whnf_lift_core normal) as [normal_core plain_core].
  assert (unlifted : not_up (lift_core head)).
  { eapply PCUICErasureNormalDeterminism.not_up_of_type; eassumption. }
  pose proof (chain_cons (s; converted) (chain_nil Σ Γ head)) as chain.
  constructor. exists (lift_core head), r.
  split; [|exact (sorted_core, (normal_core, (unlifted, chain_trans chain (lift_core_chain head_typed))))].
  now rewrite TemplateConversionTwoContextsInferredTotal.trans_lift_core.
Qed.
End HeadAgreement.

(** Lift completeness of encoded head exposure and type conversion to
    cumulativity. Product recursion follows the expected deep-normal type. *)
Module N := TypingCertificates.
Section CumulativityCompletenessWith.
Import TemplateConversionTwoContextsInferredTotal.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hNorm : N.DeepNormalizationIn Σ)
  (expose : K.context -> relevance -> K.term -> partial K.term)
  (convert : K.context -> K.term -> K.term -> partial (option bool)).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation quote Γ t := (K.read (length (trans_local Γ)) (trans t)).
Local Abbreviation locals Γ := (K.read_context (trans_local Γ)).
Local Abbreviation step := (cumul_step_with universes expose convert).
Local Abbreviation head Γ t := (expose (locals Γ) Relevant (quote Γ t)).
Local Abbreviation compare Γ t u := (convert (locals Γ) (quote Γ t) (quote Γ u)).

Context (head_complete : forall Γ t s, Σ ⨾ Γ ⊢ t : tSort s ->
  ∥ { h : term & { r : sort & (head Γ t ↦ quote Γ h) ×
    (Σ ⨾ Γ ⊢ h : tSort r) × N.whnf Σ Γ h × not_up h × Chain Σ Γ t h } } ∥).
Context (chain_complete : forall Γ t u s r,
  Σ ⨾ Γ ⊢ t : tSort s -> Σ ⨾ Γ ⊢ u : tSort r ->
  Chain Σ Γ t u -> compare Γ t u ↦ Some true).

Local Lemma encoded_cumul_heads_other Γ HX HY :
  head_class HX = 2 -> not_up HX ->
  template_cumul_heads (K.syntax (quote Γ HX)) (K.syntax (quote Γ HY)) = cumul_heads_other.
Proof.
  intros class plain.
  pose proof (template_cumul_heads_other HX HY class plain) as classified.
  unfold K.read, K.read_at, K.map_free_shared, TemplateSyntaxSharing.syntax_equal.
  destruct (trans HX), (trans HY); cbn [template_cumul_heads K.syntax K.map_free K.map_free_step]
    in classified |- *; congruence.
Qed.

Local Ltac start_cumul runX runA :=
  unfold graph; apply orec_returns_graph;
  unfold cumul_step_with;
  match goal with
  | |- orec_returns _ (if ?same then _ else _) _ =>
    destruct same; [constructor|]
  end;
  eapply orec_returns_bind; [exact (o_lift_returns _ _ _ runX)|];
  eapply orec_returns_bind; [exact (o_lift_returns _ _ _ runA)|];
  cbv beta iota.

Local Definition cumul_goal n : Prop :=
  forall Γ Δ X A T sX sA sT,
  normal_ctx_move Σ Δ Γ ->
  Σ ⨾ Γ ⊢ X : tSort sX -> Σ ⨾ Γ ⊢ A : tSort sA -> Σ ⨾ Γ ⊢ T : tSort sT ->
  N.deep_type Σ Δ T n sT -> Chain Σ Γ A T -> Raise Σ Γ X A ->
  graph step (cumul (locals Γ) (quote Γ X) (quote Γ A)) (Some true).

Local Lemma encoded_cumul_complete_step n :
  (forall r sa sb nA nB, n = nfProd r sa sb nA nB -> cumul_goal nB) -> cumul_goal n.
Proof.
  intros IH Γ Δ X A T sX sA sT mv hX hA hT cert cAT rX.
  pose proof (typing_wf_local hX) as wΓ.
  destruct (head_complete Γ X sX hX) as [[HX [sHX [runX [hHX [wX [nX cX]]]]]]].
  destruct (head_complete Γ A sA hA) as [[HA [sHA [runA [hHA [wA [nA cA]]]]]]].
  pose proof (raise_chain_right Σ (raise_chain_left Σ (chain_sym cX) rX) cA) as rH.
  pose proof (raise_heads_class wfΣ hNorm hInj hHX wX nX hHA wA nA hHA rH (raise_refl Σ Γ HA)) as cls.
  destruct (head_class_view HX) as [[[b ->]|(na & sD & sXc & D & X' & ->)]|kX];
  destruct (head_class_view HA) as [[[a ->]|(na' & sD' & sAc & D' & A' & ->)]|kA];
  cbn [head_class] in cls; try (exfalso; rewrite ?kX, ?kA in cls; cbn in cls; discriminate).
  - destruct (raise_from_sort wfΣ hNorm hInj wΓ (conv_boundary_Sort_wf hHX) rH) as [c [cc [wc le]]].
    pose proof (chain_sorts wfΣ hNorm hInj wΓ wc cc) as equal.
    assert (leq : leq_sort (global_ext_constraints Σ) b a)
      by (etransitivity; [exact le|now apply eq_leq_sort]).
    start_cumul runX runA.
    change (orec_returns step (o_ret (template_sort_leq universes b a)) (Some true)).
    rewrite (template_sort_leq_complete _ _ leq). constructor.
  - destruct (raise_join_prods wfΣ hNorm hInj hHX hHX hHA rH rH) as [_ [_ [cAD [rX' _]]]].
    pose proof (prod_chain_relevance wfΣ hNorm hInj hHA hHX cAD) as erel.
    destruct (inversion_tProd hHX) as [ltD hX'].
    destruct (inversion_tProd hHA) as [ltD' hA'].
    pose proof (conv_boundary_vass_typ ltD) as hD.
    pose proof (conv_boundary_vass_typ ltD') as hD'.
    pose proof (typing_wf_local hA') as wA'.
    pose proof (raise_move_vass wfΣ wA' cAD rX') as rX''.
    pose proof (fst (snd (normal_ctx_transport_vass_chain (na' := na) (s' := sD) wfΣ wA' cAD)) [] _ _ hX')
      as hX''.
    destruct (deep_type_reduction_certificate _ _ _ _ _ cert) as [T0 [red whT0]].
    destruct (deep_red_type_conv red) as [cvΔ whΔ].
    pose proof (normal_ctx_move_sym wΓ mv) as mv'.
    pose proof (normal_ctx_move_typing wfΣ mv hT) as hTΔ.
    pose proof (typing_wf_local hTΔ) as wΔ.
    pose proof (chain_cons (sT; cvΔ) (chain_nil Σ Δ T0)) as chΔ.
    destruct (chain_target_sorted_any wfΣ chΔ sT hTΔ) as [s0 hT0Δ].
    pose proof (normal_ctx_move_typing wfΣ mv' hT0Δ) as hT0.
    pose proof (chain_transport (fst mv') [] chΔ) as chΓ.
    pose proof (chain_trans (chain_trans (chain_sym cA) cAT) chΓ) as cHT.
    destruct (chain_product_right wfΣ hNorm hInj (normal_ctx_bridge_refl wΔ) wΔ
      (normal_ctx_move_typing wfΣ mv hHA) whΔ (chain_transport (fst mv) [] cHT))
      as (nT & sTa & sTb & DT & BT & ->).
    destruct (deep_type_whnf_product_parts whT0) as [nTA [nB [en [certD certB]]]].
    pose proof (chain_products_codomains wfΣ hNorm hInj hHA cHT) as cod.
    destruct (chain_products_domains wfΣ hNorm hInj hHA hT0 cHT) as [_ [_ cDT]].
    destruct (inversion_tProd hT0) as [_ hBT].
    pose proof (fst (snd (normal_ctx_transport_vass_chain (na' := nT) (s' := sTa) wfΣ wA' cDT)) [] _ _ hBT)
      as hBT'.
    pose proof (normal_ctx_move_vass_chain wfΣ mv
      (typing_wf_local (N.deep_type_has_type _ _ _ _ _ certB)) wA'
      (chain_transport (fst mv) [] (chain_sym cDT))) as mvB.
    pose proof (IH _ _ _ _ _ en _ _ X' A' BT sXc sAc sTb mvB hX'' hA' hBT' certB cod rX'') as body.
    start_cumul runX runA.
    cbn [trans K.read K.read_at K.syntax K.map_free_shared TemplateSyntaxSharing.syntax_equal
      K.map_free K.map_free_step template_cumul_heads].
    rewrite erel, ReflectEq.eqb_refl.
    eapply orec_returns_bind.
    { apply o_lift_returns. exact (chain_complete Γ D D' sD sD' hD hD' (chain_sym cAD)). }
    cbv beta iota. eapply returns_call; [|constructor].
    change (graph step
      (cumul (TemplateBasicAst.mkdecl na' None (quote Γ D') :: locals Γ)
        (K.open_binder (length (locals Γ)) (K.read_at (length (trans_local Γ)) 1 (trans X')))
        (K.open_binder (length (locals Γ)) (K.read_at (length (trans_local Γ)) 1 (trans A'))))
      (Some true)).
    rewrite K.read_context_length, !K.open_binder_read. exact body.
  - pose proof (raise_core_chain wfΣ hNorm hInj hHX wX nX kX rH) as cXA.
    start_cumul runX runA.
    rewrite (encoded_cumul_heads_other Γ HX HA kX nX).
    apply o_lift_returns. exact (chain_complete Γ X A sX sA hX hA
      (chain_trans cX (chain_trans cXA (chain_sym cA)))).
Qed.

Local Theorem run_cumul_with_complete Γ X A sX sA :
  Σ ⨾ Γ ⊢ X : tSort sX -> Σ ⨾ Γ ⊢ A : tSort sA -> Raise Σ Γ X A ->
  computational_pfix step (cumul (locals Γ) (quote Γ X) (quote Γ A)) ↦ Some true.
Proof.
  intros hX hA raised.
  assert (complete : forall n, cumul_goal n).
  { induction n; apply encoded_cumul_complete_step; intros * shape; try discriminate shape.
    injection shape as <- <- <- <- <-. assumption. }
  destruct (comparison_type_normalization wfΣ hNorm hA) as [n cert].
  apply (proj1 (computational_pfix_graph_iff step _ (Some true))).
  exact (complete n Γ Γ X A A sX sA sA (normal_ctx_move_refl (typing_wf_local hX))
    hX hA hA cert (chain_nil Σ Γ A) raised).
Qed.
End CumulativityCompletenessWith.

Section CumulativityCompleteness.
Import TemplateConversionTwoContextsInferredTotal.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hNorm : N.DeepNormalizationIn Σ)
  (declarations : Ast.Env.global_declarations) (unfolds : kername -> bool).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation quote Γ t := (K.read (length (trans_local Γ)) (trans t)).
Local Abbreviation locals Γ := (K.read_context (trans_local Γ)).
Local Abbreviation step := (cumul_step declarations universes unfolds).
Local Abbreviation head Γ t := (reduce_with_singleton declarations universes unfolds
  (locals Γ) Relevant (quote Γ t)).
Local Abbreviation compare Γ t u := (run_with_singleton declarations universes unfolds
  (locals Γ) (quote Γ t) (quote Γ u)).

Context (head_complete : forall Γ t s, Σ ⨾ Γ ⊢ t : tSort s ->
  ∥ { h : term & { r : sort & (head Γ t ↦ quote Γ h) ×
    (Σ ⨾ Γ ⊢ h : tSort r) × N.whnf Σ Γ h × not_up h × Chain Σ Γ t h } } ∥).
Context (chain_complete : forall Γ t u s r,
  Σ ⨾ Γ ⊢ t : tSort s -> Σ ⨾ Γ ⊢ u : tSort r ->
  Chain Σ Γ t u -> compare Γ t u ↦ Some true).

Theorem run_cumul_complete_from_heads_and_chains Γ X A sX sA :
  Σ ⨾ Γ ⊢ X : tSort sX -> Σ ⨾ Γ ⊢ A : tSort sA -> Raise Σ Γ X A ->
  run_cumul declarations universes unfolds (locals Γ) (quote Γ X) (quote Γ A) ↦ Some true.
Proof.
  exact (run_cumul_with_complete wfΣ hInj hNorm
    (reduce_with_singleton declarations universes unfolds)
    (run_with_singleton declarations universes unfolds)
    head_complete chain_complete Γ X A sX sA).
Qed.
End CumulativityCompleteness.

Inductive kernel_request :=
| comparison_request (q : request)
| exposure_request (locals : K.context) (rel : relevance) (subject : K.term).

Definition kernel_response (q : kernel_request) : Type :=
  match q with
  | comparison_request _ => option bool
  | exposure_request _ _ _ => K.term
  end.

Local Definition kernel_tree (q : kernel_request) :=
  orec kernel_request kernel_response (kernel_response q).

Local Fixpoint lift_comparison (tree : comparison_tree) :
    orec kernel_request kernel_response (option bool) :=
  match tree with
  | o_ret answer => o_ret answer
  | o_grd ready next => o_grd ready (fun witness => lift_comparison (next witness))
  | o_rec q next => o_rec (comparison_request q) (fun answer => lift_comparison (next answer))
  end.

Local Definition comparison_in_kernel declarations universes (q : request) :
    orec kernel_request kernel_response (option bool) :=
  dispatch_comparison declarations universes q lift_comparison (fun locals lhs rhs =>
    o_rec (exposure_request locals Relevant lhs) (fun lhs_head =>
    o_rec (exposure_request locals Relevant rhs) (fun rhs_head =>
      lift_comparison (compare_residuals declarations universes locals lhs_head rhs_head)))).

Local Definition expose_in_kernel declarations universes unfolds locals rel subject :
    orec kernel_request kernel_response K.term :=
  match rel with
  | Irrelevant => o_ret subject
  | Relevant =>
      @orec_bind kernel_request kernel_response K.term K.term
        (o_lift (TemplateLNKernelSubstitution.reduce_head declarations universes unfolds locals Relevant subject))
        (fun exposed =>
          match TemplateLNKernelSubstitution.prepare_singleton_request declarations universes locals Relevant exposed with
          | None => o_ret exposed
          | Some plan =>
              @o_rec kernel_request kernel_response K.term
                (comparison_request (compare plan.(TemplateLNKernelSubstitution.singleton_locals)
                plan.(TemplateLNKernelSubstitution.singleton_left) plan.(TemplateLNKernelSubstitution.singleton_right))) (fun answer =>
                match answer with
                | Some true =>
                    match plan.(TemplateLNKernelSubstitution.singleton_finish) tt with
                    | Some result => @o_rec kernel_request kernel_response K.term
                        (exposure_request locals Relevant result) o_ret
                    | None => o_ret exposed
                    end
                | _ => o_ret exposed
                end)
          end)
  end.

Definition kernel_step declarations universes unfolds (q : kernel_request) : kernel_tree q :=
  match q as q' return kernel_tree q' with
  | comparison_request comparison => comparison_in_kernel declarations universes comparison
  | exposure_request locals rel subject => expose_in_kernel declarations universes unfolds locals rel subject
  end.

Definition run_coupled declarations universes unfolds locals lhs rhs : partial (option bool) :=
  computational_pfix (kernel_step declarations universes unfolds)
    (comparison_request (compare locals lhs rhs)).

Definition expose_coupled declarations universes unfolds locals rel subject : partial K.term :=
  computational_pfix (kernel_step declarations universes unfolds)
    (exposure_request locals rel subject).

Section CoupledSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations)
  (unfolds : kername -> bool).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation quote Γ t := (K.read (length Γ) (trans t)).
Local Abbreviation locals Γ := (K.read_context (trans_local Γ)).
Local Abbreviation encoded_step := (kernel_step declarations universes unfolds).
Local Abbreviation reply := (reply_sound (Σ := Σ)).

Local Definition exposure_sound ctx rel subject result : Prop :=
  forall Γ t A s, ctx = locals Γ -> subject = quote Γ t ->
    typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
    rel = relevance_of_sort s ->
    ∥ {head : term & (result = quote Γ head) × (Σ ⨾ Γ ⊢ t ≡ head : A)} ∥.

Local Definition kernel_reply_sound (q : kernel_request) (answer : kernel_response q) : Prop :=
  match q as q' return kernel_response q' -> Prop with
  | comparison_request cmp => reply cmp
  | exposure_request ctx rel subject => exposure_sound ctx rel subject
  end answer.

Inductive kernel_returns {A : Type} : orec kernel_request kernel_response A -> A -> Prop :=
| kernel_ret result : kernel_returns (o_ret result) result
| kernel_guard (P : hProp) next result (witness : P) :
    kernel_returns (next witness) result ->
    kernel_returns (o_grd P next) result
| kernel_call q next answer result :
    kernel_reply_sound q answer ->
    kernel_returns (next answer) result ->
    kernel_returns (o_rec q next) result.

Derive Signature for kernel_returns.

Local Lemma lifted_comparison_returns tree answer :
  kernel_returns (lift_comparison tree) answer -> conversion_returns (Σ := Σ) tree answer.
Proof.
  induction tree as [result | P next IH | q next IH]; cbn [lift_comparison].
  - intros execution. depelim execution. constructor.
  - intros execution. depelim execution. econstructor. eauto.
  - intros execution. depelim execution. econstructor; [exact H|eauto].
Qed.

Local Fixpoint context_key (ctx : K.context) : Ast.term :=
  match ctx with
  | [] => Ast.tSort Sort.type0
  | TemplateBasicAst.mkdecl na None A :: tail =>
      Ast.tLambda na (K.syntax A) (context_key tail)
  | TemplateBasicAst.mkdecl na (Some v) A :: tail =>
      Ast.tLetIn na (K.syntax v) (K.syntax A) (context_key tail)
  end.

Local Lemma context_key_injective ctx ctx' :
  context_key ctx = context_key ctx' -> ctx = ctx'.
Proof.
  assert (encoded_injective : forall a b : K.term, K.syntax a = K.syntax b -> a = b).
  { intros [a] [b]. cbn. now intros ->. }
  revert ctx'. induction ctx as [|[na [v|] A] tail IH]; intros [|[nb [w|] B] tail']; cbn;
    try discriminate; try reflexivity.
  - intros equal. injection equal as name body domain rest.
    apply encoded_injective in body, domain. apply IH in rest. now subst.
  - intros equal. injection equal as name domain rest.
    apply encoded_injective in domain. apply IH in rest. now subst.
Qed.

Local Definition replay_singleton_guard (plan : H.singleton_request) ctx lhs rhs :=
  p_ret (if eqb_template_term (context_key ctx) (context_key plan.(H.singleton_locals)) &&
      eqb_template_term (K.syntax lhs) (K.syntax plan.(H.singleton_left)) &&
      eqb_template_term (K.syntax rhs) (K.syntax plan.(H.singleton_right))
    then Some true else None).

Local Lemma replay_singleton_guard_sound plan Δ X Y s :
  reply (compare plan.(H.singleton_locals) plan.(H.singleton_left) plan.(H.singleton_right)) (Some true) ->
  typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
  replay_singleton_guard plan (locals Δ) (quote Δ X) (quote Δ Y) ↦ Some true ->
  ∥ Σ ⨾ Δ ⊢ X ≡ Y : tSort s ∥.
Proof.
  intros guard lhs rhs observed.
  unfold replay_singleton_guard in observed.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed.
  destruct (_ && _ && _) eqn:equal; [|discriminate].
  apply andb_true_iff in equal as [equal rhs_eq].
  apply andb_true_iff in equal as [ctx_eq lhs_eq].
  apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in ctx_eq, lhs_eq, rhs_eq.
  apply context_key_injective in ctx_eq.
  apply (f_equal K.encode) in lhs_eq, rhs_eq.
  destruct plan as [ctx first second finish]; cbn in ctx_eq, lhs_eq, rhs_eq.
  destruct first, second. cbn in *. subst ctx.
  change (K.read (length Δ) (trans X) = K.encode syntax) in lhs_eq.
  change (K.read (length Δ) (trans Y) = K.encode syntax0) in rhs_eq.
  rewrite <- lhs_eq, <- rhs_eq in guard.
  rewrite <- (trans_local_length Δ) in guard.
  assert (chain : ∥ Chain Σ Δ X Y ∥).
  { refine (guard (trans_local Δ) (trans X) (trans Y) eq_refl eq_refl eq_refl
      eq_refl Δ X Y eq_refl eq_refl eq_refl (tSort s) (tSort s) lhs rhs (inl (inr _))).
    exists s, s. split; reflexivity. }
  destruct chain as [chain]. constructor.
  eapply (chain_conversion_at_sort wfΣ hNorm hInj hComparison);
    eauto using PCUICNormalForms.normal_sort_eqb_refl.
Qed.

Local Lemma prepared_singleton_reaches Γ source plan target :
  OracleWhnfAtoms.typed_relevant (Σ := Σ) Γ source ->
  H.prepare_singleton_request declarations universes (locals Γ) Relevant (quote Γ source) = Some plan ->
  reply (compare plan.(H.singleton_locals) plan.(H.singleton_left) plan.(H.singleton_right)) (Some true) ->
  plan.(H.singleton_finish) tt = Some target ->
  target = K.read (length Γ) (K.close (length Γ) target) /\
  OracleWhnfStatement.reaches (Σ := Σ) Γ source (K.close (length Γ) target).
Proof.
  intros typed planned guard finished.
  eapply (H.contract_singleton_in_head_reaches wfΣ hInj hNorm);
    [exact (template_completed_environment_view wfΣ declarations translated)| |exact typed|].
  - intros Δ X Y s lhs rhs observed.
    exact (replay_singleton_guard_sound plan Δ X Y s guard lhs rhs observed).
  - apply H.prepare_singleton_request_observes.
    rewrite planned. cbn [H.execute_singleton_request].
    eapply hasdef_bind with (w := Some true).
    + unfold replay_singleton_guard. rewrite !eqb_template_term_physical by reflexivity. apply hasdef_ret.
    + rewrite finished. apply hasdef_ret.
Qed.

Local Lemma kernel_return_value {A} (v result : A) :
  kernel_returns (o_ret v) result -> v = result.
Proof. intros observed. now depelim observed. Qed.

Local Lemma kernel_guard_returns {A} (P : hProp)
    (next : P -> orec kernel_request kernel_response A) result :
  kernel_returns (o_grd P next) result -> exists witness, kernel_returns (next witness) result.
Proof. intros observed. depelim observed. eauto. Qed.

Local Lemma kernel_call_returns {A} q
    (next : kernel_response q -> orec kernel_request kernel_response A) result :
  kernel_returns (o_rec q next) result ->
  exists answer, kernel_reply_sound q answer /\ kernel_returns (next answer) result.
Proof. intros observed. depelim observed. eauto. Qed.

Local Lemma comparison_in_kernel_sound q result :
  kernel_returns (comparison_in_kernel declarations universes q) result ->
  reply q result.
Proof.
  destruct q as [locals lhs rhs|locals lhs rhs].
  2: { intros execution Γ t u -> -> ->. apply (neutral_step_reply (declarations := declarations) wfΣ hInj hHeads hNorm hComparison translated). now apply lifted_comparison_returns in execution. }
  intros execution Γ t u -> -> -> accepted Γ' left right -> -> ->.
  subst result. intros A B left_typed right_typed comparable.
  pose proof (template_completed_environment_view wfΣ declarations translated) as view.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) left_typed) as [sA sorted_left].
  change (kernel_returns (comparison_in_kernel declarations universes
    (compare (K.read_context (trans_local Γ')) (K.read (length (trans_local Γ')) (trans left))
      (K.read (length (trans_local Γ')) (trans right)))) (Some true)) in execution.
  unfold trans_local at 2 3 in execution. rewrite !length_map in execution.
  cbn [comparison_in_kernel dispatch_comparison] in execution.
  rewrite (H.term_relevance_typed wfΣ hInj hNorm declarations Γ' left A sA view
    left_typed sorted_left) in execution.
  destruct (relevance_of_sort sA) eqn:left_relevance.
  2: {
    assert (proof_sort : Sort.is_sprop sA = true) by (destruct sA; cbn [relevance_of_sort relevance_of_family Sort.to_family Sort.is_sprop] in *; congruence).
    exact (irrelevance_sound wfΣ hInj hNorm hComparison Γ' left right A B A sA
      left_typed right_typed comparable left_typed sorted_left proof_sort). }
  destruct (eqb_template_term (K.syntax (K.read (length Γ') (trans left)))
    (K.syntax (K.read (length Γ') (trans right)))) eqn:equal.
  { pose proof (equal_read_sound wfΣ hInj hHeads hNorm hComparison (trans_local Γ') (trans left) (trans right)) as sound.
    rewrite trans_local_length in sound.
    exact (sound equal eq_refl Γ' left right eq_refl eq_refl eq_refl
      A B left_typed right_typed comparable). }
  destruct (template_native_disjoint (K.syntax (K.read (length Γ') (trans left)))
    (K.syntax (K.read (length Γ') (trans right)))).
  { apply kernel_return_value in execution. discriminate. }
  destruct (annotated_typing_boundary (wfΣ := wfΣ) right_typed) as [sB sorted_right].
  rewrite (H.term_relevance_typed wfΣ hInj hNorm declarations Γ' right B sB view
    right_typed sorted_right) in execution.
  destruct (relevance_of_sort sB) eqn:right_relevance.
  2: { apply kernel_return_value in execution. discriminate. }
  apply kernel_call_returns in execution as [lhs_head [lhs_sound execution]].
  apply kernel_call_returns in execution as [rhs_head [rhs_sound execution]].
  destruct (lhs_sound Γ' left A sA eq_refl eq_refl left_typed sorted_left (eq_sym left_relevance))
    as [[lhs [lhs_encoded lhs_conversion]]].
  destruct (rhs_sound Γ' right B sB eq_refl eq_refl right_typed sorted_right (eq_sym right_relevance))
    as [[rhs [rhs_encoded rhs_conversion]]].
  apply lifted_comparison_returns in execution.
  rewrite lhs_encoded, rhs_encoded in execution.
  eapply (comparable_join_conversions wfΣ hInj hNorm comparable left_typed right_typed
    lhs_conversion rhs_conversion).
  assert (sound : comparison_sound (Σ := Σ) (trans_local Γ') (trans lhs) (trans rhs) (Some true)).
  { apply (residuals_sound (declarations := declarations) wfΣ hInj hHeads hNorm hComparison translated). now rewrite trans_local_length. }
  exact (sound eq_refl Γ' lhs rhs eq_refl eq_refl eq_refl A B
    (snd (conv_typing wfΣ _ _ _ _ lhs_conversion)) (snd (conv_typing wfΣ _ _ _ _ rhs_conversion)) comparable).
Qed.

Local Lemma expose_in_kernel_sound ctx rel subject result :
  kernel_returns (expose_in_kernel declarations universes unfolds ctx rel subject) result ->
  exposure_sound ctx rel subject result.
Proof.
  intros observed Γ t A s -> -> typed sorted ->.
  destruct (relevance_of_sort s) eqn:relevance.
  2: { cbn [expose_in_kernel] in observed. apply kernel_return_value in observed as <-.
       constructor. exists t. split; [reflexivity|now apply conv_Refl]. }
  assert (relevant : Sort.is_sprop s = false) by
    (destruct s; cbn [relevance_of_sort relevance_of_family Sort.to_family Sort.is_sprop] in *; congruence).
  cbn [expose_in_kernel o_lift orec_bind] in observed.
  apply kernel_guard_returns in observed as [ready observed].
  assert (head_observed : _ ↦ value _ ready)
    by exact (conj ready (fun witness => unique_value _ witness ready)).
  destruct (H.reduce_head_typed_result wfΣ hInj hHeads hNorm declarations universes
    unfolds Γ t A s _ (template_constants_of_translation wfΣ translated)
    (template_completed_environment_view wfΣ declarations translated)
    typed sorted relevant head_observed) as [[exposed [head_encoding head_conversion]]].
  rewrite head_encoding in observed.
  destruct (H.prepare_singleton_request declarations universes (locals Γ) Relevant (quote Γ exposed))
    as [plan|] eqn:prepared in observed.
  2: { apply kernel_return_value in observed as <-.
       constructor. exists exposed. exact (eq_refl, head_conversion). }
  apply kernel_call_returns in observed as [answer [guard observed]].
  destruct answer as [[|]|]; try solve [
    apply kernel_return_value in observed as <-;
    constructor; exists exposed; exact (eq_refl, head_conversion)].
  destruct (plan.(H.singleton_finish) tt) as [next|] eqn:finished in observed.
  2: { apply kernel_return_value in observed as <-.
       constructor. exists exposed. exact (eq_refl, head_conversion). }
  pose proof (snd (conv_typing wfΣ _ _ _ _ head_conversion)) as exposed_typed.
  assert (exposed_relevant : OracleWhnfAtoms.typed_relevant (Σ := Σ) Γ exposed)
    by (exists A, s; exact (exposed_typed, (sorted, relevant))).
  destruct (prepared_singleton_reaches Γ exposed plan next exposed_relevant prepared guard finished)
    as [next_encoding reached].
  destruct (reached A exposed_typed) as [[reduct [closed_reduct contracted]]].
  rewrite <- closed_reduct in next_encoding.
  pose proof (snd (conv_typing wfΣ _ _ _ _ contracted)) as reduct_typed.
  apply kernel_call_returns in observed as [target [IH returned]].
  apply kernel_return_value in returned as <-.
  destruct (IH Γ reduct A s eq_refl next_encoding reduct_typed sorted (eq_sym relevance)) as [[head [read_head tail]]].
  constructor. exists head. split; [exact read_head|].
  pose proof (PCUICClosedTyp.typing_closed_context typed) as closed.
  eapply conv_Trans; [exact closed|exact head_conversion|].
  eapply conv_Trans; [exact closed|exact contracted|exact tail].
Qed.

Local Lemma kernel_step_sound q result :
  kernel_returns (encoded_step q) result -> kernel_reply_sound q result.
Proof.
  destruct q as [q|ctx rel subject].
  - exact (comparison_in_kernel_sound q result).
  - exact (expose_in_kernel_sound ctx rel subject result).
Qed.

Local Lemma kernel_graph_replies q tree result :
  @orec_graph kernel_request kernel_response encoded_step q tree result ->
  kernel_returns tree result.
Proof.
  intros execution. induction execution.
  - constructor.
  - econstructor. eassumption.
  - econstructor; [eapply kernel_step_sound|]; eassumption.
Qed.

Theorem run_coupled_sound Γ lhs rhs result :
  run_coupled declarations universes unfolds (K.read_context Γ)
    (K.read (length Γ) lhs) (K.read (length Γ) rhs) ↦ result ->
  comparison_sound (Σ := Σ) Γ lhs rhs result.
Proof.
  intros observed.
  set (q := comparison_request (compare (K.read_context Γ) (K.read (length Γ) lhs) (K.read (length Γ) rhs))).
  apply (proj2 (computational_pfix_graph_iff encoded_step q result)) in observed.
  pose proof (kernel_step_sound q result (kernel_graph_replies q _ result observed)) as sound.
  exact (sound Γ lhs rhs eq_refl eq_refl eq_refl).
Qed.

Theorem expose_coupled_sound Γ source A s result :
  typing Σ Γ source A -> typing Σ Γ A (tSort s) ->
  expose_coupled declarations universes unfolds (locals Γ) (relevance_of_sort s) (quote Γ source) ↦ result ->
  ∥ {head : term & (result = quote Γ head) × (Σ ⨾ Γ ⊢ source ≡ head : A)} ∥.
Proof.
  intros typed sorted observed.
  set (q := exposure_request (locals Γ) (relevance_of_sort s) (quote Γ source)).
  apply (proj2 (computational_pfix_graph_iff encoded_step q result)) in observed.
  pose proof (kernel_step_sound q result (kernel_graph_replies q _ result observed)) as sound.
  exact (sound Γ source A s eq_refl eq_refl typed sorted eq_refl).
Qed.
End CoupledSoundness.

Definition run_coupled_cumul declarations universes unfolds locals lhs rhs : partial (option bool) :=
  computational_pfix
    (cumul_step_with universes (expose_coupled declarations universes unfolds)
      (run_coupled declarations universes unfolds))
    (cumul locals lhs rhs).

Section CoupledCumulativitySoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (declarations : Ast.Env.global_declarations)
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations)
  (unfolds : kername -> bool).
Local Abbreviation universes := (template_universes Σ).

Theorem expose_coupled_relevant_sound Γ source A s result :
  typing Σ Γ source A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
  expose_coupled declarations universes unfolds (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans source)) ↦ result ->
  ∥ {head : term & (result = K.read (length Γ) (trans head)) ×
    (Σ ⨾ Γ ⊢ source ≡ head : A)} ∥.
Proof.
  intros typed sorted relevant.
  assert (mark : relevance_of_sort s = Relevant).
  { destruct s; cbn [Sort.is_sprop relevance_of_sort relevance_of_family Sort.to_family] in *; congruence. }
  rewrite <- mark.
  exact (expose_coupled_sound wfΣ hInj hHeads hNorm hComparison
    translated unfolds Γ source A s result typed sorted).
Qed.

Theorem run_coupled_cumul_sound Γ B A sB sA :
  Σ ⨾ Γ ⊢ B : tSort sB -> Σ ⨾ Γ ⊢ A : tSort sA ->
  run_coupled_cumul declarations universes unfolds (K.read_context (trans_local Γ))
    (K.read (length (trans_local Γ)) (trans B))
    (K.read (length (trans_local Γ)) (trans A)) ↦ Some true ->
  ∥ Raise Σ Γ B A ∥.
Proof.
  unfold run_coupled_cumul.
  apply (run_cumul_with_sound wfΣ hInj hHeads hNorm hComparison).
  - exact expose_coupled_relevant_sound.
  - intros Δ X Y sX sY hX hY observed.
    refine (run_coupled_sound wfΣ hInj hHeads hNorm hComparison
      translated unfolds (trans_local Δ) (trans X) (trans Y)
      (Some true) _ eq_refl Δ X Y eq_refl eq_refl eq_refl
      (tSort sX) (tSort sY) hX hY (inl (inr _))).
    + now rewrite trans_local_length.
    + exists sX, sY. split; reflexivity.
Qed.
End CoupledCumulativitySoundness.

Section CoupledExposureObservations.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison) (unfolds : kername -> bool)
  (locals : K.context).
Local Abbreviation step := (kernel_step declarations universes unfolds).
Local Abbreviation run_guard := (run_coupled declarations universes unfolds).
Local Abbreviation contract := (H.contract_singleton_in_head declarations universes run_guard locals Relevant).
Local Abbreviation expose := (expose_coupled declarations universes unfolds locals Relevant).

Local Definition continue_exposure exposed (next : option K.term) :
    orec kernel_request kernel_response K.term :=
  match next with
  | Some target => @o_rec kernel_request kernel_response K.term
      (exposure_request locals Relevant target) o_ret
  | None => o_ret exposed
  end.

Local Lemma coupled_expose_observe input exposed next result :
  H.reduce_head declarations universes unfolds locals Relevant input ↦ exposed ->
  contract exposed ↦ next ->
  orec_returns step (continue_exposure exposed next) result ->
  expose input ↦ result.
Proof.
  intros head contracted continuation.
  unfold expose_coupled.
  apply (proj1 (computational_pfix_graph_iff step (exposure_request locals Relevant input) result)).
  unfold graph. apply orec_returns_graph.
  cbn [kernel_step expose_in_kernel].
  eapply orec_returns_bind; [exact (o_lift_returns _ _ _ head)|].
  apply H.prepare_singleton_request_observes in contracted.
  destruct (H.prepare_singleton_request declarations universes locals Relevant exposed)
    as [plan|] in contracted |- *.
  all: cbn [H.execute_singleton_request] in contracted.
  2: { apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in contracted as <-. exact continuation. }
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ contracted)
    as [answer [observed answer_value]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in answer_value as <-.
  eapply returns_call with (value := answer).
  - unfold run_coupled in observed.
    apply (proj2 (computational_pfix_graph_iff step
      (comparison_request (compare plan.(H.singleton_locals) plan.(H.singleton_left)
        plan.(H.singleton_right))) answer)).
    exact observed.
  - destruct answer as [[|]|]; cbn [continue_exposure] in continuation |- *.
    + destruct (plan.(H.singleton_finish) tt); exact continuation.
    + exact continuation.
    + exact continuation.
Qed.

Theorem expose_coupled_stop input exposed :
  H.reduce_head declarations universes unfolds locals Relevant input ↦ exposed ->
  contract exposed ↦ None ->
  expose input ↦ exposed.
Proof.
  intros head stopped. eapply coupled_expose_observe; [exact head|exact stopped|constructor].
Qed.

Theorem expose_coupled_advance input exposed next result :
  H.reduce_head declarations universes unfolds locals Relevant input ↦ exposed ->
  contract exposed ↦ Some next ->
  expose next ↦ result ->
  expose input ↦ result.
Proof.
  intros head contracted continued.
  eapply coupled_expose_observe; [exact head|exact contracted|].
  cbn [continue_exposure].
  eapply returns_call with (value := result); [|constructor].
  unfold expose_coupled in continued.
  exact (proj2 (computational_pfix_graph_iff step
    (exposure_request locals Relevant next) result) continued).
Qed.
End CoupledExposureObservations.

Section CoupledExposureReplay.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations)
  (unfolds : kername -> bool).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation locals Γ := (K.read_context (trans_local Γ)).
Local Abbreviation quoted Γ a := (K.read (length Γ) (trans a)).
Local Abbreviation compare_guard := (run_coupled declarations universes unfolds).
Local Abbreviation expose Γ := (expose_coupled declarations universes unfolds (locals Γ) Relevant).
Local Abbreviation work Γ := (@TemplateDeltaFreeFusion.head_work declarations universes
  (template_completed_backend declarations universes) (trans_local Γ)).

Local Lemma run_coupled_guard_sound Γ X Y guard_sort :
  typing Σ Γ X (tSort guard_sort) -> typing Σ Γ Y (tSort guard_sort) ->
  compare_guard (locals Γ) (quoted Γ X) (quoted Γ Y) ↦ Some true ->
  ∥ Chain Σ Γ X Y ∥.
Proof.
  intros hX hY observed.
  refine (run_coupled_sound wfΣ hInj hHeads hNorm hComparison
    translated unfolds (trans_local Γ) (trans X) (trans Y)
    (Some true) _ eq_refl Γ X Y eq_refl eq_refl eq_refl
    (tSort guard_sort) (tSort guard_sort) hX hY (inl (inr _))).
  - now rewrite trans_local_length.
  - exists guard_sort, guard_sort. split; reflexivity.
Qed.

Definition coupled_guard_defined :=
  forall Δ X Y guard_sort,
    typing Σ Δ X (tSort guard_sort) -> typing Σ Δ Y (tSort guard_sort) ->
    defined (compare_guard (locals Δ) (quoted Δ X) (quoted Δ Y)).

Local Lemma coupled_head_replays_from_work Γ source A s residual cost :
  typing Σ Γ source A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
  coupled_guard_defined -> work Γ (trans source) residual cost ->
  exists result remaining,
    (expose Γ (quoted Γ source) ↦ result) /\
    work Γ (K.close (length Γ) result) residual remaining /\ remaining <= cost /\
    H.head_step declarations universes unfolds (locals Γ) Relevant result = None /\
    (H.contract_singleton_in_head declarations universes compare_guard (locals Γ) Relevant result ↦ None).
Proof.
  intros typed sorted relevant guard_defined execution.
  eapply (singleton_head_replays_using wfΣ hInj hHeads hNorm hComparison translated unfolds Γ
    compare_guard (fun t => expose Γ t) A s residual
    run_coupled_guard_sound); try eassumption.
  intros subject exposed [next|] observed contracted.
  - exact (fun result => expose_coupled_advance declarations universes unfolds (locals Γ)
      subject exposed next result observed contracted).
  - exact (expose_coupled_stop declarations universes unfolds (locals Γ)
      subject exposed observed contracted).
Qed.

Theorem expose_coupled_typed_defined Γ source A s :
  typing Σ Γ source A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
  coupled_guard_defined -> defined (expose Γ (quoted Γ source)).
Proof.
  intros typed sorted relevant guard_defined.
  destruct (H.typed_head_has_work wfΣ hInj hHeads hNorm hComparison translated Γ source A s
     typed sorted relevant) as [residual [cost execution]].
  destruct (coupled_head_replays_from_work Γ source A s residual cost
    typed sorted relevant guard_defined execution) as [result [remaining [observed _]]].
  exact (proj1 observed).
Qed.

Theorem expose_coupled_typed_replays Γ source A s result residual cost :
  typing Σ Γ source A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
  coupled_guard_defined -> work Γ (trans source) residual cost ->
  expose Γ (quoted Γ source) ↦ result ->
  exists remaining, work Γ (K.close (length Γ) result) residual remaining /\ remaining <= cost.
Proof.
  intros typed sorted relevant guard_defined execution observed.
  destruct (coupled_head_replays_from_work Γ source A s residual cost
    typed sorted relevant guard_defined execution) as [target [remaining [replayed [worked [bound _]]]]].
  destruct observed as [ready observed]. destruct replayed as [ready' replayed].
  rewrite <- (observed ready'), (replayed ready').
  now exists remaining.
Qed.
Definition coupled_guard_complete :=
  forall Δ X Y guard_sort,
    typing Σ Δ X (tSort guard_sort) -> typing Σ Δ Y (tSort guard_sort) ->
    ∥ Chain Σ Δ X Y ∥ ->
    compare_guard (locals Δ) (quoted Δ X) (quoted Δ Y) ↦ Some true.

Theorem expose_coupled_typed_whnf Γ source A s :
  unfolds = (fun _ => true) ->
  coupled_guard_defined -> coupled_guard_complete ->
  typing Σ Γ source A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
  ∥ {head : term &
    (expose Γ (quoted Γ source) ↦ quoted Γ head) ×
    (Σ ⨾ Γ ⊢ source ≡ head : A) × TypingCertificates.whnf Σ Γ head} ∥.
Proof.
  intros policy guard_defined guard_complete typed sorted relevant.
  destruct (TemplateConversionTwoContextsReaderTotal.template_split_value_head_total
    wfΣ hInj hHeads hNorm hComparison (declarations := declarations) translated Γ source A s
    typed sorted relevant) as [head [[converted normal] retained]].
  change (graph (@template_split_body declarations universes (template_completed_backend declarations universes))
    (split_local (request_whnf (trans_local Γ) (trans source))) (Some (trans head))) in retained.
  apply TemplateDeltaFreeTotality.finite_graph_has_work in retained as [cost measured].
  destruct (coupled_head_replays_from_work Γ source A s (trans head) cost
    typed sorted relevant guard_defined measured)
    as [result [remaining [observed [replayed [_ [ordinary singleton]]]]]].
  destruct (expose_coupled_relevant_sound wfΣ hInj hHeads hNorm hComparison
    declarations translated unfolds Γ source A s result typed sorted relevant observed)
    as [[R [read_R converted_R]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ converted_R)) as typed_R.
  assert (relevant_R : OracleWhnfAtoms.typed_relevant (Σ := Σ) Γ R).
  { exists A, s. exact (typed_R, (sorted, relevant)). }
  rewrite read_R in observed, ordinary, singleton, replayed.
  rewrite K.close_read in replayed.
  rewrite policy in ordinary.
  pose proof (H.typed_head_stopping_agrees wfΣ hInj hHeads hNorm hComparison
    translated compare_guard Γ R (trans head) remaining
    relevant_R guard_complete ordinary singleton replayed) as same.
  rewrite same in observed.
  constructor. exists head. exact (observed, (converted, normal)).
Qed.
End CoupledExposureReplay.

Section CoupledCumulativityCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation transparent := (fun _ : kername => true).
Local Abbreviation locals Γ := (K.read_context (trans_local Γ)).
Local Abbreviation quote Γ a := (K.read (length (trans_local Γ)) (trans a)).
Local Abbreviation expose := (expose_coupled declarations universes transparent).
Local Abbreviation compare_guard := (run_coupled declarations universes transparent).

Theorem run_coupled_cumul_complete_from_chains
  (guard_defined : coupled_guard_defined (Σ := Σ) (declarations := declarations) transparent)
  (chain_complete : forall Γ X A sX sA,
    typing Σ Γ X (tSort sX) -> typing Σ Γ A (tSort sA) ->
    Chain Σ Γ X A -> compare_guard (locals Γ) (quote Γ X) (quote Γ A) ↦ Some true)
  Γ X A sX sA :
  typing Σ Γ X (tSort sX) -> typing Σ Γ A (tSort sA) ->
  Raise Σ Γ X A ->
  run_coupled_cumul declarations universes transparent
    (locals Γ) (quote Γ X) (quote Γ A) ↦ Some true.
Proof.
  unfold run_coupled_cumul.
  eapply (run_cumul_with_complete wfΣ hInj hNorm expose compare_guard);
    [|exact chain_complete].
  intros Δ t s typed.
  pose proof (type_Sort Σ Δ s (typing_wf_local typed) (typing_wf_sort wfΣ typed)) as sorted.
  assert (relevant : Sort.is_sprop (Sort.super s) = false) by (destruct s; reflexivity).
  assert (guard_complete : coupled_guard_complete (Σ := Σ) (declarations := declarations) transparent).
  { intros ctx lhs rhs r hl hr [chain].
    rewrite <- (trans_local_length ctx).
    exact (chain_complete ctx lhs rhs r r hl hr chain). }
  destruct (expose_coupled_typed_whnf wfΣ hInj hHeads hNorm hComparison
    translated transparent Δ t (tSort s) (Sort.super s) eq_refl
    guard_defined guard_complete typed sorted relevant)
    as [[head [observed [converted normal]]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as head_typed.
  destruct (lift_core_typing head_typed) as [r sorted_core].
  destruct (whnf_lift_core normal) as [normal_core plain_core].
  assert (unlifted : not_up (lift_core head)).
  { eapply PCUICErasureNormalDeterminism.not_up_of_type; eassumption. }
  pose proof (chain_cons (s; converted) (chain_nil Σ Δ head)) as chain.
  constructor. exists (lift_core head), r.
  split; [|exact (sorted_core, (normal_core, (unlifted, chain_trans chain (lift_core_chain head_typed))))].
  now rewrite trans_local_length, TemplateConversionTwoContextsInferredTotal.trans_lift_core.
Qed.
End CoupledCumulativityCompleteness.

End TemplateLNKernelConversion.
