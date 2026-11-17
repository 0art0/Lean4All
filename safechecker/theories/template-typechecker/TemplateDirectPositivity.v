From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplateOccurrence PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require PCUICNestedPositivitySpec TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateConversionSimulations PCUICCertifiedComparisonOrder.
From Partial Require Util Partial PFix.
From Stdlib Require ssreflect ssrbool Lia Wf_nat.
From Equations Require Equations.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction PCUICAnnotatedProjection PCUICAnnotatedSpine PCUICCases PCUICEquality PCUICInduction PCUICAnnotatedTypingBoundary PCUICGlobalEnv PCUICSize PCUICWfUniverses PCUICAlphaAdmissible PCUICBranchInstantiation PCUICPrimitiveFree PCUICTelescopeWf PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity PCUICComputationalNormalSound PCUICConstructorObserver PCUICNormalCertificate PCUICNormalComparisonInduction.

(** * TemplateDirectPositivity *)
(** Positivity runs on checked Template types. The structural one-step
    reducer deliberately omits local delta and irrelevant iota. Iteration
    and telescope descent are recorded in a partial fixed point. The typed
    reduction and product-descent ranks justify the total API in
    TemplateDirectPositivity; source witnesses remain in proofs. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Notation "'let*' x ':=' p 'in' q" :=
  (match p with Some x => q | None => None end)
  (at level 10, x pattern, p at level 100, q at level 200).

(** Only the selected argument is visited, even after extraction. *)
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Fixpoint direct_positivity_select {X Y} (visit : X -> Y) (args : list X) n : option Y :=
  match args, n with
  | [], _ => None
  | arg :: _, 0 => Some (visit arg)
  | _ :: args, S n => direct_positivity_select visit args n
  end.

Definition direct_positivity_fix ds idx args (argument : nat -> option (option Ast.term)) :=
  match template_fix_relevance ds idx, template_unfold false ds idx with
  | Some Relevant, Some (narg, body) =>
      let* a := nth_error args narg in
      match fst (AstUtils.decompose_app a) with
      | Ast.tConstruct _ _ _ => Some (Ast.mkApps body args)
      | _ => let* answer := argument narg in
             let* a' := answer in
             Some (Ast.mkApps (Ast.tFix ds idx)
               (firstn narg args ++ a' :: skipn (S narg) args))
      end
  | _, _ => None
  end.

Definition direct_positivity_iota declarations ci (p : Ast.predicate Ast.term) args brs k :=
  let* (md, id) := template_inductive declarations ci.(ci_ind) in
  let* cd := nth_error id.(Ast.Env.ind_ctors) k in
  let* br := nth_error brs k in
  let* fields := template_fields_context ci.(ci_ind) p.(Ast.puinst) md cd
    p.(Ast.pparams) br.(Ast.bcontext) in
  let* values := template_context_values fields (skipn ci.(ci_npar) args) in
  Some (TemplateSyntaxSharing.shared_subst0 values br.(Ast.bbody)).

Fixpoint direct_positivity_reduct (declarations : Ast.Env.global_declarations)
    (t : Ast.term) : option Ast.term :=
  match t with
  | Ast.tLetIn _ b _ body => Some (TemplateSyntaxSharing.shared_subst0 [b] body)
  | Ast.tConst kn inst =>
      let* d := template_lookup declarations kn in
      match d with
      | Ast.Env.ConstantDecl cb => option_map (subst_instance inst) cb.(Ast.Env.cst_body)
      | _ => None
      end
  | Ast.tApp f args =>
      match f, args with
      | Ast.tFix ds idx, _ =>
          direct_positivity_fix ds idx args
            (direct_positivity_select (direct_positivity_reduct declarations) args)
      | Ast.tLambda _ _ body, a :: rest => Some (Ast.mkApps (TemplateSyntaxSharing.shared_subst0 [a] body) rest)
      | _, _ => option_map (fun f' => Ast.mkApps f' args) (direct_positivity_reduct declarations f)
      end
  | Ast.tCase ci p c brs =>
      let* (_, id) := template_inductive declarations ci.(ci_ind) in
      match id.(Ast.Env.ind_relevance) with
      | Relevant =>
          let '(head, args) := AstUtils.decompose_app c in
          match head with
          | Ast.tConstruct ind k _ =>
              if eqb ind ci.(ci_ind) then direct_positivity_iota declarations ci p args brs k else None
          | _ => option_map (fun c' => Ast.tCase ci p c' brs) (direct_positivity_reduct declarations c)
          end
      | Irrelevant => None
      end
  | Ast.tProj pr c =>
      let '(head, args) := AstUtils.decompose_app c in
      match head with
      | Ast.tConstruct ind k _ =>
          if eqb ind pr.(proj_ind) && Nat.eqb k 0
          then nth_error args (pr.(proj_npars) + pr.(proj_arg)) else None
      | Ast.tCoFix ds idx => option_map (fun '(_, body) => Ast.tProj pr (Ast.mkApps body args))
          (template_unfold true ds idx)
      | _ => option_map (fun c' => Ast.tProj pr c') (direct_positivity_reduct declarations c)
      end
  | _ => None
  end.

(** Both checks read a named block. The constructor check requires its own
    telescope to be manifest; only argument types undergo head reduction. *)
Inductive direct_positivity_request :=
| positive_argument_request (t : Ast.term)
| positive_constructor_request (i : nat) (t : Ast.term).
Lemma direct_positivity_native_head declarations t ind value args :
  AstUtils.decompose_app t = (Ast.tNat ind value, args) ->
  direct_positivity_reduct declarations t = None.
Proof.
  destruct t; cbn [AstUtils.decompose_app]; intro shape; try discriminate.
  all: injection shape; intros; subst; reflexivity.
Qed.

Definition direct_positivity_response (_ : direct_positivity_request) := bool.

Definition direct_positive_occurrence kn u (arities : list nat) t : bool :=
  let '(head, args) := AstUtils.decompose_app t in
  match head with
  | Ast.tInd ind inst =>
      eqb ind.(inductive_mind) kn && eqb inst u &&
      match nth_error arities ind.(inductive_ind) with
      | Some n => Nat.eqb #|args| n && forallb (template_no_ind_occ kn) args
      | None => false
      end
  | _ => false
  end.

Definition direct_positive_conclusion kn u i t : bool :=
  let '(head, args) := AstUtils.decompose_app t in
  match head with
  | Ast.tInd ind inst => eqb ind (mkInd kn i) && eqb inst u && forallb (template_no_ind_occ kn) args
  | _ => false
  end.

Definition direct_positivity_body declarations kn u arities (q : direct_positivity_request) :
    orec direct_positivity_request direct_positivity_response bool :=
  match q with
  | positive_argument_request t =>
      if template_no_ind_occ kn t then o_ret true else
      match t with
      | Ast.tProd _ A B =>
          if template_no_ind_occ kn A then o_rec (positive_argument_request B) o_ret else o_ret false
      | Ast.tLetIn _ b _ B => o_rec (positive_argument_request (TemplateSyntaxSharing.shared_subst0 [b] B)) o_ret
      | _ =>
          if direct_positive_occurrence kn u arities t then o_ret true else
          match direct_positivity_reduct declarations t with
          | Some t' => o_rec (positive_argument_request t') o_ret
          | None => o_ret false
          end
      end
  | positive_constructor_request i t =>
      match t with
      | Ast.tProd _ A B => o_rec (positive_argument_request A) (fun accepted =>
          if accepted then o_rec (positive_constructor_request i B) o_ret else o_ret false)
      | Ast.tLetIn _ b _ B => o_rec (positive_constructor_request i (TemplateSyntaxSharing.shared_subst0 [b] B)) o_ret
      | _ => o_ret (direct_positive_conclusion kn u i t)
      end
  end.

Definition direct_positivity declarations kn u arities :=
  computational_pfix (direct_positivity_body declarations kn u arities).

(** The request of an argument that is not closed, not an occurrence, and
    whose readback steps, is the request of its reduct. *)
Lemma direct_positivity_body_fallback declarations kn u arities raw next :
  template_no_ind_occ kn raw = false -> direct_positive_occurrence kn u arities raw = false ->
  direct_positivity_reduct declarations raw = Some next ->
  direct_positivity_body declarations kn u arities (positive_argument_request raw) =
    o_rec (positive_argument_request next) o_ret.
Proof.
  intros free occ red. cbn [direct_positivity_body]. rw free.
  destruct raw; rw ?occ ?red; try reflexivity; try discriminate red.
  cbn [direct_positivity_reduct] in red. injection red as <-. reflexivity.
Qed.

Lemma direct_positivity_graph_value declarations kn u arities q answer :
  graph (direct_positivity_body declarations kn u arities) q answer ->
  direct_positivity declarations kn u arities q ↦ answer.
Proof. apply (proj1 (computational_pfix_graph_iff _ _ _)). Qed.

(** * TemplateDirectPositivityReduction *)
Set Default Goal Selector "1".
(** Erasure lemmas for the direct positivity reducer. *)
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction PCUICAnnotatedProjection PCUICAnnotatedSpine PCUICCases PCUICEquality PCUICInduction PCUICAnnotatedTypingBoundary PCUICGlobalEnv.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICClosedTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalInjectivity PCUICComputationalNormalSound.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion PCUICNestedPositivitySpec TemplateConversionFoundations TemplateConversionEnvironmentModel.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionEnvironment
  TemplateConversionHeadReduction TemplateConversionCase.

(** Positivity reduction reads constants and elimination metadata, but never
    the record-eta flag. Keeping this view separate lets an original staged
    constructor be interpreted against the completed declaration table. *)
Record template_positivity_view {cf : checker_flags} (Σ : global_env_ext)
    declarations : Prop := {
  template_positivity_constant : forall kn cb, declared_constant Σ kn cb ->
    template_lookup declarations kn = Some (Ast.Env.ConstantDecl (trans_constant_body cb));
  template_positivity_eliminable : forall ind md id, declared_inductive Σ ind md id ->
    id.(ind_kelim) <> None -> template_completed_inductive_translation Σ declarations ind md id;
  template_positivity_constructor : forall ind k md id cd, declared_constructor Σ (ind,k) md id cd ->
    template_completed_inductive_translation Σ declarations ind md id
}.

Definition template_environment_positivity_view {cf : checker_flags}
    {Σ : global_env_ext} {declarations}
    (view : template_environment_view Σ declarations) : template_positivity_view Σ declarations :=
  {| template_positivity_constant := template_view_constant _ _ view;
     template_positivity_eliminable := template_view_eliminable _ _ view;
     template_positivity_constructor := template_view_constructor _ _ view |}.
#[global] Coercion template_environment_positivity_view : template_environment_view >-> template_positivity_view.

Lemma direct_positivity_select_nth {X Y} (visit : X -> Y) args n :
  direct_positivity_select visit args n = option_map visit (nth_error args n).
Proof. induction args in n |- *; destruct n; cbn; auto. Qed.

Definition direct_positivity_fix_head t :=
  match fst (AstUtils.decompose_app t) with Ast.tFix _ _ => true | _ => false end.

Lemma direct_positivity_map_apps xs ys (o : option Ast.term) :
  option_map (fun t => Ast.mkApps t (xs ++ ys)) o =
  option_map (fun t => Ast.mkApps t ys) (option_map (fun t => Ast.mkApps t xs) o).
Proof. destruct o; cbn [option_map]; [now rw AstUtils.mkApps_app|reflexivity]. Qed.

Lemma direct_positivity_reduct_app declarations f args :
  direct_positivity_fix_head f = false ->
  (match f with Ast.tLambda _ _ _ => False | Ast.tApp _ [] => False | _ => True end) ->
  direct_positivity_reduct declarations (Ast.mkApps f args) =
    option_map (fun f' => Ast.mkApps f' args) (direct_positivity_reduct declarations f).
Proof.
  intros nonfix shape. destruct args as [|a args]; [cbn [Ast.mkApps]; now destruct (direct_positivity_reduct declarations f)|].
  destruct f; cbn [Ast.mkApps direct_positivity_reduct] in *;
    try contradiction; try discriminate; try reflexivity.
  all: try (match goal with
    |- match ?o with _ => _ end = _ => destruct o as [[]|] end; reflexivity).
  destruct args0 as [|b rest]; [contradiction|].
  unfold direct_positivity_fix_head, AstUtils.decompose_app in nonfix. cbn [fst] in nonfix.
  change (direct_positivity_reduct declarations (Ast.tApp f ((b :: rest) ++ a :: args)) =
    option_map (fun f' => Ast.mkApps f' (a :: args))
      (direct_positivity_reduct declarations (Ast.tApp f (b :: rest)))).
  destruct f; try discriminate nonfix;
    cbn [direct_positivity_reduct]; try apply direct_positivity_map_apps;
    try reflexivity.
  cbn [app option_map]. now rw AstUtils.mkApps_app.
Qed.

Lemma direct_positivity_fix_head_apps f args :
  direct_positivity_fix_head (Ast.mkApps f args) = direct_positivity_fix_head f.
Proof. destruct f, args; reflexivity. Qed.

(** A spine whose head is not a lift, of a type or of an arity. *)
Definition spine_unlifted (t : term) : Prop :=
  match fst (decompose_app t) with tUp _ _ _ | tUpA _ _ _ => False | _ => True end.

Lemma spine_unlifted_app na sA sB A B f a :
  spine_unlifted (tApp na sA sB A B f a) = spine_unlifted f.
Proof.
  unfold spine_unlifted, decompose_app. cbn [decompose_app_rec].
  now rw decompose_app_rec_head.
Qed.

Lemma spine_unlifted_mkApps f args :
  isApp f = false -> match f with tUp _ _ _ | tUpA _ _ _ => False | _ => True end ->
  spine_unlifted (mkApps f args).
Proof.
  intros napp h. unfold spine_unlifted. rw decompose_app_mkApps; [now rw napp|exact h].
Qed.

(** A lift is erased, so the readback sees a fixpoint under it: the two
    heads agree only on a spine whose head is not a lift. *)
Lemma direct_positivity_fix_head_trans t (unlifted : spine_unlifted t) :
  direct_positivity_fix_head (trans t) = fix_spine t.
Proof.
  induction t; cbn [trans]; try reflexivity.
  all: try (unfold spine_unlifted in unlifted; cbn in unlifted; contradiction).
  all: try (rw direct_positivity_fix_head_apps fix_spine_app;
    rw spine_unlifted_app in unlifted; exact (IHt3 unlifted)).
  all: try (rw direct_positivity_fix_head_apps; reflexivity).
  destruct prim as [tag value]. destruct value; reflexivity.
Qed.

Lemma direct_positivity_mkApps_nonempty h l :
  match h with Ast.tApp _ [] => False | _ => True end ->
  match Ast.mkApps h l with Ast.tApp _ [] => False | _ => True end.
Proof.
  intros nonempty. destruct l as [|a l]; [exact nonempty|].
  destruct h; cbn; try exact I. destruct args; cbn; exact I.
Qed.

Lemma direct_positivity_trans_nonempty t :
  match trans t with Ast.tApp _ [] => False | _ => True end.
Proof.
  induction t; cbn [trans]; try exact I; try exact IHt; try exact IHt2.
  all: try (apply direct_positivity_mkApps_nonempty; first [exact I|assumption]).
  destruct prim as [tag value]; destruct value; exact I.
Qed.

Lemma direct_positivity_mkApps_nonlambda h l :
  match h with Ast.tLambda _ _ _ => False | _ => True end ->
  match Ast.mkApps h l with Ast.tLambda _ _ _ => False | _ => True end.
Proof. intros shape. destruct l; [exact shape|]. destruct h; cbn; exact I. Qed.

Lemma direct_positivity_trans_lambda t :
  match t with tLambda _ _ _ _ _ _ | tUp _ _ _ | tUpA _ _ _ => False | _ => True end ->
  match trans t with Ast.tLambda _ _ _ => False | _ => True end.
Proof.
  intros shape. destruct t; try contradiction; cbn [trans]; try exact I.
  all: try (match goal with |- context [Ast.mkApps ?h [?a]] =>
    destruct h; cbn; exact I end).
  all: try (apply direct_positivity_mkApps_nonlambda; exact I).
  destruct prim as [tag value]; destruct value; exact I.
Qed.

Lemma direct_positivity_reduct_lambda declarations g g' :
  direct_positivity_reduct declarations g = Some g' ->
  match g with Ast.tLambda _ _ _ => False | _ => True end.
Proof. destruct g; try (intros; exact I). intro h. discriminate h. Qed.

Lemma direct_positivity_replace_app {X} (l xs : list X) n a :
  n < #|l| ->
  firstn n (l ++ xs) ++ a :: skipn (S n) (l ++ xs) = (firstn n l ++ a :: skipn (S n) l) ++ xs.
Proof.
  induction l as [|x l ih] in n |- *; cbn [length]; intro h; [lia|].
  destruct n; [reflexivity|].
  cbn [firstn skipn app]. now rw (ih n ltac:(lia)).
Qed.

(** The readback of a fixpoint spine that steps keeps stepping, alike, under
    more arguments (the recursive argument is among the first ones). *)
Lemma direct_positivity_fix_extend ds idx l xs (visit : Ast.term -> option Ast.term) r :
  direct_positivity_fix ds idx l (direct_positivity_select visit l) = Some r ->
  direct_positivity_fix ds idx (l ++ xs) (direct_positivity_select visit (l ++ xs)) =
    Some (Ast.mkApps r xs).
Proof.
  unfold direct_positivity_fix.
  destruct (template_fix_relevance ds idx) as [[|]|]; try (intro h; discriminate h).
  destruct (template_unfold false ds idx) as [[narg body]|]; try (intro h; discriminate h).
  rw !direct_positivity_select_nth.
  destruct (nth_error l narg) as [a|] eqn:selected; [|intro h; discriminate h].
  pose proof (nth_error_Some_length selected) as bound.
  rw (nth_error_app1 l xs bound) selected. cbn [option_map].
  destruct (fst (AstUtils.decompose_app a)); intro red.
  all: first
    [ injection red as <-; now rw AstUtils.mkApps_app
    | destruct (visit a) as [a'|]; [|discriminate red]; injection red as <-;
      rw (direct_positivity_replace_app l xs narg a' bound) AstUtils.mkApps_app; reflexivity ].
Qed.

Lemma direct_positivity_fix_prefix ds idx l xs (visit : Ast.term -> option Ast.term) raw :
  (forall narg body, template_unfold false ds idx = Some (narg, body) -> narg < #|l|) ->
  direct_positivity_fix ds idx (l ++ xs) (direct_positivity_select visit (l ++ xs)) = Some raw ->
  ∑ raw', direct_positivity_fix ds idx l (direct_positivity_select visit l) = Some raw'.
Proof.
  unfold direct_positivity_fix. intros bound.
  destruct (template_fix_relevance ds idx) as [[|]|]; try (intro h; discriminate h).
  destruct (template_unfold false ds idx) as [[narg body]|]; try (intro h; discriminate h).
  specialize (bound _ _ eq_refl).
  rw !direct_positivity_select_nth (nth_error_app1 l xs bound).
  destruct (nth_error l narg) as [a|]; [|intro h; discriminate h]. cbn [option_map].
  destruct (fst (AstUtils.decompose_app a)); try (intros _; eexists; reflexivity);
    (destruct (visit a) as [a'|]; [intros _; eexists; reflexivity|intro h; discriminate h]).
Qed.

(** A readback step of a head is a readback step of its application. *)
Lemma direct_positivity_reduct_apps declarations g g' args :
  direct_positivity_reduct declarations g = Some g' ->
  match g with Ast.tApp _ [] => False | _ => True end ->
  direct_positivity_reduct declarations (Ast.mkApps g args) = Some (Ast.mkApps g' args).
Proof.
  intros reduced nonempty.
  destruct args as [|x args]; [exact reduced|].
  destruct (direct_positivity_fix_head g) eqn:fixhead.
  - destruct g; try discriminate fixhead; try discriminate reduced.
    unfold direct_positivity_fix_head, AstUtils.decompose_app in fixhead. cbn [fst] in fixhead.
    destruct g; try discriminate fixhead.
    cbn [Ast.mkApps direct_positivity_reduct] in reduced |- *.
    exact (direct_positivity_fix_extend _ _ _ _ _ _ reduced).
  - rw direct_positivity_reduct_app; [exact fixhead| |now rw reduced].
    pose proof (direct_positivity_reduct_lambda _ _ _ reduced) as nonlambda.
    destruct g; try exact I; assumption.
Qed.

Lemma direct_positivity_reduct_fix declarations ds idx args :
  direct_positivity_reduct declarations (Ast.mkApps (Ast.tFix ds idx) args) =
  direct_positivity_fix ds idx args
    (direct_positivity_select (direct_positivity_reduct declarations) args).
Proof.
  destruct args as [|a args]; [|reflexivity].
  cbn [Ast.mkApps direct_positivity_reduct]. unfold direct_positivity_fix.
  destruct (template_fix_relevance ds idx) as [[|]|], (template_unfold false ds idx) as [[n body]|];
    try reflexivity. destruct n; reflexivity.
Qed.

Section TypedErasure.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (view : template_positivity_view Σ declarations).

Lemma direct_positivity_iota_trans Γ ci p args brs md id cd br k
  (completed : template_completed_inductive_translation Σ declarations ci.(ci_ind) md id)
  (constructor : nth_error id.(ind_ctors) k = Some cd)
  (branch : nth_error brs k = Some br)
  (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
  (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
  (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) md.(ind_params))))
  (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat) :
  direct_positivity_iota declarations ci (template_erased_predicate p)
    (map trans args) (map template_erased_branch brs) k =
  Some (trans (iota_red ci.(ci_npar) p args br)).
Proof.
  destruct completed as [rawmd [rawid [[block body] lookup]]].
  unfold direct_positivity_iota. rw lookup /= nth_error_map branch /=.
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map constructor /=.
  change (match template_fields_context ci.(ci_ind) p.(puinst) rawmd
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
    (map trans p.(pparams)) (map decl_name br.(bcontext)) with
  | Some fields => match template_context_values fields (skipn ci.(ci_npar) (map trans args)) with
    | Some values => Some (Ast.subst0 values (trans br.(bbody)))
    | None => None end
  | None => None end = Some (trans (iota_red ci.(ci_npar) p args br))).
  rw (template_fields_context_branch _ _ _ _ _ _ block consistent parameters shape) -map_skipn.
  destruct (template_iota_substitution ci.(ci_npar) p br args arity) as [values [computed reduct]].
  now rw computed /= reduct.
Qed.

Lemma direct_positivity_delta Γ kn inst cb body T
  (declared : lookup_env Σ kn = Some (ConstantDecl cb))
  (hasbody : cb.(cst_body) = Some body) (typed : typing Σ Γ (tConst kn inst) T) :
  direct_positivity_reduct declarations (trans (tConst kn inst)) =
  Some (trans (subst_instance inst body)).
Proof.
  cbn [trans direct_positivity_reduct].
  rw (template_positivity_constant _ _ view _ _ (declared_constant_from_gen declared)).
  cbn [trans_constant_body Ast.Env.cst_body]. rw hasbody /= trans_subst_instance.
  reflexivity.
Qed.
End TypedErasure.

Lemma direct_positivity_reduct_nonvalue declarations t t'
  (reduced : direct_positivity_reduct declarations t = Some t') :
  match fst (AstUtils.decompose_app t) with Ast.tConstruct _ _ _ | Ast.tCoFix _ _ => False | _ => True end.
Proof.
  destruct t; cbn in *; try exact I; try discriminate.
  destruct t; cbn in *; try exact I; discriminate.
Qed.

Lemma direct_positivity_step_fix declarations mfix idx args narg fn
  (relevant : fix_recursive_relevance mfix idx = Some Relevant)
  (unfolded : unfold_fix mfix idx = Some (narg, fn))
  (constructor : is_constructor narg (map aa_arg args) = true) :
  direct_positivity_reduct declarations (trans (mkApps (tFix mfix idx) args)) =
  Some (trans (mkApps fn args)).
Proof.
  rw !trans_mkApps. cbn [trans]. rw direct_positivity_reduct_fix.
  unfold direct_positivity_fix.
  unfold fix_recursive_relevance in relevant.
  destruct (nth_error mfix idx) as [d|] eqn:declared; [|discriminate].
  destruct (telescope_binder (rarg d) (dtype d)) as [na|] eqn:binder;
    cbn [option_map] in relevant; [|discriminate].
  rw (trans_fix_relevance _ _ _ _ declared binder).
  injection relevant as ->. rw trans_unfold_fix unfolded /=.
  unfold is_constructor in constructor. rw nth_error_map in constructor.
  rw nth_error_map. destruct (nth_error args narg) as [a|] eqn:selected; [|discriminate].
  cbn [option_map] in *.
  destruct a as [na0 sa sb A B a]. destruct a; try discriminate constructor.
  cbn [aa_arg trans]. rw AstUtils.decompose_app_mkApps; reflexivity.
Qed.

Lemma direct_positivity_replace_split {X} (pre : list X) a suffix a' :
  firstn #|pre| (pre ++ a :: suffix) ++ a' :: skipn (S #|pre|) (pre ++ a :: suffix) =
  pre ++ a' :: suffix.
Proof. induction pre; cbn; [reflexivity|now rw IHpre]. Qed.

Lemma direct_positivity_step_fix_arg declarations mfix idx pre a suffix a' narg fn
  (relevant : fix_recursive_relevance mfix idx = Some Relevant)
  (unfolded : unfold_fix mfix idx = Some (narg, fn))
  (index : #|pre| = narg)
  (reduced : direct_positivity_reduct declarations (trans a.(aa_arg)) = Some (trans a')) :
  direct_positivity_reduct declarations (trans (mkApps (tFix mfix idx) (pre ++ a :: suffix))) =
  Some (trans (mkApps (tFix mfix idx)
    (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) a' :: suffix))).
Proof.
  rw !trans_mkApps. cbn [trans]. rw direct_positivity_reduct_fix.
  unfold direct_positivity_fix.
  unfold fix_recursive_relevance in relevant.
  destruct (nth_error mfix idx) as [d|] eqn:declared; [|discriminate].
  destruct (telescope_binder (rarg d) (dtype d)) as [na|] eqn:binder;
    cbn [option_map] in relevant; [|discriminate].
  rw (trans_fix_relevance _ _ _ _ declared binder).
  injection relevant as ->. rw trans_unfold_fix unfolded /=.
  assert (selected : nth_error (pre ++ a :: suffix) narg = Some a).
  { rw -index (nth_error_app_ge pre (a :: suffix) #|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
  rw nth_error_map selected /=.
  pose proof (direct_positivity_reduct_nonvalue _ _ _ reduced) as nonvalue.
  destruct (AstUtils.decompose_app (trans (aa_arg a))) as [head rawargs] eqn:decomposed.
  cbn [fst] in nonvalue. destruct head; try contradiction;
    rw direct_positivity_select_nth nth_error_map selected /= reduced /=;
    f_equal.
  all: rw !map_app /= -index.
  all: replace #|pre| with #|map (fun a => trans a.(aa_arg)) pre| by apply length_map.
  all: now rw direct_positivity_replace_split.
Qed.

Section StepErasure.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations} (view : template_positivity_view Σ declarations).

Theorem direct_positivity_step_trans Γ t u (step : positivity_step Σ Γ t u) :
  forall T, typing Σ Γ t T ->
  if positivity_drop step then trans u = trans t
  else direct_positivity_reduct declarations (trans t) = Some (trans u).
Proof.
  induction step; intros result_type typed; cbn [positivity_drop].
  - cbn [trans direct_positivity_reduct Ast.mkApps]. now rw trans_subst.
  - cbn [trans direct_positivity_reduct]. now rw trans_subst.
  - eapply direct_positivity_delta; eassumption.
  - assert (declared : declared_inductive Σ ci.(ci_ind) mdecl idecl).
    { apply declared_inductive_from_gen. exact (lookup_inductive_declared _ _ _ _ e). }
    pose proof (positivity_typed_branch_context wfΣ _ _ _ _ _ _ _ _ _ _ _ typed declared e1 e2) as alpha.
    rw (positivity_iota_alpha _ _ _ _ _ _ _ alpha).
    pose proof (template_positivity_constructor _ _ view _ _ _ _ _ (conj declared e1)) as completed.
    destruct completed as [rmd [rid [[block body] lookup]]].
    cbn [trans direct_positivity_reduct]. rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) e0.
    rw AstUtils.decompose_app_mkApps; [reflexivity|]. rw /= eqb_refl.
    destruct (ComputationalSoundness.annotated_case_parts typed)
      as [ps [md [id [actual [returned [scrutinee [side branches]]]]]]].
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (wfΣ := wfΣ) declared)
      (declared_inductive_to_gen (wfΣ := wfΣ) actual)) as [-> ->].
    eapply (direct_positivity_iota_trans (Σ := Σ) Γ ci p args brs mdecl idecl cdecl br k).
    + exists rmd, rid. repeat split; eassumption.
    + exact e1.
    + exact e2.
    + exact alpha.
    + destruct side. assumption.
    + exact (template_case_parameters wfΣ actual side).
    + rw (eq_context_upto_names_context_assumptions _ _ alpha) cstr_branch_context_assumptions. exact e3.
  - cbn [trans]. rw trans_mkApps. cbn [trans direct_positivity_reduct].
    rw AstUtils.decompose_app_mkApps; [reflexivity|].
    rw /= trans_unfold_cofix e /=. now rw trans_mkApps.
  - cbn [trans direct_positivity_reduct]. rw AstUtils.decompose_app_mkApps; [reflexivity|].
    rw /= eqb_refl /= nth_error_map e. reflexivity.
  - eapply direct_positivity_step_fix; eassumption.
  - assert (selected : nth_error (pre ++ a :: suffix) narg = Some a).
    { rw -e1 (nth_error_app_ge pre (a :: suffix) #|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
    destruct (positivity_spine_argument _ _ _ _ _ _ typed selected) as [argument sorted].
    specialize (IHstep _ argument). revert IHstep.
    destruct (positivity_drop step); intro reduced.
    + rw !trans_mkApps !map_app. cbn [map aa_arg]. now rw reduced.
    + eapply direct_positivity_step_fix_arg; eassumption.
  - exfalso. exact (typed_up_product wfΣ hInj hNorm (annotated_app_head typed)).
  - exfalso. destruct (ComputationalSoundness.annotated_case_parts typed)
      as [ps [md [id [d [hp [hc rest]]]]]].
    exact (typed_up_inductive wfΣ hInj hNorm hc).
  - exfalso. destruct (annotated_projection_inversion typed)
      as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
    exact (typed_up_inductive wfΣ hInj hNorm scrutinee).
  - exfalso.
    assert (selected : nth_error (pre ++ a :: suffix) narg = Some a).
    { rw -e1 (nth_error_app_ge pre (a :: suffix) #|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
    destruct (annotated_mkApps_head typed) as [V fixTyped].
    destruct (PCUICFixArgumentRelevance.annotated_fix_inversion fixTyped)
      as [d [s0 [declared [_ [_ guarded]]]]].
    assert (narg = d.(rarg)) as ->.
    { unfold unfold_fix in e0. rw declared in e0. congruence. }
    destruct (PCUICFixArgumentRelevance.fix_argument_inductive wfΣ hInj hNorm typed declared selected)
      as [ind' [u' [pars' typedArg]]].
    rw e2 in typedArg. exact (typed_up_inductive wfΣ hInj hNorm typedArg).
  - specialize (IHstep _ (annotated_app_head typed)). revert IHstep.
    destruct (positivity_drop step); intro reduced; cbn [trans].
    + now rw reduced.
    + exact (direct_positivity_reduct_apps declarations _ _ [trans a] reduced
        (direct_positivity_trans_nonempty f)).
  - assert (declared : declared_inductive Σ ci.(ci_ind) mdecl idecl).
    { apply declared_inductive_from_gen. exact (lookup_inductive_declared _ _ _ _ e). }
    destruct (template_positivity_eliminable _ _ view _ _ _ declared
      (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed declared))
      as [rmd [rid [[block body] lookup]]].
    destruct (ComputationalSoundness.annotated_case_parts typed)
      as [ps [md [id [actual [returned [scrutinee [side branches]]]]]]].
    specialize (IHstep _ scrutinee). revert IHstep.
    destruct (positivity_drop step); intro IHstep; [cbn [trans]; now rw IHstep|].
    pose proof (direct_positivity_reduct_nonvalue _ _ _ IHstep) as nonvalue.
    cbn [trans direct_positivity_reduct]. rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) e0.
    destruct (AstUtils.decompose_app (trans c)) as [head args] eqn:parts.
    cbn [fst] in nonvalue. destruct head; try contradiction; now rw IHstep.
  - destruct (annotated_projection_inversion typed)
      as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
    specialize (IHstep _ scrutinee). revert IHstep.
    destruct (positivity_drop step); intro IHstep; [cbn [trans]; now rw IHstep|].
    pose proof (direct_positivity_reduct_nonvalue _ _ _ IHstep) as nonvalue.
    cbn [trans direct_positivity_reduct].
    destruct (AstUtils.decompose_app (trans c)) as [head args] eqn:parts.
    cbn [fst] in nonvalue. destruct head; try contradiction; now rw IHstep.
  - destruct (ComputationalSoundness.inversion_tUpA_parts typed)
      as (na' & sA' & sB' & A' & B' & s & sT & sU & eP & hg & rest).
    exact (IHstep _ hg).
  - (* the push is silent: both lifts are erased *)
    generalize (B' {0 := a}). intro X. destruct X; reflexivity.
  - (* so are the drops of an arity lift (TO_REVIEW note 101) *) reflexivity.
  - reflexivity.
  - reflexivity.
  - rw !trans_mkApps !map_app. cbn [map aa_arg]. rw e2. reflexivity.
  - reflexivity.
  - generalize (B' {0 := a}). intro X. destruct X; reflexivity.
Qed.
End StepErasure.

(** * TemplateDirectPositivityReflection *)
Set Default Goal Selector "1".
(** A successful Template positivity step reflects a source positivity step
    when the input has already been checked. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICPositivityReduction PCUICCases PCUICEquality PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICSize PCUICWfUniverses PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICBranchInstantiation.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICClosedTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalInjectivity PCUICConstructorObserver PCUICComputationalNormalSound.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateConversionSimulations PCUICNestedPositivitySpec.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia Wf_nat.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
From MetaRocq.PCUIC.Conversion Require PCUICFixArgumentRelevance PCUICNormalCertificate.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionEnvironment
  TemplateConversionHeadReduction TemplateConversionCase TemplateConversionSimulation.

Lemma spine_unlifted_head t : spine_unlifted t ->
  match t with tUp _ _ _ | tUpA _ _ _ => False | _ => True end.
Proof. destruct t; try (intros; exact I); unfold spine_unlifted; cbn; exact id. Qed.

(** A lift value does not step, and its readback does not either. *)
Lemma pos_lift_value_reduct declarations t :
  pos_lift_value t = true -> direct_positivity_reduct declarations (trans t) = None.
Proof.
  induction t; intro v.
  all: try (destruct (pos_lift_value_fix_inv _ v I) as [mfix0 [idx0 [args0 [d0 [[shape nth] short]]]]];
    rw shape trans_mkApps; cbn [trans];
    rw direct_positivity_reduct_fix /direct_positivity_fix trans_unfold_fix;
    unfold unfold_fix; rw nth; cbn [option_map fst snd];
    destruct (template_fix_relevance _ idx0) as [[|]|]; try reflexivity;
    rw nth_error_map (proj2 (nth_error_None _ _) short); reflexivity).
  - reflexivity.
  - cbn [trans pos_lift_value] in *. auto.
Qed.

Lemma direct_positive_ordinary_head t (nonlambda : isLambda t = false)
  (unlifted : match t with tUp _ _ _ | tUpA _ _ _ => False | _ => True end) :
  match trans t with Ast.tLambda _ _ _ | Ast.tApp _ [] => False | _ => True end.
Proof.
  destruct t; cbn [trans isLambda] in *; try contradiction; try exact I; try discriminate.
  - destruct (trans t3); cbn; try exact I. destruct args; exact I.
  - destruct args; exact I.
  - destruct args; exact I.
  - destruct prim as [tag value]. destruct value; exact I.
Qed.

Section Reflection.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations} (view : template_positivity_view Σ declarations).

Lemma direct_positive_iota_progress Γ ci p k u args brs T md id
  (typed : typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T)
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant) :
  ∑ result, positivity_step Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) result.
Proof.
  destruct (constructor_case_branch_data (wfΣ := wfΣ) typed) as [br [branch count]].
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md' [id' [declared' [returned [scrutinee [side branches]]]]]]].
  destruct (declared_inductive_inj
    (declared_inductive_to_gen (wfΣ := wfΣ) declared)
    (declared_inductive_to_gen (wfΣ := wfΣ) declared')) as [same_md same_id]. subst md' id'.
  destruct (inversion_tConstruct_decl scrutinee) as [md' [id' [cd [constructor consistent]]]].
  destruct (declared_inductive_inj
    (declared_inductive_to_gen (wfΣ := wfΣ) declared)
    (declared_inductive_to_gen (wfΣ := wfΣ) (proj1 constructor))) as [same_md same_id]. subst md' id'.
  pose proof (positivity_typed_branch_context wfΣ _ _ _ _ _ _ _ _ _ _ _ typed declared (proj2 constructor) branch) as alpha.
  pose proof (template_case_parameters wfΣ declared side) as parameters.
  pose proof (ctx_inst_length parameters) as parameter_count.
  rw context_assumptions_rev context_assumptions_subst_instance
    -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)) in parameter_count.
  eexists. eapply pos_iota.
  - exact (declared_inductive_lookup_gen (declared_inductive_to_gen (wfΣ := wfΣ) declared)).
  - exact relevant.
  - exact (proj2 constructor).
  - exact branch.
  - rw (eq_context_upto_names_context_assumptions _ _ alpha) cstr_branch_context_assumptions in count. exact count.
  - exact parameter_count.
  - exact (closed_cstr_branch_context_npars (wfΣ := wfΣ) constructor).
  - rw (All2_length alpha). apply cstr_branch_context_length.
Qed.

(** A term typed at an inductive type, or at a product, is not a type lift. *)
Lemma typed_inductive_root {Γ t i u args} :
  typing Σ Γ t (tInd i u args) -> match t with tUp _ _ _ => False | _ => True end.
Proof. intro typed. destruct t; try exact I. exact (typed_up_inductive wfΣ hInj hNorm typed). Qed.

Lemma typed_product_root {Γ t na sa sb A B} :
  typing Σ Γ t (tProd na sa sb A B) -> match t with tUp _ _ _ => False | _ => True end.
Proof. intro typed. destruct t; try exact I. exact (typed_up_product wfΣ hInj hNorm typed). Qed.

(** A product is a type, not a function; an arity lift is a function, not a type. *)
Lemma typed_product_not_function {Γ na sa sb A B na' sa' sb' A' B'} :
  typing Σ Γ (tProd na sa sb A B) (tProd na' sa' sb' A' B') -> False.
Proof.
  intro typed.
  pose proof (type_Prod _ _ _ _ _ _ _ (ComputationalSoundness.inversion_Prod_dom typed)
    (PCUICTelescopeWf.inversion_Prod_codom typed)) as rebuilt.
  exact (chain_sort_product_absurd wfΣ hInj hNorm (typing_wf_local typed)
    (typing_wf_sort wfΣ rebuilt)
    (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ rebuilt typed)).
Qed.

Lemma typed_upA_not_sort {Γ T s' f s} : typing Σ Γ (tUpA T s' f) (tSort s) -> False.
Proof.
  intro typed.
  destruct (PCUICAnnotatedTypingUnique.typing_head_chain typed) as [X [head ch]].
  depelim head.
  destruct (ComputationalSoundness.inversion_tUpA_parts typed)
    as (na' & sA' & sB' & A' & B' & s0 & sT & sU & eP & hg & rest).
  subst T. cbn [arity_up] in ch.
  exact (chain_sort_product_absurd wfΣ hInj hNorm (typing_wf_local typed)
    (typing_wf_sort wfΣ typed) (PCUICConversionChain.chain_sym ch)).
Qed.

Lemma typed_sort_root {Γ t s} : typing Σ Γ t (tSort s) ->
  match t with tUp _ _ _ => False | _ => True end ->
  match t with tUp _ _ _ | tUpA _ _ _ => False | _ => True end.
Proof.
  intros typed root. destruct t; try exact I; [exact root|exact (typed_upA_not_sort typed)].
Qed.

(** A typed term that is not a type lift, and whose core below the lifts is a
    product or an inductive, is that core: an arity lift is over a function. *)
Lemma typed_root_core {Γ t T} (typed : typing Σ Γ t T)
  (root : match t with tUp _ _ _ => False | _ => True end)
  (saturated : match source_surface_core t with
     | tInd _ _ _ | tProd _ _ _ _ _ => True | _ => False end) :
  source_surface_core t = t.
Proof.
  destruct t; cbn [source_surface_core] in *; try contradiction; try reflexivity.
  exfalso.
  destruct (ComputationalSoundness.inversion_tUpA_parts typed)
    as (na' & sA' & sB' & A' & B' & s0 & sT & sU & eP & hg & rest).
  subst.
  destruct (product_typed_core wfΣ hInj hNorm hg) as (na2 & sA2 & sB2 & A2 & B2 & core).
  destruct (source_surface_core t2); try contradiction.
  - exact (typed_product_not_function core).
  - exact (template_product_head_not_saturated wfΣ hInj hNorm core).
Qed.

Lemma direct_positive_fix_progress Γ ds idx args T raw
  (typed : typing Σ Γ (mkApps (tFix ds idx) args) T)
  (recurse : forall n a raw,
    nth_error args n = Some a -> match a.(aa_arg) with tUp _ _ _ => False | _ => True end ->
    direct_positivity_reduct declarations (trans a.(aa_arg)) = Some raw ->
    ∥ ∑ result, positivity_step Σ Γ a.(aa_arg) result ∥)
  (reduces : direct_positivity_reduct declarations (trans (mkApps (tFix ds idx) args)) = Some raw) :
  ∥ ∑ result, positivity_step Σ Γ (mkApps (tFix ds idx) args) result ∥.
Proof.
  destruct (annotated_mkApps_head typed) as [V fixTyped].
  destruct (PCUICFixArgumentRelevance.annotated_fix_inversion fixTyped)
    as [d [s [declared [_ [_ guarded]]]]].
  destruct (PCUICFixArgumentRelevance.wf_fixpoint_binder guarded declared) as [na binder].
  rw trans_mkApps direct_positivity_reduct_fix /direct_positivity_fix
    (trans_fix_relevance _ _ _ _ declared binder) trans_unfold_fix in reduces.
  destruct (binder_relevance na) eqn:rel;
    destruct (unfold_fix ds idx) as [[narg body]|] eqn:unfolding; cbn [option_map fst snd] in reduces; try discriminate.
  assert (relevance : fix_recursive_relevance ds idx = Some Relevant).
  { unfold fix_recursive_relevance. now rw declared binder /= rel. }
  assert (narg = d.(rarg)) as ->.
  { unfold unfold_fix in unfolding. rw declared in unfolding. congruence. }
  rw nth_error_map in reduces.
  destruct (nth_error args d.(rarg)) as [a|] eqn:selected; cbn [option_map fst snd] in reduces; try discriminate.
  destruct (PCUICFixArgumentRelevance.fix_argument_inductive wfΣ hInj hNorm typed declared selected)
    as [ind' [u' [pars' typedArg]]].
  pose proof (argUnlifted := typed_inductive_root typedArg).
  destruct (AstUtils.decompose_app (trans a.(aa_arg))) as [head arguments] eqn:decomposed.
  destruct head; try (cbn [fst] in reduces).
  all: try match type of reduces with
  | context [direct_positivity_select _ _ _] =>
    rw direct_positivity_select_nth nth_error_map selected /= in reduces;
    destruct (direct_positivity_reduct declarations (trans a.(aa_arg))) as [a'|] eqn:step;
      [|discriminate];
    destruct (recurse _ _ _ selected argUnlifted step) as [[result reduction]];
    destruct (nth_error_split_at args d.(rarg) a selected) as [shape length];
    apply sq; rw {1}shape; eexists; eapply pos_fix_arg; eassumption
  end.
  destruct (positivity_spine_argument _ _ _ _ _ _ typed selected) as [argument sorted].
  destruct (template_trans_constructor_inv wfΣ hInj hNorm argument decomposed) as [source [shape erased]].
  apply sq. eexists. eapply pos_fix; [exact relevance|exact unfolding|].
  unfold is_constructor. rw nth_error_map selected. cbn [option_map].
  change (isConstruct_app a.(aa_arg) = true). rw shape. reflexivity.
Qed.

(** Progress, under any further arguments [xs] of the readback: a typed term
    whose readback steps takes a positivity step, unless it is a lift value
    (then the readback step is the one of an application the caller sees:
    a beta step, or the silent push of an arity lift, TO_REVIEW note 98). *)
Lemma direct_positive_progress t : forall Γ T xs raw,
  typing Σ Γ t T -> match t with tUp _ _ _ => False | _ => True end ->
  direct_positivity_reduct declarations (Ast.mkApps (trans t) xs) = Some raw ->
  ∥ (∑ result, positivity_step Σ Γ t result) + (pos_lift_value t = true) ∥.
Proof.
  induction t as [t ih] using (well_founded_induction (well_founded_ltof term size)).
  intros Γ T xs raw typed root reduces.
  destruct (fix_spine t) eqn:fixhead.
  - unfold fix_spine in fixhead.
    destruct (decompose_app t) as [head args] eqn:spine.
    destruct head; try discriminate fixhead.
    pose proof (decompose_app_inv spine) as shape. subst t.
    destruct (annotated_mkApps_head typed) as [V fixTyped].
    destruct (PCUICFixArgumentRelevance.annotated_fix_inversion fixTyped)
      as [d [s [declared [_ [_ guarded]]]]].
    destruct (Nat.leb_spec #|args| d.(rarg)) as [short|long].
    + apply sq. right. rw pos_lift_value_fix declared. now apply Nat.leb_le.
    + rw trans_mkApps in reduces. cbn [trans] in reduces.
      rw AstUtils.mkApps_app direct_positivity_reduct_fix in reduces.
      match type of reduces with direct_positivity_fix ?ds ?i (?l ++ _) _ = _ =>
        assert (bound : forall narg body,
          template_unfold false ds i = Some (narg, body) -> narg < #|l|) end.
      { intros narg body unf. rw trans_unfold_fix in unf. unfold unfold_fix in unf.
        rw declared in unf. cbn in unf. injection unf as <- _. rw length_map. exact long. }
      destruct (direct_positivity_fix_prefix _ _ _ _ _ _ bound reduces) as [raw' reduces'].
      assert (reduces'' : direct_positivity_reduct declarations
        (trans (mkApps (tFix mfix idx) args)) = Some raw').
      { rw trans_mkApps. cbn [trans]. rw direct_positivity_reduct_fix. exact reduces'. }
      destruct (direct_positive_fix_progress Γ mfix idx args T raw' typed)
        as [[result step]]; [|exact reduces''|].
      * intros n a answer selected root' step.
        assert (smaller : ltof term size a.(aa_arg) (mkApps (tFix mfix idx) args)).
        { unfold ltof. rw size_mkApps.
          pose proof (nth_error_size (annot_size size) selected). unfold annot_size in *. lia. }
        destruct (ih a.(aa_arg) smaller Γ _ [] answer
          (positivity_spine_argument _ _ _ _ _ _ typed selected).1 root' step)
          as [[progress|value]]; [apply sq; exact progress|].
        rw (pos_lift_value_reduct declarations _ value) in step. discriminate step.
      * apply sq. left. exists result. exact step.
  - assert (plain : isLambda t = false ->
      match t with tUp _ _ _ | tUpA _ _ _ => False | _ => True end -> spine_unlifted t ->
      exists raw', direct_positivity_reduct declarations (trans t) = Some raw').
    { intros nonlambda nolift unlifted.
      rw (direct_positivity_reduct_app declarations (trans t) xs
        ltac:(now rw (direct_positivity_fix_head_trans t unlifted))
        (direct_positive_ordinary_head t nonlambda nolift)) in reduces.
      destruct (direct_positivity_reduct declarations (trans t)) as [raw'|];
        [now exists raw'|discriminate]. }
    destruct t as [n|name|e args|s|su su' U|na sa sb A B|na sa sb A B b|na sb b A body B|
      na sa sb A B f a|kn inst|ind inst args|ind k inst args|ci p c brs|
      pr inst pars s c|ds idx|ds idx|prim|TT s' g| native_ind native_value].
    all: try (cbn [trans direct_positivity_reduct] in reduces; discriminate).
    all: try discriminate fixhead.
    all: try (exfalso; exact root).
    all: try (destruct (plain eq_refl I I) as [raw' reduces'];
      cbn [trans direct_positivity_reduct] in reduces'; discriminate reduces').
    + apply sq. right. reflexivity.
    + apply sq. left. eexists. apply pos_zeta.
    + rw fix_spine_app in fixhead.
      assert (reduces_f : direct_positivity_reduct declarations
        (Ast.mkApps (trans f) (trans a :: xs)) = Some raw).
      { cbn [trans] in reduces. rw AstUtils.mkApps_app in reduces. exact reduces. }
      destruct (ih f ltac:(unfold ltof; cbn; lia) Γ _ _ _ (annotated_app_head typed)
        (typed_product_root (annotated_app_head typed)) reduces_f) as [[[result reduction]|value]].
      * apply sq. left. eexists. now apply pos_step_app.
      * destruct f;
          try (destruct (pos_lift_value_fix_inv _ value I) as [m0 [i0 [l0 [d0 [[shape _] _]]]]];
            rw shape fix_spine_fix in fixhead; discriminate fixhead).
        -- apply sq. left. eexists. apply pos_beta.
        -- destruct (ComputationalSoundness.inversion_tUpA_parts (annotated_app_head typed))
             as (na' & sA' & sB' & A' & B' & s0 & sT & sU & eP & hg & hP & hc & rest).
           subst. apply sq. left. eexists. eapply pos_upA_beta_arity; [exact hc|exact value].
    + destruct (plain eq_refl I I) as [raw' reduces'].
      destruct (inversion_tConst typed) as [cb [local [declared consistent]]].
      pose proof (template_positivity_constant Σ declarations view kn cb declared) as lookup.
      cbn [trans direct_positivity_reduct] in reduces'. rw lookup in reduces'.
      change (option_map (subst_instance inst) (option_map trans cb.(cst_body)) = Some raw') in reduces'.
      destruct cb.(cst_body) as [body|] eqn:defined; [|discriminate].
      apply sq. left. eexists. eapply pos_delta.
      * exact (declared_constant_to_gen (wfΣ := wfΣ) declared).
      * exact defined.
      * exact (declared_constant_closed_body _ _ _ _ wfΣ declared defined).
    + destruct (plain eq_refl I I) as [raw' reduces']. destruct args; discriminate reduces'.
    + destruct (plain eq_refl I I) as [raw' reduces']. destruct args; discriminate reduces'.
    + destruct (plain eq_refl I I) as [raw' reduces'].
      destruct (ComputationalSoundness.annotated_case_parts typed)
        as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
      destruct (template_positivity_eliminable Σ declarations view _ _ _ declared
        (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed declared))
        as [rawmd [rawid [[block body] lookup]]].
      cbn [trans direct_positivity_reduct] in reduces'. rw lookup in reduces'.
      rw (template_translated_relevance _ _ _ _ _ _ body) in reduces'.
      destruct id.(ind_relevance) eqn:relevance; [|discriminate].
      destruct (AstUtils.decompose_app (trans c)) as [head args] eqn:spine.
      destruct head.
      all: try solve [rewrite (direct_positivity_native_head _ _ _ _ _ spine) in reduces'; discriminate].
      all: try (destruct (direct_positivity_reduct declarations (trans c)) as [c'|] eqn:step;
        [|discriminate];
        destruct (ih c ltac:(unfold ltof; cbn; lia) Γ _ [] _ scrutinee (typed_inductive_root scrutinee) step)
          as [[[result reduction]|value]];
        [|rw (pos_lift_value_reduct declarations _ value) in step; discriminate step];
        apply sq; left; eexists; eapply pos_step_case;
        [exact (declared_inductive_lookup_gen (declared_inductive_to_gen (wfΣ := wfΣ) declared))
        |exact relevance|exact reduction]).
      destruct (eqb_spec ind ci.(ci_ind)); [subst ind|discriminate].
      destruct (template_trans_constructor_inv wfΣ hInj hNorm scrutinee spine) as [source [shape erased]].
      subst c. apply sq. left.
      exact (direct_positive_iota_progress _ _ _ _ _ _ _ _ _ _ typed declared relevance).
    + destruct (plain eq_refl I I) as [raw' reduces'].
      destruct (annotated_projection_inversion typed) as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
      cbn [trans direct_positivity_reduct] in reduces'.
      destruct (AstUtils.decompose_app (trans c)) as [head args] eqn:spine.
      destruct head.
      all: try solve [rewrite (direct_positivity_native_head _ _ _ _ _ spine) in reduces'; discriminate].
      all: try (destruct (direct_positivity_reduct declarations (trans c)) as [c'|] eqn:step;
        [|discriminate];
        destruct (ih c ltac:(unfold ltof; cbn; lia) Γ _ [] _ scrutinee (typed_inductive_root scrutinee) step)
          as [[[result reduction]|value]];
        [|rw (pos_lift_value_reduct declarations _ value) in step; discriminate step];
        apply sq; left; eexists; exact (pos_step_proj Σ Γ _ _ _ _ _ _ reduction)).
      * destruct (eqb_spec ind pr.(proj_ind)); [subst ind|discriminate].
        destruct idx; [|discriminate].
        destruct (template_trans_constructor_inv wfΣ hInj hNorm scrutinee spine) as [source [shape erased]].
        subst c. cbn in reduces'. rw -erased nth_error_map in reduces'.
        destruct (nth_error source (pr.(proj_npars) + pr.(proj_arg))) as [a|] eqn:selected; [|discriminate].
        apply sq. left. eexists. exact (pos_proj Σ Γ _ _ _ _ _ _ _ selected).
      * destruct (template_trans_cofix_spine_inv wfΣ hInj hNorm scrutinee ltac:(apply PCUICConversionChain.chain_nil) spine) as [source [arguments [[shape definitions] erased]]].
        subst c. rw -definitions trans_unfold_cofix in reduces'.
        destruct (unfold_cofix source idx) as [[narg body]|] eqn:unfolding; [|discriminate].
        apply sq. left. eexists. exact (pos_cofix_proj Σ Γ _ _ _ _ _ _ _ _ _ unfolding).
    + destruct (plain eq_refl I I) as [raw' reduces'].
      destruct prim as [tag value]. destruct value; discriminate reduces'.
    + destruct (ComputationalSoundness.inversion_tUpA_parts typed)
        as (na' & sA' & sB' & A' & B' & s0 & sT & sU & eP & hg & rest). subst TT.
      destruct (ih g ltac:(unfold ltof; cbn; lia) Γ _ xs raw hg (typed_product_root hg) reduces)
        as [[[result reduction]|value]].
      * apply sq. left. eexists. apply pos_step_upA. exact reduction.
      * apply sq. right. exact value.
Qed.

(** The readback step of a typed term that is not a type lift is reflected by
    a positivity step: a silent one, erased, or one with the same reduct. *)
Theorem direct_positivity_reduct_sound Γ t T raw
  (typed : typing Σ Γ t T) (root : match t with tUp _ _ _ => False | _ => True end)
  (reduces : direct_positivity_reduct declarations (trans t) = Some raw) :
  ∥ ∑ result (step : positivity_step Σ Γ t result),
      if positivity_drop step then trans result = trans t else trans result = raw ∥.
Proof.
  destruct (direct_positive_progress t Γ T [] raw typed root reduces) as [[[result step]|value]].
  - pose proof (direct_positivity_step_trans wfΣ hInj hNorm view _ _ _ step _ typed) as simulated.
    apply sq. exists result, step. revert simulated.
    destruct (positivity_drop step); intro simulated; [exact simulated|].
    rw reduces in simulated. now injection simulated.
  - rw (pos_lift_value_reduct declarations _ value) in reduces. discriminate reduces.
Qed.

(** Reflecting one Template reduct on a typed term, in induction form: the
    term reaches a real step through root lift peels and silent pushes,
    bounded by the lift debt (TO_REVIEW note 98). [up] peels a root
    universe lift, [expand] absorbs one silent step and [child] receives
    the real step, whose result erases to the Template reduct. *)
Lemma direct_positivity_reduct_real_ind Γ (P : term -> Prop) raw next
  (reduces : direct_positivity_reduct declarations raw = Some next)
  (up : forall s s' A T, typing Σ Γ (tUp s s' A) T -> P A -> P (tUp s s' A))
  (expand : forall t u T, typing Σ Γ t T -> positivity_step Σ Γ t u -> P u -> P t)
  (child : forall t u T, typing Σ Γ t T -> positivity_step Σ Γ t u -> trans u = next -> P t) :
  forall t T, trans t = raw -> typing Σ Γ t T -> P t.
Proof.
  intros t. remember (lift_debt t) as n eqn:debt. revert t debt.
  induction n as [n ih] using (well_founded_induction Wf_nat.lt_wf).
  intros t debt T erased typed.
  assert (unlifted : match t with tUp _ _ _ => False | _ => True end -> P t).
  { intro root.
    destruct (direct_positivity_reduct_sound _ _ _ _ typed root ltac:(now rw erased))
      as [[result [step reflected]]].
    pose proof (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ step _ typed).1 as typed'.
    revert reflected. destruct (positivity_drop step) eqn:silent; intro reflected.
    - destruct (positivity_silent_debt step silent) as [smaller _].
      assert (erased' : trans result = raw) by now rw reflected.
      exact (expand _ _ _ typed step
        (ih (lift_debt result) ltac:(lia) result eq_refl T erased' typed')).
    - exact (child _ _ _ typed step reflected). }
  destruct t as [ | | | |su su' U| | | | | | | | | | | | | | ]; try exact (unlifted I).
  apply (up _ _ _ _ typed).
  exact (ih (lift_debt U) ltac:(subst n; cbn [lift_debt]; lia) U eq_refl _ erased
    (PCUICConversionBoundary.inversion_tUp typed).1).
Qed.
End Reflection.

(** * TemplateDirectPositivityTotal *)
Set Default Goal Selector "1".
(** Positivity is total on checked types. The normalization certificate and
    its rank occur only in the proof of the partial function's domain. *)
Import PCUICPrimitiveFree.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel PCUICNestedPositivitySpec PCUICCertifiedComparisonOrder PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia Wf_nat.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalCertification PCUICNormalComplete PCUICNormalSound.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp.
From MetaRocq.SafeChecker Require PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Import TemplateConversionTranslation TemplateConversionSimulation.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Lemma direct_positive_let_inv t na b A body
  (unlifted : match t with tUp _ _ _ | tUpA _ _ _ => False | _ => True end) :
  trans t = Ast.tLetIn na b A body ->
  ∑ s value ty result T,
    (t = tLetIn na s value ty result T) * (trans value = b) * (trans ty = A) * (trans result = body).
Proof.
  destruct t; cbn [trans]; try discriminate; try contradiction.
  all: first
    [ intros [= <- <- <- <-]; do 5 eexists; repeat split; reflexivity
    | cbn [Ast.mkApps]; destruct (trans t3); discriminate
    | destruct args; discriminate
    | destruct prim as [tag value]; destruct value; discriminate ].
Qed.

Section Peel.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

(** A lift steps by one of its contractions, which keep the erasure, or
    inside its body. *)
Lemma whred1_up_classify Γ s s' A u :
  C.whred1 Σ Γ (tUp s s' A) u ->
  (trans u = trans A) +
  {A1 & (u = tUp s s' A1) * C.whred1 Σ Γ A A1 * (match A with tUp _ _ _ => False | _ => True end : Prop)}.
Proof.
  unfold C.whred1. intros h. inversion h; subst.
  all: try (exfalso; match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end).
  all: try (left; cbn [trans]; reflexivity).
  all: right; eexists; split; [split; [reflexivity|]|]; [exact X|exact H5].
Qed.

Lemma whnf_up_peel_size Γ s s' A (w : C.whnf Σ Γ (tUp s s' A)) :
  ∑ w' : C.whnf Σ Γ A, certified_derivation_size _ w' <= certified_derivation_size _ w.
Proof.
  unfold C.whnf in w. depelim w.
  all: try (exfalso; eapply PCUICNormalComplete.whne_not_up; eassumption).
  all: try (exfalso; match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end).
  all: try (exfalso; match goal with e : tUp _ _ _ = mkApps _ _ |- _ => pose proof (PCUICNormalSound.mkApps_eq_up _ _ _ _ _ (eq_sym e)); discriminate end).
  all: first [ match goal with H : C.certified_derivation _ (C.nj_whne _ _) |- _ => exists (C.dn_whnf_ne Σ Γ _ H) end
    | exists (C.dn_whnf_ind Σ Γ _ _ _) | exists (C.dn_whnf_sort Σ Γ _) ].
  all: cbv beta iota zeta delta [certified_derivation_size C.certified_derivation_rec]; lia.
Qed.

(** A normalization certificate of a lift yields a smaller one for a term
    with the same erasure, or the lifted body steps. *)
Lemma deep_type_up_peel Γ s s' A n S (cert : C.deep_type Σ Γ (tUp s s' A) n S) :
  (∑ t' n' S' (c : C.deep_type Σ Γ t' n' S'),
    (trans t' = trans A) * (certified_derivation_size _ c < certified_derivation_size _ cert)) +
  (∑ A1 (step : C.whred1 Σ Γ A A1) (c : C.deep_type Σ Γ (tUp s s' A1) n S),
    (certified_derivation_size _ c < certified_derivation_size _ cert) *
    (match A with tUp _ _ _ => False | _ => True end : Prop)).
Proof.
  unfold C.deep_type in cert. depelim cert.
  rename cert1 into reducing. rename cert2 into normal.
  unfold C.deep_red_type in reducing. depelim reducing.
  rename t into typed.
  unfold C.whred in reducing1. depelim reducing1.
  - destruct (whnf_up_peel_size _ _ _ _ reducing2) as [w' le].
    unfold C.deep_type_whnf in normal. depelim normal.
    all: try (exfalso; eapply PCUICNormalComplete.whne_not_up; eassumption).
    pose proof ((PCUICConversionBoundary.inversion_tUp typed).1) as typedA.
    left. exists A, nA, s,
      (C.dn_type_red Σ Γ A A nA s
        (C.dn_red_type Σ Γ A A s typedA (C.dn_red_refl Σ Γ A) w' ltac:(now apply conv_Refl)) normal).
    split; [reflexivity|].
    cbv beta iota zeta delta [certified_derivation_size C.certified_derivation_rec] in le |- *. lia.
  - pose proof (computed := PCUICCertifiedHeadComputation.certified_head_derivation_computation wfΣ hNorm hInj hHeads
      (PCUICCertifiedNormalComputation.certified_type_computation wfΣ hNorm hInj hHeads hComparison)
      (PCUICCertifiedNormalComputation.certified_args_computation wfΣ hNorm hInj hHeads hComparison) _ reducing1_1 _ typed).
    destruct (PCUICComputationalNormalCertification.ComputationalCertification.computation_step_sound wfΣ hNorm hInj hHeads computed typed)
      as [typedU converted].
    assert (conversion : convSpec0 typing Σ Γ  u A' (tSort S)).
    { eapply conv_Trans; [exact (PCUICClosedTyp.typing_closed_context (wfΣ := wfΣ) typed)| |exact c].
      now apply conv_Sym. }
    set (reduct := C.dn_type_red Σ Γ u A' n S
      (C.dn_red_type Σ Γ u A' S typedU reducing1_2 reducing2 conversion) normal).
    assert (less : certified_derivation_size _ reduct <
      certified_derivation_size _ (C.dn_type_red Σ Γ (tUp s s' A) A' n S
        (C.dn_red_type Σ Γ (tUp s s' A) A' S typed (C.dn_red_step Σ Γ (tUp s s' A) u A' reducing1_1 reducing1_2) reducing2 c) normal)).
    { subst reduct. cbv beta iota zeta delta [certified_derivation_size C.certified_derivation_rec]. lia. }
    clearbody reduct.
    destruct (whred1_up_classify _ _ _ _ _ reducing1_1) as [same|[A1 [[-> step] unlifted]]].
    + left. exists u, n, S, reduct. split; [exact same|exact less].
    + right. exists A1, step, reduct. split; [exact less|exact unlifted].
Qed.
End Peel.

Definition direct_positive_request (kind : option nat) t :=
  match kind with
  | Some i => positive_constructor_request i t
  | None => positive_argument_request t
  end.

Section Total.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations} (view : template_environment_view Σ declarations)
  (kn : kername) (u : Instance.t) (arities : list nat).
Let worker := direct_positivity_body declarations kn u arities.

Lemma direct_positivity_unlifted_total Γ t s (typed : typing Σ Γ t (tSort s))
  (root : match t with tUp _ _ _ => False | _ => True end)
  (product : forall na sa sb A B, t = tProd na sa sb A B -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans t)) answer)
  (next : forall result, positivity_step Σ Γ t result -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans result)) answer) :
  forall kind, exists answer, graph worker (direct_positive_request kind (trans t)) answer.
Proof.
  assert (product' : forall na rawA rawB, trans t = Ast.tProd na rawA rawB -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans t)) answer).
  { intros na rawA rawB erased.
    destruct (template_trans_product_inv _ _ _ _ erased) as [sa [sb [A [B [[shape _] _]]]]].
    apply (product na sa sb A B).
    assert (core : source_surface_core t = t) by (apply (typed_root_core wfΣ hInj hNorm typed root); now rewrite shape); rewrite core in shape; clear core. exact shape. }
  assert (letin : forall na rawb rawA rawbody, trans t = Ast.tLetIn na rawb rawA rawbody -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans t)) answer).
  { intros na rawb rawA rawbody erased mode.
    destruct (direct_positive_let_inv _ _ _ _ _ (typed_sort_root wfΣ hInj hNorm typed root) erased)
      as [sb [value [A [body [T [[[shape values] types] bodies]]]]]].
    subst t rawb rawA rawbody.
    destruct (next _ (pos_zeta Σ Γ na sb value A body T) mode) as [answer execution].
    destruct mode as [i|].
    - exists answer. unfold graph, worker. cbn [direct_positive_request direct_positivity_body trans].
      unfold TemplateSyntaxSharing.shared_subst1, TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. rw -(trans_subst body [value] 0). apply orec_returns_graph. eapply returns_call; [exact execution|constructor].
    - unfold graph, worker. cbn [direct_positive_request direct_positivity_body trans template_no_ind_occ].
      destruct (template_no_ind_occ kn (trans value) && template_no_ind_occ kn (trans A) && template_no_ind_occ kn (trans body));
        [exists true; constructor|].
      exists answer. unfold TemplateSyntaxSharing.shared_subst1, TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. rw -(trans_subst body [value] 0). apply orec_returns_graph. eapply returns_call; [exact execution|constructor]. }
  intros kind.
  destruct kind as [i|].
  - destruct (trans t) eqn:erased;
      try (eexists; cbn [direct_positive_request graph worker direct_positivity_body]; constructor).
    + exact (product' _ _ _ eq_refl (Some i)).
    + exact (letin _ _ _ _ eq_refl (Some i)).
  - unfold direct_positive_request, graph, worker.
    cbn [direct_positivity_body].
    destruct (template_no_ind_occ kn (trans t)) eqn:free; [exists true; constructor|].
    assert (fallback : exists answer, orec_returns worker
      (if direct_positive_occurrence kn u arities (trans t) then o_ret true else
       match direct_positivity_reduct declarations (trans t) with
       | Some next => o_rec (positive_argument_request next) o_ret
       | None => o_ret false end) answer).
    { destruct (direct_positive_occurrence kn u arities (trans t)) eqn:occurs; [exists true; constructor|].
      destruct (direct_positivity_reduct declarations (trans t)) as [raw|] eqn:reduced; [|exists false; constructor].
      destruct (direct_positivity_reduct_sound wfΣ hInj hNorm view _ _ _ _ typed root reduced)
        as [[result [step erased]]].
      destruct (next _ step None) as [answer execution].
      exists answer. revert erased. destruct (positivity_drop step); intro erased.
      - (* a silent step: the request of the reduct is the request itself *)
        rw erased in execution. unfold graph in execution.
        cbn [direct_positive_request] in execution.
        apply orec_graph_returns in execution. unfold worker in execution.
        rw (direct_positivity_body_fallback declarations kn u arities _ _ free occurs reduced) in execution.
        exact execution.
      - eapply returns_call; [now rw -erased|constructor]. }
    destruct (trans t) eqn:erased;
      try (destruct fallback as [answer execution]; exists answer; apply orec_returns_graph; exact execution).
    + destruct (product' _ _ _ eq_refl None) as [answer execution].
      exists answer. unfold graph, worker in execution. cbn [direct_positive_request direct_positivity_body] in execution.
      rw free in execution. exact execution.
Qed.

Lemma direct_positivity_domain_rank rank : forall Γ t n s (cert : C.deep_type Σ Γ t n s),
  certified_derivation_size _ cert < rank -> forall kind,
  exists answer, graph worker (direct_positive_request kind (trans t)) answer.
Proof.
  induction rank as [rank ih] using lt_wf_ind.
  intros Γ t n s cert smaller kind.
  assert (recurse : forall Δ v nv sv (child : C.deep_type Σ Δ v nv sv),
    certified_derivation_size _ child < certified_derivation_size _ cert -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans v)) answer).
  { intros. eapply ih; [exact smaller|eassumption]. }
  pose proof (C.deep_type_has_type _ _ _ _ _ cert) as typed.
  assert (lifted : forall su su' A, t = tUp su su' A ->
    exists answer, graph worker (direct_positive_request kind (trans t)) answer).
  { intros su su' A ->.
    destruct (deep_type_up_peel wfΣ hInj hHeads hNorm hComparison _ _ _ _ _ _ cert)
      as [[t' [n' [S' [c [same less]]]]]|[A1 [step [c [less unl]]]]].
    - cbn [trans]. rw -same. exact (recurse _ _ _ _ c less kind).
    - cbn [trans].
      pose proof ((PCUICConversionBoundary.inversion_tUp typed).1) as typedA.
      apply (direct_positivity_unlifted_total Γ A _ typedA unl).
      + intros na sa sb B D ->. exfalso. clear -step. unfold C.whred1 in step. inversion step; subst.
        all: match goal with
          | H : mkApps _ ?l = _ |- _ =>
              destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
          | H : _ = mkApps _ ?l |- _ =>
              destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
          end.
      + intros result pstep mode.
        pose proof (positivity_step_certified wfΣ hInj hHeads hNorm _ _ _ pstep _ typedA) as checked.
        pose proof (PCUICNormalComplete.weak_head_step_unique wfΣ hNorm hInj _ _ _ _ step checked) as same. subst result.
        exact (recurse _ _ _ _ c less mode). }
  assert (product : forall na sa sb A B, t = tProd na sa sb A B -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans t)) answer).
  { intros na sa sb A B -> mode.
    destruct (positivity_product_children_smaller wfΣ hInj hNorm _ _ _ _ _ _ _ _ cert)
      as [nA [nB [ca [cb [lessA lessB]]]]].
    destruct (recurse _ _ _ _ cb lessB mode) as [b codomain].
    destruct mode as [i|].
    - destruct (recurse _ _ _ _ ca lessA None) as [a domain].
      destruct a.
      + exists b. unfold graph, worker. cbn [direct_positive_request direct_positivity_body trans].
        apply orec_returns_graph. eapply returns_call; [exact domain|]. eapply returns_call; [exact codomain|constructor].
      + exists false. unfold graph, worker. cbn [direct_positive_request direct_positivity_body trans].
        apply orec_returns_graph. eapply returns_call; [exact domain|constructor].
    - unfold graph, worker. cbn [direct_positive_request direct_positivity_body trans template_no_ind_occ].
      destruct (template_no_ind_occ kn (trans A)), (template_no_ind_occ kn (trans B)); cbn;
        try (eexists; constructor).
      exists b. apply orec_returns_graph. eapply returns_call; [exact codomain|constructor]. }
  assert (next : forall result, positivity_step Σ Γ t result -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans result)) answer).
  { intros result step mode.
    destruct (positivity_type_reduct_smaller wfΣ hInj hHeads hNorm _ _ _ _ _ cert step) as [child less].
    exact (recurse _ _ _ _ child less mode). }
  destruct t; try exact (lifted _ _ _ eq_refl).
  all: exact (direct_positivity_unlifted_total _ _ _ typed I product next kind).
Qed.

Theorem direct_positivity_typed_total Γ t s kind (typed : typing Σ Γ t (tSort s)) :
  exists answer, graph worker (direct_positive_request kind (trans t)) answer.
Proof.
  destruct (comparison_type_normalization wfΣ hNorm typed) as [n cert].
  exact (direct_positivity_domain_rank (S (certified_derivation_size _ cert)) Γ t n s cert ltac:(lia) kind).
Qed.
End Total.

(** This certificate is a proposition. No source term or normalization
    certificate is inspected by the extracted positivity checker. *)
Inductive direct_positivity_certificate {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (declarations : Ast.Env.global_declarations)
    (raw : Ast.term) : Prop :=
| certify_direct_positivity {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} :
    ∥ wf Σ ∥ -> ∥ DeepTypeCtorInjStatement Σ ∥ -> ∥ DeclarativeNeutralInjectivity Σ ∥ -> ∥ RetroknowledgeWellformed Σ ∥ -> ∥ C.DeepNormalizationIn Σ ∥ ->
    ∥ DeclarativeComparisonInjectivity Σ ∥ ->
    ∥ template_environment_view Σ declarations ∥ ->
    ∥ ∑ Γ t s, typing Σ Γ t (tSort s) * (trans t = raw) ∥ ->
    direct_positivity_certificate declarations raw.

Lemma direct_positivity_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations kn u arities kind raw
  (certificate : direct_positivity_certificate declarations raw) :
  defined (direct_positivity declarations kn u arities (direct_positive_request kind raw)).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [view] [[Γ [t [s [typed erased]]]]]].
  subst raw.
  destruct (direct_positivity_typed_total wfΣ hInj hHeads hNorm hComparison view kn u arities Γ t s kind typed)
    as [answer execution].
  exact (proj1 (direct_positivity_graph_value _ _ _ _ _ _ execution)).
Qed.

Definition check_template_direct_positivity {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations kn u arities kind raw
  (certificate : direct_positivity_certificate declarations raw) : bool :=
  value (direct_positivity declarations kn u arities (direct_positive_request kind raw))
    (direct_positivity_domain declarations kn u arities kind raw certificate).

Lemma check_template_direct_positivity_graph {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations kn u arities kind raw certificate :
  graph (direct_positivity_body declarations kn u arities) (direct_positive_request kind raw)
    (check_template_direct_positivity declarations kn u arities kind raw certificate).
Proof. apply computational_pfix_graph. Qed.

(** * TemplateDirectPositivityCorrectness *)
Set Default Goal Selector "1".
(** Accepted raw positivity checks certify the kernel's positivity relation. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction PCUICTelescopeWf PCUICAnnotatedTypingBoundary PCUICAnnotatedSpine.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICClosedTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalInjectivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel PCUICNestedPositivitySpec PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionSimulation.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

(** A constructor type in the shape fixed by [cstr_eq]: products and lets
    ending in an inductive, with no lift on the way. *)
Fixpoint constructor_spine_shaped (t : term) : Prop :=
  match t with
  | tProd _ _ _ _ B => constructor_spine_shaped B
  | tLetIn _ _ _ _ B _ => constructor_spine_shaped B
  | tInd _ _ _ => True
  | _ => False
  end.

Lemma constructor_spine_shaped_subst s k t :
  constructor_spine_shaped t -> constructor_spine_shaped (subst s k t).
Proof.
  induction t in k |- *; cbn [constructor_spine_shaped subst]; try contradiction; try (intros; exact I).
  - apply IHt2.
  - apply IHt3.
Qed.

Lemma constructor_spine_shaped_it_mkProd_or_LetIn l s t :
  constructor_spine_shaped t -> constructor_spine_shaped (it_mkProd_or_LetIn l s t).
Proof.
  unfold it_mkProd_or_LetIn. induction l as [|d l ih] in s, t |- *; cbn; intros shaped; [exact shaped|].
  apply ih. unfold mkProd_or_LetIn. destruct (decl_body d); exact shaped.
Qed.

Lemma constructor_spine_shaped_core t :
  constructor_spine_shaped t -> source_surface_core t = t.
Proof. destruct t; cbn; try contradiction; reflexivity. Qed.

Lemma constructor_spine_shaped_root t :
  constructor_spine_shaped t -> match t with tUp _ _ _ | tUpA _ _ _ => False | _ => True end.
Proof. destruct t; cbn; try contradiction; intros; exact I. Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations} (view : template_environment_view Σ declarations)
  (kn : kername) (md : mutual_inductive_body).
Let worker := direct_positivity_body declarations kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)).

Lemma direct_positive_closed Γ t T (typed : typing Σ Γ t T) :
  template_no_ind_occ kn (trans t) = true -> no_block_occ kn Γ t.
Proof.
  intro free. unfold no_block_occ. apply/andP. split.
  - exact (subject_closed (wfΣ := wfΣ) typed).
  - now rw -no_ind_occ_trans.
Qed.

Lemma direct_positive_closed_arguments Γ args :
  forallb (template_no_ind_occ kn) (map trans args) = true ->
  forallb (closedn #|Γ|) args = true -> All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args.
Proof.
  induction args as [|a args ih]; cbn; intros free closed; [constructor|].
  move/andP: free => [free rest]. move/andP: closed => [closed others].
  constructor; [|exact (ih rest others)].
  constructor. unfold no_block_occ. rw -no_ind_occ_trans. now apply/andP.
Qed.

Lemma direct_positive_occurrence_sound Γ t T (typed : typing Σ Γ t T)
  (root : match t with tUp _ _ _ => False | _ => True end) :
  direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) (trans t) = true ->
  positive_cstr_arg Σ kn md Γ t.
Proof.
  unfold direct_positive_occurrence.
  destruct (AstUtils.decompose_app (trans t)) as [head args] eqn:spine.
  destruct head; try discriminate.
  move/andP => [identity remaining]. move/andP: identity => [name instance].
  apply eqb_eq in name. apply eqb_eq in instance.
  rw nth_error_map in remaining.
  destruct (nth_error md.(ind_bodies) ind.(inductive_ind)) as [id|] eqn:found; [|discriminate].
  move/andP: remaining => [count free]. move/Nat.eqb_eq: count => count.
  destruct (template_trans_inductive_inv wfΣ hInj hNorm typed spine) as [source [shape erased]].
  assert (core : source_surface_core t = t) by (apply (typed_root_core wfΣ hInj hNorm typed root); now rewrite shape); rewrite core in shape; clear core.
  subst t u args. rw length_map in count.
  eapply pos_arg_concl; [exact count| |now split].
  eapply direct_positive_closed_arguments; [exact free|].
  exact (subject_closed (wfΣ := wfΣ) typed).
Qed.

Lemma direct_positive_conclusion_sound i Γ t T (typed : typing Σ Γ t T)
  (shaped : constructor_spine_shaped t) :
  direct_positive_conclusion kn (abstract_ind_instance md) i (trans t) = true ->
  positive_cstr Σ kn md i Γ t.
Proof.
  unfold direct_positive_conclusion.
  destruct (AstUtils.decompose_app (trans t)) as [head args] eqn:spine.
  destruct head; try discriminate.
  move/andP => [identity free]. move/andP: identity => [name instance].
  apply eqb_eq in name. apply eqb_eq in instance.
  destruct (template_trans_inductive_inv wfΣ hInj hNorm typed spine) as [source [shape erased]].
  rw (constructor_spine_shaped_core _ shaped) in shape.
  subst t ind u args. apply pos_concl.
  eapply direct_positive_closed_arguments; [exact free|].
  exact (subject_closed (wfΣ := wfΣ) typed).
Qed.

Definition direct_positive_post (q : direct_positivity_request) (answer : bool) : Prop :=
  match q with
  | positive_argument_request raw => forall Γ t T, trans t = raw -> typing Σ Γ t T ->
      answer = true -> ∥ positive_cstr_arg Σ kn md Γ t ∥
  | positive_constructor_request i raw => forall Γ t T, trans t = raw -> typing Σ Γ t T ->
      constructor_spine_shaped t -> answer = true -> ∥ positive_cstr Σ kn md i Γ t ∥
  end.

Lemma direct_positive_argument_peel raw (answer : bool)
  (unlifted : forall Γ t T, trans t = raw -> typing Σ Γ t T ->
     match t with tUp _ _ _ => False | _ => True end -> answer = true -> ∥ positive_cstr_arg Σ kn md Γ t ∥) :
  forall Γ t T, trans t = raw -> typing Σ Γ t T -> answer = true -> ∥ positive_cstr_arg Σ kn md Γ t ∥.
Proof.
  intros Γ t. induction t; intros T erased typed accepted; try exact (unlifted _ _ _ erased typed I accepted).
  match goal with ih : forall T : term, _ |- _ =>
    destruct (ih _ erased (PCUICConversionBoundary.inversion_tUp typed).1 accepted) as [positive] end.
  apply sq. now apply pos_arg_up.
Qed.

(** A readback step is reflected after the silent steps of the source, which
    the lift debt bounds (TO_REVIEW note 98). *)
Lemma direct_positive_reduct_peel raw next (answer : bool)
  (reduces : direct_positivity_reduct declarations raw = Some next)
  (child : forall Γ t T, trans t = next -> typing Σ Γ t T -> answer = true ->
     ∥ positive_cstr_arg Σ kn md Γ t ∥) :
  forall Γ t T, trans t = raw -> typing Σ Γ t T -> answer = true -> ∥ positive_cstr_arg Σ kn md Γ t ∥.
Proof.
  intros Γ t. remember (lift_debt t) as n eqn:debt. revert t debt.
  induction n as [n ih] using (well_founded_induction Wf_nat.lt_wf).
  intros t debt T erased typed accepted.
  assert (unlifted : match t with tUp _ _ _ => False | _ => True end ->
    ∥ positive_cstr_arg Σ kn md Γ t ∥).
  { intro root.
    destruct (direct_positivity_reduct_sound wfΣ hInj hNorm view _ _ _ _ typed root ltac:(now rw erased))
      as [[result [step reflected]]].
    pose proof (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ step _ typed).1 as typed'.
    revert reflected. destruct (positivity_drop step) eqn:silent; intro reflected.
    - destruct (positivity_silent_debt step silent) as [smaller _].
      assert (erased' : trans result = raw) by now rw reflected.
      destruct (ih (lift_debt result) ltac:(lia) result eq_refl T erased' typed' accepted) as [positive].
      apply sq. eapply pos_arg_red; [eapply pos_red_step; [exact step|apply pos_red_refl]|exact positive].
    - destruct (child Γ result T reflected typed' accepted) as [positive].
      apply sq. eapply pos_arg_red; [eapply pos_red_step; [exact step|apply pos_red_refl]|exact positive]. }
  destruct t as [ | | | |su su' U| | | | | | | | | | | | | | ]; try exact (unlifted I).
  destruct (ih (lift_debt U) ltac:(subst n; cbn [lift_debt]; lia) U eq_refl _ erased
    (PCUICConversionBoundary.inversion_tUp typed).1 accepted) as [positive].
  apply sq. now apply pos_arg_up.
Qed.

Lemma direct_positive_worker_sound : funind worker (fun _ => True) direct_positive_post.
Proof.
  intros q _. destruct q as [raw|i raw]; unfold worker; cbn [direct_positivity_body].
  - destruct (template_no_ind_occ kn raw) eqn:free.
    + cbn [orec_ind_step direct_positive_post]. intros Γ t T erased typed accepted.
      apply sq. apply pos_arg_closed. eapply direct_positive_closed; [exact typed|now rw erased].
    + assert (fallback : orec_ind_step (positive_argument_request raw) (fun _ => True) direct_positive_post
        (if direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) raw
         then o_ret true else match direct_positivity_reduct declarations raw with
         | Some next => o_rec (positive_argument_request next) o_ret | None => o_ret false end)).
      { destruct (direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) raw) eqn:occurs.
        - cbn [orec_ind_step direct_positive_post]. apply direct_positive_argument_peel.
          intros Γ t T erased typed root accepted.
          apply sq. eapply direct_positive_occurrence_sound; [exact typed|exact root|now rw erased].
        - destruct (direct_positivity_reduct declarations raw) as [next|] eqn:reduces.
          + cbn [orec_ind_step]. split; [exact I|]. intros answer child.
            cbn [direct_positive_post] in *.
            exact (direct_positive_reduct_peel raw next answer reduces child).
          + cbn [orec_ind_step direct_positive_post]. intros; discriminate. }
      destruct raw; try exact fallback.
      * destruct (template_no_ind_occ kn raw1) eqn:domain.
        -- cbn [orec_ind_step]. split; [exact I|]. intros answer child.
           cbn [direct_positive_post] in *. apply direct_positive_argument_peel.
           intros Γ t T erased typed root accepted.
           destruct (template_trans_product_inv _ _ _ _ erased) as [sa [sb [A [B [[shape left] right]]]]].
           assert (core : source_surface_core t = t) by (apply (typed_root_core wfΣ hInj hNorm typed root); now rewrite shape); rewrite core in shape; clear core. subst t.
           destruct (child _ B _ right (inversion_Prod_codom typed) accepted) as [positive].
           apply sq. apply pos_arg_ass; [|exact positive].
           eapply direct_positive_closed; [exact (unlift_TypUniv (annotated_prod_decl typed))|now rw left].
        -- cbn [orec_ind_step direct_positive_post]. intros; discriminate.
  - assert (conclusion : orec_ind_step (positive_constructor_request i raw) (fun _ => True) direct_positive_post
      (o_ret (direct_positive_conclusion kn (abstract_ind_instance md) i raw))).
    { cbn [orec_ind_step direct_positive_post]. intros Γ t T erased typed shaped accepted.
      apply sq. eapply direct_positive_conclusion_sound; [exact typed|exact shaped|now rw erased]. }
    destruct raw; try exact conclusion.
    + cbn [orec_ind_step]. split; [exact I|]. intros domain argument.
      destruct domain; cbn [orec_ind_step].
      * split; [exact I|]. intros answer child.
        cbn [direct_positive_post] in *. intros Γ t T erased typed shaped accepted.
        destruct (template_trans_product_inv _ _ _ _ erased) as [sa [sb [A [B [[shape left] right]]]]].
        rw (constructor_spine_shaped_core _ shaped) in shape. subst t.
        destruct (argument Γ A _ left (unlift_TypUniv (annotated_prod_decl typed)) eq_refl) as [positiveA].
        destruct (child _ B _ right (inversion_Prod_codom typed) shaped accepted) as [positiveB].
        apply sq. now apply pos_ass.
      * cbn [direct_positive_post]. intros; discriminate.
    + cbn [orec_ind_step]. split; [exact I|]. intros answer child.
      cbn [direct_positive_post] in *. intros Γ t T erased typed shaped accepted.
      destruct (direct_positive_let_inv _ _ _ _ _ (constructor_spine_shaped_root _ shaped) erased) as [s [b [A [body [B [[[shape values] types] bodies]]]]]]. subst t.
      assert (substituted : trans (subst0 [b] body) = Ast.subst0 [raw1] raw3).
      { rw trans_subst. cbn [map]. now rw values bodies. }
      destruct (child Γ _ T substituted
        (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ (pos_zeta Σ Γ na s b A body B) _ typed).1
        (constructor_spine_shaped_subst [b] 0 body shaped) accepted) as [positive].
      apply sq. now apply pos_let.
Qed.

Theorem direct_positive_argument_sound Γ t T (typed : typing Σ Γ t T) :
  graph worker (positive_argument_request (trans t)) true -> ∥ positive_cstr_arg Σ kn md Γ t ∥.
Proof.
  intro execution.
  exact (funind_graph worker _ _ _ _ direct_positive_worker_sound I execution Γ t T eq_refl typed eq_refl).
Qed.

Theorem direct_positive_constructor_sound i Γ t T (typed : typing Σ Γ t T)
  (shaped : constructor_spine_shaped t) :
  graph worker (positive_constructor_request i (trans t)) true -> ∥ positive_cstr Σ kn md i Γ t ∥.
Proof.
  intro execution.
  exact (funind_graph worker _ _ _ _ direct_positive_worker_sound I execution Γ t T eq_refl typed shaped eq_refl).
Qed.
End Correctness.

(** * TemplateDirectPositivityCompleteness *)
Set Default Goal Selector "1".
(** Every typed kernel-positive type is accepted by the raw checker. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction PCUICTelescopeWf PCUICAnnotatedSpine.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalInjectivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel PCUICNestedPositivitySpec PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionSimulation.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations} (view : template_environment_view Σ declarations)
  (kn : kername) (md : mutual_inductive_body).
Let worker := direct_positivity_body declarations kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)).

Lemma direct_positive_free_arguments Γ args (free : All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args) :
  forallb (template_no_ind_occ kn) (map trans args) = true.
Proof.
  induction free as [|a args [free] rest ih]; cbn; [reflexivity|]. rw no_ind_occ_trans ih Bool.andb_true_r.
  move/andP: free => [_ free]. exact free.
Qed.

Lemma direct_positive_occurrence_complete Γ ind args id
  (count : #|args| = ind_realargs id) (free : All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args)
  (declared : mdecl_at_i kn md id ind) :
  direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies))
    (trans (tInd ind (abstract_ind_instance md) args)) = true.
Proof.
  cbn [trans]. unfold direct_positive_occurrence.
  rw (AstUtils.decompose_app_mkApps (Ast.tInd ind (abstract_ind_instance md)) _ eq_refl).
  destruct declared as [name found]. cbn [inductive_mind].
  rw name !eqb_refl nth_error_map found. cbn [option_map].
  rw length_map count Nat.eqb_refl. cbn. exact (direct_positive_free_arguments _ _ free).
Qed.

Lemma direct_positive_conclusion_complete i Γ args (free : All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args) :
  direct_positive_conclusion kn (abstract_ind_instance md) i
    (trans (tInd (mkInd kn i) (abstract_ind_instance md) args)) = true.
Proof.
  cbn [trans]. unfold direct_positive_conclusion.
  rw (AstUtils.decompose_app_mkApps (Ast.tInd (mkInd kn i) (abstract_ind_instance md)) _ eq_refl).
  rw !eqb_refl. cbn. exact (direct_positive_free_arguments _ _ free).
Qed.

Lemma direct_positive_step_complete Γ t result (step : positivity_step Σ Γ t result) T
  (typed : typing Σ Γ t T)
  (accepted : graph worker (positive_argument_request (trans result)) true) :
  graph worker (positive_argument_request (trans t)) true.
Proof.
  pose proof (direct_positivity_step_trans wfΣ hInj hNorm view _ _ _ step _ typed) as simulated.
  revert simulated. destruct (positivity_drop step); intro simulated; [now rw -simulated|].
  unfold graph, worker. cbn [direct_positivity_body].
  destruct (template_no_ind_occ kn (trans t)); [constructor|].
  assert (fallback : orec_returns worker
    (if direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) (trans t)
     then o_ret true else match direct_positivity_reduct declarations (trans t) with
     | Some next => o_rec (positive_argument_request next) o_ret | None => o_ret false end) true).
  { destruct (direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) (trans t)); [constructor|].
    rw simulated.
    eapply returns_call; [exact accepted|constructor]. }
  destruct (trans t) eqn:erased; try (apply orec_returns_graph; exact fallback).
  destruct (template_trans_product_inv _ _ _ _ erased) as [sa [sb [A [B [[shape left] right]]]]].
  exfalso. destruct t; cbn [source_surface_core] in shape; try discriminate shape;
    try exact (step_shape _ _ _ _ step).
  pose proof (typed_root_core wfΣ hInj hNorm typed I
    ltac:(cbn [source_surface_core]; now rw shape)) as core.
  cbn [source_surface_core] in core. rw shape in core. discriminate core.
Qed.

Lemma direct_positive_reduction_complete Γ t result (red : positivity_reduction Σ Γ t result) :
  forall T, typing Σ Γ t T -> graph worker (positive_argument_request (trans result)) true ->
  graph worker (positive_argument_request (trans t)) true.
Proof.
  induction red as [t|t u v reduction red ih]; intros T typed accepted; [exact accepted|].
  eapply direct_positive_step_complete; [exact reduction|exact typed|].
  exact (ih _ (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ reduction _ typed).1 accepted).
Qed.

Theorem direct_positive_argument_complete Γ t (positive : positive_cstr_arg Σ kn md Γ t) :
  forall T, typing Σ Γ t T -> graph worker (positive_argument_request (trans t)) true.
Proof.
  induction positive as
    [Γ ty free|Γ l ind idecl count free declared|Γ na s b ty ty' T positive ih|
     Γ na sa sb ty ty' free positive ih|Γ ty ty' reduction positive ih|Γ s s' ty positive ih];
    intros result_type typed.
  - unfold graph, worker. cbn [direct_positivity_body].
    move/andP: free => [_ absent]. rw no_ind_occ_trans absent. constructor.
  - unfold graph, worker. cbn [direct_positivity_body].
    destruct (template_no_ind_occ kn (trans (tInd ind (abstract_ind_instance md) l))); [constructor|].
    pose proof (direct_positive_occurrence_complete Γ ind l idecl count free declared) as occurs.
    cbn [trans] in occurs |- *. destruct l; cbn in occurs |- *;
      rw occurs; constructor.
  - pose proof (ih _ (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _
      (pos_zeta Σ Γ na s b ty ty' T) _ typed).1) as accepted.
    unfold graph, worker. cbn [direct_positivity_body].
    destruct (template_no_ind_occ kn (trans (tLetIn na s b ty ty' T))); [constructor|].
    cbn [trans]. unfold TemplateSyntaxSharing.shared_subst1, TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. rw -(trans_subst ty' [b] 0).
    apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
  - pose proof (ih _ (inversion_Prod_codom typed)) as accepted.
    unfold graph, worker. cbn [direct_positivity_body trans template_no_ind_occ].
    move/andP: free => [_ absent]. rw no_ind_occ_trans absent.
    destruct (template_no_ind_occ kn (trans ty')); [constructor|].
    apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
  - eapply direct_positive_reduction_complete; [exact reduction|exact typed|].
    exact (ih _ (positivity_reduction_typing wfΣ hInj hHeads hNorm _ _ _ reduction _ typed)).
  - cbn [trans]. exact (ih _ (PCUICConversionBoundary.inversion_tUp typed).1).
Qed.

Theorem direct_positive_constructor_complete i Γ t (positive : positive_cstr Σ kn md i Γ t) :
  forall T, typing Σ Γ t T -> graph worker (positive_constructor_request i (trans t)) true.
Proof.
  induction positive as [Γ l free|Γ na s b ty ty' T positive ih|Γ na sa sb ty ty' argument positive ih]; intros result_type typed.
  - unfold graph, worker. cbn [direct_positivity_body].
    pose proof (direct_positive_conclusion_complete i Γ l free) as conclusion.
    cbn [trans] in conclusion |- *. destruct l; cbn in conclusion |- *; rw conclusion; constructor.
  - pose proof (ih _ (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _
      (pos_zeta Σ Γ na s b ty ty' T) _ typed).1) as accepted.
    unfold graph, worker. cbn [direct_positivity_body trans]. unfold TemplateSyntaxSharing.shared_subst1, TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. rw -(trans_subst ty' [b] 0).
    apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
  - pose proof (direct_positive_argument_complete _ _ argument _ (unlift_TypUniv (annotated_prod_decl typed))) as domain.
    pose proof (ih _ (inversion_Prod_codom typed)) as codomain.
    unfold graph, worker. cbn [direct_positivity_body trans].
    apply orec_returns_graph. eapply returns_call; [exact domain|].
    eapply returns_call; [exact codomain|constructor].
Qed.
End Completeness.

(** * TemplateDirectPositivityAPI *)
Set Default Goal Selector "1".
(** Total positivity checking, with source witnesses confined to proofs. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICPositivityReduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionEnvironmentModel PCUICNestedPositivitySpec PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICWeakeningEnvTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section TypedAPI.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations} (view : template_environment_view Σ declarations)
  (kn : kername) (md : mutual_inductive_body).

Theorem check_template_direct_positive_argument_spec Γ t T
  (typed : typing Σ Γ t T) certificate :
  check_template_direct_positivity declarations kn (abstract_ind_instance md)
    (map ind_realargs md.(ind_bodies)) None (trans t) certificate = true <->
  ∥ positive_cstr_arg Σ kn md Γ t ∥.
Proof.
  pose proof (execution := check_template_direct_positivity_graph declarations kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) None (trans t) certificate).
  split.
  - intro accepted. rw accepted in execution.
    exact (direct_positive_argument_sound wfΣ hInj hHeads hNorm view kn md _ _ _ typed execution).
  - intros [positive].
    exact (graph_functional _ _ _ _ execution
      (direct_positive_argument_complete wfΣ hInj hHeads hNorm view kn md _ _ positive _ typed)).
Qed.

Theorem check_template_direct_positive_constructor_spec i Γ t T
  (typed : typing Σ Γ t T) (shaped : constructor_spine_shaped t) certificate :
  check_template_direct_positivity declarations kn (abstract_ind_instance md)
    (map ind_realargs md.(ind_bodies)) (Some i) (trans t) certificate = true <->
  ∥ positive_cstr Σ kn md i Γ t ∥.
Proof.
  pose proof (execution := check_template_direct_positivity_graph declarations kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) (Some i) (trans t) certificate).
  split.
  - intro accepted. rw accepted in execution.
    exact (direct_positive_constructor_sound wfΣ hInj hHeads hNorm view kn md _ _ _ _ typed shaped execution).
  - intros [positive].
    exact (graph_functional _ _ _ _ execution
      (direct_positive_constructor_complete wfΣ hInj hHeads hNorm view kn md _ _ _ positive _ typed)).
Qed.

(** In a staged block, typing is retained in the arities environment; the
    resulting positivity judgment uses the completed declaration prefix. *)
Corollary check_template_direct_positive_constructor_prefix (prefix : global_env_ext)
  (reflects : positivity_environment_prefix prefix Σ) i Γ t T
  (typed : typing Σ Γ t T) (shaped : constructor_spine_shaped t) certificate :
  check_template_direct_positivity declarations kn (abstract_ind_instance md)
    (map ind_realargs md.(ind_bodies)) (Some i) (trans t) certificate = true ->
  ∥ positive_cstr prefix kn md i Γ t ∥.
Proof.
  intro accepted.
  destruct (proj1 (check_template_direct_positive_constructor_spec _ _ _ _ typed shaped certificate) accepted) as [positive].
  apply sq. exact (positive_constructor_prefix wfΣ reflects hInj hHeads hNorm _ _ _ _ _ positive _ typed).
Qed.
End TypedAPI.
