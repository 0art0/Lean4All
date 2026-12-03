(* Distributed under the terms of the MIT license. *)
(** A Nat literal arithmetic shortcut for the locally nameless kernel
    conversion.  At a comparison request whose sides look like a literal
    and an arithmetic computation, the shortcut validates the request with
    the reference arithmetic checks and evaluates both sides with the native
    weak head evaluator.  It answers [Some true] when both results coincide
    syntactically; otherwise the request goes to the unchanged kernel step. *)
From Stdlib Require Import List Bool PeanoNat Lia.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils PartialFixpoint CertifiedShortcut.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICPrimitiveFree PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICNatLiteralInversion PCUICNatLiteralInjectivity PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality
 TemplateNatBooleanType TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionOrigins TemplateConversionSplitNeutrals TemplateConversionSplitTotality
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateNatBooleanFrameValidation TemplateNatArithmeticValidation TemplateNatArithmeticBackend
 TemplateNatCheckedNumeral TemplateNatArithmeticEvaluator TemplateCertifiedStrategy TemplateNatOracleRegistry
 TemplateNatLocalBooleanHeadProposal.
From MetaRocq.PCUIC Require Import PCUICNatBoolean PCUICNatBooleanInjectivity.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfStatement OracleWhnfEvaluator OracleNatSpine OracleNatRule.
From MetaRocq.Common Require Import Kernames Reflect.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICAnnotatedTypingBoundary.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversionSoundness UntypedConversionStepSoundness.
From MetaRocq.SafeChecker Require Import TemplateLNKernelReadback TemplateLNKernelSubstitution
  TemplateLNKernelConversion TemplateNatContextStage TemplateNatStagedContext TemplateNatOracleProposal
  TemplateLNSameHeadShortcut.
From Partial Require Import Partial Util PFix.

Module TemplateLNNatShortcut.
(* No alias of the conversion module: extraction would extract it whole. *)
Import TemplateLNKernelConversion.TemplateLNKernelConversion.
Module K := TemplateLNKernelReadback.

(** The natural number type nominated by the literal side of a triggered
    comparison, with [true] when that side is a Boolean constructor. *)
Definition shortcut_family (t : Ast.term) : option (bool * inductive) :=
  match t with
  | Ast.tNat ind _ => Some (false, ind)
  | Ast.tConstruct ind _ _ =>
      if String.eqb ind.(inductive_mind).2 "[""Bool""]@0" then Some (true, oracle_natural ind)
      else Some (false, oracle_natural ind)
  | Ast.tApp (Ast.tConstruct ind _ _) _ => Some (false, oracle_natural ind)
  | Ast.tApp (Ast.tConst kn _) [_; Ast.tNat ind _; _] => Some (false, ind)
  | Ast.tApp (Ast.tConst kn _) [_; _] => Some (false, oracle_natural (mkInd kn 0))
  | _ => None
  end.

(** A heterogeneous arithmetic operation whose three carriers are the
    natural numbers, such as [HPow.hPow Nat Nat Nat inst a b].  The
    reference compares such applications before unfolding them; here the
    comparison is nominated at the carrier family. Names are matched up to
    their exported "@" suffix. *)
Definition shortcut_carrier_name (name : string) : bool :=
  existsb (fun head => String.prefix head name)
   ["[""HAdd"",""hAdd""]@"; "[""HMul"",""hMul""]@"; "[""HPow"",""hPow""]@";
    "[""HSub"",""hSub""]@"; "[""HDiv"",""hDiv""]@"; "[""HMod"",""hMod""]@"].

Definition shortcut_carrier (t : Ast.term) : option inductive :=
  match t with
  | Ast.tApp (Ast.tConst kn _) [Ast.tInd ind []; Ast.tInd _ []; Ast.tInd _ []; _; _; _] =>
      if shortcut_carrier_name kn.2 && String.eqb ind.(inductive_mind).2 "[""Nat""]@0"
      then Some ind else None
  | _ => None
  end.

(** Two applications of the same constant to as many arguments.  The
    comparison is nominated at the Boolean family: the reference validation
    then accepts it only for Boolean computations, such as the decision
    procedures of reflective proofs. *)
Fixpoint shortcut_codomain (arity : nat) (type : Ast.term) : option Ast.term :=
  match arity, type with
  | 0, _ => Some type
  | S arity, Ast.tProd _ _ body => shortcut_codomain arity body
  | _, _ => None
  end.

Definition shortcut_boolean_head declarations (kn : kername) (arity : nat) : bool :=
  match template_lookup declarations kn with
  | Some (Ast.Env.ConstantDecl body) =>
      match shortcut_codomain arity body.(Ast.Env.cst_type) with
      | Some (Ast.tInd ind []) => String.eqb ind.(inductive_mind).2 "[""Bool""]@0"
      | _ => false
      end
  | _ => false
  end.

Definition shortcut_same_head declarations (lhs rhs : Ast.term) : option (bool * inductive) :=
  match lhs, rhs with
  | Ast.tApp (Ast.tConst kn _) xs, Ast.tApp (Ast.tConst kn' _) ys =>
      if eqb kn kn' && Nat.eqb (length xs) (length ys) && shortcut_boolean_head declarations kn (length xs)
      then Some (true, oracle_natural (mkInd kn 0))
      else None
  | _, _ => None
  end.

(** A closed call of an arithmetic operation of the oracle, such as
    [Nat.beq fixedVar fixedVar], buried under the head of a natural-number
    computation (for instance the scrutinee of a [Bool.rec] into [Nat]).
    The kernel would compute it in unary; the comparison is nominated at
    the natural-number family, the reference validation then accepts it
    only for natural-number computations. *)
Definition shortcut_operation_name (name : string) : bool :=
  oracle_operation_name name ||
  existsb (String.eqb name) ["[""Nat"",""beq""]@0"; "[""Nat"",""ble""]@0"].

Fixpoint shortcut_buried (depth : nat) (t : Ast.term) : option kername :=
  match depth with
  | 0 => None
  | S depth =>
    match t with
    | Ast.tApp (Ast.tConst kn _) [a; b] =>
        if shortcut_operation_name kn.2 && Ast.closedn 0 t then Some kn
        else match shortcut_buried depth a with
             | Some kn => Some kn
             | None => shortcut_buried depth b end
    | Ast.tApp f args =>
        match shortcut_buried depth f with
        | Some kn => Some kn
        | None => fold_right (fun a found => match found with
                    | Some kn => Some kn
                    | None => shortcut_buried depth a end) None args end
    | Ast.tProj _ c => shortcut_buried depth c
    | Ast.tCase _ _ c _ => shortcut_buried depth c
    | _ => None
    end
  end.

Definition shortcut_buried_depth := 6.

Definition shortcut_buried_operation (lhs rhs : Ast.term) : option (bool * inductive) :=
  match shortcut_buried shortcut_buried_depth lhs with
  | Some kn => Some (false, oracle_natural (mkInd kn 0))
  | None =>
    match shortcut_buried shortcut_buried_depth rhs with
    | Some kn => Some (false, oracle_natural (mkInd kn 0))
    | None => None end end.

Definition shortcut_nominate declarations (lhs rhs : Ast.term) : option (bool * inductive) :=
  if oracle_trigger lhs rhs then
    if oracle_literal_shape lhs then shortcut_family lhs else shortcut_family rhs
  else
    match shortcut_carrier lhs, shortcut_carrier rhs with
    | Some ind, _ => if oracle_work_shape rhs then Some (false, ind) else None
    | None, Some ind => if oracle_work_shape lhs then Some (false, ind) else None
    | None, None =>
        match shortcut_same_head declarations lhs rhs with
        | Some nominated => Some nominated
        | None => if oracle_work_shape lhs && oracle_work_shape rhs
                  then shortcut_buried_operation lhs rhs else None
        end
    end.

Definition shortcut_plan declarations (locals : K.context) (lhs rhs : K.term) : option (bool * inductive) :=
  match shortcut_nominate declarations (K.syntax lhs) (K.syntax rhs) with
  | Some nominated =>
    match TemplateLNKernelSubstitution.term_relevance declarations locals lhs, TemplateLNKernelSubstitution.term_relevance declarations locals rhs with
    | Some Relevant, Some Relevant => Some nominated
    | _, _ => None
    end
  | None => None
  end.

(** Fixpoints are not accepted by the validation of the operands. *)
Definition shortcut_guard (_ : bool) (_ : Ast.Env.context) (_ : TemplateBasicAst.mfixpoint Ast.term) : bool :=
  false.

Definition shortcut_validate declarations universes valid_sort valid_instance context :=
  @arithmetic_stage_validate arithmetic_stage_context declarations universes valid_sort valid_instance context.

(** Whether two raw terms evaluate to the same form. *)
Definition same_evaluation (eval : Ast.Env.context -> Ast.term -> option Ast.term)
    context lhs rhs : bool :=
  match eval context lhs, eval context rhs with
  | Some w, Some w' => eqb_template_term w w'
  | _, _ => false
  end.

Lemma same_evaluation_true eval context lhs rhs :
  same_evaluation eval context lhs rhs = true ->
  exists w, eval context lhs = Some w /\ eval context rhs = Some w.
Proof.
  unfold same_evaluation.
  destruct (eval context lhs) as [w|]; [|discriminate].
  destruct (eval context rhs) as [w'|]; [|discriminate].
  destruct (eqb_template_term_spec w w') as [<-|]; [|discriminate].
  intros _. exists w. split; reflexivity.
Qed.

(** The depth of the comparison of the arguments of two applications of the
    same head: each level is one constructor or one application. *)
Definition shortcut_same_head_depth : nat := 64.

(** The depth of the evaluation of open arguments, which keeps recursive
    definitions and the oracle's operations folded. *)
Definition shortcut_peek_depth : nat := 32.

Definition shortcut_answer_at fuel declarations universes ind flags context lhs rhs : bool :=
  oracle_rule_scope ind flags (fun _ =>
    same_evaluation (oracle_eval declarations universes ind flags fuel) context lhs rhs ||
    TemplateLNSameHeadShortcut.same_head_compare declarations universes
      (oracle_eval declarations universes ind flags fuel)
      (TemplateLNSameHeadShortcut.lazy_eval declarations universes (oracle_keep ind flags) shortcut_peek_depth)
      shortcut_same_head_depth context lhs rhs).


Definition shortcut_roundtrip (locals : K.context) (lhs rhs : K.term) : bool :=
  let size := length locals in
  TemplateLNKernelConversion.TemplateLNKernelConversion.same_encoded_context (K.read_context (K.close_context locals)) locals &&
  eqb_template_term (K.syntax (K.read size (K.close size lhs))) (K.syntax lhs) &&
  eqb_template_term (K.syntax (K.read size (K.close size rhs))) (K.syntax rhs).

(** The partial part: the round trip of the request through the de Bruijn
    syntax, the reference validations of the context and of both sides, the
    registration of the operations, and the evaluation of both sides.  The
    validations run only once the evaluations agree: they are what the
    agreement with the kernel needs, and checking a side the evaluator does
    not settle can itself be slow. *)
Definition shortcut_check_with
    (answer : inductive -> oracle_flags -> Ast.Env.context -> Ast.term -> Ast.term -> bool)
    declarations universes valid_sort valid_instance
    (boolean : bool) (ind : inductive) (locals : K.context) (lhs rhs : K.term)
    : partial (option bool) :=
  let size := length locals in
  let context := K.close_context locals in
  let left := K.close size lhs in
  let right := K.close size rhs in
  if shortcut_roundtrip locals lhs rhs then
  let family := if boolean then oracle_boolean ind else ind in
  match template_nat_literal_type declarations ind,
        template_boolean_literal_type declarations (oracle_boolean ind) with
  | Some _, Some _ =>
    p_bind (oracle_registration_share declarations universes ind (oracle_boolean ind)
      (oracle_registration declarations universes valid_sort valid_instance
       ind (oracle_boolean ind))) (fun flags =>
    if answer ind flags context left right then
    direct_bind (shortcut_validate declarations universes valid_sort valid_instance context) (fun _ =>
    direct_bind (arithmetic_guarded_term_check declarations universes valid_sort valid_instance
       shortcut_guard family context left) (fun _ =>
    direct_bind (arithmetic_guarded_term_check declarations universes valid_sort valid_instance
       shortcut_guard family context right) (fun _ =>
    p_ret (Some true))))
    else p_ret (Some false))
  | _, _ => p_ret None
  end
  else p_ret None.

(** The check with the evaluation of the arithmetic oracle as its answer. *)
Definition shortcut_check fuel declarations universes valid_sort valid_instance :=
  shortcut_check_with (shortcut_answer_at fuel declarations universes) declarations universes
    valid_sort valid_instance.

Definition shortcut_step fuel declarations universes unfolds valid_sort valid_instance
    (q : kernel_request) : orec kernel_request kernel_response (kernel_response q) :=
  match q as q' return orec kernel_request kernel_response (kernel_response q') with
  | comparison_request (compare locals lhs rhs) =>
      match shortcut_plan declarations locals lhs rhs with
      | Some (boolean, ind) =>
          orec_bind (o_lift (shortcut_check fuel declarations universes valid_sort valid_instance
            boolean ind locals lhs rhs)) (fun fired =>
          match fired with
          | Some true => o_ret (Some true)
          | _ => kernel_step declarations universes unfolds
              (comparison_request (compare locals lhs rhs))
          end)
      | None => kernel_step declarations universes unfolds
          (comparison_request (compare locals lhs rhs))
      end
  | q' => kernel_step declarations universes unfolds q'
  end.

Section ShortCache.
Context (step : forall q : kernel_request, orec kernel_request kernel_response (kernel_response q)).

Definition short_cached_kernel_step (q : cached_request) :
    orec cached_request cached_response (cached_response q) :=
  match q as state return orec cached_request cached_response (cached_response state) with
  | (request, entries) =>
      match request as req return orec cached_request cached_response (kernel_response req * exposure_cache) with
      | exposure_request locals Relevant subject =>
          match find_exposure locals subject entries with
          | Some residual => o_ret (residual, entries)
          | None => TemplateLNKernelConversion.TemplateLNKernelConversion.thread_exposure_cache (step (exposure_request locals Relevant subject)) entries
              (fun residual updated => (residual, remember_exposure locals subject residual updated))
          end
      | req => TemplateLNKernelConversion.TemplateLNKernelConversion.thread_exposure_cache (step req) entries pair
      end
  end.

Definition short_exposure_cache_valid (entries : exposure_cache) : Prop :=
  Forall (fun entry => graph step (exposure_request entry.(cached_locals) Relevant entry.(cached_subject))
    entry.(cached_residual)) entries.

Local Lemma short_find_exposure_sound locals subject entries residual :
  short_exposure_cache_valid entries ->
  find_exposure locals subject entries = Some residual ->
  graph step (exposure_request locals Relevant subject) residual.
Proof.
  intros valid. induction valid as [|[ctx input answer] entries known valid IH]; cbn; [discriminate|].
  destruct (eqb_template_term (K.syntax subject) (K.syntax input) &&
    TemplateLNKernelConversion.TemplateLNKernelConversion.same_encoded_context locals ctx) eqn:matches; [|exact IH].
  intros [= <-]. apply andb_true_iff in matches as [term_equal context_equal].
  apply (ReflectEq.elimP (eqb_template_term_spec _ _)) in term_equal.
  apply TemplateLNKernelConversion.TemplateLNKernelConversion.same_encoded_context_sound in context_equal. subst ctx.
  destruct subject, input. cbn in term_equal. now subst.
Qed.

Local Lemma short_remember_exposure_valid locals subject residual entries :
  graph step (exposure_request locals Relevant subject) residual ->
  short_exposure_cache_valid entries ->
  short_exposure_cache_valid (remember_exposure locals subject residual entries).
Proof.
  intros known valid. constructor; [exact known|].
  unfold short_exposure_cache_valid in *. generalize 7.
  induction valid; destruct n; cbn; auto.
Qed.

Local Definition short_cache_reply_sound (q : cached_request) (answer : cached_response q) : Prop :=
  short_exposure_cache_valid (snd q) -> graph step (fst q) (fst answer) /\ short_exposure_cache_valid (snd answer).

Inductive short_cached_returns {T} : orec cached_request cached_response T -> T -> Prop :=
| short_cached_return result : short_cached_returns (o_ret result) result
| short_cached_guard (P : hProp) next result (witness : P) :
    short_cached_returns (next witness) result -> short_cached_returns (o_grd P next) result
| short_cached_call q next answer result :
    short_cache_reply_sound q answer ->
    short_cached_returns (next answer) result -> short_cached_returns (o_rec q next) result.

Derive Signature for short_cached_returns.

Local Lemma short_thread_exposure_cache_sound {A B} (tree : orec kernel_request kernel_response A)
    entries (finish : A -> exposure_cache -> B) result :
  short_exposure_cache_valid entries ->
  short_cached_returns (TemplateLNKernelConversion.TemplateLNKernelConversion.thread_exposure_cache tree entries finish) result ->
  exists answer updated, orec_returns step tree answer /\ short_exposure_cache_valid updated /\
    result = finish answer updated.
Proof.
  revert entries result.
  induction tree as [answer|P next IH|q next IH]; intros entries result valid execution;
    cbn [TemplateLNKernelConversion.TemplateLNKernelConversion.thread_exposure_cache] in execution; depelim execution.
  - exists answer, entries. repeat split; constructor || assumption.
  - destruct (IH witness entries _ valid execution) as (answer & updated & observed & ready & ->).
    exists answer, updated. repeat split; auto. econstructor; exact observed.
  - destruct answer as [value updated]. cbn in H, execution.
    destruct (H valid) as [observed ready].
    destruct (IH value updated _ ready execution) as (answer & final & rest & final_valid & ->).
    exists answer, final. repeat split; auto. econstructor; eassumption.
Qed.

Local Lemma short_cached_kernel_step_sound q answer :
  short_cached_returns (short_cached_kernel_step q) answer -> short_cache_reply_sound q answer.
Proof.
  destruct q as [q entries], q as [compare|ctx lhs rhs|locals rel subject].
  1,2: (
    intros execution valid;
    apply (short_thread_exposure_cache_sound _ _ _ _ valid) in execution
      as (result & updated & observed & ready & ->);
    split; [now apply orec_returns_graph|exact ready]).
  - destruct rel.
    + cbn [short_cached_kernel_step].
      destruct (find_exposure locals subject entries) as [cached|] eqn:found.
      * intros execution valid. depelim execution.
        split; [eapply short_find_exposure_sound; eassumption|exact valid].
      * intros execution valid.
        apply (short_thread_exposure_cache_sound _ _ _ _ valid) in execution
          as (result & updated & observed & ready & ->).
        assert (head : graph step (exposure_request locals Relevant subject) result)
          by now apply orec_returns_graph.
        split; [exact head|now apply short_remember_exposure_valid].
    + intros execution valid.
      apply (short_thread_exposure_cache_sound _ _ _ _ valid) in execution
        as (result & updated & observed & ready & ->).
      split; [now apply orec_returns_graph|exact ready].
Qed.

Local Lemma short_cached_graph_returns q tree answer :
  @orec_graph cached_request cached_response short_cached_kernel_step q tree answer ->
  short_cached_returns tree answer.
Proof.
  intros execution. induction execution.
  - constructor.
  - eapply short_cached_guard; eassumption.
  - econstructor; [eapply short_cached_kernel_step_sound|]; eassumption.
Qed.

Theorem short_cached_kernel_sound q entries answer updated :
  short_exposure_cache_valid entries ->
  graph short_cached_kernel_step (q, entries) (answer, updated) ->
  graph step q answer /\ short_exposure_cache_valid updated.
Proof.
  intros valid execution.
  exact (short_cached_kernel_step_sound _ _ (short_cached_graph_returns _ _ _ execution) valid).
Qed.

Local Lemma short_cached_kernel_step_complete q result :
  (forall B entries (finish : kernel_response q -> exposure_cache -> B),
    short_exposure_cache_valid entries ->
    exists updated, short_exposure_cache_valid updated /\
      orec_returns short_cached_kernel_step
        (TemplateLNKernelConversion.TemplateLNKernelConversion.thread_exposure_cache (step q) entries finish) (finish result updated)) ->
  forall entries, short_exposure_cache_valid entries -> graph step q result ->
  exists updated, short_exposure_cache_valid updated /\
    graph short_cached_kernel_step (q, entries) (result, updated).
Proof.
  intros execute entries valid observed.
  unfold graph.
  destruct q as [compare|ctx lhs rhs|locals rel subject].
  1,2: (
    destruct (execute _ entries pair valid) as [updated [ready run]];
    exists updated; split; [exact ready|now apply orec_returns_graph]).
  - destruct rel.
    + cbn [short_cached_kernel_step].
      destruct (find_exposure locals subject entries) as [cached|] eqn:found.
      * pose proof (hit := short_find_exposure_sound locals subject entries cached valid found).
        pose proof (same := graph_functional step (exposure_request locals Relevant subject)
          cached result hit observed).
        change (cached = result) in same. subst cached.
        exists entries. split; [exact valid|constructor].
      * destruct (execute _ entries
          (fun head cache => (head, remember_exposure locals subject head cache)) valid)
          as [updated [ready run]].
        exists (remember_exposure locals subject result updated). split.
        -- now apply short_remember_exposure_valid.
        -- now apply orec_returns_graph.
    + destruct (execute _ entries pair valid) as [updated [ready run]].
      exists updated. split; [exact ready|now apply orec_returns_graph].
Qed.

Local Lemma short_thread_exposure_cache_complete q
    (tree : orec kernel_request kernel_response (kernel_response q)) result :
  @orec_graph kernel_request kernel_response step q tree result ->
  forall B entries (finish : kernel_response q -> exposure_cache -> B),
    short_exposure_cache_valid entries ->
    exists updated, short_exposure_cache_valid updated /\
      orec_returns short_cached_kernel_step (TemplateLNKernelConversion.TemplateLNKernelConversion.thread_exposure_cache tree entries finish) (finish result updated).
Proof.
  intros execution. induction execution; intros B entries finish valid.
  - exists entries. split; [exact valid|constructor].
  - destruct (IHexecution B entries finish valid) as [updated [ready run]].
    exists updated. split; [exact ready|]. econstructor. exact run.
  - edestruct (short_cached_kernel_step_complete _ _ IHexecution1 entries valid) as [next [ready called]];
      [eassumption|].
    destruct (IHexecution2 B next finish ready) as [updated [final run]].
    exists updated. split; [exact final|].
    exact (@returns_call cached_request cached_response short_cached_kernel_step B (x, entries)
      _ (v, next) (finish w updated) called run).
Qed.

Theorem short_cached_kernel_complete q entries result :
  short_exposure_cache_valid entries ->
  graph step q result ->
  exists updated, short_exposure_cache_valid updated /\ graph short_cached_kernel_step (q, entries) (result, updated).
Proof.
  intros valid observed. eapply short_cached_kernel_step_complete; [|exact valid|exact observed].
  exact (short_thread_exposure_cache_complete q _ _ observed).
Qed.

Definition short_run_cached_request (q : kernel_request) : partial (kernel_response q) :=
  p_bind (computational_pfix short_cached_kernel_step (q, []))
    (fun answer => p_ret (fst answer)).

Theorem short_run_cached_request_spec q result :
  short_run_cached_request q ↦ result <-> computational_pfix step q ↦ result.
Proof.
  unfold short_run_cached_request. split.
  - intros observed.
    destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[answer updated] [cached computed]].
    apply arithmetic_validation_return_inv in computed. cbn in computed. subst answer.
    apply (proj1 (computational_pfix_graph_iff step q result)).
    apply (proj2 (computational_pfix_graph_iff short_cached_kernel_step (q, []) (result, updated))) in cached.
    exact (proj1 (short_cached_kernel_sound q [] result updated (Forall_nil _) cached)).
  - intros observed. apply (proj2 (computational_pfix_graph_iff step q result)) in observed.
    destruct (short_cached_kernel_complete q [] result (Forall_nil _) observed) as [updated [_ cached]].
    eapply hasdef_bind.
    + exact (proj1 (computational_pfix_graph_iff short_cached_kernel_step (q, []) (result, updated)) cached).
    + apply hasdef_ret.
Qed.
End ShortCache.

Definition run_short_request fuel declarations universes unfolds valid_sort valid_instance :=
  short_run_cached_request (shortcut_step fuel declarations universes unfolds valid_sort valid_instance).

Definition run_short fuel declarations universes unfolds valid_sort valid_instance locals lhs rhs :=
  run_short_request fuel declarations universes unfolds valid_sort valid_instance
    (comparison_request (compare locals lhs rhs)).

(** The cumulativity runner with the shortcut in its comparisons; the
    exposures stay those of the cached kernel. *)
Definition run_short_cumul fuel declarations universes unfolds valid_sort valid_instance locals lhs rhs
    : partial (option bool) :=
  computational_pfix
    (cumul_step_with universes (expose_cached declarations universes unfolds)
      (run_short fuel declarations universes unfolds valid_sort valid_instance))
    (cumul locals lhs rhs).

(** The same runner on the sorted comparison path of the kernel: the
    cumulativity comparisons are sorted requests, whose product children
    stay sorted.  The shortcut fires on the comparison requests below them. *)
Definition run_short_sorted fuel declarations universes unfolds valid_sort valid_instance locals lhs rhs :=
  run_short_request fuel declarations universes unfolds valid_sort valid_instance
    (sorted_comparison_request locals lhs rhs).

Definition run_short_sorted_cumul fuel declarations universes unfolds valid_sort valid_instance locals lhs rhs
    : partial (option bool) :=
  computational_pfix
    (cumul_step_with universes (expose_cached declarations universes unfolds)
      (run_short_sorted fuel declarations universes unfolds valid_sort valid_instance))
    (cumul locals lhs rhs).

Section ShortSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations)
  (unfolds : kername -> bool) (fuel : nat)
  (valid_sort : Sort.t -> bool) (valid_instance : _ -> _ -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (instances : forall uctx u, valid_instance uctx u = true <->
    consistent_instance_ext Σ uctx u).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation step := (shortcut_step fuel declarations universes unfolds valid_sort valid_instance).

Local Lemma short_returns_guard {T} (P : hProp) next (result : T) :
  kernel_returns (Σ := Σ) (o_grd P next) result -> exists witness, kernel_returns (Σ := Σ) (next witness) result.
Proof. intros execution. depelim execution. eauto. Qed.

Local Lemma short_returns_ret {T} (value result : T) :
  kernel_returns (Σ := Σ) (o_ret value) result -> value = result.
Proof. intros execution. now depelim execution. Qed.

(** Two relevant sides evaluated to the same weak head form are joined. *)
Local Lemma evaluated_join (eval : Ast.Env.context -> Ast.term -> option Ast.term) Γ0 lhs0 rhs0
  (left_eval : whnf_sound (Σ := Σ) Γ0 lhs0 (eval Γ0 lhs0))
  (right_eval : whnf_sound (Σ := Σ) Γ0 rhs0 (eval Γ0 rhs0))
  Γ t1 u1 A B w (left_typed : Σ ⨾ Γ ⊢ t1 : A) (right_typed : Σ ⨾ Γ ⊢ u1 : B) comparable :
  Γ0 = trans_local Γ -> lhs0 = trans t1 -> rhs0 = trans u1 ->
  TemplateLNKernelSubstitution.term_relevance declarations (K.read_context (trans_local Γ)) (K.read (length (trans_local Γ)) (trans t1)) = Some Relevant ->
  TemplateLNKernelSubstitution.term_relevance declarations (K.read_context (trans_local Γ)) (K.read (length (trans_local Γ)) (trans u1)) = Some Relevant ->
  eval Γ0 lhs0 = Some w -> eval Γ0 rhs0 = Some w ->
  comparable_join (Σ := Σ) Γ t1 u1 A B comparable.
Proof.
  intros -> -> -> rel_left rel_right left_value right_value.
  pose proof (view_env := TemplateConversionEnvironmentModel.template_completed_environment_view wfΣ declarations translated).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) left_typed) as [sA sorted_left].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) right_typed) as [sB sorted_right].
  rewrite trans_local_length in rel_left, rel_right.
  rewrite (TemplateLNKernelSubstitution.term_relevance_typed wfΣ hInj hNorm declarations Γ t1 A sA view_env left_typed sorted_left) in rel_left.
  rewrite (TemplateLNKernelSubstitution.term_relevance_typed wfΣ hInj hNorm declarations Γ u1 B sB view_env right_typed sorted_right) in rel_right.
  assert (left_sort : Sort.is_sprop sA = false).
  { destruct sA; cbn [relevance_of_sort relevance_of_family Sort.to_family Sort.is_sprop] in *; congruence. }
  assert (right_sort : Sort.is_sprop sB = false).
  { destruct sB; cbn [relevance_of_sort relevance_of_family Sort.to_family Sort.is_sprop] in *; congruence. }
  destruct (left_eval Γ t1 A sA eq_refl eq_refl left_typed sorted_left
    left_sort w left_value) as [[t0 [left_erased left_conv]]].
  destruct (right_eval Γ u1 B sB eq_refl eq_refl right_typed sorted_right
    right_sort w right_value) as [[u0 [right_erased right_conv]]].
  pose proof (joined := shortcut_sound wfΣ hInj hHeads hNorm hComparison (trans_local Γ) w w
    (TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress.template_partial_shortcut_reflexive w)
    eq_refl Γ t0 u0 eq_refl (eq_sym left_erased) (eq_sym right_erased)).
  apply (comparable_join_conversions wfΣ hInj hNorm comparable left_typed right_typed left_conv right_conv).
  apply joined.
  - exact (conv_typing wfΣ _ _ _ _ left_conv).2.
  - exact (conv_typing wfΣ _ _ _ _ right_conv).2.
Qed.

(** A fired shortcut is sound: both sides are converted to their evaluated
    forms, which coincide. *)
(** A fired check provides a sound evaluator under which both sides of the
    closed request evaluate to the same form. *)
(** The evaluator of a registered family is sound. *)
Lemma shortcut_oracle_eval_sound ind nat_type bool_type flags depth :
  template_nat_literal_type declarations ind = Some nat_type ->
  template_boolean_literal_type declarations (oracle_boolean ind) = Some bool_type ->
  oracle_registration declarations universes valid_sort valid_instance ind (oracle_boolean ind) ↦ flags ->
  eval_sound (Σ := Σ) (oracle_eval declarations universes ind flags depth).
Proof.
  intros nat_checked bool_checked registered.
  destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations [] ind (NatLit.of_N 0) nat_type
    translated (ltac:(constructor)) nat_checked) as [[typed_native _]].
  destruct (literal_typed_metadata Σ [] (tNat ind (NatLit.of_N 0)) (tInd ind [] []) typed_native)
    as [md [[view found] member]].
  destruct ind as [key index]; cbn in member; subst index.
  destruct (template_boolean_literal_type_metadata _ _ _ translated bool_checked) as [[bmd [bfound bview]]].
  pose proof (oracle_registration_sound wfΣ hInj hHeads hNorm hComparison translated view found
    bview bfound valid_sort valid_instance sorts instances flags registered) as ops_sound.
  exact (evaluator_sound wfΣ hInj hHeads hNorm translated (oracle_keep (mkInd key 0) flags) _
      (nat_rule_sound wfΣ hInj hHeads hNorm hComparison view found bview bfound _ depth ops_sound)
      depth).
Qed.

(** The inversion of a fired check, for any answer. *)
Lemma shortcut_check_with_fires answer boolean ind locals lhs rhs :
  shortcut_check_with answer declarations universes valid_sort valid_instance boolean ind locals lhs rhs ↦ Some true ->
  exists nat_type bool_type flags,
    template_nat_literal_type declarations ind = Some nat_type /\
    template_boolean_literal_type declarations (oracle_boolean ind) = Some bool_type /\
    oracle_registration declarations universes valid_sort valid_instance ind (oracle_boolean ind) ↦ flags /\
    answer ind flags (K.close_context locals) (K.close (length locals) lhs) (K.close (length locals) rhs) = true.
Proof.
  intros observed. unfold shortcut_check_with in observed. cbv zeta in observed.
  destruct (shortcut_roundtrip _ _ _);
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
  destruct (template_nat_literal_type declarations ind) as [nat_type|] eqn:nat_checked;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
  destruct (template_boolean_literal_type declarations (oracle_boolean ind)) as [bool_type|] eqn:bool_checked;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
  apply arithmetic_validation_bind_inv in observed.
  destruct observed as [flags [registered observed]].
  unfold oracle_registration_share in registered.
  destruct (answer _ _ _ _ _) eqn:answered;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
  clear observed.
  exists nat_type, bool_type, flags.
  split; [first [exact nat_checked|reflexivity]|]. split; [first [exact bool_checked|reflexivity]|]. split; [exact registered|].
  exact answered.
Qed.

Lemma shortcut_check_with_validated answer boolean ind locals lhs rhs :
  shortcut_check_with answer declarations universes valid_sort valid_instance boolean ind locals lhs rhs ↦ Some true ->
  shortcut_roundtrip locals lhs rhs = true /\
  (exists nat_type, template_nat_literal_type declarations ind = Some nat_type) /\
  (exists bool_type, template_boolean_literal_type declarations (oracle_boolean ind) = Some bool_type) /\
  (exists c, shortcut_validate declarations universes valid_sort valid_instance (K.close_context locals) ↦ Some c) /\
  (exists c, arithmetic_guarded_term_check declarations universes valid_sort valid_instance shortcut_guard
     (if boolean then oracle_boolean ind else ind) (K.close_context locals) (K.close (length locals) lhs) ↦ Some c) /\
  (exists c, arithmetic_guarded_term_check declarations universes valid_sort valid_instance shortcut_guard
     (if boolean then oracle_boolean ind else ind) (K.close_context locals) (K.close (length locals) rhs) ↦ Some c).
Proof.
  intros observed. unfold shortcut_check_with in observed. cbv zeta in observed.
  destruct (shortcut_roundtrip _ _ _) eqn:roundtrip;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
  destruct (template_nat_literal_type declarations ind) as [nat_type|] eqn:nat_checked;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
  destruct (template_boolean_literal_type declarations (oracle_boolean ind)) as [bool_type|] eqn:bool_checked;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
  apply arithmetic_validation_bind_inv in observed.
  destruct observed as [flags [_ observed]].
  destruct (answer _ _ _ _ _);
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
  apply arithmetic_validation_bind_inv in observed.
  destruct observed as [[checked|] [validated observed]];
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
  apply arithmetic_validation_bind_inv in observed.
  destruct observed as [[left_result|] [left_checked observed]];
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
  apply arithmetic_validation_bind_inv in observed.
  destruct observed as [[right_result|] [right_checked observed]];
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
  split; [reflexivity|]. split; [eexists; first [exact nat_checked|reflexivity]|].
  split; [eexists; first [exact bool_checked|reflexivity]|].
  split; [eexists; exact validated|]. split; [eexists; exact left_checked|]. eexists; exact right_checked.
Qed.

Lemma shortcut_check_evaluates boolean ind locals lhs rhs :
  shortcut_check fuel declarations universes valid_sort valid_instance boolean ind locals lhs rhs ↦ Some true ->
  exists eval peek, eval_sound (Σ := Σ) eval /\ eval_sound (Σ := Σ) peek /\
    (same_evaluation eval (K.close_context locals) (K.close (length locals) lhs)
      (K.close (length locals) rhs) ||
     TemplateLNSameHeadShortcut.same_head_compare declarations universes eval peek
      shortcut_same_head_depth
      (K.close_context locals) (K.close (length locals) lhs) (K.close (length locals) rhs)) = true.
Proof.
  intros observed.
  destruct (shortcut_check_with_fires _ boolean ind locals lhs rhs observed)
    as [nat_type [bool_type [flags [nat_checked [bool_checked [registered answered]]]]]].
  exists (oracle_eval declarations universes ind flags fuel),
    (TemplateLNSameHeadShortcut.lazy_eval declarations universes (oracle_keep ind flags) shortcut_peek_depth).
  split; [exact (shortcut_oracle_eval_sound ind _ _ flags fuel nat_checked bool_checked registered)|].
  split; [exact (TemplateLNSameHeadShortcut.lazy_eval_sound wfΣ hInj hHeads hNorm translated _ _)
    |exact answered].
Qed.

Lemma shortcut_check_sound boolean ind locals lhs rhs :
  shortcut_plan declarations locals lhs rhs = Some (boolean, ind) ->
  shortcut_check fuel declarations universes valid_sort valid_instance boolean ind locals lhs rhs ↦ Some true ->
  TemplateLNKernelConversion.TemplateLNKernelConversion.reply_sound (Σ := Σ) (compare locals lhs rhs) (Some true).
Proof.
  intros plan observed Γ0 t u -> -> -> _ Γ t1 u1 -> -> -> A B left_typed right_typed comparable.
  unfold shortcut_plan in plan.
  destruct (shortcut_nominate _ _ _); [|discriminate plan].
  destruct (TemplateLNKernelSubstitution.term_relevance declarations _ (K.read _ (trans t1))) as [[|]|] eqn:rel_left;
    try discriminate plan.
  destruct (TemplateLNKernelSubstitution.term_relevance declarations _ (K.read _ (trans u1))) as [[|]|] eqn:rel_right;
    try discriminate plan.
  clear plan.
  destruct (shortcut_check_evaluates boolean ind _ _ _ observed) as [eval [peek [evaluation [peeking answered]]]].
  rewrite K.read_context_length, K.close_read_context, !K.close_read in answered.
  apply orb_true_iff in answered as [answered|compared].
  2: exact (TemplateLNSameHeadShortcut.same_head_compare_sound wfΣ hInj hHeads hNorm hComparison translated
    eval evaluation peek peeking _ _ _ _ compared eq_refl Γ t1 u1 eq_refl eq_refl eq_refl A B left_typed right_typed comparable).
  destruct (same_evaluation_true _ _ _ _ answered) as [w [left_value right_value]].
  exact (evaluated_join _ _ _ _ (proj1 (evaluation (trans_local Γ) (trans t1))) (proj1 (evaluation (trans_local Γ) (trans u1)))
    Γ t1 u1 A B w left_typed right_typed comparable eq_refl eq_refl eq_refl rel_left rel_right left_value right_value).
Qed.

Local Lemma shortcut_step_sound q result :
  kernel_returns (Σ := Σ) (step q) result ->
  TemplateLNKernelConversion.TemplateLNKernelConversion.kernel_reply_sound (Σ := Σ) q result.
Proof.
  destruct q as [[locals lhs rhs|locals lhs rhs]|ctx lhs rhs|ctx rel subject];
    try exact (TemplateLNKernelConversion.TemplateLNKernelConversion.kernel_step_sound
      wfΣ hInj hHeads hNorm hComparison translated unfolds _ result).
  unfold step, shortcut_step.
  destruct (shortcut_plan declarations locals lhs rhs) as [[boolean ind]|] eqn:plan;
    [|exact (TemplateLNKernelConversion.TemplateLNKernelConversion.kernel_step_sound
      wfΣ hInj hHeads hNorm hComparison translated unfolds _ result)].
  intros execution. cbn [o_lift orec_bind] in execution.
  apply short_returns_guard in execution as [ready execution].
  destruct (value _ ready) as [[|]|] eqn:fired.
  - apply short_returns_ret in execution. subst result.
    apply (shortcut_check_sound boolean ind locals lhs rhs plan).
    apply (proj2 (hasdef_equiv _ _ ready)). exact fired.
  - exact (TemplateLNKernelConversion.TemplateLNKernelConversion.kernel_step_sound
      wfΣ hInj hHeads hNorm hComparison translated unfolds _ result execution).
  - exact (TemplateLNKernelConversion.TemplateLNKernelConversion.kernel_step_sound
      wfΣ hInj hHeads hNorm hComparison translated unfolds _ result execution).
Qed.

Local Lemma shortcut_graph_replies q tree result :
  @orec_graph kernel_request kernel_response step q tree result ->
  kernel_returns (Σ := Σ) tree result.
Proof.
  intros execution. induction execution.
  - constructor.
  - econstructor. eassumption.
  - econstructor; [eapply shortcut_step_sound|]; eassumption.
Qed.

Theorem run_short_sound Γ lhs rhs result :
  run_short fuel declarations universes unfolds valid_sort valid_instance (K.read_context Γ)
    (K.read (length Γ) lhs) (K.read (length Γ) rhs) ↦ result ->
  comparison_sound (Σ := Σ) Γ lhs rhs result.
Proof.
  intros observed. unfold run_short, run_short_request in observed.
  apply short_run_cached_request_spec in observed.
  set (q := comparison_request (compare (K.read_context Γ) (K.read (length Γ) lhs) (K.read (length Γ) rhs))) in *.
  apply (proj2 (computational_pfix_graph_iff step q result)) in observed.
  pose proof (shortcut_step_sound q result (shortcut_graph_replies q _ result observed)) as sound.
  exact (sound Γ lhs rhs eq_refl eq_refl eq_refl).
Qed.

Theorem run_short_cumul_sound Γ B A sB sA :
  Σ ⨾ Γ ⊢ B : tSort sB -> Σ ⨾ Γ ⊢ A : tSort sA ->
  run_short_cumul fuel declarations universes unfolds valid_sort valid_instance (K.read_context (trans_local Γ))
    (K.read (length (trans_local Γ)) (trans B))
    (K.read (length (trans_local Γ)) (trans A)) ↦ Some true ->
  ∥ PCUICArityRaise.Raise Σ Γ B A ∥.
Proof.
  unfold run_short_cumul.
  apply (run_cumul_with_sound wfΣ hInj hHeads hNorm hComparison).
  - exact (expose_cached_relevant_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds).
  - intros Δ X Y sX sY hX hY observed.
    refine (run_short_sound (trans_local Δ) (trans X) (trans Y)
      (Some true) _ eq_refl Δ X Y eq_refl eq_refl eq_refl
      (tSort sX) (tSort sY) hX hY (inl (inr _))).
    + now rewrite trans_local_length.
    + exists sX, sY. split; reflexivity.
Qed.

Theorem run_short_sorted_sound Γ lhs rhs result :
  run_short_sorted fuel declarations universes unfolds valid_sort valid_instance (K.read_context Γ)
    (K.read (length Γ) lhs) (K.read (length Γ) rhs) ↦ result ->
  comparison_sound (Σ := Σ) Γ lhs rhs result.
Proof.
  intros observed. unfold run_short_sorted, run_short_request in observed.
  apply short_run_cached_request_spec in observed.
  set (q := sorted_comparison_request (K.read_context Γ) (K.read (length Γ) lhs) (K.read (length Γ) rhs)) in *.
  apply (proj2 (computational_pfix_graph_iff step q result)) in observed.
  pose proof (shortcut_step_sound q result (shortcut_graph_replies q _ result observed)) as sound.
  exact (sound Γ lhs rhs eq_refl eq_refl eq_refl).
Qed.

Theorem run_short_sorted_cumul_sound Γ B A sB sA :
  Σ ⨾ Γ ⊢ B : tSort sB -> Σ ⨾ Γ ⊢ A : tSort sA ->
  run_short_sorted_cumul fuel declarations universes unfolds valid_sort valid_instance
    (K.read_context (trans_local Γ))
    (K.read (length (trans_local Γ)) (trans B))
    (K.read (length (trans_local Γ)) (trans A)) ↦ Some true ->
  ∥ PCUICArityRaise.Raise Σ Γ B A ∥.
Proof.
  unfold run_short_sorted_cumul.
  apply (run_cumul_with_sound wfΣ hInj hHeads hNorm hComparison).
  - exact (expose_cached_relevant_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds).
  - intros Δ X Y sX sY hX hY observed.
    refine (run_short_sorted_sound (trans_local Δ) (trans X) (trans Y)
      (Some true) _ eq_refl Δ X Y eq_refl eq_refl eq_refl
      (tSort sX) (tSort sY) hX hY (inl (inr _))).
    + now rewrite trans_local_length.
    + exists sX, sY. split; reflexivity.
Qed.
End ShortSoundness.

(** * Completeness: the shortcut runner agrees with the kernel runner *)

Lemma shortcut_guard_valid {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {Σ : global_env_ext} :
  direct_recursive_guard_spec (Σ := Σ) shortcut_guard.
Proof. unfold direct_recursive_guard_spec, shortcut_guard. intros. discriminate. Qed.

Lemma read_close_syntax size (t : K.term) :
  eqb_template_term (K.syntax (K.read size (K.close size t))) (K.syntax t) = true ->
  K.read size (K.close size t) = t.
Proof.
  intros same.
  destruct (eqb_template_term_spec (K.syntax (K.read size (K.close size t))) (K.syntax t)) as [e|];
    [|discriminate same].
  destruct (K.read size (K.close size t)), t. cbn in e. subst. reflexivity.
Qed.

Section ShortCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations)
  (fuel : nat)
  (valid_sort : Sort.t -> bool) (valid_instance : _ -> _ -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (instances : forall uctx u, valid_instance uctx u = true <->
    consistent_instance_ext Σ uctx u)
  (head_progress : coupled_certified_head_progress (Σ := Σ) (declarations := declarations)
    (fun _ : kername => true)).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation kstep := (kernel_step declarations universes (fun _ : kername => true)).
Local Abbreviation sstep :=
  (shortcut_step fuel declarations universes (fun _ : kername => true) valid_sort valid_instance).

(* A notation rather than a definition: the correctness instance mentions
   proofs in a product, which extraction cannot handle. *)
Local Notation shortcut_stage :=
  (TemplateNatStagedContext.staged_context_correct wfΣ (retro := retro) hInj hHeads hNorm hComparison
    declarations translated valid_sort valid_instance sorts instances).

Lemma shortcut_check_total boolean ind locals lhs rhs :
  exists result, shortcut_check fuel declarations universes valid_sort valid_instance
    boolean ind locals lhs rhs ↦ result.
Proof.
  unfold shortcut_check, shortcut_check_with. cbv zeta.
  destruct (shortcut_roundtrip locals lhs rhs); [|eexists; apply hasdef_ret].
  destruct (template_nat_literal_type declarations ind) as [nat_type|] eqn:nat_checked;
    [|eexists; apply hasdef_ret].
  destruct (template_boolean_literal_type declarations (oracle_boolean ind)) as [bool_type|] eqn:bool_checked;
    [|eexists; apply hasdef_ret].
  destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations [] ind (NatLit.of_N 0) nat_type
    translated (ltac:(constructor)) nat_checked) as [[typed_native _]].
  destruct (literal_typed_metadata Σ [] (tNat ind (NatLit.of_N 0)) (tInd ind [] []) typed_native)
    as [md [[view found] member]].
  destruct ind as [key index]; cbn in member; subst index.
  destruct (template_boolean_literal_type_metadata _ _ _ translated bool_checked) as [[bmd [bfound bview]]].
  destruct (oracle_registration_total wfΣ (retro := retro) hInj hHeads hNorm hComparison translated view found
    bview bfound valid_sort valid_instance sorts instances) as [flags registered].
  match goal with |- exists r, p_bind _ ?k ↦ r =>
    enough (exists r, k flags ↦ r) as [r run] by (exists r; eapply hasdef_bind; [exact registered|exact run]) end.
  cbv beta. destruct (shortcut_answer_at _ _ _ _ _ _ _ _); [|eexists; apply hasdef_ret].
  destruct (arithmetic_stage_correct (arithmetic_context_validation_correct := shortcut_stage) (K.close_context locals)) as [[checked|] [validation validated]];
    [|eexists; unfold shortcut_validate; apply direct_bind_none; exact validation].
  destruct validated as [[Γ [local eq_context]]].
  rewrite <- eq_context.
  assert (checks : forall raw, exists result,
    arithmetic_guarded_term_check declarations universes valid_sort valid_instance shortcut_guard
      (if boolean then oracle_boolean (mkInd key 0) else mkInd key 0) (trans_local Γ) raw ↦ result).
  { intros raw. destruct boolean.
    - destruct (oracle_guarded_boolean_check_correct wfΣ (retro := retro) hInj hHeads hNorm hComparison
        declarations translated valid_sort valid_instance sorts instances shortcut_guard shortcut_guard_valid
        _ bmd bview bfound Γ raw local) as [answer [run _]]. exists answer. exact run.
    - destruct (arithmetic_guarded_term_check_correct wfΣ (retro := retro) hInj hHeads hNorm hComparison
        translated valid_sort valid_instance sorts instances view found shortcut_guard shortcut_guard_valid
        Γ raw local) as [answer [run _]]. exists answer. exact run. }
  destruct (checks (K.close (length locals) lhs)) as [[left_checked|] left_run];
  destruct (checks (K.close (length locals) rhs)) as [[right_checked|] right_run].
  - eexists. eapply direct_bind_some; [rewrite eq_context; exact validation|].
    eapply direct_bind_some; [exact left_run|]. eapply direct_bind_some; [exact right_run|].
    apply hasdef_ret.
  - eexists. eapply direct_bind_some; [rewrite eq_context; exact validation|].
    eapply direct_bind_some; [exact left_run|]. apply direct_bind_none. exact right_run.
  - eexists. eapply direct_bind_some; [rewrite eq_context; exact validation|].
    apply direct_bind_none. exact left_run.
  - eexists. eapply direct_bind_some; [rewrite eq_context; exact validation|].
    apply direct_bind_none. exact left_run.
Qed.

Lemma shortcut_check_typed boolean ind locals lhs rhs :
  shortcut_check fuel declarations universes valid_sort valid_instance boolean ind locals lhs rhs ↦ Some true ->
  exists Γ T s l r, ∥ (Σ ⨾ Γ ⊢ l : T) × (Σ ⨾ Γ ⊢ r : T) × (Σ ⨾ Γ ⊢ T : tSort s) ∥ /\
    locals = K.read_context (trans_local Γ) /\ lhs = K.read (length Γ) (trans l) /\
    rhs = K.read (length Γ) (trans r).
Proof.
  intros fired.
  destruct (shortcut_check_with_validated (Σ := Σ) (declarations := declarations)
    valid_sort valid_instance _ boolean ind locals lhs rhs fired)
    as [roundtrip [[nat_type nat_checked] [[bool_type bool_checked] [[c validated] [[cl left_checked] [cr right_checked]]]]]].
  clear fired.
  unfold shortcut_roundtrip in roundtrip. cbv zeta in roundtrip.
  apply andb_true_iff in roundtrip as [roundtrip right_round].
  apply andb_true_iff in roundtrip as [context_round left_round].
  apply TemplateLNKernelConversion.TemplateLNKernelConversion.same_encoded_context_sound in context_round.
  apply read_close_syntax in left_round. apply read_close_syntax in right_round.
  destruct (arithmetic_stage_correct (arithmetic_context_validation_correct := shortcut_stage) (K.close_context locals)) as [result [validation spec]].
  unfold shortcut_validate in validated.
  rewrite (direct_hasdef_unique _ _ _ validation validated) in spec.
  destruct spec as [[Γ [local eq_context]]].
  assert (size : length locals = length Γ).
  { rewrite <- context_round, K.read_context_length, <- eq_context. apply trans_local_length. }
  rewrite <- eq_context in left_checked, right_checked.
  destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations [] ind (NatLit.of_N 0) nat_type
    translated (ltac:(constructor)) nat_checked) as [[typed_native _]].
  destruct (literal_typed_metadata Σ [] (tNat ind (NatLit.of_N 0)) (tInd ind [] []) typed_native)
    as [md [[view found] member]].
  destruct ind as [key index]; cbn in member; subst index.
  destruct (template_boolean_literal_type_metadata _ _ _ translated bool_checked) as [[bmd [bfound bview]]].
  assert (sources : exists k, forall raw c0, arithmetic_guarded_term_check declarations universes valid_sort
      valid_instance shortcut_guard (if boolean then oracle_boolean (mkInd key 0) else mkInd key 0)
      (trans_local Γ) raw ↦ Some c0 -> ∥ ∑ source, Σ ⨾ Γ ⊢ source : literal_nat_type k × trans source = raw ∥).
  { destruct boolean.
    - eexists. intros raw c0 checked.
      destruct (oracle_guarded_boolean_check_correct wfΣ (retro := retro) hInj hHeads hNorm hComparison
        declarations translated valid_sort valid_instance sorts instances shortcut_guard shortcut_guard_valid
        _ bmd bview bfound Γ raw local) as [answer [run typed]].
      rewrite (direct_hasdef_unique _ _ _ run checked) in typed. exact typed.
    - exists key. intros raw c0 checked.
      destruct (arithmetic_guarded_term_check_correct wfΣ (retro := retro) hInj hHeads hNorm hComparison
        translated valid_sort valid_instance sorts instances view found shortcut_guard shortcut_guard_valid
        Γ raw local) as [answer [run typed]].
      rewrite (direct_hasdef_unique _ _ _ run checked) in typed. exact typed. }
  destruct sources as [k sources].
  destruct (sources _ _ left_checked) as [[l [left_typed left_trans]]].
  destruct (sources _ _ right_checked) as [[r [right_typed right_trans]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) left_typed) as [s sorted].
  exists Γ, (literal_nat_type k), s, l, r. split; [exact (sq (left_typed, (right_typed, sorted)))|].
  repeat split.
  - rewrite eq_context. symmetry. exact context_round.
  - rewrite left_trans, <- size. symmetry. exact left_round.
  - rewrite right_trans, <- size. symmetry. exact right_round.
Qed.

Lemma shortcut_fired_agrees boolean ind locals lhs rhs result :
  shortcut_plan declarations locals lhs rhs = Some (boolean, ind) ->
  shortcut_check fuel declarations universes valid_sort valid_instance boolean ind locals lhs rhs ↦ Some true ->
  graph kstep (comparison_request (compare locals lhs rhs)) result -> result = Some true.
Proof.
  intros plan fired execution.
  pose proof (shortcut_check_sound wfΣ (retro := retro) hInj hHeads hNorm hComparison translated fuel
    valid_sort valid_instance sorts instances boolean ind locals lhs rhs plan fired) as sound.
  destruct (shortcut_check_typed boolean ind locals lhs rhs fired)
    as [Γ [T [s [l [r [[[left_typed [right_typed sorted]]] [-> [-> ->]]]]]]]].
  destruct (run_coupled_complete_from_certificates wfΣ hInj hHeads hNorm hComparison translated head_progress
    Γ l r T s left_typed right_typed sorted) as [answer [run verdict]].
  assert (converted : ∥ Σ ⨾ Γ ⊢ l ≡ r : T ∥).
  { pose proof (same := PCUICConversionChain.chain_nil Σ Γ T).
    refine (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erased_join_conversion
      wfΣ hInj hHeads hNorm hComparison
      (sound (trans_local Γ) (trans l) (trans r) eq_refl _ _ eq_refl Γ l r eq_refl eq_refl eq_refl
        T T left_typed right_typed (inl (inl same))) left_typed right_typed same);
      now rewrite trans_local_length. }
  apply (proj2 verdict) in converted. subst answer.
  unfold run_coupled in run.
  pose proof (proj2 (computational_pfix_graph_iff kstep _ _) run) as run_graph.
  exact (graph_functional kstep _ _ _ execution run_graph).
Qed.

Lemma shortcut_step_compare locals lhs rhs :
  sstep (comparison_request (compare locals lhs rhs)) =
  match shortcut_plan declarations locals lhs rhs with
  | Some (boolean, ind) =>
      orec_bind (o_lift (shortcut_check fuel declarations universes valid_sort valid_instance
        boolean ind locals lhs rhs)) (fun fired =>
      match fired with
      | Some true => o_ret (Some true)
      | _ => kstep (comparison_request (compare locals lhs rhs))
      end)
  | None => kstep (comparison_request (compare locals lhs rhs))
  end.
Proof. reflexivity. Qed.

Lemma shortcut_node q result :
  graph kstep q result -> orec_graph sstep (kstep q) result ->
  orec_graph sstep (sstep q) result.
Proof.
  intros execution simulated.
  destruct q as [[locals lhs rhs|locals lhs rhs]|ctx lhs rhs|ctx rel subject]; try exact simulated.
  rewrite shortcut_step_compare.
  destruct (shortcut_plan declarations locals lhs rhs) as [[boolean ind]|] eqn:plan; [|exact simulated].
  destruct (shortcut_check_total boolean ind locals lhs rhs) as [fired run].
  pose proof run as [ready values].
  cbn [o_lift orec_bind].
  refine (@grd_graph _ _ _ _ _ _ _ ready _).
  rewrite (values ready).
  destruct fired as [[|]|]; [|exact simulated|exact simulated].
  rewrite (shortcut_fired_agrees boolean ind locals lhs rhs result plan run execution).
  constructor.
Qed.

Lemma shortcut_simulates q tree result :
  @orec_graph _ _ kstep q tree result -> @orec_graph _ _ sstep q tree result.
Proof.
  intros execution. induction execution.
  - constructor.
  - econstructor. eassumption.
  - econstructor; [apply shortcut_node; eassumption|eassumption].
Qed.

Theorem run_short_of_coupled locals lhs rhs result :
  run_coupled declarations universes (fun _ => true) locals lhs rhs ↦ result ->
  run_short fuel declarations universes (fun _ => true) valid_sort valid_instance locals lhs rhs ↦ result.
Proof.
  intros observed. unfold run_coupled in observed. unfold run_short, run_short_request.
  apply (proj2 (short_run_cached_request_spec sstep _ _)).
  apply (proj1 (computational_pfix_graph_iff sstep _ _)).
  pose proof (proj2 (computational_pfix_graph_iff kstep _ _) observed) as kgraph.
  exact (shortcut_node _ _ kgraph (shortcut_simulates _ _ _ kgraph)).
Qed.

Theorem run_short_of_cached locals lhs rhs result :
  run_cached declarations universes (fun _ => true) locals lhs rhs ↦ result ->
  run_short fuel declarations universes (fun _ => true) valid_sort valid_instance locals lhs rhs ↦ result.
Proof.
  intros observed. unfold run_cached in observed.
  apply (proj1 (run_cached_request_spec _ _ _ _ _)) in observed.
  exact (run_short_of_coupled locals lhs rhs result observed).
Qed.

Theorem run_short_cumul_of_cached locals lhs rhs result :
  run_cached_cumul declarations universes (fun _ => true) locals lhs rhs ↦ result ->
  run_short_cumul fuel declarations universes (fun _ => true) valid_sort valid_instance locals lhs rhs ↦ result.
Proof.
  unfold run_cached_cumul, run_short_cumul. intros observed.
  apply (proj1 (computational_pfix_graph_iff (cumul_step_with universes
    (expose_cached declarations universes (fun _ => true))
    (run_short fuel declarations universes (fun _ => true) valid_sort valid_instance)) _ result)).
  pose proof (proj2 (computational_pfix_graph_iff (cumul_step_with universes
    (expose_cached declarations universes (fun _ => true))
    (run_cached declarations universes (fun _ => true))) _ result) observed) as cgraph.
  unfold graph in *.
  eapply TemplateLNKernelConversion.TemplateLNKernelConversion.cumul_graph_replays; [|exact cgraph|].
  all: apply TemplateLNKernelConversion.TemplateLNKernelConversion.cumul_steps_replay;
    [intros; assumption|intros; apply run_short_of_cached; assumption].
Qed.

(** The sorted request never fires the shortcut itself: it is replayed by
    the kernel, whose children reach the shortcut through the simulation. *)
Theorem run_short_sorted_of_coupled locals lhs rhs result :
  run_coupled_sorted declarations universes (fun _ => true) locals lhs rhs ↦ result ->
  run_short_sorted fuel declarations universes (fun _ => true) valid_sort valid_instance locals lhs rhs ↦ result.
Proof.
  intros observed. unfold run_coupled_sorted in observed. unfold run_short_sorted, run_short_request.
  apply (proj2 (short_run_cached_request_spec sstep _ _)).
  apply (proj1 (computational_pfix_graph_iff sstep _ _)).
  pose proof (proj2 (computational_pfix_graph_iff kstep _ _) observed) as kgraph.
  exact (shortcut_node _ _ kgraph (shortcut_simulates _ _ _ kgraph)).
Qed.

Theorem run_short_sorted_of_cached locals lhs rhs result :
  run_cached_sorted declarations universes (fun _ => true) locals lhs rhs ↦ result ->
  run_short_sorted fuel declarations universes (fun _ => true) valid_sort valid_instance locals lhs rhs ↦ result.
Proof.
  intros observed. unfold run_cached_sorted in observed.
  apply (proj1 (run_cached_request_spec _ _ _ _ _)) in observed.
  exact (run_short_sorted_of_coupled locals lhs rhs result observed).
Qed.

Theorem run_short_sorted_cumul_of_cached locals lhs rhs result :
  run_cached_sorted_cumul declarations universes (fun _ => true) locals lhs rhs ↦ result ->
  run_short_sorted_cumul fuel declarations universes (fun _ => true) valid_sort valid_instance
    locals lhs rhs ↦ result.
Proof.
  unfold run_cached_sorted_cumul, run_short_sorted_cumul. intros observed.
  apply (proj1 (computational_pfix_graph_iff (cumul_step_with universes
    (expose_cached declarations universes (fun _ => true))
    (run_short_sorted fuel declarations universes (fun _ => true) valid_sort valid_instance)) _ result)).
  pose proof (proj2 (computational_pfix_graph_iff (cumul_step_with universes
    (expose_cached declarations universes (fun _ => true))
    (run_cached_sorted declarations universes (fun _ => true))) _ result) observed) as cgraph.
  unfold graph in *.
  eapply TemplateLNKernelConversion.TemplateLNKernelConversion.cumul_graph_replays; [|exact cgraph|].
  all: apply TemplateLNKernelConversion.TemplateLNKernelConversion.cumul_steps_replay;
    [intros; assumption|intros; apply run_short_sorted_of_cached; assumption].
Qed.
End ShortCompleteness.

End TemplateLNNatShortcut.
