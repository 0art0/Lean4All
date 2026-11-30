(* Distributed under the terms of the MIT license. *)
(** Infer binders, applications and projections using immutable contexts.
    Atomic terms are delegated to the smaller inference fragment. *)
From Stdlib Require Import List Arith BinPos.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Reflect EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICAnnotatedCumulTyping PCUICPrimitiveFree PCUICConversionChain PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax TemplateLNContexts
  TemplateLNScopes TemplateLNClosing TemplateLNReadback TemplateLNTyping
  TemplateLNAtomicInference TemplateLNReconstruction TemplateConversion
  TemplateConversionSimulations TemplateConversionFoundations.
From MetaRocq.PCUIC Require Import PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICNormalSound.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainCollapse PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversionSplitTypes
  TemplateConversionVerdicts TemplateLNBinderStep TemplateLNHeadComparison
  TemplateLNRootSoundness TemplateLNReduction TemplateDirectCheckEliminations
  TemplateDirectConversionModel TemplateDirectCheckApplication
  TemplateStaged TemplateLNSaturated TemplateLNAlpha TemplateConversionSplitNeutrals.
Import ListNotations.
Local Open Scope bool_scope.

Module TemplateLNBinderInference.
Module L := TemplateLN.
Module C := TemplateLNContexts.
Module R := TemplateLNReadback.
Module A := TemplateLNReconstruction.
Import TemplateConversionSimulations.TemplateConversionReduction.

Definition binder_validb delta body := R.valid_at delta 1 body.

Lemma binder_validb_sound delta next body :
  C.above next delta -> binder_validb delta body = true ->
  L.scoped 1 body /\ L.fresh next body.
Proof.
  intros above valid.
  apply R.valid_at_spec in valid as [scoped supported].
  split; [exact scoped|now apply (C.above_support next delta)].
Qed.

Section Algorithm.
Context (declarations : Ast.Env.global_declarations)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool).

Definition same_closed_type delta left right :=
  if TemplateLNAlpha.equal_local left right then true
  else TemplateLNAlpha.equal (L.close (C.assignment delta) left)
    (L.close (C.assignment delta) right).

Lemma same_closed_type_spec delta left right :
  same_closed_type delta left right =
    TemplateLNAlpha.equal (L.close (C.assignment delta) left)
      (L.close (C.assignment delta) right).
Proof.
  unfold same_closed_type.
  destruct (TemplateLNAlpha.equal_local left right) eqn:equal; [|reflexivity].
  apply TemplateLNAlpha.equal_local_sound in equal as ->.
  symmetry. apply TemplateLNAlpha.equal_refl.
Qed.

Definition unfold_type_constant kn :=
  match template_lookup declarations kn with
  | Some (Ast.Env.ConstantDecl cb) =>
      negb (Nat.eqb cb.(Ast.Env.cst_height) 0)
  | _ => false
  end.

(** Bounded root reduction for inferred types. Type exposure can
    reveal a product or a sort hidden by an alias or a binder redex. *)
Definition reduce_type delta T :=
  TemplateLNHeadComparison.reduce
    (TemplateLNBinderStep.comparison_root declarations unfold_type_constant delta Relevant)
    8 T.

Section Inference.
Context {M : Type -> Type} {monad : Monad M}.
Context (reduce : C.context -> L.term -> M (option L.term)).
Import MRMonadNotation.
Local Open Scope monad_scope.

Local Notation "'let_some' x <- c ;; k" :=
  (bind c (fun outcome => match outcome with Some x => k | None => ret None end))
  (at level 100, c at next level, right associativity, x pattern).

Definition expose_sort_with delta raw : M (option sort) :=
  match raw with
  | L.sort s => ret (Some s)
  | _ =>
      exposed <- reduce delta raw;;
      ret (match exposed with Some (L.sort s) => Some s | _ => None end)
  end.

Definition domain_for_with delta (na : aname) infer_domain raw_domain : M (option sort) :=
  if R.validb delta raw_domain then
    let_some T <- infer_domain raw_domain;;
    s <- expose_sort_with delta T;;
    ret (match s with
         | Some s => if eqb (relevance_of_sort s) na.(binder_relevance) then Some s else None
         | None => None
         end)
  else ret None.

Definition expose_function_type_with delta T : M (option L.term) :=
  match T with
  | L.prod _ _ _ => ret (Some T)
  | _ => reduce delta T
  end.

Definition same_type_with delta left right : M bool :=
  if same_closed_type delta left right then ret true
  else
    lhs <- reduce delta left;;
    match lhs with
    | None => ret false
    | Some left' =>
        rhs <- reduce delta right;;
        ret (match rhs with Some right' => same_closed_type delta left' right' | None => false end)
    end.

Fixpoint infer_arguments_with delta (infer_argument : L.term -> M (option L.term))
    function_type arguments : M (option L.term) :=
  match arguments with
  | [] => ret (Some function_type)
  | argument :: rest =>
      if R.validb delta argument then
        exposed <- expose_function_type_with delta function_type;;
        match exposed with
        | Some (L.prod _ domain codomain) =>
            let_some actual <- infer_argument argument;;
            same <- same_type_with delta actual domain;;
            if (same : bool) then infer_arguments_with delta infer_argument
              (L.instantiate [argument] codomain) rest
            else ret None
        | _ => ret None
        end
      else ret None
  end.

Definition infer_saturated_with delta (infer_argument : L.term -> M (option L.term))
    head arguments : M (option L.term) :=
  let close := L.close (C.assignment delta) in
  let check raw expected :=
    match R.read delta raw, R.read delta expected with
    | Some argument, Some domain =>
        actual <- infer_argument argument;;
        match actual with
        | Some actual => same_type_with delta actual domain
        | None => ret false
        end
    | _, _ => ret false
    end in
  if @direct_saturated declarations (completed_direct_signatures declarations)
      (close head) (length arguments) then
    result <- TemplateLNSaturated.infer_with declarations valid_instance check
      (close head) (map close arguments);;
    ret (R.then_read result (R.read delta))
  else ret None.

Fixpoint infer_with fuel (next : positive) (delta : C.context) (raw : L.term) : M (option L.term) :=
  match fuel with
  | 0 => ret None
  | S remaining =>
    let under na domain body finish :=
      if binder_validb delta body then
        let_some s <- domain_for_with delta na (infer_with remaining next delta) domain;;
        let_some result <- infer_with remaining (Pos.succ next)
          (C.Decl next na None domain :: delta)
          (L.instantiate [L.fvar next] body);;
        finish s result
      else ret None in
    match raw with
    | L.prod na domain body =>
        under na domain body (fun s result =>
          let_some r <- expose_sort_with (C.Decl next na None domain :: delta) result;;
          ret (Some (L.sort (Sort.sort_of_product s r))))
    | L.lam na domain body =>
        under na domain body
          (fun _ B => ret (Some (L.prod na domain (L.abstract_at next 0 B))))
    | L.letin na value domain body =>
        if R.validb delta value && binder_validb delta body then
          let_some _ <- domain_for_with delta na (infer_with remaining next delta) domain;;
          let_some actual <- infer_with remaining next delta value;;
          same <- same_type_with delta actual domain;;
          if (same : bool) then
            let_some T <- infer_with remaining (Pos.succ next)
              (C.Decl next na (Some value) domain :: delta)
              (L.instantiate [L.fvar next] body);;
            ret (Some (L.instantiate [value] (L.abstract_at next 0 T)))
          else ret None
        else ret None
    | L.app head arguments =>
        saturated <- infer_saturated_with delta (infer_with remaining next delta) head arguments;;
        match saturated with
        | Some result => ret (Some result)
        | None =>
            let_some T <- infer_with remaining next delta head;;
            infer_arguments_with delta (infer_with remaining next delta) T arguments
        end
    | L.proj p receiver =>
        let_some T <- infer_with remaining next delta receiver;;
        let_some exposed <- reduce delta T;;
        ret (R.then_read (direct_projection_result declarations p
          (L.close (C.assignment delta) receiver) (L.close (C.assignment delta) exposed))
          (R.read delta))
    | _ => ret (TemplateLNAtomicInference.infer declarations valid_sort valid_instance delta raw)
    end
  end.

(** Check the expected sort and compare the inferred carrier with the
    expected type using exact equality and bounded root reduction. *)
Definition check_with fuel next delta raw expected : M (option sort) :=
  let_some sort_type <- infer_with fuel next delta expected;;
  let_some s <- expose_sort_with delta sort_type;;
  let_some actual <- infer_with fuel next delta raw;;
  same <- same_type_with delta actual expected;;
  ret (if (same : bool) then Some s else None).
End Inference.

Definition expose_sort := @expose_sort_with (fun X => X) id_monad reduce_type.
Definition domain_for := @domain_for_with (fun X => X) id_monad reduce_type.
Definition expose_function_type := @expose_function_type_with (fun X => X) id_monad reduce_type.
Definition same_type := @same_type_with (fun X => X) id_monad reduce_type.
Definition infer_arguments := @infer_arguments_with (fun X => X) id_monad reduce_type.
Definition infer_saturated := @infer_saturated_with (fun X => X) id_monad reduce_type.
Definition infer := @infer_with (fun X => X) id_monad reduce_type.
Definition check := @check_with (fun X => X) id_monad reduce_type.

(** Use a context that has already been read, so sibling checks can
    retain the same names in their common outer context. *)
Definition infer_in_context fuel next delta raw : option Ast.term :=
  R.then_read (R.read delta raw) (fun subject =>
    option_map (L.close (C.assignment delta)) (infer fuel next delta subject)).

Definition check_in_context fuel next delta raw expected : option sort :=
  R.then_read (R.read delta raw) (fun subject =>
    R.then_read (R.read delta expected) (check fuel next delta subject)).

Definition infer_template fuel context raw : option Ast.term :=
  R.then_read (R.read_context_from context) (fun '(next, delta) =>
    infer_in_context fuel next delta raw).

Definition check_template fuel context raw expected : option sort :=
  R.then_read (R.read_context_from context) (fun '(next, delta) =>
    check_in_context fuel next delta raw expected).

(** Type exposure always uses the same fuel and unfolding policy. The
    declaration parameters of [reduce_type] fix the global environment, so
    only the original local context and the LN term vary within a cache. *)
Record reduction_entry := {
  entry_context : C.context;
  entry_input : L.term;
  entry_result : L.term
}.

Fixpoint same_context (left right : C.context) : bool :=
  match left, right with
  | [], [] => true
  | x :: xs, y :: ys =>
      if Pos.eqb (C.name x) (C.name y) &&
         ReflectEq.eqb (C.binder x) (C.binder y) &&
         TemplateLNAlpha.equal_local (C.type x) (C.type y) then
        match C.body x, C.body y with
        | None, None => same_context xs ys
        | Some a, Some b =>
            if TemplateLNAlpha.equal_local a b then same_context xs ys else false
        | _, _ => false
        end
      else false
  | _, _ => false
  end.

Lemma same_context_sound left right : same_context left right = true -> left = right.
Proof.
  revert right.
  induction left as [|[xn xb xv xt] xs IH]; intros [|[yn yb yv yt] ys]; cbn;
    try discriminate; [reflexivity|].
  destruct (_ && _ && _) eqn:same; [|discriminate].
  apply Bool.andb_true_iff in same as [header ty].
  apply Bool.andb_true_iff in header as [name binder].
  apply Pos.eqb_eq in name. apply TemplateLNAlpha.equal_local_sound in ty.
  destruct (eqb_spec xb yb); [|discriminate].
  subst yn yb yt.
  destruct xv as [x|], yv as [y|]; try discriminate.
  - destruct (TemplateLNAlpha.equal_local x y) eqn:same; [|discriminate].
    apply TemplateLNAlpha.equal_local_sound in same as ->.
    intro tail. now rewrite (IH _ tail).
  - intro tail. now rewrite (IH _ tail).
Qed.

Fixpoint find_reduction delta raw entries : option L.term :=
  match entries with
  | [] => None
  | entry :: rest =>
      if TemplateLNAlpha.equal_local raw entry.(entry_input) then
        if same_context delta entry.(entry_context) then Some entry.(entry_result)
        else find_reduction delta raw rest
      else find_reduction delta raw rest
  end.

Record reduction_cache := {
  cache_entries : list reduction_entry;
  cache_slots : nat
}.

Definition cache_capacity := 16.
Definition empty_reduction_cache := {| cache_entries := []; cache_slots := cache_capacity |}.

Definition remember_reduction entry cache :=
  match cache.(cache_slots) with
  | 0 => {| cache_entries := [entry]; cache_slots := Nat.pred cache_capacity |}
  | S remaining => {| cache_entries := entry :: cache.(cache_entries); cache_slots := remaining |}
  end.

Definition cache_compute (T : Type) := reduction_cache -> T * reduction_cache.

Definition cache_monad : Monad cache_compute :=
  {| ret _ value cache := (value, cache);
     bind _ _ computation follow cache :=
       let '(value, cache') := computation cache in follow value cache' |}.

Definition reduce_cached delta raw : cache_compute (option L.term) := fun cache =>
  match find_reduction delta raw cache.(cache_entries) with
  | Some result => (Some result, cache)
  | None =>
      match reduce_type delta raw with
      | Some result =>
          (Some result, remember_reduction
            {| entry_context := delta; entry_input := raw; entry_result := result |} cache)
      | None => (None, cache)
      end
  end.

Definition check_template_cached fuel context raw expected : option sort :=
  R.then_read (R.read_context_from context) (fun '(next, delta) =>
    R.then_read (R.read delta raw) (fun subject =>
      R.then_read (R.read delta expected) (fun expected_type =>
        fst (@check_with cache_compute cache_monad reduce_cached fuel next delta subject
          expected_type empty_reduction_cache)))).

Definition valid_cache cache := Forall (fun entry =>
  reduce_type entry.(entry_context) entry.(entry_input) = Some entry.(entry_result))
  cache.(cache_entries).

Lemma find_reduction_correct delta raw cache result :
  valid_cache cache ->
  find_reduction delta raw cache.(cache_entries) = Some result ->
  reduce_type delta raw = Some result.
Proof.
  unfold valid_cache. generalize (cache_entries cache). intros entries valid.
  induction valid as [|entry rest correct valid IH]; cbn [find_reduction]; [discriminate|].
  destruct (TemplateLNAlpha.equal_local raw (entry_input entry)) eqn:input; [|exact IH].
  destruct (same_context delta (entry_context entry)) eqn:context; [|exact IH].
  apply TemplateLNAlpha.equal_local_sound in input as ->.
  apply same_context_sound in context as ->.
  intros [= <-]. exact correct.
Qed.

Definition agrees {T} (computation : cache_compute T) (expected : T) :=
  forall cache, valid_cache cache ->
    let '(actual, cache') := computation cache in actual = expected /\ valid_cache cache'.

Lemma agrees_ret {T} (value : T) : agrees (@ret cache_compute cache_monad T value) value.
Proof. intros cache valid. now split. Qed.

Lemma agrees_bind {T U} (computation : cache_compute T) (follow : T -> cache_compute U)
    expected answer :
  agrees computation expected ->
  (forall value, value = expected -> agrees (follow value) answer) ->
  agrees (@bind cache_compute cache_monad T U computation follow) answer.
Proof.
  intros first rest cache valid.
  cbn [bind cache_monad].
  specialize (first cache valid). destruct (computation cache) as [value cache'].
  destruct first as [same valid'].
  exact (rest value same cache' valid').
Qed.

Lemma reduce_cached_agrees delta raw : agrees (reduce_cached delta raw) (reduce_type delta raw).
Proof.
  intros cache valid. unfold reduce_cached.
  destruct (find_reduction delta raw (cache_entries cache)) as [hit|] eqn:found.
  - split; [symmetry; now apply (find_reduction_correct delta raw cache)|exact valid].
  - destruct (reduce_type delta raw) as [result|] eqn:reduced; [|now split].
    split; [reflexivity|].
    unfold valid_cache, remember_reduction.
    destruct (cache_slots cache); constructor; cbn; auto.
Qed.

Local Ltac cache_bind :=
  eapply agrees_bind; [|let value := fresh "value" in intros value ->].
Local Ltac cache_ret := apply agrees_ret.

Lemma expose_sort_cached_agrees delta raw :
  agrees (@expose_sort_with cache_compute cache_monad reduce_cached delta raw)
    (expose_sort delta raw).
Proof.
  destruct raw; cbn [expose_sort expose_sort_with bind ret id_monad]; try cache_ret.
  all: cache_bind; [apply reduce_cached_agrees|cache_ret].
Qed.

Lemma domain_for_cached_agrees delta na infer_cached infer_pure raw :
  (forall term, agrees (infer_cached term) (infer_pure term)) ->
  agrees (@domain_for_with cache_compute cache_monad reduce_cached delta na infer_cached raw)
    (domain_for delta na infer_pure raw).
Proof.
  intro inferred. unfold domain_for, domain_for_with; cbn [bind ret id_monad].
  destruct (R.validb delta raw); [|cache_ret].
  cache_bind; [apply inferred|].
  destruct (infer_pure raw); [|cache_ret].
  cache_bind; [apply expose_sort_cached_agrees|cache_ret].
Qed.

Lemma expose_function_type_cached_agrees delta raw :
  agrees (@expose_function_type_with cache_compute cache_monad reduce_cached delta raw)
    (expose_function_type delta raw).
Proof.
  destruct raw; cbn [expose_function_type expose_function_type_with];
    first [cache_ret|apply reduce_cached_agrees].
Qed.

Lemma same_type_cached_agrees delta left right :
  agrees (@same_type_with cache_compute cache_monad reduce_cached delta left right)
    (same_type delta left right).
Proof.
  unfold same_type, same_type_with; cbn [bind ret id_monad].
  destruct (same_closed_type delta left right); [cache_ret|].
  cache_bind; [apply reduce_cached_agrees|].
  destruct (reduce_type delta left); [|cache_ret].
  cache_bind; [apply reduce_cached_agrees|cache_ret].
Qed.

Lemma infer_arguments_cached_agrees delta infer_cached infer_pure function_type arguments :
  (forall term, agrees (infer_cached term) (infer_pure term)) ->
  agrees (@infer_arguments_with cache_compute cache_monad reduce_cached delta infer_cached
    function_type arguments) (infer_arguments delta infer_pure function_type arguments).
Proof.
  intros inferred. revert function_type.
  induction arguments as [|argument rest IH]; intro function_type;
    cbn [infer_arguments infer_arguments_with bind ret id_monad]; [cache_ret|].
  destruct (R.validb delta argument); [|cache_ret].
  cache_bind; [apply expose_function_type_cached_agrees|].
  fold expose_function_type.
  destruct (expose_function_type delta function_type) as [exposed|]; [|cache_ret].
  destruct exposed as [i|x|s|key instance|i instance|i n instance|i n|
    na domain codomain|na domain body|na value domain body|f args|projection receiver];
    try cache_ret.
  cache_bind; [apply inferred|].
  destruct (infer_pure argument) as [actual|]; [|cache_ret].
  cache_bind; [apply same_type_cached_agrees|].
  fold same_type.
  destruct (same_type delta actual domain); [apply IH|cache_ret].
Qed.

Lemma saturated_arguments_cached_agree (check_cached : Ast.term -> Ast.term -> cache_compute bool)
    check_pure telescope substitution args :
  (forall raw expected, agrees (check_cached raw expected) (check_pure raw expected)) ->
  agrees (@TemplateLNSaturated.check_arguments_with cache_compute cache_monad
    check_cached telescope substitution args)
    (TemplateLNSaturated.check_arguments check_pure telescope substitution args).
Proof.
  intros checked. revert substitution args.
  induction telescope as [|declaration rest IH]; intros substitution args;
    cbn [TemplateLNSaturated.check_arguments TemplateLNSaturated.check_arguments_with bind ret id_monad].
  - cache_ret.
  - destruct (TemplateBasicAst.decl_body declaration); [apply IH|].
    destruct args as [|argument tail]; [cache_ret|].
    cache_bind; [apply checked|].
    destruct (check_pure _ _); [apply IH|cache_ret].
Qed.

Lemma saturated_result_cached_agrees (check_cached : Ast.term -> Ast.term -> cache_compute bool)
    check_pure head arguments :
  (forall raw expected, agrees (check_cached raw expected) (check_pure raw expected)) ->
  agrees (@TemplateLNSaturated.infer_with cache_compute cache_monad declarations valid_instance
    check_cached head arguments)
    (TemplateLNSaturated.infer declarations valid_instance check_pure head arguments).
Proof.
  intros checked. destruct head;
    cbn [TemplateLNSaturated.infer TemplateLNSaturated.infer_with bind ret id_monad];
    try cache_ret.
  - destruct (@direct_signature_lookup declarations (completed_direct_signatures declarations) ind)
      as [[block signature]|]; [|cache_ret].
    destruct (valid_instance (signature_universes block) u); [|cache_ret].
    cache_bind; [apply saturated_arguments_cached_agree, checked|cache_ret].
  - destruct (template_constructor declarations ind idx) as [[block constructor_body]|]; [|cache_ret].
    destruct (valid_instance (Ast.Env.ind_universes block) u); [|cache_ret].
    cache_bind; [apply saturated_arguments_cached_agree, checked|cache_ret].
Qed.

Lemma infer_saturated_cached_agrees delta infer_cached infer_pure head arguments :
  (forall term, agrees (infer_cached term) (infer_pure term)) ->
  agrees (@infer_saturated_with cache_compute cache_monad reduce_cached delta infer_cached
    head arguments) (infer_saturated delta infer_pure head arguments).
Proof.
  intro inferred.
  unfold infer_saturated, infer_saturated_with; cbn [bind ret id_monad].
  destruct (@direct_saturated declarations (completed_direct_signatures declarations)
    (L.close (C.assignment delta) head) (length arguments)); [|cache_ret].
  cache_bind; [|cache_ret].
  apply saturated_result_cached_agrees. intros raw expected.
  destruct (R.read delta raw) as [arg|], (R.read delta expected) as [dom|]; try cache_ret.
  cache_bind; [apply inferred|].
  destruct (infer_pure arg); [apply same_type_cached_agrees|cache_ret].
Qed.

Lemma infer_cached_agrees fuel next delta raw :
  agrees (@infer_with cache_compute cache_monad reduce_cached fuel next delta raw)
    (infer fuel next delta raw).
Proof.
  revert next delta raw.
  induction fuel as [|fuel IH]; intros next delta raw.
  - cache_ret.
  - destruct raw as [i|x|s|key instance|i instance|i n instance|i n|
      na dom codom|na dom body|na v dom body|f args|projection argument];
      cbn [infer infer_with bind ret id_monad];
      fold infer domain_for expose_sort same_type infer_saturated infer_arguments; try cache_ret.
    + destruct (binder_validb delta codom); [|cache_ret].
      cache_bind; [apply domain_for_cached_agrees; apply IH|].
      destruct (domain_for delta na (infer fuel next delta) dom); [|cache_ret].
      cache_bind; [apply IH|].
      destruct (infer fuel (Pos.succ next) (C.Decl next na None dom :: delta)
        (L.instantiate [L.fvar next] codom)) as [body_type|]; [|cache_ret].
      cache_bind; [apply expose_sort_cached_agrees|].
      destruct (expose_sort (C.Decl next na None dom :: delta) body_type); cache_ret.
    + destruct (binder_validb delta body); [|cache_ret].
      cache_bind; [apply domain_for_cached_agrees; apply IH|].
      destruct (domain_for delta na (infer fuel next delta) dom); [|cache_ret].
      cache_bind; [apply IH|].
      destruct (infer fuel (Pos.succ next) (C.Decl next na None dom :: delta)
        (L.instantiate [L.fvar next] body)); cache_ret.
    + destruct (R.validb delta v && binder_validb delta body); [|cache_ret].
      cache_bind; [apply domain_for_cached_agrees; apply IH|].
      destruct (domain_for delta na (infer fuel next delta) dom); [|cache_ret].
      cache_bind; [apply IH|].
      destruct (infer fuel next delta v) as [actual|]; [|cache_ret].
      cache_bind; [apply same_type_cached_agrees|].
      destruct (same_type delta actual dom); [|cache_ret].
      cache_bind; [apply IH|].
      destruct (infer fuel (Pos.succ next) (C.Decl next na (Some v) dom :: delta)
        (L.instantiate [L.fvar next] body)); cache_ret.
    + cache_bind; [apply infer_saturated_cached_agrees; apply IH|].
      destruct (infer_saturated delta (infer fuel next delta) f args); [cache_ret|].
      cache_bind; [apply IH|].
      destruct (infer fuel next delta f); [|cache_ret].
      apply infer_arguments_cached_agrees, IH.
    + cache_bind; [apply IH|].
      destruct (infer fuel next delta argument) as [receiver_type|]; [|cache_ret].
      cache_bind; [apply reduce_cached_agrees|].
      destruct (reduce_type delta receiver_type); cache_ret.
Qed.

Lemma check_cached_agrees fuel next delta raw expected :
  agrees (@check_with cache_compute cache_monad reduce_cached fuel next delta raw expected)
    (check fuel next delta raw expected).
Proof.
  unfold check, check_with; cbn [bind ret id_monad].
  fold infer expose_sort same_type.
  cache_bind; [apply infer_cached_agrees|].
  destruct (infer fuel next delta expected) as [sort_type|]; [|cache_ret].
  cache_bind; [apply expose_sort_cached_agrees|].
  destruct (expose_sort delta sort_type); [|cache_ret].
  cache_bind; [apply infer_cached_agrees|].
  destruct (infer fuel next delta raw); [|cache_ret].
  cache_bind; [apply same_type_cached_agrees|cache_ret].
Qed.

Theorem check_template_cached_spec fuel context raw expected :
  check_template_cached fuel context raw expected = check_template fuel context raw expected.
Proof.
  unfold check_template_cached, check_template, check_in_context, R.then_read.
  destruct (R.read_context_from context) as [[next delta]|]; [|reflexivity].
  destruct (R.read delta raw) as [subject|], (R.read delta expected) as [expected_type|];
    try reflexivity.
  pose proof (check_cached_agrees fuel next delta subject expected_type
    empty_reduction_cache ltac:(constructor)) as agreement.
  now destruct (@check_with cache_compute cache_monad reduce_cached fuel next delta subject
    expected_type empty_reduction_cache) as [actual cache], agreement.
Qed.

End Algorithm.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context {Sigma : global_env_ext} (wfSigma : wf Sigma)
  (hInj : DeepTypeCtorInjStatement Sigma)
  (hHeads : DeclarativeNeutralInjectivity Sigma)
  (hNorm : TypingCertificates.DeepNormalizationIn Sigma)
  (hComparison : DeclarativeComparisonInjectivity Sigma).
Context {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst_ctx Sigma)) =
    Some declarations)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (sort_sound : forall s, valid_sort s = true -> wf_sort Sigma s)
  (instance_sound : forall u instance,
    valid_instance u instance = true -> consistent_instance_ext Sigma u instance).

Local Abbreviation inferred := (infer declarations valid_sort valid_instance).

Lemma annotation_at_sort delta Gamma raw s :
  A.annotation Sigma delta Gamma raw (L.sort s) ->
  { source : term & (Sigma ⨾ Gamma ⊢ source : tSort s) *
      (trans source = L.close (C.assignment delta) raw) }.
Proof.
  intros [source T typed erased type_erased].
  destruct (annotated_typing_boundary (wfΣ := wfSigma) typed) as [r sorted_T].
  change (trans T = Ast.tSort s) in type_erased.
  apply template_trans_sort_inv in type_erased.
  exists source. split; [|exact erased].
  rewrite <- type_erased.
  eapply typing_source_surface_core; eassumption.
Qed.

Lemma reduce_type_sound delta Gamma raw result carrier s :
  TemplateLNTyping.realizes Sigma delta Gamma ->
  reduce_type declarations delta raw = Some result ->
  Sigma ⨾ Gamma ⊢ carrier : tSort s ->
  trans carrier = L.close (C.assignment delta) raw ->
  ∥ TemplateLNReduction.annotated_step (Sigma := Sigma)
        delta Gamma raw result carrier (tSort s) ∥.
Proof.
  intros realized reduced sorted erased.
  pose proof (local := TemplateLNTyping.wellformed_context Sigma delta Gamma realized).
  pose proof (sort_type := type_Sort Sigma Gamma s local (typing_wf_sort wfSigma sorted)).
  assert (relevant : Sort.is_sprop (Sort.super s) = false) by now destruct s.
  pose proof (step := TemplateLNRootSoundness.comparison_root_sound wfSigma translated
    hInj hHeads hNorm delta Gamma realized (unfold_type_constant declarations)
    (tSort s) (Sort.super s) sort_type relevant).
  exact (TemplateLNHeadComparison.reduce_sound wfSigma delta Gamma (tSort s) _ step
    8 raw result carrier reduced sorted erased).
Qed.

Lemma expose_sort_sound delta Gamma raw inferred_type s :
  TemplateLNTyping.realizes Sigma delta Gamma ->
  A.annotation Sigma delta Gamma raw inferred_type ->
  expose_sort declarations delta inferred_type = Some s ->
  ∥ { source : term & (Sigma ⨾ Gamma ⊢ source : tSort s) *
      (trans source = L.close (C.assignment delta) raw) } ∥.
Proof.
  intros realized annotation observed.
  assert (view : inferred_type = L.sort s \/
    reduce_type declarations delta inferred_type = Some (L.sort s)).
  { destruct inferred_type; cbn [expose_sort expose_sort_with bind ret id_monad] in observed;
      try (injection observed as <-; now left).
    all: match type of observed with
      | (match reduce_type ?decls ?ctx ?ty with _ => _ end) = _ =>
        destruct (reduce_type decls ctx ty) as [exposed|]; [|discriminate]
      end.
    all: destruct exposed; try discriminate; injection observed as <-; now right. }
  destruct view as [->|reduced].
  - constructor. exact (annotation_at_sort _ _ _ _ annotation).
  - destruct annotation as [source T typed erased erased_T].
    destruct (annotated_typing_boundary (wfΣ := wfSigma) typed) as [r sorted].
    destruct (reduce_type_sound _ _ _ _ _ _ realized reduced sorted erased_T)
      as [[T' _ sorted_T' converted _ erased_T']].
    pose proof (source_typed := chain_retype wfSigma
      (chain_cons (r; converted) (chain_nil Sigma Gamma T')) typed).
    constructor. apply annotation_at_sort.
    exact {| A.annotated_term := source; A.annotated_type := T'; A.annotated_typing := source_typed;
      A.annotated_term_closes := erased; A.annotated_type_closes := erased_T' |}.
Qed.

Lemma domain_for_sound delta Gamma na infer_domain domain s
  (realized : TemplateLNTyping.realizes Sigma delta Gamma)
  (sound : forall T, infer_domain domain = Some T ->
      ∥ A.annotation Sigma delta Gamma domain T ∥) :
  domain_for declarations delta na infer_domain domain = Some s ->
  C.valid delta domain /\
  ∥ { source : term & (Sigma ⨾ Gamma ⊢ source : tSort s) *
      (trans source = L.close (C.assignment delta) domain) *
      (relevance_of_sort s = na.(binder_relevance)) } ∥.
Proof.
  unfold domain_for, domain_for_with; cbn [bind ret id_monad].
  destruct (R.validb delta domain) eqn:valid; [|discriminate].
  destruct (infer_domain domain) as [T|] eqn:domain_run; [|discriminate].
  intro observed.
  change (match expose_sort declarations delta T with
          | Some r => if eqb (relevance_of_sort r) na.(binder_relevance) then Some r else None
          | None => None
          end = Some s) in observed.
  destruct (expose_sort declarations delta T) as [s0|] eqn:exposed; [|discriminate].
  destruct (eqb_spec (relevance_of_sort s0) na.(binder_relevance)); [|discriminate].
  injection observed as <-. split; [now apply R.validb_sound|].
  destruct (sound _ eq_refl) as [annotation].
  destruct (expose_sort_sound _ _ _ _ _ realized annotation exposed) as [[source [sorted erased]]].
  constructor. exists source. auto.
Qed.

Lemma closed_types_chain delta Gamma left right U T sU sT :
  Sigma ⨾ Gamma ⊢ U : tSort sU ->
  Sigma ⨾ Gamma ⊢ T : tSort sT ->
  trans U = L.close (C.assignment delta) left ->
  trans T = L.close (C.assignment delta) right ->
  same_closed_type delta left right = true ->
  ∥ Chain Sigma Gamma U T ∥.
Proof.
  intros sorted_U sorted_T erased_U erased_T equal.
  rewrite same_closed_type_spec in equal.
  apply TemplateLNAlpha.equal_shortcut in equal.
  rewrite <- erased_U, <- erased_T in equal.
  apply (TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts.erased_join_type_chain
    wfSigma hInj hHeads hNorm hComparison
    (TemplateConversionPartialSoundness.template_partial_shortcut_sound
      wfSigma hInj hNorm _ _ _ _ equal) sorted_U sorted_T).
Qed.

Lemma retype_checked delta Gamma raw actual expected T s :
  TemplateLNTyping.realizes Sigma delta Gamma ->
  A.annotation Sigma delta Gamma raw actual ->
  Sigma ⨾ Gamma ⊢ T : tSort s ->
  trans T = L.close (C.assignment delta) expected ->
  same_type declarations delta actual expected = true ->
  ∥ A.checked Sigma delta Gamma raw T ∥.
Proof.
  intros realized [source U typed erased erased_U] sorted_T erased_T.
  destruct (annotated_typing_boundary (wfΣ := wfSigma) typed) as [sU sorted_U].
  unfold same_type, same_type_with; cbn [bind ret id_monad]. destruct (same_closed_type delta actual expected) eqn:equal.
  - intros _. destruct (closed_types_chain _ _ _ _ _ _ _ _
      sorted_U sorted_T erased_U erased_T equal) as [chain].
    constructor. refine {| A.checked_term := source; A.checked_closes := erased |}.
    exact (chain_retype wfSigma chain typed).
  - destruct (reduce_type declarations delta actual) as [left'|] eqn:reduce_left;
      [|discriminate].
    destruct (reduce_type declarations delta expected) as [right'|] eqn:reduce_right;
      [|discriminate].
    intros same.
    destruct (reduce_type_sound _ _ _ _ _ _ realized reduce_left sorted_U erased_U)
      as [[U' _ sorted_U' conv_U _ erased_U']].
    destruct (reduce_type_sound _ _ _ _ _ _ realized reduce_right sorted_T erased_T)
      as [[T' _ sorted_T' conv_T _ erased_T']].
    destruct (closed_types_chain _ _ _ _ _ _ _ _
      sorted_U' sorted_T' erased_U' erased_T' same) as [middle].
    constructor. refine {| A.checked_term := source; A.checked_closes := erased |}.
    apply (chain_retype wfSigma
      (chain_cons (sU; conv_U)
        (chain_trans middle (chain_sym (chain_cons (s; conv_T) (chain_nil Sigma Gamma T')))))
      typed).
Qed.

Lemma application_step delta Gamma head_raw argument na dom codom actual :
  TemplateLNTyping.realizes Sigma delta Gamma ->
  A.annotation Sigma delta Gamma head_raw (L.prod na dom codom) ->
  A.annotation Sigma delta Gamma argument actual ->
  R.validb delta argument = true ->
  same_type declarations delta actual dom = true ->
  ∥ A.annotation Sigma delta Gamma (L.app head_raw [argument])
    (L.instantiate [argument] codom) ∥.
Proof.
  intros realized [head carrier head_typed head_erased carrier_erased] argument_annotation
    valid_argument same.
  change (trans carrier =
    Ast.tProd na (L.close (C.assignment delta) dom)
      (L.close_at 1 (C.assignment delta) codom)) in carrier_erased.
  destruct (TemplateConversionSimulation.template_trans_product_inv _ _ _ _ carrier_erased)
    as [sA [sB [A0 [B [[shape erased_A] erased_B]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfSigma) head_typed)
    as [s sorted_carrier].
  pose proof (TemplateConversionSimulation.typing_source_surface_core
    wfSigma hInj hNorm head_typed sorted_carrier) as typed_head.
  destruct (TemplateConversionSimulation.source_surface_core_typing_sort
    wfSigma hInj hNorm sorted_carrier) as [r sorted_product].
  rewrite shape in typed_head, sorted_product.
  destruct (inversion_tProd sorted_product) as [domain_judgment sorted_B].
  destruct domain_judgment as [ignored [domain_sort [sorted_A bundled]]].
  destruct bundled as [[same_sort relevant]]. cbn in same_sort. subst domain_sort.
  destruct (retype_checked _ _ _ _ _ _ _ realized argument_annotation sorted_A erased_A same)
    as [checked_argument].
  constructor. eapply (A.application_annotation Sigma delta Gamma head_raw argument na A0 B sA sB codom).
  - exact (ignored, (sA; (sorted_A, box (conj eq_refl relevant)))).
  - exact sorted_B.
  - exact erased_B.
  - exact (proj1 (R.validb_sound _ _ valid_argument)).
  - exact {| A.checked_term := head; A.checked_typing := typed_head;
             A.checked_closes := head_erased |}.
  - exact checked_argument.
Qed.

Lemma expose_function_type_sound delta Gamma head raw result :
  TemplateLNTyping.realizes Sigma delta Gamma ->
  A.annotation Sigma delta Gamma head raw ->
  expose_function_type declarations delta raw = Some result ->
  ∥ A.annotation Sigma delta Gamma head result ∥.
Proof.
  intros realized [source carrier typed erased erased_carrier].
  destruct (annotated_typing_boundary (wfΣ := wfSigma) typed) as [s sorted].
  destruct raw; cbn [expose_function_type expose_function_type_with bind ret id_monad];
    try (intros [= <-]; constructor; exact
      {| A.annotated_term := source; A.annotated_type := carrier;
         A.annotated_typing := typed; A.annotated_term_closes := erased;
         A.annotated_type_closes := erased_carrier |}).
  all: intro reduced;
    destruct (reduce_type_sound _ _ _ _ _ _ realized reduced sorted erased_carrier)
      as [[exposed _ _ converted _ erased_exposed]];
    constructor; refine
      {| A.annotated_term := source; A.annotated_type := exposed;
         A.annotated_term_closes := erased; A.annotated_type_closes := erased_exposed |};
    apply (chain_retype wfSigma
      (chain_cons (s; converted) (chain_nil Sigma Gamma exposed)) typed).
Qed.

Lemma infer_arguments_sound delta Gamma infer_argument arguments :
  TemplateLNTyping.realizes Sigma delta Gamma ->
  (forall raw T, infer_argument raw = Some T ->
    ∥ A.annotation Sigma delta Gamma raw T ∥) ->
  forall head function_type result,
    A.annotation Sigma delta Gamma head function_type ->
    infer_arguments declarations delta infer_argument function_type arguments = Some result ->
    ∥ A.annotation Sigma delta Gamma (L.app head arguments) result ∥.
Proof.
  intros realized sound. induction arguments as [|argument rest IH];
    intros head function_type result head_annotation computed.
  - cbn [infer_arguments infer_arguments_with bind ret id_monad] in computed. inversion computed; subst result.
    destruct head_annotation as [source carrier typed erased type_erased].
    constructor. refine {| A.annotated_term := source; A.annotated_type := carrier;
      A.annotated_typing := typed; A.annotated_type_closes := type_erased |}.
    cbn [L.close L.close_at map]. now rewrite AstUtils.mkApps_nil.
  - cbn [infer_arguments infer_arguments_with bind ret id_monad] in computed.
    fold (expose_function_type declarations delta function_type) in computed.
    fold (same_type declarations delta) in computed.
    fold (infer_arguments declarations delta infer_argument) in computed.
    destruct (R.validb delta argument) eqn:valid; [|discriminate].
    destruct (expose_function_type declarations delta function_type) as [exposed|]
      eqn:exposed_run; [|discriminate].
    destruct (expose_function_type_sound _ _ _ _ _ realized head_annotation exposed_run)
      as [exposed_annotation].
    destruct exposed as [i|x|s|key instance|i instance|i n instance|i n|
      na dom codom|na dom body|na v dom body|g spine|projection receiver]; try discriminate.
    destruct (infer_argument argument) as [actual|] eqn:argument_run; [|discriminate].
    destruct (same_type declarations delta actual dom) eqn:same; [|discriminate].
    destruct (sound _ _ argument_run) as [argument_annotation].
    destruct (application_step _ _ _ _ _ _ _ _ realized exposed_annotation argument_annotation
      valid same) as [applied].
    destruct (IH (L.app head [argument]) _ _ applied computed)
      as [[source carrier typed erased type_erased]].
    constructor.
    refine {| A.annotated_term := source; A.annotated_type := carrier;
      A.annotated_typing := typed; A.annotated_type_closes := type_erased |}.
    rewrite erased. cbn [L.close L.close_at map].
    now rewrite AstUtils.mkApps_app.
Qed.

Local Ltac binder_setup :=
  match goal with
  | [ IH : forall _ _ _ _ _, _,
      Hreal : TemplateLNTyping.realizes _ ?delta ?Gamma,
      Hfresh : C.above ?next ?delta |- context [binder_validb ?delta ?body] ] =>
    destruct (binder_validb delta body) eqn:body_valid; [|discriminate];
    let domain := fresh "domain_term" in
    let s := fresh "domain_sort" in
    match goal with
    | |- context [domain_for declarations delta ?na (inferred ?fuel next delta) ?dom] =>
      destruct (domain_for declarations delta na (inferred fuel next delta) dom)
        as [s|] eqn:domain_run; [|discriminate];
      destruct (domain_for_sound delta Gamma na _ dom s Hreal
        (fun T answer => IH next delta Gamma dom T Hreal Hfresh answer) domain_run)
        as [domain_valid [[domain [[domain_sorted domain_erased] domain_relevant]]]];
      let unused := fresh "unused" in
      assert (unused : ~ In next (C.names delta)) by (now apply C.above_fresh);
      let binder_judgment := fresh "binder_judgment" in
      assert (binder_judgment : lift_typing typing Sigma Gamma (j_vass_s na domain s))
        by exact (tt, (s; (domain_sorted, box (conj eq_refl domain_relevant))));
      let extended := fresh "extended" in
      pose proof (TemplateLNTyping.realizes_assumption Sigma delta Gamma next na dom
        domain s Hreal unused domain_valid domain_erased domain_sorted domain_relevant) as extended;
      let above_extended := fresh "above_extended" in
      pose proof (C.above_push next delta na None dom Hfresh) as above_extended;
      let body_type := fresh "body_type" in
      destruct (inferred fuel (Pos.succ next) (C.Decl next na None dom :: delta)
        (L.instantiate [L.fvar next] body)) as [body_type|] eqn:body_run; [|discriminate];
      let body_annotation := fresh "body_annotation" in
      pose proof (IH _ _ _ _ _ extended above_extended body_run) as body_annotation;
      let scoped := fresh "body_scoped" in let fresh := fresh "body_fresh" in
      destruct (binder_validb_sound _ _ _ Hfresh body_valid) as [scoped fresh]
    end
  end.

Lemma infer_saturated_sound delta Gamma infer_argument head arguments result :
  TemplateLNTyping.realizes Sigma delta Gamma ->
  (forall raw T, infer_argument raw = Some T -> ∥ A.annotation Sigma delta Gamma raw T ∥) ->
  infer_saturated declarations valid_instance delta infer_argument head arguments = Some result ->
  ∥ A.annotation Sigma delta Gamma (L.app head arguments) result ∥.
Proof.
  intros realized sound. unfold infer_saturated, infer_saturated_with; cbn [bind ret id_monad].
  fold (same_type declarations delta).
  set (close := L.close (C.assignment delta)).
  destruct (@direct_saturated declarations (completed_direct_signatures declarations)
    (close head) (length arguments)); [|discriminate].
  set (check_arg := fun raw expected =>
    match R.read delta raw, R.read delta expected with
    | Some argument, Some domain =>
        match infer_argument argument with
        | Some actual => same_type declarations delta actual domain
        | None => false
        end
    | _, _ => false
    end).
  intro answer.
  change (R.then_read (TemplateLNSaturated.infer declarations valid_instance check_arg
    (close head) (map close arguments)) (R.read delta) = Some result) in answer.
  destruct (TemplateLNSaturated.infer declarations valid_instance check_arg
    (close head) (map close arguments)) as [result_type|] eqn:run; [|discriminate].
  destruct (R.read_sound _ _ _ answer) as [_ result_erased].
  assert (check_sound : forall raw, In raw (map close arguments) -> forall A s,
    Sigma ⨾ Gamma ⊢ A : tSort s -> check_arg raw (trans A) = true ->
    ∥ { source : term & (Sigma ⨾ Gamma ⊢ source : A) * (trans source = raw) } ∥).
  { intros raw _ A s sorted. unfold check_arg.
    destruct (R.read delta raw) as [arg|] eqn:arg_read; [|discriminate].
    destruct (R.read delta (trans A)) as [domain|] eqn:domain_read; [|discriminate].
    destruct (infer_argument arg) as [actual|] eqn:arg_run; [|discriminate].
    intro same.
    destruct (R.read_sound _ _ _ arg_read) as [_ arg_erased].
    destruct (R.read_sound _ _ _ domain_read) as [_ domain_erased].
    destruct (sound _ _ arg_run) as [annotation].
    destruct (retype_checked _ _ _ _ _ _ _ realized annotation sorted
      (eq_sym domain_erased) same) as [[source typed erased]].
    constructor. exists source. exact (typed, eq_trans erased arg_erased). }
  pose proof (local := TemplateLNTyping.wellformed_context Sigma delta Gamma realized).
  destruct (TemplateLNSaturated.infer_sound wfSigma declarations translated Gamma local
    check_arg valid_instance instance_sound _ _ _ check_sound run)
    as [[source [carrier [[typed erased] carrier_erased]]]].
  constructor.
  refine {| A.annotated_term := source; A.annotated_type := carrier; A.annotated_typing := typed |}.
  - exact erased.
  - exact (eq_trans carrier_erased (eq_sym result_erased)).
Qed.

Theorem infer_sound fuel next delta Gamma raw result :
  TemplateLNTyping.realizes Sigma delta Gamma -> C.above next delta ->
  inferred fuel next delta raw = Some result ->
  ∥ A.annotation Sigma delta Gamma raw result ∥.
Proof.
  revert next delta Gamma raw result.
  induction fuel as [|fuel IH]; intros next delta Gamma raw result realization above;
    [discriminate|].
  destruct raw as [i|x|s|key instance|i instance|i n instance|i n|
    na dom codom|na dom body|na v dom body|f args|projection argument];
    cbn [infer infer_with bind ret id_monad];
    fold (infer declarations valid_sort valid_instance fuel)
      (domain_for declarations) (expose_sort declarations) (same_type declarations)
      (infer_saturated declarations valid_instance) (infer_arguments declarations);
    try (eapply TemplateLNAtomicInference.infer_sound; eassumption).
  - binder_setup.
    destruct (expose_sort declarations (C.Decl next na None dom :: delta) body_type)
      as [r|] eqn:exposed; [|discriminate].
    intros [= <-]. destruct body_annotation as [annotation].
    destruct (expose_sort_sound _ _ _ _ _ extended annotation exposed) as [[B [sorted_B erased_B]]].
    constructor. eapply (A.product_annotation Sigma delta Gamma next na dom codom domain_term domain_sort r).
    + exact binder_judgment.
    + exact domain_erased.
    + exact unused.
    + exact body_scoped.
    + exact body_fresh.
    + exact {| A.checked_term := B; A.checked_typing := sorted_B; A.checked_closes := erased_B |}.
  - binder_setup.
    intros [= <-]. destruct body_annotation as [[b B typed erased_b erased_B]].
    destruct (annotated_typing_boundary (wfΣ := wfSigma) typed) as [r sorted_B].
    pose proof (A.opened_erasure delta next na None dom body b unused body_scoped body_fresh erased_b)
      as closed_body.
    constructor.
    refine {| A.annotated_term := tLambda na domain_sort r domain_term B b;
              A.annotated_type := tProd na domain_sort r domain_term B;
              A.annotated_typing := type_Lambda Sigma Gamma na domain_term b B
                    domain_sort r binder_judgment sorted_B typed |}.
    + cbn [trans L.close L.close_at]. now rewrite domain_erased, closed_body.
    + cbn [trans L.close L.close_at]. rewrite domain_erased,
        TemplateLNClosing.close_abstract, erased_B, C.assignment_cons.
      reflexivity.
  - destruct (R.validb delta v && binder_validb delta body) eqn:valid; [|discriminate].
    apply Bool.andb_true_iff in valid as [value_valid body_valid].
    destruct (domain_for declarations delta na (inferred fuel next delta) dom) as [s|]
      eqn:domain_run; [|discriminate].
    destruct (inferred fuel next delta v) as [actual|] eqn:value_run; [|discriminate].
    destruct (same_type declarations delta actual dom) eqn:same; [|discriminate].
    destruct (inferred fuel (Pos.succ next) (C.Decl next na (Some v) dom :: delta)
      (L.instantiate [L.fvar next] body)) as [B|] eqn:body_run; [|discriminate].
    intros [= <-].
    destruct (domain_for_sound delta Gamma na _ dom s realization
      (fun T computed => IH next delta Gamma dom T realization above computed) domain_run)
      as [domain_valid [[domain [[domain_sorted domain_erased] domain_relevant]]]].
    destruct (IH next delta Gamma v actual realization above value_run) as [value_annotation].
    destruct (retype_checked _ _ _ _ _ _ _ realization value_annotation domain_sorted domain_erased same)
      as [[a typed_a erased_a]].
    apply R.validb_sound in value_valid.
    assert (unused : ~ In next (C.names delta)) by now apply C.above_fresh.
    destruct (binder_validb_sound _ _ _ above body_valid) as [body_scoped body_fresh].
    pose proof (TemplateLNTyping.realizes_definition Sigma delta Gamma next na v dom
      a domain s realization unused domain_valid value_valid domain_erased erased_a
      domain_sorted domain_relevant typed_a) as extended.
    destruct (IH _ _ _ _ _ extended (C.above_push _ _ _ _ _ above) body_run)
      as [[b carrier typed_b erased_b erased_carrier]].
    destruct (annotated_typing_boundary (wfΣ := wfSigma) typed_b) as [r sorted_carrier].
    constructor.
    eapply (A.let_annotation Sigma delta Gamma next na v dom (L.abstract_at next 0 B)
      body a domain carrier s r).
    + exact (typed_a, (s; (domain_sorted, box (conj eq_refl domain_relevant)))).
    + exact domain_erased.
    + exact erased_a.
    + exact (proj1 value_valid).
    + exact unused.
    + exact body_scoped.
    + exact body_fresh.
    + exact sorted_carrier.
    + rewrite erased_carrier, TemplateLNClosing.close_abstract, C.assignment_cons. reflexivity.
    + exact {| A.checked_term := b; A.checked_typing := typed_b; A.checked_closes := erased_b |}.
  - destruct (infer_saturated declarations valid_instance delta (inferred fuel next delta) f args)
      as [saturated|] eqn:saturated_run.
    { intros [= <-]. eapply infer_saturated_sound; [exact realization| |exact saturated_run].
      intros raw T answer. exact (IH _ _ _ _ _ realization above answer). }
    destruct (inferred fuel next delta f) as [head_type|] eqn:head_run; [|discriminate].
    intro computed.
    destruct (IH _ _ _ _ _ realization above head_run) as [head_annotation].
    eapply infer_arguments_sound; [exact realization| |exact head_annotation|exact computed].
    intros raw T answer. exact (IH _ _ _ _ _ realization above answer).
  - destruct (inferred fuel next delta argument) as [receiver_type|] eqn:receiver_run;
      [|discriminate].
    destruct (reduce_type declarations delta receiver_type) as [exposed|] eqn:reduced;
      [|discriminate].
    unfold R.then_read.
    destruct (direct_projection_result declarations projection
      (L.close (C.assignment delta) argument) (L.close (C.assignment delta) exposed))
      as [raw_type|] eqn:projected; [|discriminate].
    intro read.
    destruct (R.read_sound _ _ _ read) as [_ exact_type].
    destruct (IH _ _ _ _ _ realization above receiver_run)
      as [[receiver carrier typed exact_receiver exact_carrier]].
    destruct (annotated_typing_boundary (wfΣ := wfSigma) typed) as [s sorted].
    destruct (reduce_type_sound _ _ _ _ _ _ realization reduced sorted exact_carrier)
      as [[carrier' _ sorted' converted _ exact_carrier']].
    pose proof (typed' := chain_retype wfSigma
      (chain_cons (s; converted) (chain_nil Sigma Gamma carrier')) typed).
    rewrite <- exact_receiver, <- exact_carrier' in projected.
    destruct (direct_projection_result_sound wfSigma hInj hNorm
      (completed_direct_environment_contract wfSigma declarations translated)
      Gamma projection receiver carrier' s raw_type typed' sorted' projected)
      as [[source [carrier_out [[typed_out exact_source] exact_carrier_out]]]].
    constructor.
    refine {| A.annotated_term := source; A.annotated_type := carrier_out;
      A.annotated_typing := typed_out |}.
    + cbn. now rewrite exact_source, exact_receiver.
    + now rewrite exact_carrier_out, exact_type.
Qed.
Theorem check_sound fuel next delta Gamma raw expected s :
  TemplateLNTyping.realizes Sigma delta Gamma ->
  C.above next delta ->
  check declarations valid_sort valid_instance fuel next delta raw expected = Some s ->
  ∥ { T : term & (Sigma ⨾ Gamma ⊢ T : tSort s) *
      (trans T = L.close (C.assignment delta) expected) *
      A.checked Sigma delta Gamma raw T } ∥.
Proof.
  intros realized above.
  unfold check, check_with; cbn [bind ret id_monad].
  fold (infer declarations valid_sort valid_instance fuel next delta)
    (expose_sort declarations delta) (same_type declarations delta).
  destruct (inferred fuel next delta expected) as [sort_type|] eqn:expected_run;
    [|discriminate].
  destruct (expose_sort declarations delta sort_type) as [r|] eqn:exposed; [|discriminate].
  destruct (inferred fuel next delta raw) as [actual|] eqn:subject_run;
    [|discriminate].
  destruct (same_type declarations delta actual expected) eqn:same; [|discriminate].
  intros [= <-].
  destruct (infer_sound _ _ _ _ _ _ realized above expected_run) as [type_annotation].
  destruct (expose_sort_sound _ _ _ _ _ realized type_annotation exposed) as [[T [sorted erased]]].
  destruct (infer_sound _ _ _ _ _ _ realized above subject_run) as [subject_annotation].
  destruct (retype_checked _ _ _ _ _ _ _ realized subject_annotation sorted erased same)
    as [checked_subject].
  constructor. exists T. exact ((sorted, erased), checked_subject).
Qed.

Theorem infer_in_context_sound fuel next delta Gamma raw result :
  TemplateLNTyping.realizes Sigma delta Gamma -> C.above next delta ->
  infer_in_context declarations valid_sort valid_instance fuel next delta raw = Some result ->
  ∥ { source : term & { carrier : term &
      (Sigma ⨾ Gamma ⊢ source : carrier) *
      (trans source = raw) * (trans carrier = result) }} ∥.
Proof.
  intros realized above. unfold infer_in_context, R.then_read.
  destruct (R.read delta raw) as [subject|] eqn:subject_run; [|discriminate].
  destruct (inferred fuel next delta subject) as [result_type|] eqn:inference_run;
    [|discriminate].
  intros [= <-].
  destruct (R.read_sound _ _ _ subject_run) as [_ erased_subject].
  destruct (infer_sound _ _ _ _ _ _ realized above inference_run)
    as [[source carrier typed erased erased_carrier]].
  constructor. exists source, carrier.
  exact ((typed, eq_trans erased erased_subject), erased_carrier).
Qed.

Theorem check_in_context_sound fuel next delta Gamma raw expected s :
  TemplateLNTyping.realizes Sigma delta Gamma -> C.above next delta ->
  check_in_context declarations valid_sort valid_instance fuel next delta raw expected = Some s ->
  ∥ { source : term & { carrier : term &
      (Sigma ⨾ Gamma ⊢ carrier : tSort s) *
      (Sigma ⨾ Gamma ⊢ source : carrier) *
      (trans source = raw) * (trans carrier = expected) }} ∥.
Proof.
  intros realized above. unfold check_in_context, R.then_read.
  destruct (R.read delta raw) as [subject|] eqn:subject_run; [|discriminate].
  destruct (R.read delta expected) as [expected_type|] eqn:expected_run; [|discriminate].
  intro checked.
  destruct (R.read_sound _ _ _ subject_run) as [_ erased_subject].
  destruct (R.read_sound _ _ _ expected_run) as [_ erased_expected].
  destruct (check_sound _ _ _ _ _ _ _ realized above checked)
    as [[carrier [[sorted erased_carrier] [source typed erased]]]].
  constructor. exists source, carrier.
  exact (((sorted, typed), eq_trans erased erased_subject), eq_trans erased_carrier erased_expected).
Qed.

Theorem infer_template_sound fuel Gamma raw result :
  wf_local Sigma Gamma ->
  infer_template declarations valid_sort valid_instance fuel (trans_local Gamma) raw =
    Some result ->
  ∥ { source : term & { carrier : term &
      (Sigma ⨾ Gamma ⊢ source : carrier) *
      (trans source = raw) * (trans carrier = result) }} ∥.
Proof.
  intros local. unfold infer_template, R.then_read.
  destruct (R.read_context_from (trans_local Gamma)) as [[next delta]|] eqn:context_run;
    [|discriminate].
  intro computed.
  destruct (R.read_context_from_sound _ _ _ context_run) as [ordered [above erased_context]].
  assert (realized : TemplateLNTyping.realizes Sigma delta Gamma).
  { constructor; [exact ordered|symmetry; exact erased_context|exact local]. }
  now apply (infer_in_context_sound fuel next delta Gamma raw result).
Qed.

Theorem check_template_sound fuel Gamma raw expected s :
  wf_local Sigma Gamma ->
  check_template declarations valid_sort valid_instance fuel (trans_local Gamma)
    raw expected = Some s ->
  ∥ { source : term & { carrier : term &
      (Sigma ⨾ Gamma ⊢ carrier : tSort s) *
      (Sigma ⨾ Gamma ⊢ source : carrier) *
      (trans source = raw) * (trans carrier = expected) }} ∥.
Proof.
  intros local. unfold check_template, R.then_read.
  destruct (R.read_context_from (trans_local Gamma)) as [[next delta]|] eqn:context_run;
    [|discriminate].
  intro computed.
  destruct (R.read_context_from_sound _ _ _ context_run) as [ordered [above erased_context]].
  assert (realized : TemplateLNTyping.realizes Sigma delta Gamma).
  { constructor; [exact ordered|symmetry; exact erased_context|exact local]. }
  now apply (check_in_context_sound fuel next delta Gamma raw expected s).
Qed.
End Soundness.

End TemplateLNBinderInference.
