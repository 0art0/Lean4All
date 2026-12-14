(* Distributed under the terms of the MIT license. *)
(** A total, fuelled comparison of two terms for the shortcut layer of the
    locally nameless kernel conversion.  Two terms are judged convertible when
    they are syntactically related by the partial shortcut, when the untyped
    neutral step on them succeeds with its conversion requests answered by this
    comparison one level down, or when a sound weak head evaluator brings them
    to such terms.  The comparison only ever answers [true]; its soundness is
    that of the untyped neutral step and of the evaluator. *)
From Stdlib Require Import List Bool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICGuardSpecification
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction.
From MetaRocq.PCUIC Require PCUICChainCollapse.
From MetaRocq.PCUIC Require Import PCUICWfUniverses.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionSplitNeutrals.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedRelevance UntypedConversionGraph
  UntypedConversionSoundness UntypedLocalSoundness UntypedConversionStepSoundness UntypedNeutralSoundness
  UntypedCaseAssembly UntypedSource OracleWhnfStatement OracleWhnfEvaluator.
From MetaRocq.Template Require Ast.
From Partial Require Import Partial Util PFix.

From MetaRocq.UntypedSafeChecker Require Import OracleWhnfAtoms OracleWhnfApp OracleWhnfSoundness.
From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFreeSoundness TemplateConversionEnvironmentModel.
From MetaRocq.SafeChecker Require TemplateConversionDeltaFreeCaseSoundness.
From MetaRocq.PCUIC Require PCUICConversionChain.

Module TemplateLNSameHeadShortcut.

(** An untyped step tree run with its conversion and neutral requests answered
    by two Boolean judgements: [true] stands for the answer [Some true]; any
    other request, a guard, or a judgement [false], gives no result. *)
Fixpoint answer_tree (conv neutral : Ast.Env.context -> Ast.term -> Ast.term -> bool) {C}
    (tree : orec untyped_request untyped_response C) : option C :=
  match tree with
  | o_ret x => Some x
  | o_grd _ _ => None
  | o_rec q k =>
      match q as q' return (untyped_response q' -> orec untyped_request untyped_response C) -> option C with
      | untyped_conv Γ t u => fun k =>
          if conv Γ t u then answer_tree conv neutral (k (Some true)) else None
      | untyped_neutral Γ t u => fun k =>
          if neutral Γ t u then answer_tree conv neutral (k (Some true)) else None
      | _ => fun _ => None
      end k
  end.

Definition answered_true (r : option (option bool)) : bool :=
  match r with Some (Some true) => true | _ => false end.

Section Comparison.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
  (eval peek : Ast.Env.context -> Ast.term -> option Ast.term).

(** A projection of an application needs a neutral comparison of the
    scrutinees, then of their heads. Leave the arguments to [conv]. *)
Fixpoint neutral_at (conv : Ast.Env.context -> Ast.term -> Ast.term -> bool) (n : nat) Γ t u : bool :=
  match n with
  | 0 => false
  | S m => answered_true (answer_tree conv (neutral_at conv m)
    (Untyped.neutral_step declarations universes Γ t u))
  end.

(** A bundled linear map can expose a projection of an application
    whose function is itself a projection. Allow the neutral comparison
    to reach the common function without unfolding an inner product. *)
Definition neutral_depth := 8.
Definition neutral_with conv := neutral_at conv neutral_depth.

(** Both sides are applications of the same constant to as many arguments. *)
Definition same_spine_head (t u : Ast.term) : bool :=
  match t, u with
  | Ast.tApp (Ast.tConst kn _) xs, Ast.tApp (Ast.tConst kn' _) ys =>
      eqb kn kn' && Nat.eqb (length xs) (length ys)
  | _, _ => false
  end.

(** Both sides evaluated by [ev], then compared syntactically or by the
    neutral step with arguments compared by [cmp]. *)
(** A projected function can expose two lambdas differing only in
    coercions inside their bodies. Reuse the kernel's binder request,
    including its extended context, before reducing the enclosing term. *)
Definition lambda_with (cmp : Ast.Env.context -> Ast.term -> Ast.term -> bool) Γ t u :=
  Ast.isLambda t && Ast.isLambda u &&
  answered_true (answer_tree cmp (fun _ _ _ => false)
    (Untyped.head_step declarations universes Γ t u)).

Definition product_with (cmp : Ast.Env.context -> Ast.term -> Ast.term -> bool) Γ t u :=
  match t,u with
  | Ast.tProd _ _ _, Ast.tProd _ _ _ =>
      answered_true (answer_tree cmp (fun _ _ _ => false)
        (Untyped.head_step declarations universes Γ t u))
  | _, _ => false
  end.

Definition evaluated_compare (ev : Ast.Env.context -> Ast.term -> option Ast.term)
    (cmp : Ast.Env.context -> Ast.term -> Ast.term -> bool) Γ t u : bool :=
  match ev Γ t, ev Γ u with
  | Some w, Some w' => template_partial_shortcut w w' || lambda_with cmp Γ w w' || product_with cmp Γ w w' || neutral_with cmp Γ w w'
  | _, _ => false
  end.

Definition proof_argument Γ t :=
  match Untyped.template_relevance declarations Γ t with
  | Some Irrelevant => true
  | _ => false
  end.

(** Compare the computed domains and codomains of the singleton guard.
    Bound this descent independently of weak-head evaluation. *)
Fixpoint guard_compare ev fuel Γ t u :=
  template_partial_shortcut t u || proof_argument Γ t ||
  match fuel with
  | 0 => false
  | S n => evaluated_compare ev (guard_compare ev n) Γ t u
  end.

(** A dependent match on a proof may compute only after its result type
    agrees with the branch type. Use the smaller evaluator for that
    conversion, and let an inconclusive comparison abort this probe. *)
Definition case_reply ev q : template_response q :=
  match q return template_response q with
  | request_compare Γ _ _ t u =>
      if guard_compare ev 6 Γ t u then Some true else None
  | q => oracle_reply ev q
  end.

Definition guarded_step ev Γ t :=
  let reply := match t with Ast.tCase _ _ _ _ => case_reply ev | _ => oracle_reply ev end in
  match interpret reply (TemplatePartial.whnf_step declarations universes Γ t) with
  | Some answer => answer
  | None => None
  end.

(** A guarded evaluator can visit the same receiver on several paths
    through a bitwise operation. The cache belongs to one evaluator, so the
    declarations, universes, keep predicate and rule are fixed. *)
Definition evaluation_cache : Type := unit.
Definition with_evaluations {A} (run : evaluation_cache -> A) := run tt.
Definition share_evaluation (_ : evaluation_cache) (_ : nat) (_ : Ast.Env.context)
  (_ : Ast.term) (run : unit -> option Ast.term) := run tt.

Fixpoint guarded_rule_cached (cache : evaluation_cache) (keep : kername -> bool)
    (rule : (Ast.Env.context -> Ast.term -> option Ast.term) ->
             Ast.Env.context -> Ast.term -> rule_answer) (fuel : nat) Γ t : option Ast.term :=
  share_evaluation cache fuel Γ t (fun _ =>
  match fuel with
  | 0 => None
  | S fuel =>
      if keep_term keep t then Some t else
      let ev := guarded_rule_cached cache keep rule fuel in
      match guarded_step ev Γ t with
      | Some (Ast.tApp h args as w) =>
          match rule ev Γ w with
          | rule_done result => Some result
          | rule_continue next => ev Γ next
          | rule_none => Some w
          end
      | answer => answer
      end
  end).

(** The modular exponentiation loop compares two projections of a
    word-sized chunk. Keep its application available for congruence
    before expanding the modular multiplications in the chunk. *)
Definition keep_word_chunk (keep : kername -> bool) (kn : kername) :=
  keep kn || String.prefix "[""UInt64"",""powModChunk""]@"%bs kn.2.

Definition guarded_rule_eval keep rule :=
  with_evaluations (fun cache => guarded_rule_cached cache (keep_word_chunk keep) rule).

Definition guarded_eval keep := guarded_rule_eval keep (fun _ _ _ => rule_none).

(** One delta step at the head, as lazy delta reduction takes it: the weak
    head evaluation that unfolds the constant [c] and leaves every other
    constant folded.  It has no sharing hook, so that its answers, which
    stop early, are never replayed for another evaluation. *)
Fixpoint unfold_head (c : kername) (fuel : nat) Γ t : option Ast.term :=
  match fuel with
  | 0 => None
  | S fuel =>
      if keep_term (fun kn => negb (eqb kn c)) t then Some t else
      match interpret (oracle_reply (unfold_head c fuel))
        (TemplatePartial.whnf_step declarations universes Γ t) with
      | Some (Some w) => Some w
      | _ => None
      end
  end.

Definition unfold_head_depth : nat := 16.

Definition spine_constant (t : Ast.term) : option kername :=
  match t with
  | Ast.tApp (Ast.tConst kn _) _ => Some kn
  | _ => None
  end.

Definition delta_priority (kn : kername) : bool * nat :=
  match template_lookup declarations kn with
  | Some (Ast.Env.ConstantDecl cb) => (cb.(Ast.Env.cst_abbrev), cb.(Ast.Env.cst_height))
  | _ => (false, 0)
  end.

Definition prefer_right_delta (left right : bool * nat) : bool :=
  if Bool.eqb (fst left) (fst right) then Nat.ltb (snd left) (snd right) else fst right.

(** Try the higher-priority head first. If that does not bring the
    applications together, try the other head. *)
Definition delta_compare (cmp : Ast.Env.context -> Ast.term -> Ast.term -> bool) Γ t u : bool :=
  match spine_constant t, spine_constant u with
  | Some c, Some d =>
      negb (eqb c d) &&
      (let try_left _ :=
         match unfold_head c unfold_head_depth Γ t with
         | Some w => same_spine_head w u && neutral_with cmp Γ w u
         | None => false
         end in
       let try_right _ :=
         match unfold_head d unfold_head_depth Γ u with
         | Some w => same_spine_head t w && neutral_with cmp Γ t w
         | None => false
         end in
       if prefer_right_delta (delta_priority c) (delta_priority d)
       then try_right tt || try_left tt
       else try_left tt || try_right tt)
  | _, _ => false
  end.

(** Unfold matching abbreviation heads before attempting congruence. *)
Definition abbreviation_compare (cmp : Ast.Env.context -> Ast.term -> Ast.term -> bool) Γ t u : bool :=
  if same_spine_head t u then
    match spine_constant t with
    | Some c =>
        fst (delta_priority c) &&
        evaluated_compare (unfold_head c unfold_head_depth) cmp Γ t u
    | None => false
    end
  else false.

(** A neutral step compares all arguments, including proof fields of
    constructor applications. Use the same relevance test as [conv_step]. *)
(** Arguments are compared syntactically, then structurally up to [fuel]
    nested applications.  For matching heads, try congruence before evaluating even closed
    arguments. If that fails, closed arguments are evaluated by [eval].  When
    [opened] holds, open arguments are compared too: under the same constant
    argument by argument, without unfolding it, as lazy delta does, and
    otherwise after one delta step on either side that brings the heads
    together, or after an evaluation by [peek], meant to keep recursive
    definitions folded so that an open evaluation cannot run a recursion on
    a variable or a large literal. Matching abbreviations are tried before
    these rules when open comparison is enabled. *)
(** Grind compares the denotations of different encodings of the same
    expression. Preserve the outer algebra operations while computing the
    encodings. These names affect scheduling only. *)
Definition algebra_keep (kn : kername) :=
  existsb (fun prefix => String.prefix prefix kn.2)
    ["[""H"%bs; "[""Inv"""%bs; "[""Sub"""%bs; "[""Add"""%bs; "[""Mul"""%bs;
     "[""Neg"""%bs; "[""Nat"",""cast"""%bs; "[""Int"",""cast"""%bs].

Definition grind_argument t :=
  match t with
  | Ast.tApp (Ast.tConst kn _) _ => String.prefix "[""Lean"",""Grind"","%bs kn.2
  | _ => false
  end.

Definition grind_application t :=
  match t with Ast.tApp _ args => existsb grind_argument args | _ => false end.

(** A fresh cache belongs to one comparator. Its two evaluators, algebra
    policy and opening mode are fixed for the entire recursion. *)
Definition argument_cache : Type := unit.
Definition with_arguments {A} (run : argument_cache -> A) := run tt.
Definition share_argument (_ : argument_cache) (_ : nat) (_ : Ast.Env.context)
  (_ _ : Ast.term) (run : unit -> bool) := run tt.

(** A dependent record rebuilt from its projections may be compared with
    a variable. Use the existing untyped step, including its type inference
    and projection checks. Inconclusive or guarded trees yield no evidence. *)
Fixpoint bounded_tree (depth : nat) {C}
    (tree : orec untyped_request untyped_response C) : option C :=
  match depth with
  | 0 => None
  | S n =>
    match tree with
    | o_ret x => Some x
    | o_grd _ _ => None
    | o_rec q k =>
      match bounded_tree n (@Untyped.step declarations universes
              (template_completed_backend declarations universes) q) with
      | Some x => bounded_tree n (k x)
      | None => None
      end
    end
  end.

(** Compare a variable with a possible eta expansion using the bounded
    interpreter. For example, Finset.prod can map either f or (fun i => f i)
    over the underlying multiset. The shape only schedules the check. *)
Definition eta_variable t u :=
  match t,u with
  | Ast.tLambda _ _ _, Ast.tRel _
  | Ast.tRel _, Ast.tLambda _ _ _
  | Ast.tApp (Ast.tConstruct _ _ _) _, Ast.tRel _
  | Ast.tRel _, Ast.tApp (Ast.tConstruct _ _ _) _ => true
  | _, _ => false
  end.

(** A coerced isometry can be compared with the map it packages.
    The kernel's bounded interpreter also handles the projections of
    equivalence and group structures in their arguments. As with eta,
    only a completed affirmative conversion counts as evidence. *)
(** A coerced finset and the original finset can use different
    membership instances. Let the bounded interpreter check the change
    of collection type before evaluating a measure on the set. *)
Definition membership_coercion t u :=
  match t, u with
  | Ast.tApp (Ast.tConst k _) (_ :: Ast.tApp (Ast.tInd i _) _ :: _),
    Ast.tApp (Ast.tConst l _) (_ :: Ast.tApp (Ast.tInd j _) _ :: _) =>
    String.eqb k.2 "[""Membership"",""mem""]@0"%bs && eqb k l &&
    String.eqb i.(inductive_mind).2 "[""Set""]@0"%bs &&
    String.eqb j.(inductive_mind).2 "[""Finset""]@0"%bs
  | _, _ => false
  end.

Definition coercion_pair t u :=
  match t, u with
  | Ast.tApp (Ast.tConst k _) _, Ast.tApp (Ast.tConst _ _) _ =>
      String.prefix "[""Equiv"","%bs k.2 || String.prefix "[""AddCommGroup"","%bs k.2
  | Ast.tApp (Ast.tConst k _) _, Ast.tRel _ =>
      String.prefix "[""LinearIsometry"","%bs k.2
  | _, _ => false
  end.

Definition eta_compare Γ t u :=
  (eta_variable t u || coercion_pair t u || membership_coercion t u) &&
    answered_true (bounded_tree 96 (@Untyped.step declarations universes
      (template_completed_backend declarations universes) (untyped_conv Γ t u))).

(** Use the existing record eta rule on a constructor and a defined
    operation. Infer the record type with the ordinary bounded interpreter.
    Compare fields with the operation folded, so a projection of a map
    update need not evaluate the update. *)
Definition field_reply (cmp : Ast.Env.context -> Ast.term -> Ast.term -> bool)
    (q : untyped_request) : option (untyped_response q) :=
  match q as q' return option (untyped_response q') with
  | untyped_conv Γ x y => if cmp Γ x y then Some (Some true) else None
  | other => bounded_tree 96 (@Untyped.step declarations universes
      (template_completed_backend declarations universes) other)
  end.

Fixpoint field_tree cmp {C} (tree : orec untyped_request untyped_response C) : option C :=
  match tree with
  | o_ret x => Some x
  | o_grd _ _ => None
  | o_rec q k => match field_reply cmp q with
    | Some x => field_tree cmp (k x)
    | None => None
    end
  end.

Definition record_operation (t u : Ast.term) :=
  match t,u with
  | Ast.tApp (Ast.tConstruct _ _ _) _, Ast.tApp (Ast.tConst k _) _
  | Ast.tApp (Ast.tConst k _) _, Ast.tApp (Ast.tConstruct _ _ _) _ => Some k
  | _, _ => None
  end.

Definition field_compare cmp Γ t u :=
  match record_operation t u with
  | Some k =>
    let ev := guarded_eval (fun c => eqb c k) 100 in
    answered_true (field_tree (fun Δ x y => proof_argument Δ x || evaluated_compare ev cmp Δ x y)
      (Untyped.head_step declarations universes Γ t u))
  | None => false
  end.

Fixpoint argument_compare_cached (cache : argument_cache) (retry : bool) (algebra : bool) (opened : bool) (depth fuel : nat) Γ t u {struct depth} : bool :=
  match depth with
  | 0 => template_partial_shortcut t u || proof_argument Γ t || eta_compare Γ t u
  | S depth =>
  share_argument cache fuel Γ t u (fun _ =>
  template_partial_shortcut t u ||
  (proof_argument Γ t || (eta_compare Γ t u || match fuel with
  | 0 => false
  | S fuel =>
      field_compare (argument_compare_cached cache retry algebra opened depth fuel) Γ t u || (
      (algebra && opened && negb (same_spine_head t u) &&
        evaluated_compare (guarded_eval algebra_keep 96) (argument_compare_cached cache retry algebra opened depth fuel) Γ t u) ||
      (opened && abbreviation_compare (argument_compare_cached cache retry algebra opened depth fuel) Γ t u) ||
      (opened && same_spine_head t u && neutral_with (argument_compare_cached cache retry algebra opened depth fuel) Γ t u) ||
      if Ast.closedn 0 t && Ast.closedn 0 u then evaluated_compare eval (argument_compare_cached cache retry algebra opened depth fuel) Γ t u
      else if negb opened then false
      else
        (* Once congruence has already failed, a short retry handles
           coercion instances without recursively unfolding entire lists.
           A norm on a function space can require several more projections.
           For that probe the original depth and fuel still bound the search. *)
        let fuel := if negb retry && same_spine_head t u then Nat.min 4 fuel else fuel in
        delta_compare (argument_compare_cached cache retry algebra opened depth fuel) Γ t u ||
        evaluated_compare peek (argument_compare_cached cache retry algebra opened depth fuel) Γ t u)
  end)))
  end.

Definition argument_compare_with retry algebra opened :=
  with_arguments (fun cache fuel => argument_compare_cached cache retry algebra opened fuel fuel).

Definition argument_compare := argument_compare_with false false.

(** A machine-word expression can reduce to a constructor with an
    unevaluated field. For example, taking a signed remainder may still
    leave a natural-number computation inside [Int.ofNat]. Use the carrier
    only to schedule the probe. The evaluator and congruence supply all
    conversion evidence, even for an unrelated declaration with this name. *)
Definition scalar_name (ind : inductive) :=
  existsb (String.eqb ind.(inductive_mind).2)
    ["[""Nat""]@0"%bs; "[""Int""]@0"%bs; "[""Fin""]@0"%bs; "[""BitVec""]@0"%bs;
     "[""Int8""]@0"%bs; "[""Int16""]@0"%bs; "[""Int32""]@0"%bs; "[""Int64""]@0"%bs;
     "[""UInt8""]@0"%bs; "[""UInt16""]@0"%bs; "[""UInt32""]@0"%bs; "[""UInt64""]@0"%bs;
     "[""ISize""]@0"%bs; "[""USize""]@0"%bs].

Definition scalar_arguments (args : list Ast.term) :=
  match args with
  | Ast.tInd ind _ :: _ | Ast.tApp (Ast.tInd ind _) _ :: _ => scalar_name ind
  | _ => false
  end.

Definition scalar_pair (t u : Ast.term) : option kername :=
  match t, u with
  | Ast.tApp (Ast.tConst kn _) xs, Ast.tApp (Ast.tConst _ _) ys =>
      if (scalar_arguments xs || scalar_arguments ys) && Ast.closedn 0 t && Ast.closedn 0 u
      then Some kn else None
  | _, _ => None
  end.

(** A closed arithmetic expression may expose a constructor whose field
    still needs computation, e.g. [2 ^ 16] versus [Nat.succ (toNat x)].
    As in the fast checker's comparison after weak-head reduction, compare
    the fields before asking the kernel to reduce the entire expression. *)
Definition constructor_pair (t u : Ast.term) :=
  match t, u with
  | Ast.tApp (Ast.tConstruct _ _ _) _, Ast.tApp (Ast.tConst _ _) _
  | Ast.tApp (Ast.tConst _ _) _, Ast.tApp (Ast.tConstruct _ _ _) _ =>
      Ast.closedn 0 t && Ast.closedn 0 u
  | _, _ => false
  end.

(** After the syntactic fast path, try matching abbreviations before
    comparing arguments. The arithmetic shortcut validates any positive
    result before returning it to the LN converter. *)
Definition spine_compare (fuel : nat) Γ t u : bool :=
  let cmp := argument_compare (same_spine_head t u) fuel in
  template_partial_shortcut t u ||
    (abbreviation_compare cmp Γ t u || neutral_with cmp Γ t u ||
     ((constructor_pair t u || match scalar_pair t u with Some _ => true | None => false end)
      && evaluated_compare eval cmp Γ t u)).
End Comparison.

(** Folding policy of the open evaluation: a constant is unfolded only when
    its body, under its abstractions, is not a fixpoint; axioms, recursors
    and recursive definitions stay folded. *)
Fixpoint under_abstractions (t : Ast.term) : Ast.term :=
  match t with
  | Ast.tLambda _ _ body => under_abstractions body
  | _ => t
  end.

Definition recursive_body (t : Ast.term) : bool :=
  match under_abstractions t with
  | Ast.tFix _ _ | Ast.tApp (Ast.tFix _ _) _ => true
  | _ => false
  end.

Definition lazy_keep (declarations : Ast.Env.global_declarations) (kn : kername) : bool :=
  match template_lookup declarations kn with
  | Some (Ast.Env.ConstantDecl body) =>
      match body.(Ast.Env.cst_body) with
      | Some b => recursive_body b
      | None => true
      end
  | _ => true
  end.

Definition lazy_rule : (Ast.Env.context -> Ast.term -> option Ast.term) ->
    Ast.Env.context -> Ast.term -> rule_answer :=
  fun _ _ _ => rule_none.

(** The weak head evaluation that leaves the constants of [keep] folded and
    applies no rule. Like [unfold_head] it has no sharing hook: the
    sharing hook of [evaluator] is keyed by the rule in force but not by
    the constants left folded, so an answer that stops at a folded
    recursor would otherwise be replayed for the full evaluation. *)
Fixpoint quiet_evaluator declarations universes (keep : kername -> bool) (fuel : nat) Γ t
    : option Ast.term :=
  match fuel with
  | 0 => None
  | S fuel =>
      if keep_term keep t then Some t else
      match interpret (oracle_reply (quiet_evaluator declarations universes keep fuel))
        (TemplatePartial.whnf_step declarations universes Γ t) with
      | Some (Some w) => Some w
      | _ => None
      end
  end.

(** The open evaluation: weak head evaluation of depth [fuel] that leaves
    the constants of [folded] and recursive definitions folded. *)
Definition lazy_eval declarations universes (folded : kername -> bool) fuel :=
  quiet_evaluator declarations universes (fun kn => folded kn || lazy_keep declarations kn) fuel.

(** A substitution under a relation can leave [(fun x => R ... x ...) a]
    opposite [R ... b ...]. Keep every constant folded while exposing the
    application. Only its arguments may need computation, for example to
    compare [n + 1] with [Nat.succ n] inside a factorial. *)
Definition beta_spine (t u : Ast.term) : option kername :=
  match t, u with
  | Ast.tApp (Ast.tLambda _ _ body) [_], Ast.tApp (Ast.tConst kn _) _ =>
      if same_spine_head body u then Some kn else None
  | _, _ => None
  end.

(** A reduced recursor can leave two applications of a lambda whose
    first argument is the motive. Expose both beta spines before computing
    with the selected branches. The domain nominates a module only. *)
Definition motive_domain t :=
  match t with
  | Ast.tApp (Ast.tLambda _ (Ast.tProd _ (Ast.tInd i _) _) _)
      (Ast.tLambda _ _ _ :: _ :: _) => Some i
  | _ => None
  end.

Definition beta_pair t u :=
  match motive_domain t, motive_domain u with
  | Some i, Some j => if eqb i j then Some i.(inductive_mind) else None
  | _, _ => match beta_spine t u with Some kn => Some kn | None => beta_spine u t end
  end.

(** For a coercion applied to a structure containing a function, try
    exposing that function with its head still folded. Only nominate if a
    lambda stored in an argument has the other application's head and
    arity. The search inspects at most two levels of application arguments. *)
Definition stores_spine t a :=
  match a with
  | Ast.tLambda _ _ body => same_spine_head t body
  | _ => false
  end.

Definition projected_spine t u :=
  match t, u with
  | Ast.tApp (Ast.tConst kn _) _, Ast.tApp (Ast.tConst other _) args =>
      if negb (eqb kn other) && existsb (fun a =>
        match a with
        | Ast.tApp _ fields => existsb (stores_spine t) fields
        | _ => false
        end) args
      then Some kn else None
  | _, _ => None
  end.

Definition projected_pair t u :=
  match projected_spine t u with
  | Some kn => Some kn
  | None => projected_spine u t
  end.

(** Recognize the result of an open word operation from its declared
    type, including a type parameter supplied on the spine. This only
    schedules comparison. It is not evidence that the operands are typed. *)
(** Distinct instance projections can expose the same record. Inspect the
    declared result only to schedule a comparison. The indices may depend
    on arguments, so matching family names cannot establish conversion. *)
Fixpoint shortcut_codomain (arity : nat) (type : Ast.term) : option Ast.term :=
  match arity, type with
  | 0, _ => Some type
  | S arity, Ast.tProd _ _ body => shortcut_codomain arity body
  | _, _ => None
  end.

Definition applied_family declarations kn (args : list Ast.term) : option inductive :=
  match template_lookup declarations kn with
  | Some (Ast.Env.ConstantDecl body) =>
      match shortcut_codomain (length args) body.(Ast.Env.cst_type) with
      | Some (Ast.tApp (Ast.tInd ind _) _) => Some ind
      | _ => None
      end
  | _ => None
  end.

Definition common_family declarations t u : option kername :=
  match t, u with
  | Ast.tApp (Ast.tConst k _) xs, Ast.tApp (Ast.tConst l _) ys =>
      if eqb k l then None else
      match applied_family declarations k xs, applied_family declarations l ys with
      | Some i, Some j => if eqb i j then Some k else None
      | _, _ => None
      end
  | _, _ => None
  end.

Definition family_compare declarations universes eval fuel Γ t u :=
  match common_family declarations t u with
  | Some _ =>
      let probe := guarded_eval declarations universes (fun _ => false) 64 in
      evaluated_compare declarations universes probe
        (argument_compare declarations universes eval probe true fuel) Γ t u
  | None => false
  end.

(** Shared by the arithmetic scheduler and the head comparator. A
    result type can refer to a carrier supplied as an earlier argument. *)
Definition arithmetic_native_execution_name (key : kername) :=
 let name := snd key in
 existsb (fun n => String.prefix n name)
 ["[""Nat""]@"%bs; "[""Bool""]@"%bs; "[""UInt8""]@"%bs;
  "[""UInt16""]@"%bs; "[""UInt32""]@"%bs; "[""UInt64""]@"%bs;
  "[""USize""]@"%bs; "[""BitVec""]@"%bs; "[""Fin""]@"%bs;
  "[""Char""]@"%bs; "[""String""]@"%bs].
Definition arithmetic_native_execution_carrier raw :=
 match fst (AstUtils.decompose_app raw) with
 | Ast.tInd ind _ => arithmetic_native_execution_name ind.(inductive_mind)
 | Ast.tConst key _ => arithmetic_native_execution_name key
 | _ => false end.
Fixpoint arithmetic_native_execution_result bindings ty args :=
 match ty,args with
 | Ast.tProd _ _ body, arg :: rest =>
   arithmetic_native_execution_result (arg :: bindings) body rest
 | Ast.tRel n, _ =>
   match nth_error bindings n with
   | Some raw => arithmetic_native_execution_carrier raw | None => false end
 | _, _ => arithmetic_native_execution_carrier ty end.

Definition native_application declarations t :=
  match t with
  | Ast.tApp (Ast.tConst kn _) args =>
      match template_lookup declarations kn with
      | Some (Ast.Env.ConstantDecl body) =>
          arithmetic_native_execution_result [] body.(Ast.Env.cst_type) args
      | _ => false
      end
  | _ => false
  end.

Definition native_pair declarations t u :=
  native_application declarations t && native_application declarations u.

(** Compare arguments before expanding shifts and masks. For different
    heads, try exposing just one definition, as in a word getter applied to
    a value whose other spelling already exposes the underlying bits. *)
Definition native_compare declarations universes eval fuel Γ t u :=
  let cmp := argument_compare declarations universes eval
    (quiet_evaluator declarations universes (fun _ => false) 64) true fuel in
  if same_spine_head t u then neutral_with declarations universes cmp Γ t u
  else delta_compare declarations universes cmp Γ t u.

Definition grind_compare declarations universes eval fuel Γ t u :=
  (grind_application t || grind_application u) &&
  neutral_with declarations universes
    (argument_compare_with declarations universes eval
      (quiet_evaluator declarations universes (fun _ => false) 64) false true true fuel) Γ t u.

(** A shift can take its count as a BitVec or a Nat. Compare both
    implementations at the common BitVec operation, before unfolding
    the representation into modular arithmetic. *)
Definition shift_application t :=
  match t with
  | Ast.tApp (Ast.tConst kn _) _ =>
    String.prefix "[""HShiftLeft"","%bs kn.2 || String.prefix "[""HShiftRight"","%bs kn.2
  | _ => false
  end.

Definition keep_shift (kn : kername) :=
  String.prefix "[""BitVec"",""shiftLeft""]@"%bs kn.2 ||
  String.prefix "[""BitVec"",""ushiftRight""]@"%bs kn.2.

Definition shift_compare declarations universes eval fuel Γ t u :=
  (shift_application t || shift_application u) &&
  evaluated_compare declarations universes
    (quiet_evaluator declarations universes keep_shift 64)
    (argument_compare declarations universes eval
      (quiet_evaluator declarations universes (fun _ => false) 64) true fuel) Γ t u.

(** Narrowing a word and widening it again can be expressed as a
    remainder. Keep Nat.mod folded so conversion compares its arguments
    before it tries to expand the division algorithm on an open input. *)
Definition remainder_application t :=
  match t with
  | Ast.tApp (Ast.tConst kn _) _ => String.prefix "[""HMod"",""hMod""]@"%bs kn.2
  | _ => false
  end.

Definition keep_remainder (kn : kername) := String.prefix "[""Nat"",""mod""]@"%bs kn.2.

Definition scalar_operation t u :=
  match t,u with
  | Ast.tApp (Ast.tConstruct i _ _) _, Ast.tApp (Ast.tConst _ _) _
  | Ast.tApp (Ast.tConst _ _) _, Ast.tApp (Ast.tConstruct i _ _) _ =>
    if scalar_name i then Some i else None
  | _, _ => None
  end.

Definition remainder_compare declarations universes eval fuel Γ t u :=
  let probe := guarded_eval declarations universes keep_remainder 64 in
  ((match scalar_operation t u with Some _ => true | None => false end) ||
   ((remainder_application t || remainder_application u) && negb (same_spine_head t u))) &&
  evaluated_compare declarations universes probe
    (argument_compare declarations universes eval probe true fuel) Γ t u.

(** A getter can hide another native operation behind several projections.
    Stop at the operation visible on the opposite side and compare its
    arguments before reducing the implementation of the operation itself. *)
Definition compare_at_head declarations universes eval fuel Γ t u kn :=
  let probe := guarded_eval declarations universes (fun k => eqb k kn) 64 in
  evaluated_compare declarations universes probe
    (argument_compare declarations universes eval probe true fuel) Γ t u.

Definition native_getter_compare declarations universes eval fuel Γ t u :=
  match spine_constant t, spine_constant u with
  | Some left_head, Some right_head =>
      negb (eqb left_head right_head) && native_pair declarations t u &&
      (compare_at_head declarations universes eval fuel Γ t u left_head ||
       compare_at_head declarations universes eval fuel Γ t u right_head)
  | _, _ => false
  end.

(** Machine arithmetic appears under both overloaded operators and the
    projections of machine words. Omega also produces equalities against
    an interpretation of a linear combination. These names only schedule
    an attempt. A successful answer still requires a conversion proof. *)
(** A Boolean case split can select an arithmetic branch containing
    a recursive bitwise operation. Compare at the recursor first. *)
Definition integer_operation (kn : kername) :=
  (* A signed sum of products can reduce to a negative numeral. *)
  String.eqb kn.2 "[""Int"",""add""]@0"%bs ||
  String.eqb kn.2 "[""Bool"",""rec""]@0"%bs ||
  existsb (fun prefix => String.prefix prefix kn.2)
    ["[""Int8"","%bs; "[""Int16"","%bs; "[""Int32"","%bs; "[""Int64"","%bs;
     "[""UInt8"","%bs; "[""UInt16"","%bs; "[""UInt32"","%bs; "[""UInt64"","%bs;
     "[""ISize"","%bs; "[""USize"","%bs; "[""BitVec"","%bs; "[""Fin"","%bs;
     "[""Int"",""Internal"",""Linear"","%bs; "[""Lean"",""Omega"","%bs].

Definition integer_head t :=
  match t with
  | Ast.tConst kn _ | Ast.tApp (Ast.tConst kn _) _ => Some kn
  | _ => None
  end.

(** Range enumeration uses a dependent conditional on one side and
    either the range method or the nondependent conditional on the other. *)
Definition range_conditional (l r : kername) :=
  String.prefix "[""dite""]@"%bs l.2 &&
    (String.prefix "[""Std"",""PRange"","%bs r.2 || String.prefix "[""ite""]@"%bs r.2).

(** Hash container operations also expose machine arithmetic, through
    bucket indices. Keep an operand folded before reducing the hash. *)
Definition hash_operation (kn : kername) :=
  existsb (fun prefix => String.prefix prefix kn.2)
    ["[""Std"",""DHashMap"","%bs; "[""Std"",""HashMap"","%bs; "[""Std"",""HashSet"","%bs].

(** Expose a character successor or a range bound only up to the
    corresponding operation on the ordinal. Subtraction of a reflected
    polynomial likewise benefits from comparison before expansion. *)
Definition guarded_bound t :=
  match t with
  | Ast.tApp (Ast.tConst k _) args =>
      existsb (String.eqb k.2)
        ["[""Char"",""succ?""]@0"%bs; "[""Char"",""pred?""]@0"%bs;
         "[""Std"",""Rxi"",""HasSize"",""size""]@0"%bs;
         "[""Std"",""Rxc"",""HasSize"",""size""]@0"%bs;
         "[""Std"",""Rxo"",""HasSize"",""size""]@0"%bs] ||
      (String.eqb k.2 "[""HSub"",""hSub""]@0"%bs &&
       existsb (fun arg => match spine_constant arg with
        | Some op => String.prefix "[""Int"",""Internal"",""Linear"","%bs op.2
        | None => false end) args)
  | _ => false
  end.

Definition guarded_pair t u :=
  match integer_head t, integer_head u with
  | Some l, Some r =>
      if (Ast.isApp t || Ast.isApp u) &&
         (integer_operation l || integer_operation r || hash_operation l || hash_operation r ||
          range_conditional l r || range_conditional r l || guarded_bound t || guarded_bound u)
      then Some l else None
  | Some k, None | None, Some k =>
      (* Integer certificates compare a polynomial constructor with the
         result of combining two reflected polynomials. *)
      match t,u with
      | Ast.tApp (Ast.tConstruct _ _ _) _, Ast.tApp (Ast.tConst _ _) _
      | Ast.tApp (Ast.tConst _ _) _, Ast.tApp (Ast.tConstruct _ _ _) _ =>
          if String.prefix "[""Int"",""Internal"",""Linear"","%bs k.2 then Some k else None
      | _, _ => None
      end
  | None, None => None
  end.

(** A width cast on an appended bit vector exposes the same disjunction
    of shifted fields as the append itself. Compare the operands of
    [Nat.lor] before its bitwise recursion expands an open character.
    The key only selects a stopping point for [compare_at_head]. *)
Definition append_cast_head t u : option kername :=
  match spine_constant t, spine_constant u with
  | Some l, Some r =>
      let is_append := fun k : kername => String.eqb k.2 "[""HAppend"",""hAppend""]@0"%bs in
      let is_cast := fun k : kername => String.eqb k.2 "[""BitVec"",""cast""]@0"%bs in
      if is_append l && is_cast r then Some (l.1, "[""Nat"",""lor""]@0"%bs)
      else if is_append r && is_cast l then Some (r.1, "[""Nat"",""lor""]@0"%bs)
      else None
  | _, _ => None
  end.

Definition guarded_compare declarations universes eval fuel Γ t u :=
  match guarded_pair t u with
  | Some _ =>
      let at_operand x :=
        match spine_constant x with
        | Some kn => compare_at_head declarations universes eval fuel Γ t u kn
        | None => false
        end in
      at_operand t || at_operand u ||
      (match append_cast_head t u with
       | Some kn => compare_at_head declarations universes eval fuel Γ t u kn
       | None => false end) ||
      evaluated_compare declarations universes eval
        (argument_compare declarations universes eval eval true fuel) Γ t u
  | None => false
  end.

(** Meet at a shared operation before unfolding its fixpoint on an
    open exponent or expanding a multiset product into a fold. *)
Definition keep_spine_operation (kn : kername) :=
  String.eqb kn.2 "[""npowRec""]@0"%bs ||
  String.eqb kn.2 "[""Multiset"",""prod""]@0"%bs.

Definition guarded_spine_compare declarations universes eval fuel Γ t u :=
  same_spine_head t u &&
    neutral_with declarations universes
      (argument_compare declarations universes eval
        (guarded_eval declarations universes keep_spine_operation 64) true fuel) Γ t u.

(** Both singleton construction and insertion pass through the same
    raw map operation. Preserve that application while exposing the
    wrappers, before computing hashes or indexing buckets. *)
Definition ext_hash_call t :=
  match spine_constant t with
  | Some k => String.prefix "[""Std"",""ExtDHashMap"","%bs k.2
  | None => false
  end.

Definition keep_map_insert (k : kername) :=
  String.eqb k.2 "[""Std"",""DHashMap"",""Internal"",""Raw₀"",""insert""]@0"%bs.

(** A reflected linear expression and its denotation can expose the same
    arithmetic tree. Compare the operands before evaluating large literals
    inside open subtractions. *)
Definition linear_call t :=
  match spine_constant t with
  | Some k => String.prefix "[""Nat"",""Internal"",""Linear"","%bs k.2 ||
              String.prefix "[""Int"",""Internal"",""Linear"","%bs k.2
  | None => false
  end.

Definition keep_linear_operation (k : kername) :=
  existsb (String.eqb k.2)
    ["[""Nat"",""add""]@0"%bs; "[""Nat"",""sub""]@0"%bs; "[""Nat"",""mul""]@0"%bs].

Definition operation_compare declarations universes eval fuel Γ t u :=
  let map_call := ext_hash_call t || ext_hash_call u in
  let keep := if map_call then keep_map_insert else keep_linear_operation in
  let ev := guarded_eval declarations universes keep 64 in
  (map_call || linear_call t || linear_call u) &&
  evaluated_compare declarations universes ev
    (argument_compare declarations universes eval ev true fuel) Γ t u.

(** Well-founded equations wrap the decreasing argument or its fields in
    [wfParam]. Expose those wrappers and the dependent pair projections
    while keeping operations on the fields (in particular hashes) folded.
    The guarded evaluator still reads the actual definitions. *)
Definition keep_projection_operation (k : kername) :=
  negb (String.prefix "[""wfParam""]@"%bs k.2 ||
        String.prefix "[""PSigma"",""fst""]@"%bs k.2 ||
        String.prefix "[""PSigma"",""snd""]@"%bs k.2).

(** A projection of a big integer can compare a named local result
    against the loop that computed it. Compare their arguments with
    loop heads still folded, as for projections of explicit records. *)
Definition compare_folded_fields t u :=
  match t, u with
  | Ast.tProj _ _, Ast.tProj _ _ => true
  | Ast.tApp (Ast.tConst k _) _, Ast.tApp (Ast.tConst l _) _ =>
      String.prefix "[""Lean"",""Runtime"",""Big"","%bs k.2 && eqb k l
  | _, _ => false
  end.

(** A word loop can leave a local conditional on one side and
    an applied branch on the other. Expose beta and zeta redexes
    while keeping the conditional and the word projection folded. *)
Definition word_conditional (k : kername) :=
  String.prefix "[""ite""]@"%bs k.2 || String.prefix "[""dite""]@"%bs k.2.

Definition word_projection (k : kername) :=
  String.eqb "[""UInt64"",""toNat""]@0"%bs k.2.

Definition word_binding t :=
  match t with
  | Ast.tLetIn _ (Ast.tApp (Ast.tConst k _) (Ast.tInd i _ :: _)) _ _ =>
      if word_conditional k && String.eqb i.(inductive_mind).2 "[""UInt64""]@0"%bs
      then Some k else None
  | _ => None
  end.

Definition word_pair t u :=
  match t, u with
  | Ast.tApp (Ast.tConst k _) _, Ast.tApp (Ast.tLambda _ _ _) _ =>
      if word_projection k then Some k else None
  | _, _ => match word_binding t with Some k => Some k | None => word_binding u end
  end.

(** A mutual equation can select a branch on a known sum before both
    sides reach the same matcher. Keep the matcher and calls under its
    branch lambdas folded while comparing the supplied arguments. *)
Definition sum_branch t : option kername :=
  match t with
  | Ast.tApp (Ast.tConst k _) (_ :: _ :: _ :: Ast.tApp (Ast.tConstruct i _ _) _ :: _) =>
      if String.prefix "[""PSum"",""casesOn""]@"%bs k.2 &&
         String.eqb i.(inductive_mind).2 "[""PSum""]@0"%bs
      then Some k else None
  | _ => None
  end.

(** A generated matcher can carry a [wfParam] alias as one of its
    direct arguments. Compare such calls with their shared head folded.
    The probe still validates the original arguments on both sides. *)
Definition wrapped_parameter t :=
  match t with
  | Ast.tApp (Ast.tConst k _) _ => String.eqb k.2 "[""wfParam""]@0"%bs
  | _ => false
  end.

(** A state transformer can expose matching binds in the identity
    monad. Compare their continuations with the monadic operations
    still folded, before opening recursive computations in each branch. *)
Definition identity_bind t :=
  match t with
  | Ast.tApp (Ast.tConst k _) (Ast.tConst m _ :: _) =>
      String.eqb k.2 "[""Bind"",""bind""]@0"%bs && String.eqb m.2 "[""Id""]@0"%bs
  | _ => false
  end.

Definition keep_bind_operation (k : kername) :=
  existsb (String.eqb k.2)
    ["[""Bind"",""bind""]@0"%bs; "[""dite""]@0"%bs; "[""ite""]@0"%bs;
     "[""Pure"",""pure""]@0"%bs; "[""MonadState"",""get""]@0"%bs].

(** Compare the maps in matching radii before unfolding the supremum
    defining convergence. The guarded evaluator can still expose all
    coercions in the maps. *)
Definition series_radius (k : kername) :=
  String.eqb k.2 "[""FormalMultilinearSeries"",""radius""]@0"%bs.

Definition radius_pair t u :=
  match t, u with
  | Ast.tApp (Ast.tConst k _) _, Ast.tApp (Ast.tConst l _) _ =>
      series_radius k && eqb k l
  | _, _ => false
  end.

(** A sparse syntax match can cross several nested discrimination
    trees before selecting a branch. Restrict the longer evaluator to a
    visible constructor and keep the original operands for validation. *)
Definition syntax_branch t : option kername :=
  match t with
  | Ast.tApp (Ast.tConst k _) (_ :: Ast.tApp (Ast.tConstruct i _ _) _ :: _) =>
      if String.prefix "[""_private"","%bs k.2 &&
         String.eqb i.(inductive_mind).2 "[""Lean"",""Syntax""]@0"%bs
      then Some k else None
  | _ => None
  end.

(** Keep the conditional folded while comparing the two branches of
    a norm defined by cases on the exponent. The type of the exponent
    only schedules the comparison. *)
Definition conditional_name (k : kername) :=
  String.eqb k.2 "[""ite""]@0"%bs.

Definition exponent_branch t u :=
  match t, u with
  | Ast.tApp (Ast.tConst k _) (_ :: Ast.tApp (Ast.tInd i _) (Ast.tConst ty _ :: _) :: _),
    Ast.tApp (Ast.tConst l _) _ =>
    conditional_name k && eqb k l &&
    String.eqb i.(inductive_mind).2 "[""Eq""]@0"%bs &&
    String.eqb ty.2 "[""ENNReal""]@0"%bs
  | _, _ => false
  end.

(** Compare the parser with its exposed conditional before evaluating
    the byte lookup on the concatenation. *)
Definition byte_branch t u :=
  match t, u with
  | Ast.tApp (Ast.tConst k _) (Ast.tInd i _ :: _), Ast.tApp (Ast.tConst l _) _ =>
    conditional_name k &&
    String.eqb i.(inductive_mind).2 "[""ByteArray"",""Internal"",""FirstByte""]@0"%bs &&
    String.eqb l.2 "[""ByteArray"",""Internal"",""parseFirstByte""]@0"%bs
  | _, _ => false
  end.

(** Comparing the arguments of these projections and predicates can
    avoid expanding an eigenbasis or a family of measurable sets. *)
Definition eigenvalue_name (k : kername) :=
  String.eqb k.2 "[""Module"",""End"",""Eigenvalues"",""val""]@0"%bs.

Definition measurable_name (k : kername) :=
  String.eqb k.2 "[""MeasureTheory"",""AEStronglyMeasurable""]@0"%bs.

Definition matching_calls (select : kername -> bool) t u :=
  match t, u with
  | Ast.tApp (Ast.tConst k _) _, Ast.tApp (Ast.tConst l _) _ =>
    select k && eqb k l
  | _, _ => false
  end.

(** Restrict the folded comparison to a measure applied to a set,
    or to the semiring and polynomial operations over a tensor product.
    The kernel still validates both operands of every successful probe. *)
Definition measure_application t :=
  match t with
  | Ast.tApp (Ast.tConst k _) (Ast.tApp (Ast.tInd i _) _ :: _) =>
    String.eqb k.2 "[""DFunLike"",""coe""]@0"%bs &&
    String.eqb i.(inductive_mind).2 "[""MeasureTheory"",""Measure""]@0"%bs
  | _ => false
  end.

Definition tensor_type t :=
  match t with
  | Ast.tApp (Ast.tConst k _) _ => String.eqb k.2 "[""TensorProduct""]@0"%bs
  | _ => false
  end.

(** Compare additive maps into a tensor product before evaluating
    the quotient lift on their arguments. The two presentations of the
    source can otherwise expose the full free monoid relation. *)
Definition tensor_hom_application t :=
  match t with
  | Ast.tApp (Ast.tConst k _) (Ast.tApp (Ast.tInd i _) (_ :: target :: _) :: _) =>
      String.eqb k.2 "[""DFunLike"",""coe""]@0"%bs &&
      String.eqb i.(inductive_mind).2 "[""AddMonoidHom""]@0"%bs &&
      tensor_type target
  | _ => false
  end.

Definition tensor_operation t u :=
  match t, u with
  | Ast.tApp (Ast.tConst k _) (x :: y :: _), Ast.tApp (Ast.tConst l _) _ =>
    eqb k l &&
    (String.eqb k.2 "[""Algebra"",""TensorProduct"",""instSemiring""]@0"%bs ||
     String.eqb k.2 "[""Polynomial"",""map""]@0"%bs && tensor_type y ||
     String.eqb k.2 "[""HMul"",""hMul""]@0"%bs &&
       match x with
       | Ast.tApp (Ast.tConst p _) (z :: _) =>
           String.eqb p.2 "[""Polynomial""]@0"%bs && tensor_type z
       | _ => false
       end)
  | _, _ => false
  end.

(** Fold membership before comparing the basis range or the support
    of a polynomial. Expanding it first traverses the list underneath
    each multiset and the proofs of permutation invariance. *)
Definition membership_call t :=
  match spine_constant t with
  | Some k => String.eqb k.2 "[""Membership"",""mem""]@0"%bs
  | None => false
  end.

(** A coerced endomorphism or equivalence of Euclidean spaces can
    expose the norm of an entire eigenbasis. Compare the maps and their
    arguments before reducing the coercion. *)
Definition euclidean_space t :=
  match t with
  | Ast.tApp (Ast.tConst k _) _ => String.eqb k.2 "[""EuclideanSpace""]@0"%bs
  | _ => false
  end.

(** A subtype index can carry the choice of a full eigenbasis.
    Leave maps with such an index to the kernel, which can reduce
    the coercion without validating the whole reindexing at once. *)
Definition subtype_index t :=
  match t with
  | Ast.tApp _ (_ :: Ast.tApp (Ast.tInd i _) _ :: _) =>
      String.eqb i.(inductive_mind).2 "[""Subtype""]@0"%bs
  | _ => false
  end.

Definition euclidean_basis t :=
  match t with
  | Ast.tApp (Ast.tConst k _) (Ast.tApp (Ast.tInd i _) (_ :: _ :: _ :: space :: _) :: _) =>
      String.eqb k.2 "[""DFunLike"",""coe""]@0"%bs &&
      String.eqb i.(inductive_mind).2 "[""OrthonormalBasis""]@0"%bs &&
      euclidean_space space
  | _ => false
  end.

Definition euclidean_map t :=
  match t with
  | Ast.tApp (Ast.tConst k _) (Ast.tApp (Ast.tInd i _) args :: _) =>
      String.eqb k.2 "[""DFunLike"",""coe""]@0"%bs &&
      match args with
      | [x; y] =>
          String.eqb i.(inductive_mind).2 "[""Equiv""]@0"%bs &&
          euclidean_space x && euclidean_space y &&
          negb (subtype_index x || subtype_index y)
      | _ :: _ :: _ :: _ :: _ :: x :: y :: _ =>
          String.eqb i.(inductive_mind).2 "[""LinearMap""]@0"%bs &&
          euclidean_space x && euclidean_space y &&
          negb (subtype_index x || subtype_index y)
      | _ => false
      end
  | _ => false
  end.

(** Congruence of membership can settle a bound on a series before
    exposing the filters on the entire function space or the definition
    of the supremum. Validate the original comparison in either case. *)
Definition uniform_collection t :=
  membership_call t &&
  match t with
  | Ast.tApp _ (_ :: Ast.tApp (Ast.tInd _ _) (Ast.tApp (Ast.tConst k _) _ :: _) :: _) =>
      String.eqb k.2 "[""UniformOnFun""]@0"%bs
  | _ => false
  end.

Definition real_bound t :=
  membership_call t &&
  match t with
  | Ast.tApp _ (Ast.tInd i _ :: _ :: _ :: Ast.tApp (Ast.tConst k _) _ :: _) =>
      String.eqb i.(inductive_mind).2 "[""Real""]@0"%bs &&
      existsb (String.eqb k.2)
        ["[""Neg"",""neg""]@0"%bs; "[""upperBounds""]@0"%bs; "[""lowerBounds""]@0"%bs]
  | _ => false
  end.

(** Compare the measurable space, measure and set first. Unfolding
    restriction can expose the infimum defining the outer measure. *)
Definition restriction_name (k : kername) :=
  String.eqb k.2 "[""MeasureTheory"",""Measure"",""restrict""]@0"%bs.

(** A matrix-vector product and pointwise scalar multiplication can
    expose the same basis vector through different coercions. Reduce
    the coercions while keeping the eigenbasis abstract, so congruence
    can compare the indices before expanding the spectral construction. *)
Definition eigenbasis_name (k : kername) :=
  String.eqb k.2 "[""LinearMap"",""IsSymmetric"",""eigenvectorBasis""]@0"%bs.

Definition euclidean_coercion t u :=
  match t, u with
  | Ast.tApp (Ast.tConst k _) _, Ast.tApp (Ast.tConst l _) _ =>
    (String.eqb k.2 "[""WithLp"",""ofLp""]@0"%bs &&
      (String.eqb l.2 "[""Matrix"",""mulVec""]@0"%bs ||
       String.eqb l.2 "[""HSMul"",""hSMul""]@0"%bs)) ||
    (String.eqb k.2 "[""Equiv"",""toFun""]@0"%bs &&
     String.eqb l.2 "[""WithLp"",""ofLp""]@0"%bs)
  | _, _ => false
  end.

(** A real inequality can reduce to a comparison of rational
    approximations. Compare their arguments before expanding the
    arithmetic on the two Cauchy sequences. *)
Definition rational_lt_name (k : kername) :=
  String.eqb k.2 "[""Rat"",""blt""]@0"%bs.

Definition folded_application t u :=
  measure_application t || tensor_hom_application t || tensor_operation t u ||
  euclidean_map t && euclidean_map u ||
  euclidean_basis t && euclidean_basis u || real_bound t ||
  uniform_collection t && uniform_collection u ||
  matching_calls restriction_name t u || euclidean_coercion t u ||
  matching_calls rational_lt_name t u.

Definition branch_pair t u :=
  if folded_application t u then spine_constant t else
  match syntax_branch t with
  | Some k => Some k
  | None => match sum_branch t with
  | Some k => Some k
  | None =>
    match t, u with
    | Ast.tApp (Ast.tConst k _) args, Ast.tApp (Ast.tConst l _) _ =>
        if byte_branch t u || exponent_branch t u || eqb k l &&
          (series_radius k || eigenvalue_name k || measurable_name k || identity_bind t || String.prefix "[""PSum"",""casesOn""]@"%bs k.2 ||
           (String.prefix "[""_private"","%bs k.2 && existsb wrapped_parameter args))
        then Some k else None
    | _, _ => None
    end
  end end.

Definition keep_sum_branch (k : kername) :=
  keep_projection_operation k && negb (String.prefix "[""PSum"","%bs k.2).

Definition projection_compare declarations universes eval fuel Γ t u :=
  let word := match word_pair t u with Some _ => true | None => false end in
  let membership := membership_call t &&
    existsb (fun declaration =>
      match declaration.(TemplateBasicAst.decl_type) with
      | Ast.tApp (Ast.tConst c _) _ => String.eqb c.2 "[""FiniteDimensional""]@0"%bs
      | _ => false
      end) Γ in
  let branch := membership || match branch_pair t u with Some _ => true | None => false end in
  (compare_folded_fields t u || word || branch) &&
    let syntax := match syntax_branch t with Some _ => true | None => false end in
    let keep := if euclidean_coercion t u then eigenbasis_name else
                if syntax then fun _ => false else if branch then
                  (if membership || folded_application t u then fun k =>
                     match spine_constant t with Some h => eqb k h | None => false end
                   else if identity_bind t then keep_bind_operation
                   else if radius_pair t u then series_radius
                   else if matching_calls eigenvalue_name t u then eigenvalue_name
                   else if matching_calls measurable_name t u then measurable_name
                   else if byte_branch t u || exponent_branch t u then conditional_name
                   else keep_sum_branch)
                else if word then fun k => word_conditional k || word_projection k
                else keep_projection_operation in
    let ev := guarded_eval declarations universes keep (if syntax then 4096 else fuel) in
    evaluated_compare declarations universes ev
      (argument_compare_with declarations universes eval ev
        (euclidean_coercion t u || exponent_branch t u || matching_calls eigenvalue_name t u)
        false true fuel) Γ t u.

(** A dyadic numeral reduces to a rational constructor with shifts
    still present in its fields. Compare those fields with the registered
    arithmetic evaluator, including the integer and natural projections. *)
Definition dyadic_numeral t u :=
  match t, u with
  | Ast.tApp (Ast.tConst k _) [Ast.tApp (Ast.tConst n _) _],
    Ast.tApp (Ast.tConst m _) _ =>
    String.eqb k.2 "[""Dyadic"",""toRat""]@0"%bs &&
    String.eqb n.2 "[""OfNat"",""ofNat""]@0"%bs && eqb n m
  | _, _ => false
  end.

Definition same_head_compare declarations universes eval peek fuel Γ t u :=
  (dyadic_numeral t u &&
    evaluated_compare declarations universes eval
      (argument_compare declarations universes eval eval true fuel) Γ t u) ||
  projection_compare declarations universes eval fuel Γ t u ||
  operation_compare declarations universes eval fuel Γ t u || (
  family_compare declarations universes eval fuel Γ t u ||
  guarded_compare declarations universes eval fuel Γ t u ||
  native_getter_compare declarations universes eval fuel Γ t u ||
  remainder_compare declarations universes eval fuel Γ t u ||
  shift_compare declarations universes eval fuel Γ t u ||
  grind_compare declarations universes eval fuel Γ t u ||
  match beta_pair t u with
  | Some _ =>
      evaluated_compare declarations universes
        (quiet_evaluator declarations universes (fun _ => true) 32)
        (argument_compare declarations universes eval
          (quiet_evaluator declarations universes (fun _ => false) 32) true fuel) Γ t u
  | None =>
      match projected_pair t u with
      | Some kn =>
          evaluated_compare declarations universes
            (quiet_evaluator declarations universes (fun c => eqb c kn) 64)
            (argument_compare declarations universes eval
              (quiet_evaluator declarations universes (fun _ => false) 64) true fuel) Γ t u
      | None => spine_compare declarations universes eval peek fuel Γ t u ||
          (native_pair declarations t u && native_compare declarations universes eval fuel Γ t u)
      end
  end ||
  guarded_spine_compare declarations universes eval fuel Γ t u).

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation completed := (template_completed_backend declarations universes).
Local Abbreviation P := (sound_request (Σ := Σ) (declarations := declarations) (backend := completed)).

Local Definition step_obligations : untyped_soundness_obligations (Σ := Σ)
    (declarations := declarations) (backend := completed) :=
  let source := completed_untyped_source wfΣ hInj hHeads hNorm hComparison declarations translated in
  untyped_obligations wfΣ hInj hHeads hNorm hComparison source
    (untyped_local_sound source)
    (untyped_case_sound wfΣ hInj hHeads hNorm hComparison source).

Lemma bounded_tree_sound n {C} (tree : orec untyped_request untyped_response C) r :
  bounded_tree declarations universes n tree = Some r ->
  returns_under declarations universes P tree r.
Proof.
  induction n as [|n IH] in C, tree, r |- *; [discriminate|].
  destruct tree as [x|Q k|q k]; cbn [bounded_tree]; intro run.
  - injection run as <-. constructor.
  - discriminate run.
  - destruct (bounded_tree declarations universes n _) as [x|] eqn:sub; [|discriminate run].
    eapply under_call; [exact (untyped_step_sound step_obligations q x (IH _ _ _ sub))|].
    exact (IH _ _ _ run).
Qed.

Lemma eta_compare_sound Γ t u :
  eta_compare declarations universes Γ t u = true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold eta_compare. rewrite andb_true_iff. intros [_ compared].
  destruct (bounded_tree declarations universes 96 _) as [[[|]|]|] eqn:run; try discriminate compared.
  exact (untyped_step_sound step_obligations (untyped_conv Γ t u) _ (bounded_tree_sound _ _ _ run)).
Qed.

Lemma answer_tree_sound (conv neutral : Ast.Env.context -> Ast.term -> Ast.term -> bool)
  (conv_ok : forall Γ t u, conv Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true))
  (neutral_ok : forall Γ t u, neutral Γ t u = true -> neutral_sound (Σ := Σ) Γ t u (Some true))
  {C} (tree : orec untyped_request untyped_response C) r :
  answer_tree conv neutral tree = Some r -> returns_under declarations universes P tree r.
Proof.
  induction tree as [x|Q k IH|q k IH]; cbn [answer_tree]; intro run.
  - injection run as <-. constructor.
  - discriminate run.
  - destruct q as [q|q|Γ t u|Γ t u]; try discriminate run.
    + destruct (conv Γ t u) eqn:judged; [|discriminate run].
      eapply under_call; [exact (conv_ok _ _ _ judged)|exact (IH _ run)].
    + destruct (neutral Γ t u) eqn:judged; [|discriminate run].
      eapply under_call; [exact (neutral_ok _ _ _ judged)|exact (IH _ run)].
Qed.

Lemma neutral_tree_sound conv neutral
  (conv_ok : forall Γ t u, conv Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true))
  (neutral_ok : forall Γ t u, neutral Γ t u = true -> neutral_sound (Σ := Σ) Γ t u (Some true)) Γ t u :
  answered_true (answer_tree conv neutral (Untyped.neutral_step declarations universes Γ t u)) = true ->
  neutral_sound (Σ := Σ) Γ t u (Some true).
Proof.
  intro answered.
  destruct (answer_tree conv neutral _) as [[[|]|]|] eqn:run; try discriminate answered.
  apply (neutral_step_sound wfΣ hInj hHeads hNorm hComparison (declarations := declarations)
    (backend := completed)).
  - apply (untyped_case_sound wfΣ hInj hHeads hNorm hComparison).
    exact (completed_untyped_source wfΣ hInj hHeads hNorm hComparison declarations translated).
  - exact (answer_tree_sound conv neutral conv_ok neutral_ok _ _ run).
Qed.

Lemma neutral_at_sound conv
  (conv_ok : forall Γ t u, conv Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true)) n Γ t u :
  neutral_at declarations universes conv n Γ t u = true -> neutral_sound (Σ := Σ) Γ t u (Some true).
Proof.
  induction n as [|n IH] in Γ, t, u |- *; [discriminate|].
  apply (neutral_tree_sound conv (neutral_at declarations universes conv n) conv_ok IH).
Qed.

Lemma neutral_with_sound conv
  (conv_ok : forall Γ t u, conv Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true)) Γ t u :
  neutral_with declarations universes conv Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  intro answered. intros _ Γ0 t0 u0 eΓ et eu.
  refine (neutral_convertible_sound wfΣ hInj hHeads hNorm hComparison _ eq_refl Γ0 t0 u0 eΓ et eu).
  exact (neutral_at_sound conv conv_ok neutral_depth Γ t u answered).
Qed.

(** Two terms whose weak head forms are related are related. *)
Lemma reducts_sound Γ' t' u' w w' :
  whnf_sound (Σ := Σ) Γ' t' (Some w) -> whnf_sound (Σ := Σ) Γ' u' (Some w') ->
  comparison_sound (Σ := Σ) Γ' w w' (Some true) ->
  comparison_sound (Σ := Σ) Γ' t' u' (Some true).
Proof.
  intros headT headU reducts _ Γ t u -> -> -> A B left right comparable.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) left) as [s sortedA].
  destruct (Sort.is_sprop s) eqn:sprop.
  { exact (irrelevance_sound wfΣ hInj hNorm hComparison Γ t u A B A s left right comparable left sortedA sprop). }
  assert (sortedB : ∑ sB, typing Σ Γ B (tSort sB) × Sort.is_sprop sB = false).
  { destruct comparable as [[ch|(sa & sb & -> & ->)]
      |(na1 & sA1 & sB1 & D & Cd & na2 & sA' & sB' & D2 & Cd' & l & l' & [[[[eA eCd] eB] eCd'] dom])].
    - destruct (annotated_typing_boundary (wfΣ := wfΣ) right) as [sB sortedB].
      exists sB. split; [exact sortedB|].
      pose proof (rel := PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj ch sortedA sortedB).
      destruct s, sB; cbn in rel, sprop |- *; try reflexivity; discriminate.
    - exists (Sort.super sb). split; [exact (type_Sort Σ Γ sb (typing_wf_local left) (typing_wf_sort wfΣ right))|destruct sb; reflexivity].
    - destruct (annotated_typing_boundary (wfΣ := wfΣ) right) as [sB sortedB].
      exists sB. exact (sortedB, arity_sort_relevant wfΣ hInj hNorm hComparison sortedB eB eCd'). }
  destruct sortedB as [sB [sortedB spropB]].
  destruct (headT Γ t A s eq_refl eq_refl left sortedA sprop w eq_refl) as [[t0 [ew redT]]].
  destruct (headU Γ u B sB eq_refl eq_refl right sortedB spropB w' eq_refl) as [[u0 [ew' redU]]].
  destruct (conv_typing wfΣ _ _ _ _ redT) as [_ leftW].
  destruct (conv_typing wfΣ _ _ _ _ redU) as [_ rightW].
  apply (comparable_join_conversions wfΣ hInj hNorm comparable left right redT redU).
  exact (reducts eq_refl Γ t0 u0 eq_refl (eq_sym ew) (eq_sym ew') A B leftW rightW comparable).
Qed.

Context (eval : Ast.Env.context -> Ast.term -> option Ast.term)
  (eval_ok : eval_sound (Σ := Σ) eval)
  (peek : Ast.Env.context -> Ast.term -> option Ast.term)
  (peek_ok : eval_sound (Σ := Σ) peek).

Lemma lambda_with_sound cmp
  (cmp_ok : forall Γ t u, cmp Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true)) Γ t u :
  lambda_with declarations universes cmp Γ t u = true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold lambda_with. intros result.
  apply andb_true_iff in result as [both answer].
  apply andb_true_iff in both as [lhs _].
  apply (lambda_head_sound wfΣ hInj hHeads hNorm hComparison
    (declarations := declarations) (backend := completed)).
  - rewrite lhs. reflexivity.
  - destruct (answer_tree _ _ _) as [[[|]|]|] eqn:run; try discriminate answer.
    exact (answer_tree_sound _ (fun _ _ _ => false) cmp_ok (fun _ _ _ e => False_rect _ (diff_false_true e)) _ _ run).
Qed.

Lemma product_with_sound cmp
  (cmp_ok : forall Γ t u, cmp Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true)) Γ t u :
  product_with declarations universes cmp Γ t u = true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  destruct t; try discriminate. destruct u; try discriminate.
  cbn [product_with]. intro answer.
  apply (product_head_sound wfΣ hInj hNorm hComparison
    (declarations := declarations) (backend := completed)).
  destruct (answer_tree _ _ _) as [[[|]|]|] eqn:run; try discriminate answer.
  exact (answer_tree_sound _ (fun _ _ _ => false) cmp_ok
    (fun _ _ _ e => False_rect _ (diff_false_true e)) _ _ run).
Qed.

Lemma evaluated_compare_sound ev (ev_ok : eval_sound (Σ := Σ) ev) cmp
  (cmp_ok : forall Γ t u, cmp Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true)) Γ t u :
  evaluated_compare declarations universes ev cmp Γ t u = true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold evaluated_compare. intro answered.
  destruct (ev Γ t) as [w|] eqn:left; [|discriminate answered].
  destruct (ev Γ u) as [w'|] eqn:right; [|discriminate answered].
  apply (reducts_sound Γ t u w w').
  + rewrite <- left. exact (proj1 (ev_ok Γ t)).
  + rewrite <- right. exact (proj1 (ev_ok Γ u)).
  + apply orb_true_iff in answered as [same|neutral].
    * apply orb_true_iff in same as [same|product].
      2: { exact (product_with_sound _ cmp_ok Γ w w' product). }
      apply orb_true_iff in same as [same|lambda].
      -- exact (shortcut_sound wfΣ hInj hHeads hNorm hComparison _ _ _ same).
      -- exact (lambda_with_sound _ cmp_ok Γ w w' lambda).
    * exact (neutral_with_sound _ cmp_ok Γ w w' neutral).
Qed.

Lemma proof_argument_sound Γ' t' u' :
  proof_argument declarations Γ' t' = true ->
  comparison_sound (Σ := Σ) Γ' t' u' (Some true).
Proof.
  intros proof _ Γ t u -> -> -> A B left right comparable.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) left) as [s sorted].
  unfold proof_argument in proof.
  rewrite (relevance_typed wfΣ hInj hNorm translated
    Γ t A left s sorted), relevance_of_sort_eq in proof.
  destruct (Sort.is_sprop s) eqn:sprop; [|discriminate].
  exact (irrelevance_sound wfΣ hInj hNorm hComparison Γ t u A B A s left right comparable left sorted sprop).
Qed.

Lemma guard_compare_sound ev (ok : eval_sound (Σ := Σ) ev) fuel Γ t u :
  guard_compare declarations universes ev fuel Γ t u = true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  induction fuel as [|fuel IH] in Γ, t, u |- *; cbn [guard_compare];
    rewrite !orb_true_iff; intros [[same|proof]|computed].
  all: try exact (shortcut_sound wfΣ hInj hHeads hNorm hComparison _ _ _ same).
  all: try exact (proof_argument_sound _ _ _ proof).
  - discriminate.
  - exact (evaluated_compare_sound _ ok _ IH Γ t u computed).
Qed.

Section CaseGuard.
Import TemplateDeltaFreeSource.

Local Definition case_answer (q : template_request) : template_response q -> Prop :=
  match q return template_response q -> Prop with
  | request_compare Γ _ _ t u => comparison_sound (Σ := Σ) Γ t u
  | q => oracle_answer (Σ := Σ) q
  end.

Local Lemma case_reply_ok ev (ok : eval_sound (Σ := Σ) ev) q :
  case_answer q (case_reply declarations universes ev q).
Proof.
  destruct q as [Γ t|Γ t|Γ t|Γ A s t u|Γ t u]; cbn [case_answer case_reply]; try exact I.
  - apply ok.
  - destruct (guard_compare _ _ _ _ _ _ _) eqn:compared.
    + exact (guard_compare_sound _ ok _ Γ t u compared).
    + discriminate.
Qed.

Local Lemma case_under ev (ok : eval_sound (Σ := Σ) ev) {X}
    (tree : orec template_request template_response X) result :
  interpret (case_reply declarations universes ev) tree = Some result ->
  under case_answer tree result.
Proof.
  induction tree as [x|G k IH|q k IH]; cbn [interpret]; intro answer.
  - injection answer as ->. constructor.
  - discriminate.
  - econstructor; [apply case_reply_ok; exact ok|apply IH; exact answer].
Qed.

Local Lemma case_compare Δ X Y s :
  typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
  under case_answer (TemplatePartial.compare (trans_local Δ) (Ast.tSort Sort.type0)
    (Sort.super Sort.type0) (trans X) (trans Y)) (Some true) ->
  ∥ convSpec0 typing Σ Δ X Y (tSort s) ∥.
Proof.
  intros left right run. unfold TemplatePartial.compare in run.
  depelim run. depelim run.
  match goal with H : case_answer _ _ |- _ =>
    exact (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison
      (H eq_refl Δ X Y eq_refl eq_refl eq_refl) left right
      (PCUICConversionChain.chain_nil _ _ _))
  end.
Qed.

Local Lemma case_head Γ t A answer :
  typing Σ Γ t A -> is_relevant typing Σ Γ A -> answer <> None ->
  under case_answer (TemplatePartial.call_whnf (trans_local Γ) (trans t)) answer ->
  result (Σ:=Σ) Γ t A answer.
Proof.
  intros typed rel success run. apply (oracle_head_call wfΣ Γ t A answer typed rel success).
  unfold TemplatePartial.call_whnf in *. depelim run. depelim run.
  econstructor; [eassumption|constructor].
Qed.

Local Lemma case_reaches Γ ci p c brs w t :
  typed_relevant (Σ := Σ) Γ t -> trans t = Ast.tCase ci p c brs ->
  under case_answer (TemplatePartial.whnf_step declarations universes
    (trans_local Γ) (Ast.tCase ci p c brs)) (Some w) -> reaches (Σ := Σ) Γ t w.
Proof.
  intros relevant e execution. revert t relevant e.
  apply (reaches_lifts wfΣ hInj hNorm). intros t unl relevant e.
  pose proof e as shape. destruct t; try contradiction unl; trans_shape shape.
  apply (result_reaches wfΣ); [exact relevant|]. intros A typed rel. rewrite <- e in execution.
  eapply (TemplateConversionDeltaFreeCaseSoundness.TemplateDeltaFreeCaseSource.under_case_generic
    wfΣ hNorm hInj _ case_head (template_completed_environment_view wfΣ declarations translated)
    case_compare typed rel). exact execution.
Qed.
End CaseGuard.

Local Lemma guarded_step_sound ev (IH : eval_sound (Σ := Σ) ev) Γ t :
  whnf_sound (Σ := Σ) Γ t (guarded_step declarations universes ev Γ t).
Proof.
  apply whnf_sound_of_reaches. intros Δ x A s w -> -> typed sorted relevant er.
  rename Δ into Γ0. rename x into source.
      unfold guarded_step in er. destruct (interpret _ _) as [[v|]|] eqn:run; try discriminate er.
      injection er as <-.
      assert (rel : typed_relevant (Σ := Σ) Γ0 source) by (exists A, s; repeat split; assumption).
      remember (trans source) as raw eqn:eq. destruct raw;
        try (apply (interpret_run _ _ _ _ (oracle_reply_sound _ IH)) in run;
          destruct (whnf_step_oracle_sound wfΣ hInj hHeads hNorm translated _ _ _ run) as [sound _];
          rewrite eq in sound;
          exact (whnf_sound_reaches wfΣ _ _ _ _ _ v sound typed sorted relevant eq_refl)).
      eapply case_reaches; [exact rel|symmetry; exact eq|]. exact (case_under _ IH _ _ run).
Qed.

Lemma guarded_rule_eval_sound keep rule (rules : rule_sound (Σ := Σ) rule) fuel :
  eval_sound (Σ := Σ) (guarded_rule_eval declarations universes keep rule fuel).
Proof.
  unfold guarded_rule_eval, with_evaluations.
  generalize (keep_word_chunk keep). clear keep. intro keep.
  induction fuel as [|fuel IH]; intros Γ' t'.
  - split; [apply whnf_sound_of_reaches; cbn; discriminate|destruct t'; cbn; try exact I; discriminate].
  - split.
    + apply whnf_sound_of_reaches. intros Γ t A s w -> -> typed sorted relevant er.
      cbn [guarded_rule_cached share_evaluation] in er. destruct (keep_term keep (trans t)).
      { injection er as <-. apply reaches_refl. }
      assert (rel : typed_relevant (Σ := Σ) Γ t) by (exists A, s; repeat split; assumption).
      destruct (guarded_step _ _ _ _ _) as [w1|] eqn:run; [|discriminate].
      pose proof (whnf_sound_reaches wfΣ _ _ _ _ _ w1 (guarded_step_sound _ IH _ _)
        typed sorted relevant run) as base.
      assert (plain : Some w1 = Some w -> reaches (Σ := Σ) Γ t w) by (intros [= <-]; exact base).
      destruct w1; try exact (plain er). clear plain.
      eapply (reaches_trans wfΣ); [exact rel|exact base|]. intros t1 rel1 e1.
      pose proof (rules _ IH Γ t1 _ rel1 e1) as fired.
      destruct (rule _ _ _) as [w'|t'|].
      * injection er as <-. exact fired.
      * eapply (reaches_trans wfΣ); [exact rel1|exact fired|].
        intros t2 (A2 & s2 & typed2 & sorted2 & relevant2) e2.
        destruct (IH (trans_local Γ) t') as [sound' _]. subst t'.
        exact (whnf_sound_reaches wfΣ _ _ _ _ _ w sound' typed2 sorted2 relevant2 er).
      * injection er as <-. rewrite <- e1. apply reaches_refl.
    + destruct t'; try exact I; cbn; intros w e; injection e as <-; reflexivity.
Qed.

Lemma guarded_eval_sound keep fuel :
  eval_sound (Σ := Σ) (guarded_eval declarations universes keep fuel).
Proof. apply guarded_rule_eval_sound. intros ev ok Γ t w rel e. exact I. Qed.

(** The rule that never fires is sound, so an evaluator that only keeps
    some constants folded is sound. *)
Lemma lazy_rule_sound : rule_sound (Σ := Σ) lazy_rule.
Proof. intros ev _ Γ t w _ _. exact I. Qed.

Lemma interpret_ext (reply reply' : forall q, template_response q) {X}
  (same : forall q, reply q = reply' q) (tree : orec template_request template_response X) :
  interpret reply tree = interpret reply' tree.
Proof.
  induction tree as [x|G k IH|q k IH]; cbn [interpret]; [reflexivity|reflexivity|].
  rewrite same. apply IH.
Qed.

(** The head unfolding is the evaluator that keeps every other constant
    folded, without its sharing hook. *)
Lemma unfold_head_evaluator c fuel Γ t :
  unfold_head declarations universes c fuel Γ t =
  evaluator declarations universes (fun kn => negb (eqb kn c)) lazy_rule fuel Γ t.
Proof.
  induction fuel as [|fuel IH] in Γ, t |- *; [reflexivity|].
  cbn [unfold_head evaluator]. unfold eval_share.
  destruct (keep_term _ t); [reflexivity|].
  rewrite (interpret_ext (oracle_reply (unfold_head declarations universes c fuel))
    (oracle_reply (evaluator declarations universes (fun kn => negb (eqb kn c)) lazy_rule fuel))).
  - destruct (interpret _ _) as [[w|]|]; try reflexivity. destruct w; reflexivity.
  - intros [Γ' t'|Γ' t'|Γ' t'|Γ' A s t' u'|Γ' t' u']; cbn; try reflexivity. apply IH.
Qed.

Lemma unfold_head_sound c fuel : eval_sound (Σ := Σ) (unfold_head declarations universes c fuel).
Proof.
  intros Γ t. rewrite unfold_head_evaluator.
  exact (evaluator_sound wfΣ hInj hHeads hNorm translated _ _ lazy_rule_sound fuel Γ t).
Qed.

Lemma unchanged_sound Γ' t' : whnf_sound (Σ := Σ) Γ' t' (Some t').
Proof.
  apply whnf_sound_of_reaches. intros Γ t A s w _ -> _ _ _ [= <-]. apply reaches_refl.
Qed.

Lemma delta_compare_sound cmp
  (cmp_ok : forall Γ t u, cmp Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true)) Γ t u :
  delta_compare declarations universes cmp Γ t u = true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold delta_compare. intro answered.
  destruct (spine_constant t) as [c|]; [|discriminate answered].
  destruct (spine_constant u) as [d|]; [|discriminate answered].
  apply andb_true_iff in answered as [_ answered].
  cbv zeta in answered.
  assert (ordered : forall (left right priority : bool),
    (if priority then right || left else left || right) = true -> (left || right) = true).
  { intros left right []; [now rewrite orb_comm|trivial]. }
  apply ordered in answered.
  apply orb_true_iff in answered as [left|right].
  - destruct (unfold_head declarations universes c unfold_head_depth Γ t) as [w|] eqn:unfolded;
      [|discriminate left].
    apply andb_true_iff in left as [_ compared].
    apply (reducts_sound Γ t u w u).
    + rewrite <- unfolded. exact (proj1 (unfold_head_sound c _ Γ t)).
    + exact (unchanged_sound Γ u).
    + exact (neutral_with_sound _ cmp_ok Γ w u compared).
  - destruct (unfold_head declarations universes d unfold_head_depth Γ u) as [w'|] eqn:unfolded;
      [|discriminate right].
    apply andb_true_iff in right as [_ compared].
    apply (reducts_sound Γ t u t w').
    + exact (unchanged_sound Γ t).
    + rewrite <- unfolded. exact (proj1 (unfold_head_sound d _ Γ u)).
    + exact (neutral_with_sound _ cmp_ok Γ t w' compared).
Qed.

Lemma abbreviation_compare_sound cmp
  (cmp_ok : forall Γ t u, cmp Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true))
  Γ t u :
  abbreviation_compare declarations universes cmp Γ t u = true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold abbreviation_compare.
  destruct (same_spine_head t u); [|discriminate].
  destruct (spine_constant t) as [c|]; [|discriminate].
  intro answered. apply andb_true_iff in answered as [_ compared].
  exact (evaluated_compare_sound _ (unfold_head_sound c _) _ cmp_ok Γ t u compared).
Qed.



Lemma field_reply_sound cmp
  (ok : forall Γ t u, cmp Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true)) q x :
  field_reply declarations universes cmp q = Some x -> P q x.
Proof.
  destruct q as [q|q|Γ t u|Γ t u]; cbn [field_reply]; intro run.
  all: try exact (untyped_step_sound step_obligations _ _ (bounded_tree_sound _ _ _ run)).
  destruct (cmp Γ t u) eqn:compared; [|discriminate].
  injection run as <-. exact (ok _ _ _ compared).
Qed.

Lemma field_tree_sound cmp
  (ok : forall Γ t u, cmp Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true))
  {C} (tree : orec untyped_request untyped_response C) r :
  field_tree declarations universes cmp tree = Some r -> returns_under declarations universes P tree r.
Proof.
  induction tree as [x|Q k IH|q k IH]; cbn [field_tree]; intro run.
  - injection run as <-. constructor.
  - discriminate.
  - destruct (field_reply declarations universes cmp q) as [x|] eqn:sub; [|discriminate].
    eapply under_call; [exact (field_reply_sound _ ok _ _ sub)|exact (IH _ run)].
Qed.

Lemma field_compare_sound cmp
  (ok : forall Γ t u, cmp Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true)) Γ t u :
  field_compare declarations universes cmp Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold field_compare. destruct (record_operation t u) as [k|]; [|discriminate]. intro answer.
  destruct (field_tree _ _ _ _) as [[[|]|]|] eqn:run; try discriminate answer.
  eapply (head_step_sound wfΣ hInj hHeads hNorm hComparison (completed_untyped_source wfΣ hInj hHeads hNorm hComparison declarations translated)).
  eapply field_tree_sound; [|exact run].
  intros Δ x y. rewrite orb_true_iff. intros [proof|fields].
  - exact (proof_argument_sound _ _ _ proof).
  - exact (evaluated_compare_sound _ (guarded_eval_sound _ _) _ ok Δ x y fields).
Qed.

Lemma argument_compare_with_sound retry algebra (probe : Ast.Env.context -> Ast.term -> option Ast.term)
    (probe_ok : eval_sound (Σ := Σ) probe) opened fuel Γ t u :
  argument_compare_with declarations universes eval probe retry algebra opened fuel Γ t u = true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold argument_compare_with, with_arguments.
  generalize fuel at 1 as depth.
  induction depth as [|depth IH] in fuel, Γ, t, u |- *.
  { cbn [argument_compare_cached]. rewrite !orb_true_iff. intros [[shortcut|proof]|record].
    - exact (shortcut_sound wfΣ hInj hHeads hNorm hComparison _ _ _ shortcut).
    - exact (proof_argument_sound _ _ _ proof).
    - exact (eta_compare_sound _ _ _ record). }
  destruct fuel as [|fuel]; cbn [argument_compare_cached share_argument]; intro answered.
  all: destruct (template_partial_shortcut t u) eqn:shortcut;
    [exact (shortcut_sound wfΣ hInj hHeads hNorm hComparison _ _ _ shortcut)|cbn [orb] in answered].
  all: apply orb_true_iff in answered as [proof|answered];
    [exact (proof_argument_sound _ _ _ proof)|].
  all: apply orb_true_iff in answered as [record|answered];
    [exact (eta_compare_sound _ _ _ record)|].
  - discriminate answered.
  - apply orb_true_iff in answered as [fields|answered].
    { exact (field_compare_sound _ (IH fuel) Γ t u fields). }
    apply orb_true_iff in answered as [early|answered].
    { apply orb_true_iff in early as [abbrev|congruent].
    { apply orb_true_iff in abbrev as [guarded|abbrev].
      - apply andb_true_iff in guarded as [_ compared].
        exact (evaluated_compare_sound _ (guarded_eval_sound _ _) _ (IH fuel) Γ t u compared).
      - apply andb_true_iff in abbrev as [_ compared].
      exact (abbreviation_compare_sound _ (IH fuel) Γ t u compared). }
    { apply andb_true_iff in congruent as [_ compared].
      exact (neutral_with_sound _ (IH fuel) Γ t u compared). } }
    destruct (Ast.closedn 0 t && Ast.closedn 0 u);
      [exact (evaluated_compare_sound eval eval_ok _ (IH fuel) Γ t u answered)|].
    destruct (negb opened); [discriminate answered|].
    specialize (IH (if negb retry && same_spine_head t u then Nat.min 4 fuel else fuel)).
    apply orb_true_iff in answered as [unfolded|evaluated];
      [exact (delta_compare_sound _ IH Γ t u unfolded)
      |exact (evaluated_compare_sound probe probe_ok _ IH Γ t u evaluated)].
Qed.

Local Definition argument_compare_sound := argument_compare_with_sound false false.

Lemma spine_compare_sound fuel Γ t u :
  spine_compare declarations universes eval peek fuel Γ t u = true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold spine_compare. intro answered.
  destruct (template_partial_shortcut t u) eqn:shortcut;
    [exact (shortcut_sound wfΣ hInj hHeads hNorm hComparison _ _ _ shortcut)|cbn [orb] in answered].
  apply orb_true_iff in answered as [direct|computed].
  2: { apply andb_true_iff in computed as [_ compared].
       exact (evaluated_compare_sound eval eval_ok _ (argument_compare_sound peek peek_ok _ fuel)
         Γ t u compared). }
  apply orb_true_iff in direct as [abbrev|congruent].
  - exact (abbreviation_compare_sound _ (argument_compare_sound peek peek_ok _ fuel) Γ t u abbrev).
  - exact (neutral_with_sound _ (argument_compare_sound peek peek_ok _ fuel) Γ t u congruent).
Qed.


(** The quiet evaluation is the evaluator with the rule that never fires,
    without its sharing hook. *)
Lemma quiet_evaluator_evaluator keep fuel Γ t :
  quiet_evaluator declarations universes keep fuel Γ t =
  evaluator declarations universes keep lazy_rule fuel Γ t.
Proof.
  induction fuel as [|fuel IH] in Γ, t |- *; [reflexivity|].
  cbn [quiet_evaluator evaluator]. unfold eval_share.
  destruct (keep_term _ t); [reflexivity|].
  rewrite (interpret_ext (oracle_reply (quiet_evaluator declarations universes keep fuel))
    (oracle_reply (evaluator declarations universes keep lazy_rule fuel))).
  - destruct (interpret _ _) as [[w|]|]; try reflexivity. destruct w; reflexivity.
  - intros [Γ' t'|Γ' t'|Γ' t'|Γ' A s t' u'|Γ' t' u']; cbn; try reflexivity. apply IH.
Qed.

Lemma lazy_eval_sound folded fuel : eval_sound (Σ := Σ) (lazy_eval declarations universes folded fuel).
Proof.
  intros Γ t. unfold lazy_eval. rewrite quiet_evaluator_evaluator.
  exact (evaluator_sound wfΣ hInj hHeads hNorm translated _ _ lazy_rule_sound fuel Γ t).
Qed.
Lemma quiet_evaluator_sound keep fuel :
  eval_sound (Σ := Σ) (quiet_evaluator declarations universes keep fuel).
Proof.
  intros Γ t. rewrite quiet_evaluator_evaluator.
  exact (evaluator_sound wfΣ hInj hHeads hNorm translated _ _ lazy_rule_sound fuel Γ t).
Qed.

Lemma compare_at_head_sound fuel Γ t u kn :
  compare_at_head declarations universes eval fuel Γ t u kn = true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold compare_at_head. apply evaluated_compare_sound; [apply guarded_eval_sound|].
  intros Γ' t' u'. apply argument_compare_sound. apply guarded_eval_sound.
Qed.

Theorem same_head_compare_sound fuel Γ t u :
  same_head_compare declarations universes eval peek fuel Γ t u = true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold same_head_compare. rewrite !orb_true_iff.
  intros [[[dyadic|projection]|operation]|[primary|spine]].
  { apply andb_true_iff in dyadic as [_ compared].
    exact (evaluated_compare_sound eval eval_ok _ (argument_compare_sound eval eval_ok true fuel)
      Γ t u compared). }
  { unfold projection_compare in projection.
    apply andb_true_iff in projection as [_ projection].
    eapply evaluated_compare_sound; [apply guarded_eval_sound| |exact projection].
    intros Γ' t' u'. apply argument_compare_with_sound. apply guarded_eval_sound. }
  { unfold operation_compare in operation. apply andb_true_iff in operation as [_ compared].
    eapply evaluated_compare_sound; [apply guarded_eval_sound| |exact compared].
    intros Γ' t' u'. apply argument_compare_sound. apply guarded_eval_sound. }
  2: { unfold guarded_spine_compare in spine. apply andb_true_iff in spine as [_ compared].
    eapply neutral_with_sound; [|exact compared].
    intros Γ' t' u'. apply argument_compare_sound. apply guarded_eval_sound. }
  destruct primary as [[[[[[family|integer]|getter]|rem]|shift]|grind]|answer].
  { unfold family_compare in family.
    destruct (common_family declarations t u); [|discriminate family].
    eapply evaluated_compare_sound; [apply guarded_eval_sound| |exact family].
    intros Γ' t' u'. apply argument_compare_sound. apply guarded_eval_sound. }
  { unfold guarded_compare in integer. destruct (guarded_pair t u); [|discriminate integer].
    apply orb_true_iff in integer as [heads|evaluated].
    - apply orb_true_iff in heads as [heads|appended].
      2: { destruct (append_cast_head t u); [eapply compare_at_head_sound; exact appended|discriminate appended]. }
      apply orb_true_iff in heads as [l|r].
      + destruct (spine_constant t); [eapply compare_at_head_sound; exact l|discriminate l].
      + destruct (spine_constant u); [eapply compare_at_head_sound; exact r|discriminate r].
    - exact (evaluated_compare_sound eval eval_ok _ (argument_compare_sound eval eval_ok true fuel)
        Γ t u evaluated). }
  { unfold native_getter_compare in getter.
    destruct (spine_constant t), (spine_constant u); try discriminate getter.
    apply andb_true_iff in getter as [_ heads].
    apply orb_true_iff in heads as [l|r]; eapply compare_at_head_sound; eassumption. }
  { unfold remainder_compare in rem. apply andb_true_iff in rem as [_ compared].
    eapply evaluated_compare_sound; [apply guarded_eval_sound| |exact compared].
    intros Γ' t' u'. apply argument_compare_sound. apply guarded_eval_sound. }
  { unfold shift_compare in shift. apply andb_true_iff in shift as [_ compared].
    eapply evaluated_compare_sound; [apply quiet_evaluator_sound| |exact compared].
    intros Γ' t' u'. apply argument_compare_sound. apply quiet_evaluator_sound. }
  { unfold grind_compare in grind. apply andb_true_iff in grind as [_ compared].
    eapply neutral_with_sound; [|exact compared].
    intros Γ' t' u'. apply argument_compare_with_sound. apply quiet_evaluator_sound. }
  revert answer. destruct (beta_pair t u).
  - apply evaluated_compare_sound; [apply quiet_evaluator_sound|].
    intros Γ' t' u'. apply argument_compare_sound. apply quiet_evaluator_sound.
  - destruct (projected_pair t u).
    + apply evaluated_compare_sound; [apply quiet_evaluator_sound|].
      intros Γ' t' u'. apply argument_compare_sound. apply quiet_evaluator_sound.
    + intro answer. apply orb_true_iff in answer as [ordinary|native].
      * exact (spine_compare_sound _ _ _ _ ordinary).
      * apply andb_true_iff in native as [_ compared].
        unfold native_compare in compared. destruct (same_spine_head t u).
        -- eapply neutral_with_sound; [|exact compared].
           intros Γ' t' u'. apply argument_compare_sound. apply quiet_evaluator_sound.
        -- eapply delta_compare_sound; [|exact compared].
           intros Γ' t' u'. apply argument_compare_sound. apply quiet_evaluator_sound.
Qed.
End Soundness.

End TemplateLNSameHeadShortcut.
