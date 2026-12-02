(* Distributed under the terms of the MIT license. *)
(** Executable root reduction for the binder fragment, with annotated
    correspondence on each supported source rule. *)

From Stdlib Require Import List Arith.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICCumulativitySpec PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax TemplateLNScopes
  TemplateLNContexts TemplateLNTyping TemplateLNReduction TemplateLNReadback
  TemplateLNBeta TemplateConversion TemplateConversionFoundations.
Import ListNotations.

Module TemplateLNBinderStep.
Module L := TemplateLN.
Module C := TemplateLNContexts.
Import TemplateLNReduction.

Definition instantiate_one (value body : L.term) : option L.term :=
  if Nat.eqb (TemplateLNScopes.loose_range value) 0
    then Some (L.instantiate [value] body) else None.

(** The caller obtains result relevance from the checked carrier.
    Local definitions have a separate declaration relevance check. *)
Definition step (delta : C.context) (r : relevance) (t : L.term) : option L.term :=
  match r with
  | Irrelevant => None
  | Relevant =>
    match t with
    | L.app (L.lam _ _ body) (value :: rest) =>
        option_map (fun head => match rest with [] => head | _ => L.app head rest end)
          (instantiate_one value body)
    | L.letin _ value _ body => instantiate_one value body
    | L.fvar x =>
        match C.lookup x delta with
        | Some (_, d) =>
            match (C.binder d).(binder_relevance) with
            | Relevant => C.body d
            | Irrelevant => None
            end
        | None => None
        end
    | _ => None
    end
  end.

Lemma instantiate_one_closed value body : L.locally_closed value ->
  instantiate_one value body = Some (L.instantiate [value] body).
Proof.
  intros closed. unfold L.locally_closed in closed.
  apply TemplateLNScopes.loose_range_scoped in closed.
  apply Nat.le_0_r in closed. unfold instantiate_one. now rewrite closed.
Qed.

Lemma irrelevant_step delta t : step delta Irrelevant t = None.
Proof. reflexivity. Qed.


(** Check declaration relevance before reading its body. The unfolding policy
    is an independent scheduling decision, for example from delta heights. *)
Definition step_constant (env : Ast.Env.global_declarations) (unfolds : kername -> bool)
  (delta : C.context) (r : relevance) (kn : kername) (u : Instance.t)
  : option L.term :=
  match r with
  | Irrelevant => None
  | Relevant =>
      if unfolds kn then
        match template_lookup env kn with
        | Some (Ast.Env.ConstantDecl decl) =>
            match decl.(Ast.Env.cst_relevance), decl.(Ast.Env.cst_body) with
            | Relevant, Some body =>
                TemplateLNReadback.read delta (Ast.subst_instance_constr u body)
            | _, _ => None
            end
        | _ => None
        end
      else None
  end.

Definition root (env : Ast.Env.global_declarations) (unfolds : kername -> bool)
  (delta : C.context) (r : relevance) (t : L.term) : option L.term :=
  match t with
  | L.constant kn u => step_constant env unfolds delta r kn u
  | _ => step delta r t
  end.

Lemma irrelevant_root env unfolds delta t : root env unfolds delta Irrelevant t = None.
Proof. destruct t; reflexivity. Qed.

(** Only heads whose erased image cannot be an application are handled
    here. A later step can then contract a lambda exposed by unfolding. *)
Definition unfoldable_head (head : L.term) : bool :=
  match head with
  | L.fvar _ | L.constant _ _ | L.letin _ _ _ _ => true
  | _ => false
  end.

Definition spine_root env unfolds delta r raw : option L.term :=
  match root env unfolds delta r raw with
  | Some next => Some next
  | None =>
      match raw with
      | L.app head (first :: rest) =>
          if unfoldable_head head then
            option_map (fun next => L.app next (first :: rest)) (root env unfolds delta r head)
          else None
      | _ => None
      end
  end.

Lemma irrelevant_spine_root env unfolds delta raw :
  spine_root env unfolds delta Irrelevant raw = None.
Proof.
  unfold spine_root. rewrite irrelevant_root.
  destruct raw; try reflexivity.
  destruct l; [reflexivity|].
  now rewrite irrelevant_root; destruct (unfoldable_head raw).
Qed.

(** When every supplied argument has a syntactic lambda, substitute
    the whole batch once. The single-step path handles shorter prefixes
    and lambdas exposed by further reduction. *)
Fixpoint drop_lambdas (count : nat) (head : L.term) : option L.term :=
  match count, head with
  | 0, _ => Some head
  | S count', L.lam _ _ body => drop_lambdas count' body
  | _, _ => None
  end.

Lemma drop_lambdas_shape count head body :
  drop_lambdas count head = Some body ->
  exists binders, length binders = count /\ head = TemplateLNBeta.lambdas binders body.
Proof.
  revert head. induction count as [|count IH]; intros head computed.
  - injection computed as ->. now exists [].
  - destruct head as [i|x|s|c u|i u|i n u|i n|na A b|na A b|na v A b|f args|projection argument];
      cbn in computed; try discriminate.
    destruct (IH b computed) as [binders [size shape]].
    exists ((na, A) :: binders). split; cbn; [now rewrite size|now rewrite shape].
Qed.

Definition batch_beta (raw : L.term) : option L.term :=
  match raw with
  | L.app head (first :: second :: rest) =>
      let arguments := first :: second :: rest in
      if forallb (fun a => Nat.eqb (TemplateLNScopes.loose_range a) 0) arguments
      then option_map (L.instantiate_spine arguments)
        (drop_lambdas (length arguments) head)
      else None
  | _ => None
  end.

(** Instantiation can place an application in function position. Recover
    its complete spine before selecting another root reduction. *)
Definition reassociate (raw : L.term) : option L.term :=
  match raw with
  | L.app (L.app head prefix) suffix => Some (L.app head (prefix ++ suffix))
  | _ => None
  end.

(** Select a field only from an exposed constructor of the projection's
    family. The annotated correspondence checks the actual projection. *)
Definition projection_beta (raw : L.term) : option L.term :=
  match raw with
  | L.proj p (L.app (L.constructor ind 0 _) fields) =>
      if eq_inductive ind p.(proj_ind)
      then nth_error fields (p.(proj_npars) + p.(proj_arg))
      else None
  | _ => None
  end.

(** Expose one constructor of a compact numeral. The successor field
    stays compact. *)
Definition numeral_view raw :=
  match raw with
  | L.numeral ind value =>
      Some (match NatLit.pred_view value with
            | None => L.constructor ind 0 []
            | Some prev => L.app (L.constructor ind 1 []) [L.numeral ind prev]
            end)
  | _ => None
  end.

Definition comparison_nonliteral env unfolds delta raw :=
  match projection_beta raw with
  | Some result => Some result
  | None =>
      match reassociate raw with
      | Some result => Some result
      | None =>
          match batch_beta raw with
          | Some result => Some result
          | None => spine_root env unfolds delta Relevant raw
          end
      end
  end.

Definition comparison_base env unfolds delta raw :=
  match numeral_view raw with
  | Some result => Some result
  | None => comparison_nonliteral env unfolds delta raw
  end.

(** Descend only along the head of an application or the receiver of a
    projection. This structural descent never visits an argument or binder
    body. The caller's fuel counts each resulting head step. *)
Fixpoint comparison_root env unfolds delta r raw {struct raw} : option L.term :=
  match r with
  | Irrelevant => None
  | Relevant =>
      match comparison_base env unfolds delta raw with
      | Some result => Some result
      | None =>
          match raw with
          | L.proj p receiver =>
              option_map (L.proj p) (comparison_root env unfolds delta Relevant receiver)
          | L.app (L.proj p receiver as head) (first :: rest) =>
              option_map (fun next => L.app next (first :: rest))
                (comparison_root env unfolds delta Relevant head)
          | _ => None
          end
      end
  end.

Section TypedSteps.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context {Sigma : global_env_ext} (wfSigma : wf Sigma).

Lemma step_beta delta Gamma na lnA body value A B b a sA sB :
  relevance_of_sort sB = Relevant ->
  TemplateLNTyping.realizes Sigma delta Gamma ->
  lift_typing typing Sigma Gamma (j_vass_s na A sA) ->
  Sigma ⨾ Gamma ,, vass na sA A ⊢ B : tSort sB ->
  Sigma ⨾ Gamma ,, vass na sA A ⊢ b : B ->
  Sigma ⨾ Gamma ⊢ a : A ->
  trans A = L.close (C.assignment delta) lnA ->
  trans b = L.close_at 1 (C.assignment delta) body ->
  trans a = L.close (C.assignment delta) value ->
  L.locally_closed value ->
  (step delta (relevance_of_sort sB) (L.app (L.lam na lnA body) [value]) =
    Some (L.instantiate [value] body)) *
  annotated_step (Sigma := Sigma) delta Gamma
    (L.app (L.lam na lnA body) [value]) (L.instantiate [value] body)
    (tApp na sA sB A B (tLambda na sA sB A B b) a) (B {0 := a}).
Proof.
  intros relevant realization domain codomain typed argument erasedA erasedb eraseda closed.
  split.
  - rewrite relevant. cbn [step]. now rewrite instantiate_one_closed.
  - eapply (annotated_beta wfSigma); eassumption.
Qed.

Lemma step_zeta delta Gamma na lnA body value A B b a sA sB :
  relevance_of_sort sB = Relevant ->
  TemplateLNTyping.realizes Sigma delta Gamma ->
  lift_typing typing Sigma Gamma
    (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
  Sigma ⨾ Gamma ,, vdef na sA a A ⊢ b : B ->
  Sigma ⨾ Gamma ,, vdef na sA a A ⊢ B : tSort sB ->
  trans A = L.close (C.assignment delta) lnA ->
  trans b = L.close_at 1 (C.assignment delta) body ->
  trans a = L.close (C.assignment delta) value ->
  L.locally_closed value ->
  (step delta (relevance_of_sort sB) (L.letin na value lnA body) =
    Some (L.instantiate [value] body)) *
  annotated_step (Sigma := Sigma) delta Gamma
    (L.letin na value lnA body) (L.instantiate [value] body)
    (tLetIn na sA a A b B) (B {0 := a}).
Proof.
  intros relevant realization domain typed codomain erasedA erasedb eraseda closed.
  split.
  - rewrite relevant. cbn [step]. now rewrite instantiate_one_closed.
  - eapply (annotated_zeta wfSigma); eassumption.
Qed.

Lemma step_definition delta Gamma x n d value :
  TemplateLNTyping.realizes Sigma delta Gamma ->
  C.lookup x delta = Some (n,d) -> C.body d = Some value ->
  (C.binder d).(binder_relevance) = Relevant ->
  (step delta Relevant (L.fvar x) = Some value) *
  { decl : context_decl &
    (nth_error Gamma n = Some decl) *
    annotated_step (Sigma := Sigma) delta Gamma (L.fvar x) value
      (tRel n) (lift0 (S n) decl.(decl_type)) }%type.
Proof.
  intros realization selected stored relevant. split.
  - cbn [step]. now rewrite selected, relevant.
  - eapply (annotated_stored_definition wfSigma); eassumption.
Qed.


Lemma step_constant_sound declarations unfolds delta Gamma r kn u after T :
  trans_global_decls (PCUICEnvironment.declarations (fst_ctx Sigma)) = Some declarations ->
  Sigma ⨾ Gamma ⊢ tConst kn u : T ->
  step_constant declarations unfolds delta r kn u = Some after ->
  annotated_step (Sigma := Sigma) delta Gamma (L.constant kn u) after (tConst kn u) T.
Proof.
  intros translated typed next.
  destruct r; cbn [step_constant] in next; [|discriminate].
  destruct (unfolds kn); [|discriminate].
  destruct (inversion_Const_parts typed) as [decl [declared instance]].
  rewrite (TemplateConversionFoundations.TemplateConversionEnvironment.template_declared_constant
    wfSigma translated kn decl declared) in next.
  cbn [trans_constant_body Ast.Env.cst_relevance Ast.Env.cst_body] in next.
  destruct decl.(cst_relevance); [|discriminate].
  destruct decl.(cst_body) as [body|] eqn:body_found; [|discriminate].
  assert (canonical : Sigma ⨾ Gamma ⊢ tConst kn u : subst_instance u decl.(cst_type)).
  { apply type_Const; [exact (typing_wf_local typed)|exact declared|exact instance]. }
  pose proof (conv_delta _ _ _ kn decl body declared u canonical body_found) as converted.
  pose proof (conversion_retype wfSigma converted typed) as retyped.
  refine {| destination := subst_instance u body;
    source_typed := typed;
    destination_typed := snd (conv_typing wfSigma Gamma _ _ _ retyped);
    step_converted := retyped |}.
  - reflexivity.
  - rewrite TemplateConversionFoundations.TemplateConversionTranslation.trans_subst_instance.
    symmetry. exact (proj2 (TemplateLNReadback.read_sound _ _ _ next)).
Qed.

End TypedSteps.
End TemplateLNBinderStep.
