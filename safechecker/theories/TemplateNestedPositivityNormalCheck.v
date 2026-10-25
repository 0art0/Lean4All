(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivityAbstractionNormal TemplateNestedPositivityAbstractionTotal.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Fixpoint nested_abstraction_normalb declarations (t:Ast.term) : bool :=
 match t with
 | Ast.tProd _ A B | Ast.tLambda _ A B =>
   nested_abstraction_normalb declarations A && nested_abstraction_normalb declarations B
 | Ast.tInd _ _ => true
 | Ast.tApp (Ast.tInd _ _) args =>
   match args with []=>false | _::_=>forallb(nested_abstraction_normalb declarations) args end
 | _ => match direct_positivity_reduct declarations t with None=>true | Some _=>false end
 end.
Lemma nested_normal_leaf declarations t
 (red:direct_positivity_reduct declarations t=None)
 (binder:match t with Ast.tProd _ _ _ | Ast.tLambda _ _ _=>False | _=>True end)
 (inductive_head:match fst(AstUtils.decompose_app t) with Ast.tInd _ _=>False | _=>True end) :
 nested_abstraction_normal declarations t.
Proof.
 constructor; [exact red| |].
 - intros ind u args shape. rw shape in inductive_head. exact(False_rect _ inductive_head).
 - intros child step. inversion step; subst; try contradiction; try congruence.
   rw H in inductive_head. exact(False_rect _ inductive_head).
Qed.

Theorem nested_abstraction_normalb_sound declarations : forall t,
 nested_abstraction_normalb declarations t=true -> nested_abstraction_normal declarations t.
Proof.
 fix build 1. intro t. destruct t; intro valid.
 all: try (eapply nested_normal_leaf; [|exact I|exact I];
   cbn[nested_abstraction_normalb] in valid;
   destruct(direct_positivity_reduct declarations _) eqn:red; [discriminate|reflexivity]).
 all: try (exact(nested_abstraction_normal_inductive declarations _ _ [] All_nil)).
 - apply andb_and in valid as [domain body]. apply nested_abstraction_normal_product.
   + exact(build _ domain).
   + exact(build _ body).
 - apply andb_and in valid as [domain body]. apply nested_abstraction_normal_lambda.
   + exact(build _ domain).
   + exact(build _ body).
 - destruct t;
     try (eapply nested_normal_leaf; [|exact I|exact I];
       cbn[nested_abstraction_normalb] in valid;
       destruct(direct_positivity_reduct declarations _) eqn:red; [discriminate|reflexivity]).
   destruct args as [|a args]; [discriminate|].
   match goal with
   | |- nested_abstraction_normal _ (Ast.tApp (Ast.tInd ?ind ?inst) ?xs) =>
     change(nested_abstraction_normal declarations (Ast.mkApps (Ast.tInd ind inst) xs))
   end.
   apply nested_abstraction_normal_inductive.
   change(forallb(nested_abstraction_normalb declarations)(a::args)=true) in valid.
   revert valid. generalize(a::args) as xs. fix traverse 1. intros xs valid.
   destruct xs as [|x xs]; [constructor|]. apply andb_and in valid as [first rest].
   constructor; [exact(build _ first)|exact(traverse _ rest)].
Qed.

Theorem nested_abstraction_normalb_complete declarations t :
 nested_abstraction_normal declarations t -> nested_abstraction_normalb declarations t=true.
Proof.
 intro normal. induction normal as [t reduced canonical children ih].
 destruct t; cbn[nested_abstraction_normalb]; try (rw reduced; reflexivity); try reflexivity.
 - apply andb_and. split; apply ih; constructor.
 - apply andb_and. split; apply ih; constructor.
 - destruct t; try (rw reduced; reflexivity).
   destruct args as [|a args].
   + specialize(canonical _ _ [] eq_refl). discriminate.
   + apply forallb_forall. intros child member. apply ih.
     eapply nad_argument; [reflexivity|exact member].
Qed.
