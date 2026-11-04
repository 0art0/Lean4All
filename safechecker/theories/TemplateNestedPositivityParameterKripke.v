(* Distributed under the terms of the MIT license. *)
(** Higher-order parameter candidates must survive the fresh symbolic heads
    introduced by opening containers. A function is therefore tested in every
    extension of its active-head list, with the domain and codomain at that
    extension. Pointwise codomain monotonicity alone would not suffice: the
    domain can acquire additional computable arguments in an extension.

    These constructions prove the required extension laws. They do not yet
    interpret PCUIC types or discharge declaration computability. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity
 TemplateNestedPositivityTypedExhaustive TemplateNestedPositivityParameterComputability
 TemplateNestedPositivityParameterHeads.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Record nested_head_candidate := {
 nested_head_candidate_at : list nested_template_head -> nested_parameter_candidate;
 nested_head_candidate_extension : forall small large,incl small large -> forall t,
   nested_parameter_holds(nested_head_candidate_at small)t ->
   nested_parameter_holds(nested_head_candidate_at large)t
}.

Definition nested_argument_head_candidate
 (declarations:Ast.Env.global_declarations)(constraints:nested_positivity_environment)
 (kn:kername)(rec:list bool)(depth:nat):nested_head_candidate.
Proof.
 refine {|nested_head_candidate_at:=fun heads=>nested_argument_candidate declarations constraints kn heads rec depth|}.
 intros. eapply nested_argument_candidate_heads;eassumption.
Defined.

Definition nested_constructor_head_candidate
 (declarations:Ast.Env.global_declarations)(constraints:nested_positivity_environment)
 (kn:kername)(rec:list bool)(depth:nat)(head:inductive)(u:Instance.t):nested_head_candidate.
Proof.
 refine {|nested_head_candidate_at:=fun heads=>nested_constructor_candidate declarations constraints kn heads rec depth head u|}.
 intros. eapply nested_constructor_candidate_heads;eassumption.
Defined.

Definition nested_opaque_head_candidate:nested_head_candidate.
Proof.
 refine {|nested_head_candidate_at:=fun _=>nested_opaque_candidate|}.
 intros;exact I.
Defined.

Definition nested_head_function_at {I}(argument:I->Ast.term)
 (domain:list nested_template_head->I->Prop)(codomain:I->nested_head_candidate)
 (heads:list nested_template_head):nested_parameter_candidate.
Proof.
 refine {|nested_parameter_holds:=fun f=>forall future,incl heads future ->
   forall supplied,domain future supplied ->
   nested_parameter_holds(nested_head_candidate_at(codomain supplied)future)
     (Ast.mkApps f[argument supplied])|}.
 intros na A body arg rest computed future extended supplied admissible.
 rw AstUtils.mkApps_app. cbn[app]. apply nested_parameter_beta.
 rw -AstUtils.mkApps_app. exact(computed future extended supplied admissible).
Defined.

Definition nested_head_function_candidate {I}(argument:I->Ast.term)
 (domain:list nested_template_head->I->Prop)(codomain:I->nested_head_candidate):
 nested_head_candidate.
Proof.
 refine {|nested_head_candidate_at:=nested_head_function_at argument domain codomain|}.
 intros small large included f computed future extended supplied admissible.
 refine(computed future _ supplied admissible).
 intros h member. apply extended,included,member.
Defined.

Lemma nested_head_computable_application {I} argument domain codomain heads future f (arg:I)
 (computed:nested_parameter_holds
   (nested_head_candidate_at(nested_head_function_candidate argument domain codomain)heads)f)
 (extended:incl heads future)(admissible:domain future arg):
 nested_parameter_holds(nested_head_candidate_at(codomain arg)future)
   (Ast.mkApps f[argument arg]).
Proof. exact(computed future extended arg admissible). Qed.

Lemma nested_head_computable_lambda {I} argument domain codomain heads na A body
 (computed:forall future,incl heads future -> forall supplied:I,domain future supplied ->
   nested_parameter_holds(nested_head_candidate_at(codomain supplied)future)
     (Ast.subst0[argument supplied]body)):
 nested_parameter_holds
   (nested_head_candidate_at(nested_head_function_candidate argument domain codomain)heads)
   (Ast.tLambda na A body).
Proof.
 intros future extended supplied admissible.
 change(nested_parameter_holds(nested_head_candidate_at(codomain supplied)future)
   (Ast.mkApps(Ast.tLambda na A body)(argument supplied::[]))).
 apply nested_parameter_beta. exact(computed future extended supplied admissible).
Qed.

(** Opening adds a marker in front of the current active heads. This law
    applies to higher-order candidates as well as to inspection candidates. *)
Corollary nested_head_computable_under_opening candidate heads marker u t
 (computed:nested_parameter_holds(nested_head_candidate_at candidate heads)t):
 nested_parameter_holds(nested_head_candidate_at candidate((marker,u)::heads))t.
Proof.
 eapply nested_head_candidate_extension;[|exact computed].
 intros h member;now right.
Qed.
