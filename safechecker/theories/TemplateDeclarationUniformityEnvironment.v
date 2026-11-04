(* Distributed under the terms of the MIT license. *)
(** Validate recorded prefixes on checked declarations, oldest first. Each
    block is inspected against its completed prefix and its staged arities.
    This pass is shared by ordinary and nested environment checking. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateUniformityPrimitives
 TemplateDeclarationUniformity UniformPrefixSelection.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Fixpoint declaration_uniform_bodies declarations environment kn md start bodies : partial bool :=
 match bodies with
 | [] => p_ret true
 | body :: rest =>
   p_bind (declaration_uniform_constructors declarations environment kn md start body.(Ast.Env.ind_ctors))
     (fun accepted => if accepted then
       declaration_uniform_bodies declarations environment kn md (S start) rest
       else p_ret false)
 end.

Definition declaration_uniform_block declarations environment kn md : partial bool :=
 if Nat.leb md.(Ast.Env.ind_npars_rec) md.(Ast.Env.ind_npars) then
   declaration_uniform_bodies declarations environment kn md 0 md.(Ast.Env.ind_bodies)
 else p_ret false.

Fixpoint declaration_uniform_environment environment declarations : partial bool :=
 match declarations with
 | [] => p_ret true
 | (kn, declaration) :: prefix =>
   p_bind (declaration_uniform_environment environment prefix) (fun accepted =>
     if accepted then match declaration with
       | Ast.Env.ConstantDecl _ => p_ret true
       | Ast.Env.InductiveDecl md => declaration_uniform_block prefix environment kn md
       end
     else p_ret false)
 end.

Definition validate_declaration_uniformity (checked : Ast.Env.global_env) : partial (option Ast.Env.global_env) :=
 let environment := {| nested_global_constraints := checked.(Ast.Env.universes).2;
   nested_retroknowledge := checked.(Ast.Env.retroknowledge) |} in
 p_bind (declaration_uniform_environment environment checked.(Ast.Env.declarations))
   (fun accepted => p_ret (if accepted then Some checked else None)).

Definition with_declaration_uniformity (check : partial (option Ast.Env.global_env)) :=
 p_bind check (fun result => match result with
   | Some checked => validate_declaration_uniformity checked
   | None => p_ret None end).

Lemma declaration_uniform_constructors_observations declarations environment kn md i constructors :
 declaration_uniform_constructors declarations environment kn md i constructors ↦ true ->
 forall cd, In cd constructors -> declaration_uniform_constructor declarations environment kn md i cd ↦ true.
Proof.
 induction constructors as [|head rest ih]; intros execution cd member; [contradiction|].
 apply uniform_bind_observation in execution as [[|] [first tail]].
 - destruct member as [<-|member]; [exact first|exact (ih tail cd member)].
 - apply uniform_return_observation in tail. discriminate.
Qed.

Fixpoint declaration_uniform_environment_observations environment declarations : Prop :=
 match declarations with
 | [] => True
 | (kn, declaration) :: prefix =>
   declaration_uniform_environment_observations environment prefix /\
   match declaration with
   | Ast.Env.ConstantDecl _ => True
   | Ast.Env.InductiveDecl md => declaration_uniform_block prefix environment kn md ↦ true
   end
 end.

Lemma declaration_uniform_environment_observed environment declarations :
 declaration_uniform_environment environment declarations ↦ true ->
 declaration_uniform_environment_observations environment declarations.
Proof.
 induction declarations as [|[kn declaration] prefix ih]; intro execution; [exact I|].
 apply uniform_bind_observation in execution as [[|] [earlier current]].
 - split; [now apply ih|]. destruct declaration; [exact I|exact current].
 - apply uniform_return_observation in current. discriminate.
Qed.

Lemma with_declaration_uniformity_observed check checked :
 with_declaration_uniformity check ↦ Some checked ->
 check ↦ Some checked /\ validate_declaration_uniformity checked ↦ Some checked.
Proof.
 intro execution. apply uniform_bind_observation in execution as [[candidate|] [first rest]].
 - unfold validate_declaration_uniformity in rest.
   apply uniform_bind_observation in rest as [[|] [validated returned]].
   + apply uniform_return_observation in returned. inversion returned; subst.
     split; [exact first|]. eapply hasdef_bind; [exact validated|apply hasdef_ret].
   + apply uniform_return_observation in returned. discriminate.
 - apply uniform_return_observation in rest. discriminate.
Qed.

Lemma declaration_uniform_bodies_observed declarations environment kn md start bodies :
 declaration_uniform_bodies declarations environment kn md start bodies ↦ true ->
 forall i body,nth_error bodies i=Some body ->
 declaration_uniform_constructors declarations environment kn md (start+i) body.(Ast.Env.ind_ctors) ↦ true.
Proof.
 induction bodies as[|head rest ih] in start|-*;intros execution i body member;
   [destruct i;discriminate|].
 apply uniform_bind_observation in execution as[[|][first tail]];
   [|apply uniform_return_observation in tail;discriminate].
 destruct i.
 - inversion member;subst. now rw Nat.add_0_r.
 - replace(start+S i)with(S start+i)by lia. exact(ih _ tail _ _ member).
Qed.

Lemma declaration_uniform_constructors_total declarations environment kn md i constructors
 (total:forall cd,In cd constructors -> exists answer,
   declaration_uniform_constructor declarations environment kn md i cd ↦ answer):
 exists answer,declaration_uniform_constructors declarations environment kn md i constructors ↦ answer.
Proof.
 induction constructors as[|head rest ih].
 - eexists. apply hasdef_ret.
 - destruct(total head (or_introl eq_refl))as[[|] first].
   + destruct(ih (fun cd member=>total cd (or_intror member)))as[answer tail].
     exists answer. eapply hasdef_bind;eassumption.
   + exists false. eapply hasdef_bind;[exact first|apply hasdef_ret].
Qed.

Lemma declaration_uniform_bodies_total declarations environment kn md start bodies
 (total:forall i body,nth_error bodies i=Some body -> forall cd,In cd body.(Ast.Env.ind_ctors) ->
   exists answer,declaration_uniform_constructor declarations environment kn md (start+i) cd ↦ answer):
 exists answer,declaration_uniform_bodies declarations environment kn md start bodies ↦ answer.
Proof.
 induction bodies as[|head rest ih] in start,total|-*.
 - exists true. apply hasdef_ret.
 - assert(first:exists answer,declaration_uniform_constructors declarations environment kn md start head.(Ast.Env.ind_ctors) ↦ answer).
   { apply declaration_uniform_constructors_total. intros cd member.
     specialize(total 0 head eq_refl cd member). now rw Nat.add_0_r in total. }
   destruct first as[[|] first].
   + destruct(ih (S start))as[answer tail].
     * intros i body member cd present.
       specialize(total (S i) body member cd present).
       replace(start+S i)with(S start+i)in total by lia. exact total.
     * exists answer. eapply hasdef_bind;eassumption.
   + exists false. eapply hasdef_bind;[exact first|apply hasdef_ret].
Qed.
