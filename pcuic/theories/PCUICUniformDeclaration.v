(* Distributed under the terms of the MIT license. *)
(** Upgrade checked declarations using certificates for their actual
    constructors. No uniformity premise is imposed on unrelated terms. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICUniformParameters PCUICTyping.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma uniform_Alli_sq {A} {P:nat->A->Type} {n l} :
 (forall i x, nth_error l i = Some x -> ∥P (n + i)%nat x∥) ->
 ∥Alli P n l∥.
Proof.
 induction l as [|x l ih] in n |- *; intros at_index.
 - apply sq. constructor.
 - destruct (at_index 0 x eq_refl) as [head].
   rewrite Nat.add_0_r in head.
   assert (tail : ∥Alli P (S n) l∥).
   { apply ih. intros i y found.
     replace (S n + i)%nat with (n + S i)%nat by now rewrite Nat.add_succ_r.
     exact (at_index (S i) y found). }
   destruct tail as [tail]. apply sq. now constructor.
Qed.

Section Declarations.
Context {cf:checker_flags}{gc:GuardChecker}.
Let comparison := convSpec0 typing.
Let judgments := lift_typing typing.

Lemma uniform_on_inductive Σ kn md
 (checked:@on_inductive (comparison_positivity_criterion comparison) judgments Σ kn md)
 (certificates:forall i body, nth_error md.(ind_bodies) i=Some body ->
   forall cd,In cd body.(ind_ctors) -> ∥constructor_uniform comparison Σ kn md cd.(cstr_type)∥):
 ∥@on_inductive (uniform_comparison_positivity_criterion comparison) judgments Σ kn md∥.
Proof.
 destruct checked as [bodies params count variance recursive_bound].
 assert(converted:∥Alli(fun i body=>
   @on_ind_body (uniform_comparison_positivity_criterion comparison) judgments Σ kn md i body)
   0 md.(ind_bodies)∥).
 { apply uniform_Alli_sq. intros i body member.
   pose proof(Alli_nth_error _ _ _ _ _ _ bodies member)as original. cbn in original|-*.
   destruct original as [arityshape aritysort aritytyping cunivs ctors projections sorts relevance].
   assert(newctors:∥@on_constructors (uniform_comparison_positivity_criterion comparison)
     judgments Σ kn md i body body.(ind_indices) body.(ind_ctors) cunivs∥).
   { eapply All2_squash_impl_In;[exact ctors|].
     intros cd levels present _ original.
     destruct(certificates i body member cd present)as[uniform].
     destruct original as [args_length shape typed args indices positive lets].
     apply sq. constructor;try assumption. split;assumption. }
   destruct newctors as [newctors]. apply sq.
   econstructor; eassumption. }
 destruct converted as [newbodies].
 apply sq. constructor;assumption.
Qed.
Fixpoint uniform_declaration_certificates univs retro declarations : Prop :=
 match declarations with
 | [] => True
 | (kn,declaration)::prefix =>
   uniform_declaration_certificates univs retro prefix /\
   match declaration with
   | ConstantDecl _ => True
   | InductiveDecl md => forall i body,nth_error md.(ind_bodies)i=Some body ->
     forall cd,In cd body.(ind_ctors) ->
     ∥constructor_uniform comparison (mk_global_env univs prefix retro,md.(ind_universes))
       kn md cd.(cstr_type)∥
   end
 end.

Lemma uniform_global_declarations univs retro declarations
 (checked:@on_global_decls (comparison_positivity_criterion comparison) judgments univs retro declarations):
 uniform_declaration_certificates univs retro declarations ->
 ∥@on_global_decls (uniform_comparison_positivity_criterion comparison) judgments univs retro declarations∥.
Proof.
 induction checked as[|prefix kn declaration checked ih step];intro certificates.
 - apply sq. constructor.
 - destruct certificates as[earlier current]. destruct(ih earlier)as[earlier_checked].
   destruct step as[fresh udecl universes typed]. destruct declaration as[constant|md].
   + apply sq. econstructor;[exact earlier_checked|]. constructor;assumption.
   + destruct(uniform_on_inductive _ _ _ typed current)as[typed_uniform].
     apply sq. econstructor;[exact earlier_checked|]. constructor;assumption.
Qed.

Lemma uniform_global_environment Σ
 (checked:@wf (comparison_positivity_criterion comparison) cf gc Σ)
 (certificates:uniform_declaration_certificates Σ.(universes) Σ.(retroknowledge) Σ.(declarations)):
 ∥@wf (uniform_comparison_positivity_criterion comparison) cf gc Σ∥.
Proof.
 destruct checked as[universes checked].
 destruct(uniform_global_declarations _ _ _ checked certificates)as[declarations].
 apply sq. split;assumption.
Qed.

End Declarations.
