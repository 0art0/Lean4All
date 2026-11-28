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

(** The uniform criterion supplies both certificates for each constructor.
    The temporary arity view has no constructors. *)
Lemma uniform_positivity_constructors Σ kn md
    (checked : @on_inductive (uniform_comparison_positivity_criterion comparison)
      judgments Σ kn md) :
  positive_mutual_inductive_body
    (fun i cd => comparison_positive_constructor comparison Σ kn md i [] cd.(cstr_type) *
      constructor_uniform comparison Σ kn md cd.(cstr_type)) md.
Proof.
  destruct (on_inductive_positive checked) as [staged|positive]; [|exact positive].
  unfold positive_mutual_inductive_body.
  rewrite <- (f_equal ind_bodies staged).
  cbn [arities_decl ind_bodies].
  generalize 0.
  induction md.(ind_bodies) as [|body bodies ih]; intros i; cbn; constructor.
  - constructor.
  - apply ih.
Qed.

Lemma uniform_on_inductive Σ kn md
 (checked:@on_inductive (comparison_positivity_criterion comparison) judgments Σ kn md)
 (certificates:forall i body, nth_error md.(ind_bodies) i=Some body ->
   forall cd,In cd body.(ind_ctors) -> ∥constructor_uniform comparison Σ kn md cd.(cstr_type)∥):
 ∥@on_inductive (uniform_comparison_positivity_criterion comparison) judgments Σ kn md∥.
Proof.
 destruct checked as [bodies params count variance recursive_bound positive].
 destruct positive as [arities | positive].
 - apply sq. constructor; try assumption. now left.
 - assert (uniform : ∥positive_mutual_inductive_body
     (fun i cd => comparison_positive_constructor comparison Σ kn md i [] cd.(cstr_type) *
       constructor_uniform comparison Σ kn md cd.(cstr_type)) md∥).
   { apply uniform_Alli_sq. intros i body member. rewrite Nat.add_0_l.
     pose proof (Alli_nth_error _ _ _ _ _ _ positive member) as original.
     apply All_sq, In_All. intros cd present. apply box.
     destruct (All_In _ _ _ present original) as [accepted].
     destruct (certificates i body member cd present) as [uniform].
     exact (sq (accepted, uniform)). }
   destruct uniform as [positive_uniform].
   apply sq. constructor; try assumption. now right.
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
