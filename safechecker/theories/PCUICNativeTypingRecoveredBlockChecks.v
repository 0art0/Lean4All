(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes config.
From MetaRocq.PCUIC Require Import PCUICTyping PCUICWfUniverses PCUICReflect.
From MetaRocq.Template Require Import Loader Ast.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingReification
  PCUICNativeTypingAnnotationOracle PCUICNativeTypingAnnotation
  PCUICNativeTypingRecoveredTypes.


From MetaRocq.SafeChecker Require Import PCUICNativeTypingRecoveredBlock.

(** This is the exact shape equality required by [on_constructor.cstr_eq],
    including the recovered sort and type annotations on every telescope node. *)
Definition recovered_constructor_canonical (body : NEP.one_inductive_body)
    (cd : NEP.constructor_body) : Prop :=
 cd.(NEP.cstr_type) =
 NEP.it_mkProd_or_LetIn recovered_typing_block.(NEP.ind_params)
   (NEP.it_sort_of_prod cd.(NEP.cstr_args) body.(NEP.ind_sort))
   (NEP.it_mkProd_or_LetIn cd.(NEP.cstr_args) body.(NEP.ind_sort)
     (NP.cstr_concl native_owner.(inductive_mind) recovered_typing_block 0 cd)).
Definition recovered_constructor_canonicalb (body : NEP.one_inductive_body)
 (cd : NEP.constructor_body) :=
 eqb cd.(NEP.cstr_type)
 (NEP.it_mkProd_or_LetIn recovered_typing_block.(NEP.ind_params)
   (NEP.it_sort_of_prod cd.(NEP.cstr_args) body.(NEP.ind_sort))
   (NEP.it_mkProd_or_LetIn cd.(NEP.cstr_args) body.(NEP.ind_sort)
     (NP.cstr_concl native_owner.(inductive_mind) recovered_typing_block 0 cd))).
Example recovered_typing_metadata_canonicalb :
 forallb (fun body => forallb (recovered_constructor_canonicalb body) body.(NEP.ind_ctors))
 recovered_typing_block.(NEP.ind_bodies) = true.
Proof. vm_compute. reflexivity. Qed.

(** Reflect the Boolean comparison instead of normalizing every universe
    proof field in the type of a fourteen-constructor [All] witness. *)
Example recovered_typing_metadata_canonical :
 All (fun body => All (recovered_constructor_canonical body) body.(NEP.ind_ctors))
   recovered_typing_block.(NEP.ind_bodies).
Proof.
 pose proof (forallb_All _ _ recovered_typing_metadata_canonicalb) as bodies.
 eapply All_impl; [exact bodies|]. intros body constructors.
 eapply All_impl; [exact (forallb_All _ _ constructors)|]. intros cd canonical.
 unfold recovered_constructor_canonicalb in canonical.
 apply eqb_eq in canonical. exact canonical.
Qed.

Definition recovered_body_arity (body : NEP.one_inductive_body) :=
 NEP.it_mkProd_or_LetIn recovered_typing_block.(NEP.ind_params)
   (NEP.it_sort_of_prod body.(NEP.ind_indices) (Sort.super body.(NEP.ind_sort)))
   (NEP.it_mkProd_or_LetIn body.(NEP.ind_indices)
     (Sort.super body.(NEP.ind_sort)) (NP.tSort body.(NEP.ind_sort))).
Definition recovered_body_arity_sort (body : NEP.one_inductive_body) :=
 NEP.it_sort_of_prod recovered_typing_block.(NEP.ind_params)
   (NEP.it_sort_of_prod body.(NEP.ind_indices) (Sort.super body.(NEP.ind_sort))).
Example recovered_typing_arities_canonicalb :
 forallb (fun body => eqb body.(NEP.ind_type) (recovered_body_arity body) &&
   eqb body.(NEP.ind_type_sort) (recovered_body_arity_sort body))
   recovered_typing_block.(NEP.ind_bodies) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma recovered_typing_arities_canonical :
 All (fun body => body.(NEP.ind_type) = recovered_body_arity body /\
   body.(NEP.ind_type_sort) = recovered_body_arity_sort body)
   recovered_typing_block.(NEP.ind_bodies).
Proof.
 eapply All_impl; [exact (forallb_All _ _ recovered_typing_arities_canonicalb)|].
 intros body canonical. apply andb_and in canonical as [term sort].
 split; apply eqb_eq; assumption.
Qed.
Example recovered_typing_parameter_count :
 NEP.context_assumptions recovered_typing_block.(NEP.ind_params) =
 recovered_typing_block.(NEP.ind_npars).
Proof. reflexivity. Qed.
Example recovered_typing_constructor_arity_counts :
 forallb (fun body => forallb (fun cd =>
   Nat.eqb (NEP.context_assumptions cd.(NEP.cstr_args)) cd.(NEP.cstr_arity))
   body.(NEP.ind_ctors)) recovered_typing_block.(NEP.ind_bodies) = true.
Proof. vm_compute. reflexivity. Qed.
