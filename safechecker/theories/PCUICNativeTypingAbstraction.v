(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNestedPositivity PCUICPositivityReduction.

Fixpoint uniform_variables (xs ys : list term) : bool :=
 match xs, ys with
 | [], [] => true
 | tRel x :: xs, tRel y :: ys => Nat.eqb x y && uniform_variables xs ys
 | _, _ => false
 end.
Lemma uniform_variables_sound xs ys : uniform_variables xs ys -> xs = ys.
Proof.
 revert ys. induction xs as [|x xs ih]; intros ys equal.
 - destruct ys; [reflexivity|discriminate].
 - destruct ys as [|y ys].
   + destruct x; discriminate.
   + destruct x; try discriminate; destruct y; try discriminate.
 cbn in equal. apply andb_prop in equal as [first rest].
 apply PeanoNat.Nat.eqb_eq in first. subst. f_equal. now apply ih.
Qed.
Fixpoint abstraction_collect {A} (xs : list (option A)) : option (list A) :=
 match xs with [] => Some [] | x :: xs =>
 match x, abstraction_collect xs with Some x, Some xs => Some (x :: xs) | _, _ => None end end.
Fixpoint checked_native_abstraction (owner marker : inductive) (u : Instance.t) nrec
 (t : term) (parameters : list term) : option term :=
 if no_ind_occ owner.(inductive_mind) t then Some t else
 match t with
 | tInd i v args =>
   if eqb i owner then
     if eqb v u && uniform_variables (firstn nrec args) parameters &&
        forallb (no_ind_occ owner.(inductive_mind)) args
     then Some (tInd marker u (skipn nrec args)) else None
   else if negb (eqb i.(inductive_mind) owner.(inductive_mind)) then
     option_map (tInd i v) (abstraction_collect
       (map (fun t => checked_native_abstraction owner marker u nrec t parameters) args))
   else None
 | tProd na sA sB A B =>
   match checked_native_abstraction owner marker u nrec A parameters,
         checked_native_abstraction owner marker u nrec B (map (lift 1 0) parameters) with
   | Some A, Some B => Some (tProd na sA sB A B) | _, _ => None end
 | tLambda na sA sB A B b =>
   match checked_native_abstraction owner marker u nrec A parameters,
         checked_native_abstraction owner marker u nrec b (map (lift 1 0) parameters) with
   | Some A, Some b => Some (tLambda na sA sB A B b) | _, _ => None end
 | _ => None
 end.

Lemma checked_native_abstraction_sound Σ owner marker u nrec :
 forall t parameters Γ result,
 checked_native_abstraction owner marker u nrec t parameters = Some result ->
 abstract_nested_constructor Σ owner marker u nrec parameters Γ t result.
Proof.
 fix derive 1. intros t parameters Γ result checked.
 destruct t; cbn [checked_native_abstraction] in checked;
 try (lazymatch type of checked with (if ?b then _ else _) = _ => destruct b eqn:free end);
 try solve [inversion checked; subst; apply anc_closed; assumption || reflexivity];
 try discriminate.
 all: try solve [
   repeat lazymatch type of checked with
   | context[checked_native_abstraction ?o ?m ?v ?n ?x ?ps] =>
     let step := fresh "step" in
     destruct (checked_native_abstraction o m v n x ps) eqn:step
   end; try discriminate;
   inversion checked; subst;
   first [eapply anc_product|eapply anc_lambda]; eapply derive; eassumption].

 destruct (eqb ind owner) eqn:own.
 - apply eqb_eq in own. subst ind.
   destruct ((eqb ui u && uniform_variables (firstn nrec args) parameters) &&
     forallb (no_ind_occ owner.(inductive_mind)) args) eqn:valid; try discriminate.
   apply andb_prop in valid as [prefix absent].
   apply andb_prop in prefix as [instance variables].
   apply eqb_eq in instance. subst ui. inversion checked; subst result.
   apply anc_recursive.
   + apply uniform_variables_sound in variables. rewrite <- variables.
     apply All2_refl. intros x. exists x. split; [apply up_reduct_red; apply pos_red_refl|constructor].
   + now apply forallb_All_box.
 - destruct (negb (eqb ind.(inductive_mind) owner.(inductive_mind))) eqn:foreign;
     try discriminate.
   destruct (abstraction_collect
     (map (fun t => checked_native_abstraction owner marker u nrec t parameters) args))
     as [outputs|] eqn:children; try discriminate.
   inversion checked; subst result.
   apply anc_inductive; [now apply ReflectEq.neqb|].
   clear free checked own foreign.
   revert args outputs children. fix fields 1. intros args outputs children.
   destruct args as [|a args].
   + cbn [map abstraction_collect] in children. inversion children; constructor.
   + cbn [map abstraction_collect] in children.
     destruct (checked_native_abstraction owner marker u nrec a parameters)
       as [a'|] eqn:child; try discriminate.
     destruct (abstraction_collect
       (map (fun t => checked_native_abstraction owner marker u nrec t parameters) args))
       as [rest|] eqn:tail; try discriminate.
     inversion children; subst outputs.
     apply All2_cons; [eapply derive; exact child|eapply fields; exact tail].
Qed.
