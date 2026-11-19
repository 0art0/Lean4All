(* Distributed under the terms of the MIT license. *)
(** After an argument-only probe, demanded heads with positive delta height
    are eligible for speculative unfolding. Height zero defers to reference. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFocusStrict
 TemplateConversionDeltaPreference.
Module TemplateDeltaStrictNext.
Definition next_with (height : Ast.term -> nat) (unfold : Ast.term -> option Ast.term)
 (pair : Ast.term * Ast.term) : option (Ast.term * Ast.term) :=
 let unfold := fun t => if Nat.eqb (height t) 0 then None else unfold t in
 let '(left_term,right_term) := pair in
 match Nat.compare (height left_term) (height right_term) with
 | Gt => match unfold left_term with
         | Some next => Some (next,right_term)
         | None => option_map (fun next => (left_term,next)) (unfold right_term) end
 | Lt => match unfold right_term with
         | Some next => Some (left_term,next)
         | None => option_map (fun next => (next,right_term)) (unfold left_term) end
 | Eq => match unfold left_term,unfold right_term with
         | Some next_left,Some next_right => Some (next_left,next_right)
         | Some next_left,None => Some (next_left,right_term)
         | None,Some next_right => Some (left_term,next_right)
         | None,None => None end
 end.
Definition priority_height declarations universes pair subject :=
 if TemplateDeltaStrictFocus.abbreviation declarations universes subject then
   S (Nat.max (TemplateDeltaPreference.height declarations universes pair (fst pair))
              (TemplateDeltaPreference.height declarations universes pair (snd pair)))
 else TemplateDeltaPreference.height declarations universes pair subject.
Definition next_after_probe declarations universes pair :=
 next_with (priority_height declarations universes pair)
  (TemplateDeltaStrictFocus.unfold declarations universes) pair.

Lemma next_with_preserves (P Q : Ast.term -> Type) height unfold left_term right_term pair :
 P left_term -> Q right_term ->
 (forall next, unfold left_term = Some next -> P next) ->
 (forall next, unfold right_term = Some next -> Q next) ->
 next_with height unfold (left_term,right_term) = Some pair -> (P (fst pair) * Q (snd pair))%type.
Proof.
 intros checked_left checked_right unfold_left unfold_right.
 unfold next_with.
 destruct (Nat.eqb (height left_term) 0), (Nat.eqb (height right_term) 0);
 destruct (Nat.compare (height left_term) (height right_term));
 destruct (unfold left_term) as [next_left|] eqn:step_left;
 destruct (unfold right_term) as [next_right|] eqn:step_right;
 cbn; try discriminate; intro same; injection same as <-; cbn; split; eauto.
Qed.
End TemplateDeltaStrictNext.
