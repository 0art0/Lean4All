(* Distributed under the terms of the MIT license. *)
(** Dependency heights are scheduling hints, not typing or conversion data.
    A definition has one plus the largest stored height in its body; constants
    without a body have height zero. No traversal of dependency bodies is needed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Template Require Import Ast.
Import ListNotations.
Definition maximum_height := List.fold_right Nat.max 0.
Fixpoint term_dependency_height (lookup : kername -> nat) (t : term) : nat :=
  match t with
  | tConst kn _ => lookup kn
  | tEvar _ args => maximum_height (map (term_dependency_height lookup) args)
  | tCast t _ ty | tProd _ t ty | tLambda _ t ty =>
      Nat.max (term_dependency_height lookup t) (term_dependency_height lookup ty)
  | tLetIn _ value ty body => maximum_height
      [term_dependency_height lookup value; term_dependency_height lookup ty; term_dependency_height lookup body]
  | tApp f args => Nat.max (term_dependency_height lookup f)
      (maximum_height (map (term_dependency_height lookup) args))
  | tCase _ p discr branches => maximum_height
      (term_dependency_height lookup discr :: term_dependency_height lookup p.(preturn) ::
       map (term_dependency_height lookup) p.(pparams) ++
       map (fun b => term_dependency_height lookup b.(bbody)) branches)
  | tProj _ t => term_dependency_height lookup t
  | tFix ds _ | tCoFix ds _ => maximum_height
      (map (fun d => Nat.max (term_dependency_height lookup d.(dtype))
         (term_dependency_height lookup d.(dbody))) ds)
  | tArray _ values value ty => maximum_height
      (term_dependency_height lookup value :: term_dependency_height lookup ty ::
       map (term_dependency_height lookup) values)
  | _ => 0
  end.
Definition constant_definition_height lookup (body : option term) : nat :=
  match body with None => 0 | Some t => S (term_dependency_height lookup t) end.
