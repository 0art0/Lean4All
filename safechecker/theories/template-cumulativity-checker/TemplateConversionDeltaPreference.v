(* Distributed under the terms of the MIT license. *)
(** Read-only priorities for demanded delta steps. These observations do not
    establish conversion, perform reduction, or inspect unrelated arguments.
    The selected step still unfolds the original body through strict focus. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames Reflect.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion
 TemplateConversionDeltaFocus TemplateConversionDeltaFocusStrict.

Module TemplateDeltaPreference.
Import ListNotations TemplateDeltaFocus.

(** Follow only a head spine, ignoring binder types and application arguments.
    In particular, this does not evaluate proof arguments or a case motive. *)
Fixpoint head_alias (target : kername) (body : term) : bool :=
 match body with
 | tConst name _ => eqb name target
 | tLambda _ _ body | tLetIn _ _ _ body | tCast body _ _ => head_alias target body
 | tApp function _ => head_alias target function
 | tProj _ source => head_alias target source
 | _ => false
 end.

(** A dictionary constructor can contain the other dictionary as a field.
    Observe only field heads, without reducing fields or visiting arguments. *)
Fixpoint constructor_dependency (target : kername) (body : term) : bool :=
 match body with
 | tLambda _ _ body | tLetIn _ _ _ body | tCast body _ _ =>
     constructor_dependency target body
 | tApp (tConstruct _ _ _) fields => existsb (head_alias target) fields
 | _ => head_alias target body
 end.

Fixpoint projected_context (inside : delta_context) : bool :=
 match inside with
 | dc_projection _ _ => true
 | dc_application inside _ | dc_argument _ _ inside _ | dc_case _ _ inside _ =>
     projected_context inside
 | dc_hole => false
 end.

(** A getter reads a supplied record (possibly through other projections),
    rather than computing a producer and projecting its result. In particular,
    the projection in a course-of-values recursor is not a dictionary getter. *)
Fixpoint projection_source (source : term) : bool :=
 match source with
 | tRel _ => true
 | tProj _ source | tCast source _ _ => projection_source source
 | _ => false
 end.

Definition field_branch (branch : branch term) : bool :=
 match branch.(bbody) with
 | tRel index => Nat.ltb index (List.length branch.(bcontext))
 | _ => false
 end.

(** Only expose genuine argument getters before argument congruence. A let-bound
    source may itself be a computed producer, so it retains ordinary scheduling. *)
Fixpoint projection_wrapper (body : term) : bool :=
 match body with
 | tLambda _ _ body | tCast body _ _ => projection_wrapper body
 | tApp function _ => projection_wrapper function
 | tProj _ source => projection_source source
 | tCase _ _ source branches =>
     projection_source source &&
     match branches with [] => false | _ => forallb field_branch branches end
 | _ => false
 end.

Fixpoint head_name (body : term) : option kername :=
 match body with
 | tConst name _ => Some name
 | tLambda _ _ body | tLetIn _ _ _ body | tCast body _ _ => head_name body
 | tApp function _ => head_name function
 | _ => None
 end.

(** Also recognise one transparent alias of a projection. This is an indexed
    head observation, not an environment traversal or recursive body search. *)
Definition projection_body declarations raw : bool :=
 if projection_wrapper raw then true else
 match head_name raw with
 | Some name => match template_lookup declarations name with
   | Some (Env.ConstantDecl body) =>
     match body.(Env.cst_height), body.(Env.cst_body) with
     | S _, Some source => projection_wrapper source
     | _, _ => false
     end
   | _ => false
   end
 | None => false
 end.

Definition preferred declarations universes (left right : term) : option kername :=
 match TemplateDeltaStrictFocus.focus declarations universes left,
       TemplateDeltaStrictFocus.focus declarations universes right with
 | Some (tConst left_name _, left_context), Some (tConst right_name _, right_context) =>
   if eqb left_name right_name then None else
   match template_lookup declarations left_name, template_lookup declarations right_name with
   | Some (Env.ConstantDecl left_body), Some (Env.ConstantDecl right_body) =>
     match left_body.(Env.cst_height), right_body.(Env.cst_height),
           left_body.(Env.cst_body), right_body.(Env.cst_body) with
     | S _, S _, Some left_raw, Some right_raw =>
       let projected := projected_context left_context || projected_context right_context in
       let depends := if projected then constructor_dependency else head_alias in
       match depends right_name left_raw, depends left_name right_raw with
       | true, false => Some left_name
       | false, true => Some right_name
       | _, _ =>
         match projected_context left_context || projection_body declarations left_raw,
               projected_context right_context || projection_body declarations right_raw with
         | true, false => Some left_name
         | false, true => Some right_name
         | _, _ => None
         end
       end
     | _, _, _, _ => None
     end
   | _, _ => None
   end
 | _, _ => None
 end.

(** Zero height always takes precedence. With no asymmetric observation use
    the existing heights. Priorities change only which original step is tried. *)
Definition height declarations universes (pair : term * term) : term -> nat :=
 match preferred declarations universes pair.1 pair.2 with
 | None => TemplateDeltaStrictFocus.height declarations universes
 | Some name => fun subject =>
   match TemplateDeltaStrictFocus.height declarations universes subject with
   | 0 => 0
   | S _ =>
     match TemplateDeltaStrictFocus.constant declarations universes subject with
     | Some head => if eqb head name then 2 else 1
     | None => 0
     end
   end
 end.

(** Matching transparent projection wrappers can discard arguments. Expose
    them before invoking independent comparisons of those arguments. A zero
    height or any unrecognised body retains the ordinary argument probe. *)
Definition before_arguments declarations universes (left right : term) : bool :=
 match TemplateDeltaStrictFocus.constant declarations universes left,
       TemplateDeltaStrictFocus.constant declarations universes right with
 | Some left_name, Some right_name =>
   if eqb left_name right_name then
    match template_lookup declarations left_name with
    | Some (Env.ConstantDecl body) =>
      match body.(Env.cst_height), body.(Env.cst_body) with
      | S _, Some raw => projection_body declarations raw
      | _, _ => false
      end
    | _ => false
    end
   else false
 | _, _ => false
 end.

End TemplateDeltaPreference.
