(* Distributed under the terms of the MIT license. *)
(** The production focus follows only eliminations demanded by opaque WHNF. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.Common Require Import Universes Kernames.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionDeltaHeights TemplateConversionDeltaFocus.
Module TemplateDeltaStrictFocus.
Import ListNotations.
Import TemplateDeltaFocus.

Definition argument_demanded declarations universes fn (prefix : list term) : bool :=
 match fn with
 | tFix definitions index =>
   match nth_error definitions index, template_fix_relevance definitions index with
   | Some definition, Some Relevant => Nat.eqb definition.(rarg) (length prefix)
   | _, _ => false
   end
 | tConst name instance =>
   if template_quot_registered universes name then
    match template_lookup declarations name with
    | Some (Env.ConstantDecl body) =>
      match body.(Env.cst_body), body.(Env.cst_quot) with
      | None, Some MetaRocq.Common.Environment.QuotLift =>
        match TemplatePartial.template_quot_relevance body instance 5 with
        | Some Relevant => Nat.eqb (length prefix) 5 | _ => false end
      | None, Some MetaRocq.Common.Environment.QuotInd =>
        match TemplatePartial.template_quot_relevance body instance 4 with
        | Some Relevant => Nat.eqb (length prefix) 4 | _ => false end
      | _, _ => false
      end
    | _ => false end
   else false
 | _ => false
 end.

Fixpoint demanded declarations universes (inside : delta_context) : bool :=
 match inside with
 | dc_hole => true
 | dc_application inside _ => demanded declarations universes inside
 | dc_argument fn prefix inside _ =>
   argument_demanded declarations universes fn prefix && demanded declarations universes inside
 | dc_projection _ inside => demanded declarations universes inside
 | dc_case info _ inside _ =>
   match template_inductive declarations info.(ci_ind) with
   | Some (_, body) =>
     match body.(Env.ind_relevance) with
     | Relevant => demanded declarations universes inside
     | Irrelevant => false
     end
   | None => false end
 end.

Definition focus declarations universes subject :=
 match TemplateDeltaFocus.focus declarations subject with
 | Some (constant, inside) =>
   if demanded declarations universes inside then Some (constant, inside) else None
 | None => None end.

Lemma focus_forget declarations universes subject constant inside :
 focus declarations universes subject = Some (constant, inside) ->
 TemplateDeltaFocus.focus declarations subject = Some (constant, inside).
Proof.
 unfold focus. destruct (TemplateDeltaFocus.focus declarations subject) as [[head context]|] eqn:found;
 [|discriminate]. destruct (demanded declarations universes context); [|discriminate].
 intro same. injection same as <- <-. reflexivity.
Qed.

Lemma focus_demanded declarations universes subject constant inside :
 focus declarations universes subject = Some (constant, inside) ->
 demanded declarations universes inside = true.
Proof.
 unfold focus. destruct (TemplateDeltaFocus.focus declarations subject) as [[head context]|];
 [|discriminate]. destruct (demanded declarations universes context) eqn:ready;
 [|discriminate]. intro same. injection same as <- <-. exact ready.
Qed.

Definition constant declarations universes subject :=
 match focus declarations universes subject with
 | Some (tConst name _, _) => Some name | _ => None end.
Definition unfold declarations universes subject :=
 match focus declarations universes subject with
 | Some (constant, inside) =>
   option_map (plug inside) (TemplateDeltaHeights.unfold_head declarations constant)
 | None => None end.
Definition height declarations universes subject :=
 match constant declarations universes subject with
 | Some name =>
   match template_lookup declarations name with
   | Some (Env.ConstantDecl body) => body.(Env.cst_height) | _ => 0 end
 | None => 0 end.
(** Height zero remains deferred even when a hint marks an abbreviation. *)
Definition abbreviation declarations universes subject : bool :=
 match constant declarations universes subject with
 | Some name =>
   match template_lookup declarations name with
   | Some (Env.ConstantDecl body) => body.(Env.cst_abbrev) && negb (Nat.eqb body.(Env.cst_height) 0)
   | _ => false end
 | None => false end.
Definition next declarations universes := TemplateDeltaHeights.next_with
 (constant declarations universes) (height declarations universes)
 (unfold declarations universes).

Lemma unfold_forget declarations universes subject raw :
 unfold declarations universes subject = Some raw ->
 TemplateDeltaFocus.unfold_focus declarations subject = Some raw.
Proof.
 unfold unfold. destruct (focus declarations universes subject) as [[constant inside]|] eqn:focused;
 [|discriminate].
 unfold TemplateDeltaFocus.unfold_focus.
 rewrite (focus_forget _ _ _ _ _ focused). exact (fun computed => computed).
Qed.
End TemplateDeltaStrictFocus.
