(* Distributed under the terms of the MIT license. *)
(** Positive lazy-delta search. Each iteration exposes both operands with delta
    disabled, tries constant congruence, and unfolds only the demanded focused
    head selected by definition heights. A failed search leaves the retained
    comparison in charge of rejection. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionLazyDelta
  TemplateConversionLazyDeltaBackend TemplateConversionDeltaFree
  TemplateConversionDeltaFocusStrictNext TemplateConversionDeltaFocusStrict
  TemplateConversionDeltaPreference.
From Partial Require Import Util Partial PFix.
Local Open Scope type_scope.

Module TemplateLazyHead.
Section Machine.
Context (declarations : Ast.Env.global_declarations)
 (universes : template_universe_comparison)
 `{backend : template_split_driver declarations universes}
 (argument_compare : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool)).

(** Root fallback is deliberately disabled. Child fallback may use the
    independently certified argument comparator; a negative argument probe
    never rejects the original application or unfolds its function. *)
Definition probe_reference (state : Ast.Env.context * bool) t u :=
 if snd state then argument_compare (fst state) t u else p_ret None.
Definition probe_head (state : Ast.Env.context * bool) f g :=
 TemplateLazyDeltaBackend.head_state declarations (fst state) f g.
Definition probe_argument (Γ : Ast.Env.context) (t u : Ast.term) :=
 p_ret (Some ((Γ,true),Γ)).
(** A shared demanded head gets a positive congruence attempt before delta
    reduction, including abbreviations and getters. Otherwise unfolding the
    same operation can expose expensive computations its equal arguments made
    unnecessary. Failure still falls back to the original unfolding policy. *)
Definition defer_arguments t u : bool :=
 let same_head :=
   match TemplateDeltaStrictFocus.constant declarations universes t,
         TemplateDeltaStrictFocus.constant declarations universes u with
   | Some left_name, Some right_name => eqb left_name right_name
   | _, _ => false
   end in
 if same_head then false else
 (TemplateDeltaStrictFocus.abbreviation declarations universes t &&
  TemplateDeltaStrictFocus.abbreviation declarations universes u) ||
 TemplateDeltaPreference.before_arguments declarations universes t u.
Definition arguments_only Γ t u : partial (option bool) :=
 if defer_arguments t u then p_ret None else
 TemplateLazyDelta.compare probe_reference
   (TemplateLazyDeltaBackend.same_constant universes)
   probe_head probe_argument t (Γ,false) u.

Definition query := (Ast.Env.context * (Ast.term * Ast.term))%type.
Definition response (_ : query) := option bool.
Definition observe {A} (p : partial A) : orec query response A :=
 o_grd (defined p) (fun ready => o_ret (value p ready)).
Definition step (q : query) : orec query response (response q) :=
 let '(Γ,(t,u)) := q in
 orec_bind (observe (@TemplateDeltaFree.expose declarations universes backend Γ t)) (fun left =>
 match left with
 | None => o_ret None
 | Some t' =>
 orec_bind (observe (@TemplateDeltaFree.expose declarations universes backend Γ u)) (fun right =>
 match right with
 | None => o_ret None
 | Some u' =>
 if template_partial_shortcut t' u' then o_ret (Some true) else
 orec_bind (observe (arguments_only Γ t' u')) (fun accepted =>
 match accepted with
 | Some true => o_ret (Some true)
 | _ =>
   match TemplateDeltaStrictNext.next_after_probe declarations universes (t',u') with
   | Some next => o_rec (Γ,next) o_ret
   | None => o_ret None
   end
 end)
 end)
 end).
Definition run Γ t u : partial (option bool) :=
 computational_pfix step (Γ,(t,u)).
End Machine.
End TemplateLazyHead.
