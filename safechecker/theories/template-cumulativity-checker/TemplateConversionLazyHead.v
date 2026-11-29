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
(** Comparing the arguments of an open dependent operation can expand its
    recursive parameters much further than unfolding the operation itself.
    Reserve same-head priority for closed computations, closed value prefixes,
    and projected methods with remaining arguments. These are observations of
    syntax only: every accepted comparison still uses the existing oracle. *)
Fixpoint type_arity (raw : Ast.term) : bool :=
 match raw with
 | Ast.tSort _ => true
 | Ast.tProd _ _ body => type_arity body
 | Ast.tCast body _ _ => type_arity body
 | _ => false
 end.
Fixpoint closed_value_prefix (typ : Ast.term) (args : list Ast.term)
 {struct args} : bool :=
 match typ, args with
 | Ast.tProd _ domain body, value :: rest =>
   Ast.closedn 0 value &&
    if type_arity domain then closed_value_prefix body rest
    else match rest with [] => false | _ => true end
 | _, _ => false
 end.
Fixpoint getter_parameters (raw : Ast.term) : nat :=
 match raw with
 | Ast.tLambda _ _ body => S (getter_parameters body)
 | Ast.tCast body _ _ => getter_parameters body
 | _ => 0
 end.
Fixpoint returns_function (parameters : nat) (typ : Ast.term) : bool :=
 match parameters, typ with
 | 0, Ast.tProd _ _ _ => true
 | S rest, Ast.tProd _ _ body => returns_function rest body
 | _, _ => false
 end.
Definition congruence_before_unfolding (raw : Ast.term) : bool :=
 Ast.closedn 0 raw ||
 match raw with
 | Ast.tApp (Ast.tConst name _) args =>
   match template_lookup declarations name with
   | Some (Ast.Env.ConstantDecl cb) =>
     closed_value_prefix cb.(Ast.Env.cst_type) args ||
     match cb.(Ast.Env.cst_body) with
     | Some body =>
       TemplateDeltaPreference.projection_wrapper body &&
        returns_function (getter_parameters body) cb.(Ast.Env.cst_type) &&
        (getter_parameters body <? List.length args)
     | None => false
     end
   | _ => false
   end
 | _ => false
 end.
Definition defer_arguments t u : bool :=
 let same_head :=
   match TemplateDeltaStrictFocus.constant declarations universes t,
         TemplateDeltaStrictFocus.constant declarations universes u with
   | Some left_name, Some right_name => eqb left_name right_name
   | _, _ => false
   end in
 if same_head && congruence_before_unfolding t &&
    congruence_before_unfolding u then false else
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
