From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)

(** One-context, almost untyped Template conversion (TO_REVIEW.md, section 5).
    Both operands live in the left context and carry no types. A type is
    consulted only where the certificate of [DeepNormalizationIn] has no
    structure to descend into: a proof is settled by irrelevance before any
    descent, and two terms of an eta record are compared through their
    projections, which covers records without fields. Every recursive call is
    recorded by rocq-partial; nothing here is fuelled. *)
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaBackend TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts.
From MetaRocq.Utils Require Import PartialFixpoint.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.
Set Default Goal Selector "!".

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Inductive untyped_request :=
| untyped_local (q : template_request)
| untyped_split (q : template_split_request)
| untyped_conv (Γ : E.context) (t u : T.term)
| untyped_neutral (Γ : E.context) (t u : T.term).

Definition untyped_response (q : untyped_request) : Type :=
 match q with
 | untyped_local q => template_response q
 | untyped_split q => template_split_response q
 | _ => option bool
 end.

(** The split (two-context, certified) comparison, used as an oracle for the
    one comparison a local step asks for: the singleton guard of an irrelevant
    match. Its soundness and totality are those of the split checker. *)
(** A local child of a split tree is this checker's local request, so that
    the split checker's local steps run unchanged as this checker's. *)
Definition split_rec {X} (q : template_split_request)
 (k : template_split_response q -> orec untyped_request untyped_response X) :
 orec untyped_request untyped_response X :=
 match q as q' return (template_split_response q' -> orec untyped_request untyped_response X) ->
   orec untyped_request untyped_response X with
 | split_local q' => fun k => o_rec (untyped_local q') k
 | q' => fun k => o_rec (untyped_split q') k
 end k.

Fixpoint untyped_split_import {X} (tree : orec template_split_request template_split_response X) :
 orec untyped_request untyped_response X :=
 match tree with
 | o_ret x => o_ret x
 | o_grd P k => o_grd P (fun p => untyped_split_import (k p))
 | o_rec q k => split_rec q (fun r => untyped_split_import (k r))
 end.

(** Reduction, inference and sorting are the existing partial Template steps,
    run in the single context. *)
Definition untyped_import {X} (tree : orec template_request template_response X) :
 orec untyped_request untyped_response X :=
 untyped_split_import (template_split_import tree).

Module Untyped.
Definition action X := orec untyped_request untyped_response (option X).

Fixpoint bind {X Y} (a : orec untyped_request untyped_response (option X))
  (k : X -> action Y) : action Y :=
 match a with
 | o_ret None => o_ret None
 | o_ret (Some x) => k x
 | o_grd P f => o_grd P (fun p => bind (f p) k)
 | o_rec q f => o_rec q (fun r => bind (f r) k)
 end.

Definition pure {X} (x : option X) : action X := o_ret x.
Definition and_then (a : action bool) (k : unit -> action bool) : action bool :=
 bind a (fun b => if b then k tt else pure (Some false)).

Definition whnf Γ t : action T.term := untyped_import (TemplatePartial.call_whnf Γ t).
Definition infer Γ t : action T.term := untyped_import (TemplatePartial.infer Γ t).
Definition sort_of Γ A : action sort := untyped_import (TemplatePartial.sort_of Γ A).
Definition conv Γ t u : action bool := o_rec (untyped_conv Γ t u) o_ret.
Definition neutral Γ t u : action bool := o_rec (untyped_neutral Γ t u) o_ret.

Fixpoint all_conv Γ (xs ys : list T.term) : action bool :=
 match xs,ys with
 | [],[] => pure (Some true)
 | x::xs,y::ys => and_then (conv Γ x y) (fun _ => all_conv Γ xs ys)
 | _,_ => pure (Some false)
 end.

Fixpoint all_pairs {X} (check : X -> X -> action bool) (xs ys : list X) : action bool :=
 match xs,ys with
 | [],[] => pure (Some true)
 | x::xs,y::ys => and_then (check x y) (fun _ => all_pairs check xs ys)
 | _,_ => pure (Some false)
 end.

Section Algorithm.
Context (Σ : E.global_declarations) (universes : template_universe_comparison).

(** Relevance is read from the left operand; the operands' types are
    convertible, so its answer holds for both. *)
(** The relevance of a term, read off its annotations as Rocq's
    [relevance_of_term] does: the binder of a variable, the declaration of a
    constant, the inductive of a constructor, the case's own mark, the
    projection's declaration, the definition of a fixpoint; applications
    and casts have the relevance of their head.  Types and primitives are
    relevant; a string literal has the relevance of its expansion.  [UntypedRelevance.v] proves that it is the relevance of the
    sort of the term's type. *)
Fixpoint template_relevance (Γ : E.context) (t : T.term) : option relevance :=
 match t with
 | T.tRel i => option_map (fun d => d.(B.decl_name).(binder_relevance)) (nth_error Γ i)
 | T.tSort _ | T.tProd _ _ _ | T.tInd _ _ | T.tInt _ | T.tFloat _ | T.tString _ | T.tArray _ _ _ _ | T.tNat _ _ =>
   Some Relevant
 | T.tStr _ _ x => template_relevance Γ x
 | T.tLambda na A b => template_relevance (E.vass na A :: Γ) b
 | T.tLetIn na b B t => template_relevance (E.vdef na b B :: Γ) t
 | T.tApp f _ => template_relevance Γ f
 | T.tCast c _ _ => template_relevance Γ c
 | T.tConst kn _ =>
   match template_lookup Σ kn with
   | Some (E.ConstantDecl d) => Some d.(E.cst_relevance)
   | _ => None
   end
 | T.tConstruct ind _ _ =>
   match template_inductive Σ ind with
   | Some (_, id) => Some id.(E.ind_relevance)
   | None => None
   end
 | T.tCase ci _ _ _ => Some ci.(ci_relevance)
 | T.tProj p _ =>
   match template_inductive Σ p.(proj_ind) with
   | Some (_, id) => option_map (fun pd => pd.(E.proj_relevance)) (nth_error id.(E.ind_projs) p.(proj_arg))
   | None => None
   end
 | T.tFix ds i | T.tCoFix ds i => option_map (fun d => d.(B.dname).(binder_relevance)) (nth_error ds i)
 | T.tVar _ | T.tEvar _ _ => None
 end.

(** A proof is an irrelevant term.  No type is inferred. *)
Definition is_proof Γ t : action bool :=
 match template_relevance Γ t with
 | Some Irrelevant => pure (Some true)
 | Some Relevant => pure (Some false)
 | None => pure None
 end.

(** The projections of an eta record type, if the weak head type is one. *)
(** The projections of an applied eta record, read off a weak head normal
    type; [None] for any other type. *)
Definition record_projections_of (A' : T.term) : option (list T.term -> T.term -> list T.term) :=
 match AstUtils.decompose_app A' with
 | (T.tInd ind _, _) =>
   match template_inductive Σ ind with
   | Some (md, id) =>
     if template_eta_record id then
       Some (fun _ x => template_record_projections ind md.(E.ind_npars) id.(E.ind_projs) x)
     else None
   | None => None
   end
 | _ => None
 end.

(** Two stuck terms, neither a lambda. At a product type both are eta
    expanded and compared under the binder (so that records with eta below
    products are reached); at an applied eta record their projections are
    compared; otherwise they are compared as neutrals. *)
Definition head_default Γ t' u' : action bool :=
 bind (infer Γ t') (fun A => bind (whnf Γ A) (fun A' =>
 match A' with
 | T.tProd na A0 B =>
   conv (E.vass na A0 :: Γ) (T.mkApps (TemplateSyntaxSharing.shared_lift 1 0 t') [T.tRel 0]) (T.mkApps (TemplateSyntaxSharing.shared_lift 1 0 u') [T.tRel 0])
 | _ =>
   match record_projections_of A' with
   | Some projections => all_conv Γ (projections [] t') (projections [] u')
   | None => neutral Γ t' u'
   end
 end)).

Definition context_relevances (xs ys : list aname) :=
 lazy_forallb2 (fun x y => eqb x.(binder_relevance) y.(binder_relevance)) xs ys.

(** Binder contexts come from the left operand: the right one is typed in a
    convertible context (5.2), so its bodies are compared under the left's. *)
Definition recursive_block Γ (ds es : B.mfixpoint T.term) : action bool :=
 if Nat.eqb #|ds| #|es| then
 and_then
   (all_pairs (fun d e =>
     if Nat.eqb d.(B.rarg) e.(B.rarg) &&
       eqb d.(B.dname).(binder_relevance) e.(B.dname).(binder_relevance)
     then conv Γ d.(B.dtype) e.(B.dtype) else pure (Some false)) ds es)
   (fun _ => all_pairs (fun d e =>
     conv (template_fix_context ds ++ Γ) d.(B.dbody) e.(B.dbody)) ds es)
 else pure (Some false).

(** The branches, in order: each body is compared under the left branch's
    fields, the right body being typed there by context conversion. *)
Fixpoint case_branches Γ ci md id (p : T.predicate T.term) k (xs ys : list (T.branch T.term)) : action bool :=
 match xs,ys with
 | [],[] => pure (Some true)
 | x::xs,y::ys =>
   if context_relevances x.(T.bcontext) y.(T.bcontext) then
     match nth_error id.(E.ind_ctors) k with
     | None => pure None
     | Some cd =>
       match template_branch_application ci md id p cd k x.(T.bcontext) with
       | None => pure None
       | Some (fields,_) =>
         and_then (conv (fields ++ Γ) x.(T.bbody) y.(T.bbody)) (fun _ => case_branches Γ ci md id p (S k) xs ys)
       end
     end
   else pure (Some false)
 | _,_ => pure (Some false)
 end.

Definition case_step Γ ci (p p' : T.predicate T.term) c c' (brs brs' : list (T.branch T.term)) : action bool :=
 match template_inductive Σ ci.(ci_ind) with
 | None => pure None
 | Some (md,id) =>
 and_then (pure (universes.(template_instance_compare) p.(T.puinst) p'.(T.puinst))) (fun _ =>
 and_then (all_conv Γ p.(T.pparams) p'.(T.pparams)) (fun _ =>
 and_then (match p.(T.pinvert),p'.(T.pinvert) with
   | Some indices,Some indices' => all_conv Γ indices indices'
   | None,None => pure (Some true)
   | _,_ => pure None
   end) (fun _ =>
 and_then (conv Γ c c') (fun _ =>
 if context_relevances p.(T.pcontext) p'.(T.pcontext) then
   match template_predicate_context ci md id p with
   | None => pure None
   | Some predctx =>
   and_then (conv (predctx ++ Γ) p.(T.preturn) p'.(T.preturn)) (fun _ =>
     case_branches Γ ci md id p 0 brs brs')
   end
 else pure (Some false)))))
 end.

(** The shape of a stuck term: a variable, a constant, a match or a recursive
    block under projections and applications. The neutral comparison takes
    its syntactic shortcut only between such terms: two stuck terms with the
    same erasure have chained types, while for other terms (two functions
    whose domains differ by a lift, say) the shortcut gives no conversion at
    a common type. *)
Fixpoint untyped_stuck (t : T.term) : bool :=
 match t with
 | T.tRel _ | T.tConst _ _ | T.tCase _ _ _ _ | T.tFix _ _ | T.tCoFix _ _ => true
 | T.tProj _ c => untyped_stuck c
 | T.tApp f _ => untyped_stuck f
 | _ => false
 end.

(** The heads of two applications when one is an inductive or a constructor:
    they are compared by name and universe instance, with no recursive call,
    so that the comparison of the arguments is a comparison of saturated
    nodes. [None] when neither head is global. *)
Definition global_heads (f g : T.term) : option (option bool) :=
 match f, g with
 | T.tInd ind inst, T.tInd ind' inst' =>
   Some (if eqb ind ind' then template_masked_compare universes ind inst inst' else Some false)
 | T.tConstruct ind k inst, T.tConstruct ind' k' inst' =>
   Some (if eqb ind ind' && Nat.eqb k k' then template_masked_compare universes ind inst inst' else Some false)
 | T.tInd _ _, _ | T.tConstruct _ _ _, _ | _, T.tInd _ _ | _, T.tConstruct _ _ _ => Some (Some false)
 | _, _ => None
 end.

Definition neutral_step Γ t u : action bool :=
 if template_partial_shortcut t u && untyped_stuck t && untyped_stuck u then pure (Some true) else
 match t,u with
 | T.tRel i,T.tRel j => pure (Some (Nat.eqb i j))
 | T.tConst kn inst,T.tConst kn' inst' =>
   pure (if eqb kn kn' then universes.(template_instance_compare) inst inst' else Some false)
 | T.tInd ind inst,T.tInd ind' inst' =>
   pure (if eqb ind ind' then template_masked_compare universes ind inst inst' else Some false)
 | T.tConstruct ind k inst,T.tConstruct ind' k' inst' =>
   pure (if eqb ind ind' && Nat.eqb k k' then template_masked_compare universes ind inst inst' else Some false)
 | T.tProj p c,T.tProj p' c' =>
   if eqb p p' then neutral Γ c c' else pure (Some false)
 | T.tApp f xs,T.tApp g ys =>
   if Nat.eqb #|xs| #|ys| then
     match global_heads f g with
     | Some (Some true) => all_conv Γ xs ys
     | Some verdict => pure verdict
     | None => and_then (neutral Γ f g) (fun _ => all_conv Γ xs ys)
     end
   else pure (Some false)
 | T.tCase ci p c brs,T.tCase ci' p' c' brs' =>
   if eqb ci ci' then case_step Γ ci p p' c c' brs brs' else pure (Some false)
 | T.tFix ds k,T.tFix es l | T.tCoFix ds k,T.tCoFix es l =>
   if Nat.eqb k l then recursive_block Γ ds es else pure (Some false)
 (* Literals: scalars compare by value; arrays compare their universe, their
    element type, their default and their elements. *)
 | T.tInt i,T.tInt j => pure (Some (eqb i j))
 | T.tFloat f,T.tFloat g => pure (Some (eqb f g))
 | T.tString s,T.tString s' => pure (Some (eqb s s'))
 | T.tArray u xs d A,T.tArray u' ys d' A' =>
   and_then (pure (universes.(template_instance_compare) [u] [u'])) (fun _ =>
   and_then (conv Γ A A') (fun _ =>
   and_then (conv Γ d d') (fun _ => all_conv Γ xs ys)))
 | T.tCast _ _ _,_ | _,T.tCast _ _ _ | T.tLetIn _ _ _ _,_ | _,T.tLetIn _ _ _ _
 | T.tEvar _ _,_ | _,T.tEvar _ _ | T.tVar _,_ | _,T.tVar _ => pure None
 | _,_ => pure (Some false)
 end.

(** Irrelevance before descent, then weak head normal forms compared by their
    heads; function eta is syntactic and record eta goes through projections. *)
(** Comparison of two weak head normal forms. *)
Definition head_step Γ t' u' : action bool :=
 match t',u' with
 | T.tSort a,T.tSort b => pure (universes.(template_sort_compare) a b)
 | T.tProd na A B,T.tProd nb A' B' =>
   if eqb na.(binder_relevance) nb.(binder_relevance) then
     and_then (conv Γ A A') (fun _ => conv (E.vass na A :: Γ) B B')
   else pure (Some false)
 | T.tLambda na A b,T.tLambda _ _ b' => conv (E.vass na A :: Γ) b b'
 | T.tLambda na A b,_ => conv (E.vass na A :: Γ) b (T.mkApps (TemplateSyntaxSharing.shared_lift 1 0 u') [T.tRel 0])
 | _,T.tLambda na A b' => conv (E.vass na A :: Γ) (T.mkApps (TemplateSyntaxSharing.shared_lift 1 0 t') [T.tRel 0]) b'
 | T.tSort _,_ | _,T.tSort _ | T.tProd _ _ _,_ | _,T.tProd _ _ _ => pure (Some false)
 | _,_ => head_default Γ t' u'
 end.

Definition conv_step Γ t u : action bool :=
 if template_partial_shortcut t u then pure (Some true) else
 bind (is_proof Γ t) (fun proof => if proof then pure (Some true) else
 (* Distinct compact naturals are rejected before their constructor views are
    exposed. Descending through those views would take one call per successor. *)
 if template_native_disjoint t u then pure (Some false) else
 bind (whnf Γ t) (fun t' => bind (whnf Γ u) (fun u' =>
 if template_partial_shortcut t' u' then pure (Some true) else head_step Γ t' u'))).

Definition step `{backend : template_split_driver Σ universes} (q : untyped_request) :
 orec untyped_request untyped_response (untyped_response q) :=
 match q with
 (* Every local request runs the split checker's local step: reduction,
    inference and sorting are the partial Template steps, and the one
    comparison they ask for (the singleton guard of an irrelevant match,
    TemplateConversionPartial.p_case_step) is the split comparison in the
    single context. The local requests thus run exactly the split checker's
    local graph. *)
 | untyped_local q =>
   if @template_backend_execute_selected Σ universes backend (split_local q) then
    let computed := @template_split_execute Σ universes backend (split_local q) in
    o_grd (defined computed) (fun ready => o_ret (value computed ready))
   else untyped_split_import (@template_split_body Σ universes backend (split_local q))
 | untyped_split q => untyped_split_import (@template_split_body Σ universes backend q)
 | untyped_conv Γ t u => conv_step Γ t u
 | untyped_neutral Γ t u => neutral_step Γ t u
 end.
End Algorithm.
End Untyped.

Definition untyped_run Σ universes `{backend : template_split_driver Σ universes} (q : untyped_request) : partial (untyped_response q) :=
 computational_pfix (Untyped.step Σ universes) q.

Definition untyped_reference_conversion Σ universes `{backend : template_split_driver Σ universes} Γ t u : partial (option bool) :=
 untyped_run Σ universes (untyped_conv Γ t u).

(** Positive application congruence precedes reference delta reduction.
    The request language and [untyped_run] above remain the reference worker;
    only this public entry point adds the structurally recursive probe. *)
Definition untyped_argument_conversion declarations universes `{backend : template_split_driver declarations universes} :=
  TemplateLazyDeltaBackend.compare (untyped_reference_conversion declarations universes) declarations universes.

(** Larger-height heads unfold first; equal heights unfold together. *)
From MetaRocq.SafeChecker Require Import TemplateConversionDeltaHeights.
Definition untyped_height_conversion declarations universes `{backend : template_split_driver declarations universes} :=
  TemplateDeltaHeights.compare (untyped_argument_conversion declarations universes) declarations.

(** The outer structural probe also uses height scheduling for its original
    argument subterms. The inner probe recognizes shared heads exposed by it. *)
Definition untyped_frontend_conversion declarations universes `{backend : template_split_driver declarations universes} :=
  TemplateLazyDeltaBackend.compare (untyped_height_conversion declarations universes) declarations universes.

(** The recursive machine shares the reference request language. Only value
    comparisons have an extra oracle phase; every ordinary recursive call in
    the retained step is interpreted by this machine, including binder, eta,
    record, branch and recursive-body comparisons. *)
From MetaRocq.SafeChecker Require Import TemplateConversionLazyHead
  TemplateConversionStructuralArguments.
Module UntypedRecursivePolicy.

(** A local binding can hide another call to the same big-integer loop.
    The lazy probe exposes that binding before deciding whether to unfold
    either loop. The head name selects a strategy only. *)
Definition big_operation (t : T.term) : bool :=
  match t with
  | T.tApp (T.tConst k _) _ => String.prefix "[""Lean"",""Runtime"",""Big"","%bs k.2
  | _ => false
  end.

(** A nested map can be compared with the local definition naming
    exactly that map. Expose the local before reducing the array loop.
    This only selects the certified lazy probe. *)
Definition local_map (t u : T.term) : bool :=
  match t, u with
  | T.tRel _, T.tApp (T.tConst k _) _
  | T.tApp (T.tConst k _) _, T.tRel _ => String.eqb k.2 "[""Array"",""map""]@0"%bs
  | _, _ => false
  end.

Definition prefer_lazy (t u : T.term) :=
  big_operation t || big_operation u || local_map t u.

(** Opposite a Boolean constructor, exposing a reflective decision with
    repeated lazy delta steps may expand the entire certificate. Probe
    arguments only and leave head computation to the ordinary executor.
    The name test selects a strategy and supplies no conversion evidence. *)
Definition boolean_constructor (t : T.term) : bool :=
  match t with
  | T.tConstruct ind _ _ => eqb ind.(inductive_mind).2 "[""Bool""]@0"%bs
  | _ => false
  end.

(** The argument oracle is independent of the recursive machine using it. *)
Definition probe_with declarations universes `{backend : template_split_driver declarations universes}
    (argument_compare : E.context -> T.term -> T.term -> partial (option bool)) Γ t u : partial (option bool) :=
  (* Leave compact negative decisions to [conv_step], including its proof
     check. Do not expose a literal merely to speculate on it. *)
  if template_native_disjoint t u then p_ret None else
  match Untyped.template_relevance declarations Γ t, Untyped.template_relevance declarations Γ u with
  | Some Relevant, Some Relevant =>
    (* Selection controls head evaluation, not constant-head congruence.
       Compare arguments without exposing either selected head first. If
       that declines, [step_with] retains the certified local executor. *)
    if negb (prefer_lazy t u) &&
       (boolean_constructor t || boolean_constructor u ||
       @template_backend_execute_selected declarations universes backend
         (split_local (request_whnf Γ t)) ||
       @template_backend_execute_selected declarations universes backend
         (split_local (request_whnf Γ u))) then
      TemplateLazyHead.arguments_only declarations universes argument_compare Γ t u
    else @TemplateLazyHead.run declarations universes backend argument_compare Γ t u
  | _, _ => p_ret None
  end.
Definition step_with declarations universes `{backend : template_split_driver declarations universes}
    (argument_compare : E.context -> T.term -> T.term -> partial (option bool)) (q : untyped_request) :
    orec untyped_request untyped_response (untyped_response q) :=
  match q as request return orec untyped_request untyped_response (untyped_response request) with
  | untyped_conv Γ t u =>
      if template_native_disjoint t u then
        Untyped.step declarations universes (untyped_conv Γ t u)
      else
      let proposed := @template_backend_conversion_probe declarations universes backend Γ t u in
      o_grd (defined proposed) (fun ready =>
        match value proposed ready with
        | Some answer => o_ret (Some answer)
        | None =>
      let p := probe_with declarations universes argument_compare Γ t u in
      o_grd (defined p) (fun h =>
        match value p h with
        | Some true => o_ret (Some true)
        | _ => Untyped.step declarations universes (untyped_conv Γ t u)
        end)
        end)
  | request => Untyped.step declarations universes request
  end.
End UntypedRecursivePolicy.
Definition untyped_recursive_run_with declarations universes `{backend : template_split_driver declarations universes}
    argument_compare q :=
  computational_pfix (UntypedRecursivePolicy.step_with declarations universes argument_compare) q.
Definition untyped_recursive_conversion_with declarations universes `{backend : template_split_driver declarations universes}
    argument_compare Γ t u :=
  untyped_recursive_run_with declarations universes argument_compare (untyped_conv Γ t u).

(** The retained recursive machine remains an independent leaf comparator. *)
Definition untyped_recursive_base_conversion declarations universes `{backend : template_split_driver declarations universes} :=
  untyped_recursive_conversion_with declarations universes (untyped_frontend_conversion declarations universes).

(** Speculation follows original lambda bodies and constant arguments to any
    structural depth. Reduction at leaves uses the independent base machine;
    it does not recursively restart this structural phase after reduction. *)
Definition untyped_structural_argument_conversion declarations universes `{backend : template_split_driver declarations universes} :=
  TemplateStructuralArguments.run declarations universes
    (untyped_recursive_base_conversion declarations universes).

Module UntypedRecursive.
Include UntypedRecursivePolicy.
Definition base_probe declarations universes `{backend : template_split_driver declarations universes} :=
  probe_with declarations universes (untyped_frontend_conversion declarations universes).
Definition base_step declarations universes `{backend : template_split_driver declarations universes} :=
  step_with declarations universes (untyped_frontend_conversion declarations universes).
Definition probe declarations universes `{backend : template_split_driver declarations universes} :=
  probe_with declarations universes (untyped_structural_argument_conversion declarations universes).
Definition step declarations universes `{backend : template_split_driver declarations universes} :=
  step_with declarations universes (untyped_structural_argument_conversion declarations universes).
End UntypedRecursive.
Definition untyped_recursive_run declarations universes `{backend : template_split_driver declarations universes} q :=
  computational_pfix (UntypedRecursive.step declarations universes) q.
Definition untyped_recursive_conversion declarations universes `{backend : template_split_driver declarations universes} Γ t u :=
  untyped_recursive_run declarations universes (untyped_conv Γ t u).

(** Execution policies share local and neutral operations. Only ordinary
    comparisons may add a certified speculative entry step. *)
Class untyped_execution (declarations : E.global_declarations)
    (universes : template_universe_comparison) `{backend : template_split_driver declarations universes} := {
  execution_step : forall q, orec untyped_request untyped_response (untyped_response q);
  execution_local : forall q, execution_step (untyped_local q) = Untyped.step declarations universes (untyped_local q);
  execution_split : forall q, execution_step (untyped_split q) = Untyped.step declarations universes (untyped_split q);
  execution_neutral : forall Γ t u, execution_step (untyped_neutral Γ t u) = Untyped.step declarations universes (untyped_neutral Γ t u)
}.

#[global] Instance reference_execution declarations universes `{backend : template_split_driver declarations universes} : untyped_execution declarations universes := {
  execution_step := Untyped.step declarations universes;
  execution_local := fun _ => eq_refl;
  execution_split := fun _ => eq_refl;
  execution_neutral := fun _ _ _ => eq_refl
}.

Definition recursive_execution_with declarations universes `{backend : template_split_driver declarations universes}
    argument_compare : untyped_execution declarations universes := {|
  execution_step := UntypedRecursive.step_with declarations universes argument_compare;
  execution_local := fun _ => eq_refl;
  execution_split := fun _ => eq_refl;
  execution_neutral := fun _ _ _ => eq_refl
|}.
Definition recursive_base_execution declarations universes `{backend : template_split_driver declarations universes} :=
  recursive_execution_with declarations universes (untyped_frontend_conversion declarations universes).
Definition recursive_execution declarations universes `{backend : template_split_driver declarations universes} :=
  recursive_execution_with declarations universes (untyped_structural_argument_conversion declarations universes).

(** Every recursive ordinary comparison returns through the certified lazy entry. *)
Definition untyped_conversion declarations universes `{backend : template_split_driver declarations universes} Γ t u : partial (option bool) :=
  untyped_recursive_conversion declarations universes Γ t u.
