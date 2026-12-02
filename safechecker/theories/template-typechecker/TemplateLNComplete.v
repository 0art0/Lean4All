(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Reflect StringLit.
From MetaRocq.Common Require Import Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree PCUICGuardSpecification PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalComparisonInduction PCUICArityRaise.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateEnvWalk.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
  TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckApplication
  TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateDirectDeclarationCheck
  TemplateDirectDeclarationCheckCompleteness TemplateLNKernelReadback.
From Partial Require Import Util Partial.

Module TemplateLNComplete.
Module K := TemplateLNKernelReadback.

Local Definition map_at {A B C} (f : A -> C -> B) xs (ctx : C) :=
  map (fun x => f x ctx) xs.

Local Lemma map_at_agrees {A B C D} (f : A -> C -> B) (g : D -> C -> B) xs ys :
  Forall2 (fun x y => f x = g y) xs ys -> map_at f xs = map_at g ys.
Proof.
  intro paired. induction paired as [|x y xs ys same paired IH]; [reflexivity|].
  exact (f_equal2 (fun head tail ctx => head ctx :: tail ctx) same IH).
Qed.

Section Algorithm.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_driver declarations universes}
  (valid_sort : sort -> bool)
  (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool).

Local Abbreviation view := (direct_cast_view declarations valid_instance).
Local Abbreviation decode size depth := (K.map_free_shared (K.relative_index size) depth).

(** Recursion runs on LN syntax. The local direct rules consume the original
    terms and metadata at their boundary, including the actual guard input. *)
Fixpoint infer_encoded size depth (raw : Ast.term) (Γ : Ast.Env.context)
    {struct raw} : partial (option Ast.term) :=
  let recur := infer_encoded size in
  let here t := recur depth t Γ in
  let original := decode size depth in
  let checked t Ξ A := direct_check declarations universes Ξ (recur depth t Ξ) A in
  let argument t Ξ := (view (original t), checked t Ξ) in
  let recursive_depth n := n + depth in
  match raw with
  | Ast.tCast t _ A =>
      direct_cast declarations universes Γ (view (original A)) (here A) (checked t Γ)
  | Ast.tProd na A B =>
      let A' := view (original A) in
      direct_product declarations universes Γ na A' (here A)
        (fun _ => recur (S depth) B (Ast.Env.vass na A' :: Γ))
  | Ast.tLambda na A b =>
      let A' := view (original A) in
      direct_lambda declarations universes Γ na A' (here A)
        (fun _ => recur (S depth) b (Ast.Env.vass na A' :: Γ))
  | Ast.tLetIn na b A t =>
      let A' := view (original A) in
      let b' := view (original b) in
      direct_let declarations universes Γ na b' A' (here A) (checked b Γ)
        (fun _ => recur (S depth) t (Ast.Env.vdef na b' A' :: Γ))
  | Ast.tApp f args =>
      if Ast.isApp f then p_ret None else
      match args with
      | [] => p_ret None
      | _ :: _ =>
          let f' := original f in
          if direct_saturated declarations f' #|args| then
            direct_global_application declarations universes valid_instance Γ f' (map_at argument args Γ)
          else direct_spine declarations universes Γ (map_at argument args Γ) (here f)
      end
  | Ast.tCase ci p c brs =>
      direct_case declarations universes valid_instance Γ ci
        (Ast.map_predicate_k id (fun d t => view (decode size d t)) depth p)
        (view (original c))
        (map_at argument p.(Ast.pparams) Γ)
        (match p.(Ast.pinvert) with
         | Some indices => map_at argument indices Γ
         | None => [] end)
        (fun Ξ => recur (#|p.(Ast.pcontext)| + depth) p.(Ast.preturn) Ξ)
        (here c)
        (map_at (fun b (_ : Ast.Env.context) =>
          let d := #|b.(Ast.bcontext)| + depth in
          (Ast.map_branch (fun t => view (decode size d t)) b,
           fun Ξ A => direct_check declarations universes Ξ (recur d b.(Ast.bbody) Ξ) A)) brs Γ)
  | Ast.tFix ds n | Ast.tCoFix ds n =>
      let d := recursive_depth #|ds| in
      let is_cofix := match raw with Ast.tCoFix _ _ => true | _ => false end in
      direct_recursive declarations universes guard Γ is_cofix
        (map_at (fun def Ξ =>
          (TemplateBasicAst.map_def (fun t => view (original t))
             (fun t => view (decode size d t)) def,
           ((fun _ : unit => recur depth def.(TemplateBasicAst.dtype) Ξ),
            (fun Υ A => direct_check declarations universes Υ
              (recur d def.(TemplateBasicAst.dbody) Υ) A)))) ds Γ) n
  | Ast.tProj p c =>
      direct_projection declarations universes Γ p (view (original c)) (here c)
  | Ast.tArray u xs d A =>
      direct_array_literal declarations universes valid_sort u (view (original A))
        (checked A Γ) (checked d Γ) (map_at checked xs Γ)
  | Ast.tInd _ _ | Ast.tConstruct _ _ _ =>
      direct_global_infer declarations universes valid_instance Γ raw
  | Ast.tStr names payload expansion =>
      let raw_expansion := original expansion in
      let S := Ast.tInd names.(sn_string) [] in
      if TemplateSyntaxEquality.eqb_template_term (view raw_expansion) raw_expansion &&
         TemplateSyntaxEquality.eqb_template_term (direct_global_checked_view declarations valid_instance S) S
      then direct_string_literal names payload raw_expansion
        (fun ind => match direct_signature_lookup ind with Some _ => true | None => false end)
        (direct_cast declarations universes Γ S (direct_global_infer declarations universes valid_instance Γ S)
          (checked expansion Γ))
      else p_ret None
  | atom => template_direct_infer declarations universes valid_sort valid_instance (original atom) Γ
  end.

Definition infer (raw : Ast.term) (Γ : Ast.Env.context) : partial (option Ast.term) :=
  let size := #|Γ| in
  infer_encoded size 0 (K.syntax (K.read size raw)) Γ.

Definition check raw Γ A := direct_check declarations universes Γ (infer raw Γ) A.

Lemma decode_encode size depth raw :
  decode size depth (K.map_free (K.name_index size) depth raw) = raw.
Proof. apply K.map_free_cancel, K.relative_name_index. Qed.

Lemma encoded_isApp size depth raw :
  Ast.isApp (K.map_free (K.name_index size) depth raw) = Ast.isApp raw.
Proof. destruct raw; reflexivity. Qed.

Local Abbreviation reference :=
  (template_direct_infer_terms declarations universes valid_sort valid_instance guard).
Local Abbreviation reference_check raw :=
  (fun ctx A => direct_check declarations universes ctx (reference raw ctx) A).
Local Abbreviation reference_argument raw ctx := (view raw, reference_check raw ctx).
Local Abbreviation reference_definition d ctx :=
  (TemplateBasicAst.map_def view view d,
   ((fun _ : unit => reference d.(TemplateBasicAst.dtype) ctx),
    reference_check d.(TemplateBasicAst.dbody))).

Lemma decode_view_list size depth xs :
  map (fun t => view (decode size depth t)) (map (K.map_free (K.name_index size) depth) xs) =
  map view xs.
Proof. rewrite map_map. apply map_ext. intro x. now rewrite decode_encode. Qed.

Lemma infer_encoded_agrees size depth raw :
  infer_encoded size depth (K.map_free (K.name_index size) depth raw) =
  template_direct_infer_terms declarations universes valid_sort valid_instance guard raw.
Proof.
  revert raw depth. fix IH 1. intros raw depth.
  change ((fun Γ => infer_encoded size depth (K.map_free (K.name_index size) depth raw) Γ) =
    (fun Γ => template_direct_infer_terms declarations universes valid_sort valid_instance guard raw Γ)).
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|h args
    |kn u|ind u|ind k u|ci p c brs|p c|defs k|defs k|w|x|str|u values default A|ind n|names payload expansion];
    cbn [K.map_free K.map_free_step infer_encoded template_direct_infer_terms];
    try reflexivity.
  all: try solve [rewrite <- (decode_encode size depth (Ast.tRel i)); reflexivity].
  all: unfold direct_check_with.
  all: try solve [rewrite !decode_encode, !IH; reflexivity].
  - rewrite encoded_isApp, decode_encode.
    destruct (Ast.isApp h); [reflexivity|].
    destruct args as [|a args]; [reflexivity|].
    match goal with |- ?lhs = _ => change (lhs = (fun Ξ =>
      if direct_saturated declarations h #|a :: args| then
        direct_global_application declarations universes valid_instance Ξ h
          (map_at (fun t ctx => (view t, direct_check declarations universes ctx
            (template_direct_infer_terms declarations universes valid_sort valid_instance guard t ctx)))
            (a :: args) Ξ)
      else direct_spine declarations universes Ξ
          (map_at (fun t ctx => (view t, direct_check declarations universes ctx
            (template_direct_infer_terms declarations universes valid_sort valid_instance guard t ctx)))
            (a :: args) Ξ)
          (template_direct_infer_terms declarations universes valid_sort valid_instance guard h Ξ))) end.
    rewrite length_map, IH.
    erewrite map_at_agrees; [reflexivity|].
    induction (a :: args) as [|x xs tail]; constructor; [|exact tail].
    now rewrite decode_encode, IH.
  - destruct p as [instance params context ret invert].
    unfold Ast.map_predicate_k, Ast.map_predicate.
    cbn [Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn Ast.puinst].
    rewrite !decode_encode, decode_view_list, (IH c), (IH ret).
    match goal with |- ?lhs = _ => change (lhs = (fun Ξ =>
      direct_case declarations universes valid_instance Ξ ci
        {| Ast.puinst := instance; Ast.pparams := map view params;
           Ast.pcontext := context; Ast.preturn := view ret;
           Ast.pinvert := option_map (map view) invert |}
        (view c)
        (map_at (fun t ctx => reference_argument t ctx) params Ξ)
        (match invert with
         | Some indices => map_at (fun t ctx => reference_argument t ctx) indices Ξ
         | None => [] end)
        (reference ret) (reference c Ξ)
        (map_at (fun b (_ : Ast.Env.context) =>
          (Ast.map_branch view b, reference_check b.(Ast.bbody))) brs Ξ))) end.
    assert (params_agree : Forall2
      (fun x y => (fun ctx => (view (decode size depth x),
        fun A => direct_check declarations universes ctx (infer_encoded size depth x ctx) A)) =
        (fun ctx => reference_argument y ctx))
      (map (K.map_free (K.name_index size) depth) params) params).
    { induction params as [|x xs tail]; constructor; [|exact tail].
      now rewrite decode_encode, IH. }
    rewrite (map_at_agrees _ _ _ _ params_agree).
    assert (branches_agree : Forall2
      (fun x y => (fun _ : Ast.Env.context =>
        (Ast.map_branch (fun t => view (decode size (#|x.(Ast.bcontext)| + depth) t)) x,
         fun Ξ A => direct_check declarations universes Ξ
            (infer_encoded size (#|x.(Ast.bcontext)| + depth) x.(Ast.bbody) Ξ) A)) =
        (fun _ : Ast.Env.context => (Ast.map_branch view y, reference_check y.(Ast.bbody))))
      (Ast.map_branches_k (K.map_free (K.name_index size)) depth brs) brs).
    { induction brs as [|[names body] rest tail]; constructor; [|exact tail].
      unfold Ast.map_branch. cbn [Ast.bcontext Ast.bbody].
      now rewrite decode_encode, IH. }
    rewrite (map_at_agrees _ _ _ _ branches_agree).
    destruct invert as [indices|]; [|reflexivity].
    cbn [option_map]. rewrite decode_view_list.
    assert (indices_agree : Forall2
      (fun x y => (fun ctx => (view (decode size depth x),
        fun A => direct_check declarations universes ctx (infer_encoded size depth x ctx) A)) =
        (fun ctx => reference_argument y ctx))
      (map (K.map_free (K.name_index size) depth) indices) indices).
    { induction indices as [|x xs tail]; constructor; [|exact tail].
      now rewrite decode_encode, IH. }
    now rewrite (map_at_agrees _ _ _ _ indices_agree).
  - match goal with |- ?lhs = _ => change (lhs = (fun Ξ =>
      direct_recursive declarations universes guard Ξ false
        (map_at (fun d ctx => reference_definition d ctx) defs Ξ) k)) end.
    rewrite length_map.
    erewrite map_at_agrees; [reflexivity|].
    generalize (#|defs| + depth) as d.
    induction defs as [|[name ty body rarg] rest tail]; intros d; constructor;
      [|apply tail].
    unfold TemplateBasicAst.map_def. cbn [TemplateBasicAst.dtype TemplateBasicAst.dbody].
    now rewrite !decode_encode, !IH.
  - match goal with |- ?lhs = _ => change (lhs = (fun Ξ =>
      direct_recursive declarations universes guard Ξ true
        (map_at (fun d ctx => reference_definition d ctx) defs Ξ) k)) end.
    rewrite length_map.
    erewrite map_at_agrees; [reflexivity|].
    generalize (#|defs| + depth) as d.
    induction defs as [|[name ty body rarg] rest tail]; intros d; constructor;
      [|apply tail].
    unfold TemplateBasicAst.map_def. cbn [TemplateBasicAst.dtype TemplateBasicAst.dbody].
    now rewrite !decode_encode, !IH.
  - rewrite decode_encode, (IH A), (IH default).
    match goal with |- ?lhs = _ => change (lhs = (fun Ξ =>
      direct_array_literal declarations universes valid_sort u (view A)
        (reference_check A Ξ) (reference_check default Ξ)
        (map_at (fun t ctx => reference_check t ctx) values Ξ))) end.
    erewrite map_at_agrees; [reflexivity|].
    induction values as [|x xs tail]; constructor; [|exact tail].
    now rewrite IH.
  - now rewrite decode_encode, IH.
Qed.
Lemma infer_agrees raw Γ :
  infer raw Γ = reference raw Γ.
Proof.
  unfold infer, K.read, K.read_at. cbn [K.syntax]. now rewrite infer_encoded_agrees.
Qed.

Definition declaration Γ relevance raw_type raw_body : partial (option sort) :=
  direct_bind (direct_sort declarations universes Γ (infer raw_type Γ)) (fun s =>
    if ReflectEq.eqb (relevance_of_sort s) relevance then
      match raw_body with
      | None => p_ret (Some s)
      | Some b => direct_bind (check b Γ (view raw_type)) (fun _ => p_ret (Some s))
      end
    else p_ret None).

Definition constant (retro : Retroknowledge.t) (kn : kername) (raw : Ast.Env.constant_body) :=
  match raw.(Ast.Env.cst_quot) with
  | Some k => p_ret (direct_quot_declaration declarations valid_sort valid_instance retro kn k raw)
  | None => declaration [] raw.(Ast.Env.cst_relevance) raw.(Ast.Env.cst_type) raw.(Ast.Env.cst_body)
  end.

Lemma constant_agrees retro kn raw :
  constant retro kn raw =
  direct_constant_declaration declarations universes valid_sort valid_instance guard retro kn raw.
Proof.
  unfold constant, direct_constant_declaration.
  destruct (Ast.Env.cst_quot raw); [reflexivity|].
  unfold declaration, direct_declaration. rewrite infer_agrees.
  destruct (Ast.Env.cst_body raw); [|reflexivity].
  unfold check, direct_check_with. now rewrite infer_agrees.
Qed.
End Algorithm.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (settings : direct_complete_settings Σ).
Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation universes := (template_universes Σ).
Local Instance signatures : direct_signature_backend declarations := settings.(direct_complete_signatures).
Local Instance backend : template_split_backend declarations universes := settings.(direct_complete_backend).
Local Abbreviation valid_sort := settings.(direct_complete_sort).
Local Abbreviation valid_instance := settings.(direct_complete_instance).
Local Abbreviation guard := settings.(direct_complete_guard).

Theorem infer_correct raw Γ (local : wf_local Σ Γ) :
  direct_inference_correct (Σ := Σ) Γ
    (direct_cast_view declarations valid_instance raw)
    (infer declarations universes valid_sort valid_instance guard raw (trans_local Γ)).
Proof.
  rewrite infer_agrees.
  exact (template_direct_infer_terms_view_correct (retro := settings.(direct_complete_model).(direct_model_retro))
    settings.(direct_complete_environment)
    settings.(direct_complete_injectivity) settings.(direct_complete_normalization)
    settings.(direct_complete_comparison) settings.(direct_complete_translation)
    settings.(direct_complete_conversion) valid_sort valid_instance
    settings.(direct_complete_sorts) settings.(direct_complete_instances)
    guard settings.(direct_complete_guard_sound) raw Γ local).
Qed.

Corollary infer_total raw Γ (local : wf_local Σ Γ) :
  defined (infer declarations universes valid_sort valid_instance guard raw (trans_local Γ)).
Proof.
  destruct (infer_correct raw Γ local) as [answer [[domain value] sound]].
  exact domain.
Qed.

Theorem infer_complete Γ t A (typed : Σ ⨾ Γ ⊢ t : A) :
  exists T s,
    infer declarations universes valid_sort valid_instance guard
      (trans t) (trans_local Γ) ↦ Some (trans T) /\
    ∥ Σ ⨾ Γ ⊢ T : tSort s ∥ /\ ∥ Raise Σ Γ T A ∥.
Proof.
  rewrite infer_agrees.
  exact (template_direct_infer_terms_complete_conversion settings typed).
Qed.

Theorem check_complete Γ t A s (typed : Σ ⨾ Γ ⊢ t : A)
    (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
  check declarations universes valid_sort valid_instance guard
    (trans t) (trans_local Γ) (trans A) ↦ Some tt.
Proof.
  pose proof (accepted := direct_ready_at_accepted settings Γ t A
    (template_direct_terms_ready settings typed) A s typed sorted).
  unfold direct_check_term, direct_check_with, direct_infer_with in accepted.
  unfold check. rewrite infer_agrees. exact accepted.
Qed.

Theorem constant_complete (forward : direct_forward_translation settings) kn d
    (typed : on_constant_decl (lift_typing typing) Σ kn d) :
  direct_constant_view declarations valid_instance (trans_constant_body d) = trans_constant_body d /\
  exists s, constant declarations universes valid_sort valid_instance guard
    Σ.1.(PCUICEnvironment.retroknowledge) kn (trans_constant_body d) ↦ Some s.
Proof.
  rewrite constant_agrees.
  exact (direct_constant_declaration_complete settings forward kn d typed).
Qed.
End Completeness.
End TemplateLNComplete.
