(* Distributed under the terms of the MIT license. *)
(** Translation, contexts, environment, inference, head reduction, matches and the comparison's correctness.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionTranslation] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICInduction PCUICAstUtils.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion.
From Stdlib Require ssreflect ssrbool.
Module TemplateConversionTranslation.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Erasure commutes with the syntactic operations used by direct reduction. *)
Import utils.
Import BasicAst Universes.
Import PCUICAst PCUICInduction PCUICAstUtils.

Import PCUICToTemplate.
Import TemplateConversion.
Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma template_lift_mkApps n k f args :
  Ast.lift n k (Ast.mkApps f args) =
  Ast.mkApps (Ast.lift n k f) (map (Ast.lift n k) args).
Proof.
  destruct args; [reflexivity|]. destruct f; cbn; try reflexivity.
  now rw map_app.
Qed.

Lemma template_subst_mkApps σ k f args :
  Ast.subst σ k (Ast.mkApps f args) =
  Ast.mkApps (Ast.subst σ k f) (map (Ast.subst σ k) args).
Proof.
  destruct args; [reflexivity|]. destruct f; cbn; try reflexivity.
  now rw map_app -AstUtils.mkApps_app.
Qed.

Lemma trans_lift t n k : trans (lift n k t) = Ast.lift n k (trans t).
Proof.
  induction t in n, k |- * using term_forall_list_ind;
    cbn [lift trans Ast.lift];
    try rw template_lift_mkApps;
    autorewrite with map; unfold test_def in *; cbn in *;
    solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  - now rw IHt3 IHt4.
  - unfold Ast.map_predicate. cbn. repeat progress (f_equal; solve_all).
  - unfold Ast.map_branch. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - destruct p as [tag value]. destruct value; cbn in *;
      autorewrite with map; solve_all; try easy;
      repeat progress (f_equal; solve_all).
Qed.

Lemma trans_subst t σ k :
  trans (subst σ k t) = Ast.subst (map trans σ) k (trans t).
Proof.
  induction t in σ, k |- * using term_forall_list_ind;
    cbn [subst trans Ast.subst];
    try rw template_subst_mkApps;
    autorewrite with map; unfold test_def in *; cbn in *;
    solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  - destruct (Nat.leb k n); cbn; [|reflexivity].
    rw nth_error_map. destruct (nth_error σ (n-k)); cbn.
    + apply trans_lift.
    + reflexivity.
  - now rw IHt3 IHt4.
  - unfold Ast.map_predicate. cbn. repeat progress (f_equal; solve_all).
  - unfold Ast.map_branch. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - destruct p as [tag value]. destruct value; cbn in *;
      autorewrite with map; solve_all; try easy;
      repeat progress (f_equal; solve_all).
Qed.

Lemma trans_surface_beta na sA sB A B na' sA' sB' A' B' body a :
  template_surface_step
    (trans (tApp na sA sB A B (tLambda na' sA' sB' A' B' body) a)) =
  Some (trans (subst0 [a] body)).
Proof. cbn [trans template_surface_step Ast.mkApps]. now rw trans_subst. Qed.

Lemma trans_surface_zeta na sA a A body B :
  template_surface_step (trans (tLetIn na sA a A body B)) =
  Some (trans (subst0 [a] body)).
Proof. cbn [trans template_surface_step]. now rw trans_subst. Qed.

Lemma template_subst_instance_mkApps u f args :
  subst_instance u (Ast.mkApps f args) =
  Ast.mkApps (subst_instance u f) (map (subst_instance u) args).
Proof.
  destruct args; [reflexivity|]. destruct f;
    cbn [Ast.mkApps subst_instance Ast.subst_instance_constr]; try reflexivity.
  now rw map_app.
Qed.

Lemma trans_subst_instance t u : trans (subst_instance u t) = subst_instance u (trans t).
Proof.
  induction t in u |- * using term_forall_list_ind;
    cbn [subst_instance PCUICAst.subst_instance_constr trans Ast.subst_instance_constr];
    try rw template_subst_instance_mkApps;
    autorewrite with map; unfold test_def in *; cbn in *;
    solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  - now rw IHt3 IHt4.
  - unfold Ast.map_predicate. cbn. repeat progress (f_equal; solve_all).
  - unfold Ast.map_branch. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - destruct p as [tag value]. destruct value; cbn in *;
      autorewrite with map; solve_all; try easy;
      repeat progress (f_equal; solve_all).
Qed.
End TemplateConversionTranslation.

(** * [TemplateConversionContexts] *)
From MetaRocq.Common Require config.
From MetaRocq.PCUIC Require PCUICLiftSubst PCUICCases PCUICContextSubst PCUICCtxInst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require PCUICFixArgumentRelevance.
From Stdlib Require Lia.
Module TemplateConversionContexts.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Context and recursive-block operations used by direct Template reduction. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICCases PCUICContextSubst PCUICCtxInst PCUICTyping.

Import PCUICToTemplate.

Import TemplateConversion TemplateConversionTranslation PCUICFixArgumentRelevance.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Lemma trans_local_assumption na s A Γ :
  trans_local (vass na s A :: Γ) = Ast.Env.vass na (trans A) :: trans_local Γ.
Proof. reflexivity. Qed.
Lemma trans_local_definition na s b A Γ :
  trans_local (vdef na s b A :: Γ) = Ast.Env.vdef na (trans b) (trans A) :: trans_local Γ.
Proof. reflexivity. Qed.

Lemma trans_decl_subst_instance u d :
  trans_decl (subst_instance u d) =
    TemplateBasicAst.map_decl (subst_instance u) (trans_decl d).
Proof.
  destruct d as [na [body|] A s];
    unfold trans_decl, PCUICEnvironment.subst_instance_decl,
      BasicAst.map_decl_su, TemplateBasicAst.map_decl; cbn;
    now rw !trans_subst_instance.
Qed.

Lemma trans_local_subst_instance u Γ :
  trans_local (subst_instance u Γ) =
    TemplateBasicAst.map_context (subst_instance u) (trans_local Γ).
Proof.
  change (map trans_decl (map (subst_instance u) Γ) =
    map (TemplateBasicAst.map_decl (subst_instance u)) (map trans_decl Γ)).
  rw !map_map. apply map_ext. intro d. apply trans_decl_subst_instance.
Qed.

Lemma template_context_names_trans names Γ : #|names| = #|Γ| ->
  template_context_names names (trans_local Γ) =
    Some (trans_local (map2 set_binder_name names Γ)).
Proof.
  induction names as [|na names ih] in Γ |- *; destruct Γ as [|d Γ];
    cbn [length]; intro same; try discriminate; [reflexivity|].
  cbn [trans_local map template_context_names map2].
  rw (ih Γ ltac:(lia)). destruct d as [old body A s]. reflexivity.
Qed.

Lemma trans_context_assumptions Γ :
  template_assumptions (trans_local Γ) = context_assumptions Γ.
Proof.
  induction Γ as [|[na [b|] A s] Γ ih]; cbn [trans_local trans_decl template_assumptions context_assumptions];
    cbn in *; now rw ?ih.
Qed.

Lemma trans_decl_subst σ k d :
  trans_decl (map_decl (subst σ k) d) =
  TemplateBasicAst.map_decl (Ast.subst (map trans σ) k) (trans_decl d).
Proof.
  destruct d as [na [b|] A s]; unfold trans_decl, map_decl, TemplateBasicAst.map_decl; cbn;
    now rw !trans_subst.
Qed.

Lemma trans_subst_context σ k Γ :
  trans_local (subst_context σ k Γ) = template_subst_context (map trans σ) k (trans_local Γ).
Proof.
  induction Γ as [|d Γ ih]; [reflexivity|].
  rw subst_context_snoc.
  change (trans_decl (subst_decl σ (#|Γ| + k) d) :: trans_local (subst_context σ k Γ) =
    TemplateBasicAst.map_decl (Ast.subst (map trans σ) (#|trans_local Γ| + k)) (trans_decl d) ::
      template_subst_context (map trans σ) k (trans_local Γ)).
  rw trans_local_length ih. f_equal. apply trans_decl_subst.
Qed.

Lemma trans_extended_subst Γ n :
  map trans (extended_subst Γ n) = template_extended_subst (trans_local Γ) n.
Proof.
  induction Γ as [|[na [b|] A s] Γ ih] in n |- *;
    cbn [extended_subst trans_local trans_decl template_extended_subst]; cbn.
  - reflexivity.
  - rw trans_subst trans_lift ih trans_context_assumptions.
    rw -ih length_map. reflexivity.
  - now rw ih.
Qed.

Lemma trans_expand_lets Γ t :
  trans (expand_lets Γ t) = template_expand_lets (trans_local Γ) (trans t).
Proof.
  unfold expand_lets, expand_lets_k, template_expand_lets.
  rw trans_subst trans_lift trans_extended_subst trans_local_length trans_context_assumptions.
  reflexivity.
Qed.

Definition template_erased_definition (d : def sort term) : TemplateBasicAst.def Ast.term :=
 {| TemplateBasicAst.dname := d.(dname); TemplateBasicAst.dtype := trans d.(dtype);
    TemplateBasicAst.dbody := trans d.(dbody); TemplateBasicAst.rarg := d.(rarg) |}.

Lemma trans_fix_context ds :
  trans_local (fix_context ds) = template_fix_context (map template_erased_definition ds).
Proof.
  unfold trans_local, fix_context, template_fix_context.
  rw map_rev map_mapi mapi_map. f_equal. apply mapi_ext. intros k d.
  unfold trans_decl, Ast.Env.vass. cbn. now rw trans_lift.
Qed.

Lemma trans_fix_subst ds :
  map trans (fix_subst ds) = template_recursive_subst false (map template_erased_definition ds).
Proof.
  unfold fix_subst, template_recursive_subst. rw length_map.
  generalize (List.length ds). intro n. induction n as [|n ih]; cbn; [reflexivity|].
  now rw ih.
Qed.

Lemma trans_cofix_subst ds :
  map trans (cofix_subst ds) = template_recursive_subst true (map template_erased_definition ds).
Proof.
  unfold cofix_subst, template_recursive_subst. rw length_map.
  generalize (List.length ds). intro n. induction n as [|n ih]; cbn; [reflexivity|].
  now rw ih.
Qed.

Lemma trans_unfold_fix ds idx :
  template_unfold false (map template_erased_definition ds) idx =
  option_map (fun result => (fst result, trans (snd result))) (unfold_fix ds idx).
Proof.
  unfold template_unfold, unfold_fix. rw nth_error_map.
  destruct (nth_error ds idx) as [d|]; [|reflexivity].
  cbn [option_map template_erased_definition]. now rw trans_subst trans_fix_subst.
Qed.

Lemma trans_telescope_binder k t :
  template_telescope_binder k (trans t) = telescope_binder k t.
Proof.
  induction t in k |- *; cbn; try reflexivity.
  all: try solve [destruct k; [reflexivity|auto]].
  all: try solve [auto].
  all: try solve [match goal with |- context [match trans ?x with _ => _ end] =>
    destruct (trans x); reflexivity end].
  all: try solve [match goal with |- context [Ast.mkApps _ ?l] => destruct l; reflexivity end].
  all: destruct prim as [? []]; reflexivity.
Qed.

Lemma trans_fix_relevance ds idx :
  template_fix_relevance (map template_erased_definition ds) idx =
  match nth_error ds idx with
  | Some d => option_map binder_relevance (telescope_binder d.(rarg) d.(dtype))
  | None => None end.
Proof.
  unfold template_fix_relevance. rw nth_error_map.
  destruct (nth_error ds idx) as [d|]; [|reflexivity].
  cbn. now rw trans_telescope_binder.
Qed.

Lemma trans_unfold_cofix ds idx :
  template_unfold true (map template_erased_definition ds) idx =
  option_map (fun result => (fst result, trans (snd result))) (unfold_cofix ds idx).
Proof.
  unfold template_unfold, unfold_cofix. rw nth_error_map.
  destruct (nth_error ds idx) as [d|]; [|reflexivity].
  cbn [option_map template_erased_definition]. now rw trans_subst trans_cofix_subst.
Qed.

(** The value substitution used by raw iota and motive application is
    exactly the kernel's telescope substitution, including local definitions. *)
Lemma template_context_values_outer_trans Δ args acc :
  (match template_context_values_outer (trans_local Δ) (map trans acc) (map trans args) with
   | Some (values, []) => Some values
   | _ => None
   end) = option_map (map trans) (make_context_subst Δ args acc).
Proof.
  induction Δ as [|[na [body|] A s] Δ ih] in args, acc |- *.
  - destruct args; reflexivity.
  - cbn [trans_local trans_decl map template_context_values_outer make_context_subst].
    cbn. rw -trans_subst. exact (ih args (subst0 acc body :: acc)).
  - destruct args as [|a args]; [reflexivity|].
    cbn [trans_local trans_decl map template_context_values_outer make_context_subst].
    exact (ih args (a :: acc)).
Qed.

Lemma template_context_values_trans Δ args :
  template_context_values (trans_local Δ) (map trans args) =
    option_map (map trans) (make_context_subst (List.rev Δ) args []).
Proof.
  unfold template_context_values.
  change ((match template_context_values_outer (List.rev (map trans_decl Δ)) [] (map trans args) with
    | Some (values, []) => Some values | _ => None end) =
    option_map (map trans) (make_context_subst (List.rev Δ) args [])).
  rw -map_rev. exact (template_context_values_outer_trans (List.rev Δ) args []).
Qed.

Lemma template_context_values_typed {cf : checker_flags} {Σ : global_env_ext} {Γ Δ args}
  (arguments : ctx_inst (typing Σ) Γ args (List.rev Δ)) :
  template_context_values (trans_local Δ) (map trans args) = Some (map trans (ctx_inst_sub arguments)).
Proof. rw template_context_values_trans (ctx_inst_sub_spec arguments). reflexivity. Qed.

Section TypedFixRelevance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : PCUICNormalInjectivity.Property1 Σ).

(** The direct evaluator's relevance read agrees with the sort of the
    recursive argument's type, for every typed fixpoint application. *)
Lemma template_fix_relevance_typed {Γ ds idx args T narg body a Targ s} :
  typing Σ Γ (mkApps (tFix ds idx) args) T -> unfold_fix ds idx = Some (narg, body) ->
  nth_error args narg = Some a -> typing Σ Γ a.(aa_arg) Targ -> typing Σ Γ Targ (tSort s) ->
  template_fix_relevance (map template_erased_definition ds) idx = Some (relevance_of_sort s).
Proof.
  intros typed unfolded selected argument sorted.
  unfold unfold_fix in unfolded. destruct (nth_error ds idx) as [d|] eqn:declared; [|discriminate].
  injection unfolded as same _. subst narg.
  destruct (fix_argument_binder wfΣ hInj typed declared selected argument sorted) as [na [binder relevance]].
  rw trans_fix_relevance declared /= binder /=. now rw relevance.
Qed.
End TypedFixRelevance.
End TemplateConversionContexts.

(** * [TemplateConversionInference] *)
From MetaRocq.SafeChecker Require TemplateMetadataCompleteness.
Module TemplateConversionInference.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Equations for the bare type reader on erased binders and recursive blocks.
    Premises describe smaller-budget calls, so these lemmas can be used by
    simulation induction without assuming exact source annotation recovery. *)
Import utils.
Import BasicAst Universes.
Import PCUICAst.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTranslation TemplateConversionContexts TemplateMetadataCompleteness.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_apply_type_append head Γ A xs ys :
  template_apply_type head Γ A (xs ++ ys) =
  match template_apply_type head Γ A xs with
  | Some B => template_apply_type head Γ B ys
  | None => None
  end.
Proof.
  induction xs as [|a xs ih] in A |- *; [reflexivity|].
  cbn [app template_apply_type]. destruct (head Γ A) as [B|]; [|reflexivity].
  destruct B; try reflexivity. apply ih.
Qed.

Lemma template_apply_type_success_split head Γ A xs ys C :
  template_apply_type head Γ A (xs ++ ys) = Some C ->
  {B : Ast.term & (template_apply_type head Γ A xs = Some B) *
    (template_apply_type head Γ B ys = Some C)}.
Proof.
  rw template_apply_type_append.
  destruct (template_apply_type head Γ A xs) as [B|] eqn:prefix; [|discriminate].
  intro suffix. exists B. split; [reflexivity|exact suffix].
Qed.

Section Reader.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Local Abbreviation infer := (template_infer declarations universes).
Local Abbreviation head := (template_whnf declarations universes).
Local Abbreviation sort_of := (template_sort declarations universes).

(** Flattening preserves the intermediate inferred type. When the source
    already has an application spine its prefix is read at the same budget;
    all head exposures still use the smaller budget. *)
Lemma template_infer_append n Γ f args : args <> [] ->
  infer (S n) Γ (Ast.mkApps f args) =
  match (if Ast.isApp f then infer (S n) Γ f else infer n Γ f) with
  | Some A => template_apply_type (head n) Γ A args
  | None => None
  end.
Proof.
  intros nonempty. destruct args as [|a args]; [contradiction|].
  destruct f; try reflexivity.
  cbn [Ast.mkApps Ast.isApp].
  rw !template_infer_next /template_infer_step.
  cbn -[template_apply_type template_infer template_whnf].
  destruct (infer n Γ f); [apply template_apply_type_append|reflexivity].
Qed.

Lemma template_infer_trans_application n Γ na sA sB A B f a C
    na' sA' sB' A' B' :
  infer (if Ast.isApp (trans f) then S n else n) (trans_local Γ) (trans f) = Some (trans C) ->
  head n (trans_local Γ) (trans C) = Some (trans (tProd na' sA' sB' A' B')) ->
  infer (S n) (trans_local Γ) (trans (tApp na sA sB A B f a)) =
    Some (trans (subst0 [a] B')).
Proof.
  intros read exposed. change (infer (S n) (trans_local Γ)
    (Ast.mkApps (trans f) [trans a]) = Some (trans (subst0 [a] B'))).
  rw (template_infer_append n (trans_local Γ) (trans f) [trans a] ltac:(discriminate)).
  destruct (Ast.isApp (trans f)); rw read; cbn [template_apply_type];
    rw exposed; cbn; now rw trans_subst.
Qed.

Lemma template_infer_trans_sort n Γ s :
  infer (S n) (trans_local Γ) (trans (tSort s)) = Some (trans (tSort (Sort.super s))).
Proof. reflexivity. Qed.

Lemma template_infer_trans_lambda n Γ na sA sB A cached body C sC :
  infer n (trans_local (Γ ,, vass na sA A)) (trans body) = Some (trans C) ->
  infer (S n) (trans_local Γ) (trans (tLambda na sA sB A cached body)) =
    Some (trans (tProd na sA sC A C)).
Proof.
  intro found. rw trans_local_assumption in found.
  rw template_infer_next /template_infer_step /= found. reflexivity.
Qed.

Lemma template_infer_trans_let n Γ na sA a A body cached C :
  infer n (trans_local (Γ ,, vdef na sA a A)) (trans body) = Some (trans C) ->
  infer (S n) (trans_local Γ) (trans (tLetIn na sA a A body cached)) =
    Some (trans (subst0 [a] C)).
Proof.
  intro found. rw trans_local_definition in found.
  rw template_infer_next /template_infer_step /= found /= trans_subst. reflexivity.
Qed.

Lemma template_infer_trans_product n Γ na sA sB A B readA readB :
  sort_of n (trans_local Γ) (trans A) = Some readA ->
  sort_of n (trans_local (Γ ,, vass na sA A)) (trans B) = Some readB ->
  infer (S n) (trans_local Γ) (trans (tProd na sA sB A B)) =
    Some (trans (tSort (Sort.sort_of_product readA readB))).
Proof.
  intros domain codomain. rw trans_local_assumption in codomain.
  rw template_infer_next /template_infer_step /= domain codomain. reflexivity.
Qed.

Lemma template_infer_trans_fix n Γ ds idx d :
  nth_error ds idx = Some d ->
  infer (S n) (trans_local Γ) (trans (tFix ds idx)) = Some (trans d.(dtype)).
Proof.
  intro selected. rw template_infer_next /template_infer_step /= nth_error_map selected. reflexivity.
Qed.

Lemma template_infer_trans_cofix n Γ ds idx d :
  nth_error ds idx = Some d ->
  infer (S n) (trans_local Γ) (trans (tCoFix ds idx)) = Some (trans d.(dtype)).
Proof.
  intro selected. rw template_infer_next /template_infer_step /= nth_error_map selected. reflexivity.
Qed.

Lemma template_sort_from_inferred_sort n Γ A s :
  infer (S n) (trans_local Γ) (trans A) = Some (trans (tSort s)) ->
  sort_of (S (S n)) (trans_local Γ) (trans A) = Some s.
Proof. intro found. rw template_sort_next found. reflexivity. Qed.

Lemma template_whnf_trans_local_definition n Γ i d body :
  nth_error Γ i = Some d -> d.(decl_body) = Some body ->
  head (S n) (trans_local Γ) (trans (tRel i)) =
    head n (trans_local Γ) (trans (lift (S i) 0 body)).
Proof.
  intros found definition.
  change (match nth_error (trans_local Γ) i with
    | Some d => match d.(TemplateBasicAst.decl_body) with
      | Some b => head n (trans_local Γ) (Ast.lift (S i) 0 b)
      | None => Some (Ast.tRel i) end
    | None => None end = head n (trans_local Γ) (trans (lift (S i) 0 body))).
  rw /trans_local nth_error_map found /= /trans_decl /= definition /= trans_lift. reflexivity.
Qed.

Lemma template_whnf_trans_let n Γ na sA a A body cached :
  head (S n) (trans_local Γ) (trans (tLetIn na sA a A body cached)) =
    head n (trans_local Γ) (trans (subst0 [a] body)).
Proof. rw trans_subst. reflexivity. Qed.

Lemma template_whnf_trans_beta n Γ na sA sB A B body a :
  head (S (S n)) (trans_local Γ)
    (trans (tApp na sA sB A B (tLambda na sA sB A B body) a)) =
  head (S n) (trans_local Γ) (trans (subst0 [a] body)).
Proof. rw trans_subst. reflexivity. Qed.

(** The bound for a binder is obtained from the bound for its body. It is
    uniform for every larger fuel value, rather than a successful sample run. *)
Lemma template_infer_lambda_eventually Γ na sA sB A cached body C sC :
  eventually (fun n => infer n (trans_local (Γ ,, vass na sA A)) (trans body) = Some (trans C)) ->
  eventually (fun n => infer n (trans_local Γ) (trans (tLambda na sA sB A cached body)) =
    Some (trans (tProd na sA sC A C))).
Proof.
  intros [bound complete]. exists (S bound). intros [|n] enough; [lia|].
  apply template_infer_trans_lambda. apply complete. lia.
Qed.

Lemma template_infer_let_eventually Γ na sA a A body cached C :
  eventually (fun n => infer n (trans_local (Γ ,, vdef na sA a A)) (trans body) = Some (trans C)) ->
  eventually (fun n => infer n (trans_local Γ) (trans (tLetIn na sA a A body cached)) =
    Some (trans (subst0 [a] C))).
Proof.
  intros [bound complete]. exists (S bound). intros [|n] enough; [lia|].
  apply template_infer_trans_let. apply complete. lia.
Qed.

Lemma template_infer_product_eventually Γ na sA sB A B readA readB :
  eventually (fun n => sort_of n (trans_local Γ) (trans A) = Some readA) ->
  eventually (fun n => sort_of n (trans_local (Γ ,, vass na sA A)) (trans B) = Some readB) ->
  eventually (fun n => infer n (trans_local Γ) (trans (tProd na sA sB A B)) =
    Some (trans (tSort (Sort.sort_of_product readA readB)))).
Proof.
  intros domain codomain. destruct (eventually_pair _ _ domain codomain) as [bound complete].
  exists (S bound). intros [|n] enough; [lia|].
  destruct (complete n ltac:(lia)) as [left right]. now apply template_infer_trans_product.
Qed.

End Reader.
End TemplateConversionInference.

(** * [TemplateConversionCorrectness] *)
From MetaRocq.PCUIC Require PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalComparisonInduction PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require PCUICSafeConversionComplete TemplateSyntaxEquality.
Module TemplateConversionCorrectness.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Proven cases of agreement for the executable Template comparator.
    The reduction and congruence simulation is a separate proof obligation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalSound.
Import PCUICToTemplate.
Import PCUICSafeConversionComplete TemplateConversion TemplateSyntaxEquality TemplateConversionTranslation.
Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma template_syntax_equal_refl fuel t :
  TemplateSyntacticComparison.template_syntax_equal fuel t t = true.
Proof.
  pose proof (@ReflectEq.eqb_refl _ template_term_reflect t) as same.
  change (eqb_template_term t t = true) in same.
  destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal]; now rw same.
Qed.

Lemma template_compare_reflexive Σ universes fuel Γ A s t :
  isconv_template_direct Σ universes fuel Γ A s t t = Some true.
Proof.
  unfold isconv_template_direct, template_compare, template_compare_with.
  now rw template_syntax_equal_refl.
Qed.

Lemma template_compare_irrelevant Σ universes fuel Γ A t u :
  isconv_template_direct Σ universes fuel Γ A Sort.sSProp t u = Some true.
Proof.
  unfold isconv_template_direct, template_compare, template_compare_with.
  destruct (TemplateSyntacticComparison.template_syntax_equal fuel t u); reflexivity.
Qed.

Lemma template_syntax_equal_surface_step fuel t u :
  template_surface_step t = Some u ->
  TemplateSyntacticComparison.template_syntax_equal (S fuel) t u = true.
Proof.
  intro step. cbn [TemplateSyntacticComparison.template_syntax_equal].
  destruct (eqb_template_term t u); [reflexivity|].
  rw step. apply template_syntax_equal_refl.
Qed.

Lemma template_compare_surface_step Σ universes fuel Γ A s t u :
  template_surface_step t = Some u ->
  isconv_template_direct Σ universes (S fuel) Γ A s t u = Some true.
Proof.
  intro step. unfold isconv_template_direct, template_compare, template_compare_with.
  now rw (template_syntax_equal_surface_step fuel t u step).
Qed.

Lemma template_syntax_equal_sorts fuel sl sr :
  TemplateSyntacticComparison.template_syntax_equal fuel (Ast.tSort sl) (Ast.tSort sr) = eqb sl sr.
Proof.
  destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal eqb_template_term template_surface_step];
    destruct (eqb sl sr); reflexivity.
Qed.

Lemma template_compare_sorts declarations constraints fuel Γ assigned sl sr :
  isconv_template_direct declarations (template_constraint_universes constraints)
    (S (S fuel)) Γ (Ast.tSort assigned) (Sort.super assigned) (Ast.tSort sl) (Ast.tSort sr) =
  Some (normal_sort_eqb constraints sl sr).
Proof.
  unfold isconv_template_direct, template_compare, template_compare_with.
  rw template_syntax_equal_sorts.
  destruct (eqb sl sr) eqn:same.
  - apply eqb_eq in same. subst sr. now rw normal_sort_eqb_refl.
  - destruct assigned; reflexivity.
Qed.

Section Certified.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Theorem template_reflexivity_agrees declarations universes fuel {Γ t A s}
  (ht hu : ∥ typing Σ Γ t A ∥) (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  isconv_template_direct declarations universes fuel (trans_local Γ)
    (trans A) s (trans t) (trans t) =
  Some (conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs)).
Proof. rw template_compare_reflexive isconv_term_view_reflexive. reflexivity. Qed.

Theorem template_proof_irrelevance_agrees declarations universes fuel {Γ t u A}
  (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
  (hAs : ∥ typing Σ Γ A (tSort Sort.sSProp) ∥) :
  isconv_template_direct declarations universes fuel (trans_local Γ)
    (trans A) Sort.sSProp (trans t) (trans u) =
  Some (conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs)).
Proof. rw template_compare_irrelevant isconv_term_view_proof. reflexivity. Qed.

(** Source typing suffices even when the application and lambda carry
    different annotations. The kernel's product injectivity justifies beta
    contraction at the caller's assigned type. *)
Theorem template_beta_agrees declarations universes fuel
  {Γ na sA sB A B na' sA' sB' A' B' body a T s}
  (ht : ∥ typing Σ Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' body) a) T ∥)
  (hu : ∥ typing Σ Γ (subst0 [a] body) T ∥)
  (hAs : ∥ typing Σ Γ T (tSort s) ∥) :
  isconv_template_direct declarations universes (S fuel) (trans_local Γ)
    (trans T) s (trans (tApp na sA sB A B (tLambda na' sA' sB' A' B' body) a))
    (trans (subst0 [a] body)) =
  Some (conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs)).
Proof.
  rw (template_compare_surface_step _ _ _ _ _ _ _ _
    (trans_surface_beta na sA sB A B na' sA' sB' A' B' body a)).
  assert (accepted : conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs) = true).
  { apply isconv_term_view_iff. destruct wfΣ as [w], hInj as [injective], ht as [typed].
    apply sq. exact (ComputationalSoundness.beta_step_comparison_injective w injective typed). }
  now rw accepted.
Qed.

Theorem template_zeta_agrees declarations universes fuel {Γ na sA A B body a T s}
  (ht : ∥ typing Σ Γ (tLetIn na sA a A body B) T ∥)
  (hu : ∥ typing Σ Γ (subst0 [a] body) T ∥)
  (hAs : ∥ typing Σ Γ T (tSort s) ∥) :
  isconv_template_direct declarations universes (S fuel) (trans_local Γ)
    (trans T) s (trans (tLetIn na sA a A body B)) (trans (subst0 [a] body)) =
  Some (conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs)).
Proof.
  rw (template_compare_surface_step _ _ _ _ _ _ _ _ (trans_surface_zeta na sA a A body B)).
  assert (accepted : conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs) = true).
  { apply isconv_term_view_iff. destruct wfΣ as [w], ht as [typed].
    apply sq. exact (ComputationalSoundness.let_step_comparison_sound w typed). }
  now rw accepted.
Qed.

Theorem certified_sort_answer {Γ sl sr A s}
  (ht : ∥ typing Σ Γ (tSort sl) A ∥) (hu : ∥ typing Σ Γ (tSort sr) A ∥)
  (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs) =
  normal_sort_eqb Σ sl sr.
Proof.
  destruct (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs)
    as [converted|error rejected]; cbn.
  - symmetry. exact (sort_conversion_universe_agreement wfΣ hInj ht hu converted).
  - destruct (normal_sort_eqb Σ sl sr) eqn:equal; [|reflexivity].
    exfalso. exact (rejected (sort_conversion wfΣ hInj ht hu equal)).
Qed.

(** Agreement includes rejection, with the same constraint-aware universe
    decision as the certified checker. Two units of budget suffice. *)
Theorem template_sorts_agree declarations fuel {Γ sl sr assigned}
  (ht : ∥ typing Σ Γ (tSort sl) (tSort assigned) ∥)
  (hu : ∥ typing Σ Γ (tSort sr) (tSort assigned) ∥)
  (hAs : ∥ typing Σ Γ (tSort assigned) (tSort (Sort.super assigned)) ∥) :
  isconv_template_direct declarations (template_constraint_universes Σ)
    (S (S fuel)) (trans_local Γ) (trans (tSort assigned)) (Sort.super assigned)
    (trans (tSort sl)) (trans (tSort sr)) =
  Some (conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs)).
Proof. rw certified_sort_answer. apply template_compare_sorts. Qed.

End Certified.
End TemplateConversionCorrectness.

(** * [TemplateConversionVariables] *)
Module TemplateConversionVariables.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Agreement for local assumptions compared at a universe. Local definitions
    are excluded here: different defined variables can reduce to equal terms. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICToTemplate.
Import PCUICSafeConversionComplete TemplateConversion TemplateConversionCorrectness TemplateConversionTranslation TemplateSyntaxEquality.
Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma template_whnf_trans_assumption declarations universes fuel Γ i d :
  nth_error Γ i = Some d -> d.(decl_body) = None ->
  template_whnf declarations universes (S fuel) (trans_local Γ) (Ast.tRel i) = Some (Ast.tRel i).
Proof.
  intros found assumption.
  change (match nth_error (trans_local Γ) i with
    | Some d => match d.(TemplateBasicAst.decl_body) with
      | Some b => template_whnf declarations universes fuel (trans_local Γ) (Ast.lift (S i) 0 b)
      | None => Some (Ast.tRel i) end
    | None => None end = Some (Ast.tRel i)).
  rw /trans_local nth_error_map found /= /trans_decl /= assumption. reflexivity.
Qed.

Lemma template_infer_trans_rel declarations universes fuel Γ i d :
  nth_error Γ i = Some d ->
  template_infer declarations universes (S fuel) (trans_local Γ) (Ast.tRel i) =
    Some (trans (lift (S i) 0 d.(decl_type))).
Proof.
  intro found.
  change (option_map (fun d => Ast.lift (S i) 0 d.(TemplateBasicAst.decl_type))
    (nth_error (trans_local Γ) i) = Some (trans (lift (S i) 0 d.(decl_type)))).
  rw /trans_local nth_error_map found /= /trans_decl /= trans_lift. reflexivity.
Qed.

Lemma template_syntax_equal_rels fuel i j :
  TemplateSyntacticComparison.template_syntax_equal fuel (Ast.tRel i) (Ast.tRel j) = Nat.eqb i j.
Proof.
  assert (same_test : eqb i j = Nat.eqb i j).
  { destruct (ReflectEq.eqb_spec i j) as [same|different].
    - subst j. symmetry. apply Nat.eqb_refl.
    - symmetry. now apply Nat.eqb_neq. }
  destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal eqb_template_term template_surface_step];
    rw same_test; destruct (Nat.eqb i j); reflexivity.
Qed.

Local Opaque TemplateSyntacticComparison.template_syntax_equal.

Lemma template_compare_neutral_rels declarations universes fuel Γ i j :
  template_compare_neutral declarations universes (S fuel) Γ (Ast.tRel i) (Ast.tRel j) = Some (Nat.eqb i j).
Proof.
  change ((if TemplateSyntacticComparison.template_syntax_equal (S fuel) (Ast.tRel i) (Ast.tRel j)
    then Some true else Some (Nat.eqb i j)) = Some (Nat.eqb i j)).
  rw template_syntax_equal_rels. now destruct (Nat.eqb i j).
Qed.

Local Opaque template_compare_neutral.
Lemma template_compare_assumptions declarations universes fuel Γ i j di dj assigned :
  nth_error Γ i = Some di -> di.(decl_body) = None ->
  nth_error Γ j = Some dj -> dj.(decl_body) = None ->
  isconv_template_direct declarations universes (S (S fuel)) (trans_local Γ)
    (Ast.tSort assigned) (Sort.super assigned) (Ast.tRel i) (Ast.tRel j) = Some (Nat.eqb i j).
Proof.
  intros left_lookup left_assumption right_lookup right_assumption.
  destruct (Nat.eqb i j) eqn:same.
  - apply Nat.eqb_eq in same. subst j. apply template_compare_reflexive.
  - unfold isconv_template_direct, template_compare, template_compare_with.
    rw template_syntax_equal_rels same.
    assert (relevant : Sort.is_sprop (Sort.super assigned) = false)
      by (destruct assigned; reflexivity).
    rw relevant.
    rw template_compare_worker_step /template_compare_step.
    rw (template_whnf_trans_assumption _ _ _ _ _ _ left_lookup left_assumption).
    rw (template_whnf_trans_assumption _ _ _ _ _ _ right_lookup right_assumption).
    change (template_compare_neutral declarations universes (S fuel) (trans_local Γ)
      (Ast.tRel i) (Ast.tRel j) = Some false).
    rw template_compare_neutral_rels same. reflexivity.
Qed.

Section Certified.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Theorem certified_assumption_answer {Γ i j di dj assigned s}
  (left_lookup : nth_error Γ i = Some di) (left_assumption : di.(decl_body) = None)
  (right_lookup : nth_error Γ j = Some dj) (right_assumption : dj.(decl_body) = None)
  (ht : ∥ typing Σ Γ (tRel i) (tSort assigned) ∥)
  (hu : ∥ typing Σ Γ (tRel j) (tSort assigned) ∥)
  (hAs : ∥ typing Σ Γ (tSort assigned) (tSort s) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs) = Nat.eqb i j.
Proof.
  destruct (Nat.eqb i j) eqn:same.
  - apply Nat.eqb_eq in same. subst j. apply isconv_term_view_reflexive.
  - destruct (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs)
      as [converted|error rejected]; [|reflexivity].
    exfalso. destruct converted as [converted], hComparison as [injective].
    assert (left_neutral : TypingCertificates.whne Σ Γ (tRel i)).
    { constructor. now rw left_lookup /= left_assumption. }
    assert (right_neutral : TypingCertificates.whne Σ Γ (tRel j)).
    { constructor. now rw right_lookup /= right_assumption. }
    pose proof (agreement := declarative_neutral_injectivity
      injective.(comparison_neutral_injectivity) Γ (tRel i) (tRel j) (tSort assigned)
      (dpt_sort Σ Γ assigned) left_neutral right_neutral converted).
    pose proof (equal := declarative_neutral_rel_left agreement).
    injection equal as indices. subst j. now rw Nat.eqb_refl in same.
Qed.

Theorem template_assumptions_agree declarations universes fuel {Γ i j di dj assigned}
  (left_lookup : nth_error Γ i = Some di) (left_assumption : di.(decl_body) = None)
  (right_lookup : nth_error Γ j = Some dj) (right_assumption : dj.(decl_body) = None)
  (ht : ∥ typing Σ Γ (tRel i) (tSort assigned) ∥)
  (hu : ∥ typing Σ Γ (tRel j) (tSort assigned) ∥)
  (hAs : ∥ typing Σ Γ (tSort assigned) (tSort (Sort.super assigned)) ∥) :
  isconv_template_direct declarations universes (S (S fuel)) (trans_local Γ)
    (trans (tSort assigned)) (Sort.super assigned) (trans (tRel i)) (trans (tRel j)) =
  Some (conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs)).
Proof.
  rw (certified_assumption_answer left_lookup left_assumption right_lookup right_assumption ht hu hAs).
  exact (template_compare_assumptions _ _ _ _ _ _ _ _ _
    left_lookup left_assumption right_lookup right_assumption).
Qed.

End Certified.
End TemplateConversionVariables.

(** * [TemplateConversionInferenceSoundness] *)
From MetaRocq.PCUIC Require PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAlphaAdmissible PCUICWfUniverses PCUICConversionBoundary PCUICSubstitution PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete.
From MetaRocq.SafeChecker Require TemplateAnnotationCompleteness TemplateElaborationCompleteness.
From Equations.Prop Require DepElim.
Module TemplateConversionInferenceSoundness.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Type-reader simulation cases for erased PCUIC sources. Retyping accounts
    for types that differ from the source's stored annotations. The smaller
    reader calls in the binder cases are premises for simulation induction. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAlphaAdmissible PCUICWfUniverses PCUICConversionBoundary PCUICSubstitution PCUICAnnotatedTypingBoundary.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionInference TemplateAnnotationCompleteness TemplateElaborationCompleteness TemplateConversionVariables TemplateMetadataCompleteness.
Import ssreflect ssrbool Lia.
Import DepElim.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ReaderLeaves.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** A trailing type conversion does not prevent reading the canonical type
    fixed by the source node. Reversing its typed conversion chain retypes
    the original subject, so no new annotated subject is constructed. *)
Lemma template_source_head_typing {Γ t A B} :
  typing Σ Γ t A -> head_type Σ Γ t B -> typing Σ Γ t B.
Proof.
  intros typed canonical.
  destruct (typing_head_chain typed) as [C [source chain]].
  pose proof (head_type_unique wfΣ source canonical) as same. subst C.
  exact (type_chain_with_sortings (chain_sym chain)
    (chain_target_sortings_of wfΣ (chain_sym chain)) t typed).
Qed.

Theorem template_rel_reader_sound declarations universes n {Γ i d A}
  (typed : typing Σ Γ (tRel i) A) (selected : nth_error Γ i = Some d) :
  (template_infer declarations universes (S n) (trans_local Γ) (trans (tRel i)) =
    Some (trans (lift (S i) 0 d.(decl_type)))) *
  typing Σ Γ (tRel i) (lift (S i) 0 d.(decl_type)).
Proof.
  split; [now apply template_infer_trans_rel|].
  eapply template_source_head_typing; [exact typed|]. now constructor.
Qed.

Theorem template_sort_reader_sound declarations universes n {Γ s A}
  (typed : typing Σ Γ (tSort s) A) :
  (template_infer declarations universes (S n) (trans_local Γ) (trans (tSort s)) =
    Some (trans (tSort (Sort.super s)))) *
  typing Σ Γ (tSort s) (tSort (Sort.super s)).
Proof.
  split; [apply template_infer_trans_sort|].
  eapply template_source_head_typing; [exact typed|constructor].
Qed.

Theorem template_fix_reader_sound declarations universes n {Γ ds idx d A}
  (typed : typing Σ Γ (tFix ds idx) A) (selected : nth_error ds idx = Some d) :
  (template_infer declarations universes (S n) (trans_local Γ) (trans (tFix ds idx)) =
    Some (trans d.(dtype))) * typing Σ Γ (tFix ds idx) d.(dtype).
Proof.
  split; [now apply template_infer_trans_fix|].
  eapply template_source_head_typing; [exact typed|]. now constructor.
Qed.

Theorem template_cofix_reader_sound declarations universes n {Γ ds idx d A}
  (typed : typing Σ Γ (tCoFix ds idx) A) (selected : nth_error ds idx = Some d) :
  (template_infer declarations universes (S n) (trans_local Γ) (trans (tCoFix ds idx)) =
    Some (trans d.(dtype))) * typing Σ Γ (tCoFix ds idx) d.(dtype).
Proof.
  split; [now apply template_infer_trans_cofix|].
  eapply template_source_head_typing; [exact typed|]. now constructor.
Qed.

(** At recursive heads, one reader step suffices for every typed source.
    The selected declaration is recovered from typing, not supplied as an
    extra successful-lookup assumption. No body normalization is required. *)
Theorem template_fix_reader_total declarations universes {Γ ds idx A}
  (typed : typing Σ Γ (tFix ds idx) A) :
  {d : def sort term & (nth_error ds idx = Some d) *
    (forall n, (template_infer declarations universes (S n) (trans_local Γ) (trans (tFix ds idx)) =
      Some (trans d.(dtype))) * typing Σ Γ (tFix ds idx) d.(dtype))}.
Proof.
  destruct (inversion_tFix typed) as [d [context [guard [selected rest]]]].
  exists d. split; [exact selected|]. intro n. exact (template_fix_reader_sound declarations universes n typed selected).
Qed.

Theorem template_cofix_reader_total declarations universes {Γ ds idx A}
  (typed : typing Σ Γ (tCoFix ds idx) A) :
  {d : def sort term & (nth_error ds idx = Some d) *
    (forall n, (template_infer declarations universes (S n) (trans_local Γ) (trans (tCoFix ds idx)) =
      Some (trans d.(dtype))) * typing Σ Γ (tCoFix ds idx) d.(dtype))}.
Proof.
  destruct (inversion_tCoFix typed) as [d [context [guard [selected rest]]]].
  exists d. split; [exact selected|]. intro n. exact (template_cofix_reader_sound declarations universes n typed selected).
Qed.

End ReaderLeaves.

Section Binders.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Lemma template_product_retyping {Γ na sA sB readA readB A B}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (codomain : typing Σ (Γ ,, vass na sA A) B (tSort sB))
  (read_domain : typing Σ Γ A (tSort readA))
  (read_codomain : typing Σ (Γ ,, vass na sA A) B (tSort readB)) :
  typing Σ Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product readA readB)).
Proof.
  assert (judge : lift_typing typing Σ Γ (j_vass_s na A sA)).
  { split; [exact tt|]. exists sA. split; [exact domain|now split]. }
  pose proof (wfΓ := typing_wf_local domain).
  pose proof (old_wf := wf_sort_product (typing_wf_sort wfΣ domain) (typing_wf_sort wfΣ codomain)).
  pose proof (new_wf := wf_sort_product (typing_wf_sort wfΣ read_domain) (typing_wf_sort wfΣ read_codomain)).
  pose proof (domain_sorts := sort_of_type_unique wfΣ hNorm hInj domain read_domain).
  pose proof (codomain_sorts := sort_of_type_unique wfΣ hNorm hInj codomain read_codomain).
  eapply type_Cumul.
  - exact (type_Prod Σ Γ na A B sA sB judge codomain).
  - exact (type_Sort Σ Γ _ wfΓ new_wf).
  - apply cumul_Sort; [exact wfΓ|exact old_wf|exact new_wf|].
    now apply compare_sort_product'.
Qed.

Lemma template_lambda_retyping {Γ na sA sB sC A B C body}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (cached : typing Σ (Γ ,, vass na sA A) B (tSort sB))
  (typed_body : typing Σ (Γ ,, vass na sA A) body B)
  (inferred : typing Σ (Γ ,, vass na sA A) C (tSort sC))
  (inferred_body : typing Σ (Γ ,, vass na sA A) body C) :
  typing Σ Γ (tLambda na sA sB A B body) (tProd na sA sC A C).
Proof.
  assert (judge : lift_typing typing Σ Γ (j_vass_s na A sA)).
  { split; [exact tt|]. exists sA. split; [exact domain|now split]. }
  pose proof (body_types := chain_conversion_at_sort wfΣ
    (typing_unique wfΣ _ body B C typed_body inferred_body) cached).
  pose proof (products := reconstructed_product_conversion wfΣ hInj hNorm
    domain domain relevance (cumul_Refl typing Σ Γ Conv A (tSort sA) domain) inferred body_types).
  pose proof (new_type := type_Prod Σ Γ na A C sA sC judge inferred).
  eapply type_Cumul.
  - exact (type_Lambda Σ Γ na A body B sA sB judge cached typed_body).
  - exact new_type.
  - apply cumul_Sym. eapply (conv_retarget (wfΣ := wfΣ)); [|exact new_type].
    now apply cumul_Sym.
Qed.

Lemma template_let_retyping {Γ na sA sB sC A B C a body}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (value : typing Σ Γ a A)
  (cached : typing Σ (Γ ,, vdef na sA a A) B (tSort sB))
  (typed_body : typing Σ (Γ ,, vdef na sA a A) body B)
  (inferred : typing Σ (Γ ,, vdef na sA a A) C (tSort sC))
  (inferred_body : typing Σ (Γ ,, vdef na sA a A) body C) :
  typing Σ Γ (tLetIn na sA a A body B) (subst0 [a] C).
Proof.
  assert (judge : lift_typing typing Σ Γ
    (Judge (Some a) A (Some sA) (Some na.(binder_relevance)))).
  { split; [exact value|]. exists sA. split; [exact domain|now split]. }
  pose proof (subjects := reconstructed_let_conversion wfΣ hInj hNorm
    domain domain relevance (cumul_Refl typing Σ Γ Conv A (tSort sA) domain)
    (cumul_Refl typing Σ Γ Conv a A value) cached
    (cumul_Refl typing Σ _ Conv body B typed_body) inferred_body).
  pose proof (new_at_old := (cumul_typing wfΣ _ Conv _ _ _ subjects).2).
  pose proof (new_at_new := type_LetIn Σ Γ na a A body C sA sC judge inferred inferred_body).
  eapply typing_along_cumul_path.
  - exact (typing_unique_path wfΣ _ _ _ _ new_at_old new_at_new).
  - exact (type_LetIn Σ Γ na a A body B sA sB judge cached typed_body).
Qed.

(** The runtime result and its typing are proved together, from the smaller
    body's computation and typing. No equality with the cached type is needed. *)
Theorem template_product_reader_sound_step declarations universes n {Γ na sA sB readA readB A B}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (codomain : typing Σ (Γ ,, vass na sA A) B (tSort sB))
  (read_domain : typing Σ Γ A (tSort readA))
  (read_codomain : typing Σ (Γ ,, vass na sA A) B (tSort readB))
  (found_domain : template_sort declarations universes n (trans_local Γ) (trans A) = Some readA)
  (found_codomain : template_sort declarations universes n (trans_local (Γ ,, vass na sA A))
    (trans B) = Some readB) :
  (template_infer declarations universes (S n) (trans_local Γ) (trans (tProd na sA sB A B)) =
    Some (trans (tSort (Sort.sort_of_product readA readB)))) *
  typing Σ Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product readA readB)).
Proof.
  split.
  - now apply template_infer_trans_product.
  - exact (template_product_retyping domain relevance codomain read_domain read_codomain).
Qed.

Theorem template_lambda_reader_sound_step declarations universes n {Γ na sA sB sC A B C body}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (cached : typing Σ (Γ ,, vass na sA A) B (tSort sB))
  (typed_body : typing Σ (Γ ,, vass na sA A) body B)
  (inferred : typing Σ (Γ ,, vass na sA A) C (tSort sC))
  (inferred_body : typing Σ (Γ ,, vass na sA A) body C)
  (found : template_infer declarations universes n (trans_local (Γ ,, vass na sA A))
    (trans body) = Some (trans C)) :
  (template_infer declarations universes (S n) (trans_local Γ)
    (trans (tLambda na sA sB A B body)) = Some (trans (tProd na sA sC A C))) *
  typing Σ Γ (tLambda na sA sB A B body) (tProd na sA sC A C).
Proof.
  split.
  - now apply template_infer_trans_lambda.
  - exact (template_lambda_retyping domain relevance cached typed_body inferred inferred_body).
Qed.

Theorem template_let_reader_sound_step declarations universes n {Γ na sA sB sC A B C a body}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (value : typing Σ Γ a A)
  (cached : typing Σ (Γ ,, vdef na sA a A) B (tSort sB))
  (typed_body : typing Σ (Γ ,, vdef na sA a A) body B)
  (inferred : typing Σ (Γ ,, vdef na sA a A) C (tSort sC))
  (inferred_body : typing Σ (Γ ,, vdef na sA a A) body C)
  (found : template_infer declarations universes n (trans_local (Γ ,, vdef na sA a A))
    (trans body) = Some (trans C)) :
  (template_infer declarations universes (S n) (trans_local Γ)
    (trans (tLetIn na sA a A body B)) = Some (trans (subst0 [a] C))) *
  typing Σ Γ (tLetIn na sA a A body B) (subst0 [a] C).
Proof.
  split.
  - now apply template_infer_trans_let.
  - exact (template_let_retyping domain relevance value cached typed_body inferred inferred_body).
Qed.

End Binders.

Section Applications.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

(** Reading a different product for the same function changes the result
    type without changing the source application. Product injectivity supplies
    the cache comparisons; typing uniqueness transfers the resulting type. *)
Lemma template_application_retyping
  {Γ na na' sA sA' sB sB' A A' B B' f a}
  (old_head : typing Σ Γ f (tProd na sA sB A B))
  (argument : typing Σ Γ a A)
  (new_head : typing Σ Γ f (tProd na' sA' sB' A' B')) :
  typing Σ Γ (tApp na sA sB A B f a) (subst0 [a] B').
Proof.
  pose proof (agreed := reconstructed_application_conversion wfΣ hInj
    (cumul_Refl typing Σ Γ Conv f _ old_head)
    (cumul_Refl typing Σ Γ Conv a _ argument) new_head).
  destruct (cumul_typing wfΣ Γ Conv _ _ _ agreed) as [old_at_old new_at_old].
  assert (new_at_new : typing Σ Γ (tApp na' sA' sB' A' B' f a) (subst0 [a] B')).
  { eapply template_source_head_typing; [exact wfΣ|exact new_at_old|constructor]. }
  eapply typing_along_cumul_path; [|exact old_at_old].
  exact (typing_unique_path wfΣ _ _ _ _ new_at_old new_at_new).
Qed.
Theorem template_application_reader_sound_step declarations universes n
  {Γ na na' sA sA' sB sB' A A' B B' f a C}
  (old_head : typing Σ Γ f (tProd na sA sB A B))
  (argument : typing Σ Γ a A)
  (new_head : typing Σ Γ f (tProd na' sA' sB' A' B'))
  (read : template_infer declarations universes
    (if Ast.isApp (trans f) then S n else n) (trans_local Γ) (trans f) = Some (trans C))
  (exposed : template_whnf declarations universes n (trans_local Γ) (trans C) =
    Some (trans (tProd na' sA' sB' A' B'))) :
  (template_infer declarations universes (S n) (trans_local Γ)
    (trans (tApp na sA sB A B f a)) = Some (trans (subst0 [a] B'))) *
  typing Σ Γ (tApp na sA sB A B f a) (subst0 [a] B').
Proof.
  split.
  - now eapply template_infer_trans_application.
  - exact (template_application_retyping old_head argument new_head).
Qed.
End Applications.

(** The reader invariant includes the sort needed by later type-directed
    comparisons. Its witness is logical data used by this proof, not a value
    constructed by the executable bare reader. *)
Definition template_reader_success {cf : checker_flags} (Σ : global_env_ext)
  declarations universes Γ t fuel : Type :=
  {C : term & {s : sort &
    (template_infer declarations universes fuel (trans_local Γ) (trans t) = Some (trans C)) *
    (typing Σ Γ t C * typing Σ Γ C (tSort s))}}.

Definition template_sort_success {cf : checker_flags} (Σ : global_env_ext)
  declarations universes Γ A fuel : Type :=
  {s : sort & (template_sort declarations universes fuel (trans_local Γ) (trans A) = Some s) *
    typing Σ Γ A (tSort s)}.

Section ReaderBounds.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_reader_success_intro declarations universes fuel {Γ t C} :
  template_infer declarations universes fuel (trans_local Γ) (trans t) = Some (trans C) ->
  typing Σ Γ t C -> template_reader_success Σ declarations universes Γ t fuel.
Proof.
  intros found typed. destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
  exists C, s. exact (found, (typed, sorted)).
Qed.

Theorem template_sort_reader_eventually declarations universes {Γ s A}
  (typed : typing Σ Γ (tSort s) A) :
  eventually (template_reader_success Σ declarations universes Γ (tSort s)).
Proof.
  exists 1. intros [|n] enough; [lia|].
  destruct (template_sort_reader_sound wfΣ declarations universes n typed) as [found result].
  exact (template_reader_success_intro declarations universes (S n) found result).
Qed.

Lemma template_typed_rel_lookup {Γ i A} (typed : typing Σ Γ (tRel i) A) :
  {d : context_decl & nth_error Γ i = Some d}.
Proof.
  destruct (typing_head_chain typed) as [C [head chain]].
  depelim head. eexists; eassumption.
Qed.

Theorem template_rel_reader_eventually declarations universes {Γ i A}
  (typed : typing Σ Γ (tRel i) A) :
  eventually (template_reader_success Σ declarations universes Γ (tRel i)).
Proof.
  destruct (template_typed_rel_lookup typed) as [d selected].
  exists 1. intros [|n] enough; [lia|].
  destruct (template_rel_reader_sound wfΣ declarations universes n typed selected) as [found result].
  exact (template_reader_success_intro declarations universes (S n) found result).
Qed.

Theorem template_fix_reader_eventually declarations universes {Γ ds idx A}
  (typed : typing Σ Γ (tFix ds idx) A) :
  eventually (template_reader_success Σ declarations universes Γ (tFix ds idx)).
Proof.
  destruct (template_fix_reader_total wfΣ declarations universes typed) as [d [selected complete]].
  exists 1. intros [|n] enough; [lia|]. destruct (complete n) as [found result].
  exact (template_reader_success_intro declarations universes (S n) found result).
Qed.

Theorem template_cofix_reader_eventually declarations universes {Γ ds idx A}
  (typed : typing Σ Γ (tCoFix ds idx) A) :
  eventually (template_reader_success Σ declarations universes Γ (tCoFix ds idx)).
Proof.
  destruct (template_cofix_reader_total wfΣ declarations universes typed) as [d [selected complete]].
  exists 1. intros [|n] enough; [lia|]. destruct (complete n) as [found result].
  exact (template_reader_success_intro declarations universes (S n) found result).
Qed.

Context (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Theorem template_lambda_reader_eventually declarations universes {Γ na sA sB A B body}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (cached : typing Σ (Γ ,, vass na sA A) B (tSort sB))
  (typed_body : typing Σ (Γ ,, vass na sA A) body B) :
  eventually (template_reader_success Σ declarations universes (Γ ,, vass na sA A) body) ->
  eventually (template_reader_success Σ declarations universes Γ (tLambda na sA sB A B body)).
Proof.
  intros [bound complete]. exists (S bound). intros [|n] enough; [lia|].
  destruct (complete n ltac:(lia)) as [C [sC [found [body_typed inferred]]]].
  destruct (template_lambda_reader_sound_step wfΣ hInj hNorm declarations universes n
    domain relevance cached typed_body inferred body_typed found) as [read result].
  exact (template_reader_success_intro declarations universes (S n) read result).
Qed.

Theorem template_let_reader_eventually declarations universes {Γ na sA sB A B a body}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (value : typing Σ Γ a A)
  (cached : typing Σ (Γ ,, vdef na sA a A) B (tSort sB))
  (typed_body : typing Σ (Γ ,, vdef na sA a A) body B) :
  eventually (template_reader_success Σ declarations universes (Γ ,, vdef na sA a A) body) ->
  eventually (template_reader_success Σ declarations universes Γ (tLetIn na sA a A body B)).
Proof.
  intros [bound complete]. exists (S bound). intros [|n] enough; [lia|].
  destruct (complete n ltac:(lia)) as [C [sC [found [body_typed inferred]]]].
  destruct (template_let_reader_sound_step wfΣ hInj hNorm declarations universes n
    domain relevance value cached typed_body inferred body_typed found) as [read result].
  exact (template_reader_success_intro declarations universes (S n) read result).
Qed.

Theorem template_product_reader_eventually declarations universes {Γ na sA sB A B}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (codomain : typing Σ (Γ ,, vass na sA A) B (tSort sB)) :
  eventually (template_sort_success Σ declarations universes Γ A) ->
  eventually (template_sort_success Σ declarations universes (Γ ,, vass na sA A) B) ->
  eventually (template_reader_success Σ declarations universes Γ (tProd na sA sB A B)).
Proof.
  intros left right. destruct (eventually_pair _ _ left right) as [bound complete].
  exists (S bound). intros [|n] enough; [lia|].
  destruct (complete n ltac:(lia)) as [[readA [foundA typedA]] [readB [foundB typedB]]].
  destruct (template_product_reader_sound_step wfΣ hInj hNorm declarations universes n
    domain relevance codomain typedA typedB foundA foundB) as [read result].
  exact (template_reader_success_intro declarations universes (S n) read result).
Qed.

End ReaderBounds.

(** Completeness fixes the inferred type before choosing a budget. A witness
    allowed to vary with the budget would not provide a uniform normalization
    bound for the subsequent sort reader. *)
Definition template_reader_complete {cf : checker_flags} (Σ : global_env_ext)
  declarations universes Γ t : Type :=
  {C : term & (typing Σ Γ t C) *
    eventually (fun fuel => template_infer declarations universes fuel
      (trans_local Γ) (trans t) = Some (trans C))}.

Definition template_sort_complete {cf : checker_flags} (Σ : global_env_ext)
  declarations universes Γ A : Type :=
  {s : sort & (typing Σ Γ A (tSort s)) *
    eventually (fun fuel => template_sort declarations universes fuel
      (trans_local Γ) (trans A) = Some s)}.

Section StableReaders.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_reader_complete_success declarations universes Γ t :
  template_reader_complete Σ declarations universes Γ t ->
  eventually (template_reader_success Σ declarations universes Γ t).
Proof.
  intros [C [typed [bound complete]]]. exists bound. intros fuel enough.
  exact (template_reader_success_intro wfΣ declarations universes fuel (complete fuel enough) typed).
Qed.

Lemma template_sort_complete_success declarations universes Γ A :
  template_sort_complete Σ declarations universes Γ A ->
  eventually (template_sort_success Σ declarations universes Γ A).
Proof.
  intros [s [typed [bound complete]]]. exists bound. intros fuel enough.
  exists s. exact (complete fuel enough, typed).
Qed.

(** The head evaluator's recursive simulation supplies both its computation
    and the conversion of the fixed inferred type to a sort. Neither witness
    depends on the budget subsequently chosen by the caller. *)
Lemma template_sort_complete_from_reader declarations universes Γ A C s r
  (typed : typing Σ Γ A C)
  (converted : cumulSpec0 typing Σ Γ Conv C (tSort s) (tSort r)) :
  eventually (fun fuel => template_infer declarations universes fuel
    (trans_local Γ) (trans A) = Some (trans C)) ->
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans C) = Some (trans (tSort s))) ->
  template_sort_complete Σ declarations universes Γ A.
Proof.
  intros reader head. exists s. split.
  - eapply type_Cumul; [exact typed| |exact converted].
    exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
  - destruct (eventually_pair _ _ reader head) as [bound complete].
    exists (S bound). intros [|fuel] enough; [lia|].
    destruct (complete fuel ltac:(lia)) as [read exposed].
    rw template_sort_next read exposed. reflexivity.
Qed.

Theorem template_rel_reader_complete declarations universes {Γ i A}
  (typed : typing Σ Γ (tRel i) A) :
  template_reader_complete Σ declarations universes Γ (tRel i).
Proof.
  destruct (template_typed_rel_lookup typed) as [d selected].
  exists (lift (S i) 0 d.(decl_type)). split.
  - exact (template_rel_reader_sound wfΣ declarations universes 0 typed selected).2.
  - exists 1. intros [|n] enough; [lia|]. now apply template_infer_trans_rel.
Qed.

Theorem template_sort_reader_complete declarations universes {Γ s A}
  (typed : typing Σ Γ (tSort s) A) :
  template_reader_complete Σ declarations universes Γ (tSort s).
Proof.
  exists (tSort (Sort.super s)). split.
  - exact (template_sort_reader_sound wfΣ declarations universes 0 typed).2.
  - exists 1. intros [|n] enough; [lia|]. reflexivity.
Qed.

Theorem template_fix_reader_complete declarations universes {Γ ds idx A}
  (typed : typing Σ Γ (tFix ds idx) A) :
  template_reader_complete Σ declarations universes Γ (tFix ds idx).
Proof.
  destruct (template_fix_reader_total wfΣ declarations universes typed) as [d [selected complete]].
  exists d.(dtype). split; [exact (complete 0).2|].
  exists 1. intros [|n] enough; [lia|]. exact (complete n).1.
Qed.

Theorem template_cofix_reader_complete declarations universes {Γ ds idx A}
  (typed : typing Σ Γ (tCoFix ds idx) A) :
  template_reader_complete Σ declarations universes Γ (tCoFix ds idx).
Proof.
  destruct (template_cofix_reader_total wfΣ declarations universes typed) as [d [selected complete]].
  exists d.(dtype). split; [exact (complete 0).2|].
  exists 1. intros [|n] enough; [lia|]. exact (complete n).1.
Qed.

Context (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Theorem template_application_reader_complete declarations universes
  {Γ na na' sA sA' sB sB' A A' B B' f a C}
  (old_head : typing Σ Γ f (tProd na sA sB A B))
  (argument : typing Σ Γ a A)
  (new_head : typing Σ Γ f (tProd na' sA' sB' A' B')) :
  eventually (fun fuel => template_infer declarations universes fuel
    (trans_local Γ) (trans f) = Some (trans C)) ->
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans C) = Some (trans (tProd na' sA' sB' A' B'))) ->
  template_reader_complete Σ declarations universes Γ (tApp na sA sB A B f a).
Proof.
  intros [reader_bound reader] [head_bound head].
  exists (subst0 [a] B'). split.
  - exact (template_application_retyping wfΣ hInj old_head argument new_head).
  - exists (S (Nat.max reader_bound head_bound)). intros [|fuel] enough; [lia|].
    apply (@template_infer_trans_application declarations universes fuel
      Γ na sA sB A B f a C na' sA' sB' A' B').
    + apply reader. destruct (Ast.isApp (trans f)); lia.
    + apply head. lia.
Qed.

Theorem template_lambda_reader_complete declarations universes {Γ na sA sB A B body}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (cached : typing Σ (Γ ,, vass na sA A) B (tSort sB))
  (typed_body : typing Σ (Γ ,, vass na sA A) body B) :
  template_reader_complete Σ declarations universes (Γ ,, vass na sA A) body ->
  template_reader_complete Σ declarations universes Γ (tLambda na sA sB A B body).
Proof.
  intros [C [body_typed complete]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) body_typed) as [sC inferred].
  exists (tProd na sA sC A C). split.
  - exact (template_lambda_retyping wfΣ hInj hNorm domain relevance cached typed_body inferred body_typed).
  - now apply template_infer_lambda_eventually.
Qed.

Theorem template_let_reader_complete declarations universes {Γ na sA sB A B a body}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (value : typing Σ Γ a A)
  (cached : typing Σ (Γ ,, vdef na sA a A) B (tSort sB))
  (typed_body : typing Σ (Γ ,, vdef na sA a A) body B) :
  template_reader_complete Σ declarations universes (Γ ,, vdef na sA a A) body ->
  template_reader_complete Σ declarations universes Γ (tLetIn na sA a A body B).
Proof.
  intros [C [body_typed complete]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) body_typed) as [sC inferred].
  exists (subst0 [a] C). split.
  - exact (template_let_retyping wfΣ hInj hNorm domain relevance value cached typed_body inferred body_typed).
  - now apply template_infer_let_eventually.
Qed.

Theorem template_product_reader_complete declarations universes {Γ na sA sB A B}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (codomain : typing Σ (Γ ,, vass na sA A) B (tSort sB)) :
  template_sort_complete Σ declarations universes Γ A ->
  template_sort_complete Σ declarations universes (Γ ,, vass na sA A) B ->
  template_reader_complete Σ declarations universes Γ (tProd na sA sB A B).
Proof.
  intros [readA [typedA completeA]] [readB [typedB completeB]].
  exists (tSort (Sort.sort_of_product readA readB)). split.
  - exact (template_product_retyping wfΣ hInj hNorm domain relevance codomain typedA typedB).
  - now apply template_infer_product_eventually.
Qed.
End StableReaders.
End TemplateConversionInferenceSoundness.

(** * [TemplateConversionEnvironment] *)
Module TemplateConversionEnvironment.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Declaration lookup for the direct Template evaluator. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAnnotatedTypingUnique.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTranslation TemplateConversionInference TemplateConversionInferenceSoundness TemplateMetadataCompleteness.
Import ssreflect ssrbool Lia.
Import DepElim.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_lookup_translated ds raw kn :
  trans_global_decls ds = Some raw ->
  template_lookup raw kn =
    match lookup_global ds kn with
    | Some d => trans_global_decl kn d
    | None => None
    end.
Proof.
  induction ds as [|[name d] ds ih] in raw |- *.
  - cbn. intros same. inversion same. reflexivity.
  - unfold trans_global_decls. cbn [map map_option_out option_map fst snd].
    destruct (trans_global_decl name d) as [rd|] eqn:decl;
      cbn [option_map]; [|discriminate].
    destruct (map_option_out _) as [rest|] eqn:tail; [|discriminate].
    intros same. inversion same; subst raw. cbn [template_lookup lookup_global].
    destruct (ReflectEq.eqb_spec name kn) as [same_name|different].
    + subst name. rw !ReflectEq.eqb_refl. exact (eq_sym decl).
    + assert (other : eqb kn name = false).
      { destruct (ReflectEq.eqb_spec kn name); [congruence|reflexivity]. }
      rw other. exact (ih rest tail).
Qed.


Lemma template_lookup_translated_some ds raw kn d :
  trans_global_decls ds = Some raw -> lookup_global ds kn = Some d ->
  {rd : Ast.Env.global_decl &
    (trans_global_decl kn d = Some rd) * (template_lookup raw kn = Some rd)}.
Proof.
  induction ds as [|[name item] ds ih] in raw, d |- *.
  - cbn [lookup_global]. intros translated impossible. discriminate.
  - unfold trans_global_decls. cbn [map map_option_out option_map fst snd].
    destruct (trans_global_decl name item) as [rd|] eqn:decl;
      cbn [option_map]; [|discriminate].
    destruct (map_option_out _) as [rest|] eqn:tail; [|discriminate].
    intros translated. inversion translated; subst raw.
    cbn [lookup_global template_lookup fst snd].
    destruct (eqb kn name) eqn:same.
    + apply ReflectEq.eqb_eq in same. subst name. rw ReflectEq.eqb_refl. intros selected. inversion selected; subst d.
      exists rd. exact (decl, eq_refl).
    + assert (other : eqb name kn = false).
      { destruct (ReflectEq.eqb_spec name kn); [subst name; now rw ReflectEq.eqb_refl in same|reflexivity]. }
      rw other. exact (ih rest d tail).
Qed.

Lemma template_translated_nth {X Y : Type} (f : X -> option Y) xs ys i x :
  map_option_out (map f xs) = Some ys -> nth_error xs i = Some x ->
  {y : Y & (nth_error ys i = Some y) * (f x = Some y)}.
Proof.
  induction xs as [|a xs ih] in ys, i |- *.
  - destruct i; cbn; intros translated impossible; discriminate.
  - cbn [map map_option_out]. destruct (f a) as [b|] eqn:first; [|discriminate].
    destruct (map_option_out (map f xs)) as [rest|] eqn:tail; [|discriminate].
    intros translated. inversion translated; subst ys.
    destruct i as [|i]; cbn [nth_error].
    + intros selected. inversion selected; subst x. exists b. split; [reflexivity|exact first].
    + exact (ih rest i eq_refl).
Qed.

Lemma template_inductive_translated ds raw ind md id :
  trans_global_decls ds = Some raw ->
  lookup_global ds ind.(inductive_mind) = Some (InductiveDecl md) ->
  nth_error md.(ind_bodies) ind.(inductive_ind) = Some id ->
  {rmd : Ast.Env.mutual_inductive_body & {rid : Ast.Env.one_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) *
    (template_inductive raw ind = Some (rmd, rid))}}.
Proof.
  intros translated declared selected.
  destruct (template_lookup_translated_some _ _ _ _ translated declared) as [rd [body lookup]].
  cbn [trans_global_decl] in body.
  destruct (trans_minductive_body _ md) as [rmd|] eqn:block; [|discriminate].
  inversion body; subst rd.
  unfold trans_minductive_body in block.
  destruct (map_option_out _) as [bodies|] eqn:components; [|discriminate].
  inversion block; subst rmd.
  destruct (template_translated_nth _ _ _ _ _ components selected) as [rid [found one]].
  eexists; exists rid. split; [split; [exact block|exact one]|].
  unfold template_inductive. rw lookup. cbn. rw found. reflexivity.
Qed.

Section Constants.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_declared_constant kn cb :
  declared_constant Σ kn cb ->
  template_lookup declarations kn = Some (Ast.Env.ConstantDecl (trans_constant_body cb)).
Proof.
  intro declared. rw (template_lookup_translated _ _ _ translated).
  pose proof (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as found.
  change (lookup_global Σ.1.(PCUICEnvironment.declarations) kn = Some (ConstantDecl cb)) in found.
  rw found. reflexivity.
Qed.

Lemma template_infer_trans_constant universes n Γ kn inst cb :
  declared_constant Σ kn cb ->
  template_infer declarations universes (S n) (trans_local Γ) (trans (tConst kn inst)) =
    Some (trans (subst_instance inst cb.(cst_type))).
Proof.
  intro declared. rw template_infer_next /template_infer_step /=
    (template_declared_constant _ _ declared).
  cbn. now rw trans_subst_instance.
Qed.

Theorem template_constant_reader_sound universes n {Γ kn inst cb A}
  (typed : typing Σ Γ (tConst kn inst) A) (declared : declared_constant Σ kn cb) :
  (template_infer declarations universes (S n) (trans_local Γ) (trans (tConst kn inst)) =
    Some (trans (subst_instance inst cb.(cst_type)))) *
  typing Σ Γ (tConst kn inst) (subst_instance inst cb.(cst_type)).
Proof.
  split; [now apply template_infer_trans_constant|].
  eapply template_source_head_typing; [exact wfΣ|exact typed|]. now constructor.
Qed.

Theorem template_constant_reader_eventually universes {Γ kn inst A}
  (typed : typing Σ Γ (tConst kn inst) A) :
  eventually (template_reader_success Σ declarations universes Γ (tConst kn inst)).
Proof.
  destruct (typing_head_chain typed) as [C [head chain]]. depelim head.
  exists 1. intros [|n] enough; [lia|].
  match goal with declared : declared_constant _ _ _ |- _ =>
    destruct (template_constant_reader_sound universes n typed declared) as [found result] end.
  exact (template_reader_success_intro wfΣ declarations universes (S n) found result).
Qed.

Theorem template_constant_reader_complete universes {Γ kn inst A}
  (typed : typing Σ Γ (tConst kn inst) A) :
  template_reader_complete Σ declarations universes Γ (tConst kn inst).
Proof.
  destruct (typing_head_chain typed) as [C [head chain]]. depelim head.
  match goal with declared : declared_constant _ _ ?cb |- _ =>
    exists (subst_instance inst cb.(cst_type)); split;
      [exact (template_constant_reader_sound universes 0 typed declared).2|]
  end.
  exists 1. intros [|n] enough; [lia|]. now apply template_infer_trans_constant.
Qed.

Lemma template_whnf_trans_constant universes n Γ kn inst cb body :
  declared_constant Σ kn cb -> cb.(cst_body) = Some body ->
  template_whnf declarations universes (S n) (trans_local Γ) (trans (tConst kn inst)) =
    template_whnf declarations universes n (trans_local Γ) (trans (subst_instance inst body)).
Proof.
  intros declared defined.
  change ((match template_lookup declarations kn with
    | Some (Ast.Env.ConstantDecl raw) => match raw.(Ast.Env.cst_body) with
      | Some b => template_whnf declarations universes n (trans_local Γ) (subst_instance inst b)
      | None => Some (Ast.tConst kn inst) end
    | _ => None end) =
    template_whnf declarations universes n (trans_local Γ) (trans (subst_instance inst body))).
  rw (template_declared_constant _ _ declared).
  unfold trans_constant_body. cbn. rw defined /= trans_subst_instance. reflexivity.
Qed.

Lemma template_whnf_trans_axiom universes n Γ kn inst cb :
  declared_constant Σ kn cb -> cb.(cst_body) = None ->
  template_whnf declarations universes (S n) (trans_local Γ) (trans (tConst kn inst)) =
    Some (trans (tConst kn inst)).
Proof.
  intros declared opaque.
  change ((match template_lookup declarations kn with
    | Some (Ast.Env.ConstantDecl raw) => match raw.(Ast.Env.cst_body) with
      | Some b => template_whnf declarations universes n (trans_local Γ) (subst_instance inst b)
      | None => Some (Ast.tConst kn inst) end
    | _ => None end) = Some (trans (tConst kn inst))).
  rw (template_declared_constant _ _ declared).
  unfold trans_constant_body. cbn. now rw opaque.
Qed.
End Constants.

Lemma template_translated_inductive_type kn count params instance id rid :
  trans_one_ind_body kn count params instance id = Some rid ->
  rid.(Ast.Env.ind_type) = trans id.(ind_type).
Proof.
  unfold trans_one_ind_body. destruct id.(ind_kelim); [|discriminate].
  cbn. intro same. inversion same. reflexivity.
Qed.

Lemma template_translated_inductive_constructors kn count params instance id rid :
  trans_one_ind_body kn count params instance id = Some rid ->
  rid.(Ast.Env.ind_ctors) = map (trans_constructor_body kn count params instance) id.(ind_ctors).
Proof.
  unfold trans_one_ind_body. destruct id.(ind_kelim); [|discriminate].
  cbn. intro same. inversion same. reflexivity.
Qed.

Section Inductives.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_declared_inductive {ind md id} (declared : declared_inductive Σ ind md id) :
  {rmd : Ast.Env.mutual_inductive_body & {rid : Ast.Env.one_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) *
    (template_inductive declarations ind = Some (rmd, rid))}}.
Proof.
  pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as found.
  destruct found as [block selected].
  exact (template_inductive_translated _ _ _ _ _ translated block selected).
Qed.

Lemma template_declared_constructor {ind k md id cd}
  (declared : declared_constructor Σ (ind, k) md id cd) :
  {rmd : Ast.Env.mutual_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (template_constructor declarations ind k = Some (rmd,
      trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd))}.
Proof.
  destruct declared as [inductive constructor].
  destruct (template_declared_inductive inductive) as [rmd [rid [[block body] lookup]]].
  exists rmd. split; [exact block|]. unfold template_constructor. rw lookup.
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map constructor.
  reflexivity.
Qed.

(** The bare head has the full declaration type, rather than the saturated
    node's type. Applying its spine is a separate operation in the reader. *)
Lemma template_infer_bare_inductive universes n Γ ind inst md id :
  declared_inductive Σ ind md id ->
  template_infer declarations universes (S n) (trans_local Γ) (Ast.tInd ind inst) =
    Some (trans (subst_instance inst id.(ind_type))).
Proof.
  intro declared. destruct (template_declared_inductive declared) as [rmd [rid [[block body] lookup]]].
  rw template_infer_next /template_infer_step /= lookup /=.
  rw (template_translated_inductive_type _ _ _ _ _ _ body) trans_subst_instance. reflexivity.
Qed.

Lemma template_infer_inductive_spine universes n Γ ind inst args md id :
  declared_inductive Σ ind md id ->
  template_infer declarations universes (S (S n)) (trans_local Γ) (trans (tInd ind inst args)) =
    template_apply_type (template_whnf declarations universes (S n)) (trans_local Γ)
      (trans (subst_instance inst id.(ind_type))) (map trans args).
Proof.
  intro declared. destruct args as [|a args].
  - cbn [trans map Ast.mkApps template_apply_type].
    exact (template_infer_bare_inductive universes (S n) Γ ind inst md id declared).
  - change (template_infer declarations universes (S (S n)) (trans_local Γ)
      (Ast.mkApps (Ast.tInd ind inst) (map trans (a :: args))) =
      template_apply_type (template_whnf declarations universes (S n)) (trans_local Γ)
        (trans (subst_instance inst id.(ind_type))) (map trans (a :: args))).
    rw (template_infer_append declarations universes (S n) (trans_local Γ)
      (Ast.tInd ind inst) (map trans (a :: args)) ltac:(discriminate)).
    cbn [Ast.isApp]. rw (template_infer_bare_inductive universes n Γ ind inst md id declared).
    reflexivity.
Qed.

Lemma template_infer_bare_constructor universes n Γ ind k inst md id cd :
  declared_constructor Σ (ind, k) md id cd ->
  {rmd : Ast.Env.mutual_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (template_infer declarations universes (S n) (trans_local Γ) (Ast.tConstruct ind k inst) =
      Some (TemplateConversion.template_constructor_type ind inst rmd
        (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
          (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)))}.
Proof.
  intro declared. destruct (template_declared_constructor declared) as [rmd [block lookup]].
  exists rmd. split; [exact block|]. rw template_infer_next /template_infer_step /= lookup.
  reflexivity.
Qed.
Lemma template_infer_constructor_spine universes n Γ ind k inst args md id cd :
  declared_constructor Σ (ind, k) md id cd ->
  {rmd : Ast.Env.mutual_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (template_infer declarations universes (S (S n)) (trans_local Γ)
      (trans (tConstruct ind k inst args)) =
      template_apply_type (template_whnf declarations universes (S n)) (trans_local Γ)
        (TemplateConversion.template_constructor_type ind inst rmd
          (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
            (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)) (map trans args))}.
Proof.
  intro declared. destruct (template_declared_constructor declared) as [rmd [block lookup]].
  exists rmd. split; [exact block|]. destruct args as [|a args].
  - cbn [trans map Ast.mkApps template_apply_type].
    rw template_infer_next /template_infer_step /= lookup. reflexivity.
  - change (template_infer declarations universes (S (S n)) (trans_local Γ)
      (Ast.mkApps (Ast.tConstruct ind k inst) (map trans (a :: args))) =
      template_apply_type (template_whnf declarations universes (S n)) (trans_local Γ)
        (TemplateConversion.template_constructor_type ind inst rmd
          (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
            (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)) (map trans (a :: args))).
    rw (template_infer_append declarations universes (S n) (trans_local Γ)
      (Ast.tConstruct ind k inst) (map trans (a :: args)) ltac:(discriminate)).
    cbn [Ast.isApp]. rw template_infer_next /template_infer_step /= lookup. reflexivity.
Qed.

End Inductives.

(** Connect the declaration-level premises above to the public translation
    of an entire environment. This is a successful computation equation,
    rather than an independent assumption about lookup behavior. *)
Lemma template_trans_global_declarations Σ raw :
  trans_global Σ = Some raw ->
  trans_global_decls Σ.1.(PCUICEnvironment.declarations) =
    Some raw.1.(Ast.Env.declarations).
Proof.
  unfold trans_global, trans_global_env.
  destruct (trans_global_decls _) as [ds|] eqn:translated; [|discriminate].
  cbn. intro same. inversion same. reflexivity.
Qed.
End TemplateConversionEnvironment.

(** * [TemplateConversionBlock] *)
From MetaRocq.PCUIC.Conversion Require PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require TemplateIndCheck TemplateBlockReadback.
Module TemplateConversionBlock.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Restoring the mutual inductive references in translated constructors. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICInduction PCUICAstUtils.
Import PCUICUnivSubstitutionConv.

Import PCUICToTemplate.
Import TemplateSyntaxEquality TemplateConversion TemplateConversionTranslation TemplateConversionContexts TemplateConversionEnvironment TemplateIndCheck TemplateBlockReadback.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Definition template_block_values {X : Type} kn u (bodies : list X) :=
  List.rev (mapi (fun i _ => Ast.tInd (mkInd kn i) u) bodies).

Lemma template_block_values_length {X : Type} kn u (bodies : list X) :
  #|template_block_values kn u bodies| = #|bodies|.
Proof. unfold template_block_values. now rw List.length_rev mapi_length. Qed.

Lemma template_block_values_nth {X : Type} kn u (bodies : list X) i :
  i < #|bodies| ->
  nth_error (template_block_values kn u bodies) i =
    Some (Ast.tInd (mkInd kn (#|bodies| - S i)) u).
Proof.
  intro bound. unfold template_block_values.
  assert (reversed_bound : i < #|List.rev (mapi (fun i _ => Ast.tInd (mkInd kn i) u) bodies)|).
  { now rw List.length_rev mapi_length. }
  rw (nth_error_rev _ i reversed_bound).
  rw rev_involutive List.length_rev mapi_length nth_error_mapi.
  destruct (nth_error bodies (#|bodies| - S i)) as [body|] eqn:selected; [reflexivity|].
  apply nth_error_None in selected. lia.
Qed.

Lemma template_subst_block_rel {X : Type} kn u (bodies : list X) k i :
  Ast.subst (template_block_values kn u bodies) k (Ast.tRel i) =
    name_inductive_block kn #|bodies| k u (Ast.tRel i).
Proof.
  cbn [Ast.subst name_inductive_block].
  destruct (Nat.leb_spec k i) as [lower|upper].
  - rw (proj2 (Nat.ltb_ge i k) lower).
    destruct (Nat.ltb_spec i (k + #|bodies|)) as [inside|outside].
    + rw (template_block_values_nth kn u bodies (i-k) ltac:(lia)). reflexivity.
    + assert (missing : nth_error (template_block_values kn u bodies) (i-k) = None).
      { apply nth_error_None. rw template_block_values_length. lia. }
      rw missing template_block_values_length. reflexivity.
  - rw (proj2 (Nat.ltb_lt i k) upper). reflexivity.
Qed.

Lemma template_subst_block {X : Type} kn u (bodies : list X) t k :
  Ast.subst (template_block_values kn u bodies) k t =
    name_inductive_block kn #|bodies| k u t.
Proof.
  induction t in k |- * using TemplateSyntaxEquality.term_forall_list_rect;
    cbn [Ast.subst name_inductive_block];
    unfold Ast.map_predicate, Ast.map_branch, TemplateBasicAst.map_def;
    cbn; autorewrite with map;
    unfold Ast.tCasePredProp, tCaseBrsType, tFixType in *; cbn in *;
    try (match goal with |- context [Ast.pinvert ?p] =>
      let o := fresh in set (o := Ast.pinvert p) in *; clearbody o; destruct o; cbn in * end);
    solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  apply template_subst_block_rel.
Qed.

Lemma template_name_block_instance kn count k u inst t :
  subst_instance inst (name_inductive_block kn count k u t) =
    name_inductive_block kn count k (subst_instance inst u) (subst_instance inst t).
Proof.
  induction t in k |- * using TemplateSyntaxEquality.term_forall_list_rect;
    cbn [subst_instance Ast.subst_instance_constr name_inductive_block];
    try rw template_subst_instance_mkApps;
    unfold Ast.map_predicate, Ast.map_branch, TemplateBasicAst.map_def;
    cbn; autorewrite with map;
    unfold Ast.tCasePredProp, tCaseBrsType, tFixType in *; cbn in *;
    try (match goal with |- context [Ast.pinvert ?p] =>
      let o := fresh in set (o := Ast.pinvert p) in *; clearbody o; destruct o; cbn in * end);
    solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  destruct (n <? k); [reflexivity|]. destruct (n <? k + count); reflexivity.
Qed.

Lemma template_translated_block_length kn md raw :
  trans_minductive_body kn md = Some raw ->
  #|raw.(Ast.Env.ind_bodies)| = #|md.(ind_bodies)|.
Proof.
  unfold trans_minductive_body.
  destruct (map_option_out _) as [bodies|] eqn:translated; [|discriminate].
  intro same. inversion same. cbn.
  pose proof (map_option_out_length _ _ translated) as lengths.
  rw length_map in lengths. symmetry. exact lengths.
Qed.

Lemma template_subst_context_alt values base ctx :
  template_subst_context values base ctx =
  mapi (fun i d => TemplateBasicAst.map_decl
    (Ast.subst values (base + (Nat.pred #|ctx| - i))) d) ctx.
Proof.
  induction ctx as [|d ctx ih]; [reflexivity|].
  rw mapi_cons. cbn [template_subst_context length Nat.pred Nat.sub].
  f_equal.
  - now rw Nat.add_comm.
  - rw ih. apply mapi_ext. intros i decl. f_equal. f_equal. lia.
Qed.

Lemma template_subst_block_context {X} kn inst (bodies : list X) base ctx :
  template_subst_context (template_block_values kn inst bodies) base ctx =
  name_block_context kn #|bodies| base inst ctx.
Proof.
  rw template_subst_context_alt. unfold name_block_context.
  apply mapi_ext. intros i [na [body|] A];
    unfold TemplateBasicAst.map_decl; cbn; now rw !template_subst_block.
Qed.

Lemma template_name_block_context_instance kn count base u inst ctx :
  TemplateBasicAst.map_context (subst_instance inst) (name_block_context kn count base u ctx) =
  name_block_context kn count base (subst_instance inst u)
    (TemplateBasicAst.map_context (subst_instance inst) ctx).
Proof.
  unfold name_block_context, TemplateBasicAst.map_context.
  rw map_mapi length_map mapi_map. apply mapi_ext.
  intros i [na [body|] A]; unfold TemplateBasicAst.map_decl; cbn;
    now rw !template_name_block_instance.
Qed.

(** Constructor fields contain abstract references to the mutual block.
    Restoring those references commutes with universe instantiation. *)
Theorem template_constructor_fields_restored {cf : checker_flags} {Σ : global_env_ext}
  ind inst md raw cd
  (translated : trans_minductive_body ind.(inductive_mind) md = Some raw)
  (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  template_subst_context (template_inductive_subst ind inst raw) #|md.(ind_params)|
    (TemplateBasicAst.map_context (subst_instance inst)
      (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd).(Ast.Env.cstr_args)) =
  trans_local (subst_instance inst cd.(cstr_args)).
Proof.
  unfold template_inductive_subst.
  fold (template_block_values ind.(inductive_mind) inst raw.(Ast.Env.ind_bodies)).
  rw template_subst_block_context (template_translated_block_length _ _ _ translated).
  pose proof (identity := subst_instance_id_mdecl Σ inst md consistent).
  rw -{1}identity -template_name_block_context_instance.
  destruct (translated_constructor_naming ind.(inductive_mind) #|md.(ind_bodies)|
    #|md.(ind_params)| (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) as [fields rest].
  rw fields.
  now rw trans_local_subst_instance.
Qed.

Theorem template_constructor_type_restored {cf : checker_flags} {Σ : global_env_ext}
  ind inst md raw cd
  (translated : trans_minductive_body ind.(inductive_mind) md = Some raw)
  (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  TemplateConversion.template_constructor_type ind inst raw
    (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) =
    trans (subst_instance inst cd.(cstr_type)).
Proof.
  unfold TemplateConversion.template_constructor_type, template_inductive_subst.
  change (Ast.subst (template_block_values ind.(inductive_mind) inst raw.(Ast.Env.ind_bodies)) 0
    (subst_instance inst (abstract_inductive_block ind.(inductive_mind) #|md.(ind_bodies)| 0
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) (trans cd.(cstr_type)))) =
    trans (subst_instance inst cd.(cstr_type))).
  rw template_subst_block (template_translated_block_length _ _ _ translated).
  pose proof (subst_instance_id_mdecl Σ inst md consistent) as identity.
  rw -{1}identity -template_name_block_instance.
  rw (name_abstract_trans _ _ _ cd.(cstr_type) 0).
  now rw trans_subst_instance.
Qed.

Section ConstructorReader.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Theorem template_infer_constructor_type universes n Γ ind k inst md id cd :
  declared_constructor Σ (ind,k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) inst ->
  template_infer declarations universes (S n) (trans_local Γ) (Ast.tConstruct ind k inst) =
    Some (trans (subst_instance inst cd.(cstr_type))).
Proof.
  intros declared consistent.
  destruct (template_infer_bare_constructor wfΣ translated universes n Γ ind k inst md id cd declared)
    as [raw [block read]].
  rw (template_constructor_type_restored ind inst md raw cd block consistent) in read. exact read.
Qed.

Theorem template_infer_constructor_arguments universes n Γ ind k inst args md id cd :
  declared_constructor Σ (ind,k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) inst ->
  template_infer declarations universes (S (S n)) (trans_local Γ) (trans (tConstruct ind k inst args)) =
    template_apply_type (template_whnf declarations universes (S n)) (trans_local Γ)
      (trans (subst_instance inst cd.(cstr_type))) (map trans args).
Proof.
  intros declared consistent.
  destruct (template_infer_constructor_spine wfΣ translated universes n Γ ind k inst args md id cd declared)
    as [raw [block read]].
  rw (template_constructor_type_restored ind inst md raw cd block consistent) in read. exact read.
Qed.
End ConstructorReader.
End TemplateConversionBlock.

(** * [TemplateConversionHeadReduction] *)
From MetaRocq.PCUIC Require PCUICClosedTyp PCUICAnnotatedProjection PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require PCUICNormalForms PCUICNormalFormEquality PCUICNormalSound.
From Equations Require Equations.
Module TemplateConversionHeadReduction.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Typed source witnesses and uniform budgets for head contractions. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAstUtils PCUICCases PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICClosedTyp PCUICAnnotatedProjection PCUICAnnotatedTypingUnique PCUICGlobalEnv.
Import PCUICComputationalNormalSound PCUICNormalInjectivity PCUICNormalForms PCUICNormalFormEquality PCUICNormalSound PCUICNormalCertificate.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTranslation TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness TemplateConversionEnvironment TemplateMetadataCompleteness.
Import Equations.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** No typing premise is built into a contraction. In particular the two
    annotation caches of a beta redex need not agree. *)
Inductive template_head_contraction {cf : checker_flags} (Σ : global_env_ext) (Γ : context) :
  term -> term -> Type :=
| template_head_local i d body :
    nth_error Γ i = Some d -> d.(decl_body) = Some body ->
    template_head_contraction Σ Γ (tRel i) (lift (S i) 0 body)
| template_head_delta kn inst cb body :
    declared_constant Σ kn cb -> cb.(cst_body) = Some body ->
    template_head_contraction Σ Γ (tConst kn inst) (subst_instance inst body)
| template_head_zeta na sA a A body B :
    template_head_contraction Σ Γ (tLetIn na sA a A body B) (subst0 [a] body)
| template_head_beta na sa sb A B na' sa' sb' A' B' body a :
    template_head_contraction Σ Γ
      (tApp na sa sb A B (tLambda na' sa' sb' A' B' body) a) (subst0 [a] body)
| template_head_cofix_projection p u pars s ds idx args narg fn :
    unfold_cofix ds idx = Some (narg, fn) ->
    template_head_contraction Σ Γ
      (tProj p u pars s (mkApps (tCoFix ds idx) args))
      (tProj p u pars s (mkApps fn args))
| template_head_constructor_projection p u pars s args inst arg :
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    template_head_contraction Σ Γ
      (tProj p u pars s (tConstruct p.(proj_ind) 0 inst args)) arg.

Inductive template_head_contractions {cf : checker_flags} (Σ : global_env_ext) (Γ : context) :
  term -> term -> Type :=
| template_head_done t : template_head_contractions Σ Γ t t
| template_head_next t u v : template_head_contraction Σ Γ t u ->
    template_head_contractions Σ Γ u v -> template_head_contractions Σ Γ t v.

(** Extract the primitive head contractions from a retained reduction.
    Reductions needing argument inspection, congruence or singleton guards
    are left for their corresponding progress proofs. *)
Section ExtractTrace.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Definition template_primitive_step {Γ t u} (step : TypingCertificates.whred1 Σ Γ t u) :
 option (template_head_contraction Σ Γ t u).
Proof.
 unfold TypingCertificates.whred1 in step. depelim step.
 - refine (Some _). constructor.
 - refine (Some _). constructor.
 - refine (Some _). destruct (nth_error Γ i) as [d|] eqn:selected; [|discriminate e].
   cbn in e. injection e as body_equal.
   exact (template_head_local Σ Γ i d body selected body_equal).
 - refine (Some _). econstructor; eassumption.
 - exact None.
 - exact None.
 - refine (Some _). econstructor; eassumption.
 - refine (Some _). econstructor; eassumption.
 - exact None.
 - exact None.
 - exact None.
 - exact None.
 - exact None.
Defined.

(** Erasure flattens application spines. Beta and constructor fixpoint steps
    retain their outer arguments when dispatching on the flattened head. *)
Inductive template_spine_contraction (Γ : context) : term -> term -> Type :=
| template_spine_contraction_intro na sa sb A B body a args :
    template_spine_contraction Γ
      (mkApps (tLambda na sa sb A B body) (a :: args))
      (mkApps (subst0 [a.(aa_arg)] body) args)
| template_spine_contraction_fix ds idx args narg body a Targ :
    unfold_fix ds idx = Some (narg, body) ->
    nth_error args narg = Some a ->
    isConstruct_app a.(aa_arg) = true ->
    typing Σ Γ a.(aa_arg) Targ ->
    is_relevant typing Σ Γ Targ ->
    template_fix_relevance (map template_erased_definition ds) idx = Some Relevant ->
    template_spine_contraction Γ
      (mkApps (tFix ds idx) args) (mkApps body args).

Definition template_spine_contraction_statement (j : TypingCertificates.normalization_judgment) : Type :=
 match j with
 | TypingCertificates.nj_step Γ t u => option (template_spine_contraction Γ t u)
 | _ => unit
 end.
Definition template_spine_contraction_certificate j (cert : TypingCertificates.certified_derivation Σ j) :
 template_spine_contraction_statement j.
Proof.
 induction cert; cbn [template_spine_contraction_statement] in *; try exact tt.
 - exact (Some (template_spine_contraction_intro Γ na' sA' sB' A' B' b
     (mk_app_annot na sA sB A B a) [])).
 - exact None.
 - exact None.
 - exact None.
 - exact None.
 - exact None.
 - exact None.
 - exact None.
 - refine (Some (template_spine_contraction_fix Γ mfix idx args narg fn a Targ e e1 _ t0 i _)).
   + unfold is_constructor in e0. now rw nth_error_map e1 in e0.
   + destruct i as [s [sorted relevant]].
     rw (template_fix_relevance_typed wfΣ hInj t e e1 t0 sorted). now rw relevant.
 - exact None.
 - destruct IHcert as [spine|]; [|exact None].
   destruct spine as [lna lsa lsb LA LB body first args|ds idx args narg body selected Targ unfolded found constructor typed relevant fixrel].
   + refine (Some _).
     change (template_spine_contraction Γ
       (mkApps (mkApps (tLambda lna lsa lsb LA LB body) (first :: args))
         [mk_app_annot na sA sB A B a])
       (mkApps (mkApps (subst0 [first.(aa_arg)] body) args)
         [mk_app_annot na sA sB A B a])).
     rw -!mkApps_app.
     exact (template_spine_contraction_intro Γ lna lsa lsb LA LB body first
       (args ++ [mk_app_annot na sA sB A B a])).
   + refine (Some _).
     change (template_spine_contraction Γ
       (mkApps (mkApps (tFix ds idx) args) [mk_app_annot na sA sB A B a])
       (mkApps (mkApps body args) [mk_app_annot na sA sB A B a])).
     rw -!mkApps_app.
     eapply template_spine_contraction_fix; try eassumption.
     assert (inside : narg < #|args|) by (apply nth_error_Some; rw found; discriminate).
     rw nth_error_app1; assumption.
 - exact None.
 - exact None.
Defined.
End ExtractTrace.

Section HeadSimulation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

(** Projection typing forces agreement of the two universe instances. This
    check is not needed in the raw projection evaluator. *)
Lemma template_projection_instance_agreement {Γ p u pars s args inst T}
  (typed : typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 inst args)) T) :
  normal_form_eqb Σ (normal_instance u) (normal_instance inst) = true.
Proof.
  destruct (annotated_projection_inversion typed)
    as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
  pose proof (constructor := declared_projection_constructor' declared).
  destruct (ComputationalSoundness.typing_principal scrutinee) as [A [head [principal chain]]].
  assert (shape : A = tInd p.(proj_ind) inst (List.firstn (context_assumptions md.(ind_params)) args)).
  { rw (head_type_unique wfΣ head (head_Construct Σ Γ p.(proj_ind) 0 inst args md id cd constructor)).
    rw /cstr_node_type /cstr_node_indices (ComputationalSoundness.record_cstr_indices_nil wfΣ declared) /= app_nil_r.
    reflexivity. }
  rw shape in principal, chain.
  destruct (annotated_typing_boundary principal) as [sleft sorted_left].
  destruct (annotated_typing_boundary scrutinee) as [sright sorted_right].
  pose proof (converted := ComputationalSoundness.chain_comparison_at_sort wfΣ chain sorted_left).
  destruct (property1_ind_injective hInj Γ p.(proj_ind) inst u
    (List.firstn (context_assumptions md.(ind_params)) args) pars sleft sright sleft
    sorted_left sorted_right converted) as [md' [id' [declared' [cu [cu' [instances arguments]]]]]].
  apply normal_form_eqb_sym. apply (normal_instance_eqb_spec Σ). exact instances.
Qed.

Theorem template_head_contraction_sound {Γ t u A}
  (step : template_head_contraction Σ Γ t u) (typed : typing Σ Γ t A) :
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  destruct step.
  - eapply ComputationalSoundness.rel_step_comparison_sound; [exact wfΣ| |exact typed].
    now rw e /= e0.
  - exact (ComputationalSoundness.constant_step_comparison_sound wfΣ d e typed).
  - exact (ComputationalSoundness.let_step_comparison_sound wfΣ typed).
  - exact (ComputationalSoundness.beta_step_comparison_injective wfΣ hInj typed).
  - exact (ComputationalSoundness.cofix_projection_comparison_sound wfΣ typed e).
  - pose proof (instances := template_projection_instance_agreement typed).
    eapply (ComputationalSoundness.proj_step_comparison_injective wfΣ hInj);
      [exact e|exact instances|exact typed|].
    eapply (ComputationalSoundness.projected_field_retyping wfΣ hInj); eassumption.
Qed.

Theorem template_head_contractions_sound {Γ t u}
  (steps : template_head_contractions Σ Γ t u) :
  forall A, typing Σ Γ t A -> cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  induction steps as [t|t u v step steps ih]; intros A typed.
  - now apply cumul_Refl.
  - pose proof (converted := template_head_contraction_sound step typed).
    eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact converted|].
    exact (ih A (cumul_typing wfΣ _ Conv _ _ _ converted).2).
Qed.

Context {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (universes : template_universe_comparison).

Lemma template_whnf_cofix_spine n Γ ds idx args :
  template_whnf declarations universes (S (S n)) (trans_local Γ)
    (trans (mkApps (tCoFix ds idx) args)) = Some (trans (mkApps (tCoFix ds idx) args)).
Proof. rw trans_mkApps. destruct args; reflexivity. Qed.

Lemma template_whnf_projection_next fuel Γ p c :
  template_whnf declarations universes (S fuel) Γ (Ast.tProj p c) =
  match template_whnf declarations universes fuel Γ c with
  | Some c' => let '(head, args) := AstUtils.decompose_app c' in
    match head with
    | Ast.tConstruct ind _ _ =>
      if eqb ind p.(proj_ind) then
        match nth_error args (p.(proj_npars) + p.(proj_arg)) with
        | Some field => template_whnf declarations universes fuel Γ field
        | None => None end else None
    | Ast.tCoFix defs k =>
      match template_unfold true defs k with
      | Some (_, body) => template_whnf declarations universes fuel Γ (Ast.tProj p (Ast.mkApps body args))
      | None => None end
    | _ => Some (Ast.tProj p c') end
  | None => None end.
Proof. reflexivity. Qed.

Lemma template_constructor_projection_compute {Γ p u pars s args inst arg}
  (selected : nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg) n :
  template_whnf declarations universes (S (S (S n))) (trans_local Γ)
    (trans (tProj p u pars s (tConstruct p.(proj_ind) 0 inst args))) =
  template_whnf declarations universes (S (S n)) (trans_local Γ) (trans arg).
Proof.
  change (template_whnf declarations universes (S (S (S n))) (trans_local Γ)
    (Ast.tProj p (trans (tConstruct p.(proj_ind) 0 inst args))) =
    template_whnf declarations universes (S (S n)) (trans_local Γ) (trans arg)).
  rw template_whnf_projection_next.
  assert (exposed : template_whnf declarations universes (S (S n)) (trans_local Γ)
    (trans (tConstruct p.(proj_ind) 0 inst args)) = Some (trans (tConstruct p.(proj_ind) 0 inst args))).
  { destruct args; reflexivity. }
  rw exposed. cbn [trans].
  rw (AstUtils.decompose_app_mkApps (Ast.tConstruct _ _ _) _ eq_refl).
  rw ReflectEq.eqb_refl nth_error_map selected. reflexivity.
Qed.

Lemma template_cofix_projection_compute {Γ p u pars s ds idx args narg fn}
  (unfolded : unfold_cofix ds idx = Some (narg, fn)) n :
  template_whnf declarations universes (S (S (S n))) (trans_local Γ)
    (trans (tProj p u pars s (mkApps (tCoFix ds idx) args))) =
  template_whnf declarations universes (S (S n)) (trans_local Γ)
    (trans (tProj p u pars s (mkApps fn args))).
Proof.
  change (template_whnf declarations universes (S (S (S n))) (trans_local Γ)
    (Ast.tProj p (trans (mkApps (tCoFix ds idx) args))) =
    template_whnf declarations universes (S (S n)) (trans_local Γ)
      (Ast.tProj p (trans (mkApps fn args)))).
  rw template_whnf_projection_next.
  rw template_whnf_cofix_spine trans_mkApps.
  cbn [trans]. rw (AstUtils.decompose_app_mkApps (Ast.tCoFix _ _) _ eq_refl).
  rw trans_unfold_cofix unfolded /= trans_mkApps. reflexivity.
Qed.

(** Scrutinee exposure and reduction of the selected field may use different
    bounds. The maximum suffices for the enclosing projection. *)
Lemma template_projection_constructor_eventually {Γ p u pars s c args inst arg} result
  (selected : nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg) :
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans c) = Some (trans (tConstruct p.(proj_ind) 0 inst args))) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans arg) = Some result) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (tProj p u pars s c)) = Some result).
Proof.
  intros exposed reduced.
  destruct (eventually_pair _ _ exposed reduced) as [bound complete].
  exists (S bound). intros [|fuel] enough; [lia|].
  destruct (complete fuel ltac:(lia)) as [head field].
  change (template_whnf declarations universes (S fuel) (trans_local Γ)
    (Ast.tProj p (trans c)) = Some result).
  rw template_whnf_projection_next head. cbn [trans].
  rw (AstUtils.decompose_app_mkApps (Ast.tConstruct _ _ _) _ eq_refl).
  rw ReflectEq.eqb_refl nth_error_map selected /=. exact field.
Qed.

Lemma template_projection_cofix_eventually {Γ p u pars s c ds idx args narg fn} result
  (unfolded : unfold_cofix ds idx = Some (narg, fn)) :
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans c) = Some (trans (mkApps (tCoFix ds idx) args))) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (tProj p u pars s (mkApps fn args))) = Some result) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (tProj p u pars s c)) = Some result).
Proof.
  intros exposed reduced.
  destruct (eventually_pair _ _ exposed reduced) as [bound complete].
  exists (S bound). intros [|fuel] enough; [lia|].
  destruct (complete fuel ltac:(lia)) as [head continuation].
  change (template_whnf declarations universes (S fuel) (trans_local Γ)
    (Ast.tProj p (trans c)) = Some result).
  rw template_whnf_projection_next head trans_mkApps.
  cbn [trans]. rw (AstUtils.decompose_app_mkApps (Ast.tCoFix _ _) _ eq_refl).
  rw trans_unfold_cofix unfolded /=.
  change (template_whnf declarations universes fuel (trans_local Γ)
    (Ast.tProj p (Ast.mkApps (trans fn) (map (fun a => trans a.(aa_arg)) args))) = Some result).
  now rw -trans_mkApps.
Qed.

(** Exposing a cofixpoint application needs two units of fuel. Every
    contraction then consumes one unit before reducing its result. *)
Lemma template_head_contraction_compute {Γ t u}
  (step : template_head_contraction Σ Γ t u) n :
  template_whnf declarations universes (S (S (S n))) (trans_local Γ) (trans t) =
  template_whnf declarations universes (S (S n)) (trans_local Γ) (trans u).
Proof.
  destruct step.
  - exact (template_whnf_trans_local_definition declarations universes (S (S n)) Γ i d body e e0).
  - exact (template_whnf_trans_constant wfΣ translated universes (S (S n)) Γ kn inst cb body d e).
  - exact (template_whnf_trans_let declarations universes (S (S n)) Γ na sA a A body B).
  - rw trans_subst. reflexivity.
  - exact (template_cofix_projection_compute e n).
  - exact (template_constructor_projection_compute e n).
Qed.

Theorem template_head_contractions_eventually {Γ t u}
  (steps : template_head_contractions Σ Γ t u) raw :
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans u) = Some raw) ->
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans t) = Some raw).
Proof.
  induction steps as [t|t u v step steps ih]; intro complete; [exact complete|].
  destruct (ih complete) as [bound exposed].
  exists (S (Nat.max 2 bound)). intros [|[|[|n]]] enough; try lia.
  rw (template_head_contraction_compute step n). apply exposed. lia.
Qed.

Corollary template_head_contractions_sort {Γ C s}
  (steps : template_head_contractions Σ Γ C (tSort s)) :
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans C) = Some (trans (tSort s))).
Proof.
  apply (template_head_contractions_eventually steps).
  exists 1. intros [|fuel] enough; [lia|reflexivity].
Qed.

Corollary template_head_contractions_product {Γ C na sa sb A B}
  (steps : template_head_contractions Σ Γ C (tProd na sa sb A B)) :
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans C) = Some (trans (tProd na sa sb A B))).
Proof.
  apply (template_head_contractions_eventually steps).
  exists 1. intros [|fuel] enough; [lia|reflexivity].
Qed.

Lemma template_whnf_inductive n Γ ind inst args :
  template_whnf declarations universes (S (S n)) (trans_local Γ) (trans (tInd ind inst args)) =
    Some (trans (tInd ind inst args)).
Proof. destruct args; reflexivity. Qed.

Lemma template_whnf_constructor n Γ ind k inst args :
  template_whnf declarations universes (S (S n)) (trans_local Γ) (trans (tConstruct ind k inst args)) =
    Some (trans (tConstruct ind k inst args)).
Proof. destruct args; reflexivity. Qed.

Corollary template_head_contractions_inductive {Γ C ind inst args}
  (steps : template_head_contractions Σ Γ C (tInd ind inst args)) :
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans C) = Some (trans (tInd ind inst args))).
Proof.
  apply (template_head_contractions_eventually steps).
  exists 2. intros [|[|fuel]] enough; try lia. apply template_whnf_inductive.
Qed.

(** These corollaries discharge the semantic and computational exposure
    premises together, at the fixed type returned by the reader. *)
Theorem template_sort_reader_from_head_contractions {Γ A C s}
  (typed : typing Σ Γ A C)
  (steps : template_head_contractions Σ Γ C (tSort s)) :
  eventually (fun fuel => template_infer declarations universes fuel
    (trans_local Γ) (trans A) = Some (trans C)) ->
  template_sort_complete Σ declarations universes Γ A.
Proof.
  intro complete.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [r sorted].
  exact (template_sort_complete_from_reader wfΣ declarations universes Γ A C s r typed
    (template_head_contractions_sound steps _ sorted) complete (template_head_contractions_sort steps)).
Qed.

Theorem template_application_reader_from_head_contractions
  {Γ na sa sb A B na' sa' sb' A' B' f a C}
  (old_head : typing Σ Γ f (tProd na sa sb A B))
  (argument : typing Σ Γ a A) (inferred : typing Σ Γ f C)
  (steps : template_head_contractions Σ Γ C (tProd na' sa' sb' A' B')) :
  eventually (fun fuel => template_infer declarations universes fuel
    (trans_local Γ) (trans f) = Some (trans C)) ->
  template_reader_complete Σ declarations universes Γ (tApp na sa sb A B f a).
Proof.
  intro complete.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [r sorted].
  pose proof (converted := template_head_contractions_sound steps _ sorted).
  assert (exposed : typing Σ Γ f (tProd na' sa' sb' A' B')).
  { eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted]. }
  exact (template_application_reader_complete wfΣ hInj declarations universes old_head argument exposed
    complete (template_head_contractions_product steps)).
Qed.
End HeadSimulation.
End TemplateConversionHeadReduction.

(** * [TemplateConversionCase] *)
From MetaRocq.PCUIC Require PCUICSigmaCalculus PCUICUnivSubst PCUICEquality PCUICCaseInstantiation PCUICAnnotatedBeta PCUICWeakeningEnvTyp PCUICBranchInstantiation PCUICClosed PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Typing Require PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require PCUICContextSelfInstantiation PCUICConstructorObserver PCUICAlphaCase.
Module TemplateConversionCase.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Instantiating case metadata in the direct Template checker. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCases PCUICCtxInst PCUICContextSubst PCUICSigmaCalculus PCUICUnivSubst PCUICCumulativitySpec PCUICEquality PCUICCaseInstantiation PCUICAnnotatedBeta PCUICWeakeningEnvTyp PCUICAnnotatedCumulTyping PCUICGlobalEnv PCUICAnnotatedTypingUnique PCUICBranchInstantiation PCUICAnnotatedTypingBoundary.
Import PCUICClosed PCUICLiftSubst PCUICAnnotatedSpine.
Import PCUICRenameTyp.
Import PCUICUnivSubstitutionConv PCUICNormalForms PCUICNormalSound PCUICNormalInjectivity PCUICComputationalNormalSound PCUICContextSelfInstantiation PCUICConstructorObserver PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTranslation TemplateConversionContexts TemplateConversionBlock TemplateConversionEnvironment TemplateConversionInference TemplateConversionInferenceSoundness TemplateConversionHeadReduction TemplateMetadataCompleteness TemplateBlockReadback.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_erased_predicate (p : predicate term) : Ast.predicate Ast.term :=
  {| Ast.puinst := p.(puinst); Ast.pparams := map trans p.(pparams);
     Ast.pcontext := map decl_name p.(pcontext); Ast.preturn := trans p.(preturn);
     Ast.pinvert := Some (map trans p.(pindices)) |}.

Definition template_erased_branch (br : branch term) : Ast.branch Ast.term :=
  {| Ast.bcontext := map decl_name br.(bcontext); Ast.bbody := trans br.(bbody) |}.

Lemma template_translated_parameters kn md raw :
  trans_minductive_body kn md = Some raw ->
  raw.(Ast.Env.ind_params) = trans_local md.(ind_params).
Proof.
  unfold trans_minductive_body. destruct (map_option_out _) as [bodies|]; [|discriminate].
  intro found. inversion found. reflexivity.
Qed.

Lemma template_translated_indices kn count npars inst id raw :
  trans_one_ind_body kn count npars inst id = Some raw ->
  raw.(Ast.Env.ind_indices) = trans_local id.(ind_indices).
Proof.
  unfold trans_one_ind_body. destruct (ind_kelim id); [|discriminate].
  intro found. inversion found. reflexivity.
Qed.

Lemma template_translated_relevance kn count npars inst id raw :
  trans_one_ind_body kn count npars inst id = Some raw ->
  raw.(Ast.Env.ind_relevance) = id.(ind_relevance).
Proof.
  unfold trans_one_ind_body. destruct (ind_kelim id); [|discriminate].
  intro computed. inversion computed. reflexivity.
Qed.

Lemma template_translated_elimination kn count npars inst id raw :
  trans_one_ind_body kn count npars inst id = Some raw ->
  id.(ind_kelim) = Some raw.(Ast.Env.ind_kelim).
Proof.
  unfold trans_one_ind_body. destruct (ind_kelim id); [|discriminate].
  intro computed. inversion computed. reflexivity.
Qed.

Section Instantiation.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}.

(** The runtime materializes parameter lets. The kernel instead expands
    those lets before substituting the assumption arguments. The contexts
    are equal, including when either telescope contains definitions. *)
Theorem template_indices_context_trans kn md id rawmd rawid inst params
  (block : trans_minductive_body kn md = Some rawmd)
  (body : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
  (arguments : ctx_inst (typing Σ) Γ params (List.rev (subst_instance inst md.(ind_params)))) :
  template_indices_context inst rawmd rawid (map trans params) =
    Some (trans_local (inst_case_context params inst (expand_lets_ctx md.(ind_params) id.(ind_indices)))).
Proof.
  unfold template_indices_context, template_parameter_values.
  rw (template_translated_parameters _ _ _ block) (template_translated_indices _ _ _ _ _ _ body).
  rw -!trans_local_subst_instance (template_context_values_typed arguments).
  rw -trans_subst_context. f_equal.
  pose proof (sub := ctx_inst_context_subst arguments).
  rw (context_subst_subst_extended_subst _ _ _ sub).
  rw subst_context_map_subst_expand_lets.
  - pose proof (size := ctx_inst_length arguments).
    rw context_assumptions_rev in size. rw List.length_rev. exact (eq_sym size).
  - unfold inst_case_context. now rw subst_instance_expand_lets_ctx.
Qed.

Theorem template_fields_context_trans ind md cd rawmd inst params names
  (block : trans_minductive_body ind.(inductive_mind) md = Some rawmd)
  (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
  (parameters : ctx_inst (typing Σ) Γ params (List.rev (subst_instance inst md.(ind_params))))
  (names_length : #|names| = #|cd.(cstr_args)|) :
  template_fields_context ind inst rawmd
    (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
    (map trans params) names =
  Some (trans_local (map2 set_binder_name names
    (inst_case_context params inst (cstr_branch_context ind md cd)))).
Proof.
  unfold template_fields_context, template_parameter_values.
  rw (template_translated_parameters _ _ _ block) -trans_local_subst_instance
    (template_context_values_typed parameters) trans_local_length.
  rw (template_constructor_fields_restored ind inst md rawmd cd block consistent).
  rw -trans_subst_context.
  pose proof (sub := ctx_inst_context_subst parameters).
  rw (context_subst_subst_extended_subst _ _ _ sub).
  rw subst_context_map_subst_expand_lets.
  - pose proof (size := ctx_inst_length parameters).
    rw context_assumptions_rev in size. rw List.length_rev. exact (eq_sym size).
  - rw -subst_instance_expand_lets_ctx.
    apply template_context_names_trans.
    now rw inst_case_context_length cstr_branch_context_length.
Qed.

Corollary template_fields_context_branch ind md cd rawmd p br
  (block : trans_minductive_body ind.(inductive_mind) md = Some rawmd)
  (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
  (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) md.(ind_params))))
  (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd)) :
  template_fields_context ind p.(puinst) rawmd
    (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
    (map trans p.(pparams)) (map decl_name br.(bcontext)) =
  Some (trans_local (inst_case_branch_context p br)).
Proof.
  rw (template_fields_context_trans _ _ _ _ _ _ _ block consistent parameters).
  - rw length_map (All2_length shape) cstr_branch_context_length. reflexivity.
  - change (Some (trans_local (case_branch_context ind md p (forget_types br.(bcontext)) cd)) =
      Some (trans_local (inst_case_branch_context p br))).
    now rw (case_branch_context_eq shape).
Qed.

End Instantiation.

(** The runtime materializes field lets in its substitution; [iota_red]
    expands them in the body first. Both compute exactly the same raw term. *)
Theorem template_iota_substitution npars p br args
  (arity : #|args| = (npars + context_assumptions br.(bcontext))%nat) :
  {values : list term &
    (template_context_values (trans_local (inst_case_branch_context p br))
      (map trans (skipn npars args)) = Some (map trans values)) *
    (Ast.subst0 (map trans values) (trans br.(bbody)) = trans (iota_red npars p args br))}.
Proof.
  assert (count : context_assumptions (List.rev (inst_case_branch_context p br)) = #|skipn npars args|).
  { rw context_assumptions_rev /inst_case_branch_context inst_case_context_assumptions length_skipn. lia. }
  destruct (make_context_subst_context_assumptions (List.rev (inst_case_branch_context p br))
    (skipn npars args) [] count) as [values computed].
  exists values. split.
  - now rw template_context_values_trans computed.
  - rw -trans_subst. f_equal.
    pose proof (substitution := make_context_subst_spec _ _ _ computed).
    rw List.rev_involutive in substitution.
    exact (context_subst_subst_expand_lets _ _ _ _ _ substitution).
Qed.

Lemma template_make_projections_trans ci c p bctx ctx ctx_args :
  template_make_projections ci (template_erased_predicate p) (trans c)
    (map decl_name bctx) #|ctx| (trans_local ctx_args) =
  map trans (make_projections (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant)
    c p.(pparams) p.(pindices) p.(puinst) p.(pcontext) bctx ctx ctx_args).
Proof.
  induction ctx_args as [|[na [body|] A sd] ctx_args ih]; [reflexivity| |].
  - cbn [template_make_projections make_projections trans_local trans_decl]. exact ih.
  - cbn [template_make_projections make_projections trans_local trans_decl map]. cbn.
    rw ih. cbn [map trans template_erased_predicate].
    rw trans_lift trans_subst trans_expand_lets trans_local_length length_map.
    unfold template_expand_lets. now rw trans_local_length.
Qed.

Lemma template_extended_names names Δ k
 (size : #|names| = #|Δ|) :
 to_extended_list_k (map2 set_binder_name names Δ) k = to_extended_list_k Δ k.
Proof.
 induction names as [|na names ih] in Δ, k, size |- *; destruct Δ as [|d Δ];
   cbn in size; try discriminate; [reflexivity|].
 cbn [map2]. rw !to_extended_list_k_cons.
 destruct d as [old [b|] A s]; cbn [set_binder_name]; rw (ih Δ (S k) ltac:(lia)); reflexivity.
Qed.

Lemma template_named_context_length names Δ (size : #|names| = #|Δ|) :
 #|map2 set_binder_name names Δ| = #|Δ|.
Proof.
 induction names as [|na names ih] in Δ, size |- *; destruct Δ as [|d Δ];
   cbn in size |- *; try discriminate; [reflexivity|].
 f_equal. apply ih. lia.
Qed.

Lemma trans_it_mkLambda_or_LetIn l T s t :
  trans (it_mkLambda_or_LetIn l T s t) = template_abstract (trans_local l) (trans t).
Proof.
  unfold it_mkLambda_or_LetIn. generalize (T, s) as Ts.
  induction l as [|d l ih] in t |- *; intro Ts; [reflexivity|].
  cbn [List.fold_left]. rw ih. unfold trans_local. cbn [map template_abstract].
  f_equal. unfold mkLambda_or_LetIn, trans_decl. cbn.
  destruct (decl_body d); reflexivity.
Qed.

Lemma map_app_spine_tel_args tel s T σ args :
  #|args| = context_assumptions tel ->
  map aa_arg (app_spine_tel tel s T σ args) = args.
Proof.
  induction tel as [|[na [b|] A sd] tel ih] in σ, args |- *; intro hlen.
  - destruct args; [reflexivity|discriminate hlen].
  - cbn in hlen |- *. now apply ih.
  - destruct args as [|a args]; [discriminate hlen|].
    cbn in hlen |- *. f_equal. apply ih. lia.
Qed.

(** An annotated spine that takes all its arguments erases to the plain
    application of the head to them. *)
Lemma trans_mkApps_app_spine f Δ s T args :
  #|args| = context_assumptions Δ ->
  trans (mkApps f (app_spine Δ s T args)) = Ast.mkApps (trans f) (map trans args).
Proof.
  intro hlen. rw trans_mkApps.
  replace (map (fun a => trans a.(aa_arg)) (app_spine Δ s T args))
    with (map trans (map aa_arg (app_spine Δ s T args))) by now rw map_map.
  unfold app_spine. rw map_app_spine_tel_args; [|reflexivity].
  now rw context_assumptions_rev.
Qed.

Lemma template_context_arguments_trans Δ k :
 template_context_arguments (trans_local Δ) k = map trans (to_extended_list_k Δ k).
Proof.
 induction Δ as [|[na [b|] A s] Δ ih] in k |- *;
   rw ?to_extended_list_k_cons;
   cbn [trans_local map trans_decl template_context_arguments];
   rw ?map_app ?ih; reflexivity.
Qed.

(** Constructor indices, as the runtime restores and instantiates them. *)
Section TypedMotives.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_case_parameters {Γ ci p ps md id indices}
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices
    (case_predicate_context ci.(ci_ind) md id p)) :
  ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) md.(ind_params))).
Proof.
  destruct side.
  assert (size : context_assumptions (List.rev (subst_instance p.(puinst) md.(ind_params))) = #|p.(pparams)|).
  { rw context_assumptions_rev context_assumptions_subst_instance.
    rw (onNpars (on_declared_inductive (wfΣ := wfΣ) declared).1).
    exact (eq_sym (proj1 wf_pred)). }
  unfold ind_telescope in ind_inst.
  rw subst_instance_app_ctx /app_context rev_app_distr in ind_inst.
  destruct (ctx_inst_app_inv ind_inst) as [parameters rest]. clear rest.
  rw size firstn_app firstn_all Nat.sub_diag /= app_nil_r in parameters.
  exact parameters.
Qed.
Theorem template_predicate_context_source {Γ ci p ps md id indices rawmd rawid}
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices
   (case_predicate_context ci.(ci_ind) md id p))
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
 template_predicate_context ci rawmd rawid (template_erased_predicate p) =
 Some (trans_local (case_predicate_context ci.(ci_ind) md id p)).
Proof.
 pose proof (parameters := template_case_parameters declared side).
 destruct side.
 unfold template_predicate_context.
 cbn [template_erased_predicate].
 rw (template_indices_context_trans _ _ _ _ _ _ _ block body parameters).
 unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
 rw inst_case_ind_predicate_context.
 assert (count : context_assumptions md.(ind_params) = #|p.(pparams)|).
 { rw (onNpars (on_declared_inductive (wfΣ := wfΣ) declared).1).
   exact (eq_sym (proj1 wf_pred)). }
 rw (case_predicate_head_args count (subst_instance_id_mdecl Σ _ _ cons)).
 change (Ast.pcontext (template_erased_predicate p)) with (map decl_name p.(pcontext)).
 unfold forget_types.
 destruct p.(pcontext) as [|d ctx] eqn:cache.
 - pose proof (size := All2_length conv_pctx). rw ind_predicate_context_length in size. discriminate.
 - cbn [map map2].
   assert (size : #|map decl_name ctx| = #|inst_case_context p.(pparams) p.(puinst) (expand_lets_ctx md.(ind_params) id.(ind_indices))|).
   { rw length_map inst_case_context_length expand_lets_ctx_length.
     pose proof (sizes := All2_length conv_pctx). rw ind_predicate_context_length in sizes. cbn in sizes. lia. }
   rw (template_context_names_trans _ _ size).
   rw template_context_arguments_trans (template_extended_names _ _ _ size).
   rw to_extended_list_k_subst PCUICLiftSubst.map_subst_instance_to_extended_list_k.
   assert (len : #|trans_local (map2 set_binder_name (map decl_name ctx)
       (inst_case_context p.(pparams) p.(puinst) (expand_lets_ctx md.(ind_params) id.(ind_indices))))| =
       #|expand_lets_ctx md.(ind_params) id.(ind_indices)|).
   { rw trans_local_length (template_named_context_length _ _ size) inst_case_context_length. reflexivity. }
   rw len. cbn [trans_local map trans_decl set_binder_name trans].
   change (Ast.puinst (template_erased_predicate p)) with p.(puinst).
   change (Ast.pparams (template_erased_predicate p)) with (map trans p.(pparams)).
   assert (lifted : map (Ast.lift #|expand_lets_ctx md.(ind_params) id.(ind_indices)| 0)
     (map trans p.(pparams)) = map trans
       (map (lift0 #|expand_lets_ctx md.(ind_params) id.(ind_indices)|) p.(pparams))).
   { rw !map_map. apply map_ext. intro a. symmetry. apply trans_lift. }
   rw lifted -map_app. reflexivity.
Qed.

(** The motive applied to the indices and the scrutinee, unreduced, is the
    kernel's annotated case result itself. *)
Theorem template_case_motive_application {Γ ci p c indices ps md id rawmd rawid}
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (scrutinee : typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)))
  (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices
    (case_predicate_context ci.(ci_ind) md id p))
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
  template_motive_application ci rawmd rawid (template_erased_predicate p) (map trans indices) (trans c) =
  Some (trans (case_type (case_predicate_context ci.(ci_ind) md id p) p indices c)).
Proof.
  unfold template_motive_application, template_motive.
  rw (template_predicate_context_source declared side block body) /=.
  unfold case_type, case_motive.
  rw trans_mkApps_app_spine.
  - pose proof (walk := case_predicate_ctx_inst (wfΣ := wfΣ) (typing_wf_local scrutinee)
      declared side scrutinee).
    pose proof (bound := ctx_inst_length walk). now rw context_assumptions_rev in bound.
  - now rw map_app trans_it_mkLambda_or_LetIn.
Qed.

Theorem template_case_motive_sound {Γ ci p c indices ps md id rawmd rawid}
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (returned : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort ps))
  (scrutinee : typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)))
  (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices
    (case_predicate_context ci.(ci_ind) md id p))
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
  {C : term &
    (template_motive_application ci rawmd rawid (template_erased_predicate p) (map trans indices) (trans c) = Some (trans C)) *
    cumulSpec0 typing Σ Γ Conv (case_type (case_predicate_context ci.(ci_ind) md id p) p indices c) C (tSort ps)}.
Proof.
  exists (case_type (case_predicate_context ci.(ci_ind) md id p) p indices c). split.
  - exact (template_case_motive_application declared scrutinee side block body).
  - apply cumul_Refl. exact (case_type_sorting (wfΣ := wfΣ) declared returned side scrutinee).
Qed.
End TypedMotives.

Section CaseReaders.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (universes : template_universe_comparison).

(** The reader instantiates the motive at the indices the match stores, so a
    typed match is read in one step with no recursive premise. *)
Theorem template_case_reader_complete {Γ ci p c brs T}
  (typed : typing Σ Γ (tCase ci p c brs) T) :
  template_reader_complete Σ declarations universes Γ (tCase ci p c brs).
Proof.
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
  destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup]]].
  destruct (template_case_motive_sound wfΣ declared returned scrutinee side block body)
    as [R [computed converted]].
  pose proof (sorted := case_type_sorting (wfΣ := wfΣ) declared returned side scrutinee).
  exists R. split.
  - eapply type_Cumul.
    + exact (type_Case Σ Γ ci p c brs p.(pindices) ps md id declared returned scrutinee side branches sorted).
    + exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
    + exact converted.
  - exists 1. intros [|fuel] enough; [lia|].
    rw template_infer_next /template_infer_step /=.
    try change (Ast.pinvert (template_erased_predicate p)) with (Some (map trans p.(pindices))).
    rw lookup. exact computed.
Qed.
End CaseReaders.

Lemma template_constraint_instance_eqb constraints inst inst' :
  (template_constraint_universes constraints).(template_instance_compare) inst inst' =
  Some (normal_form_eqb constraints (normal_instance inst) (normal_instance inst')).
Proof.
  change (Some (forallb2 (normal_universe_eqb constraints) inst inst') =
    Some (normal_form_eqb constraints (normal_instance inst) (normal_instance inst'))).
  f_equal. induction inst as [|u us ih] in inst' |- *; destruct inst' as [|v vs]; cbn; try reflexivity.
  now rw ih.
Qed.

(** Well-typed iota redexes always pass the constraint-aware instance test. *)
Lemma template_iota_instance_agreement {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ) {Γ ci p brs k inst args T}
  (typed : typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) T) :
  (template_constraint_universes Σ).(template_instance_compare) inst p.(puinst) = Some true.
Proof.
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
  destruct (inversion_tConstruct_decl scrutinee) as [md' [id' [cd [constructor consistent]]]].
  destruct (ComputationalSoundness.typing_principal scrutinee) as [A [head [principal chain]]].
  pose proof (shape := head_type_unique wfΣ head
    (head_Construct Σ Γ ci.(ci_ind) k inst args md' id' cd constructor)).
  rw shape /cstr_node_type in principal, chain.
  destruct (annotated_typing_boundary principal) as [sleft sorted_left].
  destruct (annotated_typing_boundary scrutinee) as [sright sorted_right].
  pose proof (converted := ComputationalSoundness.chain_comparison_at_sort wfΣ chain sorted_left).
  destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ sorted_left sorted_right converted)
    as [md0 [id0 [declared0 [cu [cu' [instances arguments]]]]]].
  change (Some (forallb2 (normal_universe_eqb Σ) inst p.(puinst)) = Some true). f_equal.
  clear -instances. induction instances; cbn; [reflexivity|].
  apply andb_true_iff. split; [now apply normal_universe_eqb_spec|exact IHinstances].
Qed.

Corollary template_iota_reduction_sound {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ) {Γ ci p brs k inst args T md id br}
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant)
  (branch : nth_error brs k = Some br)
  (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
  (typed : typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) T) :
  cumulSpec0 typing Σ Γ Conv (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs)
    (iota_red ci.(ci_npar) p args br) T.
Proof.
  pose proof (instances := template_iota_instance_agreement wfΣ hInj typed).
  rw template_constraint_instance_eqb in instances. injection instances as instances.
  exact (ComputationalSoundness.iota_step_comparison_injective wfΣ hInj
    declared relevant branch arity instances typed).
Qed.

Section IotaSimulation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (universes : template_universe_comparison).

Theorem template_case_step_iota reduce sort_of compare
  {Γ ci p c brs md id cd br k inst args}
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant)
  (constructor : nth_error id.(ind_ctors) k = Some cd)
  (branch : nth_error brs k = Some br)
  (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
  (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
  (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) md.(ind_params))))
  (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
  (instances : universes.(template_instance_compare) inst p.(puinst) = Some true)
  (exposed : reduce (trans_local Γ) (trans c) = Some (trans (tConstruct ci.(ci_ind) k inst args))) :
  template_case_step declarations universes reduce sort_of compare (trans_local Γ)
    ci (template_erased_predicate p) (trans c) (map template_erased_branch brs) =
  reduce (trans_local Γ) (trans (iota_red ci.(ci_npar) p args br)).
Proof.
  destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup]]].
  unfold template_case_step. rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) relevant.
  rw exposed. cbn [trans].
  rw (AstUtils.decompose_app_mkApps (Ast.tConstruct _ _ _) _ eq_refl).
  cbn [template_erased_predicate]. rw ReflectEq.eqb_refl instances nth_error_map branch /=.
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map constructor /=.
  change (match template_fields_context ci.(ci_ind) p.(puinst) rawmd
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
    (map trans p.(pparams)) (map decl_name br.(bcontext)) with
  | Some fields => match template_context_values fields (skipn ci.(ci_npar) (map trans args)) with
    | Some values => reduce (trans_local Γ) (Ast.subst0 values (trans br.(bbody)))
    | None => None end
  | None => None end = reduce (trans_local Γ) (trans (iota_red ci.(ci_npar) p args br))).
  rw (template_fields_context_branch _ _ _ _ _ _ block consistent parameters shape) -map_skipn.
  destruct (template_iota_substitution ci.(ci_npar) p br args arity) as [values [computed reduct]].
  now rw computed /= reduct.
Qed.

Corollary template_iota_eventually
  {Γ ci p c brs md id cd br k inst args} result
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant)
  (constructor : nth_error id.(ind_ctors) k = Some cd)
  (branch : nth_error brs k = Some br)
  (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
  (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
  (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) md.(ind_params))))
  (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
  (instances : universes.(template_instance_compare) inst p.(puinst) = Some true) :
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans c) = Some (trans (tConstruct ci.(ci_ind) k inst args))) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (iota_red ci.(ci_npar) p args br)) = Some result) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (tCase ci p c brs)) = Some result).
Proof.
  intros exposed reduced.
  destruct (eventually_pair _ _ exposed reduced) as [bound complete].
  exists (S bound). intros [|fuel] enough; [lia|].
  destruct (complete fuel ltac:(lia)) as [head continuation].
  change (template_whnf declarations universes (S fuel) (trans_local Γ)
    (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)) = Some result).
  rw template_whnf_case_next.
  rw (template_case_step_iota _ _ _ declared relevant constructor branch shape consistent parameters arity instances head).
  exact continuation.
Qed.
End IotaSimulation.

(** The case typing supplies the parameter substitution, constructor lookup
    and branch cache used above. Only normalization of the reduct remains. *)
Theorem template_typed_iota_with_instances_eventually {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ) {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (universes : template_universe_comparison)
  {Γ ci p brs md id br k inst args T} result
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant)
  (branch : nth_error brs k = Some br)
  (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
  (typed : typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) T)
  (instances : universes.(template_instance_compare) inst p.(puinst) = Some true) :
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (iota_red ci.(ci_npar) p args br)) = Some result) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs)) = Some result).
Proof.
  intro reduced.
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md0 [id0 [actual [returned [scrutinee [side branches]]]]]]].
  assert (same : md0 = md /\ id0 = id).
  { pose proof actual as left. pose proof declared as right.
    unshelve eapply declared_inductive_to_gen in left; tea.
    unshelve eapply declared_inductive_to_gen in right; tea.
    exact (declared_inductive_inj right left). }
  destruct same as [-> ->].
  destruct (inversion_tConstruct_decl scrutinee) as [md0 [id0 [cd [constructor consistent0]]]].
  assert (same : md0 = md /\ id0 = id).
  { pose proof (proj1 constructor) as left. pose proof declared as right.
    unshelve eapply declared_inductive_to_gen in left; tea.
    unshelve eapply declared_inductive_to_gen in right; tea.
    exact (declared_inductive_inj right left). }
  destruct same as [-> ->].
  pose proof (parameters := template_case_parameters wfΣ declared side).
  assert (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst)).
  { destruct side. assumption. }
  destruct branches as [size branches].
  pose proof (shape := (All2i_nth_error branches (proj2 constructor) branch).1).
  refine (template_iota_eventually wfΣ translated universes result declared relevant
    (proj2 constructor) branch shape consistent parameters arity instances _ reduced).
  exists 2. intros [|[|fuel]] enough; try lia. apply template_whnf_constructor.
Qed.

Theorem template_typed_iota_eventually {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ) {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  {Γ ci p brs md id br k inst args T} result
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant)
  (branch : nth_error brs k = Some br)
  (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
  (typed : typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) T) :
  eventually (fun fuel => template_whnf declarations (template_constraint_universes Σ) fuel (trans_local Γ)
    (trans (iota_red ci.(ci_npar) p args br)) = Some result) ->
  eventually (fun fuel => template_whnf declarations (template_constraint_universes Σ) fuel (trans_local Γ)
    (trans (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs)) = Some result).
Proof.
  exact (template_typed_iota_with_instances_eventually wfΣ hInj translated
    (template_constraint_universes Σ) result declared relevant branch arity typed
    (template_iota_instance_agreement wfΣ hInj typed)).
Qed.

(** The declared type of a branch, as the runtime computes it: the
    motive at the constructor's own indices and at the constructor applied
    to the branch's fields. *)
Lemma template_constructor_indices_trans {cf : checker_flags} {Σ : global_env_ext} {Γ}
  ind inst md raw cd params
  (translated : trans_minductive_body ind.(inductive_mind) md = Some raw)
  (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
  (parameters : ctx_inst (typing Σ) Γ params (List.rev (subst_instance inst md.(ind_params)))) :
  let rawcd := trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd in
  let n := #|cd.(cstr_args)| in
  map (fun t => Ast.subst (map trans (ctx_inst_sub parameters)) n
    (Ast.subst (template_inductive_subst ind inst raw) (#|raw.(Ast.Env.ind_params)| + n)
      (subst_instance inst t))) rawcd.(Ast.Env.cstr_indices) =
  map trans (map (subst (List.rev params) n)
    (map (expand_lets_k (subst_instance inst md.(ind_params)) n)
      (map (subst_instance inst) cd.(cstr_indices)))).
Proof.
  intros rawcd n.
  rw (template_translated_parameters _ _ _ translated) trans_local_length.
  pose proof (sub := ctx_inst_context_subst parameters).
  pose proof (extended := context_subst_subst_extended_subst _ _ _ sub).
  assert (size : context_assumptions (subst_instance inst md.(ind_params)) = #|List.rev params|).
  { pose proof (ctx_inst_length parameters) as l.
    rw context_assumptions_rev in l. rw List.length_rev. exact (eq_sym l). }
  unfold rawcd, trans_constructor_body. cbn [Ast.Env.cstr_indices].
  rw !map_map. apply map_ext. intro t.
  assert (restored : forall k,
    Ast.subst (template_inductive_subst ind inst raw) k
      (subst_instance inst (abstract_inductive_block ind.(inductive_mind) #|md.(ind_bodies)| k
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) (trans t))) =
    subst_instance inst (trans t)).
  { intro k. unfold template_inductive_subst.
    fold (template_block_values ind.(inductive_mind) inst raw.(Ast.Env.ind_bodies)).
    rw template_subst_block (template_translated_block_length _ _ _ translated).
    pose proof (identity := subst_instance_id_mdecl Σ inst md consistent).
    rw -{1}identity -template_name_block_instance.
    now rw (name_abstract_trans _ _ _ t). }
  rw restored.
  rw -trans_subst_instance -trans_subst.
  f_equal. rw extended.
  exact (map_subst_expand_lets_k _ _ _ _ size).
Qed.

Section BranchTypeTrans.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}.

(** A branch's type as the source rule states it: the motive [ptm] applied to
    the constructor's indices and to the constructor. *)
Theorem template_branch_application_trans ci md cd rawmd rawid p br k ptm
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
  (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
  (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) md.(ind_params))))
  (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
  (motive : template_motive ci rawmd rawid (template_erased_predicate p) = Some (trans ptm)) :
  let n := #|cd.(cstr_args)| in
  let capp := tConstruct ci.(ci_ind) k p.(puinst)
    (map (lift0 n) p.(pparams) ++ to_extended_list cd.(cstr_args)) in
  let indices := map (subst (List.rev p.(pparams)) n)
    (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params)) n)
      (map (subst_instance p.(puinst)) cd.(cstr_indices))) in
  template_branch_application ci rawmd rawid (template_erased_predicate p)
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
    k (map decl_name br.(bcontext)) =
  Some (trans_local (inst_case_branch_context p br),
    Ast.mkApps (Ast.lift n 0 (trans ptm)) (map trans (indices ++ [capp]))).
Proof.
  intros n capp indices.
  unfold template_branch_application.
  rw (template_fields_context_branch _ _ _ _ _ _ block consistent parameters shape).
  assert (count : #|trans_local (inst_case_branch_context p br)| = n).
  { rw trans_local_length inst_case_branch_context_length (All2_length shape) cstr_branch_context_length.
    reflexivity. }
  cbn zeta. rw count.
  assert (values : template_parameter_values rawmd p.(puinst) (map trans p.(pparams)) =
    Some (map trans (ctx_inst_sub parameters))).
  { unfold template_parameter_values.
    rw (template_translated_parameters _ _ _ block) -trans_local_subst_instance.
    exact (template_context_values_typed parameters). }
  rw values. cbn.
  pose proof (restored := template_constructor_indices_trans (Σ := Σ) ci.(ci_ind) p.(puinst) md rawmd cd
    p.(pparams) block consistent parameters).
  cbn zeta in restored. rw restored.
  assert (arguments : template_context_arguments (trans_local (inst_case_branch_context p br)) 0 =
    map trans (to_extended_list cd.(cstr_args))).
  { rw template_context_arguments_trans. f_equal.
    unfold inst_case_branch_context, inst_case_context.
    rw to_extended_list_k_subst map_subst_instance_to_extended_list_k.
    rw (eq_context_upto_names_to_extended_list_k 0 shape).
    exact (observer_expand_lets_context_variables _ _). }
  rw arguments motive /=.
  assert (params_lifted : map (Ast.lift n 0) (map trans p.(pparams)) = map trans (map (lift0 n) p.(pparams))).
  { rw !map_map. apply map_ext. intro t. now rw trans_lift. }
  cbn [template_erased_predicate Ast.pparams].
  rw params_lifted. do 3 f_equal.
  rw map_app. f_equal. unfold capp. cbn [map trans]. now rw map_app.
Qed.
End BranchTypeTrans.
End TemplateConversionCase.

(** * [TemplateConversionComparison] *)
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require PCUICConversionCongruence.
Module TemplateConversionComparison.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Declarative specifications for recursive Template comparison steps. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICAlphaAdmissible PCUICConversionBoundary PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComparisonInduction PCUICNormalComplete.
Import PCUICContextConversionTyp.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTranslation TemplateConversionContexts TemplateConversionCorrectness TemplateSyntaxEquality TemplateMetadataCompleteness TemplateAnnotationCompleteness PCUICConversionCongruence PCUICSafeConversionComplete.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** One specification covers acceptance and rejection. No claim is made
    about a call returning [None]. *)
Definition template_verdict {cf : checker_flags} (Σ : global_env_ext)
  Γ A t u (answer : bool) : Prop :=
  answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

(** The second recursive call becomes justified only after the first has
    accepted. In dependent comparisons this acceptance transports its typing. *)
Lemma template_and_spec (P Q : Prop) first next
  (first_correct : forall b, first = Some b -> (b = true <-> P))
  (next_correct : P -> forall b, next tt = Some b -> (b = true <-> Q)) :
  forall answer, template_and first next = Some answer -> (answer = true <-> P /\ Q).
Proof.
  destruct first as [[|]|] eqn:computed; cbn [template_and].
  - pose proof (present := (proj1 (first_correct true eq_refl)) eq_refl).
    intros answer success. destruct (next_correct present answer success) as [forward backward].
    split; [intro accepted; exact (conj present (forward accepted))|].
    intros [_ accepted]. exact (backward accepted).
  - intros answer success. injection success as <-.
    split; [discriminate|]. intros [present _].
    exact ((proj2 (first_correct false eq_refl)) present).
  - intros answer impossible. discriminate.
Qed.

Lemma template_compare_list_map {X Y} (erase : X -> Y) compare xs ys :
  template_compare_list compare (map erase xs) (map erase ys) =
  template_compare_list (fun x y => compare (erase x) (erase y)) xs ys.
Proof.
  revert ys. induction xs as [|x xs ih]; intros [|y ys]; try reflexivity.
  cbn [map template_compare_list]. now rw ih.
Qed.

(** Specifications are needed only for entries at the same position. This
    retains the correspondence established by the preceding type pass. *)
Lemma template_compare_list_spec {X} (R : X -> X -> Type) compare xs ys
  (correct : forall k x y, nth_error xs k = Some x -> nth_error ys k = Some y ->
    forall b, compare x y = Some b -> (b = true <-> ∥ R x y ∥)) :
  forall answer, template_compare_list compare xs ys = Some answer ->
    (answer = true <-> ∥ All2 R xs ys ∥).
Proof.
  revert ys correct. induction xs as [|x xs ih]; intros [|y ys] correct answer;
    cbn [template_compare_list].
  - intro computed. injection computed as <-. split; [intros; apply sq; constructor|intros; reflexivity].
  - intro computed. injection computed as <-. split; [discriminate|]. intros [related]. inversion related.
  - intro computed. injection computed as <-. split; [discriminate|]. intros [related]. inversion related.
  - intro computed.
    pose proof (components := template_and_spec (∥ R x y ∥) (∥ All2 R xs ys ∥)
      _ _ (correct 0 x y eq_refl eq_refl)
      (fun _ => ih ys (fun k a b => correct (S k) a b)) answer computed).
    split.
    + intro accepted. destruct ((proj1 components) accepted) as [[head] [tail]].
      apply sq. now constructor.
    + intros [related]. inversion related; subst.
      apply (proj2 components). split; now apply sq.
Qed.

Lemma template_compare_list_accepts {X} (check : X -> X -> bool) compare xs ys
  (accepted : forall x y, check x y = true -> compare x y = Some true) :
  forallb2 check xs ys = true -> template_compare_list compare xs ys = Some true.
Proof.
  revert ys. induction xs as [|x xs ih]; intros [|y ys]; cbn [forallb2 template_compare_list];
    try discriminate; [reflexivity|].
  intro checked. apply andb_true_iff in checked as [head tail].
  rw (accepted x y head) /template_and. now apply ih.
Qed.

Definition template_definition_syntax fuel (d e : TemplateBasicAst.def Ast.term) :=
  TemplateSyntacticComparison.template_syntax_equal fuel d.(TemplateBasicAst.dtype) e.(TemplateBasicAst.dtype) &&
  TemplateSyntacticComparison.template_syntax_equal fuel d.(TemplateBasicAst.dbody) e.(TemplateBasicAst.dbody) &&
  eqb d.(TemplateBasicAst.rarg) e.(TemplateBasicAst.rarg) &&
  eqb d.(TemplateBasicAst.dname).(binder_relevance) e.(TemplateBasicAst.dname).(binder_relevance).

Lemma template_definition_syntax_refl fuel ds :
  forallb2 (template_definition_syntax fuel) ds ds = true.
Proof.
  induction ds as [|d ds ih]; [reflexivity|].
  cbn [forallb2 template_definition_syntax].
  rw ih. unfold template_definition_syntax.
  now rw !template_syntax_equal_refl !ReflectEq.eqb_refl.
Qed.

Lemma template_compare_block_syntactic fuel later Γ ds es :
  forallb2 (template_definition_syntax fuel) ds es = true ->
  template_compare_recursive_block (template_compare_with fuel later) Γ ds es = Some true.
Proof.
  intro checked. unfold template_compare_recursive_block, template_compare_block, template_compare_types.
  assert (types : template_compare_list (fun d e =>
    if Nat.eqb d.(TemplateBasicAst.rarg) e.(TemplateBasicAst.rarg) &&
      eqb d.(TemplateBasicAst.dname).(binder_relevance) e.(TemplateBasicAst.dname).(binder_relevance)
    then template_compare_with fuel later Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
      d.(TemplateBasicAst.dtype) e.(TemplateBasicAst.dtype) else Some false) ds es = Some true).
  { refine (template_compare_list_accepts (template_definition_syntax fuel) _ ds es _ checked).
    intros d e accepted. unfold template_definition_syntax in accepted.
    repeat rw andb_true_iff in accepted. destruct accepted as [[[type_agrees body_agrees] rarg] annots].
    apply ReflectEq.eqb_eq in rarg. rw rarg Nat.eqb_refl annots /=.
    unfold template_compare_with. now rw type_agrees. }
  rw types /template_and.
  refine (template_compare_list_accepts (template_definition_syntax fuel) _ ds es _ checked).
  intros d e accepted. unfold template_definition_syntax in accepted.
  repeat rw andb_true_iff in accepted. destruct accepted as [[[type_agrees body_agrees] rarg] annots].
  unfold template_compare_with. now rw body_agrees.
Qed.

Lemma template_recursive_syntax_components fuel is_cofix ds es k l :
  TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (if is_cofix then Ast.tCoFix ds k else Ast.tFix ds k)
    (if is_cofix then Ast.tCoFix es l else Ast.tFix es l) = true ->
  k = l /\ forallb2 (template_definition_syntax fuel) ds es = true.
Proof.
  assert (step : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (if is_cofix then Ast.tCoFix ds k else Ast.tFix ds k)
    (if is_cofix then Ast.tCoFix es l else Ast.tFix es l) =
    if eqb_template_term (if is_cofix then Ast.tCoFix ds k else Ast.tFix ds k)
      (if is_cofix then Ast.tCoFix es l else Ast.tFix es l) then true else
      eqb k l && forallb2 (template_definition_syntax fuel) ds es).
  { destruct is_cofix; reflexivity. }
  rw step. destruct (eqb_template_term _ _) eqn:identical.
  - destruct is_cofix; apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical; injection identical as <- <-;
      intros; split; [reflexivity|apply template_definition_syntax_refl|reflexivity|apply template_definition_syntax_refl].
  - intro checked. apply andb_true_iff in checked as [indices fields].
    apply ReflectEq.eqb_eq in indices. exact (conj indices fields).
Qed.

Lemma template_trans_eta na sa sb A B t :
  trans (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0)) =
  Ast.mkApps (Ast.lift 1 0 (trans t)) [Ast.tRel 0].
Proof. cbn [trans]. now rw trans_lift. Qed.

Section Semantics.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_verdict_retype {Γ A B t u answer}
  (atA : typing Σ Γ t A) (atB : typing Σ Γ t B) :
  template_verdict Σ Γ A t u answer <-> template_verdict Σ Γ B t u answer.
Proof.
  unfold template_verdict. split; intros [accept reject]; split.
  - intros yes. destruct (accept yes) as [converted].
    exact (sq (conversion_retype wfΣ converted atB)).
  - intros [converted]. apply reject. exact (sq (conversion_retype wfΣ converted atA)).
  - intros yes. destruct (accept yes) as [converted].
    exact (sq (conversion_retype wfΣ converted atA)).
  - intros [converted]. apply reject. exact (sq (conversion_retype wfΣ converted atB)).
Qed.

Lemma template_verdict_eta {Γ na sa sb A B t u s answer}
  (sorted : ∥ typing Σ Γ (tProd na sa sb A B) (tSort s) ∥)
  (left : ∥ typing Σ Γ t (tProd na sa sb A B) ∥)
  (right : ∥ typing Σ Γ u (tProd na sa sb A B) ∥) :
  template_verdict Σ (Γ ,, vass na sa A) B
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) answer <->
  template_verdict Σ Γ (tProd na sa sb A B) t u answer.
Proof.
  unfold template_verdict. split; intros [accept reject]; split.
  - intros yes. exact (eta_fun_conversion (sq wfΣ) sorted left right (accept yes)).
  - intros converted. apply reject.
    exact (eta_fun_conversion_inverse (sq wfΣ) sorted left right converted).
  - intros yes. exact (eta_fun_conversion_inverse (sq wfΣ) sorted left right (accept yes)).
  - intros converted. apply reject.
    exact (eta_fun_conversion (sq wfΣ) sorted left right converted).
Qed.

(** The parent may be compared at a type different from the exposed product.
    Typing of the left term at both types suffices for retargeting; no equality
    of its original annotation caches is required. *)
Theorem template_compare_step_eta_correct declarations universes head compare neutral
  {Γ T t u na sa sb A B s answer}
  (atT : typing Σ Γ t T)
  (sorted : ∥ typing Σ Γ (tProd na sa sb A B) (tSort s) ∥)
  (left : ∥ typing Σ Γ t (tProd na sa sb A B) ∥)
  (right : ∥ typing Σ Γ u (tProd na sa sb A B) ∥)
  (exposed : head (trans_local Γ) (trans T) = Some (trans (tProd na sa sb A B)))
  parent_sort
  (recursive : forall b,
    compare (trans_local (Γ ,, vass na sa A)) (trans B) parent_sort
      (trans (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0)))
      (trans (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0))) = Some b ->
    template_verdict Σ (Γ ,, vass na sa A) B
      (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
      (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) b) :
  template_compare_step declarations universes head compare neutral
    (trans_local Γ) (trans T) parent_sort (trans t) (trans u) = Some answer ->
  template_verdict Σ Γ T t u answer.
Proof.
  unfold template_compare_step. rw exposed.
  change (compare (trans_local (Γ ,, vass na sa A)) (trans B) parent_sort
    (Ast.mkApps (Ast.lift 1 0 (trans t)) [Ast.tRel 0])
    (Ast.mkApps (Ast.lift 1 0 (trans u)) [Ast.tRel 0]) = Some answer ->
    template_verdict Σ Γ T t u answer).
  intro computed.
  assert (body : template_verdict Σ (Γ ,, vass na sa A) B
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) answer).
  { apply recursive. now rw !template_trans_eta. }
  pose proof (parent := (proj1 (template_verdict_eta sorted left right)) body).
  destruct left as [left].
  exact ((proj2 (template_verdict_retype atT left)) parent).
Qed.
(** This operation admits independently typed inputs. Conversion of their
    inferred types establishes the common typing needed by term comparison,
    including when that comparison uses proof irrelevance. *)
Theorem template_compare_typed_correct fuel infer sort_of compare
  {Γ t u T A B s answer}
  (atT : typing Σ Γ t T)
  (left_type : typing Σ Γ t A) (right_type : typing Σ Γ u B)
  (sorted : typing Σ Γ A (tSort s))
  (inferred_left : infer (trans_local Γ) (trans t) = Some (trans A))
  (inferred_right : infer (trans_local Γ) (trans u) = Some (trans B))
  (read_sort : sort_of (trans_local Γ) (trans A) = Some s)
  (shortcut : TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u) = true ->
    ∥ cumulSpec0 typing Σ Γ Conv t u T ∥)
  (types : forall b,
    compare (trans_local Γ) (Ast.tSort s) (Sort.super s) (trans A) (trans B) = Some b ->
    template_verdict Σ Γ (tSort s) A B b)
  (terms : typing Σ Γ u A -> forall b,
    compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some b ->
    template_verdict Σ Γ A t u b) :
  template_compare_typed fuel infer sort_of compare (trans_local Γ) (trans t) (trans u) = Some answer ->
  template_verdict Σ Γ T t u answer.
Proof.
  unfold template_compare_typed.
  destruct (TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u)) eqn:syntactic.
  - intro computed. injection computed as <-. split; [intro; exact (shortcut eq_refl)|intros; reflexivity].
  - rw inferred_left read_sort inferred_right. intro computed.
    assert (next_correct : ∥ cumulSpec0 typing Σ Γ Conv A B (tSort s) ∥ -> forall b,
      compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some b ->
      (b = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥)).
    { intros [converted] b successful.
      assert (right_at_A : typing Σ Γ u A).
      { eapply type_Cumul; [exact right_type|exact sorted|now apply cumul_Sym]. }
      exact (terms right_at_A b successful). }
    pose proof (components := template_and_spec
      (∥ cumulSpec0 typing Σ Γ Conv A B (tSort s) ∥)
      (∥ cumulSpec0 typing Σ Γ Conv t u A ∥) _ _ types next_correct answer computed).
    unfold template_verdict. split.
    + intro accepted. destruct ((proj1 components) accepted) as [_ [converted]].
      exact (sq (conversion_retype wfΣ converted atT)).
    + intros [converted]. apply (proj2 components).
      pose proof (at_A := conversion_retype wfΣ converted left_type).
      split; [apply sq|exact (sq at_A)].
      exact (chain_conversion_at_sort wfΣ
        (typing_unique wfΣ Γ u A B (cumul_typing wfΣ _ Conv _ _ _ at_A).2 right_type) sorted).
Qed.

End Semantics.

Section Products.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** Product components can have different assigned universe sorts. Thus a
    component comparison must not assume the right component already has
    the left component's type before accepting it. *)
Theorem template_products_conversion_iff {Γ na na' sa sa' sb sb' A A' B B' T U}
  (left : typing Σ Γ (tProd na sa sb A B) T)
  (right : typing Σ Γ (tProd na' sa' sb' A' B') U) :
  ∥ cumulSpec0 typing Σ Γ Conv (tProd na sa sb A B) (tProd na' sa' sb' A' B') T ∥ <->
  eq_binder_annot na na' /\
    ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ∥ /\
    ∥ cumulSpec0 typing Σ (Γ ,, vass na sa A) Conv B B' (tSort sb) ∥.
Proof.
  pose proof (inv_left := inversion_tProd (wfΣ := wfΣ) left).
  pose proof (inv_right := inversion_tProd (wfΣ := wfΣ) right).
  pose proof (domain_left := conv_boundary_vass_typ inv_left.1).
  pose proof (domain_right := conv_boundary_vass_typ inv_right.1).
  pose proof (principal_left := type_Prod Σ Γ na A B sa sb inv_left.1 inv_left.2).
  pose proof (principal_right := type_Prod Σ Γ na' A' B' sa' sb' inv_right.1 inv_right.2).
  split.
  - intros [converted].
    pose proof (parts := property1_product_injective hInj Γ na na' sa sa' sb sb' A A' B B'
      _ _ _ principal_left principal_right (conversion_retype wfΣ converted principal_left)).
    split; [exact parts.1|]. split; apply sq; [exact parts.2.2.2.2.2.1|exact parts.2.2.2.2.2.2].
  - intros [annots [[domains] [codomains]]].
    pose proof (sortsA := sort_of_type_unique wfΣ hNorm hInj
      (cumul_typing wfΣ _ Conv _ _ _ domains).2 domain_right).
    pose proof (right_codom := carry_binder (sq wfΣ) annots sortsA
      (sq inv_left.1) (sq inv_right.1) (sq domains) (sq inv_right.2)).
    destruct right_codom as [right_codom].
    pose proof (sortsB := sort_of_type_unique wfΣ hNorm hInj
      (cumul_typing wfΣ _ Conv _ _ _ codomains).2 right_codom).
    exact (prod_conversion (sq wfΣ) (sq left) annots sortsA
      (typing_wf_sort wfΣ domain_right) sortsB (typing_wf_sort wfΣ inv_right.2)
      (sq domains) (sq codomains)).
Qed.
Theorem template_compare_step_products_correct declarations universes head compare neutral
  {Γ na na' sa sa' sb sb' A A' B B' T U assigned answer}
  (left : typing Σ Γ (tProd na sa sb A B) T)
  (right : typing Σ Γ (tProd na' sa' sb' A' B') U)
  (exposed_type : head (trans_local Γ) (trans T) = Some (Ast.tSort assigned))
  (exposed_left : head (trans_local Γ) (trans (tProd na sa sb A B)) = Some (trans (tProd na sa sb A B)))
  (exposed_right : head (trans_local Γ) (trans (tProd na' sa' sb' A' B')) = Some (trans (tProd na' sa' sb' A' B')))
  (domains : forall b,
    template_compare_types compare (trans_local Γ) (trans A) (trans A') = Some b ->
    template_verdict Σ Γ (tSort sa) A A' b)
  (codomains : eq_binder_annot na na' ->
    ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ∥ -> forall b,
    template_compare_types compare (trans_local (Γ ,, vass na sa A)) (trans B) (trans B') = Some b ->
    template_verdict Σ (Γ ,, vass na sa A) (tSort sb) B B' b)
  parent_sort :
  template_compare_step declarations universes head compare neutral
    (trans_local Γ) (trans T) parent_sort
    (trans (tProd na sa sb A B)) (trans (tProd na' sa' sb' A' B')) = Some answer ->
  template_verdict Σ Γ T (tProd na sa sb A B) (tProd na' sa' sb' A' B') answer.
Proof.
  unfold template_compare_step. rw exposed_type exposed_left exposed_right.
  change ((if eqb na.(binder_relevance) na'.(binder_relevance) then
    template_and (template_compare_types compare (trans_local Γ) (trans A) (trans A'))
      (fun _ => template_compare_types compare (trans_local (Γ ,, vass na sa A)) (trans B) (trans B'))
    else Some false) = Some answer ->
    template_verdict Σ Γ T (tProd na sa sb A B) (tProd na' sa' sb' A' B') answer).
  destruct (eqb na.(binder_relevance) na'.(binder_relevance)) eqn:annotations.
  - apply ReflectEq.eqb_eq in annotations.
    intro computed.
    assert (next_correct : ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ∥ -> forall b,
      template_compare_types compare (trans_local (Γ ,, vass na sa A)) (trans B) (trans B') = Some b ->
      (b = true <-> ∥ cumulSpec0 typing Σ (Γ ,, vass na sa A) Conv B B' (tSort sb) ∥)).
    { intros converted b accepted. exact (codomains annotations converted b accepted). }
    pose proof (components := template_and_spec
      (∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ∥)
      (∥ cumulSpec0 typing Σ (Γ ,, vass na sa A) Conv B B' (tSort sb) ∥)
      _ _ domains next_correct answer computed).
    unfold template_verdict. split.
    + intro accepted. apply (proj2 (template_products_conversion_iff left right)).
      exact (conj annotations ((proj1 components) accepted)).
    + intro converted. apply (proj2 components).
      exact (proj2 ((proj1 (template_products_conversion_iff left right)) converted)).
  - intro computed. injection computed as <-. unfold template_verdict. split; [discriminate|].
    intro converted.
    pose proof (annots := (proj1 ((proj1 (template_products_conversion_iff left right)) converted))).
    unfold eq_binder_annot in annots. rw annots ReflectEq.eqb_refl in annotations. discriminate.
Qed.

End Products.

Section RecursiveBlocks.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Definition template_recursive_types Γ (d e : def sort term) : Type :=
  cumulSpec0 typing Σ Γ Conv d.(dtype) e.(dtype) (tSort d.(dsort)) ×
  definition_metadata (Σ := Σ) d e.

(** Successful comparison of all declaration types transports the right
    recursive bodies into the left context, even when their annotations differ. *)
Theorem template_recursive_body_retyping {Γ ds es k d e}
  (left_context : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥)
  (types : ∥ All2 (template_recursive_types Γ) ds es ∥)
  (left_types : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
  (left_bodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥)
  (right_bodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥)
  (at_left : nth_error ds k = Some d) (at_right : nth_error es k = Some e) :
  ∥ typing Σ (Γ ,,, fix_context ds) e.(dbody) (lift0 #|fix_context ds| d.(dtype)) ∥.
Proof.
  destruct types as [types].
  pose proof (entry := All2_nth_error k d e types at_left at_right).
  assert (contexts : ∥ cumul_ctx Σ (Γ ,,, fix_context ds) (Γ ,,, fix_context es) ∥).
  { apply (fix_contexts_conv (sq wfΣ) left_context). apply sq.
    eapply All2_impl; [exact types|]. intros a b [converted [rarg [annots sorts]]].
    exact (converted, ((cumul_typing wfΣ _ Conv _ _ _ converted).2, (annots, sorts))). }
  destruct left_types as [left_types], left_bodies as [left_bodies], right_bodies as [right_bodies].
  refine (def_body_moved (sq wfΣ) (sq entry.2) contexts left_context _
    (def_type_typing (sq (All_nth_error _ _ _ _ _ left_types at_left)))
    (def_body_typing (sq (All_nth_error _ _ _ _ _ left_bodies at_left))) (sq entry.1)
    (def_body_typing (sq (All_nth_error _ _ _ _ _ right_bodies at_right)))).
  rw !fix_context_length. symmetry. exact (All2_length types).
Qed.

Theorem template_compare_block_correct compare_type compare_body {Γ ds es answer}
  (left_context : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥)
  (left_types : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
  (right_types : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es ∥)
  (left_bodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥)
  (right_bodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥)
  (types_correct : forall k d e, nth_error ds k = Some d -> nth_error es k = Some e -> forall b,
    compare_type (trans d.(dtype)) (trans e.(dtype)) = Some b ->
    template_verdict Σ Γ (tSort d.(dsort)) d.(dtype) e.(dtype) b)
  (bodies_correct : forall k d e, nth_error ds k = Some d -> nth_error es k = Some e ->
    ∥ typing Σ (Γ ,,, fix_context ds) e.(dbody) (lift0 #|fix_context ds| d.(dtype)) ∥ -> forall b,
    compare_body (template_erased_definition d) (trans d.(dbody)) (trans e.(dbody)) = Some b ->
    template_verdict Σ (Γ ,,, fix_context ds) (lift0 #|fix_context ds| d.(dtype)) d.(dbody) e.(dbody) b) :
  template_compare_block compare_type compare_body
    (map template_erased_definition ds) (map template_erased_definition es) = Some answer ->
  (answer = true <->
    ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
      (compare_sort Σ Conv) Γ ds es ∥).
Proof.
  unfold template_compare_block. rw !template_compare_list_map.
  cbn [template_erased_definition].
  assert (type_pass : forall b,
    template_compare_list (fun d e =>
      if Nat.eqb d.(rarg) e.(rarg) && eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance)
      then compare_type (trans d.(dtype)) (trans e.(dtype)) else Some false) ds es = Some b ->
    (b = true <-> ∥ All2 (template_recursive_types Γ) ds es ∥)).
  { apply template_compare_list_spec. intros k d e at_left at_right b.
    destruct (Nat.eqb d.(rarg) e.(rarg) &&
      eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance)) eqn:metadata.
    - apply andb_true_iff in metadata as [rarg annots].
      apply Nat.eqb_eq in rarg. apply ReflectEq.eqb_eq in annots.
      intro computed. split.
      + intro accepted.
        destruct ((proj1 (types_correct k d e at_left at_right b computed)) accepted) as [converted].
        destruct right_types as [right_types].
        destruct (def_type_typing (sq (All_nth_error _ _ _ _ _ right_types at_right))) as [right_sorted].
        apply sq. split; [exact converted|].
        split; [exact rarg|]. split; [exact annots|].
        exact (sort_of_type_unique wfΣ hNorm hInj
          (cumul_typing wfΣ _ Conv _ _ _ converted).2 right_sorted).
      + intros [[converted meta]].
        exact ((proj2 (types_correct k d e at_left at_right b computed)) (sq converted)).
    - intro computed. injection computed as <-. split; [discriminate|].
      intros [[converted [rarg [annots sorts]]]].
      unfold eq_binder_annot in annots. rw rarg annots Nat.eqb_refl ReflectEq.eqb_refl in metadata.
      discriminate. }
  assert (body_pass : ∥ All2 (template_recursive_types Γ) ds es ∥ -> forall b,
    template_compare_list (fun d e => compare_body (template_erased_definition d) (trans d.(dbody)) (trans e.(dbody))) ds es = Some b ->
    (b = true <-> ∥ All2 (fun d e => cumulSpec0 typing Σ (Γ ,,, fix_context ds) Conv
      d.(dbody) e.(dbody) (lift0 #|fix_context ds| d.(dtype))) ds es ∥)).
  { intro accepted. apply template_compare_list_spec. intros k d e at_left at_right.
    exact (bodies_correct k d e at_left at_right
      (template_recursive_body_retyping left_context accepted left_types left_bodies right_bodies at_left at_right)). }
  intro computed.
  pose proof (components := template_and_spec _ _ _ _ type_pass body_pass answer computed).
  split.
  - intro accepted. destruct ((proj1 components) accepted) as [[types] [bodies]].
    apply sq. unfold cumul_mfixpoint.
    eapply All2_impl; [exact (All2_prod _ _ _ _ types bodies)|].
    intros d e [[converted [rarg [annots sorts]]] body].
    exact (converted, (body, (rarg, (annots, sorts)))).
  - intros [converted]. apply (proj2 components). split; apply sq.
    + eapply All2_impl; [exact converted|].
      intros d e [types [bodies [rarg [annots sorts]]]].
      exact (types, (rarg, (annots, sorts))).
    + eapply All2_impl; [exact converted|]. intros d e entry. exact entry.2.1.
Qed.

End RecursiveBlocks.

Definition template_recursive_source is_cofix ds k :=
  if is_cofix then tCoFix ds k else tFix ds k.

Lemma template_recursive_agreement_iff {cf : checker_flags} {Σ Γ} is_cofix ds es k l :
  ∥ declarative_neutral_agree Σ Γ (template_recursive_source is_cofix ds k)
      (template_recursive_source is_cofix es l) ∥ <->
  k = l /\ ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
    (compare_sort Σ Conv) Γ ds es ∥.
Proof.
  destruct is_cofix; cbn [template_recursive_source]; split.
  - intros [agree]. destruct (declarative_neutral_cofix_left agree) as [es' [same blocks]].
    injection same as <- <-. split; [reflexivity|exact (sq blocks)].
  - intros [<- [blocks]]. apply sq. now constructor.
  - intros [agree]. destruct (declarative_neutral_fix_left agree) as [es' [same blocks]].
    injection same as <- <-. split; [reflexivity|exact (sq blocks)].
  - intros [<- [blocks]]. apply sq. now constructor.
Qed.

Definition template_recursive_block declarations universes fuel Γ ds es :=
  template_compare_recursive_block
    (template_compare_with fuel (template_compare_worker declarations universes fuel)) Γ ds es.

(** The neutral recursion asks for head agreement, including at a function
    type. Conversion injectivity at a positive result type is used at the
    parent application, rather than asserted for these bare recursive heads. *)
Theorem template_compare_recursive_agreement_correct declarations universes fuel
  {cf : checker_flags} {Σ Γ} is_cofix ds es k l
  (blocks : forall b,
    template_recursive_block declarations universes fuel (trans_local Γ)
      (map template_erased_definition ds) (map template_erased_definition es) = Some b ->
    (b = true <-> ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
      (compare_sort Σ Conv) Γ ds es ∥)) :
  forall b,
  template_compare_neutral declarations universes (S fuel) (trans_local Γ)
    (trans (template_recursive_source is_cofix ds k))
    (trans (template_recursive_source is_cofix es l)) = Some b ->
  (b = true <-> ∥ declarative_neutral_agree Σ Γ (template_recursive_source is_cofix ds k)
    (template_recursive_source is_cofix es l) ∥).
Proof.
  intros b.
  assert (step : template_compare_neutral declarations universes (S fuel) (trans_local Γ)
    (trans (template_recursive_source is_cofix ds k))
    (trans (template_recursive_source is_cofix es l)) =
    if TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (template_recursive_source is_cofix ds k)) (trans (template_recursive_source is_cofix es l))
    then Some true else if Nat.eqb k l then
      template_recursive_block declarations universes fuel (trans_local Γ)
        (map template_erased_definition ds) (map template_erased_definition es)
    else Some false).
  { destruct is_cofix; reflexivity. }
  rw step.
  destruct (TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (template_recursive_source is_cofix ds k)) (trans (template_recursive_source is_cofix es l))) eqn:syntactic.
  - intro computed. injection computed as <-. split; [intro accepted|intros; reflexivity].
    assert (fields : k = l /\ forallb2 (template_definition_syntax fuel)
      (map template_erased_definition ds) (map template_erased_definition es) = true).
    { apply (template_recursive_syntax_components fuel is_cofix).
      destruct is_cofix; exact syntactic. }
    apply (proj2 (template_recursive_agreement_iff is_cofix ds es k l)).
    split; [exact (proj1 fields)|].
    refine ((proj1 (blocks true _)) eq_refl).
    unfold template_recursive_block. apply template_compare_block_syntactic. exact (proj2 fields).

  - destruct (Nat.eqb k l) eqn:indices.
    + apply Nat.eqb_eq in indices. intro computed.
      pose proof (compared := blocks b computed). split.
      * intro accepted. apply (proj2 (template_recursive_agreement_iff is_cofix ds es k l)).
        exact (conj indices ((proj1 compared) accepted)).
      * intro agreed. apply (proj2 compared).
        exact (proj2 ((proj1 (template_recursive_agreement_iff is_cofix ds es k l)) agreed)).
    + intro computed. injection computed as <-. split; [discriminate|].
      intro agreed. pose proof (same := proj1 ((proj1 (template_recursive_agreement_iff is_cofix ds es k l)) agreed)).
      subst l. now rw Nat.eqb_refl in indices.
Qed.

Section RecursiveAlgorithm.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison) (fuel : nat).

Local Abbreviation compare := (template_compare_with fuel (template_compare_worker declarations universes fuel)).

Theorem template_compare_recursive_correct {Γ ds es k l T U} is_cofix
  (left : ∥ typing Σ Γ (template_recursive_source is_cofix ds k) T ∥)
  (right : ∥ typing Σ Γ (template_recursive_source is_cofix es l) U ∥)
  (types_correct : forall n d e, nth_error ds n = Some d -> nth_error es n = Some e -> forall b,
    template_compare_types compare (trans_local Γ) (trans d.(dtype)) (trans e.(dtype)) = Some b ->
    template_verdict Σ Γ (tSort d.(dsort)) d.(dtype) e.(dtype) b)
  (bodies_correct : forall n d e, nth_error ds n = Some d -> nth_error es n = Some e ->
    ∥ typing Σ (Γ ,,, fix_context ds) e.(dbody) (lift0 #|fix_context ds| d.(dtype)) ∥ -> forall b,
    compare (trans_local (Γ ,,, fix_context ds)) (trans (lift0 #|fix_context ds| d.(dtype)))
      (template_relevance_sort d.(dname).(binder_relevance)) (trans d.(dbody)) (trans e.(dbody)) = Some b ->
    template_verdict Σ (Γ ,,, fix_context ds) (lift0 #|fix_context ds| d.(dtype)) d.(dbody) e.(dbody) b) :
  forall b,
  template_compare_neutral declarations universes (S fuel) (trans_local Γ)
    (trans (template_recursive_source is_cofix ds k))
    (trans (template_recursive_source is_cofix es l)) = Some b ->
  (b = true <-> ∥ declarative_neutral_agree Σ Γ (template_recursive_source is_cofix ds k)
    (template_recursive_source is_cofix es l) ∥).
Proof.
  assert (left_context : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥).
  { destruct is_cofix; [exact (cofix_block_context_wf (sq wfΣ) left)|exact (fix_block_context_wf (sq wfΣ) left)]. }
  assert (left_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ×
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥).
  { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) left)|exact (fix_block_data (sq wfΣ) left)]. }
  assert (right_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es ×
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥).
  { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) right)|exact (fix_block_data (sq wfΣ) right)]. }
  assert (context_trans : trans_local (Γ ,,, fix_context ds) =
    template_fix_context (map template_erased_definition ds) ++ trans_local Γ).
  { change (map trans_decl (fix_context ds ++ Γ) =
      template_fix_context (map template_erased_definition ds) ++ trans_local Γ). rw map_app.
    change (trans_local (fix_context ds) ++ trans_local Γ =
      template_fix_context (map template_erased_definition ds) ++ trans_local Γ). now rw trans_fix_context. }
  apply template_compare_recursive_agreement_correct.
  intros b computed.
  refine (template_compare_block_correct wfΣ hInj hNorm _ _ left_context
    (map_squash fst left_data) (map_squash fst right_data)
    (map_squash snd left_data) (map_squash snd right_data) types_correct _ computed).
  intros n d e at_left at_right typed b0 successful.
  apply (bodies_correct n d e at_left at_right typed b0).
  rw context_trans trans_lift fix_context_length. rw length_map in successful. exact successful.
Qed.
End RecursiveAlgorithm.

Section Certified.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Theorem template_verdict_certified {Γ t u A s answer}
  (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
  (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
  template_verdict Σ Γ A t u answer <->
  answer = conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison left right sorted).
Proof.
  unfold template_verdict.
  pose proof (isconv_term_view_iff wfΣ hInj hNorm hComparison left right sorted) as certified.
  split.
  - intros [forward backward].
    destruct answer; destruct (conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison left right sorted));
      try reflexivity; exfalso.
    + pose proof (certified.2 (forward eq_refl)). discriminate.
    + pose proof (backward (certified.1 eq_refl)). discriminate.
  - intro equal. rw equal. split; [exact certified.1|exact certified.2].
Qed.
End Certified.

(** Fuel bounds for eta compose independently of the semantic argument. *)
Lemma template_compare_step_eta_eventually declarations universes head compare neutral
  Γ T parent_sort t u na A B answer :
  eventually (fun fuel => head fuel Γ T = Some (Ast.tProd na A B)) ->
  eventually (fun fuel => compare fuel (Ast.Env.vass na A :: Γ) B parent_sort
    (Ast.mkApps (Ast.lift 1 0 t) [Ast.tRel 0])
    (Ast.mkApps (Ast.lift 1 0 u) [Ast.tRel 0]) = Some answer) ->
  eventually (fun fuel => template_compare_step declarations universes (head fuel)
    (compare fuel) (neutral fuel) Γ T parent_sort t u = Some answer).
Proof.
  intros exposed compared.
  destruct (eventually_pair _ _ exposed compared) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough) as [exposed' compared'].
  unfold template_compare_step. now rw exposed'.
Qed.

(** A rejecting prefix needs no bound for the comparisons it skips. *)
Lemma template_and_eventually first next :
  {b : bool & eventually (fun fuel => first fuel = Some b)} ->
  (eventually (fun fuel => first fuel = Some true) ->
    {b : bool & eventually (fun fuel => next fuel = Some b)}) ->
  {b : bool & eventually (fun fuel => template_and (first fuel) (fun _ => next fuel) = Some b)}.
Proof.
  intros [[|] first_total] next_total.
  - destruct (next_total first_total) as [b next_complete]. exists b.
    destruct (eventually_pair _ _ first_total next_complete) as [bound complete].
    exists bound. intros fuel enough. destruct (complete fuel enough) as [head tail].
    now rw head /template_and tail.
  - exists false. destruct first_total as [bound complete].
    exists bound. intros fuel enough. now rw (complete fuel enough).
Qed.

Lemma template_compare_list_eventually {X} (compare : nat -> X -> X -> option bool) xs ys :
  (forall k x y, nth_error xs k = Some x -> nth_error ys k = Some y ->
    {b : bool & eventually (fun fuel => compare fuel x y = Some b)}) ->
  {b : bool & eventually (fun fuel => template_compare_list (compare fuel) xs ys = Some b)}.
Proof.
  revert ys. induction xs as [|x xs ih]; intros [|y ys] complete.
  - exists true. exists 0. reflexivity.
  - exists false. exists 0. reflexivity.
  - exists false. exists 0. reflexivity.
  - apply template_and_eventually.
    + exact (complete 0 x y eq_refl eq_refl).
    + intro accepted. apply ih. intros k a b. exact (complete (S k) a b).
Qed.

Lemma template_compare_block_eventually compare_type compare_body ds es :
  let type_pass := fun fuel => template_compare_list (fun d e =>
    if Nat.eqb d.(TemplateBasicAst.rarg) e.(TemplateBasicAst.rarg) &&
      eqb d.(TemplateBasicAst.dname).(binder_relevance) e.(TemplateBasicAst.dname).(binder_relevance)
    then compare_type fuel d.(TemplateBasicAst.dtype) e.(TemplateBasicAst.dtype) else Some false) ds es in
  (forall k d e, nth_error ds k = Some d -> nth_error es k = Some e ->
    {b : bool & eventually (fun fuel => compare_type fuel d.(TemplateBasicAst.dtype) e.(TemplateBasicAst.dtype) = Some b)}) ->
  (eventually (fun fuel => type_pass fuel = Some true) ->
    forall k d e, nth_error ds k = Some d -> nth_error es k = Some e ->
    {b : bool & eventually (fun fuel => compare_body fuel d d.(TemplateBasicAst.dbody) e.(TemplateBasicAst.dbody) = Some b)}) ->
  {b : bool & eventually (fun fuel => template_compare_block (compare_type fuel) (compare_body fuel) ds es = Some b)}.
Proof.
  intros type_pass types_total bodies_total.
  apply template_and_eventually.
  - apply template_compare_list_eventually. intros k d e at_left at_right.
    destruct (Nat.eqb d.(TemplateBasicAst.rarg) e.(TemplateBasicAst.rarg) &&
      eqb d.(TemplateBasicAst.dname).(binder_relevance) e.(TemplateBasicAst.dname).(binder_relevance)).
    + exact (types_total k d e at_left at_right).
    + exists false. exists 0. reflexivity.
  - intro accepted. apply template_compare_list_eventually. exact (bodies_total accepted).
Qed.

Lemma template_compare_neutral_recursive_step declarations universes fuel Γ is_cofix ds es k l :
  template_compare_neutral declarations universes (S fuel) Γ
    (if is_cofix then Ast.tCoFix ds k else Ast.tFix ds k)
    (if is_cofix then Ast.tCoFix es l else Ast.tFix es l) =
  if TemplateSyntacticComparison.template_syntax_equal (S fuel)
      (if is_cofix then Ast.tCoFix ds k else Ast.tFix ds k)
      (if is_cofix then Ast.tCoFix es l else Ast.tFix es l) then Some true
  else if Nat.eqb k l then template_recursive_block declarations universes fuel Γ ds es else Some false.
Proof. destruct is_cofix; reflexivity. Qed.

(** An early syntactic acceptance cannot upset an eventual block verdict:
    its field comparisons make the block itself accept at the same fuel. *)
Lemma template_compare_recursive_eventually declarations universes Γ is_cofix ds es k l answer :
  eventually (fun fuel => template_recursive_block declarations universes fuel Γ ds es = Some answer) ->
  eventually (fun fuel => template_compare_neutral declarations universes fuel Γ
    (if is_cofix then Ast.tCoFix ds k else Ast.tFix ds k)
    (if is_cofix then Ast.tCoFix es l else Ast.tFix es l) = Some (Nat.eqb k l && answer)).
Proof.
  intros [bound complete]. exists (S bound). intros [|fuel] enough; [lia|].
  rw template_compare_neutral_recursive_step.
  destruct (TemplateSyntacticComparison.template_syntax_equal (S fuel) _ _) eqn:syntactic.
  - destruct (template_recursive_syntax_components fuel is_cofix ds es k l syntactic) as [indices fields].
    subst l. rw Nat.eqb_refl /=.
    assert (accepted : template_recursive_block declarations universes fuel Γ ds es = Some true).
    { unfold template_recursive_block. now apply template_compare_block_syntactic. }
    rw (complete fuel ltac:(lia)) in accepted. now injection accepted as ->.
  - destruct (Nat.eqb k l); [exact (complete fuel ltac:(lia))|reflexivity].
Qed.
End TemplateConversionComparison.

Export TemplateConversionTranslation TemplateConversionContexts TemplateConversionInference TemplateConversionCorrectness TemplateConversionVariables TemplateConversionInferenceSoundness TemplateConversionEnvironment TemplateConversionBlock TemplateConversionHeadReduction TemplateConversionCase TemplateConversionComparison.
