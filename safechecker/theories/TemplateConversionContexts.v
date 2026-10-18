(* Distributed under the terms of the MIT license. *)
(** Context and recursive-block operations used by direct Template reduction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICCases PCUICContextSubst PCUICCtxInst PCUICTyping.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  PCUICFixArgumentRelevance.
From Stdlib Require Import ssreflect ssrbool Lia.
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
