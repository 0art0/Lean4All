(* Distributed under the terms of the MIT license. *)
(** Constructor readback assembled from recovered fields. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateEnvWalk
  PCUICConstructorType.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Fixpoint template_products (Γ : Ast.Env.context) (body : Ast.term) : Ast.term :=
  match Γ with
  | [] => body
  | d :: Γ => template_products Γ
      (match d.(TemplateBasicAst.decl_body) with
       | Some value => Ast.tLetIn d.(TemplateBasicAst.decl_name) value
           d.(TemplateBasicAst.decl_type) body
       | None => Ast.tProd d.(TemplateBasicAst.decl_name) d.(TemplateBasicAst.decl_type) body
       end)
  end.

Fixpoint template_variables (Γ : Ast.Env.context) (k : nat) : list Ast.term :=
  match Γ with
  | [] => []
  | d :: Γ => template_variables Γ (S k) ++
      match d.(TemplateBasicAst.decl_body) with
      | Some _ => []
      | None => [Ast.tRel k]
      end
  end.

Lemma template_products_readback raw Γ body T s :
  context_adaptation template_adaptation raw (trans_local Γ) ->
  template_adaptation body (trans T) ->
  template_adaptation (template_products raw body) (trans (it_mkProd_or_LetIn Γ s T)).
Proof.
  induction Γ as [|[na value A sd] Γ ih] in raw, body, T, s |- *.
  - intros contexts read. depelim contexts. exact read.
  - intros contexts read. destruct raw as [|[rawna rawvalue rawA] raw];
      [depelim contexts|].
    depelim contexts.
    match goal with h : decl_adaptation template_adaptation _ _ |- _ =>
      destruct h as [names [values types]] end.
    cbn in names, values, types. subst rawna.
    destruct value as [value|], rawvalue as [rawvalue|]; cbn in values;
      try contradiction.
    + cbn [template_products it_mkProd_or_LetIn]. apply ih; [exact contexts|].
      cbn. now apply adapt_let.
    + cbn [template_products it_mkProd_or_LetIn]. apply ih; [exact contexts|].
      cbn. now apply adapt_prod.
Qed.

Lemma template_variables_readback raw Γ k :
  context_adaptation template_adaptation raw (trans_local Γ) ->
  template_variables raw k = map trans (to_extended_list_k Γ k).
Proof.
  induction Γ as [|[na value A sd] Γ ih] in raw, k |- *.
  - intro contexts. depelim contexts. reflexivity.
  - intro contexts. destruct raw as [|[rawna rawvalue rawA] raw];
      [depelim contexts|].
    depelim contexts.
    match goal with h : decl_adaptation template_adaptation _ _ |- _ =>
      destruct h as [names [values types]] end.
    cbn in values. destruct value as [value|], rawvalue as [rawvalue|];
      cbn in values; try contradiction;
      cbn [template_variables]; rw to_extended_list_k_cons;
      cbn [decl_body]; rw ?map_app (ih _ _ contexts); cbn; now rw ?app_nil_r.
Qed.

Lemma adapted_context_assumptions Γ Γ' :
  context_adaptation template_adaptation (trans_local Γ) (trans_local Γ') ->
  context_assumptions Γ = context_assumptions Γ'.
Proof.
  induction Γ' as [|[na value A sd] Γ' ih] in Γ |- *.
  - intro contexts. destruct Γ as [|d Γ]; [reflexivity|depelim contexts].
  - intro contexts. destruct Γ as [|[rawna rawvalue rawA rawsort] Γ];
      [depelim contexts|].
    depelim contexts.
    match goal with h : decl_adaptation template_adaptation _ _ |- _ =>
      destruct h as [names [values types]] end.
    cbn in values. destruct value as [value|], rawvalue as [rawvalue|];
      cbn in values; try contradiction; cbn; now rw (ih _ contexts).
Qed.

Definition template_constructor_type kn i u rawparams rawargs rawindices : Ast.term :=
  template_products rawparams (template_products rawargs
    (Ast.mkApps (Ast.tInd (mkInd kn i) u)
      (template_variables rawparams #|rawargs| ++ rawindices))).

Lemma template_products_trans Γ s T :
  template_products (trans_local Γ) (trans T) = trans (it_mkProd_or_LetIn Γ s T).
Proof.
  induction Γ as [|[na [value|] A sd] Γ ih] in s, T |- *; [reflexivity| |];
    cbn [trans_local map template_products trans_decl it_mkProd_or_LetIn];
    now rw -ih.
Qed.

Lemma template_variables_trans Γ k :
  template_variables (trans_local Γ) k = map trans (to_extended_list_k Γ k).
Proof.
  induction Γ as [|[na [value|] A sd] Γ ih] in k |- *; [reflexivity| |];
    cbn [trans_local map template_variables trans_decl]; rw to_extended_list_k_cons;
    cbn [decl_body]; rw ?map_app ih; cbn; now rw ?app_nil_r.
Qed.

Lemma template_constructor_type_trans kn i u params args indices s :
  template_constructor_type kn i u (trans_local params) (trans_local args) (map trans indices) =
  trans (cstr_canonical u kn i params args indices s).
Proof.
  unfold template_constructor_type, cstr_canonical.
  rw /trans_local length_map -/(trans_local args) template_variables_trans -map_app.
  change (template_products (trans_local params)
    (template_products (trans_local args)
      (trans (tInd (mkInd kn i) u (to_extended_list_k params #|args| ++ indices)))) =
    trans (it_mkProd_or_LetIn params (it_sort_of_prod args s)
      (it_mkProd_or_LetIn args s
        (tInd (mkInd kn i) u (to_extended_list_k params #|args| ++ indices))))).
  rw (template_products_trans args s).
  exact (template_products_trans params (it_sort_of_prod args s) _).
Qed.

Lemma template_constructor_type_readback kn i u rawparams rawargs rawindices params args indices s :
  context_adaptation template_adaptation rawparams (trans_local params) ->
  context_adaptation template_adaptation rawargs (trans_local args) ->
  All2 (fun raw t => template_adaptation raw (trans t)) rawindices indices ->
  template_adaptation (template_constructor_type kn i u rawparams rawargs rawindices)
    (trans (cstr_canonical u kn i params args indices s)).
Proof.
  intros parameters arguments values.
  unfold template_constructor_type, cstr_canonical.
  apply template_products_readback; [exact parameters|].
  apply template_products_readback; [exact arguments|].
  cbn. apply adapt_apps; [apply adapt_refl|].
  rw map_app.
  assert (lengths : #|rawargs| = #|args|).
  { pose proof (All2_length arguments) as lengths. now rw /trans_local length_map in lengths. }
  rw lengths (template_variables_readback _ _ _ parameters).
  apply All2_app; [apply All2_refl; intro t; apply adapt_refl|].
  induction values; cbn; constructor; assumption.
Qed.
