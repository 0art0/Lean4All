(* Distributed under the terms of the MIT license. *)
(** Constructor readback assembled from recovered fields. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateBidirectional.
From MetaRocq.TemplatePCUIC Require Import TemplateEnvWalk.
From MetaRocq.PCUIC Require Import PCUICConstructorType.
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
