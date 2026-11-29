(* Distributed under the terms of the MIT license. *)
(** Freshness is absence in the same newest-first index. The equivalence
    holds without assuming a duplicate-free or already checked environment. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateDeclarationIndex TemplateDirectEnvCheck.
From Stdlib Require Import ssreflect ssrbool.
Definition template_fresh_by_index kn declarations :=
 match template_shared_lookup declarations kn with None => true | Some _ => false end.
Lemma template_fresh_by_index_exact kn declarations :
 template_fresh_by_index kn declarations = direct_freshb kn declarations.
Proof.
 unfold template_fresh_by_index. rewrite template_shared_lookup_correct.
 induction declarations as [|[name declaration] ds ih]; [reflexivity|].
 cbn [template_lookup_list direct_freshb forallb fst].
 destruct (eqb name kn); cbn; [reflexivity|exact ih].
Qed.
