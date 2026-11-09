(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateDirectCheckRecursiveRun.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma recursive_identity_cofix_run guard n :
  recursive_run guard (Ast.tCoFix [recursive_identity] n) ↦
  (if guard true recursive_context [recursive_identity]
   then option_map TemplateBasicAst.dtype (nth_error [recursive_identity] n) else None).
Proof. recursive_exec. Qed.
