(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICUnivSubst PCUICSigmaCalculus
     PCUICRenameDef PCUICInstDef PCUICInstConv PCUICFixObligation PCUICGuardCorrectSpec.

(** * The obligations premise under substitution

    The closed forms [ob_lambda], [ob_pi] and [ob_pi_sort] that the typing
    rules ask of an obligation ([PCUICFixObligation.on_obligation]) commute
    with instantiation, renaming and universe instantiation of the
    obligation ([PCUICGuardCorrectSpec.inst_ob], [si_ob]), so a typing of
    the obligations of a block transports to the obligations of the moved
    block.  These lemmas hold for the obligations of any guard. *)

Set Default Goal Selector "!".

Lemma it_sort_of_prod_inst f Γ s : it_sort_of_prod (inst_context f Γ) s = it_sort_of_prod Γ s.
Proof.
  induction Γ as [|d Γ IH] in s |- *; [reflexivity|].
  change (d :: Γ) with (Γ ,, d). rw inst_context_snoc.
  rw /snoc /it_sort_of_prod /=. rw -/(it_sort_of_prod _ _) -/(it_sort_of_prod _ _).
  rw IH. f_equal. rw /sort_of_prod_or_LetIn /map_decl /=. destruct (decl_body d); reflexivity.
Qed.

(** ** Instantiation and renaming *)

Lemma ob_lambda_inst σ ob : ob_lambda (inst_ob σ ob) = inst σ (ob_lambda ob).
Proof.
  rw /ob_lambda /inst_ob /= inst_it_mkLambda_or_LetIn.
  f_equal; apply inst_ext, up_Upn.
Qed.

Lemma ob_pi_inst σ ob : ob_pi (inst_ob σ ob) = inst σ (ob_pi ob).
Proof.
  rw /ob_pi /inst_ob /= inst_it_mkProd_or_LetIn.
  f_equal; apply inst_ext, up_Upn.
Qed.

Lemma ob_pi_sort_inst σ ob : ob_pi_sort (inst_ob σ ob) = ob_pi_sort ob.
Proof. rw /ob_pi_sort /inst_ob /= it_sort_of_prod_inst //. Qed.

Lemma ob_lambda_rename f ob : ob_lambda (inst_ob (ren f) ob) = rename f (ob_lambda ob).
Proof. rw ob_lambda_inst rename_inst //. Qed.

Lemma ob_pi_rename f ob : ob_pi (inst_ob (ren f) ob) = rename f (ob_pi ob).
Proof. rw ob_pi_inst rename_inst //. Qed.

(** ** Universe instantiation *)

Lemma ob_lambda_si u ob : ob_lambda (si_ob u ob) = subst_instance u (ob_lambda ob).
Proof. rw /ob_lambda /si_ob /= subst_instance_it_mkLambda_or_LetIn //. Qed.

Lemma ob_pi_si u ob : ob_pi (si_ob u ob) = subst_instance u (ob_pi ob).
Proof. rw /ob_pi /si_ob /= subst_instance_it_mkProd_or_LetIn //. Qed.

(* [PCUICUnivSubstitutionConv.subst_instance_it_sort_of_prod], which comes after
   the renaming and instantiation metatheory that uses the lemmas of this file. *)
Lemma ob_pi_sort_si u ob : ob_pi_sort (si_ob u ob) = subst_instance_sort u (ob_pi_sort ob).
Proof.
  rw /ob_pi_sort /si_ob /=. generalize (ob_sort ob). induction (ob_ctx ob) as [|d ctx ih]; intros s; [reflexivity|].
  rw /it_sort_of_prod /= -!/(it_sort_of_prod _ _) -ih.
  f_equal. rw /sort_of_prod_or_LetIn.
  destruct d as [na [b|] ty ds]; cbn; auto.
  symmetry; apply product_subst_instance.
Qed.
