(* Distributed under the terms of the MIT license. *)
(** Terminal argument states and nonempty recursive parameter prefixes
    at reached foreign-container openings. These facts constrain the
    inspection normalization problem without changing the worker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectPositivity
 TemplateNestedPositivity TemplateNestedPositivityReduction TemplateNestedPositivityTotal
 TemplateNestedPositivityRawSoundness TemplateNestedPositivityOrdinaryCompleteness.
From Stdlib Require Import ssreflect ssrbool Program.Equality.
Local Open Scope type_scope.

Lemma nested_absent_argument_accessible declarations kn heads bound rec depth t
 (absent:nested_template_absent kn depth t=true) :
 Acc(nested_inspection_descent declarations kn) (nt_argument heads bound rec depth t).
Proof. constructor. intros child edge. dependent destruction edge; congruence. Qed.

Lemma nested_active_argument_accessible declarations kn heads bound rec depth t ind u args
 (shape:AstUtils.decompose_app t=(Ast.tInd ind u,args))
 (active:existsb(fun h=>eqb h (ind,u)) heads=true) :
 Acc(nested_inspection_descent declarations kn) (nt_argument heads bound rec depth t).
Proof.
 constructor. intros child edge. dependent destruction edge; try discriminate.
 - apply nested_inspection_reduct_selected in H; apply nested_template_reduct_selected in H.
   rw (nested_inductive_reduct_none _ _ _ _ _ shape) in H. discriminate.
 - rw shape in H0. injection H0 as -> -> ->. congruence.
Qed.

Lemma nested_inductive_arguments_absent kn depth t ind u args
 (shape:AstUtils.decompose_app t=(Ast.tInd ind u,args))
 (foreign:ind.(inductive_mind)<>kn)
 (absent:forallb(nested_template_absent kn depth) args=true) :
 nested_template_absent kn depth t=true.
Proof.
 destruct t; cbn[AstUtils.decompose_app] in shape; try discriminate.
 all: inversion shape; subst; unfold nested_template_absent in *; cbn in *.
 all: destruct(eqb_spec kn ind.(inductive_mind)); [congruence|].
 all: try reflexivity.
 apply andb_and; split; apply All_forallb;
 eapply All_impl; [apply forallb_All; exact absent| |apply forallb_All; exact absent|];
 intros x h; apply andb_and in h; tauto.
Qed.

Lemma nested_opened_prefix_positive kn depth t ind u args md body nrec
 (present:nested_template_absent kn depth t=false)
 (shape:AstUtils.decompose_app t=(Ast.tInd ind u,args))
 (opened:nested_raw_open_valid kn depth ind u args md body)
 (candidate:In nrec (seq (nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))
   (S (nested_template_uniform_bound md)-nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args)))) :
 0<nrec.
Proof.
 unfold nested_raw_open_valid in opened.
 repeat match goal with
 | H:is_true(_ && _) |- _ => apply andb_and in H as [? ?]
 | H:(_ && _=true) |- _ => apply andb_and in H as [? ?]
 end.
 unfold is_true in *.
 apply in_seq in candidate. destruct nrec; [|lia].
 assert(zero:nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args)=0) by lia.
 match goal with H:(negb(eqb ind.(inductive_mind) kn)=true) |- _ =>
   apply ReflectEq.neqb in H; pose proof H as foreign
 end.
 match goal with H:(forallb _ (skipn _ args)=true) |- _ =>
   rw zero in H; cbn[skipn] in H;
   pose proof(nested_inductive_arguments_absent _ _ _ _ _ _ shape foreign H) as absent
 end.
 congruence.
Qed.
