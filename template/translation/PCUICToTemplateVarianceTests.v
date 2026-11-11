(* Distributed under the terms of the MIT license. *)
(** The Template checker's decision of the variance condition
    ([template_variance_okb]) on the translations of the PCUIC fixtures of
    [PCUICTemplateVarianceTests]: it agrees with [pcuic_inductive_variance_ok]
    ([template_variance_okb_trans]), accepting the template [prod] and [list]
    blocks and rejecting the ill-formed variance declarations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Universes BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTemplateVarianceTests.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateVariance.

Local Abbreviation decide kn md := (option_map template_variance_okb (trans_minductive_body kn md)).

Example template_prod_accepted :
  decide PCUICTemplateVarianceTests.prod_kn
    (PCUICTemplateVarianceTests.prod_block PCUICTemplateVarianceTests.irrelevant2
       PCUICTemplateVarianceTests.template_args) = Some true.
Proof. vm_compute. reflexivity. Qed.

Example template_stored_level_rejected :
  decide PCUICTemplateVarianceTests.prod_kn
    (PCUICTemplateVarianceTests.prod_block PCUICTemplateVarianceTests.irrelevant2
       PCUICTemplateVarianceTests.storing_args) = Some false.
Proof. vm_compute. reflexivity. Qed.

Example template_stored_level_accepted_when_invariant :
  decide PCUICTemplateVarianceTests.prod_kn
    (PCUICTemplateVarianceTests.prod_block [Variance.Invariant; Variance.Irrelevant]
       PCUICTemplateVarianceTests.storing_args) = Some true.
Proof. vm_compute. reflexivity. Qed.

Example template_variance_length_rejected :
  decide PCUICTemplateVarianceTests.prod_kn
    (PCUICTemplateVarianceTests.prod_block [Variance.Irrelevant]
       PCUICTemplateVarianceTests.template_args) = Some false.
Proof. vm_compute. reflexivity. Qed.

(** The recursive occurrence at the block's own instance is abstracted to a
    variable by the translation, so the Template check needs no exemption. *)
Example template_recursive_occurrence_accepted :
  decide PCUICTemplateVarianceTests.list_kn
    (PCUICTemplateVarianceTests.list_block [PCUICTemplateVarianceTests.li]) = Some true.
Proof. vm_compute. reflexivity. Qed.

Example template_foreign_instance_rejected :
  decide PCUICTemplateVarianceTests.list_kn
    (PCUICTemplateVarianceTests.list_block
       [Universe.sup PCUICTemplateVarianceTests.li PCUICTemplateVarianceTests.set]) = Some false.
Proof. vm_compute. reflexivity. Qed.

(** The decision agrees with the [on_inductive] condition. *)
Example template_prod_agrees :
  forall raw, trans_minductive_body PCUICTemplateVarianceTests.prod_kn
    (PCUICTemplateVarianceTests.prod_block PCUICTemplateVarianceTests.irrelevant2
       PCUICTemplateVarianceTests.template_args) = Some raw ->
  template_variance_okb raw = true.
Proof.
  intros raw h. rewrite (template_variance_okb_trans _ _ _ h).
  exact PCUICTemplateVarianceTests.prod_variance_is_well_formed.
Qed.

(** The body of a let bound parameter is read (TO_REVIEW note 116.2). *)
Example template_let_parameter_body_rejected :
  decide PCUICTemplateVarianceTests.letp_kn
    (PCUICTemplateVarianceTests.letp_block Variance.Irrelevant
       (tSort (sType PCUICTemplateVarianceTests.li)) [PCUICTemplateVarianceTests.letp_ctor])
  = Some false.
Proof. vm_compute. reflexivity. Qed.

Example template_let_parameter_body_accepted_when_invariant :
  decide PCUICTemplateVarianceTests.letp_kn
    (PCUICTemplateVarianceTests.letp_block Variance.Invariant
       (tSort (sType PCUICTemplateVarianceTests.li)) [PCUICTemplateVarianceTests.letp_ctor])
  = Some true.
Proof. vm_compute. reflexivity. Qed.

Example template_let_parameter_body_free_of_the_level_accepted :
  decide PCUICTemplateVarianceTests.letp_kn
    (PCUICTemplateVarianceTests.letp_block Variance.Irrelevant
       (tSort (sType PCUICTemplateVarianceTests.set)) [PCUICTemplateVarianceTests.letp_ctor])
  = Some true.
Proof. vm_compute. reflexivity. Qed.
