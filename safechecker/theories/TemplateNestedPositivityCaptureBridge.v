(* Distributed under the terms of the MIT license. *)
(** Bridges between the executable capture test of the nested checker
    ([nested_template_recursive], [nested_template_capture_free]) and the
    specification's [rc_notin] condition ([nested_recursive_decl],
    [nested_capture_free_flags]): under the translation of the environment
    the declared names agree, hence so do the recursive binders and the
    capture test on translated terms. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICPositivitySpecification.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity.
From Stdlib Require Import ssreflect ssrbool.

Lemma nested_template_declared_translated ds raw name :
  trans_global_decls ds = Some raw ->
  nested_template_declared raw name = match lookup_global ds name with Some _ => true | None => false end.
Proof.
  revert raw. induction ds as [|[kn d] ds ih]; intros raw translated.
  - cbn in translated. injection translated as <-. reflexivity.
  - unfold trans_global_decls in translated. cbn [map map_option_out option_map fst snd] in translated.
    destruct (trans_global_decl kn d) as [rd|] eqn:decl; cbn [option_map] in translated; [|discriminate].
    destruct (map_option_out _) as [rs|] eqn:tail; [|discriminate].
    injection translated as <-. cbn [nested_template_declared existsb lookup_global fst].
    destruct (eqb_spec name kn) as [->|ne]; [now rw eqb_refl|].
    destruct (eqb_spec kn name) as [e|_]; [now destruct ne|].
    cbn. exact (ih _ tail).
Qed.

Lemma nested_template_declared_spec Σ raw name :
  trans_global_decls Σ.(declarations) = Some raw ->
  nested_template_declared raw name = nested_declared Σ name.
Proof. intro translated. unfold nested_declared, lookup_env. now apply nested_template_declared_translated. Qed.

Lemma nested_template_recursive_spec Σ raw na s A :
  trans_global_decls Σ.(declarations) = Some raw ->
  nested_template_recursive raw (trans A) = nested_recursive_decl Σ (vass na s A).
Proof.
  intro translated. unfold nested_template_recursive, nested_template_recursive_in, nested_recursive_decl. cbn.
  rw all_ind_occ_trans. f_equal. apply all_ind_occ_ext. intro name.
  rw nested_declared_set_mem. now apply nested_template_declared_spec.
Qed.

Lemma nested_template_capture_free_spec flags k t :
  nested_template_capture_free flags k (trans t) = nested_capture_free_flags flags k t.
Proof.
  induction flags as [|r flags ih] in k |- *; cbn; [reflexivity|].
  rw ih noccur_plain_trans. reflexivity.
Qed.

(** Completeness sections only know a [template_environment_view]; they take
    the agreement of declared names as an explicit hypothesis, discharged at
    the kernel level by [nested_declared_agree_translated]. *)
Definition nested_declared_agree declarations (Σ : global_env_ext) :=
  forall name, nested_template_declared declarations name = nested_declared Σ name.

Lemma nested_declared_agree_translated (Σ : global_env_ext) raw :
  trans_global_decls Σ.1.(declarations) = Some raw -> nested_declared_agree raw Σ.
Proof. intros translated name. exact (nested_template_declared_spec Σ raw name translated). Qed.

Lemma nested_template_recursive_agree declarations Σ (agree : nested_declared_agree declarations Σ) na s A :
  nested_template_recursive declarations (trans A) = nested_recursive_decl Σ (vass na s A).
Proof.
  unfold nested_template_recursive, nested_template_recursive_in, nested_recursive_decl. cbn.
  rw all_ind_occ_trans. f_equal. apply all_ind_occ_ext. intro name. rw nested_declared_set_mem. exact (agree name).
Qed.

(** Extending the context by an assumption extends the recursiveness flags by the
    template test of its translated type. *)
Lemma nested_rec_flags_translated_extend (Σ : global_env_ext) raw
 (tr : trans_global_decls Σ.1.(declarations) = Some raw) Γ na s A :
 nested_template_recursive raw (trans A) :: nested_rec_flags Σ Γ = nested_rec_flags Σ (vass na s A :: Γ).
Proof. cbn. f_equal. exact (nested_template_recursive_spec Σ raw na s A tr). Qed.
