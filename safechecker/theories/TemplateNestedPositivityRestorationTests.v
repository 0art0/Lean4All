(* Distributed under the terms of the MIT license. *)
(** Check uniform-prefix order, capture avoidance through two binders, retained
    lambda caches, and restoration justified by a nontrivial zeta uniformity
    witness. The final conversion test uses the theorem's actual typing inputs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNestedPositivityTests PCUICTyping PCUICGuardSpecification PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityRestorationStack PCUICNestedPositivityRestorationAccessibility PCUICNestedPositivityRestorationReduction PCUICNestedPositivityRestorationComputation PCUICPositivitySkeleton PCUICNestedPositivityMarkerRestoration PCUICNestedPositivityRestorationSubstitution.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition restoration_marker:=mkInd (MPfile [],"restoration_marker"%bs)0.
Definition restoration_owner:=mkInd (MPfile [],"restoration_owner"%bs)0.
Definition restoration_name:aname:= {|binder_name:=nAnon;binder_relevance:=Relevant|}.
Definition restoration_cached:=tInd restoration_marker [] [tRel 0].
Example restoration_parameter_order:
 nested_restore_marker restoration_marker restoration_owner [tRel 2;tRel 1]
   (tInd restoration_marker [] [tRel 0])=tInd restoration_owner [] [tRel 2;tRel 1;tRel 0].
Proof. reflexivity. Qed.
Example restoration_avoids_capture:
 nested_restore_marker restoration_marker restoration_owner [tRel 0]
  (tProd restoration_name Sort.type0 Sort.type0 (tSort Sort.type0)
    (tLambda restoration_name Sort.type0 Sort.type0 (tSort Sort.type0) restoration_cached
      (tInd restoration_marker [] [tRel 0])))=
 tProd restoration_name Sort.type0 Sort.type0 (tSort Sort.type0)
  (tLambda restoration_name Sort.type0 Sort.type0 (tSort Sort.type0) restoration_cached
    (tInd restoration_owner [] [tRel 2;tRel 0])).
Proof. reflexivity. Qed.
Definition restoration_uniform_argument:=tLetIn restoration_name Sort.type1
 (tSort Sort.type0)(tSort Sort.type1)(tRel 1)(tSort Sort.type0).
Lemma restoration_nontrivial_uniform {cf:checker_flags}(Σ:global_env_ext)Γ:
 abstract_nested_constructor Σ restoration_owner restoration_marker [] 1 [tRel 0] Γ
   (tInd restoration_owner [] [restoration_uniform_argument])(tInd restoration_marker [] []).
Proof.
 eapply anc_recursive with(args:=[restoration_uniform_argument]);[|constructor;[constructor; reflexivity|constructor]].
 constructor;[|constructor]. exists(tRel 0). split;[|apply up_of_refl].
 apply up_reduct_red. eapply pos_red_step;[apply pos_zeta|]. cbn. apply pos_red_refl.
Qed.
Lemma restoration_nontrivial_uniform_conversion {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ)(heads:DeclarativeNeutralInjectivity Σ)Γ T
 (hNorm:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
 (fresh:lookup_env Σ restoration_marker.(inductive_mind)=None)
 (instance:nested_parameter_instance(Σ:=Σ)restoration_owner [] Γ [tRel 0])
 (typed:typing Σ Γ(tInd restoration_owner [] [restoration_uniform_argument])T):
 cumulSpec0 typing Σ Γ Conv(tInd restoration_owner [] [restoration_uniform_argument])
   (tInd restoration_owner [] [tRel 0])T.
Proof.
 change(cumulSpec0 typing Σ Γ Conv(tInd restoration_owner [] [restoration_uniform_argument])
  (nested_restore_marker restoration_marker restoration_owner [tRel 0](tInd restoration_marker [] []))T).
 eapply nested_fresh_abstraction_restoration;
   [exact wfΣ|exact hInj|exact heads|exact hNorm|exact fresh|apply restoration_nontrivial_uniform|exact instance|exact typed].
Qed.

Definition restoration_parameters_with_let : context :=
 [vass restoration_name Sort.type1 (tSort Sort.type0);
  vdef restoration_name Sort.type1 (tRel 0) (tSort Sort.type0);
  vass restoration_name Sort.type1 (tSort Sort.type0)].
Example restoration_parameter_let_prefix:
 map(nested_constructor_instance [] [tRel 0;tRel 1])
   (firstn 1(to_extended_list(smash_context [] restoration_parameters_with_let)))=[tRel 0].
Proof. reflexivity. Qed.
Example restoration_actual_parameter_under_binder:
 nested_restore_marker restoration_marker restoration_owner [tRel 0]
  (nested_constructor_instance [] [tRel 0;tRel 1]
    (tProd restoration_name Sort.type0 Sort.type0 (tSort Sort.type0)
      (tInd restoration_marker [] [tRel 0])))=
 tProd restoration_name Sort.type0 Sort.type0 (tSort Sort.type0)
   (tInd restoration_owner [] [tRel 1;tRel 0]).
Proof. apply eqb_eq. vm_compute. reflexivity. Qed.

(** Inserted markers may occur in caches as well as computational arguments.
    Exact terms differ, while the skeleton equation still holds. *)
Definition restoration_cache_body:=tApp restoration_name Sort.type0 Sort.type0
 (tRel 0)(tRel 0)(tRel 1)(tRel 0).
Definition restoration_inserted_marker:=tInd restoration_marker [] [].
Example restoration_substitution_cache_difference:
 nested_restore_marker restoration_marker restoration_owner []
   (subst0[restoration_inserted_marker]restoration_cache_body)<>
 subst0[nested_restore_marker restoration_marker restoration_owner [] restoration_inserted_marker]
   (nested_restore_marker restoration_marker restoration_owner [] restoration_cache_body).
Proof. discriminate. Qed.
Example restoration_substitution_computational_agreement:
 annotation_skeleton(nested_restore_marker restoration_marker restoration_owner []
   (subst0[restoration_inserted_marker]restoration_cache_body))=
 annotation_skeleton(subst0[nested_restore_marker restoration_marker restoration_owner [] restoration_inserted_marker]
   (nested_restore_marker restoration_marker restoration_owner [] restoration_cache_body)).
Proof.
 rw annotation_skeleton_subst.
 exact(nested_restore_marker_computational_substitution restoration_marker restoration_owner
   restoration_cache_body [restoration_inserted_marker] 0 []).
Qed.
Example restoration_marker_beta_simulation {cf:checker_flags}(Σ:global_env_ext)Γ:
 ∑ next,positivity_step Σ Γ
  (nested_restore_marker restoration_marker restoration_owner []
   (tApp restoration_name Sort.type0 Sort.type0 (tSort Sort.type0)(tSort Sort.type0)
    (tLambda restoration_name Sort.type0 Sort.type0(tSort Sort.type0)(tSort Sort.type0)restoration_cache_body)
    restoration_inserted_marker))next *
 (annotation_skeleton next=annotation_skeleton(nested_restore_marker restoration_marker restoration_owner []
   (subst0[restoration_inserted_marker]restoration_cache_body))).
Proof.
 destruct(nested_restored_beta_step Σ restoration_marker restoration_owner [] Γ
   restoration_name Sort.type0 Sort.type0 (tSort Sort.type0)(tSort Sort.type0)
   restoration_name Sort.type0 Sort.type0(tSort Sort.type0)(tSort Sort.type0)
   restoration_cache_body restoration_inserted_marker)as[next[st[_ erased]]].
 exists next. split;[exact st|].
 symmetry. exact(lift_erasure_skeleton _ _ erased).
Qed.

(** A constructor field definition aliases its preceding assumption. Both the
    match parameter and field argument contain the restored marker; branch
    caches also contain substituted variables. These are algebraic fixtures. *)
Definition restoration_iota_fields : context :=
 [vdef restoration_name Sort.type0 (tRel 0) (tRel 1);
  vass restoration_name Sort.type0 (tRel 0)].
Definition restoration_iota_ctor := nested_test_ctor restoration_iota_fields.
Definition restoration_iota_body := nested_test_body nested_test_params [restoration_iota_ctor].
Definition restoration_iota_block := nested_test_block nested_test_params restoration_iota_body.
Definition restoration_iota_predicate : predicate term :=
 {|puinst:=[];psort:=Sort.type0;pparams:=[restoration_inserted_marker];
   pindices:=[];pcontext:=[];preturn:=tSort Sort.type0|}.
Definition restoration_iota_branch : branch term :=
 {|bcontext:=restoration_iota_fields;bbody:=restoration_cache_body|}.
Example restoration_iota_field_let_equation:
 annotation_skeleton(nested_restore_marker restoration_marker restoration_owner [tRel 0]
   (positivity_iota_red restoration_owner restoration_iota_block restoration_iota_ctor 1
     restoration_iota_predicate [restoration_inserted_marker;restoration_inserted_marker]
     restoration_iota_branch))=
 annotation_skeleton(positivity_iota_red restoration_owner restoration_iota_block restoration_iota_ctor 1
   (nested_restored_predicate restoration_marker restoration_owner [tRel 0] restoration_iota_predicate)
   (map(nested_restore_marker restoration_marker restoration_owner [tRel 0])
     [restoration_inserted_marker;restoration_inserted_marker])
   (nested_restored_branch restoration_marker restoration_owner [tRel 0] restoration_iota_branch)).
Proof. apply nested_restored_iota;reflexivity. Qed.
Example restoration_iota_field_let_computes:
 annotation_skeleton(nested_restore_marker restoration_marker restoration_owner [tRel 0]
   (positivity_iota_red restoration_owner restoration_iota_block restoration_iota_ctor 1
     restoration_iota_predicate [restoration_inserted_marker;restoration_inserted_marker]
     restoration_iota_branch))=
 annotation_skeleton(tApp restoration_name Sort.type0 Sort.type0 (tSort Sort.type0)(tSort Sort.type0)
   (tInd restoration_owner [] [tRel 0])(tInd restoration_owner [] [tRel 0])).
Proof. apply eqb_eq;vm_compute;reflexivity. Qed.

Definition restoration_inner_marker:=mkInd (MPfile [],"restoration_inner_marker"%bs)0.
Definition restoration_inner_owner:=mkInd (MPfile [],"restoration_inner_owner"%bs)0.
Example restoration_stack_parameters_contain_older_marker:
 nested_restore_markers
  [{|restoration_marker_head:=restoration_marker;restoration_owner_head:=restoration_owner;
     restoration_omitted_parameters:=[tRel 0]|};
   {|restoration_marker_head:=restoration_inner_marker;restoration_owner_head:=restoration_inner_owner;
     restoration_omitted_parameters:=[restoration_inserted_marker]|}]
  (tInd restoration_inner_marker [] [])=
 tInd restoration_inner_owner [] [tInd restoration_owner [] [tRel 0]].
Proof. reflexivity. Qed.

(** A new opening substitutes an older marker beneath a binder and into
    application caches. Moving the older restoration onto the actual parameter
    preserves the computational representative even though those caches differ. *)
Definition restoration_opening_older :=
 [{|restoration_marker_head:=restoration_marker;restoration_owner_head:=restoration_owner;
    restoration_omitted_parameters:=[tRel 0]|}].
Definition restoration_opening_output :=
 tProd restoration_name Sort.type0 Sort.type0 (tRel 0)
  (tApp restoration_name Sort.type0 Sort.type0 (tRel 1)(tRel 1)
    (tInd restoration_inner_marker [] [tRel 0])(tRel 1)).
Definition restoration_opening_restored :=
 nested_restore_markers restoration_opening_older
  (nested_restore_marker restoration_inner_marker restoration_inner_owner [restoration_inserted_marker]
    (nested_constructor_instance [] [restoration_inserted_marker]restoration_opening_output)).
Definition restoration_opening_representative :=
 nested_constructor_instance []
  (map(nested_restore_markers restoration_opening_older)[restoration_inserted_marker])
  (nested_restore_marker restoration_inner_marker restoration_inner_owner [tRel 0]restoration_opening_output).
Example restoration_opening_representative_skeleton:
 annotation_skeleton restoration_opening_restored=annotation_skeleton restoration_opening_representative.
Proof. apply eqb_eq;vm_compute;reflexivity. Qed.
Example restoration_opening_representative_caches_differ:
 restoration_opening_restored<>restoration_opening_representative.
Proof.
 intro same.
 assert(test:eqb restoration_opening_restored restoration_opening_representative=false)
   by(vm_compute;reflexivity).
 rw same eqb_refl in test. discriminate.
Qed.
