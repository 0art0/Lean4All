(* Distributed under the terms of the MIT license. *)
(** A parameterized box supplies a nonempty erased prefix. The signature test
    discharges every bound and injectivity obligation; no PCUIC translation
    typing or global source-model correspondence is assumed by these tests. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedConstructorErasure
 NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualSyntaxTests.
From Stdlib Require Import ssreflect.
Module ModelNestedConstructorErasureTests (Import Z : IZFU).
Include ModelNestedConstructorErasure.ModelNestedConstructorErasure Z.
Import W L.
Set Default Goal Selector "!".
Definition nce_box_body := nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view.
Example nce_box_source_constructor (A x : ZFSet) (v : valuation) :
 erased_constructor_value 1 0 [A;x] ≡
 ctor_sem nmd_parameter_block nce_box_body 0 [] v [A;x].
Proof.
 exact (erased_constructor_sem nmd_parameter_block nce_box_body 0 [] v [A] [A] [x] eq_refl eq_refl).
Qed.
Example nce_box_branch_values A x :
 ([A] ++ branch_bs nce_box_body 1 (erased_constructor_value 1 0 [A;x])) ≡ [A;x].
Proof. exact (erased_branch_values nce_box_body 0 [A] [x] eq_refl). Qed.
Example nce_box_branch_restores_captured_type g v env A x :
 interp g v (tenv g v [nested_binder_decl nmd_parameter; vass nm_name Sort.type0 (tRel 0)] env
   ([A] ++ branch_bs nce_box_body 1 (erased_constructor_value 1 0 [A;x]))) (tRel 1) ≡ A.
Proof.
 exact (erased_branch_interpretation g v [nested_binder_decl nmd_parameter]
   [vass nm_name Sort.type0 (tRel 0)] env nce_box_body 0 [A] [x] (tRel 1) eq_refl eq_refl).
Qed.
Example nce_box_branch_restores_field g v env A x :
 interp g v (tenv g v [nested_binder_decl nmd_parameter; vass nm_name Sort.type0 (tRel 0)] env
   ([A] ++ branch_bs nce_box_body 1 (erased_constructor_value 1 0 [A;x]))) (tRel 0) ≡ x.
Proof.
 exact (erased_branch_interpretation g v [nested_binder_decl nmd_parameter]
   [vass nm_name Sort.type0 (tRel 0)] env nce_box_body 0 [A] [x] (tRel 0) eq_refl eq_refl).
Qed.
Example nce_capture_cannot_be_ignored_by_standard_encoding A :
 ctor_val nce_box_body 0 [A] ≡ ctor_val nce_box_body 0 [] -> FalseS.
Proof. exact (retained_capture_changes_value 0 A). Qed.
Example nce_same_family_recovers_capture A B x y :
 captured_family_index [A] ∅ ≡ captured_family_index [B] ∅ ->
 erased_constructor_value 1 0 [A;x] ≡ erased_constructor_value 1 0 [B;y] -> [A;x] ≡ [B;y].
Proof.
 intros family values. exact (sndS (erased_constructor_recovers [A] [B] ∅ ∅ 0 0 [x] [y]
   (eqS_refl _) (eqS_refl _) family values)).
Qed.

Theorem nce_erased_box_set_model n A : A ∈ 𝕍 n ->
 exS ZFSet (fun B => B ∈ 𝕍 n ∧ forall x, x ∈ A -> ⟨tag 0; enc [x]⟩ ∈ B).
Proof.
 intro smallA.
 assert (kind_small : forall c, c ∈ setSingl A -> c ∈ 𝕍 n).
 { intros c hc. apply inSetSingl in hc. exact (transpS (fun c => c ∈ 𝕍 n) (sym hc) smallA). }
 pose proof (erased_specialized_signature_set_model
   (setSingl A) (fun _ => true) (fun c => captured_family_index [c] ∅) (fun c => c)
   (fun _ => 0) (fun _ _ _ => ∅) (fun _ _ _ _ => false) (fun _ _ _ _ => ∅)
   (fun _ => 0) (fun c _ => [c]) (fun _ _ => ∅) (fun _ nr _ => [nr])
   (fun _ => 1) (fun _ _ => 1) n
   ltac:(apply setSingl_sorting, smallA)
   kind_small
   ltac:(intros c p nr hc hp; cbn in hp; lia)
   ltac:(intros; reflexivity)
   ltac:(intros; reflexivity)
   ltac:(intros; reflexivity)
   ltac:(intros; reflexivity)
   ltac:(intros c nr h hc hnr hh; split; [exact (ZFuniv_trans n nr c hnr (kind_small c hc))|exact ttS])
   ltac:(intros c c' nr nr' h h' hc hc' family hnr hnr' hh hh' same;
     pose proof (sndS (pair_inj _ _ _ _ same)) as encoded;
     pose proof (enc_inj [c;nr] [c';nr'] eq_refl encoded) as values;
     split; [exact (fequal (fun xs => nth 0 xs ∅) values)|];
     split; [exact (fequal (fun xs => nth 1 xs ∅) values)|];
     intros p d impossible; cbn in impossible; lia)) as model.
 destruct model as [Main [Container [main_small [copy_small [main [container closure]]]]]].
 exists (Container (captured_family_index [A] ∅)). split; [apply copy_small|].
 intros x hx. assert (self : A ∈ setSingl A) by (apply inSetSingl; reflexivity).
 exact (closure A x (fun _ _ => ∅) self hx
   ltac:(intros p d impossible; cbn in impossible; lia)).
Qed.
Example nce_shared_parameter_erasure A B C x :
 erased_constructor_value 1 0 [C;x] ≡ erased_constructor_value 3 0 [A;B;C;x].
Proof. exact (erased_constructor_shared_parameters 2 3 0 [A;B;C;x] ltac:(lia)). Qed.
End ModelNestedConstructorErasureTests.
