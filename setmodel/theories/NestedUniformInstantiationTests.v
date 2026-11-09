(* Distributed under the terms of the MIT license. *)
(** Generic instances retain variable suffixes and specialize their dependent
    types. These are substitution regressions, not typing certificates. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedUniformInstantiation NestedMutualSyntaxTests.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Definition nui_source := tInd (mkInd nm_target 0) [] [tRel 0].
Definition nui_actual := [nm_tree;tSort Sort.type0].
Example nui_suffix_stays_variable :
 nested_uniform_instance [] 1 nui_actual nui_source = nui_source.
Proof. reflexivity. Qed.
Example nui_other_suffix_same_generic_instance :
 nested_uniform_instance [] 1 [nm_tree;nm_term] nui_source =
 nested_uniform_instance [] 1 nui_actual nui_source.
Proof. apply nested_uniform_instance_suffix_independent; reflexivity. Qed.
Example nui_recover_supplied_suffix :
 subst [tSort Sort.type0] 0 (nested_uniform_instance [] 1 nui_actual nui_source) =
 tInd (mkInd nm_target 0) [] [tSort Sort.type0].
Proof. reflexivity. Qed.
Example nui_complete_instance :
 subst [tSort Sort.type0] 0 (nested_uniform_instance [] 1 nui_actual nui_source) =
 nested_constructor_instance [] nui_actual nui_source.
Proof. apply (nested_uniform_instance_complete [] 1 nui_actual nui_source). Qed.
Definition nui_parameters :=
 [vass nm_name Sort.type0 (tRel 0); vass nm_name Sort.type1 (tSort Sort.type0)].
Example nui_residual_parameter_type :
 map decl_type (nested_uniform_context [] 1 [nm_type;nm_term] nui_parameters) = [nm_type].
Proof. reflexivity. Qed.
Example nui_residual_parameter_count :
 #|nested_uniform_context [] 1 [nm_type;nm_term] nui_parameters| = 1.
Proof. reflexivity. Qed.
Example nui_full_prefix_context_empty :
 nested_uniform_context [] 2 [nm_type;nm_term] nui_parameters = [].
Proof. reflexivity. Qed.

Example nui_generic_source_scoped :
 closedn 1 (nested_uniform_source 1 nui_parameters Sort.type0 nui_source).
Proof. apply nested_uniform_source_scoped; [cbn; lia|reflexivity|reflexivity]. Qed.
Example nui_generic_telescope_instance :
 nested_constructor_instance [] [nm_type]
   (nested_uniform_source 1 nui_parameters Sort.type0 nui_source) =
 it_mkProd_or_LetIn (nested_uniform_context [] 1 [nm_type;nm_term] nui_parameters)
   (subst_instance [] Sort.type0)
   (nested_uniform_instance [] 1 [nm_type;nm_term] nui_source).
Proof. apply (nested_uniform_source_instance [] 1 [nm_type;nm_term] nui_parameters Sort.type0 nui_source). reflexivity. Qed.
