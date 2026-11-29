(* Distributed under the terms of the MIT license. *)
(** Boolean result families must be present as completed, validated blocks. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNatRegistration PCUICNatLiteralShape.
From MetaRocq.Template Require Import Ast TemplateNatRegistration.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICNatRegistrationBridge
 PCUICNatLiteralViewBridge.

Definition template_boolean_literal_type declarations ind :=
 if Nat.eqb ind.(inductive_ind) 0 then
 match literal_lookup declarations ind.(inductive_mind) with
 | Some (Ast.Env.InductiveDecl raw) =>
   if template_literal_shapeb LiteralBool raw then Some (Ast.tInd ind []) else None
 | _ => None
 end else None.

Lemma template_boolean_literal_type_metadata Σ declarations key {result} :
 trans_global_decls Σ.(PCUICEnvironment.declarations) = Some declarations ->
 template_boolean_literal_type declarations (mkInd key 0) = Some result ->
 ∥ ∑ md, ProofProduct (lookup_env Σ key = Some (PCUICEnvironment.InductiveDecl md))
   (literal_block_view LiteralBool key md) ∥.
Proof.
 intros translated checked. unfold template_boolean_literal_type in checked;cbn in checked.
 destruct (literal_lookup declarations key) as [[constant|raw]|] eqn:found;try discriminate checked.
 destruct (template_literal_shapeb LiteralBool raw) eqn:valid;try discriminate checked.
 destruct (literal_lookup_erasure_inverse _ _ _ _ translated found)
  as [[constant|md] [lookup converted]];try discriminate converted.
 cbn [trans_global_decl] in converted.
 destruct (trans_minductive_body key md) as [block|] eqn:erased;try discriminate converted.
 injection converted as same;subst block.
 apply sq;exists md;split;[exact lookup|].
 exact (literal_block_view_recover LiteralBool key md raw I erased valid).
Qed.

Lemma template_boolean_literal_type_complete Σ declarations key md
 (view : literal_block_view LiteralBool key md) :
 trans_global_decls Σ.(PCUICEnvironment.declarations) = Some declarations ->
 lookup_env Σ key = Some (PCUICEnvironment.InductiveDecl md) ->
 template_boolean_literal_type declarations (mkInd key 0) = Some (Ast.tInd (mkInd key 0) []).
Proof.
 intros translated found.
 assert (shape : PCUICLiteralRegistration.shape LiteralBool key md).
 { destruct view as [body zero next bodies header constructors empty next_empty].
   exists body,zero,next;exact (conj bodies (conj header (conj constructors (conj empty (unbox next_empty))))). }
 destruct (translated_literal_shape _ _ _ shape) as [raw [erased valid]].
 destruct (literal_lookup_erasure _ _ _ _ translated found) as [decl [lookup converted]].
 cbn [trans_global_decl] in converted;rewrite erased in converted;injection converted as <-.
 unfold template_boolean_literal_type;cbn [inductive_ind inductive_mind Nat.eqb];rewrite lookup.
 apply template_literal_shape_spec in valid;rewrite valid;reflexivity.
Qed.
