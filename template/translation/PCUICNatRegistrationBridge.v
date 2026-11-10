(* Distributed under the terms of the MIT license. *)
(** Erasure of completed PCUIC Nat/Bool declarations validates their Template
    counterparts. This direction does not invert erased typing annotations. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNatRegistration.
From MetaRocq.Template Require Import Ast TemplateNatRegistration.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
Module LR := PCUICLiteralRegistration.

Lemma literal_abstract_instance_empty u : LiteralMetadata.universe_free u ->
 Instance.of_level_instance (abstract_instance u) = [].
Proof.
 destruct u as [|[ns cs]];[reflexivity|]. intros [same empty]. subst ns. reflexivity.
Qed.

Lemma translated_literal_shape kind key md : LR.shape kind key md ->
 exists raw, trans_minductive_body key md = Some raw /\ template_literal_shape kind raw.
Proof.
 intros (b & c0 & c1 & bodies & hdr & ctors & zero & tail).
 destruct hdr as (finite & npars & params & univs & variance & indices & sort & relevant & complete & projs).
 pose proof (literal_abstract_instance_empty _ univs) as instance.
 destruct b.(PE.ind_kelim) as [elim|] eqn:kelim;[|congruence].
 unfold trans_minductive_body. rw bodies params. cbn [map length]. rw instance.
 unfold trans_one_ind_body. rw kelim. cbn [option_map map_option_out].
 eexists;split;[reflexivity|].
 unfold template_literal_shape. do 3 eexists. split;[reflexivity|].
 split.
 - unfold template_literal_header;cbn.
   rw ?npars ?variance ?indices ?sort ?relevant ?projs.
   repeat split;try assumption;try reflexivity.
 - split;[cbn;rw ctors;reflexivity|]. split.
   + destruct zero as [args ids]. unfold template_literal_nullary.
     unfold PCUICToTemplate.trans_constructor_body;cbn. rw args ids. split;reflexivity.
   + destruct kind.
     * destruct tail as [ids [d [args [body ty]]]].
       unfold template_literal_successor. unfold PCUICToTemplate.trans_constructor_body;cbn. rw ids args.
       cbn [abstract_block_context trans_local mapi map trans_decl].
       split;[reflexivity|]. eexists;split;[reflexivity|].
       cbn. rw body ty.
       change ((@None Ast.term) = None /\ abstract_inductive_block key 1 0 []
         (Ast.tInd (mkInd key 0) []) = Ast.tRel 0).
       split;[reflexivity|]. cbn [abstract_inductive_block inductive_mind inductive_ind].
       rw !eqb_refl. reflexivity.
     * destruct tail as [args ids]. unfold template_literal_nullary.
       unfold PCUICToTemplate.trans_constructor_body;cbn. rw args ids. split;reflexivity.
Qed.

Lemma literal_lookup_erasure ds raw key d :
 trans_global_decls ds = Some raw -> PE.lookup_global ds key = Some d ->
 exists rd, literal_lookup raw key = Some rd /\ trans_global_decl key d = Some rd.
Proof.
 revert raw. induction ds as [|[name decl] rest ih];intros raw translated found;[discriminate found|].
 unfold trans_global_decls in translated. cbn [map fst snd map_option_out] in translated.
 destruct (trans_global_decl name decl) as [rd|] eqn:converted;[|discriminate].
 destruct (map_option_out _) as [rr|] eqn:tail;[|discriminate].
 injection translated as <-. cbn [PE.lookup_global fst snd] in found.
 destruct (eqb_spec key name) as [same|different].
 - subst name. destruct (eqb_spec key key);[|congruence].
   injection found as <-. exists rd;split;[apply literal_lookup_same|exact converted].
 - destruct (eqb_spec name key);[congruence|].
   destruct (ih _ tail found) as [result [lookup erased]].
   exists result;split;[|exact erased]. rw (literal_lookup_other _ _ _ _ different). exact lookup.
Qed.

Lemma translated_literal_registry Σ raw requests :
 trans_global_decls Σ.(PE.declarations) = Some raw -> LR.completed Σ requests ->
 template_literal_completed raw requests.
Proof.
 intros translated valid kind key req.
 destruct (valid _ _ req) as [md [found good]].
 destruct (translated_literal_shape _ _ _ good) as [rmd [erased shape]].
 destruct (literal_lookup_erasure _ _ _ _ translated found) as [rd [lookup converted]].
 cbn [trans_global_decl] in converted. rw erased in converted.
 injection converted as <-. exists rmd;split;assumption.
Qed.

Lemma literal_lookup_erasure_inverse ds raw key rd :
 trans_global_decls ds = Some raw -> literal_lookup raw key = Some rd ->
 exists d, PE.lookup_global ds key = Some d /\ trans_global_decl key d = Some rd.
Proof.
 revert raw. induction ds as [|[name decl] rest ih];intros raw translated found.
 - cbn [trans_global_decls map_option_out] in translated. injection translated as <-. discriminate found.
 - unfold trans_global_decls in translated. cbn [map fst snd map_option_out] in translated.
   destruct (trans_global_decl name decl) as [converted|] eqn:head;[|discriminate].
   destruct (map_option_out _) as [rr|] eqn:tail;[|discriminate].
   injection translated as <-. destruct (eqb_spec key name) as [same|different].
   + subst name. rw literal_lookup_same in found. injection found as <-.
     exists decl;split;[|exact head]. cbn [PE.lookup_global fst snd].
     destruct (eqb_spec key key);congruence.
   + rw (literal_lookup_other _ _ _ _ different) in found.
     destruct (ih _ tail found) as [d [lookup erased]]. exists d;split;[|exact erased].
     cbn [PE.lookup_global fst snd]. destruct (eqb_spec key name);[congruence|exact lookup].
Qed.

(** This records the actual PCUIC declaration underlying each accepted raw
    registration. Its exact syntax need not satisfy [LR.shape], because
    explicit universe lifts are erased. Typing is supplied by the checker
    for the surrounding PCUIC environment, rather than assumed from shape. *)
Definition erased_literal_registry (Σ : PE.global_env) requests : Prop :=
 forall kind key, requested requests kind = Some key ->
 exists md raw,
   PE.lookup_env Σ key = Some (PE.InductiveDecl md) /\
   trans_minductive_body key md = Some raw /\ template_literal_shape kind raw.

Lemma represented_literal_registry Σ raw requests :
 trans_global_decls Σ.(PE.declarations) = Some raw ->
 template_literal_completed raw requests -> erased_literal_registry Σ requests.
Proof.
 intros translated completed kind key req.
 destruct (completed _ _ req) as [md [found shape]].
 destruct (literal_lookup_erasure_inverse _ _ _ _ translated found)
   as [[constant|original] [lookup converted]].
 - discriminate converted.
 - cbn [trans_global_decl] in converted.
   destruct (trans_minductive_body key original) as [result|] eqn:erased;[|discriminate].
   injection converted as same. subst result. exists original,md. auto.
Qed.
