(* Distributed under the terms of the MIT license. *)
(** Requested names are resolved against completed Template prefixes. The
    successor field is open over its singleton block, hence [tRel 0]. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Export NatRegistration.
From MetaRocq.Template Require Import Ast.
Module E := Ast.Env.
Import LiteralMetadata.

Definition template_literal_headerb (md : E.mutual_inductive_body) (b : E.one_inductive_body) :=
 (match md.(E.ind_finite) with CoFinite => false | _ => true end) &&
 Nat.eqb md.(E.ind_npars) 0 && nilb md.(E.ind_params) &&
 universe_freeb md.(E.ind_universes) &&
 (match md.(E.ind_variance) with None => true | Some _ => false end) &&
 nilb b.(E.ind_indices) && eqb b.(E.ind_sort) Sort.type1 &&
 eqb b.(E.ind_relevance) Relevant && nilb b.(E.ind_projs).
Definition template_literal_header (md : E.mutual_inductive_body) (b : E.one_inductive_body) :=
 md.(E.ind_finite) <> CoFinite /\ md.(E.ind_npars) = 0 /\ md.(E.ind_params) = [] /\
 universe_free md.(E.ind_universes) /\ md.(E.ind_variance) = None /\
 b.(E.ind_indices) = [] /\ b.(E.ind_sort) = Sort.type1 /\
 b.(E.ind_relevance) = Relevant /\ b.(E.ind_projs) = [].
Lemma template_literal_header_spec md b :
 template_literal_headerb md b = true <-> template_literal_header md b.
Proof.
 unfold template_literal_headerb,template_literal_header.
 rw !Bool.andb_true_iff !nilb_spec universe_free_spec !equality_test_spec Nat.eqb_eq.
 destruct md.(E.ind_finite),md.(E.ind_variance);cbn;intuition congruence.
Qed.
Definition template_literal_nullaryb (c : E.constructor_body) := nilb c.(E.cstr_args) && nilb c.(E.cstr_indices).
Definition template_literal_nullary (c : E.constructor_body) := c.(E.cstr_args) = [] /\ c.(E.cstr_indices) = [].
Lemma template_literal_nullary_spec c : template_literal_nullaryb c = true <-> template_literal_nullary c.
Proof. unfold template_literal_nullaryb,template_literal_nullary. rw Bool.andb_true_iff !nilb_spec. reflexivity. Qed.
Definition template_literal_selfb (t : Ast.term) :=
 match t with Ast.tRel n => Nat.eqb n 0 | _ => false end.
Lemma template_literal_self_spec t : template_literal_selfb t = true <-> t = Ast.tRel 0.
Proof.
 destruct t;cbn [template_literal_selfb];try (split;congruence).
 rw Nat.eqb_eq. split;congruence.
Qed.
Definition template_literal_successorb (c : E.constructor_body) :=
 nilb c.(E.cstr_indices) &&
 match c.(E.cstr_args) with
 | [d] => match d.(TemplateBasicAst.decl_body) with
   | None => template_literal_selfb d.(TemplateBasicAst.decl_type)
   | Some _ => false end
 | _ => false end.
Definition template_literal_successor (c : E.constructor_body) :=
 c.(E.cstr_indices) = [] /\ exists d,
 c.(E.cstr_args) = [d] /\ d.(TemplateBasicAst.decl_body) = None /\
 d.(TemplateBasicAst.decl_type) = Ast.tRel 0.
Lemma template_literal_successor_spec c : template_literal_successorb c = true <-> template_literal_successor c.
Proof.
 unfold template_literal_successorb,template_literal_successor. rw Bool.andb_true_iff nilb_spec.
 destruct c.(E.cstr_args) as [|d [|e rest]] eqn:args;cbn.
 - split;[intros [_ bad];discriminate bad|intros [_ [x [bad _]]];discriminate bad].
 - destruct d.(TemplateBasicAst.decl_body) eqn:body;cbn.
   + split;[intros [_ bad];discriminate bad|intros [_ [x [same [bad _]]]];injection same as <-;congruence].
   + rw template_literal_self_spec. split;[intros [indices ty];split;[exact indices|exists d;auto]|].
     intros [indices [x [same [_ ty]]]]. injection same as <-. auto.
 - split;[intros [_ bad];discriminate bad|intros [_ [x [bad _]]];discriminate bad].
Qed.

Definition template_literal_shapeb (kind : literal_kind) (md : E.mutual_inductive_body) :=
 match md.(E.ind_bodies) with
 | [b] => template_literal_headerb md b &&
   match b.(E.ind_ctors) with
   | [c0;c1] => template_literal_nullaryb c0 &&
       match kind with LiteralNat => template_literal_successorb c1 | LiteralBool => template_literal_nullaryb c1 end
   | _ => false end
 | _ => false end.
Definition template_literal_shape kind md := exists b c0 c1,
 md.(E.ind_bodies) = [b] /\ template_literal_header md b /\ b.(E.ind_ctors) = [c0;c1] /\ template_literal_nullary c0 /\
 match kind with LiteralNat => template_literal_successor c1 | LiteralBool => template_literal_nullary c1 end.
Lemma template_literal_shape_spec kind md : template_literal_shapeb kind md = true <-> template_literal_shape kind md.
Proof.
 unfold template_literal_shapeb,template_literal_shape.
 destruct md.(E.ind_bodies) as [|b [|b' rest]] eqn:bodies;cbn.
 - split;[discriminate|intros [x [y [z [bad _]]]];discriminate bad].
 - rw Bool.andb_true_iff template_literal_header_spec.
   destruct b.(E.ind_ctors) as [|c0 [|c1 [|c2 cs]]] eqn:ctors;cbn.
   all: try (split;[intros [_ bad];discriminate bad|intros [x [y [z [same [_ [bad _]]]]]];injection same as <-;congruence]).
   rw Bool.andb_true_iff template_literal_nullary_spec.
   destruct kind;rw ?template_literal_successor_spec ?template_literal_nullary_spec;split.
   all: try solve [intros [h [zero succ]];exists b,c0,c1;split;[reflexivity|];split;[exact h|];split;[exact ctors|];exact (conj zero succ)].
   all: intros [x [y [z [same [h [same' [zero succ]]]]]]];injection same as same_body;subst x;rw ctors in same';injection same' as first second;subst y z;exact (conj h (conj zero succ)).
 - split;[discriminate|intros [x [y [z [bad _]]]];discriminate bad].
Qed.


Fixpoint literal_lookup (ds : E.global_declarations) name : option E.global_decl :=
 match ds with [] => None | (key,d)::rest => if eqb name key then Some d else literal_lookup rest name end.
Definition template_literal_resolve ds requests kind : option kername :=
 match requested requests kind with
 | None => None
 | Some key => match literal_lookup ds key with
   | Some (E.InductiveDecl md) => if template_literal_shapeb kind md then Some key else None
   | _ => None end
 end.
Definition template_literal_active ds requests :=
 {| requested_nat := template_literal_resolve ds requests LiteralNat;
    requested_bool := template_literal_resolve ds requests LiteralBool |}.
Definition template_literal_completed ds requests := forall kind key,
 requested requests kind = Some key -> exists md,
 literal_lookup ds key = Some (E.InductiveDecl md) /\ template_literal_shape kind md.

(** Validate only requests matching this completed declaration. A request for
    a later block remains pending. *)
Definition template_literal_declarationb requests key md :=
 forallb (fun kind => match requested requests kind with
 | Some name => if eqb name key then template_literal_shapeb kind md else true
 | None => true end) [LiteralNat;LiteralBool].
Lemma template_literal_declaration_spec requests key md :
 template_literal_declarationb requests key md = true <->
 forall kind, requested requests kind = Some key -> template_literal_shape kind md.
Proof.
 unfold template_literal_declarationb. rw forallb_forall.
 split.
 - intros valid kind req. specialize (valid kind (ltac:(destruct kind;cbn;auto))).
   rw req in valid. destruct (eqb_spec key key);[now apply template_literal_shape_spec|congruence].
 - intros valid kind present. destruct (requested requests kind) as [name|] eqn:req;[|reflexivity].
   destruct (eqb_spec name key);[subst name;apply template_literal_shape_spec;exact (valid kind req)|reflexivity].
Qed.
Lemma no_literal_requests_accepts key md :
 template_literal_declarationb no_literal_requests key md = true.
Proof. reflexivity. Qed.

Lemma template_literal_resolve_spec ds r kind kn : template_literal_resolve ds r kind = Some kn <->
 requested r kind = Some kn /\ exists md, literal_lookup ds kn = Some (E.InductiveDecl md) /\ template_literal_shape kind md.
Proof.
 unfold template_literal_resolve. destruct (requested r kind) as [name|] eqn:req;[|split;intros bad;[discriminate|destruct bad;discriminate]].
 destruct (literal_lookup ds name) as [[c|md]|] eqn:found;
 try (split;[discriminate|intros [same [m [bad _]]];injection same as <-;congruence]).
 destruct (template_literal_shapeb kind md) eqn:checked;split.
 - intros same;injection same as <-. split;[reflexivity|exists md;split;[exact found|now apply template_literal_shape_spec]].
 - intros [same _];exact same.
 - discriminate.
 - intros [same [m [same' valid]]]. injection same as <-. rw found in same'. injection same' as <-.
   apply template_literal_shape_spec in valid. congruence.
Qed.

Lemma template_literal_active_completed ds r : template_literal_completed ds (template_literal_active ds r).
Proof.
 intros kind kn registered. destruct kind;cbn [template_literal_active requested] in registered;
 apply template_literal_resolve_spec in registered;exact (proj2 registered).
Qed.


Definition template_literal_requestsb ds requests :=
 forallb (fun kind => match requested requests kind with
 | None => true
 | Some key => match literal_lookup ds key with
   | Some (E.InductiveDecl md) => template_literal_shapeb kind md
   | _ => false end
 end) [LiteralNat;LiteralBool].
Lemma template_literal_requests_spec ds requests :
 template_literal_requestsb ds requests = true <-> template_literal_completed ds requests.
Proof.
 unfold template_literal_requestsb,template_literal_completed. rw forallb_forall.
 split.
 - intros valid kind key req. specialize (valid kind (ltac:(destruct kind;cbn;auto))).
   rw req in valid. destruct (literal_lookup ds key) as [[c|md]|] eqn:found;try discriminate.
   exists md. split;[reflexivity|now apply template_literal_shape_spec].
 - intros valid kind present. destruct (requested requests kind) as [key|] eqn:req;[|reflexivity].
   destruct (valid _ _ req) as [md [found good]]. rw found. now apply template_literal_shape_spec.
Qed.
Lemma literal_lookup_same ds key d : literal_lookup ((key,d)::ds) key = Some d.
Proof. cbn [literal_lookup]. destruct (eqb_spec key key);congruence. Qed.
Lemma literal_lookup_other ds key d name : name <> key ->
 literal_lookup ((key,d)::ds) name = literal_lookup ds name.
Proof. intros different. cbn [literal_lookup]. destruct (eqb_spec name key);congruence. Qed.
Lemma template_literal_install_activates ds requests kind key md :
 requested requests kind = Some key -> template_literal_shape kind md ->
 template_literal_resolve ((key,E.InductiveDecl md)::ds) requests kind = Some key.
Proof.
 intros req good. apply template_literal_resolve_spec. split;[exact req|].
 exists md;split;[apply literal_lookup_same|exact good].
Qed.
Lemma template_literal_resolve_added ds requests kind key d name :
 literal_lookup ds key = None -> template_literal_resolve ds requests kind = Some name ->
 template_literal_resolve ((key,d)::ds) requests kind = Some name.
Proof.
 intros fresh ready. apply template_literal_resolve_spec in ready.
 destruct ready as [req [md [found good]]]. apply template_literal_resolve_spec.
 split;[exact req|]. exists md;split;[|exact good].
 assert (different : name <> key) by (intros same;subst;congruence).
 rw (literal_lookup_other _ _ _ _ different). exact found.
Qed.
Lemma template_literal_no_requests ds : template_literal_requestsb ds no_literal_requests = true.
Proof. reflexivity. Qed.

Lemma template_literal_completed_resolve ds r kind : template_literal_completed ds r ->
 template_literal_resolve ds r kind = requested r kind.
Proof.
 intros valid. destruct (requested r kind) as [name|] eqn:req.
 - apply template_literal_resolve_spec. split;[exact req|exact (valid _ _ req)].
 - unfold template_literal_resolve. now rw req.
Qed.
Lemma template_literal_completed_active ds r : template_literal_completed ds r ->
 template_literal_active ds r = r.
Proof.
 intros valid. destruct r as [nat bool]. unfold template_literal_active.
 f_equal;apply template_literal_completed_resolve;exact valid.
Qed.
Lemma template_literal_completed_iff_active ds r : template_literal_completed ds r <->
 template_literal_active ds r = r.
Proof.
 split;[apply template_literal_completed_active|]. intros same.
 rw -same. apply template_literal_active_completed.
Qed.
Lemma template_literal_shapes_disjoint md :
 template_literal_shape LiteralNat md -> template_literal_shape LiteralBool md -> False.
Proof.
 intros nat bool.
 destruct nat as (b & c0 & c1 & bodies & h & ctors & zero & indices & d & args & body & ty).
 destruct bool as (b' & c0' & c1' & bodies' & h' & ctors' & zero' & empty & indices').
 rw bodies in bodies'. injection bodies' as same_body. subst b'.
 rw ctors in ctors'. injection ctors' as same0 same1. subst c0' c1'. congruence.
Qed.
