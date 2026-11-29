(* Distributed under the terms of the MIT license. *)
(** Requested literal registrations and registrations usable in a completed
    prefix are different objects. This module derives usable names from the
    actual declaration lookup, never from an unverified input flag. *)
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Environment Reflect.

Local Unset Allow StrictProp.

Inductive literal_kind := LiteralNat | LiteralBool.
Record literal_requests := {
  requested_nat : option kername;
  requested_bool : option kername }.
Definition no_literal_requests := {| requested_nat := None; requested_bool := None |}.
Definition requested (r : literal_requests) (k : literal_kind) :=
  match k with LiteralNat => requested_nat r | LiteralBool => requested_bool r end.

Module LiteralMetadata.
Lemma equality_test_spec {A} `{ReflectEq A} (x y : A) :
 eqb x y = true <-> x = y.
Proof. destruct (eqb_spec x y);cbn;intuition congruence. Qed.

Definition nilb {A} (xs : list A) := match xs with [] => true | _ => false end.
Lemma nilb_spec {A} (xs : list A) : nilb xs = true <-> xs = [].
Proof. destruct xs;cbn;split;congruence. Qed.

Definition universe_freeb u :=
 match u with Monomorphic_ctx => true | Polymorphic_ctx (ns,cs) =>
   nilb ns && UnivConstraintSet.is_empty cs end.
Definition universe_free u :=
 match u with Monomorphic_ctx => True | Polymorphic_ctx (ns,cs) =>
   ns = [] /\ UnivConstraintSet.Empty cs end.
Lemma universe_free_spec u : universe_freeb u = true <-> universe_free u.
Proof.
 destruct u as [|[ns cs]];cbn;[tauto|].
 rw Bool.andb_true_iff nilb_spec UnivConstraintSet.is_empty_spec. reflexivity.
Qed.

End LiteralMetadata.

Module LiteralRegistration (T : Term) (TD : TermDecide T) (E : EnvironmentSig T).
Import T E.
Module TermReflection := TermDecideReflectInstances T TD.
Import TermReflection.

Include LiteralMetadata.

Definition completedb (b : one_inductive_body) :=
 match b.(ind_kelim) with Some _ => true | None => false end.
Definition headerb (md : mutual_inductive_body) (b : one_inductive_body) :=
 (match md.(ind_finite) with CoFinite => false | _ => true end) &&
 Nat.eqb md.(ind_npars) 0 && nilb md.(ind_params) &&
 universe_freeb md.(ind_universes) &&
 (match md.(ind_variance) with None => true | Some _ => false end) &&
 nilb b.(ind_indices) && eqb b.(ind_sort) Sort.type1 &&
 eqb b.(ind_relevance) Relevant && completedb b && nilb b.(ind_projs).
Definition header (md : mutual_inductive_body) (b : one_inductive_body) :=
 md.(ind_finite) <> CoFinite /\ md.(ind_npars) = 0 /\ md.(ind_params) = [] /\
 universe_free md.(ind_universes) /\ md.(ind_variance) = None /\
 b.(ind_indices) = [] /\ b.(ind_sort) = Sort.type1 /\
 b.(ind_relevance) = Relevant /\ b.(ind_kelim) <> None /\ b.(ind_projs) = [].
Lemma header_spec md b : headerb md b = true <-> header md b.
Proof.
 unfold headerb,header,completedb.
 rw !Bool.andb_true_iff !nilb_spec universe_free_spec.
 rw !equality_test_spec Nat.eqb_eq.
 destruct md.(ind_finite),md.(ind_variance),b.(ind_kelim);cbn;intuition congruence.
Qed.

Definition nullaryb (c : constructor_body) := nilb c.(cstr_args) && nilb c.(cstr_indices).
Definition nullary (c : constructor_body) := c.(cstr_args) = [] /\ c.(cstr_indices) = [].
Lemma nullary_spec c : nullaryb c = true <-> nullary c.
Proof. unfold nullaryb,nullary. rw Bool.andb_true_iff !nilb_spec. reflexivity. Qed.

Definition successorb kn (c : constructor_body) :=
 nilb c.(cstr_indices) &&
 match c.(cstr_args) with
 | [d] => match d.(decl_body) with
   | None => eqb d.(decl_type) (tInd (mkInd kn 0) [] [])
   | Some _ => false end
 | _ => false end.
Definition successor kn (c : constructor_body) :=
 c.(cstr_indices) = [] /\ exists d,
 c.(cstr_args) = [d] /\ d.(decl_body) = None /\
 d.(decl_type) = tInd (mkInd kn 0) [] [].
Lemma successor_spec kn c : successorb kn c = true <-> successor kn c.
Proof.
 unfold successorb,successor. rw Bool.andb_true_iff nilb_spec.
 destruct c.(cstr_args) as [|d [|e rest]] eqn:args;cbn.
 - split;[intros [_ bad];discriminate bad|intros [_ [x [bad _]]];discriminate bad].
 - destruct d.(decl_body) eqn:body;cbn.
   + split;[intros [_ bad];discriminate bad|intros [_ [x [same [bad _]]]];injection same as <-;congruence].
   + rw equality_test_spec. split;[intros [indices ty];split;[exact indices|exists d;auto]|].
     intros [indices [x [same [_ ty]]]]. injection same as <-. auto.
 - split;[intros [_ bad];discriminate bad|intros [_ [x [bad _]]];discriminate bad].
Qed.

Definition shapeb (kind : literal_kind) kn (md : mutual_inductive_body) :=
 match md.(ind_bodies) with
 | [b] => headerb md b &&
   match b.(ind_ctors) with
   | [c0;c1] => nullaryb c0 &&
       match kind with LiteralNat => successorb kn c1 | LiteralBool => nullaryb c1 end
   | _ => false end
 | _ => false end.
Definition shape kind kn md := exists b c0 c1,
 md.(ind_bodies) = [b] /\ header md b /\ b.(ind_ctors) = [c0;c1] /\ nullary c0 /\
 match kind with LiteralNat => successor kn c1 | LiteralBool => nullary c1 end.
Lemma shape_spec kind kn md : shapeb kind kn md = true <-> shape kind kn md.
Proof.
 unfold shapeb,shape.
 destruct md.(ind_bodies) as [|b [|b' rest]] eqn:bodies;cbn.
 - split;[discriminate|intros [x [y [z [bad _]]]];discriminate bad].
 - rw Bool.andb_true_iff header_spec.
   destruct b.(ind_ctors) as [|c0 [|c1 [|c2 cs]]] eqn:ctors;cbn.
   all: try (split;[intros [_ bad];discriminate bad|intros [x [y [z [same [_ [bad _]]]]]];injection same as <-;congruence]).
   rw Bool.andb_true_iff nullary_spec.
   destruct kind;rw ?successor_spec ?nullary_spec;split.
   all: try solve [intros [h [zero succ]];exists b,c0,c1;split;[reflexivity|];split;[exact h|];split;[exact ctors|];exact (conj zero succ)].
   all: intros [x [y [z [same [h [same' [zero succ]]]]]]];injection same as same_body;subst x;rw ctors in same';injection same' as first second;subst y z;exact (conj h (conj zero succ)).
 - split;[discriminate|intros [x [y [z [bad _]]]];discriminate bad].
Qed.

Definition resolve (Σ : global_env) (r : literal_requests) kind : option kername :=
 match requested r kind with
 | None => None
 | Some kn => match lookup_env Σ kn with
   | Some (InductiveDecl md) => if shapeb kind kn md then Some kn else None
   | _ => None end
 end.
Definition active Σ r := {| requested_nat := resolve Σ r LiteralNat;
                          requested_bool := resolve Σ r LiteralBool |}.
Definition completed (Σ : global_env) r := forall kind kn,
 requested r kind = Some kn -> exists md,
 lookup_env Σ kn = Some (InductiveDecl md) /\ shape kind kn md.

Lemma resolve_spec Σ r kind kn : resolve Σ r kind = Some kn <->
 requested r kind = Some kn /\ exists md, lookup_env Σ kn = Some (InductiveDecl md) /\ shape kind kn md.
Proof.
 unfold resolve. destruct (requested r kind) as [name|] eqn:req;[|split;intros bad;[discriminate|destruct bad;discriminate]].
 destruct (lookup_env Σ name) as [[c|md]|] eqn:found;
 try (split;[discriminate|intros [same [m [bad _]]];injection same as <-;congruence]).
 destruct (shapeb kind name md) eqn:checked;split.
 - intros same;injection same as <-. split;[reflexivity|exists md;split;[exact found|now apply shape_spec]].
 - intros [same _];exact same.
 - discriminate.
 - intros [same [m [same' valid]]]. injection same as <-. rw found in same'. injection same' as <-.
   apply shape_spec in valid. congruence.
Qed.

Lemma active_completed Σ r : completed Σ (active Σ r).
Proof.
 intros kind kn registered. destruct kind;cbn [active requested] in registered;
 apply resolve_spec in registered;exact (proj2 registered).
Qed.

Lemma completed_available Σ r kind kn : completed Σ r -> requested r kind = Some kn ->
 lookup_env Σ kn <> None.
Proof. intros valid registered. destruct (valid _ _ registered) as [md [found _]]. congruence. Qed.

Lemma lookup_added_other Σ key d name : name <> key ->
 lookup_env (add_global_decl Σ (key,d)) name = lookup_env Σ name.
Proof. intros different. unfold lookup_env,add_global_decl. cbn [declarations lookup_global fst snd]. destruct (eqb_spec name key);congruence. Qed.

Lemma completed_arities_env Σ u r key md : completed Σ r ->
 (forall kind name, requested r kind = Some name -> name <> key) ->
 completed (arities_env (Σ,u) key md).1 r.
Proof.
 intros valid different kind name registered.
 destruct (valid _ _ registered) as [body [found good]]. exists body;split;[|exact good].
 unfold arities_env;cbn [fst]. rw (lookup_added_other _ _ _ _ (different _ _ registered)). exact found.
Qed.

Lemma completed_arities_env_fresh Σ u r key md : completed Σ r ->
 lookup_env Σ key = None ->
 completed (arities_env (Σ,u) key md).1 r.
Proof.
 intros valid fresh. apply completed_arities_env;[exact valid|].
 intros kind name registered same. subst name.
 exact (completed_available _ _ _ _ valid registered fresh).
Qed.

(** Temporary arities cannot activate either requested datatype. *)
Lemma arities_shape_rejected kind key md : shapeb kind key (arities_decl md) = false.
Proof.
 unfold shapeb,arities_decl. cbn [ind_bodies].
 destruct md.(ind_bodies) as [|b [|b' bs]];cbn;try reflexivity.
 now rw Bool.andb_false_r.
Qed.

Lemma lookup_added_same Σ key d : lookup_env (add_global_decl Σ (key,d)) key = Some d.
Proof.
 unfold lookup_env,add_global_decl. cbn [declarations lookup_global fst snd].
 now rw eqb_refl.
Qed.

Lemma resolve_arities_self Σ u r kind key md : requested r kind = Some key ->
 resolve (arities_env (Σ,u) key md).1 r kind = None.
Proof.
 intros req. unfold resolve. rw req. unfold arities_env;cbn [fst].
 rw lookup_added_same arities_shape_rejected. reflexivity.
Qed.

Lemma resolve_other Σ r kind key d :
 (forall name, requested r kind = Some name -> name <> key) ->
 resolve (add_global_decl Σ (key,d)) r kind = resolve Σ r kind.
Proof.
 intros distinct. unfold resolve. destruct (requested r kind) as [name|] eqn:req;[|reflexivity].
 now rw (lookup_added_other _ _ _ _ (distinct _ eq_refl)).
Qed.

Lemma resolve_install Σ r kind key md : requested r kind = Some key ->
 shape kind key md -> resolve (add_global_decl Σ (key,InductiveDecl md)) r kind = Some key.
Proof.
 intros req good. unfold resolve. rw req lookup_added_same.
 apply shape_spec in good. now rw good.
Qed.

Lemma active_nil r : active empty_global_env r = no_literal_requests.
Proof.
 destruct r as [[nat|] [bool|]];reflexivity.
Qed.

(** Fresh constructor checking retains all previously usable registrations;
    requests for the new block itself remain pending. *)
Lemma resolve_arities_fresh Σ u r kind key md : lookup_env Σ key = None ->
 resolve (arities_env (Σ,u) key md).1 r kind = resolve Σ r kind.
Proof.
 intros fresh. unfold resolve. destruct (requested r kind) as [name|];[|reflexivity].
 unfold arities_env;cbn [fst]. destruct (eqb_spec name key) as [same|different].
 - subst name. rw lookup_added_same arities_shape_rejected fresh. reflexivity.
 - now rw (lookup_added_other _ _ _ _ different).
Qed.

Lemma active_arities_fresh Σ u r key md : lookup_env Σ key = None ->
 active (arities_env (Σ,u) key md).1 r = active Σ r.
Proof. intros fresh. unfold active. f_equal;now apply resolve_arities_fresh. Qed.

Lemma completed_resolve Σ r kind : completed Σ r -> resolve Σ r kind = requested r kind.
Proof.
 intros valid. destruct (requested r kind) as [name|] eqn:req.
 - apply resolve_spec. split;[exact req|exact (valid _ _ req)].
 - unfold resolve. now rw req.
Qed.

Lemma completed_active Σ r : completed Σ r -> active Σ r = r.
Proof.
 intros valid. destruct r as [nat bool]. unfold active.
 f_equal;apply completed_resolve;exact valid.
Qed.

Lemma completed_iff_active Σ r : completed Σ r <-> active Σ r = r.
Proof.
 split;[apply completed_active|]. intros same. rw -same. apply active_completed.
Qed.

Lemma nat_bool_shapes_disjoint key md :
 shape LiteralNat key md -> shape LiteralBool key md -> False.
Proof.
 intros nat bool.
 destruct nat as (b & c0 & c1 & bodies & h & ctors & zero & indices & d & args & body & ty).
 destruct bool as (b' & c0' & c1' & bodies' & h' & ctors' & zero' & empty & indices').
 rw bodies in bodies'. injection bodies' as same_body. subst b'.
 rw ctors in ctors'. injection ctors' as same0 same1. subst c0' c1'. congruence.
Qed.

(** This is the registration transport required by prefix extension: a fresh
    declaration may activate a pending request, but cannot invalidate an
    already usable registration. *)
Lemma resolve_added_preserves Σ r kind key d name :
 lookup_env Σ key = None -> resolve Σ r kind = Some name ->
 resolve (add_global_decl Σ (key,d)) r kind = Some name.
Proof.
 intros fresh resolved. apply resolve_spec in resolved.
 destruct resolved as [req [md [found good]]]. apply resolve_spec.
 split;[exact req|]. exists md;split;[|exact good].
 assert (different : name <> key) by (intros same;subst name;congruence).
 rw (lookup_added_other _ _ _ _ different). exact found.
Qed.

Lemma resolve_added_extends Σ r kind key d : lookup_env Σ key = None ->
 option_extends (resolve Σ r kind) (resolve (add_global_decl Σ (key,d)) r kind).
Proof.
 intros fresh. destruct (resolve Σ r kind) as [name|] eqn:resolved.
 - rw (resolve_added_preserves _ _ _ _ _ _ fresh resolved). constructor.
 - destruct (resolve (add_global_decl Σ (key,d)) r kind);constructor.
Qed.

Lemma completed_names_distinct Σ r name : completed Σ r ->
 requested r LiteralNat = Some name -> requested r LiteralBool = Some name -> False.
Proof.
 intros valid nat bool.
 destruct (valid _ _ nat) as [md [found good]].
 destruct (valid _ _ bool) as [md' [found' good']].
 assert (same : md = md') by congruence. subst md'.
 exact (nat_bool_shapes_disjoint _ _ good good').
Qed.
End LiteralRegistration.
