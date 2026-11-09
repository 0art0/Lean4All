(* Distributed under the terms of the MIT license. *)
(** * The [prefix_agree] premise of the renaming transport, on arities

    [NestedInductiveRenamingTyping] asks that a renamed block keep its
    uniform prefix ([prefix_agree]).  The constructor typings of the compiled
    target ([ncc_typed]) live in the staged environments [arities_env], whose
    new block carries no constructor.  There the uniform prefix of the staged
    block is its full parameter count ([uniform_prefix_arities]), so
    [prefix_agree] extends from the base environments to the staged ones
    ([prefix_agree_arities_env]), whatever extra bodies (the appended copies)
    the target block has.

    On full declarations [prefix_agree] does NOT hold in general for a
    compiled target: the compiler replaces the uniform prefix of a recursive
    occurrence by the canonical parameters (via the marker) but keeps the
    remaining arguments, so the target prefix can be larger (source direct
    field at a convertible but syntactically different parameter) or smaller
    (nested occurrence with syntactically non-uniform non-recursive
    arguments) than the source one.  See the M3 entry of
    [NESTED_MODEL_HANDOFF.md]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.PCUIC Require Import PCUICInductiveRenaming.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma recargs_prefix_ok_arities P kn m : recargs_prefix_ok P kn (arities_decl m).
Proof.
  rewrite /recargs_prefix_ok /arities_decl /=. apply forallb_forall.
  intros b hb. apply in_map_iff in hb as [b' [<- _]]. reflexivity.
Qed.

Lemma uniform_prefix_from_ok_full P kn m : recargs_prefix_ok P kn m -> uniform_prefix_from P kn m = P.
Proof. destruct P as [|P]; cbn; [reflexivity|]. now intros ->. Qed.

(** A block without constructors (a staged arity) is uniform at all its
    parameters. *)
Lemma uniform_prefix_arities kn m : uniform_prefix kn (arities_decl m) = m.(ind_npars).
Proof. apply uniform_prefix_from_ok_full, recargs_prefix_ok_arities. Qed.

Definition prefix_agree_on (f : kername -> kername) (Σ Σ' : global_env) :=
  forall kn m m', lookup_env Σ kn = Some (InductiveDecl m) ->
    lookup_env Σ' (f kn) = Some (InductiveDecl m') -> uniform_prefix (f kn) m' = uniform_prefix kn m.

(** The base case when the renaming fixes the base environment. *)
Lemma prefix_agree_on_fixed f (Σ Σ' : global_env) :
  (forall kn m, lookup_env Σ kn = Some (InductiveDecl m) ->
    f kn = kn /\ lookup_env Σ' kn = Some (InductiveDecl m)) ->
  prefix_agree_on f Σ Σ'.
Proof.
  intros fixed kn m m' l l'. destruct (fixed _ _ l) as [e l''].
  rewrite e in l' |- *. rewrite l'' in l'. now injection l' as ->.
Qed.

(** [prefix_agree] for the staged environments of the constructor typings. *)
Theorem prefix_agree_arities_env f (Σ Σ' : global_env) src tgt m m' :
  prefix_agree_on f Σ Σ' -> f src = tgt -> (forall kn, f kn = tgt -> kn = src) ->
  m'.(ind_npars) = m.(ind_npars) ->
  prefix_agree_on f (add_global_decl Σ (src, InductiveDecl (arities_decl m)))
    (add_global_decl Σ' (tgt, InductiveDecl (arities_decl m'))).
Proof.
  intros base hsrc htgt npars kn n n'. rewrite /lookup_env /=.
  case: (eqb_spec kn src) => [->|ne].
  - intros [= <-]. rewrite hsrc eqb_refl. intros [= <-].
    now rewrite !uniform_prefix_arities.
  - intros l. case: (eqb_spec (f kn) tgt) => [e|_].
    + now elim ne; apply htgt.
    + exact (base kn n n' l).
Qed.
