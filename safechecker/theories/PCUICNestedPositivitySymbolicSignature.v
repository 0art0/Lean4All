(* Distributed under the terms of the MIT license. *)
(** Signatures for interpreted nested fields retain declared/current arities
    and expose only active symbolic names. Adding a genuinely fresh marker
    preserves this invariant. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNestedPositivity.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySaturation TemplateNestedPositivityAbstractionReflection.
Local Open Scope type_scope.
Record nested_symbolic_signature (Σ:global_env_ext) kn (md:mutual_inductive_body)
 (heads:list nesting_head) (signature:nested_head_signature) := {
 nested_symbolic_models:nested_signature_models Σ signature;
 nested_symbolic_current:forall i body, nth_error md.(ind_bodies) i=Some body ->
   signature (mkInd kn i) None=Some(ind_realargs body);
 nested_symbolic_missing:forall name, lookup_env Σ name=None -> name<>kn ->
   All(fun h:nesting_head=>name<>h.1.(inductive_mind)) heads -> signature(mkInd name 0) None=None
}.
Arguments nested_symbolic_models {Σ kn md heads signature} _.
Arguments nested_symbolic_current {Σ kn md heads signature} _ _ _ _.
Arguments nested_symbolic_missing {Σ kn md heads signature} _ _ _ _ _.
Lemma nested_symbolic_extend Σ kn md heads signature name u arity
 (valid:nested_symbolic_signature Σ kn md heads signature)
 (missing:lookup_env Σ name=None) (foreign:name<>kn)
 (fresh:All(fun h:nesting_head=>name<>h.1.(inductive_mind)) heads) :
 nested_symbolic_signature Σ kn md ((mkInd name 0,u)::heads)
    (nested_signature_add signature (mkInd name 0) arity).
Proof.
 pose proof (nested_symbolic_missing valid name missing foreign fresh) as absent.
 constructor.
 - eapply nested_signature_models_extension; [exact(nested_symbolic_models valid)|].
   now apply nested_signature_add_extends.
 - intros i body chosen. eapply nested_signature_add_extends; [exact absent|].
   exact(nested_symbolic_current valid i body chosen).
 - intros candidate notfound other apart. destruct(nested_all_uncons apart) as [head tail]. cbn in head.
   unfold nested_signature_add. cbn. rewrite andb_true_r.
   destruct(eqb_spec (mkInd candidate 0) (mkInd name 0)) as [equal|different].
   + injection equal; contradiction.
   + exact(nested_symbolic_missing valid candidate notfound other tail).
Qed.
