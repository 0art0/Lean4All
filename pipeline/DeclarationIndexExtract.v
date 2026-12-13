(* Distributed under the terms of the MIT license. *)
From MetaRocq.SafeChecker Require TemplateNatArithmeticBackend TemplateNatStagedContext TemplateNatArithmeticEvaluator TemplateDeclarationIndex TemplateLiteralIndex TemplateEnvironmentPreparationCorrect TemplateConversion TemplateStaged.
From MetaRocq.SafeChecker Require TemplateDeclarationIndexKey TemplateNestedPositivityChecker.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Utils Require Import utils.
From Stdlib Require Import List NArith Extraction.

Import TemplateStaged TemplateConversion.
Import TemplateDeclarationIndexKey.
Import ListNotations.

Definition positivity_rank_state := (N * Map.t N)%type.

Definition positivity_rank_extend kn (tail : positivity_rank_state) : positivity_rank_state :=
  let rank := N.succ (fst tail) in
  (rank, Map.add (decl_key kn) rank (snd tail)).

Fixpoint positivity_ranks_reference (ds : Ast.Env.global_declarations) : positivity_rank_state :=
  match ds with
  | [] => (0%N, Map.empty N)
  | (kn, _) :: tail => positivity_rank_extend kn (positivity_ranks_reference tail)
  end.

Definition share_positivity_ranks ds
    (compute : unit -> { ranks : positivity_rank_state |
                         ranks = positivity_ranks_reference ds }) := compute tt.

Fixpoint positivity_ranks (ds : Ast.Env.global_declarations) :
    { ranks : positivity_rank_state | ranks = positivity_ranks_reference ds }.
Proof.
  refine (share_positivity_ranks ds (fun _ => _)).
  destruct ds as [|[kn declaration] tail].
  - exact (@exist _ _ (0%N, Map.empty N) eq_refl).
  - destruct (positivity_ranks tail) as [ranks same].
    refine (@exist _ _ (positivity_rank_extend kn ranks) _).
    now rewrite same.
Defined.

Definition indexed_positivity_rank ds kn :=
  match Map.find (decl_key kn) (snd (proj1_sig (positivity_ranks ds))) with
  | Some rank => rank
  | None => 0%N
  end.

Lemma positivity_rank_length ds : fst (positivity_ranks_reference ds) = N.of_nat (List.length ds).
Proof.
  induction ds as [|[kn d] tail ih]; [reflexivity|].
  change (N.succ (fst (positivity_ranks_reference tail)) = N.of_nat (S (List.length tail))).
  now rewrite ih, Nat2N.inj_succ.
Qed.

Lemma indexed_positivity_rank_exact ds kn :
  indexed_positivity_rank ds kn = TemplateNestedPositivityChecker.nested_rank ds kn.
Proof.
  unfold indexed_positivity_rank.
  rewrite (proj2_sig (positivity_ranks ds)).
  induction ds as [|[name d] tail ih]; cbn [positivity_ranks_reference positivity_rank_extend TemplateNestedPositivityChecker.nested_rank fst snd].
  - now rewrite TemplateDeclarationIndex.MapFacts.empty_o.
  - destruct (eqb name kn) eqn:same.
    + apply eqb_eq in same. subst name.
      rewrite TemplateDeclarationIndex.MapFacts.add_eq_o by apply DeclarationKey.eq_refl.
      now rewrite positivity_rank_length, Nat2N.inj_succ.
    + rewrite TemplateDeclarationIndex.MapFacts.add_neq_o; [exact ih|].
      intro equal. apply TemplateDeclarationIndexKey.DeclarationKeyComp.compare_eq in equal.
      injection equal as equal. subst name. now rewrite eqb_refl in same.
Qed.

(** The two indexes are derived from the exact sealed prefix. Adding a
    declaration uses the same updates as fresh index construction. *)
Record checked_prefix_indices (ds : Ast.Env.global_declarations) := {
  prefix_declarations : Map.t Ast.Env.global_decl;
  prefix_ranks : positivity_rank_state;
  prefix_declarations_exact :
    prefix_declarations = TemplateDeclarationIndex.template_index_reference ds;
  prefix_ranks_exact : prefix_ranks = positivity_ranks_reference ds
}.

Definition checked_prefix_empty : checked_prefix_indices [] :=
  Build_checked_prefix_indices [] (Map.empty _) (0%N, Map.empty N) eq_refl eq_refl.

Definition checked_prefix_extend ds kn declaration (index : checked_prefix_indices ds) :
    checked_prefix_indices ((kn, declaration) :: ds).
Proof.
  refine {| prefix_declarations := Map.add (decl_key kn) declaration (prefix_declarations ds index);
            prefix_ranks := positivity_rank_extend kn (prefix_ranks ds index) |};
    cbn [TemplateDeclarationIndex.template_index_reference positivity_ranks_reference].
  - now rewrite prefix_declarations_exact.
  - now rewrite prefix_ranks_exact.
Defined.

(** The runtime only reuses these derived indexes when a query uses the
    identical prefix object. Other prefixes go through ordinary sharing. *)
From Partial Require Import Partial.
Definition with_checked_prefix {A} ds (_ : option (checked_prefix_indices ds))
    (run : unit -> partial A) := run tt.

Extract Constant with_checked_prefix =>
  "(fun ds index run ->
    { Partial.defined = Util.hTrue; value = (fun proof ->
      let check () =
        Syntax_sharing.with_scope (fun () ->
          Whnf_memo.with_scope (fun () -> (run ()).Partial.value proof)) in
      match index with
      | None -> check ()
      | Some index ->
        Declaration_index_cache.with_prefix ds index.prefix_declarations index.prefix_ranks check) })".

Extract Constant share_positivity_ranks => "Declaration_index_cache.share_ranks".
Extract Constant TemplateNestedPositivityChecker.nested_rank => "DeclarationIndexExtract.indexed_positivity_rank".

(** Staging a checked prefix preserves its summary, including when a
    pending signature masks a completed name in the lookup view. *)
Lemma staged_summary_completed ds :
  staged_summary_of (stage_completed ds) = template_summary_of ds.
Proof. reflexivity. Qed.

Lemma staged_summary_pending ds kn s :
  staged_summary_of (staged_push kn (template_pending s) ds) = staged_summary_of ds.
Proof. reflexivity. Qed.

(** The selected AVL lookup is proved pointwise equal to the list reference.
    Sharing is an extraction/runtime optimization, like the existing immutable
    bytestring carrier: it only reuses an index computed by the Rocq code. *)
Extract Inlined Constant TemplateDeclarationIndex.template_equal_lookup =>
  "(fun _ indexed -> indexed)".
Extract Constant TemplateDeclarationIndex.template_share_index =>
  "Declaration_index_cache.share".

(** [template_literal_lookup_index] proves this specialization agrees with
    literal metadata's original list lookup, including shadowed/temporary
    declarations.  Reuse the same extracted Rocq index, not a new oracle. *)
Extract Constant MetaRocq.Template.TemplateNatRegistration.literal_lookup =>
  "TemplateDeclarationIndex.template_shared_lookup".

(** Each sharing instance computes its uniquely specified Rocq reference
    result. Typed weak tables distinguish temporary branches by exact identity. *)
Extract Inlined Constant TemplateConversion.template_equal_summary =>
  "(fun _ efficient -> efficient ())".
Extract Constant TemplateConversion.template_share_summary =>
  "let module Shared = Environment_preparation_cache.Make (Declaration_index_cache.Key) (struct type t = template_env_summary end) in Shared.share".
(** The staged carrier is the Rocq inductive [template_staged_declarations]:
    the checked prefix itself under stage entries. Only its completed view is
    shared, and [staged_completed_view_shared_exact] proves the shared value
    equal to the reference view. *)
Extract Inlined Constant TemplateStaged.template_equal_completed_view =>
  "(fun _ efficient -> efficient ())".
Extract Constant TemplateStaged.template_share_completed_view =>
  "let module Shared = Environment_preparation_cache.Make (struct type t = template_staged_declarations let equal a b = a == b let hash = function Rocq_staged_checked _ -> 0 | Rocq_staged_push (name, _, _) -> Declaration_index_cache.hash_name name end) (struct type t = Ast.Env.global_declarations end) in Shared.share".
(** [template_fresh_by_index_exact] covers duplicate and shadowed names too. *)
Extract Constant TemplateDirectEnvCheck.direct_freshb =>
  "(fun name declarations -> match TemplateDeclarationIndex.template_shared_lookup declarations name with None -> true | Some _ -> false)".

(* The staged request body announces its staged declarations to the replay of
   weak-head answers (whnf_memo.ml), whose key contains their identity. *)
Extract Constant TemplateStaged.staged_whnf_graph =>
 "(fun staged run -> Whnf_memo.with_graph staged run)".

(** Resolved Lean names are immutable. Share only a key computed by the Rocq
    reference renderer; [name_key_shared] requires that equality as a proof. *)
From MetaRocq.Export Require LeanTranslate.
Extract Constant LeanTranslate.name_key_shared => "Lean_name_key_cache.share".
(** A finite map is immutable. Index only the reference lookup of the same
    map object; [kername_find_shared] requires that equality as a proof. *)
Extract Constant LeanTranslate.kername_find_shared => "Lean_symbol_index.find".
(** The runtime mirror serves only its exact immutable set. Outside that
    scope these operations use the persistent set directly. *)
Extract Constant LeanTranslate.completed_name_mem => "Lean_done_index.mem".
Extract Constant LeanTranslate.completed_name_add => "Lean_done_index.add".

(** The three scans have the same key type but distinct meanings. Each
    gets a separate table keyed by physical declaration-list identity. *)
Extract Constant TemplateNatArithmeticEvaluator.arithmetic_addition_dependency_shared =>
  "let module Shared = Environment_preparation_cache.Make (Declaration_index_cache.Key) (struct type t = Ast.term option end) in Shared.share".
Extract Constant TemplateNatArithmeticEvaluator.arithmetic_multiplication_dependency_shared =>
  "let module Shared = Environment_preparation_cache.Make (Declaration_index_cache.Key) (struct type t = Ast.term option end) in Shared.share".
Extract Constant TemplateNatArithmeticEvaluator.arithmetic_predecessor_dependency_shared =>
  "let module Shared = Environment_preparation_cache.Make (Declaration_index_cache.Key) (struct type t = Ast.term option end) in Shared.share".

(** Numeral hints reuse only the original candidate computation, with its
    pointwise equality proof checked before extraction. Typing and frozen
    conversion validation remain in the arithmetic evaluator. *)
Extract Constant TemplateNatArithmeticEvaluator.arithmetic_size_candidate_shared =>
  "Numeral_candidate_cache.share".

(** Reuse only evidence obtained from the fixed reference validator. Each
    source argument carries equality to that exact computation; native keys
    include environment, universe/sort/instance validators and all context
    fields. Failed validation is never evidence. *)
Extract Constant TemplateNatArithmeticBackend.arithmetic_share_context =>
 "Context_evidence.share".
Extract Constant TemplateNatStagedContext.arithmetic_share_stage_context =>
 "Context_evidence.share_stage".

(** Per-execution reuse of actual original WHNF observations; all other
    requests and cache misses execute the same fixed request body. *)
From MetaRocq.SafeChecker Require Import TemplateCertifiedStrategy.
Extract Constant TemplateCertifiedStrategy.template_share_whnf => "Whnf_evidence.share".
