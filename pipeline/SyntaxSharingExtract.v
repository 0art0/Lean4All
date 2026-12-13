(* Distributed under the terms of the MIT license. *)
From MetaRocq.Template Require TemplateSyntaxSharing TemplateSyntaxSummary.
From Stdlib Require Extraction.
Extract Constant TemplateSyntaxSharing.syntax_state => "Ast.term Syntax_sharing.state".
Extract Constant TemplateSyntaxSharing.syntax_with_state => "Syntax_sharing.with_state".
Extract Constant TemplateSyntaxSharing.syntax_share_lift => "Syntax_sharing.node_lift".
Extract Constant TemplateSyntaxSharing.syntax_share_lift_root => "Syntax_sharing.lift".
Extract Constant TemplateSyntaxSharing.syntax_share_subst => "Syntax_sharing.node_subst".
Extract Constant TemplateSyntaxSharing.syntax_share_subst_root => "Syntax_sharing.subst".
Extract Constant TemplateSyntaxSharing.syntax_share_closed => "Syntax_sharing.closed".
Extract Inlined Constant TemplateSyntaxSharing.syntax_equal => "(fun reference efficient -> efficient ())".
(** Eliminate proof-index arguments before strict OCaml application; otherwise
    they would evaluate the reference traversal as well as the shared one. *)
Extraction Inline TemplateSyntaxSharing.syntax_pure TemplateSyntaxSharing.syntax_one
 TemplateSyntaxSharing.syntax_two TemplateSyntaxSharing.syntax_three.
Extraction Implicit TemplateSyntaxSharing.syntax_map [f].
Extraction Implicit TemplateSyntaxSharing.syntax_option_map [f].
Extraction Implicit TemplateSyntaxSharing.syntax_predicate [f g].
Extraction Implicit TemplateSyntaxSharing.syntax_def [f g].
Extraction Implicit TemplateSyntaxSharing.syntax_branch [f].
(* These smart maps only reuse the original immutable record/list when every
   transformed child is physically unchanged; all other results are rebuilt. *)
Extract Constant TemplateSyntaxSharing.syntax_map => "(fun mapped xs -> Syntax_sharing.smart_map mapped xs)".
Extract Constant TemplateSyntaxSharing.syntax_option_map => "(fun mapped xs -> Syntax_sharing.smart_option mapped xs)".
Extract Constant TemplateSyntaxSharing.syntax_predicate => "(fun mapped under p -> Syntax_sharing.smart_predicate mapped under p)".
Extract Constant TemplateSyntaxSharing.syntax_def => "(fun mapped under d -> Syntax_sharing.smart_def mapped under d)".
Extract Constant TemplateSyntaxSharing.syntax_branch => "(fun mapped k b -> Syntax_sharing.smart_branch mapped k b)".

From MetaRocq.SafeChecker Require TemplateSyntaxSharingScope.
Extract Constant TemplateSyntaxSharingScope.template_syntax_scope =>
 "(fun p -> { p with Partial.value = (fun ready -> Syntax_sharing.with_scope (fun () -> Whnf_memo.with_scope (fun () -> p.Partial.value ready))) })".

(* Replay of completed weak-head answers within one declaration scope.
   TemplateConversionWhnfReplay.v proves that the split reference graph gives
   one answer to a weak-head request and that a step returning that answer
   runs as the reference step. Trusted: a key match of whnf_memo.ml implies
   Rocq equality of declarations, universe comparison, context and term, and
   an entry is written only with the answer returned by a completed run of
   the reference tree for its key. *)
From MetaRocq.SafeChecker Require TemplateConversionPartial TemplateConversionWhnfReplay.
Extract Constant TemplateConversionPartial.TemplatePartial.whnf_share =>
 "(fun declarations universes context term reference -> Whnf_memo.share declarations universes context term reference)".

(* Sharing of positive argument comparisons within one declaration scope.
   Trusted: a key match of argument_memo.ml implies Rocq equality of level,
   declarations, universe comparison, backend, context and both terms, and
   an entry is written only when the reference returned [Some true] for its
   key. Such an answer is sound whenever it is returned
   (UntypedOpaqueCorrectness.v); declines are not stored. The lemmas of
   UntypedOpaqueReplay.v are sanity lemmas about the source hook, not the
   justification, which argument_memo.ml states. The level is a constant
   constructor, an immediate integer in OCaml (asserted in
   argument_memo_tests.ml). *)
From MetaRocq.UntypedSafeChecker Require UntypedOpaqueConversion UntypedOpaqueReplay.
Extract Constant UntypedOpaqueConversion.argument_share =>
 "(fun level declarations universes backend context left right reference -> Argument_memo.share (Obj.magic level : int) declarations universes backend context left right reference)".

(* Sharing of positive comparison answers of the locally nameless kernel.
   In Rocq [comparison_recall] is [false] and [comparison_record] returns its
   answer. Trusted: the two claims stated in ln_comparison_memo.ml (a
   completed [Some true] may be replayed for a matching key, and it does not
   depend on the local declarations the two terms cannot mention). *)
From MetaRocq.SafeChecker Require TemplateLNNatShortcut.
From MetaRocq.SafeChecker Require TemplateLNSameHeadShortcut.
From MetaRocq.SafeChecker Require TemplateLNKernelReadback.
Extract Constant TemplateLNKernelReadback.TemplateLNKernelReadback.with_renaming => "Ln_renaming_memo.with_renaming".
Extract Constant TemplateLNKernelReadback.TemplateLNKernelReadback.share_renaming => "Ln_renaming_memo.share".
Extract Constant TemplateLNSameHeadShortcut.TemplateLNSameHeadShortcut.evaluation_cache => "Ln_argument_memo.evaluation_cache".
Extract Constant TemplateLNSameHeadShortcut.TemplateLNSameHeadShortcut.with_evaluations => "Ln_argument_memo.with_evaluations".
Extract Constant TemplateLNSameHeadShortcut.TemplateLNSameHeadShortcut.share_evaluation => "Ln_argument_memo.share_evaluation".
Extract Constant TemplateLNSameHeadShortcut.TemplateLNSameHeadShortcut.argument_cache => "Ln_argument_memo.cache".
Extract Constant TemplateLNSameHeadShortcut.TemplateLNSameHeadShortcut.with_arguments => "Ln_argument_memo.with_arguments".
Extract Constant TemplateLNSameHeadShortcut.TemplateLNSameHeadShortcut.share_argument => "Ln_argument_memo.share".
Extract Constant TemplateLNNatShortcut.TemplateLNNatShortcut.shortcut_registration_share =>
 "(fun valid_sort valid_instance declarations universes ind boolean registration -> Oracle_memo.registration true (Obj.repr valid_sort, Obj.repr valid_instance) declarations universes ind boolean registration)".
Extract Constant TemplateLNNatShortcut.TemplateLNNatShortcut.comparison_recall =>
 "(fun guard fuel declarations universes unfolds valid_sort valid_instance locals lhs rhs -> Ln_comparison_memo.recall guard fuel declarations universes unfolds valid_sort valid_instance (Obj.magic locals) (Obj.magic lhs) (Obj.magic rhs))".
Extract Constant TemplateLNNatShortcut.TemplateLNNatShortcut.comparison_record =>
 "(fun guard fuel declarations universes unfolds valid_sort valid_instance locals lhs rhs answer -> Ln_comparison_memo.record guard fuel declarations universes unfolds valid_sort valid_instance (Obj.magic locals) (Obj.magic lhs) (Obj.magic rhs) answer)".

(* Positive evidence from the fixed second-stage context validator only. *)
Extract Constant TemplateLNNatShortcut.TemplateLNNatShortcut.share_shortcut_context =>
 "Context_evidence.share_shortcut".

(* Exact completed inner-request replay. The logical contract is
   memo_completed_answer_replay. The runtime key and scope requirements
   are recorded in ln_inner_memo.ml and TO_REVIEW.md. *)
Extract Constant TemplateLNNatShortcut.TemplateLNNatShortcut.share_inner_request =>
 "Ln_inner_memo.share".

(* Declaration-wide LN memoization replays completed reference answers.
   See ln_declaration_memo.ml for the exact keys and runtime invariant. *)
From MetaRocq.SafeChecker Require TemplateLNKernelConversion TemplateLNKernelTyping.
Extract Constant TemplateLNKernelConversion.TemplateLNKernelConversion.share_ln_exposure =>
 "Ln_declaration_memo.exposure".
Extract Constant TemplateLNNatShortcut.TemplateLNNatShortcut.share_ln_cumul =>
 "Ln_declaration_memo.cumulative".
Extract Constant TemplateLNKernelTyping.TemplateLNKernelTyping.share_ln_inference =>
 "Ln_declaration_memo.inference".

Extract Constant TemplateSyntaxSharing.syntax_node_rel => "Syntax_sharing.smart_node_rel".
Extract Constant TemplateSyntaxSharing.syntax_node_var => "Syntax_sharing.smart_node_var".
Extract Constant TemplateSyntaxSharing.syntax_node_evar => "Syntax_sharing.smart_node_evar".
Extract Constant TemplateSyntaxSharing.syntax_node_sort => "Syntax_sharing.smart_node_sort".
Extract Constant TemplateSyntaxSharing.syntax_node_cast => "Syntax_sharing.smart_node_cast".
Extract Constant TemplateSyntaxSharing.syntax_node_prod => "Syntax_sharing.smart_node_prod".
Extract Constant TemplateSyntaxSharing.syntax_node_lambda => "Syntax_sharing.smart_node_lambda".
Extract Constant TemplateSyntaxSharing.syntax_node_letin => "Syntax_sharing.smart_node_letin".
Extract Constant TemplateSyntaxSharing.syntax_node_app => "Syntax_sharing.smart_node_app".
Extract Constant TemplateSyntaxSharing.syntax_node_const => "Syntax_sharing.smart_node_const".
Extract Constant TemplateSyntaxSharing.syntax_node_ind => "Syntax_sharing.smart_node_ind".
Extract Constant TemplateSyntaxSharing.syntax_node_construct => "Syntax_sharing.smart_node_construct".
Extract Constant TemplateSyntaxSharing.syntax_node_case => "Syntax_sharing.smart_node_case".
Extract Constant TemplateSyntaxSharing.syntax_node_proj => "Syntax_sharing.smart_node_proj".
Extract Constant TemplateSyntaxSharing.syntax_node_fix => "Syntax_sharing.smart_node_fix".
Extract Constant TemplateSyntaxSharing.syntax_node_cofix => "Syntax_sharing.smart_node_cofix".
Extract Constant TemplateSyntaxSharing.syntax_node_array => "Syntax_sharing.smart_node_array".
Extract Constant TemplateSyntaxSharing.syntax_node_nat => "Syntax_sharing.smart_node_nat".
Extract Constant TemplateSyntaxSharing.syntax_node_apps => "Syntax_sharing.smart_node_apps".

Extract Constant TemplateSyntaxSharing.syntax_share_instance => "Syntax_sharing.universe_instance".

Extract Constant TemplateSyntaxSharing.syntax_share_supported => "Syntax_sharing.supported".

(** Term equality answers [true] on physically equal terms before running the
    reference comparison. Trusted: OCaml physical equality of two extracted
    terms implies their equality as Rocq terms; the answer [true] is then the
    reference answer by [TemplateSyntaxEquality.eqb_template_term_physical].
    This hook is used only by [eqb_template_term]. A cached answer comes
    from that same comparison on the identical pair of immutable terms,
    as in [TemplateSyntaxEquality.template_physical_shortcut_exact]. *)
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
Extract Inlined Constant TemplateSyntaxEquality.template_physical_shortcut =>
 "Syntax_sharing.compare_terms".

(* Replay tables of the native weak head evaluator (oracle_memo.ml). The three
   constants are identities in Rocq. Trusted: a key match of oracle_memo.ml
   implies Rocq equality of declarations, universe comparison, rule, context
   and term; the call sites never pair one universe comparison (one record
   in memory) with two different pairs of validity tests, so the validity
   tests of a registration are determined by its key (header of
   oracle_memo.ml). The fuel is not in the key: a replayed answer is an
   answer of the evaluator at some fuel for the same key, which
   [evaluator_sound] covers at every fuel; no monotonicity in the fuel is
   claimed or used. *)
From MetaRocq.UntypedSafeChecker Require OracleWhnfEvaluator.
From MetaRocq.SafeChecker Require TemplateNatOracleProposal.
Extract Constant OracleWhnfEvaluator.eval_share =>
 "(fun declarations universes context term reference -> Oracle_memo.share declarations universes context term reference)".
Extract Constant TemplateNatOracleProposal.oracle_registration_share =>
 "(fun valid_sort valid_instance declarations universes ind boolean registration -> Oracle_memo.registration false (Obj.repr valid_sort, Obj.repr valid_instance) declarations universes ind boolean registration)".
Extract Constant TemplateNatOracleProposal.oracle_rule_scope =>
 "(fun ind flags run -> Oracle_memo.with_rule ind flags run)".
