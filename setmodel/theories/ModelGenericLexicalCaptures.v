(* Distributed under the terms of the MIT license. *)
(** Semantic correspondence for translated generic copy constructors. The source
    side interprets symbolic arities as explicit aliases of target families. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelHeadTranslation
 NestedCapturePruning NestedExpansionNumbering NestedHeadCaptureSupport
 NestedGenericCopyCaptures NestedGenericHeadCaptures NestedGenericPositivity NestedGenericExpansion.
From MetaRocq.SetModel Require Import ModelGenericHeadCaptures NestedGenericLexicalCaptures.
Module ModelGenericLexicalCaptures (Import Z : IZFU).
Include ModelGenericHeadCaptures.ModelGenericHeadCaptures Z.
Section Blocks.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) (owner : kername) (md : mutual_inductive_body).
Theorem generic_lexical_capture_block_interpreted target u (protected : nat -> nat -> bool)
 g v (roots : nat -> nat -> ZFSet) :
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources md) ->
 generic_block_positive Σ owner md ->
 ∑ expanded numbered,
   (All2 (fun source c => generic_container_expansion Σ owner md [] []
      (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
      (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered *
    All (fun entry => ∑ origin : generic_copy_origin Σ owner md entry.2, ∑ bindings mask,
      (capture_prune (gco_context _ _ _ _ origin)
         (generic_head_capture_roots Σ owner md entry.2 origin bindings) (protected entry.1) = Some mask) *
      All2 (generic_head_interpreted_constructor Σ owner md entry.2 origin
        (mkInd target (#|md.(ind_bodies)| + entry.1)) u mask bindings g v (roots entry.1))
        (gco_body _ _ _ _ origin).(ind_ctors) entry.2.(nncopy_constructors))
      (nested_numbered_constructors_copies numbered))%type.
Proof.
 intros scopes positive.
 destruct (generic_lexical_capture_block Σ wfΣ owner target md u protected scopes positive)
   as [expanded [numbered [[sources numbering] plans]]].
 exists expanded, numbered. split; [now split|].
 eapply All_impl; [exact plans|]. intros entry [origin [bindings [mask computed constructors]]].
 exists origin, bindings, mask. split; [exact computed|].
 now apply (generic_head_capture_interpretation Σ owner md entry.2 origin _ _ _ _ (protected entry.1)).
Qed.
End Blocks.
End ModelGenericLexicalCaptures.
