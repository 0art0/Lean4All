(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Mutual.ModelGenvRename MetaRocq.SetModel.Mutual.Instance.SupportedDec.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualChecking.
Require MetaRocq.SetModel.Nested.NestedMutualChecking.
Require MetaRocq.SetModel.Mutual.Instance.GuardInst.

Module ModelNestedChecking.
(** Checked specialization views enter the existing PCUIC set model. This
    theorem is about the generated environment. It does not transport typing
    or interpretation from the nested source environment. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Mutual.ModelBlocks MetaRocq.SetModel.Mutual.Instance.SupportedDec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.

Module ModelNestedChecking (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelGenvRename.ModelGenvRename Z C.
Set Default Goal Selector "!".

Theorem nested_declaration_model {cf : checker_flags}
 univs retro rest source target universes params originals copies :
 let base := mk_global_env univs rest retro in
 let Σ := (base, universes) in
 let md := nested_declaration_block target universes params originals copies in
 wf base -> env_model base -> fresh_global target rest -> on_udecl univs universes ->
 nested_binders_valid source target [] params ->
 nested_binders_typed Σ [] params ->
 nested_binders_typed (arities_env Σ target md) [] params ->
 Alli (nested_body_check Σ source target md #|originals| params) 0 (originals ++ copies) ->
 supported_declb target md = true -> plain_declb target md = true ->
 wf (mk_global_env univs ((target, InductiveDecl md) :: rest) retro) ×
 env_model (mk_global_env univs ((target, InductiveDecl md) :: rest) retro).
Proof.
 intros base Σ md wellformed model fresh universes_wf valid typed staged bodies supported plain.
 pose proof (nested_declaration_block_checked Σ source target universes params originals copies
   valid typed staged bodies) as checked.
 apply supported_declb_spec in supported. apply plain_declb_spec in plain.
 split.
 - exact (nested_declaration_environment_checked univs retro rest source target universes params originals copies
     wellformed fresh universes_wf valid typed staged bodies).
 - apply (env_model_cons univs retro target (InductiveDecl md) rest base wellformed eq_refl fresh model).
   split; [exact supported|].
   exact (block_ok_of univs retro target md rest wellformed fresh model universes_wf checked supported plain).
Qed.
End ModelNestedChecking.
End ModelNestedChecking.

(* ---- run 212: host file ModelNestedMutualRealization.v ---- *)
(** Mutual-first realization, following PLDI 2026 Appendix E. Bounds and
    constructor equations come from the modeled ordinary mutual target.
    Original containers are instantiated only at completed small types. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedUnaryObservations ModelObservations.
Import ModelNestedMutualRealization.ModelNestedChecking.
Module ModelNestedMutualRealization (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedChecking.ModelNestedChecking Z C.
Include ModelObservations.ModelObservations Z.
Import L.
Set Default Goal Selector "!".
(** Completed informative families are small sets, not merely subsets of
    their universe. This is the bound needed when applying a source container
    to a target family; it follows from the ordinary target model. *)
Lemma modeled_completed_family_small {cf : checker_flags} Σ (modeled : env_model Σ)
 φ ind md body u v args :
 declared_inductive Σ ind md body -> ind_informative body ->
 Sort.is_propositional body.(ind_sort) = false ->
 consistent_instance_ext (Σ,φ) md.(ind_universes) u ->
 satisfies v (global_ext_constraints (Σ,φ)) ->
 satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ,md.(ind_universes))) ->
 pars_fit (genv_of Σ.(declarations)) md (subst_instance_valuation u v) args ->
 (genv_of Σ.(declarations)).(g_ind) ind u v args ∈
   𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort)).
Proof.
 intros declared informative relevant instance valid valid_sub fit.
 destruct (em_ind Σ modeled φ ind md body u v args declared informative instance valid fit) as [same].
 apply (transpS (fun A => A ∈ _) (sym same)).
 destruct fit as [enough parameters].
 destruct (Nat.leb_spec md.(ind_npars) #|args|) as [long|short]; [|destruct enough].
 have count : #|firstn md.(ind_npars) args| = context_assumptions md.(ind_params).
 { rw length_firstn -(ic_npars _ _ _ (em_closed Σ modeled ind md body declared)). lia. }
 unfold ind_sem. apply setComp_sorting. unfold ind_carrier. rw relevant.
 apply union_list_in_univ. apply all_in_mapi_rec. intros k cd found. cbn.
 destruct (em_small Σ modeled ind md body k cd _ _ declared found valid_sub relevant count parameters) as [small].
 pose proof (tset_in_univ _ _ _ _ _ small) as carrier_small.
 apply repl_in_univ; [exact carrier_small|]. intros e member.
 apply setMkPair_sorting; [apply tag_in_univ|]. exact (ZFuniv_trans _ _ _ member carrier_small).
Qed.

Section Modeled.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 ind md body (declared : declared_inductive Σ ind md body) (view : unary_observation_view body).
Let g := genv_of Σ.(declarations).
Lemma modeled_unary_values φ u v pv x :
 consistent_instance_ext (Σ,φ) md.(ind_universes) u ->
 satisfies v (global_ext_constraints (Σ,φ)) ->
 pars_fit g md (subst_instance_valuation u v) pv -> #|pv| = md.(ind_npars) ->
 x ∈ g.(g_ind) ind u v pv ↔
 (∃ a ∈ unary_observation g md body view u v pv, x ≡ ⟨tag 0;enc [a]⟩).
Proof.
 intros instance valid fit count.
 have informative : ind_informative body by (left; rw (uov_constructors _ view); discriminate).
 destruct (em_ind Σ modeled φ ind md body u v pv declared informative instance valid fit) as [same].
 split; intro member.
 - apply (fstS (unary_observation_values g md body view u v pv x count)).
   exact (transpS (fun A => x ∈ A) same member).
 - apply (transpS (fun A => x ∈ A) (sym same)).
   exact (sndS (unary_observation_values g md body view u v pv x count) member).
Qed.
Lemma modeled_unary_payload_small u v pv :
 satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ,md.(ind_universes))) ->
 #|pv| = context_assumptions md.(ind_params) ->
 tsat g (subst_instance_valuation u v) (ptel md) junk pv ->
 unary_observation g md body view u v pv ∈ 𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort)).
Proof.
 intros valid count fit.
 have found : nth_error body.(ind_ctors) 0 = Some (uov_constructor _ view) by (rw (uov_constructors _ view); reflexivity).
 destruct (em_small Σ modeled ind md body 0 (uov_constructor _ view) _ pv declared found valid
   (uov_informative _ view) count fit) as [small].
 unfold ctel in small. rw (uov_arguments _ view) in small. exact (fstS small).
Qed.
End Modeled.

Lemma nonrecursive_unary_values g kn md ind body (view : unary_observation_view body) u v pv x :
 ind.(inductive_mind) = kn -> nth_error md.(ind_bodies) ind.(inductive_ind) = Some body ->
 block_noocc kn md = true -> body.(ind_projs) = [] ->
 pars_fit g md (subst_instance_valuation u v) pv -> #|pv| = md.(ind_npars) ->
 x ∈ ind_of g kn md ind u v pv ↔
 (∃ a ∈ unary_observation g md body view u v pv, x ≡ ⟨tag 0;enc [a]⟩).
Proof.
 intros owner found nonrecursive projections fit count.
 unfold ind_of. rw owner eqb_refl nonrecursive found.
 split.
 - intro member. apply ZFincomp in member.
   exact (fstS (unary_observation_values g md body view u v pv x count) (fstS member)).
 - intro values. apply ZFincomp. split.
   + exact (sndS (unary_observation_values g md body view u v pv x count) values).
   + split; [exact fit|]. unfold projs_ok. rw (uov_informative _ view) projections.
     intros i p impossible. rw nth_error_nil in impossible. discriminate.
Qed.

(** For unary copies the chosen constructor encoding makes the paper's
    equivalence an equality of sets, with identity conversions. This stronger
    conclusion is specific to the shared tag/field encoding, not a claim about
    arbitrary indexed copies or the old nested least-prefixed-point model. *)
Lemma unary_realizations_equal X Y A :
 (forall x, x ∈ X ↔ (∃ a ∈ A, x ≡ ⟨tag 0;enc [a]⟩)) ->
 (forall x, x ∈ Y ↔ (∃ a ∈ A, x ≡ ⟨tag 0;enc [a]⟩)) -> X ≡ Y.
Proof.
 intros left right. apply ZFext; intros x member.
 - exact (sndS (right x) (fstS (left x) member)).
 - exact (sndS (left x) (fstS (right x) member)).
Qed.
Definition unary_to_copy (value : ZFSet) := value.
Definition unary_from_copy (value : ZFSet) := value.
Lemma unary_copy_inverse value : unary_from_copy (unary_to_copy value) ≡ value.
Proof. reflexivity. Qed.
Lemma unary_source_inverse value : unary_to_copy (unary_from_copy value) ≡ value.
Proof. reflexivity. Qed.
Lemma unary_branch_beta g md body (view : unary_observation_view body) u v pv a :
 branch_sem g md body 0 u v pv ⟨tag 0;enc [a]⟩ ≡ [a].
Proof.
 refine (trans (unary_observation_branch g md body view u v pv _) _).
 apply (fequal (fun x => [x])). refine (trans (fequal (dnth 0) (psnd_pair _ _)) _).
 exact (dnth_enc 0 [a] ltac:(constructor)).
Qed.
End ModelNestedMutualRealization.
