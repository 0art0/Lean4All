(* Distributed under the terms of the MIT license. *)
(** Recursive source containers at a completed mutual target: the List copy
    agrees with the ordinary source List applied to completed Tree. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint
 ModelNestedFiniteAlgebra NestedGenericHeadCapturesTests
 NestedMutualDeclarationsTests NestedMutualSyntaxTests NestedFiniteTarget NestedMutualDeclarations.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedFiniteTargetTests MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedPolynomialOpeningTests.
Module ModelNestedMutualListTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedFiniteAlgebra.ModelNestedFiniteAlgebra Z C.
Import L.
Set Default Goal Selector "!".
Definition realized_list_operator A (P : nested_pred ZFSet) x :=
 x ≡ ⟨tag 0;enc []⟩ ∨
 (∃ a ∈ A, exS ZFSet (fun tail => P tail ∧ x ≡ ⟨tag 1;enc [a;tail]⟩)).
Lemma realized_list_operator_mono A : nested_mono (realized_list_operator A).
Proof.
 intros P Q grow x [nil|[a [inside [tail [recursive code]]]]];
 [left; exact nil|right; exists a; split; [exact inside|exists tail; split; [now apply grow|exact code]]].
Qed.
Definition realized_lists A := nested_lfp (realized_list_operator A).
Lemma realized_lists_nil A : realized_lists A ⟨tag 0;enc []⟩.
Proof. apply (nested_lfp_closed _ (realized_list_operator_mono A)); left; reflexivity. Qed.
Lemma realized_lists_cons A a tail : a ∈ A -> realized_lists A tail -> realized_lists A ⟨tag 1;enc [a;tail]⟩.
Proof.
 intros inside recursive. apply (nested_lfp_closed _ (realized_list_operator_mono A)).
 right. exists a. split; [exact inside|]. exists tail. split; [exact recursive|reflexivity].
Qed.
Lemma finite_two_values P a tail :
 finite_field_values P [(nm_name,0);(nm_name,1)] [a;tail] ↔ (P 0 a ∧ P 1 tail).
Proof.
 split.
 - intros [_ each]. split; [exact (each 0 nm_name 0 a eq_refl eq_refl)|exact (each 1 nm_name 1 tail eq_refl eq_refl)].
 - intros [first second]. split; [reflexivity|]. intros [|[|q]] na j x field value;
   cbn in field,value; try (rw nth_error_nil in field; discriminate).
   + inversion field; inversion value; subst. exact first.
   + inversion field; inversion value; subst. exact second.
Qed.
Section Original.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 (source_declared : declared_minductive Σ npo_name npo_block)
 (v : valuation) (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))).
Let g := genv_of Σ.(declarations).
Definition completed_original_list A := g.(g_ind) npo_ind [] v [A].
Lemma original_list_constructor A k values :
 A ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0) ->
 ctor_fits g (subst_instance_valuation [] v) npo_block npo_body [A] [] k values ->
 ctor_val npo_body k values ∈ completed_original_list A.
Proof.
 intros small fits.
 assert (informative : ind_informative npo_body) by (left; discriminate).
 assert (fit : pars_fit g npo_block (subst_instance_valuation [] v) [A]).
 { change (TrueS ∧ (A ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0) ∧ TrueS)).
   exact (mkAndS ttS (mkAndS small ttS)). }
 destruct (em_ind Σ modeled Monomorphic_ctx npo_ind npo_block npo_body [] v [A]
   (conj source_declared eq_refl) informative eq_refl valid fit) as [same].
 apply (transpS (fun X => ctor_val npo_body k values ∈ X) (sym same)).
 exact (ind_sem_intro g npo_block npo_body k [] v [A] [] values eq_refl fits).
Qed.
Lemma original_list_closed A : A ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0) ->
 forall x, realized_list_operator A (fun y => y ∈ completed_original_list A) x -> x ∈ completed_original_list A.
Proof.
 intros small x [nil_code|[a [inside [tail [recursive code]]]]].
 - apply (transpS (fun x => x ∈ completed_original_list A) (sym nil_code)).
   apply (original_list_constructor A 0 [] small).
   change (0 ≡ 0 ∧ TrueS ∧ (nil : list ZFSet) ≡ []). repeat split; try reflexivity; constructor.
 - apply (transpS (fun x => x ∈ completed_original_list A) (sym code)).
   apply (original_list_constructor A 1 [a;tail] small).
   change (2 ≡ 2 ∧ (a ∈ A ∧ (tail ∈ g.(g_ind) npo_ind [] (subst_instance_valuation [] v) [A] ∧ TrueS)) ∧
     (nil : list ZFSet) ≡ []).
   split; [reflexivity|]. split; [|reflexivity]. split; [exact inside|]. split; [|constructor].
   exact (transpS (fun X => tail ∈ X) (sym (finite_empty_instance_stable g npo_ind v [A] (genv_of_ok _))) recursive).
Qed.
Lemma original_list_least A x : x ∈ completed_original_list A -> realized_lists A x.
Proof.
 assert (step : rec_step g npo_name npo_block [] v
   (fun _ args x => realized_lists (hd ∅ args) x)).
 { intros j body k cd pv iv values found ctor count params fit ih.
   destruct j as [|j]; cbn in found; [|rw nth_error_nil in found; discriminate].
   inversion found; subst body. destruct pv as [|B [|extra pv]]; try discriminate count.
   destruct k as [|[|k]]; cbn in ctor; [| |rw nth_error_nil in ctor; discriminate].
   - inversion ctor; subst cd. destruct values as [|a values].
     + apply realized_lists_nil.
     + destruct (eqS_S_0 _ (fstS fit)).
   - inversion ctor; subst cd. apply (eqS_nat_elim _ _ _ (fstS fit)). intro length.
     destruct values as [|a [|tail [|extra rest]]]; cbn in length; try discriminate.
     apply realized_lists_cons; [exact (fstS (fstS (sndS fit)))|].
     assert (member : tail ∈ g.(g_ind) npo_ind [] v [B]).
     { apply (transpS (fun X => tail ∈ X) (finite_empty_instance_stable g npo_ind v [B] (genv_of_ok _))).
       exact (fstS (sndS (fstS (sndS fit)))). }
     exact (ih 0 (vass nm_name Sort.type0 (tInd npo_ind [] [tRel 1])) [] npo_ind [] [tRel 1] sProp
       eq_refl eq_refl eq_refl eq_refl ∅ empty_in_oneS member). }
 intro member.
 destruct (em_rec Σ modeled npo_name npo_block [] v (fun _ args x => realized_lists (hd ∅ args) x)
   source_declared eq_refl step 0 [A] x member) as [result]. exact result.
Qed.
Theorem original_list_fixed_point A x : A ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0) ->
 x ∈ completed_original_list A ↔ realized_lists A x.
Proof.
 intro small. split; [apply original_list_least|].
 intro member. exact (member _ (original_list_closed A small)).
Qed.
End Original.

Section Target.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 (declared : declared_minductive Σ nm_target (finite_target nm_target nft_list_families))
 (v : valuation) (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))).
Definition completed_list_tree := finite_completed Σ nm_target v 0.
Definition completed_list_copy := finite_completed Σ nm_target v 1.
Definition selected_list := finite_selected_operator Σ nm_target nft_list_families v (fun j => Nat.eqb j 1).
Lemma selected_list_step P x : selected_list P (1,x) ↔
 realized_list_operator completed_list_tree (fun tail => P (1,tail)) x.
Proof.
 change (exS nat (fun k => match nth_error (ff_constructors (nth 1 nft_list_families {|ff_name:="";ff_constructors:=[]|})) k with
 | None => FalseS
 | Some (_,fields) => exS (list ZFSet) (fun values =>
 finite_field_values (fun j a => if Nat.eqb j 1 then P (j,a) else a ∈ finite_completed Σ nm_target v j) fields values ∧ x ≡ ⟨tag k;enc values⟩)
 end) ↔ realized_list_operator completed_list_tree (fun tail => P (1,tail)) x).
 split.
 - intros [k step]. destruct k as [|[|k]]; cbn in step; [| |rw nth_error_nil in step; destruct step].
   + destruct step as [values [[length each] code]]. destruct values as [|a values];
     [left; exact code|destruct (eqS_S_0 _ length)].
   + destruct step as [values [fit code]].
     apply (eqS_nat_elim _ _ _ (fstS fit)). intro length.
     destruct values as [|a [|tail [|extra rest]]]; cbn in length; try discriminate.
     * destruct (fstS (finite_two_values _ a tail) fit) as [inside recursive].
       right. exists a. split; [exact inside|]. exists tail. split; [exact recursive|exact code].
 - intros [nil|[a [inside [tail [recursive code]]]]].
   + exists 0. exists []. split; [split; [reflexivity|intros q na j a found; rw nth_error_nil in found; discriminate]|exact nil].
   + exists 1. exists [a;tail]. split; [|exact code]. apply (sndS (finite_two_values _ a tail)). exact (mkAndS inside recursive).
Qed.
Theorem completed_list_copy_fixed_point x : x ∈ completed_list_copy ↔ realized_lists completed_list_tree x.
Proof.
 have exact_copy := finite_completed_selected Σ modeled nm_target nft_list_families declared v valid (fun j => Nat.eqb j 1) 1 x eq_refl.
 split.
 - intro member. have least := fstS exact_copy member.
   apply (least (fun jx => realized_lists completed_list_tree jx.2)).
   intros [j a] step. destruct j as [|[|j]]; [destruct step| |destruct step].
   apply (nested_lfp_closed _ (realized_list_operator_mono _)). exact (fstS (selected_list_step _ a) step).
 - intro member. apply (sndS exact_copy).
   apply (member (fun a => nested_lfp selected_list (1,a))). intros a step.
   apply (nested_lfp_closed _ (finite_selected_mono Σ nm_target nft_list_families v _)).
   exact (sndS (selected_list_step _ a) step).
Qed.
Theorem completed_list_equivalence (wellformed : wf Σ)
 (source_declared : declared_minductive Σ npo_name npo_block) :
 completed_list_copy ≡ completed_original_list Σ v completed_list_tree.
Proof.
 assert (small : completed_list_tree ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0)).
 { exact (finite_completed_family_small Σ wellformed modeled nm_target nft_list_families declared
     0 (hd {|ff_name:="";ff_constructors:=[]|} nft_list_families) eq_refl v valid). }
 apply ZFext; intros x member.
 - apply (sndS (original_list_fixed_point Σ modeled source_declared v valid completed_list_tree x small)).
   exact (fstS (completed_list_copy_fixed_point x) member).
 - apply (sndS (completed_list_copy_fixed_point x)).
   exact (fstS (original_list_fixed_point Σ modeled source_declared v valid completed_list_tree x small) member).
Qed.
Section Interface.
Context (wellformed : wf Σ) (source_declared : declared_minductive Σ npo_name npo_block).
Let g := genv_of Σ.(declarations).
Let copy_body := nested_declaration_body nm_target [] 2 [] 1 (finite_family_view (nth 1 nft_list_families {|ff_name:="";ff_constructors:=[]|})).
Let main_body := nested_declaration_body nm_target [] 2 [] 0 (finite_family_view (hd {|ff_name:="";ff_constructors:=[]|} nft_list_families)).
Definition realized_list_node xs := g.(g_ctor) (mkInd nm_target 0) 0 [] v [xs].
Lemma realized_list_node_code xs : realized_list_node xs ≡ ⟨tag 0;enc [xs]⟩.
Proof.
 destruct (em_ctor Σ modeled (mkInd nm_target 0) 0 (finite_target nm_target nft_list_families) main_body [] v [xs]
   (conj declared eq_refl)) as [code]. exact code.
Qed.
Theorem realized_list_node_member xs : xs ∈ completed_original_list Σ v completed_list_tree ->
 realized_list_node xs ∈ completed_list_tree.
Proof.
 intro member. apply (transpS (fun x => x ∈ completed_list_tree) (sym (realized_list_node_code xs))).
 apply (finite_completed_intro Σ modeled nm_target nft_list_families declared v valid 0
   (hd {|ff_name:="";ff_constructors:=[]|} nft_list_families) 0 "node" [(nm_name,1)] [xs] eq_refl eq_refl).
 split; [reflexivity|]. intros [|q] na j x field value; cbn in field,value;
 [|rw nth_error_nil in field; discriminate].
 inversion field; inversion value; subst na j x.
 exact (transpS (fun X => xs ∈ X) (sym (completed_list_equivalence wellformed source_declared)) member).
Qed.
Lemma realized_list_node_beta xs :
 g.(g_branch) (mkInd nm_target 0) 0 [] v [] (realized_list_node xs) ≡ [xs].
Proof.
 destruct (em_branch Σ modeled (mkInd nm_target 0) 0 (finite_target nm_target nft_list_families) main_body [] v []
   (realized_list_node xs) (conj declared eq_refl)) as [branch].
 refine (trans branch _). change ([dnth 0 (psnd (realized_list_node xs))] ≡ [xs]).
 refine (trans (fequal (fun value => [dnth 0 (psnd value)]) (realized_list_node_code xs)) _).
 apply (fequal (fun a => [a])). refine (trans (fequal (dnth 0) (psnd_pair _ _)) _).
 exact (dnth_enc 0 [xs] ltac:(constructor)).
Qed.
Theorem realized_list_node_nil : realized_list_node ⟨tag 0;enc []⟩ ∈ completed_list_tree.
Proof.
 apply realized_list_node_member.
 apply (transpS (fun X => ⟨tag 0;enc []⟩ ∈ X) (completed_list_equivalence wellformed source_declared)).
 apply (sndS (completed_list_copy_fixed_point _)). apply realized_lists_nil.
Qed.
(** Matching local constructor tags make the Appendix E conversions the
    identity here. Source parameters are removed, not reinterpreted as fields. *)
Lemma completed_list_constructor_coherence k fields :
 g.(g_ctor) npo_ind k [] v (completed_list_tree :: fields) ≡
 g.(g_ctor) (mkInd nm_target 1) k [] v fields.
Proof.
 destruct (em_ctor Σ modeled npo_ind k npo_block npo_body [] v (completed_list_tree::fields)
   (conj source_declared eq_refl)) as [source].
 destruct (em_ctor Σ modeled (mkInd nm_target 1) k (finite_target nm_target nft_list_families) copy_body [] v fields
   (conj declared eq_refl)) as [copy].
 exact (trans source (sym copy)).
Qed.
Lemma completed_list_branch_coherence k value :
 g.(g_branch) npo_ind k [] v [completed_list_tree] value ≡
 g.(g_branch) (mkInd nm_target 1) k [] v [] value.
Proof.
 destruct (em_branch Σ modeled npo_ind k npo_block npo_body [] v [completed_list_tree] value
   (conj source_declared eq_refl)) as [source].
 destruct (em_branch Σ modeled (mkInd nm_target 1) k (finite_target nm_target nft_list_families) copy_body [] v [] value
   (conj declared eq_refl)) as [copy].
 refine (trans source (trans _ (sym copy))).
 destruct k as [|[|k]]; [reflexivity|reflexivity|].
 unfold branch_sem. cbn [copy_body nested_declaration_body finite_family_view nbv_constructors ind_ctors npo_body npo_view].
 destruct k; reflexivity.
Qed.
Definition list_payloads_satisfy (P : ZFSet -> SProp) :=
 realized_lists ({a ϵ completed_list_tree ∣ P a}).
Theorem realized_list_nested_induction (P : ZFSet -> SProp) :
 (forall xs, xs ∈ completed_original_list Σ v completed_list_tree ->
    list_payloads_satisfy P xs -> P (realized_list_node xs)) ->
 forall x, x ∈ completed_list_tree -> P x.
Proof.
 intro node.
 pose (Q := fun j x => match j with 0 => P x | 1 => list_payloads_satisfy P x | _ => TrueS end).
 assert (step : forall j x, finite_algebra nft_list_families
   (fun i a => a ∈ finite_completed Σ nm_target v i ∧ Q i a) j x -> Q j x).
 { intros [|[|j]] x step; unfold finite_algebra in step;
   [| |cbn in step; rw nth_error_nil in step; destruct step].
   - destruct step as [k fields]. destruct k as [|k]; cbn in fields;
     [|rw nth_error_nil in fields; destruct fields].
     destruct fields as [values [fit code]]. apply (eqS_nat_elim _ _ _ (fstS fit)). intro length.
     destruct values as [|xs [|extra rest]]; cbn in length; try discriminate.
     destruct (sndS fit 0 nm_name 1 xs eq_refl eq_refl) as [inside all].
     apply (transpS P (sym code)). apply (transpS P (realized_list_node_code xs)).
     apply node; [|exact all].
     exact (transpS (fun X => xs ∈ X) (completed_list_equivalence wellformed source_declared) inside).
   - destruct step as [k fields]. destruct k as [|[|k]]; cbn in fields;
     [| |rw nth_error_nil in fields; destruct fields].
     + destruct fields as [values [fit code]]. destruct values as [|a rest];
       [|destruct (eqS_S_0 _ (fstS fit))].
       exact (transpS (list_payloads_satisfy P) (sym code) (realized_lists_nil _)).
     + destruct fields as [values [fit code]]. apply (eqS_nat_elim _ _ _ (fstS fit)). intro length.
       destruct values as [|a [|tail [|extra rest]]]; cbn in length; try discriminate.
       destruct (fstS (finite_two_values _ a tail) fit) as [[inside first] [tail_inside rest]].
       apply (transpS (list_payloads_satisfy P) (sym code)). apply realized_lists_cons; [|exact rest].
       apply ZFincomp. exact (mkAndS inside first). }
 exact (finite_completed_induction_strong Σ modeled nm_target nft_list_families declared v valid Q step 0).
Qed.
End Interface.
End Target.


(** End-to-end entry point: the target model is constructed from the actual
    List emissions. Only the earlier ordinary source environment is modeled
    as an input; no target model or copy fixed-point equation is assumed. *)
Theorem emitted_list_realization {cf : checker_flags} univs retro rest
 (wellformed : wf (mk_global_env univs rest retro))
 (modeled : env_model (mk_global_env univs rest retro))
 (source : declared_minductive (mk_global_env univs rest retro) npo_name npo_block)
 (fresh : fresh_global nm_target rest) (legal : on_udecl univs Monomorphic_ctx) v
 (valid : satisfies v (global_ext_constraints (mk_global_env univs rest retro,Monomorphic_ctx))) :
 let Σ := mk_global_env univs ((nm_target,InductiveDecl (finite_target nm_target nft_list_families))::rest) retro in
 let g := genv_of Σ.(declarations) in
 g.(g_ind) (mkInd nm_target 1) [] v [] ≡
 g.(g_ind) npo_ind [] v [g.(g_ind) (mkInd nm_target 0) [] v []].
Proof.
 cbn zeta.
 destruct (read_finite_emissions_model univs retro rest nm_target nft_list_labels nft_list_outputs nft_list_families
   wellformed modeled fresh legal nft_read_list_output) as [target_wf target_model].
 refine (completed_list_equivalence _ target_model _ v valid target_wf _).
 - left; reflexivity.
 - right; exact source.
Qed.
End ModelNestedMutualListTests.
