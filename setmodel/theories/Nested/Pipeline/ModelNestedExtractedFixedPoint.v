(* Distributed under the terms of the MIT license. *)
(** Candidate-level constructor extraction, followed by transport of the actual
    valuation-invariant block fixed point. Recursive fibres and global lookup
    keep their universe bounds. This does not yet erase/split the parameter
    index into the compiler's finite mutual family index. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelNestedSourceExtraction NestedSourceExtraction NestedCompositionalOpening NestedFixedPoint ModelNestedInvariantFixedPoint.
From Stdlib Require Import ssreflect ssrbool.
Module ModelNestedExtractedFixedPoint (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedSourceExtraction.ModelNestedSourceExtraction Z C.
Import L.
Set Default Goal Selector "!".
Module I := ModelNestedInvariantFixedPoint.ModelNestedInvariantFixedPoint Z.
Lemma recursive_candidate_env_equal g0 kn md R S :
 vfam_le R S -> vfam_le S R -> genv_eq (gV g0 kn md R) (gV g0 kn md S).
Proof.
 intros forward backward. split; [|split; [|split]]; cbn; intros; try reflexivity.
 destruct (ind.(inductive_mind) == kn); [|reflexivity].
 apply ZFext; intros x member; apply ZFincomp in member; apply ZFincomp;
 destruct member as [bound inside]; split; try exact bound.
 - exact (forward _ _ _ _ inside).
 - exact (backward _ _ _ _ inside).
Qed.
Lemma recursive_candidate_step_equal g0 kn md R S :
 vfam_le R S -> vfam_le S R -> vfam_le (blockΨ g0 kn md R) (blockΨ g0 kn md S).
Proof.
 intros forward backward w j args x. unfold blockΨ.
 destruct (nth_error md.(ind_bodies) j) as [body|] eqn:found; [|exact (fun bad => bad)].
 pose proof (ind_agree_genv_eq _ _ w md body (recursive_candidate_env_equal g0 kn md R S forward backward)) as agree.
 intros [enough [params [member projections]]]. split; [exact enough|]. split; [|split; [|exact projections]].
 - exact (tsat_agree _ _ _ _ _ _ _ _ (fstS agree) (fun _ => eqS_refl _) params).
 - apply (sndS (in_ind_sem_v _ _ _ _ _ _)). apply (is_ctor_val_agree _ _ _ _ _ _ _ _ _ agree).
   exact (fstS (in_ind_sem_v _ _ _ _ _ _) member).
Qed.
Section Extracted.
Context (recorded : inductive -> option nat) (kn : kername) (md : mutual_inductive_body)
 (body : one_inductive_body) (templates : list (list nested_source_field)) (marker : inductive)
 (na : aname) (s : sort) (T : term)
 (single : md.(ind_bodies) = [body]) (count : md.(ind_npars) = 1)
 (parameters : md.(ind_params) = [vass na s T])
 (parsed : read_source_templates recorded marker.(inductive_mind) (mkInd kn 0) md body body.(ind_ctors) = Some templates).
Definition recursive_extracted_targets := map (fun fields => source_constructor_abstracted fields marker 0) templates.
Definition recursive_extracted_env g w A :=
 nested_marker_env g marker (mkInd kn 0) [] [tRel 0] (penv g w md [A]).
Lemma recursive_extracted_constructor g w A indices k cd fields values :
 nth_error body.(ind_ctors) k = Some cd ->
 read_source_constructor recorded (mkInd kn 0) 0 (nested_constructor_source kn md body cd) = Some fields ->
 source_constructor_foreign marker.(inductive_mind) fields ->
 ctor_fits g w md body [A] indices k values ↔
 nested_constructor_observation (recursive_extracted_env g w A) w (penv g w md [A])
   (source_constructor_abstracted fields marker 0) values indices.
Proof.
 intros found read foreign.
 pose proof (nested_observation_source_fits g w md body k cd kn 0 [A] values indices found
   ltac:(rw parameters; reflexivity)) as fits.
 destruct (read_source_constructor_sound recorded (mkInd kn 0) _ _ _ read) as [original _].
 unfold nested_constructor_source in original.
 assert (assumptions : assumption_context md.(ind_params)) by (rw parameters; repeat constructor).
 rw (expand_lets_assumption_context _ _ assumptions) in original.
 rw original in fits.
 pose proof (source_constructor_structural_observation fields (mkInd kn 0) marker g w
   (penv g w md [A]) 0 (penv g w md [A]) values indices foreign (eqS_refl _)) as observation.
 assert (parameter_value : penv g w md [A] 0 = A) by (unfold penv, ptel; rw parameters; reflexivity).
 rw parameter_value in observation.
 split; intro member; [exact (fstS observation (sndS fits member))|exact (fstS fits (sndS observation member))].
Qed.
Lemma recursive_extracted_values g w A indices x :
 x ∈ ind_sem_v g md body w (A::indices) ↔
 nested_abstracted_constructor_values (recursive_extracted_env g w A) w (penv g w md [A])
 body recursive_extracted_targets indices x.
Proof.
 pose proof (read_source_templates_parsed _ _ _ _ _ _ _ parsed) as sources.
 pose proof (in_ind_sem_v g md body w (A::indices) x) as values.
 cbn in values. rw count in values. cbn in values.
 split.
 - intro member. destruct (fstS values member) as [k [fields [value fits]]].
   pose proof fits as lookup. unfold ctor_fits in lookup.
   destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found; [|destruct lookup].
   destruct (All2_nth_error_Some k cd sources found) as [template [selected [closed [read foreign]]]].
   exists k, fields. split; [exact value|]. unfold recursive_extracted_targets. rw nth_error_map selected. cbn.
   exact (fstS (recursive_extracted_constructor g w A indices k cd template fields found read foreign) fits).
 - intros [k [fields [value fits]]]. unfold recursive_extracted_targets in fits. rw nth_error_map in fits.
   destruct (nth_error templates k) as [template|] eqn:selected; cbn in fits; [|destruct fits].
   destruct (All2_nth_error_Some_r k template sources selected) as [cd [found [closed [read foreign]]]].
   apply (sndS values). exists k, fields. split; [exact value|].
   exact (sndS (recursive_extracted_constructor g w A indices k cd template fields found read foreign) fits).
Qed.
Definition extracted_recursive_step g0 (R : vfam) : vfam := fun w j args x =>
 match j, args with
 | 0, A::indices =>
   tsat (gV g0 kn md R) w (ptel md) junk [A] ∧
   nested_abstracted_constructor_values
     (recursive_extracted_env (gV g0 kn md R) w A) w (penv (gV g0 kn md R) w md [A])
     body recursive_extracted_targets indices x ∧ projs_ok body x
 | _, _ => FalseS
 end.
Theorem extracted_recursive_step_exact g0 R w j args x :
 blockΨ g0 kn md R w j args x ↔ extracted_recursive_step g0 R w j args x.
Proof.
 unfold blockΨ, extracted_recursive_step. rw single count.
 destruct j as [|j]; [|cbn; rw nth_error_nil; split; exact (fun bad => bad)]. cbn.
 destruct args as [|A indices]; cbn.
 - split; [intros [bad _]; exact bad|intro bad; destruct bad].
 - pose proof (recursive_extracted_values (gV g0 kn md R) w A indices x) as values.
   split.
   + intros [_ [params [member projections]]]. split; [exact params|]. split; [exact (fstS values member)|exact projections].
   + intros [params [member projections]]. split; [constructor|]. split; [exact params|].
     split; [exact (sndS values member)|exact projections].
Qed.
(** Run 246: like [block_lfp] (design note R245), over the families below
    which the constructors grow; run 259: on the sets of valuations where
    the block is positive (design note R259). *)
Definition extracted_recursive_lfp g0 : vfam := fun w j args x =>
 lfp_wit g0 kn md w ∧
 (forall G, gclosed G -> G w -> forall R, vfam_inv R ->
   vfam_le_on G (extracted_recursive_step g0 R) R -> ctor_mono_below_on g0 kn md G R ->
   R w j args x).
Theorem extracted_recursive_fixed_point g0 w j args x :
 block_lfp g0 kn md w j args x ↔ extracted_recursive_lfp g0 w j args x.
Proof.
 split; intros [wit member]; split; [exact wit| |exact wit|];
 intros G closedG here R invariant closed below; refine (member G closedG here R invariant _ below);
 intros v i actual y gv step; apply (closed v i actual y gv).
 - exact (fstS (extracted_recursive_step_exact g0 R v i actual y) step).
 - exact (sndS (extracted_recursive_step_exact g0 R v i actual y) step).
Qed.
Lemma extracted_recursive_step_invariant g0 : genv_ok g0 ->
 forall R, vfam_inv R -> vfam_inv (extracted_recursive_step g0 R).
Proof.
 intros good R invariant w w' same j args x step.
 apply (fstS (extracted_recursive_step_exact g0 R w' j args x)).
 apply (blockΨ_inv g0 kn md good R invariant w w' same j args x).
 exact (sndS (extracted_recursive_step_exact g0 R w j args x) step).
Qed.
Lemma extracted_recursive_step_equal g0 R S : vfam_le R S -> vfam_le S R ->
 vfam_le (extracted_recursive_step g0 R) (extracted_recursive_step g0 S).
Proof.
 intros forward backward w j args x step. apply (fstS (extracted_recursive_step_exact g0 S w j args x)).
 apply (recursive_candidate_step_equal g0 kn md R S forward backward w j args x).
 exact (sndS (extracted_recursive_step_exact g0 R w j args x) step).
Qed.
Definition extracted_predicate_operator g0 := I.invariant_predicate_operator (extracted_recursive_step g0).
(** Run 246: the predicate operator is unbounded, so this direction needs a
    bound for the block and an operator monotone on all invariant families. *)
Theorem extracted_predicate_fixed_point g0 (good : genv_ok g0)
 (bounded : ctor_mono g0 kn md)
 (monotone : forall R S, vfam_inv R -> vfam_inv S -> vfam_le R S ->
   vfam_le (blockΨ g0 kn md R) (blockΨ g0 kn md S)) w j args x :
 block_lfp g0 kn md w j args x ↔
 nested_lfp (extracted_predicate_operator g0) (w,(j,(args,x))).
Proof.
 pose proof (I.invariant_family_predicate_extensional_lfp (extracted_recursive_step g0)
   (extracted_recursive_step_invariant g0 good) (extracted_recursive_step_equal g0) w j args x) as predicate.
 assert (family : block_lfp g0 kn md w j args x ↔ I.invariant_family_lfp (extracted_recursive_step g0) w j args x).
 { split.
   - intros member R invariant closed.
     refine (block_lfp_least_mono g0 kn md bounded monotone R invariant _ w j args x member).
     intros v i actual y step. apply closed. exact (fstS (extracted_recursive_step_exact g0 R v i actual y) step).
   - intros member. split; [exact (lfp_wit_intro _ _ _ w (fun _ => True) I (ctor_mono_on_true _ _ _ bounded))|].
     intros G hG hw R invariant closed _.
     pose (R2 := fun v k a y => G v -> R v k a y).
     assert (inv2 : vfam_inv R2).
     { intros v v' same k a y h hv'.
       exact (invariant v v' same k a y (h (proj1 hG v' v (vagree_sym' _ _ same) hv'))). }
     refine (member R2 inv2 _ hw).
     intros v i actual y step hv. apply (closed v i actual y hv).
     refine (blockΨ_eq_at _ _ _ R2 R v i actual y (gV_eq_at _ _ _ G R2 R v hG hv _ _) _).
     + intros v0 gv j0 a0 x0 z. exact (z gv).
     + intros v0 gv j0 a0 x0 z _. exact z.
     + exact (sndS (extracted_recursive_step_exact g0 R2 v i actual y) step). }
 split; intro member; [exact (fstS predicate (fstS family member))|exact (sndS family (sndS predicate member))].
Qed.
Theorem extracted_recursive_global_lookup g0 u v args x : block_noocc kn md = false ->
 x ∈ ind_of g0 kn md (mkInd kn 0) u v args ↔
 x ∈ bbnd md (subst_instance_valuation u v) 0 ∧
 extracted_recursive_lfp (block_base g0 kn md) (subst_instance_valuation u v) 0 args x.
Proof.
 intro recursive. unfold ind_of. cbn [inductive_mind inductive_ind]. rw eqb_refl recursive.
 split.
 - intro member. apply ZFincomp in member. destruct member as [bound fixed]. split; [exact bound|].
   exact (fstS (extracted_recursive_fixed_point _ _ _ _ _) fixed).
 - intros [bound fixed]. apply ZFincomp. split; [exact bound|].
   exact (sndS (extracted_recursive_fixed_point _ _ _ _ _) fixed).
Qed.
Theorem extracted_predicate_global_lookup g0 (good : genv_ok g0)
 (bounded : ctor_mono (block_base g0 kn md) kn md)
 (monotone : forall R S, vfam_inv R -> vfam_inv S -> vfam_le R S ->
   vfam_le (blockΨ (block_base g0 kn md) kn md R) (blockΨ (block_base g0 kn md) kn md S))
 u v args x : block_noocc kn md = false ->
 x ∈ ind_of g0 kn md (mkInd kn 0) u v args ↔
 x ∈ bbnd md (subst_instance_valuation u v) 0 ∧
 nested_lfp (extracted_predicate_operator (block_base g0 kn md))
   (subst_instance_valuation u v,(0,(args,x))).
Proof.
 intro recursive. unfold ind_of. cbn [inductive_mind inductive_ind]. rw eqb_refl recursive.
 pose proof (extracted_predicate_fixed_point _ (block_base_ok g0 kn md good) bounded monotone
   (subst_instance_valuation u v) 0 args x) as fixed.
 split.
 - intro member. apply ZFincomp in member. destruct member as [bound member]. split; [exact bound|exact (fstS fixed member)].
 - intros [bound member]. apply ZFincomp. split; [exact bound|exact (sndS fixed member)].
Qed.
End Extracted.
End ModelNestedExtractedFixedPoint.
