(* Distributed under the terms of the MIT license. *)
(** Identify the direct nonrecursive branch of the actual global model with
    its block fixed point. No recursive-family bound or monotonicity premise
    is needed when original constructor metadata contains no recursive head. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv PCUICNormalInjectivity.
From MetaRocq.SetModel Require Import SetTheory SetLogic SupportedSpec NestedFixedPoint ModelNestedStagedUniformity ModelNestedSupportedSlices.
Module ModelNestedNonrecursiveFixedPoint (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedSupportedSlices.ModelNestedSupportedSlices Z C.
Import L.
Set Default Goal Selector "!".
Section Checked.
Context {cf : checker_flags} univs retro kn (md : mutual_inductive_body) rest
 (wfbase : wf (mk_global_env univs rest retro)) (fresh : fresh_global kn rest)
 (modeled : env_model (mk_global_env univs rest retro)) (legal : on_udecl univs md.(ind_universes))
 (checked : on_inductive (lift_typing typing) (mk_global_env univs rest retro,md.(ind_universes)) kn md)
 (nonrecursive : block_noocc kn md = true).
Let base := block_base (genv_of rest) kn md.
Let empty : vfam := fun _ _ _ _ => FalseS.
Lemma nonrecursive_outside R : genv_agree (fun c => negb (kn == c)) (gV base kn md R) (genv_of rest).
Proof.
 have different : forall c, negb (kn == c) -> (c == kn) = false.
 { intros c absent. destruct (eqb_spec c kn) as [same|]; [subst; rw eqb_refl in absent; discriminate|reflexivity]. }
 split; [|split; [|split]]; cbn; intros; try reflexivity.
 - now rw (different _ H).
 - unfold ctor_of. now rw (different _ H).
 - unfold branch_of. now rw (different _ H).
Qed.
Lemma nonrecursive_source_agreement R w j body : nth_error md.(ind_bodies) j = Some body ->
 ind_agree (gV base kn md R) w (genv_of rest) w md body.
Proof.
 intro found. apply (ind_agree_noocc (declared_name (mk_global_env univs rest retro)) _ _ w kn).
 - exact (gV_agree_rest univs retro kn md rest R fresh).
 - exact (bo_params _ _ _ (block_ok_arities univs retro kn md rest wfbase modeled legal checked)).
 - intros; reflexivity.
 - apply nonrecursive_outside.
 - exact (block_noocc_ctors _ _ _ _ nonrecursive found).
Qed.
Definition nonrecursive_values : vfam := fun w j args x =>
 match nth_error md.(ind_bodies) j with
 | Some body => pars_fit (genv_of rest) md w args ∧
     x ∈ ind_sem_v (genv_of rest) md body w args ∧ projs_ok body x
 | None => FalseS
 end.
Lemma nonrecursive_step R w j args x :
 blockΨ base kn md R w j args x ↔ nonrecursive_values w j args x.
Proof.
 unfold blockΨ, nonrecursive_values. destruct (nth_error md.(ind_bodies) j) as [body|] eqn:found;
 [|split; intro bad; exact bad].
 have agreement := nonrecursive_source_agreement R w j body found.
 split.
 - intros [enough [params [member projections]]]. split; [split; [exact enough|]|split; [|exact projections]].
   + exact (tsat_agree _ _ _ _ _ _ _ _ (fstS agreement) (fun _ => eqS_refl _) params).
   + apply (sndS (in_ind_sem_v _ _ _ _ _ _)).
     apply (is_ctor_val_agree _ _ _ _ _ _ _ _ _ agreement).
     exact (fstS (in_ind_sem_v _ _ _ _ _ _) member).
 - intros [[enough params] [member projections]]. split; [exact enough|]. split; [|split; [|exact projections]].
   + exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS agreement)) (fun _ => eqS_refl _) params).
   + apply (sndS (in_ind_sem_v _ _ _ _ _ _)).
     apply (is_ctor_val_agree _ _ _ _ _ _ _ _ _ (ind_agree_sym _ _ _ _ _ _ agreement)).
     exact (fstS (in_ind_sem_v _ _ _ _ _ _) member).
Qed.
Lemma nonrecursive_values_invariant : vfam_inv nonrecursive_values.
Proof.
 assert (zero_invariant : vfam_inv empty). { intros w w' same j args x bad; exact bad. }
 pose proof (blockΨ_inv base kn md (block_base_ok _ _ _ (genv_of_ok rest)) empty zero_invariant) as step_invariant.
 intros w w' same j args x member. apply (fstS (nonrecursive_step empty w' j args x)).
 apply (step_invariant w w' same j args x). exact (sndS (nonrecursive_step empty w j args x) member).
Qed.
Theorem nonrecursive_block_fixed_point w j args x :
 block_lfp base kn md w j args x ↔ nonrecursive_values w j args x.
Proof.
 split.
 - intro member. apply (member nonrecursive_values nonrecursive_values_invariant).
   intros v i actual value step. exact (fstS (nonrecursive_step nonrecursive_values v i actual value) step).
 - intros member R invariant closed. apply closed.
   exact (sndS (nonrecursive_step R w j args x) member).
Qed.
Theorem nonrecursive_global_fixed_point ind u v args x : ind.(inductive_mind) = kn ->
 x ∈ ind_of (genv_of rest) kn md ind u v args ↔
 block_lfp base kn md (subst_instance_valuation u v) ind.(inductive_ind) args x.
Proof.
 intro owner. unfold ind_of. rw owner eqb_refl nonrecursive.
 destruct (nth_error md.(ind_bodies) ind.(inductive_ind)) as [body|] eqn:found.
 - split.
   + intro member. apply ZFincomp in member. destruct member as [value [params projections]].
     apply (sndS (nonrecursive_block_fixed_point _ _ _ _)).
     unfold nonrecursive_values. rw found. split; [exact params|]. now split.
   + intro member. apply (fstS (nonrecursive_block_fixed_point _ _ _ _)) in member.
     unfold nonrecursive_values in member. rw found in member. destruct member as [params [value projections]].
     apply ZFincomp. split; [exact value|]. now split.
 - split.
   + intro impossible. destruct (ZFinempty _ impossible).
   + intro member. apply (fstS (nonrecursive_block_fixed_point _ _ _ _)) in member.
     unfold nonrecursive_values in member. rw found in member. destruct member.
Qed.
End Checked.
(** The recursive branch retains the global model's explicit value-universe
    guard. Specialization must not silently discard it. *)
Definition global_specialization_guard kn md w x : SProp :=
 if block_noocc kn md then TrueS else x ∈ bbnd md w 0.
Section Lookup.
Context {cf : checker_flags} univs retro kn (md : mutual_inductive_body) rest
 (wfbase : wf (mk_global_env univs rest retro)) (fresh : fresh_global kn rest)
 (modeled : env_model (mk_global_env univs rest retro)) (legal : on_udecl univs md.(ind_universes))
 (checked : on_inductive (lift_typing typing) (mk_global_env univs rest retro,md.(ind_universes)) kn md)
 (supported : supported_decl kn md) (plain : plain_positivity kn md).
Let Σ := (mk_global_env univs ((kn,InductiveDecl (arities_decl md))::rest) retro,md.(ind_universes)).
Context n body (single : md.(ind_bodies) = [body]) (bound : n <= context_assumptions md.(ind_params))
 (certificates : All (fun cd => staged_uniform_source (cumulSpec0 typing) Σ (mkInd kn 0)
   (abstract_ind_instance md) n (firstn n (to_extended_list (smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd)) body.(ind_ctors))
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}.
Theorem supported_global_specialization_exact prefix u v args x
 (valid : slice_lawful md (global_ext_constraints Σ) (subst_instance_valuation u v))
 (chosen : firstn n args ≡ prefix) :
 x ∈ ind_of (genv_of rest) kn md (mkInd kn 0) u v args ↔
 global_specialization_guard kn md (subst_instance_valuation u v) x ∧
 nested_lfp (completed_uniform_specialization univs retro kn md rest n prefix)
   (subst_instance_valuation u v,(0,(skipn n args,x))).
Proof.
 pose proof (supported_uniform_specialization_exact univs retro kn md rest wfbase fresh modeled legal checked
   supported plain n body single bound certificates hInj hHeads prefix (subst_instance_valuation u v) args x valid chosen) as specialization.
 unfold global_specialization_guard. destruct (block_noocc kn md) eqn:which.
 - pose proof (nonrecursive_global_fixed_point univs retro kn md rest wfbase fresh modeled legal checked which
     (mkInd kn 0) u v args x eq_refl) as direct.
   split.
   + intro member. split; [exact ttS|exact (fstS specialization (fstS direct member))].
   + intros [_ member]. exact (sndS direct (sndS specialization member)).
 - unfold ind_of. cbn. rw eqb_refl which. unfold fib.
   split.
   + intro member. apply ZFincomp in member. destruct member as [small actual].
     split; [exact small|exact (fstS specialization actual)].
   + intros [small specialized]. apply ZFincomp. split; [exact small|exact (sndS specialization specialized)].
Qed.
End Lookup.
End ModelNestedNonrecursiveFixedPoint.
