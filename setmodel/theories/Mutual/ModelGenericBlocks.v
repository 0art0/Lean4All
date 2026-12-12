(* Distributed under the terms of the MIT license. *)
(** * M6 (B1): the plain-block extension proofs over an arbitrary global
      interpretation

    [env_model_cons], Section Rec, [block_ok] and [block_ok_of] of
    ModelGlobal.v / ModelRelBlock.v / ModelBlocks.v state the extension of a
    modelled environment by one declaration for the canonical interpretation
    [genv_of].  This file restates them, copied and generalised, for an
    arbitrary interpretation [g] of the declarations before the new one:
    the extended interpretation is [step_of g kn d] (the constant step, or
    [block_step g kn mdecl]), and the premise and conclusion are
    [realized_env_model] instead of [env_model].  Instantiating [g :=
    genv_of rest] gives back the originals, which are left unchanged.

    Everything lives in the submodule [G], so the copied names shadow the
    originals only there. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICWeakeningEnv PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetTheory
  SupportedSpec ModelRealizedEnv.
From MetaRocq.PCUIC Require Import PCUICNestedPositivity.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import GuardShape PositivityShape.

Set Default Goal Selector "!".

Module ModelGenericBlocks (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelRealizedEnv.ModelRealizedEnv Z C.
Import L.

Module G.

(** Run 221: the block development over any interpretation [g] is [GM]
    (in [ModelGlobal]) and [GMB] (in [ModelBlocks]), generic in the
    universe premise of the model; [G] keeps the names of its realized
    instance, whose premise is the universe constraints. *)
Abbreviation block_ok := GM.block_ok.
Abbreviation decl_ok := GM.decl_ok.
Abbreviation gAr := GM.gAr.

Section Gen.
Context {g : genv}.

Theorem env_model_cons {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} univs retro kn d rest (Σ0 : global_env) :
  wf Σ0 -> Σ0.(universes) = univs -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  decl_ok (mk_global_env univs rest retro) g kn d ->
  realized_env_model (mk_global_env univs ((kn, d) :: rest) retro) (step_of g kn d).
Proof. exact (GM.env_model_cons (g:=g) (fun Σ φ v => satisfies v (global_ext_constraints (Σ, φ))) (fun _ _ _ _ _ _ h => h) univs retro kn d rest Σ0). Qed.

Lemma block_ok_arities {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} univs retro kn mdecl rest :
  wf (mk_global_env univs rest retro) ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  block_ok (mk_global_env univs rest retro) g kn (arities_decl mdecl).
Proof. exact (GM.block_ok_arities (g:=g) (fun Σ φ v => satisfies v (global_ext_constraints (Σ, φ))) (fun _ _ _ h => h) (fun _ => shape_guard_sound) univs retro kn mdecl rest). Qed.

Lemma arities_rec_sound {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} univs retro kn mdecl rest φ (X : vfam) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro) (block_step g kn (arities_decl mdecl)) ->
  vfam_inv X ->
  fix_blocks (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) (gAr g kn mdecl X) ->
  (forall u v j idecl args,
     consistent_instance_ext (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
       mdecl.(ind_universes) u ->
     satisfies v (global_ext_constraints
       (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)) ->
     nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
     pars_fit (gAr g kn mdecl X) mdecl (subst_instance_valuation u v) args ->
     fib (bbnd mdecl (subst_instance_valuation u v)) (X (subst_instance_valuation u v)) j args ∈
       𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort))) ->
  (forall Γ t T,
    (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) ⨾ Γ ⊢ t : T ->
    Pty (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
      (gAr g kn mdecl X) Γ t T) ×
  (forall Γ  t u A,
    (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) ⨾
      Γ ⊢ t ≡ u : A ->
    Pcm (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
      (gAr g kn mdecl X) Γ  t u A).
Proof. exact (GM.arities_rec_sound (g:=g) (fun Σ φ v => satisfies v (global_ext_constraints (Σ, φ))) (fun _ _ _ h => h) (fun _ => shape_guard_sound) univs retro kn mdecl rest φ X). Qed.

Lemma ind_closed_typed {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} univs retro kn mdecl rest :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  forall i idecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
  ind_closed (fun c => (kn == c) || declared_name (mk_global_env univs rest retro) c) mdecl idecl.
Proof. exact (GMB.ind_closed_typed (g:=g) (fun Σ φ v => satisfies v (global_ext_constraints (Σ, φ))) (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ => shape_guard_sound) univs retro kn mdecl rest). Qed.

Lemma block_ok_of {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape} univs retro kn mdecl rest :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  supported_decl kn mdecl -> plain_decl kn mdecl ->
  block_ok (mk_global_env univs rest retro) g kn mdecl.
Proof.
  intros wfr hfresh IH hud hoi hsup hpl.
  exact (GMB.block_ok_of (g:=g) (fun Σ φ v => satisfies v (global_ext_constraints (Σ, φ))) (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ => shape_guard_sound) univs retro kn mdecl rest wfr hfresh IH hud hoi hsup (GMB.shape_of_plain univs retro kn mdecl rest hpl)).
Qed.

End Gen.

(** ** The generic extension steps *)

(** A declaration checked against the environment before it extends a
    realized model over any interpretation [g] (the original
    [env_model_cons] is the case [g := genv_of rest]). *)
Theorem realized_cons_decl {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} univs retro kn d rest (g : genv) (Σ0 : global_env) :
  wf Σ0 -> Σ0.(universes) = univs -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  decl_ok (mk_global_env univs rest retro) g kn d ->
  realized_env_model (mk_global_env univs ((kn, d) :: rest) retro) (step_of g kn d).
Proof. exact (env_model_cons (g:=g) univs retro kn d rest Σ0). Qed.

(** A constant step. *)
Theorem realized_cons_const {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} univs retro kn cb rest (g : genv) (Σ0 : global_env) :
  wf Σ0 -> Σ0.(universes) = univs -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  decl_ok (mk_global_env univs rest retro) g kn (ConstantDecl cb) ->
  realized_env_model (mk_global_env univs ((kn, ConstantDecl cb) :: rest) retro)
    (mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)).
Proof. exact (env_model_cons (g:=g) univs retro kn (ConstantDecl cb) rest Σ0). Qed.

(** A supported plain block, checked against the environment before it,
    extends a realized model over any [g] by [block_step g kn mdecl]. *)
Theorem realized_cons_block_pos {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} univs retro kn mdecl rest (g : genv) :
  positivity_sound ->
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  supported_decl kn mdecl -> plain_decl kn mdecl ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl mdecl) :: rest) retro) (block_step g kn mdecl).
Proof.
  intros hpos wfr hfresh IH hud hoi hs hp.
  exact (hpos _ (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h) g univs retro kn mdecl rest wfr hfresh IH hud hoi hs
           (GMB.shape_of_plain (g:=g) univs retro kn mdecl rest hp)).
Qed.

(** The same for a criterion with [PositivityShape], such as the
    production criterion of PCUIC. *)
Theorem realized_cons_block {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape} univs retro kn mdecl rest (g : genv) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  supported_decl kn mdecl -> plain_decl kn mdecl ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl mdecl) :: rest) retro) (block_step g kn mdecl).
Proof. exact (realized_cons_block_pos univs retro kn mdecl rest g comparison_positivity_sound). Qed.

End G.

End ModelGenericBlocks.
