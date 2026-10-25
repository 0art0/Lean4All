(** * Environments without primitive values

    [type_Prim] types a primitive value only when the environment's
    retroknowledge names the constant standing for its type.  An
    environment whose retroknowledge is empty therefore types no
    primitive value at all.  The executable checkers of this
    development do not infer or compare primitive values; their
    soundness and completeness statements assume such an environment
    through the class [PrimitiveFree]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitive.
From Equations.Prop Require Import DepElim.

Definition primitive_free (Σ : global_env) : Prop :=
  Σ.(retroknowledge) = Retroknowledge.empty.

Class PrimitiveFree (Σ : global_env_ext) : Prop :=
  primitive_free_ext : primitive_free Σ.1.

Lemma primitive_free_constant Σ tag :
  primitive_free Σ -> primitive_constant Σ tag = None.
Proof. intro h. unfold primitive_constant. rewrite h. now destruct tag. Qed.

Lemma typing_tPrim_absurd {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
  {hfree : PrimitiveFree Σ} {Γ p T} : Σ ;;; Γ |- tPrim p : T -> False.
Proof.
  intro h. depind h; [|eauto].
  rewrite (primitive_free_constant _ _ hfree) in e. discriminate e.
Qed.

(** Extending the declarations keeps the retroknowledge, so the class
    propagates to every environment built by prepending declarations. *)
#[global] Instance primitive_free_add_global_decl (Σ : global_env_ext) d
  {hfree : PrimitiveFree Σ} : PrimitiveFree (add_global_decl Σ.1 d, Σ.2).
Proof. exact hfree. Qed.

#[global] Instance primitive_free_arities_env (Σ : global_env_ext) kn mdecl
  {hfree : PrimitiveFree Σ} : PrimitiveFree (arities_env Σ kn mdecl).
Proof. exact hfree. Qed.
