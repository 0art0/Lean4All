(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config uGraph EnvMap.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics
     PCUICLiftSubst PCUICUnivSubst PCUICSigmaCalculus PCUICTyping 
     PCUICReflect PCUICEquality
     PCUICPosition PCUICCumulativity PCUICSN
     PCUICPretty PCUICSize
     PCUICWfUniverses
     PCUICGlobalEnv
     (* Used for support lemmas *)
     PCUICWfUniverses
     PCUICClosed 
     PCUICOnFreeVars. 

From MetaRocq.SafeChecker Require Import PCUICErrors PCUICWfEnv.
(* PCUICEqualityDec PCUICSafeReduce PCUICSafeConversion PCUICWfReduction PCUICTypeChecker.*)

From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool ssrfun.

Local Set Keyed Unification.
Set Equations Transparent.

Import MRMonadNotation.
From Stdlib Require Import Morphisms.

Implicit Types (cf : checker_flags).

(* Global Instance proper_add_uctx cstrs : Morphisms.Proper (Equal_graph ==> Equal_graph)%signature (push_uctx cstrs).
Proof.
  intros g g' eq. rewrite /add_uctx; cbn.
  split. cbn. now rewrite (proj1 eq).
  cbn. split => //.
  rewrite /add_level_edges. now rewrite (proj1 (proj2 eq)).
  apply eq.
Qed. *)


Definition cs_equal (x y : ContextSet.t) : Prop :=
  LevelSet.Equal x.1 y.1 /\ UnivConstraintSet.Equal x.2 y.2.


  (* Global Instance make_graph_proper : Proper (gcs_equal ==> Equal_graph) make_graph.
  Proof.
    intros [v c] [v' c'] [eqv eqc]; cbn.
    unfold make_graph; cbn in *.
    split; cbn; auto.
    split; cbn; try reflexivity.
    now rewrite eqc eqv.
  Qed.*)
  Require Import SetoidTactics.

(** It otherwise tries [auto with *], very bad idea. *)
Ltac Corelib.Program.Tactics.program_solve_wf ::=
  match goal with
  | |- @Wf.well_founded _ _ => auto with subterm wf
  | |- ?T => match type of T with
                | Prop => auto
                end
  end.


Definition check_eq_true_lazy@{u u0 u1} {T : Type@{u} -> Type@{u0}} {E : Type@{u1}} {M : Monad T} {ME : MonadExc E T} (b : bool) (fe : unit -> E) : T b :=
  if b as b0 return (T b0) then ret eq_refl else raise (fe tt).


Section CheckEnv.
  Context {cf:checker_flags} {nor : normalizing_flags}.

  Context (X_impl : abstract_env_impl).

  Definition X_env_ext_type := X_impl.π2.π1.

  Definition X_env_type := X_impl.π1.

  Implicit Type X_ext : X_env_ext_type.

  Implicit Type X : X_env_type.


(*  Local Definition gX := abstract_env_rel Σ. *)

  Local Definition heΣ X Σ (wfΣ : abstract_env_rel X Σ) :
    ∥ wf Σ ∥ :=  abstract_env_wf _ wfΣ.

  Local Definition hΣ X_ext Σ (wfΣ : abstract_env_ext_rel X_ext Σ) :
    ∥ wf Σ ∥ := abstract_env_ext_sq_wf _ _ _ wfΣ.

  Definition abstract_env_ext_empty := @abstract_env_empty_ext _ X_impl abstract_env_empty.

  Definition EnvCheck_X_env_ext_type {cf:checker_flags} := EnvCheck X_env_ext_type.

  Instance Monad_EnvCheck_X_env_ext_type {cf:checker_flags} : Monad EnvCheck_X_env_ext_type := _.

  Definition check_wf_env_ext_prop X X_ext ext :=
      (forall Σ : global_env, abstract_env_rel X Σ -> abstract_env_ext_rel X_ext (Σ, ext))
      /\ (forall Σ : global_env_ext, abstract_env_ext_rel X_ext Σ -> abstract_env_rel X Σ.1).


Theorem typecheck_program (p : program) φ
    (* this is the hypothesis we need, idk how to simplify it or appropriately generalize it, maybe use check_wf_env_ext_prop to simplify Σ0 ∼_ext X' into _ ∼ X so that we get an equality? *)
    {normalization_in
      : forall (g : global_decl) (Hdecls' : nat) X,
        (forall Σ0 : global_env,
            Σ0 ∼ X ->
            Σ0 =
              {|
                universes := p.1;
                declarations := skipn Hdecls' (declarations p.1);
                retroknowledge := retroknowledge p.1
              |}) ->
        forall X' : X_env_ext_type,
          check_wf_env_ext_prop X X' (universes_decl_of_decl g) ->
          forall Σ0 : global_env_ext, wf_ext Σ0 -> Σ0 ∼_ext X' -> NormalizationIn Σ0}
    {normalization_in'
      : forall x : X_env_ext_type,
        (p.1, φ) ∼_ext x -> forall Σ : global_env_ext, wf_ext Σ -> Σ ∼_ext x -> NormalizationIn Σ}
    : EnvCheck_X_env_ext_type (∑ A:term, { X: X_env_ext_type | ∥ abstract_env_ext_rel X (p.1, φ) ×
                                                          wf_ext (p.1, φ) × (p.1, φ) ;;; [] |- p.2 : A ∥}).
Admitted.
End CheckEnv. 

