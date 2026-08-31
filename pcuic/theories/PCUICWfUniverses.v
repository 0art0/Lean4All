(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Morphisms.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICInduction
     PCUICLiftSubst PCUICSigmaCalculus PCUICTyping PCUICCumulativity.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.

From MetaRocq.PCUIC Require Import PCUICInduction.

Section CheckerFlags.
  Context {cf:checker_flags}.

  Definition wf_levelb Σ l :=
    LevelSet.mem l (global_ext_levels Σ).

  Definition wf_level Σ l :=
    LevelSet.In l (global_ext_levels Σ).

  Definition wf_universeb Σ (u : Universe.t) : bool :=
    LevelExprSet.for_all (fun l => LevelSet.mem (LevelExpr.get_level l) (global_ext_levels Σ)) u.

  Definition wf_level_instance Σ u :=
    Forall (wf_level Σ) u.

  Definition wf_level_instanceb Σ u :=
    forallb (wf_levelb Σ) u.

  Definition wf_instance Σ (u : Instance.t) :=
    Forall (wf_universe Σ) u.

  Definition wf_instanceb Σ (u : Instance.t) :=
    forallb (wf_universeb Σ) u.

  Section WfUniverses.
    Context (Σ : global_env_ext).

    Fixpoint on_universes fu fc t :=
      match t with
      | tSort s => Sort.on_sort fu true s
      | tApp t u
      | tProd _ t u
      | tLambda _ t u => on_universes fu fc t && on_universes fu fc u
      | tCase _ p c brs =>
        [&&
        forallb fu p.(puinst),
        forallb (on_universes fu fc) p.(pparams) ,
        test_context (fc #|p.(puinst)|) p.(pcontext) ,
        on_universes fu fc p.(preturn) ,
        on_universes fu fc c &
        forallb (test_branch (fc #|p.(puinst)|) (on_universes fu fc)) brs ]
      | tLetIn _ t t' u =>
        [&& on_universes fu fc t , on_universes fu fc t' & on_universes fu fc u]
      | tProj _ t => on_universes fu fc t
      | tFix mfix _ | tCoFix mfix _ =>
        forallb (fun d => on_universes fu fc d.(dtype) && on_universes fu fc d.(dbody)) mfix
      | tConst _ u | tInd _ u | tConstruct _ _ u => forallb fu u
      | tEvar _ args => forallb (on_universes fu fc) args
      | tPrim p => test_primu (fun x => fu x) (on_universes fu fc) p
      | _ => true
      end.

    Definition wf_universes t := on_universes (wf_universeb Σ) closedu t.
    Definition wf_sortb s := Sort.on_sort (wf_universeb Σ) true s.

    End WfUniverses.

End CheckerFlags.
