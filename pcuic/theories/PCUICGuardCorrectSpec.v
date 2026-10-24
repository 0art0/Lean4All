(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils
     PCUICEquality PCUICTyping PCUICSigmaCalculus
     PCUICNamelessDef PCUICRenameDef PCUICInstDef PCUICWeakeningEnv.

(** * Blocks and obligations under substitution

    The operations on recursive blocks and on their obligations that the
    laws of [PCUICGuardSpecification.GuardCheckerCorrect] are stated with. *)

(* A definition's recorded sort moves under a universe instance, as it does in
   [subst_instance_constr] at [tFix], so this is [map_def_su]: the laws
   have to speak about the mfixpoint the instantiation of a [tFix] node actually
   contains. *)
Definition subst_instance_mfix (mfix : mfixpoint) u :=
  map (map_def_su (subst_instance_sort u) (subst_instance u) (subst_instance u)) mfix.

Definition inst_mfix (mfix : mfixpoint) σ := map (map_def (inst σ) (inst (up (List.length mfix) σ))) mfix.

Definition rename_mfix (mfix : mfixpoint) f := map (map_def (rename f) (rename (shiftn (List.length mfix) f))) mfix.

(** The obligations of a block under instantiation and universe
    instantiation. *)
Definition inst_ob σ (ob : fix_obligation) : fix_obligation :=
  {| ob_ctx := inst_context σ ob.(ob_ctx);
     ob_term := inst (up #|ob.(ob_ctx)| σ) ob.(ob_term);
     ob_type := inst (up #|ob.(ob_ctx)| σ) ob.(ob_type);
     ob_sort := ob.(ob_sort) |}.

Definition si_ob u (ob : fix_obligation) : fix_obligation :=
  {| ob_ctx := subst_instance u ob.(ob_ctx); ob_term := subst_instance u ob.(ob_term);
     ob_type := subst_instance u ob.(ob_type); ob_sort := subst_instance_sort u ob.(ob_sort) |}.
