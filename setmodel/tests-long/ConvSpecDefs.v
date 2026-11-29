(* Distributed under the terms of the MIT license. *)
(** * Long test of the run 151 wrapper gate on [(convSpec0, md) :: rest0]: data

    NOT part of the default build.  Only DEFINES data; evaluates nothing.
    - [cs_kn], [cs_md], [cs_rest0]: the first replaced container of [typing]
      (convSpec0) as a top block over the declarations that precede it in the
      elaborated environment of [typing] (the TOPC route of the run 122-150
      probes, [design/upb-recorder/r150/hdrR.v]); [cs_U] the universes of
      [typing_environment].
    - [cs_tpos], [t_kn], [t_md], [t_rest]: the block [term] of [cs_rest0]
      (entry 366 counted from the end, position 597 from the head; 365 and 593 before run 153), the only
      block of [cs_rest0] that the old step rejects (probe 148d).
    - [P150], [NEW421], [uo421]: the run 150 universe pairs
      (Type@MSetInterface.28, Type@Universes.2303) and (Type@Universes.2303,
      Type@Universes.2081), certified true in Rocq ([P150_certb] in
      [ConvSpecC3.v]; record [design/upb-recorder/r151/cert/]), and the
      certified table of 421 pairs = [NEW419] (run 129) ++ [P150]; [orc421]
      its oracle.
    - [FoldT]: the module type of the wrapper module, so that the parallel
      parts [ConvSpecA/B/T/C1/C2/C3.v] state their facts about ONE instance
      of [ModelNestedBornFold] (applied in [ConvSpec.v]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import SetTheory NestedMvpInfer NestedMvpTarget NestedMvpMutualizeK NestedMvpMutualizeKK NestedMvpOrcTab.
From MetaRocq.SetModel Require Import ModelNestedBornFold.
Require Import TypingAcceptanceDefs TypingAcceptanceDefs3.
Local Open Scope bs_scope.

Fixpoint cs_find (l : global_declarations) : option ((kername × mutual_inductive_body) × global_declarations) :=
  match l with
  | [] => None
  | (k, InductiveDecl m) :: l' => if mvp_k_replb cs k m then Some (k, m, l') else cs_find l'
  | _ :: l' => cs_find l'
  end.
Definition cs_top := cs_find rest.
Definition cs_kn : kername := match cs_top with Some (k, _, _) => k | None => kn end.
Definition cs_md : mutual_inductive_body := match cs_top with Some (_, m, _) => m | None => md end.
Definition cs_rest0 : global_declarations := match cs_top with Some (_, _, l) => l | None => rest end.
Definition cs_U : ContextSet.t := typing_environment.(PCUICEnvironment.universes).
Definition cs_Σ : global_env := mk_global_env cs_U ((cs_kn, InductiveDecl cs_md) :: cs_rest0) Retroknowledge.empty.

Definition cs_tpos : nat := 597.
(* 593 before the merge of fully-annotated-syntax in run 152 (4 new declarations below [term] in the quoted typing environment); run 153. *)
Definition t_kn : kername := match skipn cs_tpos cs_rest0 with (k, _) :: _ => k | [] => kn end.
Definition t_md : mutual_inductive_body :=
  match skipn cs_tpos cs_rest0 with (_, InductiveDecl m) :: _ => m | _ => md end.
Definition t_rest : global_declarations := tl (skipn cs_tpos cs_rest0).

Definition s28 := mk [(Level.level "Stdlib.MSets.MSetInterface.28", 0)].
Definition s2303 := mk [(Level.level "MetaRocq.Common.Universes.2303", 0)].
Definition s2081 := mk [(Level.level "MetaRocq.Common.Universes.2081", 0)].
Definition P150 : list (sort * sort) := [(s28, s2303); (s2303, s2081)].
Definition NEW421 : list (sort * sort) := NEW419 ++ P150.
Definition uo421 (s s' : sort) : bool := (s == s') || existsb (fun p => (p.1 == s) && (p.2 == s')) NEW421.
Definition orc421 : mvp_orc := orcu uo421.

Module Type FoldT (Z : IZFU) (C : ChoiceOp Z).
Include ModelNestedBornFold.ModelNestedBornFold Z C.
End FoldT.
