(** Run 15 (K'): verdict tests for [mvp_infer_x] on the M2 opaque key
    [fun j => match j with O => nat | S _ => nat end] (target reference
    replaced by [nat], as in the gate's abstracted form). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntaxTests NestedMvpCompileTests NestedMvpInfer NestedMvpInferX.

Definition r15_jcase (T : term) := tCase (mk_case_info (mkInd nmc_nat_name 0) 0 Relevant)
 {| puinst := []; psort := Sort.type1; pparams := []; pindices := [];
    pcontext := [vass nm_name Sort.type0 nmc_nat]; preturn := tSort Sort.type0 |}
 (tRel 0) [{| bcontext := []; bbody := T |}; {| bcontext := [vass nm_name Sort.type0 nmc_nat]; bbody := nmc_nat |}].
Definition r15_key (T : term) := tLambda nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) (r15_jcase T).
Definition r15_key_ty := tProd nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0).

Example r15_inferx_key :
  mvp_check_x (lookup_global nmc_mix_env) mvp_mono_inst mvp_sort_free [] (r15_key nmc_nat) r15_key_ty = true.
Proof. vm_compute. reflexivity. Qed.

(** With a hole variable [x : Type0] in place of the target reference. *)
Example r15_inferx_hole :
  mvp_check_x (lookup_global nmc_mix_env) mvp_mono_inst mvp_sort_free
    [vass nm_name Sort.type1 (tSort Sort.type0)] (r15_key (tRel 1)) (lift0 1 r15_key_ty) = true.
Proof. vm_compute. reflexivity. Qed.

(** A mistyped branch is refused. *)
Example r15_inferx_bad :
  mvp_check_x (lookup_global nmc_mix_env) mvp_mono_inst mvp_sort_free [] (r15_key (tRel 0)) r15_key_ty = false.
Proof. vm_compute. reflexivity. Qed.
