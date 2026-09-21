(* Distributed under the terms of the MIT license. *)
(** Endpoint typing with the two dischargeable obligations applied.

    [Typing/PCUICCumulTypingProof.cumul_typing] reduces
    [CumulTypingStatement] to seven named obligations. Two of them are
    theorems already, but their proofs live here in Conversion/, downstream
    of the file that states them, so that file has to assume them. This
    assembly applies them and leaves five.

    [ConvSubstProjStatement] comes from [deep_conv_subst_proj] and
    [CoFixProjRhsStatement] from [deep_cofix_proj_rhs], both of
    PCUICNormalCumulTyping.v. Neither uses the endpoint-typing hypothesis
    that file carries for its other wrappers, so nothing here is circular:
    they rest on unary normalization, and the cofixpoint one additionally on
    the two declaration-telescope restrictions. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICOpenStatementsCore PCUICCumulTypingCore PCUICTypeJoin.
From MetaRocq.PCUIC.Typing Require Import PCUICCumulTypingProof.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal
  PCUICAlgoConvCompleteness PCUICNormalCumulTyping.

Set Default Goal Selector "!".

Section Assembly.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.

(** The declaration-telescope restrictions are the ones the cofixpoint
    projection wrapper needs; they are the same two that the conversion
    development already carries. *)
Context (hIndLF : ind_telescope_let_free Σ)
        (hCtorLF : ctor_args_let_free Σ).

(** What is left open: the two iota reducts, the projection reduct, the
    cofixpoint-under-a-match reduct, and the match congruence's right
    endpoint. *)
Context (hCase : CaseRightStatement Σ)
        (hIota : IotaRhsStatement Σ)
        (hIotaIrrel : IotaIrrelRhsStatement Σ)
        (hCoFixCase : CoFixCaseRhsStatement Σ)
        (hProjRed : ProjRhsStatement Σ).

Theorem cumul_typing_deep : CumulTypingStatement Σ.
Proof using wfΣ norm hIndLF hCtorLF hCase hIota hIotaIrrel hCoFixCase
  hProjRed.
  exact (cumul_typing
           (deep_conv_subst_proj (Σ := Σ))
           hCase hIota hIotaIrrel hCoFixCase
           (deep_cofix_proj_rhs (Σ := Σ) hIndLF hCtorLF)
           hProjRed).
Qed.

End Assembly.
