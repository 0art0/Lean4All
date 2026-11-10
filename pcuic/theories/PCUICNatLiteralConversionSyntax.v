(* Distributed under the terms of the MIT license. *)
(** The one-step literal view is closed under local renaming and substitution.
    No unary numeral expansion is involved. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCumulativitySpec PCUICSigmaCalculus.
Local Open Scope sigma_scope.
Lemma rename_nat_literal_view f ind value :
 rename f (nat_literal_view ind value) = nat_literal_view ind value.
Proof. unfold nat_literal_view;destruct (NatLit.pred_view value);reflexivity. Qed.
Lemma inst_nat_literal_view σ ind value :
 (nat_literal_view ind value).[σ] = nat_literal_view ind value.
Proof. unfold nat_literal_view;destruct (NatLit.pred_view value);reflexivity. Qed.
#[global] Hint Rewrite rename_nat_literal_view inst_nat_literal_view : sigma.
