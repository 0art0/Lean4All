(* Distributed under the terms of the MIT license. *)
From Partial Require Import Partial.
(** A dynamic lifetime for derived transformation results, never a new check.
    Reference execution and all definedness/results are unchanged. *)
Definition template_syntax_scope {A} (p : partial A) : partial A := p.
Lemma template_syntax_scope_reference {A} (p : partial A) : template_syntax_scope p = p.
Proof. reflexivity. Qed.
