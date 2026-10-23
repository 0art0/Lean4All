(* Distributed under the terms of the MIT license. *)
(** * The normal form of Template terms: tests

    [contract_heads] on the shapes of the checker's eta-expansion (and
    on near misses it must keep), [strip_casts] and [norm_term] on
    [ExportTests.every_constructor], and [norm_template] on a quoted
    environment.  Terms with universes are compared through their printed
    files (see [ExportTests]). *)
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJsonEnv TemplateContract ExportTests.
Import ListNotations.
Local Open Scope bs_scope.
Set Default Goal Selector "!".

Definition I := ind_nat.
Definition A := tSort Sort.sProp.
Definition B := tnat.

(** ** [contract_heads] *)

Example contract_lambda : contract_heads (tLambda (na "x") A (tApp (tInd I []) [tRel 0])) = tInd I [].
Proof. vm_compute. reflexivity. Qed.

Example contract_two_lambdas :
  contract_heads (tLambda (na "x") A (tLambda (na "y") B (tApp (tConstruct I 1 []) [tRel 1; tRel 0])))
  = tConstruct I 1 [].
Proof. vm_compute. reflexivity. Qed.

Example contract_applied :
  contract_heads (tApp (tLambda (na "x") A (tApp (tInd I []) [tRel 0])) [tRel 3])
  = tApp (tInd I []) [tRel 3].
Proof. vm_compute. reflexivity. Qed.

(** A let-bound entry of the telescope has no variable in [ext_list]. *)
Example contract_let :
  contract_heads (tLambda (na "x") A (tLetIn (na "z") (tRel 0) B (tApp (tInd I []) [tRel 1])))
  = tInd I [].
Proof. vm_compute. reflexivity. Qed.

(** Bottom-up: the inner [λy. I y] is contracted first. *)
Example contract_inner :
  contract_heads (tLambda (na "x") A (tLambda (na "y") B (tApp (tInd I []) [tRel 0])))
  = tLambda (na "x") A (tInd I []).
Proof. vm_compute. reflexivity. Qed.

Example keep_no_args : contract_heads (tLambda (na "x") A (tInd I [])) = tLambda (na "x") A (tInd I []).
Proof. vm_compute. reflexivity. Qed.

Example keep_wrong_var :
  contract_heads (tLambda (na "x") A (tLambda (na "y") B (tApp (tInd I []) [tRel 1])))
  = tLambda (na "x") A (tLambda (na "y") B (tApp (tInd I []) [tRel 1])).
Proof. vm_compute. reflexivity. Qed.

Example keep_repeated_var :
  contract_heads (tLambda (na "x") A (tApp (tInd I []) [tRel 0; tRel 0]))
  = tLambda (na "x") A (tApp (tInd I []) [tRel 0; tRel 0]).
Proof. vm_compute. reflexivity. Qed.

Example keep_constant :
  contract_heads (tLambda (na "x") A (tApp (tConst kn_nat []) [tRel 0]))
  = tLambda (na "x") A (tApp (tConst kn_nat []) [tRel 0]).
Proof. vm_compute. reflexivity. Qed.

(** ** [strip_casts], [norm_term] *)

Definition same_term (t t' : term) : bool := String.eqb (print_term_file t) (print_term_file t').

(** A cast in the head of an application disappears and the spine is
    flattened. *)
Example strip_cast_head :
  strip_casts (tApp (tCast (tApp (tConst kn_nat []) [tRel 0]) Cast A) [tRel 1])
  = tApp (tConst kn_nat []) [tRel 0; tRel 1].
Proof. vm_compute. reflexivity. Qed.

Example strip_every_constructor :
  let t := strip_casts every_constructor in
  exportable t && cast_free t && same_term (strip_casts t) t = true.
Proof. vm_compute. reflexivity. Qed.

Example norm_every_constructor :
  let t := norm_term every_constructor in
  exportable t && cast_free t && pinvert_free t && same_term (norm_term t) t = true.
Proof. vm_compute. reflexivity. Qed.

(** ** [norm_template] *)

Example norm_template_point :
  let Σ := norm_template (fst quoted_point) in
  exportable_env Σ && env_equiv_dec (norm_template Σ) Σ = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions norm_template_idem.
Print Assumptions eta_head_shape.
