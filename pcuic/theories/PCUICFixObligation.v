(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.

(** * Typing obligations of recursive blocks

    A guard may ask the typing rules [type_Fix] and [cumul_Fix] to type
    extra terms for a guarded block ([PCUICGuard.guard_obligations]):
    the recursor-shaped guard of [safechecker/theories/GuardChecker/PCUICFixShape.v]
    justifies the recursive calls of a block by typing its branches with the
    calls replaced by induction hypotheses. *)

(** A typing obligation [Γ ,,, ob_ctx |- ob_term : ob_type], where [ob_type]
    has sort [ob_sort].  The typing rule asks for it in its closed form
    [Γ |- ob_lambda : ob_pi], which has the context of [type_Fix] itself, and
    for the sorting [Γ |- ob_pi : tSort ob_pi_sort] of that closed type.  The
    sorting follows from the typing; it is asked, as the rules of annotated
    nodes sort the annotations they carry, so that an induction on typing
    derivations reaches it. *)
Record fix_obligation := mk_fix_obligation
  { ob_ctx : context; ob_term : term; ob_type : term; ob_sort : sort }.

Definition ob_lambda (ob : fix_obligation) : term :=
  it_mkLambda_or_LetIn ob.(ob_ctx) ob.(ob_type) ob.(ob_sort) ob.(ob_term).

Definition ob_pi (ob : fix_obligation) : term :=
  it_mkProd_or_LetIn ob.(ob_ctx) ob.(ob_sort) ob.(ob_type).

Definition ob_pi_sort (ob : fix_obligation) : sort :=
  it_sort_of_prod ob.(ob_ctx) ob.(ob_sort).

(** What the typing rules ask of an obligation, for a typing judgement [P]. *)
Definition on_obligation (P : context -> term -> term -> Type) Γ (ob : fix_obligation) :=
  P Γ (ob_lambda ob) (ob_pi ob) × P Γ (ob_pi ob) (tSort (ob_pi_sort ob)).
