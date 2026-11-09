(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From Stdlib Require Import ssreflect.

Definition def_size (size : term -> nat) (x : def sort term)
  := size (dtype x) + size (dbody x).

Definition mfixpoint_size (size : term -> nat) (l : mfixpoint) :=
  list_size (def_size size) l.

Definition decl_size (size : term -> nat) (x : context_decl) :=
  size (decl_type x) + option_default size (decl_body x) 0.

Definition context_size (size : term -> nat) (l : context) :=
  list_size (decl_size size) l.

Definition branch_size (size : term -> nat) (br : branch term) :=
  context_size size br.(bcontext) + size br.(bbody).

Definition annot_size (size : term -> nat) (a : app_annot) :=
  size a.(aa_dom) + size a.(aa_cod) + size a.(aa_arg).

Definition predicate_size (size : term -> nat) (p : PCUICAst.predicate term) :=
  list_size size p.(pparams) +
  list_size size p.(pindices) +
  context_size size p.(pcontext) +
  size p.(preturn).

Definition prim_size (size : term -> nat) (p : prim_val) : nat :=
  match p.π2 return nat with
  | primIntModel f => 0
  | primFloatModel f => 0
  | primStringModel s => 0
  | primArrayModel a => size a.(array_type) + size a.(array_default) + list_size size a.(array_value)
  end.

Fixpoint size t : nat :=
  match t with
  | tRel i => 1
  | tEvar ev args => S (list_size size args)
  | tUp _ _ A => S (size A)
  | tUpA T _ f => S (size T + size f)
  | tLambda na _ _ T C M => S (size T + size C + size M)
  | tApp _ _ _ A B u v => S (size A + size B + size u + size v)
  | tProd na _ _ A B => S (size A + size B)
  | tLetIn na _ b t b' T => S (size b + size t + size b' + size T)
  | tCase ind p c brs => S (predicate_size size p +
    size c + list_size (branch_size size) brs)
  | tInd _ _ args => S (list_size size args)
  | tConstruct _ _ _ args => S (list_size size args)
  | tProj p _ pars _ c => S (list_size size pars + size c)
  | tFix mfix idx => S (mfixpoint_size size mfix)
  | tCoFix mfix idx => S (mfixpoint_size size mfix)
  | tPrim p => S (prim_size size p)
  | _ => 1
  end.

Lemma size_mkApps f l :
  size (mkApps f l) = size f + list_size (annot_size size) l.
Proof.
  induction l in f |- *; cbn; try lia.
  rw IHl. destruct a; cbn; rw /annot_size /=; lia.
Qed.

Lemma nth_error_size {A} (f : A -> nat) {l : list A} {n x} :
  nth_error l n = Some x ->
  f x < list_size f l.
Proof.
  induction l in n |- *; destruct n; simpl => //; auto.
  - intros [= <-]. lia.
  - intros hnth. specialize (IHl _ hnth). lia.
Qed.
