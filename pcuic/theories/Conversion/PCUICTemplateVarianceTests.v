(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst.

(** Fixtures and decisions of the irrelevant-variance condition
    ([pcuic_inductive_variance_ok]) on blocks mimicking Rocq's template
    [prod] and [list]; the Template checker's agreement is tested in
    [PCUICToTemplateVarianceTests]. *)

(** A cumulative block mimicking Rocq's template [prod]:
    [prod@{i j} (A : Type@{i}) (B : Type@{j}) : Type@{max(i,j)}]
    with [pair : A -> B -> prod A B], both levels [Irrelevant]. *)

Local Definition phi := UnivConstraintSet.empty.
Local Definition li := Universe.make (Level.lvar 0, 0).
Local Definition lj := Universe.make (Level.lvar 1, 0).
Local Definition w := Universe.make (Level.level "w"%bs, 0).
Local Definition set := Universe.make LevelExpr.set.
Local Definition ann := mkBindAnn nAnon Relevant.

Local Definition prod_name : inductive :=
  {| inductive_mind := (MPfile ["Test"%bs], "prod"%bs); inductive_ind := 0 |}.
Local Definition prod_kn := prod_name.(inductive_mind).
Local Definition nat_name : inductive :=
  {| inductive_mind := (MPfile ["Test"%bs], "nat"%bs); inductive_ind := 0 |}.

Local Definition prod_params : context :=
  [vass ann (Sort.super (sType lj)) (tSort (sType lj));
   vass ann (Sort.super (sType li)) (tSort (sType li))].

Local Definition prod_sort := sType (Universe.sup li lj).

(** [pair] stores an [A] and a [B]: the levels occur only in the annotation
    sorts of the arguments, never in a sort node or an instance. *)
Local Definition pair_body (args : context) : constructor_body :=
  {| cstr_name := "pair"%bs;
     cstr_args := args;
     cstr_indices := [];
     cstr_type := tSort prod_sort;
     cstr_arity := #|args| |}.

Local Definition prod_body (args : context) : one_inductive_body :=
  {| ind_name := "prod"%bs;
     ind_indices := [];
     ind_sort := prod_sort;
     ind_type := tSort prod_sort;
     ind_type_sort := Sort.super (sType li);
     ind_kelim := Some IntoAny;
     ind_ctors := [pair_body args];
     ind_projs := [];
     ind_relevance := Relevant |}.

Local Definition prod_block (v : list Variance.t) (args : context) : mutual_inductive_body :=
  {| ind_finite := Finite;
     ind_npars := 2; ind_npars_rec := 2;
     ind_params := prod_params;
     ind_bodies := [prod_body args];
     ind_universes := Polymorphic_ctx ([nNamed "i"%bs; nNamed "j"%bs], UnivConstraintSet.empty);
     ind_variance := Some v |}.

Local Definition template_args : context :=
  [vass ann (sType lj) (tRel 2); vass ann (sType li) (tRel 0)].

Local Definition irrelevant2 := [Variance.Irrelevant; Variance.Irrelevant].

Example prod_variance_is_well_formed :
  pcuic_inductive_variance_ok prod_kn (prod_block irrelevant2 template_args) = true.
Proof. vm_compute. reflexivity. Qed.

(** A field storing a [Type@{i}] makes level [i] relevant: its instance can
    no longer be recomputed from the parameters, so the declaration is
    rejected. *)
Local Definition storing_args : context :=
  [vass ann (Sort.super (sType li)) (tSort (sType li))].

Example stored_level_rejected :
  pcuic_inductive_variance_ok prod_kn (prod_block irrelevant2 storing_args) = false.
Proof. vm_compute. reflexivity. Qed.

Example stored_level_accepted_when_invariant :
  pcuic_inductive_variance_ok prod_kn
    (prod_block [Variance.Invariant; Variance.Irrelevant] storing_args) = true.
Proof. vm_compute. reflexivity. Qed.

(** An argument whose type mentions an irrelevant level through an
    instance is rejected as well. *)
Example level_in_instance_rejected :
  pcuic_inductive_variance_ok prod_kn
    (prod_block irrelevant2 [vass ann (sType li) (tInd nat_name [li] [])]) = false.
Proof. vm_compute. reflexivity. Qed.

(** A variance list of the wrong length, or on a monomorphic block, is
    rejected. *)
Example variance_length_rejected :
  pcuic_inductive_variance_ok prod_kn
    (prod_block [Variance.Irrelevant] template_args) = false.
Proof. vm_compute. reflexivity. Qed.

Example monomorphic_variance_rejected :
  pcuic_inductive_variance_ok prod_kn
    {| ind_finite := Finite; ind_npars := 2; ind_npars_rec := 2; ind_params := prod_params;
       ind_bodies := [prod_body template_args]; ind_universes := Monomorphic_ctx;
       ind_variance := Some irrelevant2 |} = false.
Proof. vm_compute. reflexivity. Qed.

(** A recursive occurrence of the block at its own abstract instance, as in
    a template [list@{i} (A : Type@{i})] whose [cons] stores a [list@{i} A],
    is accepted; the same inductive at another instance is not. *)
Local Definition list_kn : kername := (MPfile ["Test"%bs], "list"%bs).
Local Definition list_name : inductive := {| inductive_mind := list_kn; inductive_ind := 0 |}.
Local Definition list_params : context :=
  [vass ann (Sort.super (sType li)) (tSort (sType li))].
Local Definition list_block (tail_instance : Instance.t) : mutual_inductive_body :=
  {| ind_finite := Finite;
     ind_npars := 1; ind_npars_rec := 1;
     ind_params := list_params;
     ind_bodies := [
       {| ind_name := "list"%bs; ind_indices := []; ind_sort := sType li;
          ind_type := tSort (sType li); ind_type_sort := Sort.super (sType li);
          ind_kelim := Some IntoAny;
          ind_ctors := [
            {| cstr_name := "cons"%bs;
               cstr_args := [vass ann (sType li) (tInd list_name tail_instance [tRel 1]);
                             vass ann (sType li) (tRel 0)];
               cstr_indices := []; cstr_type := tSort (sType li); cstr_arity := 2 |}];
          ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Polymorphic_ctx ([nNamed "i"%bs], UnivConstraintSet.empty);
     ind_variance := Some [Variance.Irrelevant] |}.

Example recursive_occurrence_accepted :
  pcuic_inductive_variance_ok list_kn (list_block [li]) = true.
Proof. vm_compute. reflexivity. Qed.

Example foreign_instance_rejected :
  pcuic_inductive_variance_ok list_kn (list_block [Universe.sup li set]) = false.
Proof. vm_compute. reflexivity. Qed.

(** A let bound parameter whose body mentions the level (TO_REVIEW note
    116.2): [letp@{i} (A := Type@{i}) : Type@{i+1}] with [c : A -> letp].
    The only argument type is a variable, but [letp@{0}] stores a
    [Type@{0}] and [letp@{1}] a [Type@{1}], so the level is not irrelevant.
    It is accepted as invariant, and a let body free of the level is
    accepted as irrelevant.  With no constructor nothing reads the body. *)
Local Definition letp_kn : kername := (MPfile ["Test"%bs], "letp"%bs).
Local Definition letp_block (v : Variance.t) (body : term) (ctors : list constructor_body)
    : mutual_inductive_body :=
  {| ind_finite := Finite;
     ind_npars := 0; ind_npars_rec := 0;
     ind_params := [vdef ann (Sort.super (Sort.super (sType li))) body
                      (tSort (Sort.super (sType li)))];
     ind_bodies := [
       {| ind_name := "letp"%bs; ind_indices := []; ind_sort := Sort.super (sType li);
          ind_type := tSort (Sort.super (sType li));
          ind_type_sort := Sort.super (Sort.super (sType li));
          ind_kelim := Some IntoAny;
          ind_ctors := ctors;
          ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Polymorphic_ctx ([nNamed "i"%bs], UnivConstraintSet.empty);
     ind_variance := Some [v] |}.
Local Definition letp_ctor : constructor_body :=
  {| cstr_name := "c"%bs;
     cstr_args := [vass ann (Sort.super (sType li)) (tRel 0)];
     cstr_indices := []; cstr_type := tSort (Sort.super (sType li)); cstr_arity := 1 |}.

Example let_parameter_body_rejected :
  pcuic_inductive_variance_ok letp_kn
    (letp_block Variance.Irrelevant (tSort (sType li)) [letp_ctor]) = false.
Proof. vm_compute. reflexivity. Qed.

Example let_parameter_body_accepted_when_invariant :
  pcuic_inductive_variance_ok letp_kn
    (letp_block Variance.Invariant (tSort (sType li)) [letp_ctor]) = true.
Proof. vm_compute. reflexivity. Qed.

Example let_parameter_body_free_of_the_level_accepted :
  pcuic_inductive_variance_ok letp_kn
    (letp_block Variance.Irrelevant (tSort (sType set)) [letp_ctor]) = true.
Proof. vm_compute. reflexivity. Qed.

Example let_parameter_body_unread_without_constructor :
  pcuic_inductive_variance_ok letp_kn
    (letp_block Variance.Irrelevant (tSort (sType li)) []) = true.
Proof. vm_compute. reflexivity. Qed.
