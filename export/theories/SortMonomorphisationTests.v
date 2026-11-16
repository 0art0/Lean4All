From MetaRocq.Template Require Import Loader Ast.
From MetaRocq.Utils Require Import utils bytestring.
Import ListNotations.
Local Open Scope bs_scope.
From Stdlib Require Import ssreflect.
Unset Implicit Arguments.
Module Generic.
Set Universe Polymorphism.
Unset Elimination Schemes.
Definition id@{s;u} (A:Univ@{s;u}) (x:A) : A := x.
Definition id__sort_P := O.
Definition twice@{s;u} (A:Univ@{s;u}) (x:A) : A := id A (id A x).
Inductive Box@{s;u} (A:Univ@{s;u}) : Univ@{s;u} := box : A -> Box A.
Definition unbox@{s;u} (A:Univ@{s;u}) (b:Box A) : A :=
  match b with @box _ x => x end.
Set Primitive Projections.
Record R@{s;u} (A:Univ@{s;u}) : Univ@{s;u} := mkR { out : A }.
Definition project@{s;u} (A:Univ@{s;u}) (r:R A) : A := out A r.
Inductive Chain@{s;u} (A:Univ@{s;u}) : Univ@{s;u} :=
| nil : Chain A | cons : A -> Chain A -> Chain A.
Fixpoint copy@{s;u} (A:Univ@{s;u}) (c:Chain A) : Chain A :=
 match c with @nil _ => nil A | @cons _ x xs => cons A x (copy A xs) end.
Inductive Equal@{u} (A:Type@{u}) (x:A) : A -> Prop := refl : Equal A x x.
Inductive Left@{s;u} (A:Univ@{s;u}) : Univ@{s;u} :=
| left : A -> Right A -> Left A
with Right (A:Univ@{s;u}) : Univ@{s;u} :=
| right : A -> Right A.
Theorem opaque@{s;u} (A:Univ@{s;u}) (x:A) : A.
Proof. exact (id A x). Qed.
End Generic.
Definition type_id (A:Type) (x:A) := Generic.twice A x.
Definition prop_id (A:Prop) (x:A) := Generic.twice A x.
Definition type_box (A:Type) (x:A) := Generic.unbox A (Generic.box A x).
Definition prop_box (A:Prop) (x:A) := Generic.unbox A (Generic.box A x).
Definition type_record (A:Type) (x:A) := Generic.project A (Generic.mkR A x).
Definition prop_record (A:Prop) (x:A) := Generic.project A (Generic.mkR A x).
Definition have_prop (P:Prop) (p:P) : P := @ssr_have_upoly P P p (fun x => x).
Definition type_copy (A:Type) (x:A) := Generic.copy A (Generic.cons A x (Generic.nil A)).
Definition prop_copy (A:Prop) (x:A) := Generic.copy A (Generic.cons A x (Generic.nil A)).
Definition have_PT (P:Prop) (A:Type) (p:P) (f:P -> A) : A := @ssr_have_upoly P A p f.
Definition have_TP (A:Type) (P:Prop) (a:A) (f:A -> P) : P := @ssr_have_upoly A P a f.
Definition id_computes (A:Type) (x:A) : Generic.Equal A (Generic.twice A x) x := Generic.refl A x.
Definition box_computes (A:Type) (x:A) : Generic.Equal A (Generic.unbox A (Generic.box A x)) x := Generic.refl A x.
Definition record_computes (A:Type) (x:A) : Generic.Equal A (Generic.project A (Generic.mkR A x)) x := Generic.refl A x.
Definition copy_computes (A:Type) (x:A) :
 Generic.Equal (Generic.Chain A) (Generic.copy A (Generic.cons A x (Generic.nil A)))
   (Generic.cons A x (Generic.nil A)) := Generic.refl (Generic.Chain A) (Generic.cons A x (Generic.nil A)).
Polymorphic Definition two_levels@{u v} (A:Type@{u}) (B:Type@{v}) (a:A) (b:B) : B :=
 (fun _ : A => Generic.id B b) (Generic.id A a).
Definition type_mutual (A:Type) (x:A) := Generic.left A x (Generic.right A x).
Definition prop_mutual (A:Prop) (x:A) := Generic.left A x (Generic.right A x).
Definition type_opaque (A:Type) (x:A) := Generic.opaque A x.
Definition prop_opaque (A:Prop) (x:A) := Generic.opaque A x.


Definition sprop_id (A:SProp) (x:A) := Generic.twice A x.
Definition sprop_box (A:SProp) (x:A) := Generic.unbox A (Generic.box A x).
Definition sprop_record (A:SProp) (x:A) := Generic.project A (Generic.mkR A x).
Definition sprop_copy (A:SProp) (x:A) := Generic.copy A (Generic.cons A x (Generic.nil A)).
Definition sprop_mutual (A:SProp) (x:A) := Generic.left A x (Generic.right A x).
Definition sprop_opaque (A:SProp) (x:A) := Generic.opaque A x.
Definition sprop_have (P:SProp) (p:P) : P := @ssr_have_upoly P P p (fun x => x).
Module Constrained.
Set Universe Polymorphism.
Definition id@{s;u | Type -> s, s -> Type} (A:Univ@{s;u}) (x:A) : A := x.
End Constrained.
Definition constrained_id (A:Type) (a:A) := Constrained.id A a.
Definition have_ST (P:SProp) (A:Type) (p:P) (f:P -> A) : A := @ssr_have_upoly P A p f.
Definition have_TS (A:Type) (P:SProp) (a:A) (f:A -> P) : P := @ssr_have_upoly A P a f.
MetaRocq Quote Recursively Definition quoted_type_id := type_id.
MetaRocq Quote Recursively Definition quoted_prop_id := prop_id.
MetaRocq Quote Recursively Definition quoted_sprop_id := sprop_id.
MetaRocq Quote Recursively Definition quoted_type_box := type_box.
MetaRocq Quote Recursively Definition quoted_prop_box := prop_box.
MetaRocq Quote Recursively Definition quoted_sprop_box := sprop_box.
MetaRocq Quote Recursively Definition quoted_type_record := type_record.
MetaRocq Quote Recursively Definition quoted_prop_record := prop_record.
MetaRocq Quote Recursively Definition quoted_sprop_record := sprop_record.
MetaRocq Quote Recursively Definition quoted_type_copy := type_copy.
MetaRocq Quote Recursively Definition quoted_prop_copy := prop_copy.
MetaRocq Quote Recursively Definition quoted_sprop_copy := sprop_copy.
MetaRocq Quote Recursively Definition quoted_type_mutual := type_mutual.
MetaRocq Quote Recursively Definition quoted_prop_mutual := prop_mutual.
MetaRocq Quote Recursively Definition quoted_sprop_mutual := sprop_mutual.
MetaRocq Quote Recursively Definition quoted_type_opaque := type_opaque.
MetaRocq Quote Recursively Definition quoted_prop_opaque := prop_opaque.
MetaRocq Quote Recursively Definition quoted_sprop_opaque := sprop_opaque.
MetaRocq Quote Recursively Definition quoted_have_prop := have_prop.
MetaRocq Quote Recursively Definition quoted_sprop_have := sprop_have.
MetaRocq Quote Recursively Definition quoted_have_PT := have_PT.
MetaRocq Quote Recursively Definition quoted_have_TP := have_TP.
MetaRocq Quote Recursively Definition quoted_have_ST := have_ST.
MetaRocq Quote Recursively Definition quoted_have_TS := have_TS.
MetaRocq Quote Recursively Definition quoted_two_levels := two_levels.
MetaRocq Quote Recursively Definition quoted_id_computes := id_computes.
MetaRocq Quote Recursively Definition quoted_box_computes := box_computes.
MetaRocq Quote Recursively Definition quoted_record_computes := record_computes.
MetaRocq Quote Recursively Definition quoted_copy_computes := copy_computes.
MetaRocq Quote Recursively Definition quoted_constrained_id := constrained_id.

Definition three_qualities (A:Type) (a:A) (P:Prop) (p:P) (S:SProp) (s:S) : A :=
  let _ := Generic.id P p in let _ := Generic.id S s in Generic.id A a.
MetaRocq Quote Recursively Definition quoted_three_qualities := three_qualities.
Definition is_id (label:ident) :=
  (label == "id__sort_T") || (label == "id__sort_P_1") || (label == "id__sort_S").
Definition id_copies := filter (fun '(kn,_) => is_id kn.2) quoted_three_qualities.1.(Ast.Env.declarations).
Example three_distinct_copies : length id_copies = 3.
Proof. vm_compute. reflexivity. Qed.
Example proof_bodies_retained :
  forallb (fun '(_,decl) => match decl with
    | Ast.Env.ConstantDecl cb => match cb.(Ast.Env.cst_body) with Some _ => true | _ => false end
    | _ => false end) id_copies = true.
Proof. vm_compute. reflexivity. Qed.
(* Existing user definition id__sort_P forces fresh allocation, never replacement. *)
Example collision_free : existsb (fun '(kn,_) => kn.2 == "id__sort_P_1") id_copies = true.
Proof. vm_compute. reflexivity. Qed.
Module LevelConstraint.
Polymorphic Definition id@{s;u v | u < v} (A:Univ@{s;u}) (a:A) : A := a.
End LevelConstraint.
Definition constrained_levels (A:Type) (a:A) := LevelConstraint.id A a.
MetaRocq Quote Recursively Definition quoted_constrained_levels := constrained_levels.
Example universe_constraints_retained :
  existsb (fun '(kn,decl) => if kn.2 == "id__sort_T" then
    match decl with Ast.Env.ConstantDecl cb =>
      match cb.(Ast.Env.cst_universes) with
      | Polymorphic_ctx ctx => negb (UnivConstraintSet.is_empty ctx.2)
      | _ => false end
    | _ => false end else false) quoted_constrained_levels.1.(Ast.Env.declarations) = true.
Proof. vm_compute. reflexivity. Qed.
Definition has_opaque_body label env := existsb (fun '(kn,decl) =>
  if kn.2 == label then match decl with Ast.Env.ConstantDecl cb =>
    match cb.(Ast.Env.cst_body) with Some _ => true | _ => false end
  | _ => false end else false) env.(Ast.Env.declarations).
Example opaque_bodies_retained :
  has_opaque_body "opaque__sort_T" quoted_type_opaque.1 &&
  has_opaque_body "opaque__sort_P" quoted_prop_opaque.1 &&
  has_opaque_body "opaque__sort_S" quoted_sprop_opaque.1 = true.
Proof. vm_compute. reflexivity. Qed.
Definition quoted_environments : list (string * Ast.Env.global_env) :=
  [("sort_poly_type_id",quoted_type_id.1);
   ("sort_poly_prop_id",quoted_prop_id.1);
   ("sort_poly_sprop_id",quoted_sprop_id.1);
   ("sort_poly_type_box",quoted_type_box.1);
   ("sort_poly_prop_box",quoted_prop_box.1);
   ("sort_poly_sprop_box",quoted_sprop_box.1);
   ("sort_poly_type_record",quoted_type_record.1);
   ("sort_poly_prop_record",quoted_prop_record.1);
   ("sort_poly_sprop_record",quoted_sprop_record.1);
   ("sort_poly_type_copy",quoted_type_copy.1);
   ("sort_poly_prop_copy",quoted_prop_copy.1);
   ("sort_poly_sprop_copy",quoted_sprop_copy.1);
   ("sort_poly_type_mutual",quoted_type_mutual.1);
   ("sort_poly_prop_mutual",quoted_prop_mutual.1);
   ("sort_poly_sprop_mutual",quoted_sprop_mutual.1);
   ("sort_poly_type_opaque",quoted_type_opaque.1);
   ("sort_poly_prop_opaque",quoted_prop_opaque.1);
   ("sort_poly_sprop_opaque",quoted_sprop_opaque.1);
   ("sort_poly_have_prop",quoted_have_prop.1);
   ("sort_poly_sprop_have",quoted_sprop_have.1);
   ("sort_poly_have_PT",quoted_have_PT.1);
   ("sort_poly_have_TP",quoted_have_TP.1);
   ("sort_poly_have_ST",quoted_have_ST.1);
   ("sort_poly_have_TS",quoted_have_TS.1);
   ("sort_poly_two_levels",quoted_two_levels.1);
   ("sort_poly_id_computes",quoted_id_computes.1);
   ("sort_poly_box_computes",quoted_box_computes.1);
   ("sort_poly_record_computes",quoted_record_computes.1);
   ("sort_poly_copy_computes",quoted_copy_computes.1);
   ("sort_poly_constrained_id",quoted_constrained_id.1);
   ("sort_poly_three_qualities",quoted_three_qualities.1);
   ("sort_poly_constrained_levels",quoted_constrained_levels.1)].
