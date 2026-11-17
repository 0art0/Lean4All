From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List NArith Bool.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Common Require Import Universes BasicAst NatLit.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanStringPrimitive.
Import ListNotations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope bs_scope.
Local Open Scope ires_scope.
Local Open Scope monad_scope.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Definition string_binder s := {| binder_name := nNamed s; binder_relevance := Relevant |}.
(** A local family [P : List Nat -> Type] forces the actual byte list to
    convert to the independently decoded payload. This uses no imported Eq,
    string or arithmetic implementation as a certificate oracle. *)
Definition primitive_string_certificate numbers_type expected actual :=
 let family := tProd (string_binder "bytes") numbers_type (tSort Sort.type1) in
 let expected_at := Ast.mkApps (tRel 0) [expected] in
 (tLambda (string_binder "P") family
   (tLambda (string_binder "value") expected_at (tRel 0)),
  tProd (string_binder "P") family
   (tProd (string_binder "value") expected_at
     (Ast.mkApps (tRel 1) [TemplateSyntaxSharing.shared_lift 2 0 actual]))).

(** The bridge observes the sole data field of each representation wrapper.
    Other fields must be proofs, so an extra relevant payload cannot be ignored. *)
Definition primitive_string_project g ctx value : M term :=
 mlet ty := infer g ctx value in
 mlet type_sort := sort_of g ctx ty in
 if Sort.is_sprop type_sort then mdecline "string wrappers require relevant data types" else
 mlet ty := whnf g ty in
 match fst (AstUtils.decompose_app ty) with
 | tInd ind _ =>
   mlet declaration := mlift (idecl g ind) in
   match (snd declaration).(Env.ind_ctors) with
   | [ctor] =>
     match List.rev ctor.(Env.cstr_args) with
     | data :: proofs =>
       if relevance_eqb data.(decl_name).(binder_relevance) Relevant &&
          forallb (fun field => relevance_eqb field.(decl_name).(binder_relevance) Irrelevant) proofs
       then project g ctx 0 value
       else mdecline "string wrapper must have one relevant data field"
     | [] => mdecline "string wrapper has no data field" end
   | _ => mdecline "string wrapper must have one constructor" end
 | _ => mdecline "string wrapper must be inductive" end.

Definition primitive_string_byte_map list_ind u byte_type nat_type byte_nat :=
 let bytes_type := Ast.mkApps (tInd list_ind u) [byte_type] in
 let numbers_type := Ast.mkApps (tInd list_ind u) [nat_type] in
 let name := string_binder "bytes" in
 let pred := {| puinst := u;pparams := [byte_type];pcontext := [name];preturn := numbers_type; pinvert := Some [] |} in
 let branches :=
   [{|bcontext := [];bbody := Ast.mkApps (tConstruct list_ind 0 u) [nat_type]|};
    {|bcontext := [string_binder "tail";string_binder "head"];
      bbody := Ast.mkApps (tConstruct list_ind 1 u)
       [nat_type;TemplateSyntaxSharing.shared_lift 1 0 byte_nat;Ast.mkApps (tRel 3) [tRel 0]]|}] in
 let body := tLambda name bytes_type
   (tCase {|ci_ind := list_ind;ci_npar := 1;ci_relevance := Relevant|} pred (tRel 0) branches) in
 tFix [{|dname := string_binder "primitiveStringBytes";
         dtype := tProd name bytes_type numbers_type;dbody := body;rarg := 0|}] 0.

Definition certify_primitive_string st payload value : M (term * istate) :=
 mlet bytes := primitive_string_project st.(st_globals) [] value in
 mlet array := primitive_string_project st.(st_globals) [] bytes in
 mlet byte_list := primitive_string_project st.(st_globals) [] array in
 mlet bytes_type := infer st.(st_globals) [] byte_list in
 let '(head,args) := AstUtils.decompose_app bytes_type in
 match head,args with
 | tInd list_ind u,[byte_type] =>
   let head_ctx := [Env.vass (string_binder "byte") byte_type] in
   mlet bits := primitive_string_project st.(st_globals) head_ctx (tRel 0) in
   mlet finite := primitive_string_project st.(st_globals) head_ctx bits in
   mlet number := primitive_string_project st.(st_globals) head_ctx finite in
   mlet nat_type := infer st.(st_globals) head_ctx number in
   match nat_type with
   | tInd nat_ind [] =>
   let expected := List.fold_right (fun byte tail => Ast.mkApps (tConstruct list_ind 1 u)
     [nat_type;tNat nat_ind (NatLit.of_N byte);tail])
     (Ast.mkApps (tConstruct list_ind 0 u) [nat_type]) (bytes_of_primitive payload) in
   let actual := Ast.mkApps (primitive_string_byte_map list_ind u byte_type nat_type number) [byte_list] in
   let numbers_type := Ast.mkApps (tInd list_ind u) [nat_type] in
   mlet list_sort := sort_of st.(st_globals) [] numbers_type in
   if Sort.is_sprop list_sort then mreject "string bytes require a relevant list type" else
   let '(certificate,certificate_type) := primitive_string_certificate numbers_type expected actual in
   let checked := tLetIn (string_binder "byteCertificate") certificate certificate_type value in
   mlet checked := annotate st.(st_globals) [] checked in
   mret (checked,st)
   | _ => mdecline "unsupported logical byte scalar type"
   end
 | _,_ => mdecline "unsupported logical string byte representation"
 end.
