(* Distributed under the terms of the MIT license. *)
(** Behavioral regressions for movable-block metadata (TO_REVIEW note 161).
    These are declaration-data fixtures, not typing certificates or tests of
    the public environment checker. They exercise the actual block-mask test,
    environment summary, lookup and prepared-universe comparison dispatch. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.PCUIC Require PCUICAst PCUICTemplateVarianceTests.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateMovable.
From MetaRocq.SafeChecker Require Import TemplateConversion.

Module MovableMaskFixtures.
Module T := Ast.
Module E := Ast.Env.
Module P := PCUICAst.PCUICEnvironment.

Definition ann := mkBindAnn nAnon Relevant.
Definition u := Universe.make (Level.lvar 0, 0).
Definition v := Universe.make (Level.lvar 1, 0).
Definition set := Universe.make LevelExpr.set.
Definition upper := Universe.make LevelExpr.type1.
Definition kn (name : ident) : kername := (MPfile ["MovableMaskTests"%bs], name).
Definition ind name := mkInd (kn name) 0.
Definition nat_ty := T.tInd (ind "nat"%bs) [].
Definition zero := T.tConstruct (ind "nat"%bs) 0 [].
Definition params : E.context := [E.vass ann (T.tSort (sType u))].
Definition universes := Polymorphic_ctx ([nNamed "u"%bs], UnivConstraintSet.empty).
Definition irrelevant := [Variance.Irrelevant].

(** Full declared types are assembled from the same telescopes as the
    metadata, so field and parameter references retain their declaration
    context. The mask computation reads the telescopes, not these types. *)
Definition products (ctx : E.context) (result : T.term) :=
  fold_left (fun result d => match d.(TemplateBasicAst.decl_body) with
    | None => T.tProd d.(TemplateBasicAst.decl_name) d.(TemplateBasicAst.decl_type) result
    | Some body => T.tLetIn d.(TemplateBasicAst.decl_name) body d.(TemplateBasicAst.decl_type) result
    end) ctx result.
Definition ctor (name : ident) (pars args : E.context) (indices : list T.term)
    (result : T.term) : E.constructor_body :=
  {| E.cstr_name := name; E.cstr_args := args; E.cstr_indices := indices;
     E.cstr_type := products pars (products args result);
     E.cstr_arity := #|filter (fun d => match d.(TemplateBasicAst.decl_body) with None => true | Some _ => false end) args| |}.
Definition body_at (sort : Sort.t) (name : ident) (pars indices : E.context) (ctors : list E.constructor_body)
    (projs : list E.projection_body) : E.one_inductive_body :=
  {| E.ind_name := name; E.ind_indices := indices; E.ind_sort := sort;
     E.ind_type := products pars (products indices (T.tSort sort));
     E.ind_kelim := IntoAny; E.ind_ctors := ctors; E.ind_projs := projs;
     E.ind_relevance := Relevant |}.
Definition body := body_at (sType u).
Definition block (finite : recursivity_kind) (pars : E.context)
    (bodies : list E.one_inductive_body) (variance : option (list Variance.t))
    : E.mutual_inductive_body :=
  {| E.ind_finite := finite;
     E.ind_npars := #|filter (fun d => match d.(TemplateBasicAst.decl_body) with None => true | Some _ => false end) pars|;
     E.ind_npars_rec := #|filter (fun d => match d.(TemplateBasicAst.decl_body) with None => true | Some _ => false end) pars|;
     E.ind_params := pars; E.ind_bodies := bodies;
     E.ind_universes := universes; E.ind_variance := variance |}.
Definition result (npars nfields : nat) :=
  T.tApp (T.tRel (npars + nfields)) [T.tRel nfields].
Definition nil_ctor := ctor "nil"%bs params [] [] (result 1 0).
Definition some_ctor := ctor "some"%bs params [E.vass ann (T.tRel 0)] [] (result 1 1).
Definition option_body := body "option"%bs params [] [nil_ctor; some_ctor] [].
Definition option_block := block Finite params [option_body] (Some irrelevant).
Definition list_body := body "list"%bs params []
  [nil_ctor;
   ctor "cons"%bs params
     [E.vass ann (T.tApp (T.tRel 2) [T.tRel 1]); E.vass ann (T.tRel 0)] [] (result 1 2)] [].
Definition list_block := block Finite params [list_body] (Some irrelevant).
Definition prod_params : E.context :=
  [E.vass ann (T.tSort (sType v)); E.vass ann (T.tSort (sType u))].
Definition prod_block : E.mutual_inductive_body :=
  {| E.ind_finite := Finite; E.ind_npars := 2; E.ind_npars_rec := 2;
     E.ind_params := prod_params;
     E.ind_bodies := [body_at (sType (Universe.sup u v)) "prod"%bs prod_params []
       [ctor "pair"%bs prod_params [E.vass ann (T.tRel 1); E.vass ann (T.tRel 1)] []
          (T.tApp (T.tRel 4) [T.tRel 3; T.tRel 2])] []];
     E.ind_universes := Polymorphic_ctx ([nNamed "u"%bs; nNamed "v"%bs], UnivConstraintSet.empty);
     E.ind_variance := Some [Variance.Irrelevant; Variance.Irrelevant] |}.
Definition eq_params := [E.vass ann (T.tRel 0); E.vass ann (T.tSort (sType u))].
Definition eq_block := block Finite eq_params
  [body "eq"%bs eq_params [E.vass ann (T.tRel 1)]
    [ctor "refl"%bs eq_params [] [T.tRel 0]
      (T.tApp (T.tRel 2) [T.tRel 1; T.tRel 0; T.tRel 0])] []] (Some irrelevant).

Definition coinductive_block := block CoFinite params [list_body] (Some irrelevant).
Definition eta_record_block := block Finite params
  [body "unit"%bs params [] [nil_ctor] []] (Some irrelevant).
Definition projection : E.projection_body :=
  {| E.proj_name := "unbox"%bs; E.proj_relevance := Relevant; E.proj_type := T.tRel 1 |}.
(** Two constructors keep this separate from the eta-record boundary. *)
Definition projection_block := block Finite params
  [body "projected"%bs params [] [nil_ctor; some_ctor] [projection]]
  (Some irrelevant).
Definition let_params := E.vdef ann (T.tRel 0) (T.tSort (sType u)) :: params.
Definition telescope_let_block := block Finite let_params
  [body "letp"%bs let_params []
    [ctor "c"%bs let_params [E.vass ann (T.tRel 0)] [] (result 2 1)] []] (Some irrelevant).
Definition field_block (field : T.term) := block Finite params
  [body "field"%bs params []
    [ctor "c"%bs params [E.vass ann field] [] (result 1 1)] []] (Some irrelevant).
Definition function_field_block := field_block (T.tProd ann nat_ty (T.tRel 1)).
Definition sort_field_block := field_block (T.tSort (sType u)).
Definition foreign_nested_block := field_block (T.tApp (T.tInd (ind "list"%bs) [u]) [T.tRel 0]).
Definition foreign_open_instance_block := field_block (T.tInd (ind "punit"%bs) [u]).
Definition nonuniform_block := field_block (T.tApp (T.tRel 1) [nat_ty]).
Definition other_instance_block := field_block (T.tApp (T.tInd (ind "field"%bs) [upper]) [T.tRel 0]).
Definition indexed_recursive_block := block Finite params
  [body "vec"%bs params [E.vass ann nat_ty]
    [ctor "step"%bs params
      [E.vass ann (T.tApp (T.tRel 2) [T.tRel 1; T.tRel 0]); E.vass ann nat_ty]
      [T.tRel 1] (T.tApp (T.tRel 3) [T.tRel 2; T.tRel 1])] []] (Some irrelevant).
(** Each body's field mentions the other body in the mutual context. *)
Definition cross_mutual_block := block Finite params
  [body "tree"%bs params []
    [ctor "node"%bs params [E.vass ann (T.tApp (T.tRel 1) [T.tRel 0])] [] (result 2 1)] [];
   body "forest"%bs params []
    [ctor "cons"%bs params [E.vass ann (T.tApp (T.tRel 2) [T.tRel 0])] [] (result 1 1)] []]
  (Some irrelevant).
Definition constructor_let_block := block Finite params
  [body "fieldlet"%bs params []
    [ctor "c"%bs params [E.vdef ann zero nat_ty] [] (result 1 1)] []] (Some irrelevant).
Definition applied_constructor_index_block := block Finite params
  [body "indexed"%bs params [E.vass ann nat_ty]
    [ctor "c"%bs params [] [T.tApp (T.tConstruct (ind "nat"%bs) 1 []) [zero]]
      (T.tApp (T.tRel 1) [T.tRel 0; T.tApp (T.tConstruct (ind "nat"%bs) 1 []) [zero]])] []]
  (Some irrelevant).
Definition no_variance_block := block Finite params [option_body] None.
Definition invariant_block := block Finite params [option_body] (Some [Variance.Invariant]).
Definition mixed_block : E.mutual_inductive_body :=
  {| E.ind_finite := Finite; E.ind_npars := 2; E.ind_npars_rec := 2;
     E.ind_params := prod_block.(E.ind_params); E.ind_bodies := prod_block.(E.ind_bodies);
     E.ind_universes := prod_block.(E.ind_universes);
     E.ind_variance := Some [Variance.Irrelevant; Variance.Invariant] |}.

Definition selective_mutual_block := block Finite params
  [body "unit"%bs params [] [nil_ctor] []; option_body] (Some irrelevant).

Definition masks name md := template_block_masks (kn name) md.
Definition summary name md := template_summary_of [(kn name, E.InductiveDecl md)].
Definition prepared name md := template_environment_universes UnivConstraintSet.empty
  MetaRocq.Common.Environment.Retroknowledge.empty (summary name md).
Definition compare name md := template_masked_compare (prepared name md) (ind name).

Example list_mask : masks "list"%bs list_block = [(ind "list"%bs, irrelevant)].
Proof. vm_compute. reflexivity. Qed.
Example option_mask : masks "option"%bs option_block = [(ind "option"%bs, irrelevant)].
Proof. vm_compute. reflexivity. Qed.
Example prod_mask : masks "prod"%bs prod_block =
  [(ind "prod"%bs, [Variance.Irrelevant; Variance.Irrelevant])].
Proof. vm_compute. reflexivity. Qed.
Example eq_mask : masks "eq"%bs eq_block = [(ind "eq"%bs, irrelevant)].
Proof. vm_compute. reflexivity. Qed.

Example coinductive_no_mask : masks "list"%bs coinductive_block = [].
Proof. vm_compute. reflexivity. Qed.
Example eta_record_no_mask : masks "unit"%bs eta_record_block = [].
Proof. vm_compute. reflexivity. Qed.
Example projection_no_mask : masks "projected"%bs projection_block = [].
Proof. vm_compute. reflexivity. Qed.
Example telescope_let_no_mask : masks "letp"%bs telescope_let_block = [].
Proof. vm_compute. reflexivity. Qed.
Example function_field_no_mask : masks "field"%bs function_field_block = [].
Proof. vm_compute. reflexivity. Qed.
Example sort_field_no_mask : masks "field"%bs sort_field_block = [].
Proof. vm_compute. reflexivity. Qed.
Example foreign_nested_no_mask : masks "field"%bs foreign_nested_block = [].
Proof. vm_compute. reflexivity. Qed.
Example foreign_open_instance_no_mask : masks "field"%bs foreign_open_instance_block = [].
Proof. vm_compute. reflexivity. Qed.
Example nonuniform_no_mask : masks "field"%bs nonuniform_block = [].
Proof. vm_compute. reflexivity. Qed.
Example other_instance_no_mask : masks "field"%bs other_instance_block = [].
Proof. vm_compute. reflexivity. Qed.
Example indexed_recursive_no_mask : masks "vec"%bs indexed_recursive_block = [].
Proof. vm_compute. reflexivity. Qed.
Example cross_mutual_no_masks : masks "mutual"%bs cross_mutual_block = [].
Proof. vm_compute. reflexivity. Qed.
Example constructor_let_no_mask : masks "fieldlet"%bs constructor_let_block = [].
Proof. vm_compute. reflexivity. Qed.
Example applied_constructor_index_no_mask : masks "indexed"%bs applied_constructor_index_block = [].
Proof. vm_compute. reflexivity. Qed.
Example absent_variance_no_mask : masks "option"%bs no_variance_block = [].
Proof. vm_compute. reflexivity. Qed.

Example nonmovable_preserves_declared_variance :
  coinductive_block.(E.ind_variance) = Some irrelevant.
Proof. vm_compute. reflexivity. Qed.
Example masks_select_each_mutual_body : masks "selective"%bs selective_mutual_block =
  [(mkInd (kn "selective"%bs) 1, irrelevant)].
Proof. vm_compute. reflexivity. Qed.
Example summary_skips_rejected_mutual_body :
  (prepared "selective"%bs selective_mutual_block).(template_instance_mask) (ind "selective"%bs) = None.
Proof. vm_compute. reflexivity. Qed.
Example summary_keeps_accepted_mutual_body :
  (prepared "selective"%bs selective_mutual_block).(template_instance_mask)
    (mkInd (kn "selective"%bs) 1) = Some irrelevant.
Proof. vm_compute. reflexivity. Qed.

Example summary_includes_movable : (summary "list"%bs list_block).(summary_masks) =
  [(ind "list"%bs, irrelevant)].
Proof. vm_compute. reflexivity. Qed.
Example summary_excludes_nonmovable : (summary "list"%bs coinductive_block).(summary_masks) = [].
Proof. vm_compute. reflexivity. Qed.
Example summary_lookup_exact_body :
  (prepared "list"%bs list_block).(template_instance_mask) (mkInd (kn "list"%bs) 1) = None.
Proof. vm_compute. reflexivity. Qed.
Example summary_lookup_exact_name :
  (prepared "list"%bs list_block).(template_instance_mask) (ind "other"%bs) = None.
Proof. vm_compute. reflexivity. Qed.
Example summary_combines_declarations :
  (template_summary_of [(kn "list"%bs, E.InductiveDecl list_block);
    (kn "stream"%bs, E.InductiveDecl coinductive_block);
    (kn "option"%bs, E.InductiveDecl option_block)]).(summary_masks) =
  [(ind "list"%bs, irrelevant); (ind "option"%bs, irrelevant)].
Proof. vm_compute. reflexivity. Qed.

Example movable_ignores_different_level : compare "list"%bs list_block [set] [upper] = Some true.
Proof. vm_compute. reflexivity. Qed.
Example nonmovable_compares_full_instance : compare "list"%bs coinductive_block [set] [upper] = Some false.
Proof. vm_compute. reflexivity. Qed.
Example nonmovable_accepts_same_instance : compare "list"%bs coinductive_block [set] [set] = Some true.
Proof. vm_compute. reflexivity. Qed.
Example absent_variance_compares_full_instance : compare "option"%bs no_variance_block [set] [upper] = Some false.
Proof. vm_compute. reflexivity. Qed.
Example invariant_position_compared : compare "option"%bs invariant_block [set] [upper] = Some false.
Proof. vm_compute. reflexivity. Qed.
Example mixed_ignores_only_irrelevant : compare "prod"%bs mixed_block [set; set] [upper; set] = Some true.
Proof. vm_compute. reflexivity. Qed.
Example mixed_compares_invariant : compare "prod"%bs mixed_block [set; set] [set; upper] = Some false.
Proof. vm_compute. reflexivity. Qed.
Example movable_rejects_longer_instance : compare "list"%bs list_block [set] [upper; upper] = Some false.
Proof. vm_compute. reflexivity. Qed.
Example movable_rejects_shorter_instance : compare "list"%bs list_block [set; set] [upper] = Some false.
Proof. vm_compute. reflexivity. Qed.
Example unknown_head_compares_full_instance :
  template_masked_compare (prepared "list"%bs list_block) (ind "other"%bs) [set] [upper] = Some false.
Proof. vm_compute. reflexivity. Qed.

(** Pending PCUIC arities must not acquire masks merely because deleting
    constructors makes their remaining shapes vacuously movable. Use the
    actual [arities_decl], summary and export operations. *)
Definition source_list := PCUICTemplateVarianceTests.list_block [PCUICTemplateVarianceTests.li].
Definition source_name := PCUICTemplateVarianceTests.list_kn.
Definition pending_list := P.arities_decl source_list.
Example completed_source_has_mask :
  (pcuic_summary_of [(source_name, P.InductiveDecl source_list)]).(summary_masks) =
  [(mkInd source_name 0, irrelevant)].
Proof. vm_compute. reflexivity. Qed.
Example pending_arities_clear_variance : pending_list.(P.ind_variance) = None.
Proof. vm_compute. reflexivity. Qed.
Example pending_arities_no_block_mask : pcuic_block_masks source_name pending_list = [].
Proof. vm_compute. reflexivity. Qed.
Example pending_arities_no_summary_mask :
  (pcuic_summary_of [(source_name, P.InductiveDecl pending_list)]).(summary_masks) = [].
Proof. vm_compute. reflexivity. Qed.
Example pending_arities_cannot_export : trans_minductive_body source_name pending_list = None.
Proof. vm_compute. reflexivity. Qed.
Definition pending_universes := template_environment_universes UnivConstraintSet.empty
  MetaRocq.Common.Environment.Retroknowledge.empty
  (pcuic_summary_of [(source_name, P.InductiveDecl pending_list)]).
Example pending_arities_compare_full_instance :
  template_masked_compare pending_universes (mkInd source_name 0) [set] [upper] = Some false.
Proof. vm_compute. reflexivity. Qed.
End MovableMaskFixtures.
