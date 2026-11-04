(* Distributed under the terms of the MIT license. *)
(** Native quotation of the actual PCUIC typing declaration. Typing caches are
    supplied only to state the syntactic positivity judgment; their typing is
    not asserted here. The native readback checks below verify every constructor
    type after erasure, including the eta expansion of partial inductive heads. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICNestedPositivity PCUICPositivityReduction.
From MetaRocq.Template Require Import Loader Ast AstUtils TemplateMonad.Common TemplateMonad.Core.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
Import MRMonadNotation.
Module NT := Ast.
Module NP := PCUICAst.
MetaRocq Run (p <- tmQuoteRecTransp (@PCUICTyping.typing) false ;; tmDefinition "native_typing_program" p).
Definition native_env := native_typing_program.1.
Definition native_owner := match native_typing_program.2 with NT.tInd i _ => i | _ => mkInd (MPfile [], "invalid") 0 end.

Fixpoint native_lookup (ds : NT.Env.global_declarations) kn :=
 match ds with [] => None | (name, d) :: ds => if eqb name kn then Some d else native_lookup ds kn end.
Definition native_block := match native_lookup native_env.(NT.Env.declarations) native_owner.(inductive_mind) with
 | Some (NT.Env.InductiveDecl md) => Some md | _ => None end.

Definition witness_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition witness_sort := Sort.type0.
Definition witness_type := NP.tSort witness_sort.
Definition witness_app f a := NP.tApp witness_name witness_sort witness_sort witness_type witness_type f a.
Definition witness_decl na : PCUICEnvironment.context_decl := BasicAst.mkdecl na None witness_type witness_sort.
Fixpoint plain (t : NT.term) : NP.term :=
 match t with
 | NT.tRel n => NP.tRel n | NT.tVar n => NP.tVar n
 | NT.tEvar n args => NP.tEvar n (map plain args)
 | NT.tSort s => NP.tSort s | NT.tCast t _ _ => plain t
 | NT.tProd na A B => NP.tProd na witness_sort witness_sort (plain A) (plain B)
 | NT.tLambda na A b => NP.tLambda na witness_sort witness_sort (plain A) witness_type (plain b)
 | NT.tLetIn na b A t => NP.tLetIn na witness_sort (plain b) (plain A) (plain t) witness_type
 | NT.tApp (NT.tInd i u) args => NP.tInd i u (map plain args)
 | NT.tApp (NT.tConstruct i k u) args => NP.tConstruct i k u (map plain args)
 | NT.tApp f args => fold_left witness_app (map plain args) (plain f)
 | NT.tConst c u => NP.tConst c u | NT.tInd i u => NP.tInd i u []
 | NT.tConstruct i k u => NP.tConstruct i k u []
 | NT.tCase ci p c bs => NP.tCase ci
     {| NP.puinst := NT.puinst p; NP.pparams := map plain (NT.pparams p);
        NP.pcontext := map witness_decl (NT.pcontext p); NP.preturn := plain (NT.preturn p);
        NP.pindices := match NT.pinvert p with Some xs => map plain xs | None => [] end;
        NP.psort := witness_sort |}
     (plain c) (map (fun b => {| NP.bcontext := map witness_decl (NT.bcontext b); NP.bbody := plain (NT.bbody b) |}) bs)
 | NT.tProj p c => NP.tProj p [] [] witness_sort (plain c)
 | NT.tFix ds i => NP.tFix (map (fun d => {| BasicAst.dname := d.(TemplateBasicAst.dname); BasicAst.dtype := plain d.(TemplateBasicAst.dtype); BasicAst.dbody := plain d.(TemplateBasicAst.dbody); BasicAst.rarg := d.(TemplateBasicAst.rarg); BasicAst.dsort := witness_sort |}) ds) i
 | NT.tCoFix ds i => NP.tCoFix (map (fun d => {| BasicAst.dname := d.(TemplateBasicAst.dname); BasicAst.dtype := plain d.(TemplateBasicAst.dtype); BasicAst.dbody := plain d.(TemplateBasicAst.dbody); BasicAst.rarg := d.(TemplateBasicAst.rarg); BasicAst.dsort := witness_sort |}) ds) i
 | NT.tInt n => NP.tPrim (primInt; primIntModel n)
 | NT.tFloat n => NP.tPrim (primFloat; primFloatModel n)
 | NT.tString n => NP.tPrim (primString; primStringModel n)
 | NT.tArray u a d t => NP.tPrim (primArray; primArrayModel {| array_universe := u; array_value := map plain a; array_default := plain d; array_type := plain t |})
 end.
Fixpoint native_binders (ty : NT.term) : list PCUICEnvironment.context_decl :=
 match ty with
 | NT.tProd na A B => BasicAst.mkdecl na None (plain A) witness_sort :: native_binders B
 | NT.tLetIn na b A B => BasicAst.mkdecl na (Some (plain b)) (plain A) witness_sort :: native_binders B
 | _ => []
 end.
Definition native_ind_type i : NT.term :=
 match native_lookup native_env.(NT.Env.declarations) i.(inductive_mind) with
 | Some (NT.Env.InductiveDecl md) =>
     match nth_error md.(NT.Env.ind_bodies) i.(inductive_ind) with Some b => b.(NT.Env.ind_type) | None => NT.tSort Sort.type0 end
 | _ => NT.tSort Sort.type0 end.
Fixpoint saturate (ds : list PCUICEnvironment.context_decl) (rho pending built : list NP.term)
    (head : list NP.term -> NP.term) : NP.term :=
 match ds with
 | [] => fold_left witness_app pending (head built)
 | d :: ds => match d.(BasicAst.decl_body) with
   | Some b => saturate ds (NP.subst rho 0 b :: rho) pending built head
   | None => match pending with
     | a :: rest => saturate ds (a :: rho) rest (built ++ [a]) head
     | [] => NP.tLambda d.(BasicAst.decl_name) witness_sort witness_sort
         (NP.subst rho 0 d.(BasicAst.decl_type)) witness_type
         (saturate ds (NP.tRel 0 :: map (NP.lift 1 0) rho) []
           (map (NP.lift 1 0) built ++ [NP.tRel 0]) head)
     end
   end
 end.
Definition saturated_ind i u args :=
 saturate (native_binders (subst_instance u (native_ind_type i))) [] args [] (NP.tInd i u).

Fixpoint annotate (t : NT.term) : NP.term :=
 match t with
 | NT.tRel n => NP.tRel n | NT.tVar n => NP.tVar n
 | NT.tEvar n args => NP.tEvar n (map annotate args)
 | NT.tSort s => NP.tSort s | NT.tCast t _ _ => annotate t
 | NT.tProd na A B => NP.tProd na witness_sort witness_sort (annotate A) (annotate B)
 | NT.tLambda na A b => NP.tLambda na witness_sort witness_sort (annotate A) witness_type (annotate b)
 | NT.tLetIn na b A t => NP.tLetIn na witness_sort (annotate b) (annotate A) (annotate t) witness_type
 | NT.tApp (NT.tInd i u) args => saturated_ind i u (map annotate args)
 | NT.tApp (NT.tConstruct i k u) args => NP.tConstruct i k u (map annotate args)
 | NT.tApp f args => fold_left witness_app (map annotate args) (annotate f)
 | NT.tConst c u => NP.tConst c u | NT.tInd i u => saturated_ind i u []
 | NT.tConstruct i k u => NP.tConstruct i k u []
 | NT.tCase ci p c bs => NP.tCase ci
     {| NP.puinst := NT.puinst p; NP.pparams := map annotate (NT.pparams p);
        NP.pcontext := map witness_decl (NT.pcontext p); NP.preturn := annotate (NT.preturn p);
        NP.pindices := match NT.pinvert p with Some xs => map annotate xs | None => [] end;
        NP.psort := witness_sort |}
     (annotate c) (map (fun b => {| NP.bcontext := map witness_decl (NT.bcontext b); NP.bbody := annotate (NT.bbody b) |}) bs)
 | NT.tProj p c => NP.tProj p [] [] witness_sort (annotate c)
 | NT.tFix ds i => NP.tFix (map (fun d => {| BasicAst.dname := d.(TemplateBasicAst.dname); BasicAst.dtype := annotate d.(TemplateBasicAst.dtype); BasicAst.dbody := annotate d.(TemplateBasicAst.dbody); BasicAst.rarg := d.(TemplateBasicAst.rarg); BasicAst.dsort := witness_sort |}) ds) i
 | NT.tCoFix ds i => NP.tCoFix (map (fun d => {| BasicAst.dname := d.(TemplateBasicAst.dname); BasicAst.dtype := annotate d.(TemplateBasicAst.dtype); BasicAst.dbody := annotate d.(TemplateBasicAst.dbody); BasicAst.rarg := d.(TemplateBasicAst.rarg); BasicAst.dsort := witness_sort |}) ds) i
 | NT.tInt n => NP.tPrim (primInt; primIntModel n)
 | NT.tFloat n => NP.tPrim (primFloat; primFloatModel n)
 | NT.tString n => NP.tPrim (primString; primStringModel n)
 | NT.tArray u a d t => NP.tPrim (primArray; primArrayModel {| array_universe := u; array_value := map annotate a; array_default := annotate d; array_type := annotate t |})
 end.
Module NEP := NP.PCUICEnvironment.
Definition annotate_decl (d : NT.Env.context_decl) : NEP.context_decl :=
 {| BasicAst.decl_name := d.(TemplateBasicAst.decl_name);
    BasicAst.decl_body := option_map annotate d.(TemplateBasicAst.decl_body);
    BasicAst.decl_type := annotate d.(TemplateBasicAst.decl_type);
    BasicAst.decl_sort := witness_sort |}.
(** Close native constructor data over its mutual block using ordinary
    Template substitution. No checker or typing proof is used in reification. *)
Definition native_name_block kn ninds k u t :=
 NT.subst (map (fun i => NT.tInd (mkInd kn (ninds - S i)) u) (seq 0 ninds)) k t.
Definition native_name_constructor kn ninds npars u (cd : NT.Env.constructor_body) : NT.Env.constructor_body :=
 {| NT.Env.cstr_name := cd.(NT.Env.cstr_name);
    NT.Env.cstr_args := mapi (fun i d => TemplateBasicAst.map_decl
      (native_name_block kn ninds (npars + (Nat.pred #|cd.(NT.Env.cstr_args)| - i)) u) d)
      cd.(NT.Env.cstr_args);
    NT.Env.cstr_indices := map (native_name_block kn ninds (npars + #|cd.(NT.Env.cstr_args)|) u)
      cd.(NT.Env.cstr_indices);
    NT.Env.cstr_type := native_name_block kn ninds 0 u cd.(NT.Env.cstr_type);
    NT.Env.cstr_arity := cd.(NT.Env.cstr_arity) |}.
Definition annotate_constructor kn ninds npars u (cd : NT.Env.constructor_body) : NEP.constructor_body :=
 let named := native_name_constructor kn ninds npars u cd in
 {| NEP.cstr_name := named.(NT.Env.cstr_name);
    NEP.cstr_args := map annotate_decl named.(NT.Env.cstr_args);
    NEP.cstr_indices := map annotate named.(NT.Env.cstr_indices);
    NEP.cstr_type := annotate named.(NT.Env.cstr_type);
    NEP.cstr_arity := named.(NT.Env.cstr_arity) |}.
Definition annotate_body kn ninds npars u (b : NT.Env.one_inductive_body) : NEP.one_inductive_body :=
 {| NEP.ind_name := b.(NT.Env.ind_name); NEP.ind_indices := map annotate_decl b.(NT.Env.ind_indices);
    NEP.ind_sort := b.(NT.Env.ind_sort); NEP.ind_type := annotate b.(NT.Env.ind_type);
    NEP.ind_type_sort := witness_sort; NEP.ind_kelim := Some b.(NT.Env.ind_kelim);
    NEP.ind_ctors := map (annotate_constructor kn ninds npars u) b.(NT.Env.ind_ctors);
    NEP.ind_projs := []; NEP.ind_relevance := b.(NT.Env.ind_relevance) |}.
Definition annotate_block kn (md : NT.Env.mutual_inductive_body) : NEP.mutual_inductive_body :=
 {| NEP.ind_finite := md.(NT.Env.ind_finite); NEP.ind_npars := md.(NT.Env.ind_npars);
    NEP.ind_params := map annotate_decl md.(NT.Env.ind_params);
    NEP.ind_bodies := map (annotate_body kn #|md.(NT.Env.ind_bodies)| md.(NT.Env.ind_npars)
      (Instance.of_level_instance (Universes.abstract_instance md.(NT.Env.ind_universes)))) md.(NT.Env.ind_bodies);
    NEP.ind_universes := md.(NT.Env.ind_universes); NEP.ind_variance := md.(NT.Env.ind_variance) |}.
Definition annotate_global_uncached (d : kername * NT.Env.global_decl) : kername * NEP.global_decl :=
 (d.1, match d.2 with
 | NT.Env.InductiveDecl md => NEP.InductiveDecl (annotate_block d.1 md)
 | NT.Env.ConstantDecl cb => NEP.ConstantDecl
   {| NEP.cst_type := annotate cb.(NT.Env.cst_type); NEP.cst_body := option_map annotate cb.(NT.Env.cst_body);
      NEP.cst_universes := cb.(NT.Env.cst_universes); NEP.cst_relevance := cb.(NT.Env.cst_relevance); NEP.cst_quot := cb.(NT.Env.cst_quot) |}
 end).
(** Memoize the few declaration bodies inspected by the witness tactics.
    Skipped environment entries retain lazy annotation; eager translation of
    all native dependencies would normalize large unrelated declarations. *)
Definition witness_cached_names :=
 ["prod"; "sigT"; "All"; "All2"; "Alli"; "All2i"; "All_local_env";
  "ctx_inst"; "cumulSpec0"; "cumul_ctx_inst"; "case_side_conditions";
  "case_branch_typing"; "judgment"; "option"; "bool"; "squash";
  "lift_typing0"; "lift_sorting"; "typing_sort"; "wf_local";
  "j_vass"; "j_vass_s"; "j_vdef"; "j_vdef_s"].
Definition annotated_declaration_cache := Eval vm_compute in
 map annotate_global_uncached
   (filter (fun d => existsb (eqb d.1.2) witness_cached_names) native_env.(NT.Env.declarations)).
Fixpoint cached_declaration (ds : list (kername * NEP.global_decl)) kn :=
 match ds with [] => None | (name,d) :: ds =>
 if eqb name kn then Some d else cached_declaration ds kn end.
Definition annotate_global (d : kername * NT.Env.global_decl) : kername * NEP.global_decl :=
 (d.1, match cached_declaration annotated_declaration_cache d.1 with
 | Some cached => cached | None => (annotate_global_uncached d).2 end).
Definition typing_block := Eval vm_compute in
 match native_block with Some md => annotate_block native_owner.(inductive_mind) md
 | None => NEP.Build_mutual_inductive_body Finite 0 [] [] Monomorphic_ctx None end.
Definition typing_environment : NEP.global_env :=
 {| NEP.universes := native_env.(NT.Env.universes);
    NEP.declarations := map annotate_global (filter (fun d => negb (eqb d.1 native_owner.(inductive_mind))) native_env.(NT.Env.declarations));
    NEP.retroknowledge := native_env.(NT.Env.retroknowledge) |}.
Definition typing_sigma : NEP.global_env_ext := (typing_environment, Monomorphic_ctx).
Definition typing_ctype n := match typing_block.(NEP.ind_bodies) with
 | [body] => match nth_error body.(NEP.ind_ctors) n with Some cd => cd.(NEP.cstr_type) | None => witness_type end
 | _ => witness_type end.

Definition first_field := Eval vm_compute in typing_ctype 0.

Definition source_constructor_type n := match native_block with Some md =>
 match md.(NT.Env.ind_bodies) with b :: _ => match nth_error b.(NT.Env.ind_ctors) n with Some cd =>
 native_name_block native_owner.(inductive_mind) 1 0 [] cd.(NT.Env.cstr_type)
 | _ => NT.tSort Sort.type0 end | _ => NT.tSort Sort.type0 end | _ => NT.tSort Sort.type0 end.
MetaRocq Run (t <- tmEval lazy (source_constructor_type 0) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "original_Rel" ty).
MetaRocq Run (t <- tmEval lazy (PCUICToTemplate.trans (typing_ctype 0)) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "annotated_Rel" ty).
Definition actual_native_type_Rel := ltac:(let T := type of (@PCUICTyping.type_Rel) in exact T).
Example actual_type_Rel_preserved : actual_native_type_Rel = annotated_Rel := eq_refl.
Example quoted_type_Rel_preserved : original_Rel = annotated_Rel := eq_refl.
MetaRocq Run (t <- tmEval lazy (source_constructor_type 1) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "original_Sort" ty).
MetaRocq Run (t <- tmEval lazy (PCUICToTemplate.trans (typing_ctype 1)) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "annotated_Sort" ty).
Definition actual_native_type_Sort := ltac:(let T := type of (@PCUICTyping.type_Sort) in exact T).
Example actual_type_Sort_preserved : actual_native_type_Sort = annotated_Sort := eq_refl.
Example quoted_type_Sort_preserved : original_Sort = annotated_Sort := eq_refl.
MetaRocq Run (t <- tmEval lazy (source_constructor_type 2) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "original_Prod" ty).
MetaRocq Run (t <- tmEval lazy (PCUICToTemplate.trans (typing_ctype 2)) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "annotated_Prod" ty).
Definition actual_native_type_Prod := ltac:(let T := type of (@PCUICTyping.type_Prod) in exact T).
Example actual_type_Prod_preserved : actual_native_type_Prod = annotated_Prod := eq_refl.
Example quoted_type_Prod_preserved : original_Prod = annotated_Prod := eq_refl.
MetaRocq Run (t <- tmEval lazy (source_constructor_type 3) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "original_Lambda" ty).
MetaRocq Run (t <- tmEval lazy (PCUICToTemplate.trans (typing_ctype 3)) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "annotated_Lambda" ty).
Definition actual_native_type_Lambda := ltac:(let T := type of (@PCUICTyping.type_Lambda) in exact T).
Example actual_type_Lambda_preserved : actual_native_type_Lambda = annotated_Lambda := eq_refl.
Example quoted_type_Lambda_preserved : original_Lambda = annotated_Lambda := eq_refl.
MetaRocq Run (t <- tmEval lazy (source_constructor_type 4) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "original_LetIn" ty).
MetaRocq Run (t <- tmEval lazy (PCUICToTemplate.trans (typing_ctype 4)) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "annotated_LetIn" ty).
Definition actual_native_type_LetIn := ltac:(let T := type of (@PCUICTyping.type_LetIn) in exact T).
Example actual_type_LetIn_preserved : actual_native_type_LetIn = annotated_LetIn := eq_refl.
Example quoted_type_LetIn_preserved : original_LetIn = annotated_LetIn := eq_refl.
MetaRocq Run (t <- tmEval lazy (source_constructor_type 5) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "original_App" ty).
MetaRocq Run (t <- tmEval lazy (PCUICToTemplate.trans (typing_ctype 5)) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "annotated_App" ty).
Definition actual_native_type_App := ltac:(let T := type of (@PCUICTyping.type_App) in exact T).
Example actual_type_App_preserved : actual_native_type_App = annotated_App := eq_refl.
Example quoted_type_App_preserved : original_App = annotated_App := eq_refl.
MetaRocq Run (t <- tmEval lazy (source_constructor_type 6) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "original_Const" ty).
MetaRocq Run (t <- tmEval lazy (PCUICToTemplate.trans (typing_ctype 6)) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "annotated_Const" ty).
Definition actual_native_type_Const := ltac:(let T := type of (@PCUICTyping.type_Const) in exact T).
Example actual_type_Const_preserved : actual_native_type_Const = annotated_Const := eq_refl.
Example quoted_type_Const_preserved : original_Const = annotated_Const := eq_refl.
MetaRocq Run (t <- tmEval lazy (source_constructor_type 7) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "original_Ind" ty).
MetaRocq Run (t <- tmEval lazy (PCUICToTemplate.trans (typing_ctype 7)) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "annotated_Ind" ty).
Definition actual_native_type_Ind := ltac:(let T := type of (@PCUICTyping.type_Ind) in exact T).
Example actual_type_Ind_preserved : actual_native_type_Ind = annotated_Ind := eq_refl.
Example quoted_type_Ind_preserved : original_Ind = annotated_Ind := eq_refl.
MetaRocq Run (t <- tmEval lazy (source_constructor_type 8) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "original_Construct" ty).
MetaRocq Run (t <- tmEval lazy (PCUICToTemplate.trans (typing_ctype 8)) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "annotated_Construct" ty).
Definition actual_native_type_Construct := ltac:(let T := type of (@PCUICTyping.type_Construct) in exact T).
Example actual_type_Construct_preserved : actual_native_type_Construct = annotated_Construct := eq_refl.
Example quoted_type_Construct_preserved : original_Construct = annotated_Construct := eq_refl.
MetaRocq Run (t <- tmEval lazy (source_constructor_type 9) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "original_Case" ty).
MetaRocq Run (t <- tmEval lazy (PCUICToTemplate.trans (typing_ctype 9)) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "annotated_Case" ty).
Definition actual_native_type_Case := ltac:(let T := type of (@PCUICTyping.type_Case) in exact T).
Example actual_type_Case_preserved : actual_native_type_Case = annotated_Case := eq_refl.
Example quoted_type_Case_preserved : original_Case = annotated_Case := eq_refl.
MetaRocq Run (t <- tmEval lazy (source_constructor_type 10) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "original_Proj" ty).
MetaRocq Run (t <- tmEval lazy (PCUICToTemplate.trans (typing_ctype 10)) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "annotated_Proj" ty).
Definition actual_native_type_Proj := ltac:(let T := type of (@PCUICTyping.type_Proj) in exact T).
Example actual_type_Proj_preserved : actual_native_type_Proj = annotated_Proj := eq_refl.
Example quoted_type_Proj_preserved : original_Proj = annotated_Proj := eq_refl.
MetaRocq Run (t <- tmEval lazy (source_constructor_type 11) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "original_Fix" ty).
MetaRocq Run (t <- tmEval lazy (PCUICToTemplate.trans (typing_ctype 11)) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "annotated_Fix" ty).
Definition actual_native_type_Fix := ltac:(let T := type of (@PCUICTyping.type_Fix) in exact T).
Example actual_type_Fix_preserved : actual_native_type_Fix = annotated_Fix := eq_refl.
Example quoted_type_Fix_preserved : original_Fix = annotated_Fix := eq_refl.
MetaRocq Run (t <- tmEval lazy (source_constructor_type 12) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "original_CoFix" ty).
MetaRocq Run (t <- tmEval lazy (PCUICToTemplate.trans (typing_ctype 12)) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "annotated_CoFix" ty).
Definition actual_native_type_CoFix := ltac:(let T := type of (@PCUICTyping.type_CoFix) in exact T).
Example actual_type_CoFix_preserved : actual_native_type_CoFix = annotated_CoFix := eq_refl.
Example quoted_type_CoFix_preserved : original_CoFix = annotated_CoFix := eq_refl.
MetaRocq Run (t <- tmEval lazy (source_constructor_type 13) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "original_Prim" ty).
MetaRocq Run (t <- tmEval lazy (PCUICToTemplate.trans (typing_ctype 13)) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "annotated_Prim" ty).
Definition actual_native_type_Prim := ltac:(let T := type of (@PCUICTyping.type_Prim) in exact T).
Example actual_type_Prim_preserved : actual_native_type_Prim = annotated_Prim := eq_refl.
Example quoted_type_Prim_preserved : original_Prim = annotated_Prim := eq_refl.
MetaRocq Run (t <- tmEval lazy (source_constructor_type 14) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "original_Cumul" ty).
MetaRocq Run (t <- tmEval lazy (PCUICToTemplate.trans (typing_ctype 14)) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "annotated_Cumul" ty).
Definition actual_native_type_Cumul := ltac:(let T := type of (@PCUICTyping.type_Conv) in exact T).
Example actual_type_Cumul_preserved : actual_native_type_Cumul = annotated_Cumul := eq_refl.
Example quoted_type_Cumul_preserved : original_Cumul = annotated_Cumul := eq_refl.
MetaRocq Run (t <- tmEval lazy (source_constructor_type 15) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "original_Up" ty).
MetaRocq Run (t <- tmEval lazy (PCUICToTemplate.trans (typing_ctype 15)) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "annotated_Up" ty).
Definition actual_native_type_Up := ltac:(let T := type of (@PCUICTyping.type_Up) in exact T).
Example actual_type_Up_preserved : actual_native_type_Up = annotated_Up := eq_refl.
Example quoted_type_Up_preserved : original_Up = annotated_Up := eq_refl.
MetaRocq Run (t <- tmEval lazy (source_constructor_type 16) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "original_Raise" ty).
MetaRocq Run (t <- tmEval lazy (PCUICToTemplate.trans (typing_ctype 16)) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "annotated_Raise" ty).
Definition actual_native_type_Raise := ltac:(let T := type of (@PCUICTyping.type_Raise) in exact T).
Example actual_type_Raise_preserved : actual_native_type_Raise = annotated_Raise := eq_refl.
Example quoted_type_Raise_preserved : original_Raise = annotated_Raise := eq_refl.
MetaRocq Run (t <- tmEval lazy (source_constructor_type 17) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "original_Lower" ty).
MetaRocq Run (t <- tmEval lazy (PCUICToTemplate.trans (typing_ctype 17)) ;; ty <- tmUnquoteTyped Type t ;; tmDefinition "annotated_Lower" ty).
Definition actual_native_type_Lower := ltac:(let T := type of (@PCUICTyping.type_Lower) in exact T).
Example actual_type_Lower_preserved : actual_native_type_Lower = annotated_Lower := eq_refl.
Example quoted_type_Lower_preserved : original_Lower = annotated_Lower := eq_refl.
