From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import NestedMvpElab NestedMvpElabTests NestedMvpReannot.
From Stdlib Require Import ssrbool.
Import PCUICEnvironment.
Local Open Scope list_scope.

(* 1. the data file: only declarations with projections changed *)
Definition strip_b (b : one_inductive_body) : one_inductive_body :=
  {| ind_name := b.(ind_name); ind_indices := b.(ind_indices); ind_sort := b.(ind_sort); ind_type := b.(ind_type);
     ind_type_sort := b.(ind_type_sort); ind_kelim := b.(ind_kelim); ind_ctors := b.(ind_ctors);
     ind_projs := []; ind_relevance := b.(ind_relevance) |}.
Definition strip_m (md : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := md.(ind_finite); ind_npars := md.(ind_npars); ind_npars_rec := md.(ind_npars_rec);
     ind_params := md.(ind_params); ind_bodies := map strip_b md.(ind_bodies);
     ind_universes := md.(ind_universes); ind_variance := md.(ind_variance) |}.
Definition strip_d (d : global_decl) := match d with InductiveDecl md => InductiveDecl (strip_m md) | _ => d end.
Definition changed (ds : global_declarations) : list kername :=
  flat_map (fun d => if strip_d d.2 == d.2 then [] else [d.1]) ds.
Definition q1 := (#|el_rest0|, changed el_rest0, strip_m typing_block == typing_block).
Time Eval vm_compute in q1.

(* 2. projection nodes *)
Section Col.
Context (slots : bool).
Fixpoint pjn (t : term) : list term :=
  match t with
  | tProd _ _ _ A B => pjn A ++ pjn B
  | tLambda _ _ _ A B b => pjn A ++ (if slots then pjn B else []) ++ pjn b
  | tLetIn _ _ b B t T => pjn b ++ pjn B ++ pjn t ++ (if slots then pjn T else [])
  | tApp _ _ _ A B f a => (if slots then pjn A ++ pjn B else []) ++ pjn f ++ pjn a
  | tInd _ _ args => flat_map pjn args
  | tConstruct _ _ _ args => flat_map pjn args
  | tUp _ _ A => pjn A
  | tUpA T _ f => (if slots then pjn T else []) ++ pjn f
  | tCase _ p c brs => pjn c ++ flat_map (fun br => pjn br.(bbody)) brs
  | tProj p u args s c => tProj p u args s (tRel 0) :: pjn c
  | _ => []
  end.
End Col.
Definition pjd sl (d : context_decl) := pjn sl d.(decl_type) ++ match d.(decl_body) with Some b => pjn sl b | None => [] end.
Definition pjm sl (md : mutual_inductive_body) : list term :=
  flat_map (pjd sl) md.(ind_params) ++
  flat_map (fun b => flat_map (pjd sl) b.(ind_indices) ++ pjn sl b.(ind_type) ++
     flat_map (fun c => flat_map (pjd sl) c.(cstr_args) ++ flat_map (pjn sl) c.(cstr_indices) ++ pjn sl c.(cstr_type)) b.(ind_ctors)) md.(ind_bodies).
Definition pjg sl (d : global_decl) := match d with
  | InductiveDecl md => pjm sl md
  | ConstantDecl cb => pjn sl cb.(cst_type) ++ match cb.(cst_body) with Some b => pjn sl b | None => [] end end.
Definition raw_pj (t : term) := match t with tProj _ _ [] _ _ => true | _ => false end.
Definition md := mvp_elab_block (lookup_global el_rest_b) el_kn typing_block.
Definition q2 := (#|pjm false typing_block|, #|pjm false md|, #|pjm true md|, #|filter raw_pj (pjm true md)|, fold_right (fun x acc => if existsb (fun y => y == x) acc then acc else x :: acc) [] (pjm true md)).
Time Eval vm_compute in q2.
(* which declarations of the environment contain projection nodes, how many are left raw *)
Definition q3 := (flat_map (fun d => let l := pjg true d.2 in if #|l| == 0 then [] else [(d.1, #|l|, #|filter raw_pj l|)]) el_rest_b).
Time Eval vm_compute in q3.
(* 3. the declaration of the record *)
Definition recd (ds : global_declarations) : list (((kername × nat) × list projection_body) × list (list Sort.t)) :=
  flat_map (fun d : kername × global_decl => match d.2 with
  | InductiveDecl m => flat_map (fun b : one_inductive_body => match b.(ind_projs) with [] => [] | ps => [(d.1, m.(ind_npars), ps, map (fun c => map decl_sort c.(cstr_args)) b.(ind_ctors))] end) m.(ind_bodies)
  | _ => [] end) ds.
Definition sl (s : Sort.t) : list (string × nat) :=
  match s with sType u => map (fun e : Level.t × nat => (string_of_level e.1, e.2)) (LevelExprSet.elements u) | sProp => [("Prop"%bs,0)] | sSProp => [("SProp"%bs,0)] end.
Definition tm1 (t : term) : string := match t with tRel n => ("Rel" ++ string_of_nat n)%bs | tConst c _ => c.2 | tInd i _ _ => i.(inductive_mind).2 | _ => "?"%bs end.
Definition shp (x : ((kername × nat) × list projection_body) × list (list Sort.t)) :=
  (x.1.1.1.2, x.1.1.2, map (fun p => (p.(proj_name), tm1 p.(proj_type), sl p.(proj_sort))) x.1.2, map (map sl) x.2).
Time Eval vm_compute in (map shp (recd el_rest0)).
Time Eval vm_compute in (map shp (recd el_rest_b)).
Definition bodyof (k : string) (ds : global_declarations) := flat_map (fun d : kername × global_decl => if d.1.2 == k then match d.2 with ConstantDecl cb => match cb.(cst_body) with Some b => [b] | None => [] end | _ => [] end else []) ds.
Definition nd (t : term) := match t with tProj p u args s _ => [(p.(proj_arg), p.(proj_npars), #|u|, map tm1 args, sl s)] | _ => [] end.
Time Eval vm_compute in (flat_map (fun b => flat_map nd (pjn true b)) (bodyof "aa_arg"%bs el_rest0), flat_map (fun b => flat_map nd (pjn true b)) (bodyof "aa_arg"%bs el_rest_b),
   fold_right (fun x acc => if existsb (fun y => y == x) acc then acc else x :: acc) [] (flat_map (fun d : kername × global_decl => flat_map nd (pjg true d.2)) el_rest_b)).
(* the rebuilt projection types are the translated ones up to annotations *)
Definition q4 := (map (fun x => map (fun p => mvp_pin_erase p.(proj_type)) x.1.2) (recd el_rest_b) ==
                  map (fun x => map (fun p => mvp_pin_erase p.(proj_type)) x.1.2) (recd el_rest0),
                  mvp_pin_envb el_rest_b el_rest0, mvp_pin_blockb md typing_block,
                  mvp_elab_env_b el_rest_b == el_rest_b, mvp_elab_block (lookup_global el_rest_b) el_kn md == md).
Time Eval vm_compute in q4.
