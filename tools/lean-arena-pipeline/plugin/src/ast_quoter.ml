(* Quoting Rocq kernel terms directly into the OCaml values of the extracted
   Rocq4All checker.  This is MetaRocq's [Quoter] functor instantiated at the
   extracted Template syntax; it mirrors [constr_quoter.ml] of the Rocq4All
   tree (which builds the same values as Rocq terms), constructor for
   constructor, so that the checker receives what [MetaRocq Quote
   Recursively] would have produced. *)

open Names
module MC = Rocq4all_checker

module BaseQuoter =
struct
  type t = MC.Ast.term

  type quoted_ident = MC.Kernames.ident
  type quoted_int = MC.Datatypes.nat
  type quoted_bool = bool
  type quoted_name = MC.BasicAst.name
  type quoted_aname = MC.BasicAst.aname
  type quoted_relevance = MC.BasicAst.relevance
  type quoted_universe = MC.Universes.Universe.t
  type quoted_sort = MC.Universes.Sort.t
  type quoted_cast_kind = MC.BasicAst.cast_kind
  type quoted_kernel_name = MC.Kernames.kername
  type quoted_inductive = MC.Kernames.inductive
  type quoted_proj = MC.Kernames.projection
  type quoted_int63 = Uint63.t
  type quoted_float64 = Float64.t
  type quoted_pstring = Pstring.t

  type quoted_global_reference = unit

  type quoted_sort_quality_or_set = MC.Universes.allowed_eliminations
  type quoted_constraint_type = MC.UnivConstraintType.ConstraintType.t
  type quoted_univ_constraint = MC.Universes.UnivConstraint.t
  type quoted_univ_constraints = MC.Universes.UnivConstraintSet.t
  type quoted_univ_level = MC.Universes.Level.t
  type quoted_univ_instance = MC.Universes.Instance.t
  type quoted_univ_level_instance = MC.Universes.LevelInstance.t
  type quoted_univ_context = MC.Universes.UContext.t
  type quoted_contextset = MC.Universes.ContextSet.t
  type quoted_abstract_univ_context = MC.Universes.AUContext.t
  type quoted_variance = MC.Universes.Variance.t
  type quoted_universes_decl = MC.Universes.universes_decl

  type quoted_universes_entry = MC.Universes.universes_entry
  type quoted_ind_entry = quoted_ident * t * quoted_ident list * t list
  type quoted_definition_entry = MC.Ast.definition_entry
  type quoted_parameter_entry = MC.Ast.parameter_entry
  type quoted_constant_entry = MC.Ast.constant_entry
  type quoted_mind_entry = MC.Ast.mutual_inductive_entry
  type quoted_mind_finiteness = MC.BasicAst.recursivity_kind
  type quoted_entry = unit

  type quoted_context_decl = MC.Ast.Env.context_decl
  type quoted_context = MC.Ast.Env.context

  type quoted_one_inductive_body = MC.Ast.Env.one_inductive_body
  type quoted_mutual_inductive_body = MC.Ast.Env.mutual_inductive_body
  type quoted_constant_body = MC.Ast.Env.constant_body
  type quoted_global_decl = MC.Ast.Env.global_decl
  type quoted_global_declarations = MC.Ast.Env.global_declarations
  type quoted_retroknowledge = MC.Environment.Retroknowledge.t
  type quoted_global_env = MC.Ast.Env.global_env
  type quoted_program = MC.Ast.Env.program

  (* Data *)

  let quote_int =
    let rec nat acc i = if i = 0 then acc else nat (MC.Datatypes.S acc) (i - 1) in
    fun i ->
      if i < 0 then CErrors.anomaly Pp.(str "Negative int can't be quoted to nat.")
      else nat MC.Datatypes.O i

  let quote_bool b = b

  (* An extracted [byte] is an enumeration of 256 constant constructors, which
     OCaml represents by the integers 0 to 255. *)
  let quote_string (s : string) : MC.Kernames.ident =
    let rec go i acc =
      if i < 0 then acc
      else go (i - 1) (MC.Bytestring.String.String
                         ((Obj.magic (Char.code s.[i]) : MC.Byte.byte), acc))
    in go (String.length s - 1) MC.Bytestring.String.EmptyString

  let quote_ident i = quote_string (Id.to_string i)

  let quote_relevance = function
    | Sorts.Relevant -> MC.BasicAst.Relevant
    | Sorts.Irrelevant -> MC.BasicAst.Irrelevant
    | Sorts.RelevanceVar _ -> CErrors.user_err Pp.(str "Unresolved relevance after sort specialization.")

  let quote_name = function
    | Name.Anonymous -> MC.BasicAst.Rocq_nAnon
    | Name.Name id -> MC.BasicAst.Rocq_nNamed (quote_ident id)

  let quote_aname { Context.binder_name = n; Context.binder_relevance = r } =
    { MC.BasicAst.binder_name = quote_name n; MC.BasicAst.binder_relevance = quote_relevance r }

  let mkAnon () = MC.BasicAst.Rocq_nAnon
  let mkName id = MC.BasicAst.Rocq_nNamed id
  let mkBindAnn n r = { MC.BasicAst.binder_name = n; MC.BasicAst.binder_relevance = r }

  let quote_cast_kind = function
    | Constr.VMcast -> MC.BasicAst.VmCast
    | Constr.NATIVEcast -> MC.BasicAst.NativeCast
    | _ -> MC.BasicAst.Cast

  let quote_int63 i = i
  let quote_float64 f = f
  let quote_pstring s = s

  (* Names *)

  let quote_dirpath dp = List.map quote_ident (DirPath.repr dp)

  let rec quote_modpath = function
    | ModPath.MPfile dp -> MC.Kernames.MPfile (quote_dirpath dp)
    | ModPath.MPbound mbid ->
      let (i, id, dp) = MBId.repr mbid in
      MC.Kernames.MPbound (quote_dirpath dp, quote_ident id, quote_int i)
    | ModPath.MPdot (mp, l) -> MC.Kernames.MPdot (quote_modpath mp, quote_ident (Label.to_id l))

  let quote_kn kn =
    (quote_modpath (KerName.modpath kn), quote_ident (Label.to_id (KerName.label kn)))

  let quote_inductive (kn, i) = { MC.Kernames.inductive_mind = kn; MC.Kernames.inductive_ind = i }

  let quote_proj ind pars arg =
    { MC.Kernames.proj_ind = ind; MC.Kernames.proj_npars = pars; MC.Kernames.proj_arg = arg }

  (* Universes *)

  let quote_level l : MC.Universes.Level.t =
    if Univ.Level.is_set l then MC.Universes.Level.Rocq_lzero
    else match Univ.Level.var_index l with
      | Some x -> MC.Universes.Level.Rocq_lvar (quote_int x)
      | None -> MC.Universes.Level.Rocq_level (quote_string (Univ.Level.to_string l))

  let quote_univ_level = quote_level

  let universe_of_level l = MC.Universes.Universe.of_level l

  (* rocq-lean-import cannot put an algebraic universe where Rocq wants a
     level, so it names a level after the Lean universe it stands for and
     constrains it only from below, which Rocq's cumulativity makes enough:
     a global [Lean.Set+n.0] for [Set+n], and in a polymorphic declaration a
     further bound universe [Lean.u+k.0] for [u+k], or [Lean.max__a_b.0] for a
     maximum of such components. Rocq4All has no cumulativity, as Lean has
     none, so such a level is quoted as the universe it stands for.

     [lean_components names s] parses the name [s] into its components, each a
     known name (["Set"] or a bound universe's) with an increment; names may
     themselves contain ['_'], so known names are tried longest first. *)
  let lean_components (known : (string * MC.Universes.Level.t) list) (s : string) =
    let strip prefix s =
      if String.starts_with ~prefix s then
        Some (String.sub s (String.length prefix) (String.length s - String.length prefix))
      else None in
    match strip "Lean." s with
    | Some s when String.ends_with ~suffix:".0" s ->
      let s = String.sub s 0 (String.length s - 2) in
      let s, single = match strip "max__" s with Some r -> r, false | None -> s, true in
      let known = List.sort (fun (a, _) (b, _) -> compare (String.length b) (String.length a)) known in
      let n = String.length s in
      let rec digits p = if p < n && s.[p] >= '0' && s.[p] <= '9' then digits (p + 1) else p in
      let rec parse p =
        if p = n then Some [] else
        List.find_map (fun (name, level) ->
            let m = String.length name in
            if p + m <= n && String.sub s p m = name then
              let q, k =
                if p + m < n && s.[p + m] = '+' then
                  let q = digits (p + m + 1) in
                  if q = p + m + 1 then (p + m, 0) else (q, int_of_string (String.sub s (p + m + 1) (q - p - m - 1)))
                else (p + m, 0) in
              let rest = if q = n then Some [] else if s.[q] = '_' then parse (q + 1) else None in
              (match rest with
               | Some (_ :: _ as cs) when q < n -> Some ((level, k) :: cs)
               | Some [] when q = n -> Some [(level, k)]
               | _ -> None)
            else None) known in
      (match parse 0 with
       | Some [c] -> Some [c]
       | Some cs when not single -> Some cs
       | _ -> None)
    | _ -> None

  let set_name = [("Set", MC.Universes.Level.Rocq_lzero)]

  (* While a declaration is quoted, [lean_variables.(i)] is what its bound
     universe [i] stands for, when the importer introduced it. *)
  let lean_variables : (MC.Universes.Level.t * int) list option array ref = ref [||]

  let with_universe_names names f =
    let name = function Names.Name.Name id -> Some (Names.Id.to_string id) | Names.Name.Anonymous -> None in
    let strings = Array.map name names in
    let known = set_name @ List.concat (List.mapi (fun j o -> match o with
        | Some s when not (String.starts_with ~prefix:"Lean." s) -> [(s, MC.Universes.Level.Rocq_lvar (quote_int j))]
        | _ -> []) (Array.to_list strings)) in
    let saved = !lean_variables in
    lean_variables := Array.map (function Some s -> lean_components known s | None -> None) strings;
    Fun.protect ~finally:(fun () -> lean_variables := saved) f

  (* rocq-lean-import's [Lean.v] declares [Nat] in a universe of its own,
     which the importer adopts as its [Set+1] level. *)
  let predeclared_set1 () =
    match Rocqlib.lib_ref_opt "lean.Nat" with
    | Some (Names.GlobRef.IndRef ind) ->
      let _, mip = Global.lookup_inductive ind in
      Univ.Universe.level (Sorts.univ_of_sort mip.Declarations.mind_sort)
    | _ -> None

  let lean_level l =
    match Univ.Level.var_index l with
    | Some i -> if i < Array.length !lean_variables then !lean_variables.(i) else None
    | None ->
      if Univ.Level.is_set l then None
      else if (match predeclared_set1 () with Some p -> Univ.Level.equal p l | None -> false)
      then Some [(MC.Universes.Level.Rocq_lzero, 1)]
      else lean_components set_name (Univ.Level.to_string l)

  let quote_universe u =
    let expand (l, i) =
      match lean_level l with
      | Some cs -> List.map (fun (level, k) -> (level, quote_int (k + i))) cs
      | None -> [(quote_level l, quote_int i)] in
    match Univ.Universe.level u with
    | Some l when lean_level l = None -> universe_of_level (quote_level l)
    | _ ->
      let levels = List.concat_map expand (Univ.Universe.repr u) in
      MC.Universes.Universe.from_kernel_repr (List.hd levels) (List.tl levels)

  let quote_sort = function
    | Sorts.Set -> MC.Universes.Sort.Rocq_sType (quote_universe Univ.Universe.type0)
    | Sorts.Prop -> MC.Universes.Sort.Rocq_sProp
    | Sorts.SProp -> MC.Universes.Sort.Rocq_sSProp
    | Sorts.Type u -> MC.Universes.Sort.Rocq_sType (quote_universe u)
    (* template qualities: a template block is quoted at its [Type] reading,
       Prop-lowered occurrences go to its copy at [Prop] (see [Quoter]) *)
    | Sorts.GSort (_, u) | Sorts.VSort (_, u) -> MC.Universes.Sort.Rocq_sType (quote_universe u)

  let quote_sort_quality_or_set = function
    | UnivGen.QualityOrSet.(Qual (QConstant QProp)) -> MC.Universes.IntoProp
    | UnivGen.QualityOrSet.(Qual (QConstant QSProp)) -> MC.Universes.IntoSProp
    | UnivGen.QualityOrSet.Set -> MC.Universes.IntoAny
    | UnivGen.QualityOrSet.(Qual (QConstant QType)) -> MC.Universes.IntoAny
    | UnivGen.QualityOrSet.(Qual (QVar _ | QGlobal _)) -> MC.Universes.IntoAny

  let quote_constraint_type = function
    | Univ.UnivConstraint.Lt | Univ.UnivConstraint.Le -> MC.UnivConstraintType.ConstraintType.Le
    | Univ.UnivConstraint.Eq -> MC.UnivConstraintType.ConstraintType.Eq

  (* [l < l'] is quoted as [l + 1 <= l'], as constr_quoter does. *)
  let quote_univ_constraint ((l1, ct, l2) : Univ.UnivConstraint.t) =
    (* through [quote_universe], so that an importer level is read as the
       universe it stands for here too *)
    let u1 = quote_universe (Univ.Universe.make l1) in
    let u1 = if ct == Univ.UnivConstraint.Lt then MC.Universes.Universe.succ u1 else u1 in
    MC.Universes.UnivConstraint.make u1 (quote_constraint_type ct) (quote_universe (Univ.Universe.make l2))

  let quote_univ_constraints cs =
    List.fold_left (fun acc c -> MC.Universes.UnivConstraintSet.add (quote_univ_constraint c) acc)
      MC.Universes.UnivConstraintSet.empty (Univ.UnivConstraints.elements cs)

  let no_sort_variables qarr what =
    if not (CArray.is_empty qarr) then
      CErrors.user_err Pp.(str "Quoting sort polymorphic " ++ str what ++ str " not yet supported.")

  let quote_univ_instance u =
    let qarr, uarr = UVars.Instance.to_array u in
    no_sort_variables qarr "instances";
    CArray.map_to_list (fun l -> quote_universe (Univ.Universe.make l)) uarr

  let quote_univ_instance_universes us =
    CArray.map_to_list quote_universe us

  let quote_univ_level_instance u =
    let qarr, uarr = UVars.Instance.to_array u in
    no_sort_variables qarr "instances";
    CArray.map_to_list quote_level uarr

  let quote_variance = function
    | UVars.Variance.Irrelevant -> MC.Universes.Variance.Irrelevant
    | UVars.Variance.Covariant -> MC.Universes.Variance.Covariant
    | UVars.Variance.Invariant -> MC.Universes.Variance.Invariant

  let quote_contextset uctx =
    let levels = List.map quote_level (Univ.Level.Set.elements (Univ.ContextSet.levels uctx)) in
    (MC.Universes.LevelSetProp.of_list levels,
     quote_univ_constraints (Univ.ContextSet.constraints uctx))

  let quote_univ_context uctx =
    let { UVars.quals = qarr; UVars.univs = uarr } = UVars.UContext.names uctx in
    no_sort_variables qarr "ucontext";
    let names = CArray.map_to_list quote_name uarr in
    let inst = quote_univ_level_instance (UVars.UContext.instance uctx) in
    let cs = quote_univ_constraints (UVars.UContext.univ_constraints uctx) in
    MC.Universes.UContext.make names (MC.Universes.UContext.make' inst cs)

  let quote_abstract_univ_context uctx =
    let { UVars.quals = qarr; UVars.univs = uarr } = UVars.AbstractContext.names uctx in
    no_sort_variables qarr "abstract universe context";
    let names = CArray.map_to_list quote_name uarr in
    let cs = quote_univ_constraints (UVars.UContext.univ_constraints (UVars.AbstractContext.repr uctx)) in
    MC.Universes.AUContext.make names cs

  let mkMonomorphic_ctx () = MC.Universes.Monomorphic_ctx
  let mkPolymorphic_ctx c = MC.Universes.Polymorphic_ctx c
  let mkMonomorphic_entry () = MC.Universes.Monomorphic_entry
  let mkPolymorphic_entry c = MC.Universes.Polymorphic_entry c

  (* Terms *)

  let mkRel n = MC.Ast.Rocq_tRel n
  let mkVar id = MC.Ast.Rocq_tVar id
  let mkEvar n args = MC.Ast.Rocq_tEvar (n, Array.to_list args)
  let mkSort s = MC.Ast.Rocq_tSort s
  let mkCast c k t = MC.Ast.Rocq_tCast (c, k, t)
  let mkProd na t b = MC.Ast.Rocq_tProd (na, t, b)
  let mkLambda na t b = MC.Ast.Rocq_tLambda (na, t, b)
  let mkLetIn na b t c = MC.Ast.Rocq_tLetIn (na, b, t, c)
  let mkApp f xs = MC.Ast.Rocq_tApp (f, Array.to_list xs)
  let mkConst c u = MC.Ast.Rocq_tConst (c, u)
  let mkInd i u = MC.Ast.Rocq_tInd (i, u)
  let mkConstruct (ind, i) u = MC.Ast.Rocq_tConstruct (ind, i, u)
  let mkProj p c = MC.Ast.Rocq_tProj (p, c)
  let mkInt i = MC.Ast.Rocq_tInt i
  let mkFloat f = MC.Ast.Rocq_tFloat f
  let mkString s = MC.Ast.Rocq_tString s
  let mkArray u arr ~default ~ty = MC.Ast.Rocq_tArray (u, Array.to_list arr, default, ty)

  let mk_defs (rargs, (ns, ts, ds)) =
    List.init (Array.length ns) (fun i ->
        { MC.TemplateBasicAst.dname = ns.(i); MC.TemplateBasicAst.dtype = ts.(i);
          MC.TemplateBasicAst.dbody = ds.(i); MC.TemplateBasicAst.rarg = rargs.(i) })

  let mkFix ((rargs, i), defs) = MC.Ast.Rocq_tFix (mk_defs (rargs, defs), i)
  let mkCoFix ((rargs, i), defs) = MC.Ast.Rocq_tCoFix (mk_defs (rargs, defs), i)

  (* Binder name arrays come innermost first, as in constr_quoter. *)
  let mkCase (ind, npar, r) (uinst, pars, pctx, pret, pinv) c brs =
    let info = { MC.BasicAst.ci_ind = ind; MC.BasicAst.ci_npar = npar; MC.BasicAst.ci_relevance = r } in
    let pred = { MC.Ast.puinst = uinst; MC.Ast.pparams = Array.to_list pars;
                 MC.Ast.pcontext = List.rev (Array.to_list pctx); MC.Ast.preturn = pret;
                 MC.Ast.pinvert = Option.map Array.to_list pinv } in
    let branches = List.map (fun (bctx, body) ->
        { MC.Ast.bcontext = List.rev (Array.to_list bctx); MC.Ast.bbody = body }) brs in
    MC.Ast.Rocq_tCase (info, pred, c, branches)

  (* Declarations *)

  let quote_context_decl na b t =
    { MC.TemplateBasicAst.decl_name = na; MC.TemplateBasicAst.decl_body = b;
      MC.TemplateBasicAst.decl_type = t }

  let quote_context ctx = ctx

  let quote_mind_finiteness = function
    | Declarations.Finite -> MC.BasicAst.Finite
    | Declarations.CoFinite -> MC.BasicAst.CoFinite
    | Declarations.BiFinite -> MC.BasicAst.BiFinite

  let mk_one_inductive_body (na, indices, sort, ty, kelim, ctors, projs, relevance) =
    let ctors = List.map (fun (name, args, idx, cty, arity) ->
        { MC.Ast.Env.cstr_name = name; MC.Ast.Env.cstr_args = args; MC.Ast.Env.cstr_indices = idx;
          MC.Ast.Env.cstr_type = cty; MC.Ast.Env.cstr_arity = arity }) ctors in
    let projs = List.map (fun (name, rel, pty) ->
        { MC.Ast.Env.proj_name = name; MC.Ast.Env.proj_relevance = rel; MC.Ast.Env.proj_type = pty }) projs in
    { MC.Ast.Env.ind_name = na; MC.Ast.Env.ind_indices = indices; MC.Ast.Env.ind_sort = sort;
      MC.Ast.Env.ind_type = ty; MC.Ast.Env.ind_kelim = kelim; MC.Ast.Env.ind_ctors = ctors;
      MC.Ast.Env.ind_projs = projs; MC.Ast.Env.ind_relevance = relevance }

  let mk_mutual_inductive_body finite npars npars_rec params inds uctx var =
    { MC.Ast.Env.ind_finite = finite; MC.Ast.Env.ind_npars = npars; ind_npars_rec = npars_rec; MC.Ast.Env.ind_params = params;
      MC.Ast.Env.ind_bodies = inds; MC.Ast.Env.ind_universes = uctx; MC.Ast.Env.ind_variance = var }

  let mk_constant_body ty body uctx rel height opaque =
    { MC.Ast.Env.cst_type = ty; MC.Ast.Env.cst_body = body; MC.Ast.Env.cst_universes = uctx;
      MC.Ast.Env.cst_relevance = rel; MC.Ast.Env.cst_quot = None; MC.Ast.Env.cst_height = height; MC.Ast.Env.cst_abbrev = false; MC.Ast.Env.cst_opaque = opaque }

  let mk_inductive_decl m = MC.Ast.Env.InductiveDecl m
  let mk_constant_decl c = MC.Ast.Env.ConstantDecl c

  let empty_global_declarations () = []
  let add_global_decl kn d l = (kn, d) :: l

  type pre_quoted_retroknowledge =
    { retro_int63 : quoted_kernel_name option;
      retro_float64 : quoted_kernel_name option;
      retro_string : quoted_kernel_name option;
      retro_array : quoted_kernel_name option }

  let quote_retroknowledge r =
    { MC.Environment.Retroknowledge.retro_int63 = r.retro_int63;
      MC.Environment.Retroknowledge.retro_float64 = r.retro_float64;
      MC.Environment.Retroknowledge.retro_string = r.retro_string;
      MC.Environment.Retroknowledge.retro_array = r.retro_array;
      MC.Environment.Retroknowledge.retro_quot = None;
      MC.Environment.Retroknowledge.retro_quot_mk = None;
      MC.Environment.Retroknowledge.retro_eq = None }

  let mk_global_env univs decls retro =
    { MC.Ast.Env.universes = univs; MC.Ast.Env.declarations = decls; MC.Ast.Env.retroknowledge = retro }

  let mk_program env t = (env, t)

  (* Entries are part of the interface but not used by recursive quoting. *)

  let quote_mutual_inductive_entry (mf, mp, is, univs, variance) =
    { MC.Ast.mind_entry_record = None; MC.Ast.mind_entry_finite = mf; MC.Ast.mind_entry_params = mp;
      MC.Ast.mind_entry_inds = List.map (fun (id, ar, cn, ct) ->
          { MC.Ast.mind_entry_typename = id; MC.Ast.mind_entry_arity = ar;
            MC.Ast.mind_entry_consnames = cn; MC.Ast.mind_entry_lc = ct }) is;
      MC.Ast.mind_entry_universes = univs; MC.Ast.mind_entry_template = false;
      MC.Ast.mind_entry_variance = Option.map (List.map (fun v -> v)) variance;
      MC.Ast.mind_entry_private = None }

  let quote_definition_entry ty body univs opaque =
    { MC.Ast.definition_entry_type = ty; MC.Ast.definition_entry_body = body;
      MC.Ast.definition_entry_universes = univs; MC.Ast.definition_entry_opaque = opaque }

  let quote_parameter_entry ty univs =
    { MC.Ast.parameter_entry_type = ty; MC.Ast.parameter_entry_universes = univs }

  let quote_constant_entry = function
    | Tm_util.Left ce -> MC.Ast.DefinitionEntry ce
    | Tm_util.Right pe -> MC.Ast.ParameterEntry pe
end

module AstQuoter = Quoter.Quoter (BaseQuoter)
