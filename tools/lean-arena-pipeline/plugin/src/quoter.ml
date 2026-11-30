open Names
open Entries
open Declarations
open Pp

open Tm_util
open Reification

let inductive_sort mip = mip.mind_sort

let cast_prop = ref (false)

(* whether Set Template Cast Propositions is on, as needed for erasure in Certicoq *)
let is_cast_prop () = !cast_prop

let metarocq_cat = match CWarnings.get_category "metarocq" with
  | There c -> c
  | OtherType -> assert false
  | NotThere -> CWarnings.create_category ~name:"metarocq" ()

let make_warning_if_not_exist w =
  match CWarnings.get_warning w with
  | There w -> w
  | OtherType -> assert false (* used as category *)
  | NotThere -> CWarnings.create_warning ~name:w ~from:[metarocq_cat] ()

let warn_primitive_turned_into_axiom =
  CWarnings.create_in (make_warning_if_not_exist "primitive-turned-into-axiom")
          Pp.(fun prim -> str "Quoting primitive " ++ str prim ++ str " into an axiom.")

let warn_symbol_turned_into_axiom =
  CWarnings.create_in (make_warning_if_not_exist "symbol-turned-into-axiom")
          Pp.(fun prim -> str "Quoting symbol " ++ str prim ++ str " into an axiom.")
let warn_ignoring_private_polymorphic_universes =
  CWarnings.create_in (make_warning_if_not_exist "private-polymorphic-universes-ignored")
          Pp.(fun () -> str "Ignoring private polymorphic universes.")

let toDecl (old: Name.t Constr.binder_annot * ((Constr.constr) option) * Constr.constr) : Constr.rel_declaration =
  let (name,value,typ) = old in
  match value with
  | Some value -> Context.Rel.Declaration.LocalDef (name,value,typ)
  | None -> Context.Rel.Declaration.LocalAssum (name,typ)

let getType env (t:Constr.t) : Constr.t =
    EConstr.to_constr Evd.empty (Retyping.get_type_of env Evd.empty (EConstr.of_constr t))

let hnf_type env ty =
  let rec hnf_type continue ty =
    match Constr.kind ty with
      Constr.Prod (n,t,b) -> Constr.mkProd (n,t,hnf_type true b)
    | Constr.LetIn _
      | Constr.Cast _
      | Constr.App _ when continue ->
       hnf_type false (Reduction.whd_all env ty)
    | _ -> ty
  in
  hnf_type true ty

(* A local, checked Prop-only proof can replace the Stdlib induction body.
   Keep the source declaration's name and type, and quote/check the replacement
   dependency normally. The compatibility modules register each source/target pair. *)
let registered_induction_body env c key =
  match Rocqlib.lib_ref_opt (key ^ ".source"),
        Rocqlib.lib_ref_opt (key ^ ".target") with
  | Some (GlobRef.ConstRef source), Some (GlobRef.ConstRef target)
    when KerName.equal (Constant.canonical c) (Constant.canonical source) ->
      let original = Environ.lookup_constant c env in
      let replacement = Environ.lookup_constant target env in
      begin match original.const_universes, replacement.const_universes,
                  replacement.const_body with
      | Monomorphic, Monomorphic, Def _ ->
          if not (Reductionops.is_conv env (Evd.from_env env)
            (EConstr.of_constr original.const_type)
            (EConstr.of_constr replacement.const_type)) then
            CErrors.user_err (str "Induction quotation replacement has a different type");
          Some (Constr.mkConst target)
      | _ -> CErrors.user_err
          (str "Induction quotation replacement must be transparent and monomorphic")
      end
  | _ -> None

let induction_body env c =
  let rec find = function
    | [] -> None
    | key :: rest ->
        match registered_induction_body env c key with
        | Some body -> Some body
        | None -> find rest
  in
  find ["metarocq.quotation.positive_induction";
        "metarocq.quotation.integer_induction";
        "metarocq.quotation.natural_induction";
        "metarocq.quotation.natural_bi_induction";
        "metarocq.quotation.natural_strong_induction"]

(* Reduce only fully applied equality transports whose proof computes to
   reflexivity. In particular, equal endpoints alone do not justify this step.
   Keep the transported value unexpanded, and preserve any extra arguments.
   Kernel conversion checks the result, including the registered identities. *)
let reflexive_transport env sigma f args original =
  match Constr.kind f, Rocqlib.lib_ref_opt "core.eq.rect",
        Rocqlib.lib_ref_opt "core.eq.refl" with
  | Constr.Const (c, _), Some (GlobRef.ConstRef rect),
    Some (GlobRef.ConstructRef refl)
    when Array.length args >= 6 &&
      KerName.equal (Constant.canonical c) (Constant.canonical rect) ->
      let proof = Reduction.whd_all env args.(5) in
      let head, _ = Constr.decompose_app proof in
      begin match Constr.kind head with
      | Constr.Construct (ctor, _) when Names.Construct.CanOrd.equal ctor refl ->
          let result = Constr.mkApp (args.(3), Array.sub args 6 (Array.length args - 6)) in
          if Reductionops.is_conv env sigma (EConstr.of_constr original)
              (EConstr.of_constr result) then Some result else None
      | _ -> None
      end
  | _ -> None

(* Specialize transparent helper applications at a proposition or propositional family.
   This removes the implicit Prop-to-Type use at their interface by ordinary
   reduction, without changing the declaration or coercing any sort. Opaque
   helpers and data-valued families remain untouched. *)
let propositional_helper env sigma f args original =
  let rec family_sort env depth ty =
    match Constr.kind (Reduction.whd_all env ty) with
    | Constr.Prod (na, domain, codomain) ->
        family_sort (Environ.push_rel
          (Context.Rel.Declaration.LocalAssum (na, domain)) env) (depth + 1) codomain
    | Constr.Sort s -> Some (depth, s)
    | _ -> None in
  let rec needs_specialization ty index =
    if index >= Array.length args then false else
    match Constr.kind (Reduction.whd_all env ty) with
    | Constr.Prod (_, domain, codomain) ->
        let specializes = match family_sort env 0 domain with
          | Some (arity, s) when (match s with Sorts.Type _ | Sorts.Set -> true | _ -> false) ->
              let actual = EConstr.to_constr sigma
                (Retyping.get_type_of env sigma (EConstr.of_constr args.(index))) in
              begin match family_sort env 0 actual with
              | Some (actual_arity, actual_sort) ->
                  actual_arity = arity && Sorts.is_prop actual_sort
              | _ -> false end
          | _ -> false in
        specializes || needs_specialization (Vars.subst1 args.(index) codomain) (index + 1)
    | _ -> false in
  match Constr.kind f with
  | Constr.Const (c, u) ->
      begin match (Environ.lookup_constant c env).const_body with
      | Def _ when needs_specialization (Typeops.type_of_constant_in env (c, u)) 0 ->
          let result = Reduction.whd_all env original in
          if not (Constr.equal original result) &&
              Reductionops.is_conv env sigma (EConstr.of_constr original)
                (EConstr.of_constr result) then Some result else None
      | _ -> None end
  | _ -> None

(* A registered Prop-only proof may replace an applied Type-valued order-case
   helper. Unlike reduction, this reconstructs a proof: check the candidate in
   the kernel and compare its type with the original proposition. Never use it
   for a Type-valued predicate or without the predicate argument. *)
let propositional_case_proof env sigma f args original =
  let key = "metarocq.quotation.positive_max_case" in
  match Constr.kind f, Rocqlib.lib_ref_opt (key ^ ".source"),
        Rocqlib.lib_ref_opt (key ^ ".target") with
  | Constr.Const (c, _), Some (GlobRef.ConstRef source),
    Some (GlobRef.ConstRef target)
    when Array.length args >= 3 &&
      KerName.equal (Constant.canonical c) (Constant.canonical source) ->
      let predicate_type = (Typeops.infer env args.(2)).Environ.uj_type in
      let is_prop = match Constr.kind (Reduction.whd_all env predicate_type) with
        | Constr.Prod (na, domain, codomain) ->
            let extended = Environ.push_rel
              (Context.Rel.Declaration.LocalAssum (na, domain)) env in
            begin match Constr.kind (Reduction.whd_all extended codomain) with
            | Constr.Sort s -> Sorts.is_prop s | _ -> false end
        | _ -> false in
      if not is_prop then None else
      let () = if KerName.equal (Constant.canonical source) (Constant.canonical target) then
        CErrors.user_err (str "Proposition quotation replacement must differ from its source") in
      let replacement = Environ.lookup_constant target env in
      begin match replacement.const_universes, replacement.const_body with
      | Monomorphic, Def _ ->
          let expected = (Typeops.infer env original).Environ.uj_type in
          begin match Constr.kind (Reduction.whd_all env
              (Typeops.infer env expected).Environ.uj_type) with
          | Constr.Sort s when Sorts.is_prop s ->
              let result = Constr.mkApp (Constr.mkConst target, args) in
              let actual = try (Typeops.infer env result).Environ.uj_type
                with e when CErrors.noncritical e ->
                  CErrors.user_err (str "Proposition quotation replacement is not well typed") in
              if not (Reductionops.is_conv env sigma (EConstr.of_constr actual)
                  (EConstr.of_constr expected)) then
                CErrors.user_err (str "Proposition quotation replacement has a different type");
              Some result
          | _ -> None end
      | _ -> CErrors.user_err
          (str "Proposition quotation replacement must be transparent and monomorphic")
      end
  | _ -> None

let normalize_eliminator_application env sigma f args original =
  match propositional_case_proof env sigma f args original with
  | Some _ as result -> result
  | None ->
      match reflexive_transport env sigma f args original with
      | Some _ as result -> result
      | None -> propositional_helper env sigma f args original

(* An immediate proof let may become dead after elimination reduction. Avoid
   retaining its now-unused type/dependencies, but keep bindings used by the
   transported value. Inspect one body node, not entire let spines. *)
let normalize_eliminator env sigma trm =
  match Constr.kind trm with
  | Constr.App (f, args) -> normalize_eliminator_application env sigma f args trm
  | Constr.LetIn (na, value, ty, body) ->
      begin match Constr.kind body with
      | Constr.App (f, args) ->
          let env = Environ.push_rel
            (Context.Rel.Declaration.LocalDef (na, value, ty)) env in
          begin match normalize_eliminator_application env sigma f args body with
          | Some body -> Some (if Vars.noccurn 1 body then Vars.subst1 value body
                              else Constr.mkLetIn (na, value, ty, body))
          | None -> None
          end
      | _ -> None
      end
  | _ -> None

(* PCUIC reads recursive argument/result heads syntactically. Expose only
   those parts of the declared type while quoting an already typed Rocq block.
   Reduction follows the local telescope, including let-bound aliases. This
   changes annotations by conversion; the exported block is still checked by
   the ordinary recursive-shape and guard checks. [None] selects a cofixpoint
   result, [Some n] a fixpoint's decreasing argument. *)
let rec expose_recursive_type env argument ty =
  let ty = Reduction.whd_all env ty in
  match Constr.kind ty with
  | Constr.Prod (na, domain, codomain) ->
      begin match argument with
      | Some 0 ->
          let exposed = Reduction.whd_all env domain in
          if exposed == domain then ty else Constr.mkProd (na, exposed, codomain)
      | _ ->
          let env = Environ.push_rel
            (Context.Rel.Declaration.LocalAssum (na, domain)) env in
          let argument = Option.map (fun n -> n - 1) argument in
          let exposed = expose_recursive_type env argument codomain in
          if exposed == codomain then ty else Constr.mkProd (na, domain, exposed)
      end
  | _ -> ty

(* The movability test reads closed inductive fields syntactically. Keep the
   constructor context and full type in sync when exposing a transparent alias
   to such a field. Only follow direct, monomorphic aliases. *)
let expose_template_field env ty =
  let rec inductive_head t =
    match Constr.kind t with
    | Constr.Const (c, u) when UVars.Instance.is_empty u ->
        begin match (Environ.lookup_constant c env).const_body with
        | Def body -> inductive_head body
        | _ -> None
        end
    | Constr.Ind ((kn, _), u) when UVars.Instance.is_empty u &&
        (Environ.lookup_mind kn env).mind_template = None -> Some t
    | _ -> None
  in
  Option.default ty (inductive_head ty)

(* The indices of a scrutinee's type, which MetaLean's direct checker expects
   on every match while Rocq records them only for [CaseInvert]. *)
let case_indices env ci discr =
  let _, args = Constr.decompose_app (Reduction.whd_all env (getType env discr)) in
  Array.sub args ci.Constr.ci_npar (Array.length args - ci.Constr.ci_npar)



module type BaseQuoter =
sig
  include Reification

  val mkRel : quoted_int -> t
  val mkVar : quoted_ident -> t
  val mkEvar : quoted_int -> t array -> t
  val mkSort : quoted_sort -> t
  val mkCast : t -> quoted_cast_kind -> t -> t
  val mkProd : quoted_aname -> t -> t -> t
  val mkLambda : quoted_aname -> t -> t -> t
  val mkLetIn : quoted_aname -> t -> t -> t -> t
  val mkApp : t -> t array -> t
  val mkConst : quoted_kernel_name -> quoted_univ_instance -> t
  val mkInd : quoted_inductive -> quoted_univ_instance -> t
  val mkConstruct : quoted_inductive * quoted_int -> quoted_univ_instance -> t
  val mkCase : (quoted_inductive * quoted_int * quoted_relevance) ->
    (quoted_univ_instance * t array * quoted_aname array * t * t array option) -> (* predicate: instance, params, binder names, return type, inversion indices *)
     t -> (quoted_aname array * t) list (* branches *) -> t
  val mkProj : quoted_proj -> t -> t
  val mkFix : (quoted_int array * quoted_int) * (quoted_aname array * t array * t array) -> t
  val mkCoFix : (quoted_int array * quoted_int) * (quoted_aname array * t array * t array) -> t
  val mkInt : quoted_int63 -> t
  val mkFloat : quoted_float64 -> t
  val mkString : quoted_pstring -> t
  val mkArray : quoted_universe -> t array -> default:t -> ty:t -> t

  val mkBindAnn : quoted_name -> quoted_relevance -> quoted_aname
  val mkName : quoted_ident -> quoted_name
  val mkAnon : unit -> quoted_name

  val quote_ident : Id.t -> quoted_ident
  val quote_name : Name.t -> quoted_name
  val quote_aname : Name.t Constr.binder_annot -> quoted_aname
  val quote_relevance : Sorts.relevance -> quoted_relevance
  val quote_int : int -> quoted_int
  val quote_bool : bool -> quoted_bool
  val quote_sort : Sorts.t -> quoted_sort
  (* Run a quotation inside one declaration, whose bound universes have these names. *)
  val with_universe_names : Names.Name.t array -> (unit -> 'a) -> 'a
  val quote_sort_quality_or_set : UnivGen.QualityOrSet.t -> quoted_sort_quality_or_set
  val quote_cast_kind : Constr.cast_kind -> quoted_cast_kind
  val quote_kn : KerName.t -> quoted_kernel_name
  val quote_inductive : quoted_kernel_name * quoted_int -> quoted_inductive
  val quote_proj : quoted_inductive -> quoted_int -> quoted_int -> quoted_proj

  (* Primitive objects *)
  val quote_int63 : Uint63.t -> quoted_int63
  val quote_float64 : Float64.t -> quoted_float64
  val quote_pstring : Pstring.t -> quoted_pstring

  val quote_univ_constraint : Univ.UnivConstraint.t -> quoted_univ_constraint
  val quote_univ_level : Univ.Level.t -> quoted_univ_level
  val quote_univ_instance : UVars.Instance.t -> quoted_univ_instance
  (* an instance of (possibly algebraic) universes, as computed for an
     occurrence of a template inductive *)
  val quote_univ_instance_universes : Univ.Universe.t array -> quoted_univ_instance
  val quote_univ_constraints : Univ.UnivConstraints.t -> quoted_univ_constraints
  val quote_univ_context : UVars.UContext.t -> quoted_univ_context
  val quote_contextset : Univ.ContextSet.t -> quoted_contextset
  val quote_variance : UVars.Variance.t -> quoted_variance
  val quote_abstract_univ_context : UVars.AbstractContext.t -> quoted_abstract_univ_context

  val mkMonomorphic_entry : unit -> quoted_universes_entry
  val mkPolymorphic_entry : quoted_univ_context -> quoted_universes_entry

  val mkMonomorphic_ctx : unit -> quoted_universes_decl
  val mkPolymorphic_ctx : quoted_abstract_univ_context -> quoted_universes_decl

  val quote_mind_finiteness : Declarations.recursivity_kind -> quoted_mind_finiteness
  val quote_mutual_inductive_entry :
    quoted_mind_finiteness * quoted_context (* params *) * quoted_ind_entry list *
    quoted_universes_entry * quoted_variance option list option ->
    quoted_mind_entry

  val quote_definition_entry : t option -> t -> quoted_universes_entry -> bool (* opaque *) -> quoted_definition_entry
  val quote_parameter_entry : t -> quoted_universes_entry -> quoted_parameter_entry
  val quote_constant_entry : (quoted_definition_entry, quoted_parameter_entry) sum -> quoted_constant_entry

  (* val quote_entry : (quoted_constant_entry, quoted_mind_entry) sum option > quoted_entry *)

  val quote_context_decl : quoted_aname -> t option -> t -> quoted_context_decl
  val quote_context : quoted_context_decl list -> quoted_context

  val mk_one_inductive_body :
    quoted_ident *
    quoted_context (* ind indices context *) *
    quoted_sort (* ind sort *) *
    t (* ind type *) *
    quoted_sort_quality_or_set *
    (quoted_ident * quoted_context (* arguments context *) *
      t list (* indices in the conclusion *) *
      t (* constr type *) *
      quoted_int (* arity (w/o lets) *)) list *
    (quoted_ident * quoted_relevance *  t (* projection type *)) list *
    quoted_relevance ->
    quoted_one_inductive_body

  val mk_mutual_inductive_body :
    quoted_mind_finiteness
    -> quoted_int (* number of params (no lets) *)
    -> quoted_int (* uniform recursive parameter prefix *)
    -> quoted_context (* parameters context with lets *)
    -> quoted_one_inductive_body list
    -> quoted_universes_decl
    -> quoted_variance list option
    -> quoted_mutual_inductive_body

  val mk_constant_body : t (* type *) -> t option (* body *) -> quoted_universes_decl -> quoted_relevance -> quoted_int -> bool (* opaque *) -> quoted_constant_body

  val mk_inductive_decl : quoted_mutual_inductive_body -> quoted_global_decl

  val mk_constant_decl : quoted_constant_body -> quoted_global_decl

  val empty_global_declarations : unit -> quoted_global_declarations
  val add_global_decl : quoted_kernel_name -> quoted_global_decl -> quoted_global_declarations -> quoted_global_declarations

  type pre_quoted_retroknowledge =
    { retro_int63 : quoted_kernel_name option;
      retro_float64 : quoted_kernel_name option;
      retro_string : quoted_kernel_name option;
      retro_array : quoted_kernel_name option }

  val quote_retroknowledge : pre_quoted_retroknowledge -> quoted_retroknowledge

  val mk_global_env : quoted_contextset -> quoted_global_declarations -> quoted_retroknowledge -> quoted_global_env
  val mk_program : quoted_global_env -> t -> quoted_program

  val universe_of_level : quoted_univ_level -> quoted_universe
end



module Quoter (Q : BaseQuoter) =
struct
  let universe_names = function
    | Declarations.Monomorphic -> [||]
    | Declarations.Polymorphic ctx -> (UVars.AbstractContext.names ctx).UVars.univs


  let push_rel decl (in_prop, env) = (in_prop, Environ.push_rel decl env)
  let push_rel_context ctx (in_prop, env) = (in_prop, Environ.push_rel_context ctx env)

  let get_abstract_inductive_universes iu =
    match iu with
    | Declarations.Monomorphic -> UVars.UContext.empty
    | Polymorphic ctx -> UVars.AbstractContext.repr ctx

  (* Template inductives by translation.  A Rocq template inductive is
     quoted as a universe-polymorphic cumulative block over its template
     levels (the universe part of [template_context]; its sort qualities are
     fixed to [Type]), and each occurrence gets the instance Rocq's kernel
     computes from the sorts of the parameter arguments
     ([Typeops.make_param_univs], [Inductive.instantiate_template_universes]),
     with [template_defaults] for missing arguments.  Occurrences that Rocq
     lowers to [Prop]/[SProp] are rejected. *)

  let template_error msg =
    CErrors.user_err Pp.(str "Template inductive translation: " ++ msg)

  let template_nlevels templ = snd (UVars.AbstractContext.size templ.template_context)

  (* the sort of each parameter argument, as [Typeops.make_param_univs]
     (lazily: only the template parameter positions are forced) *)
  let template_param_univs env sigma what args =
    List.map (fun arg ~default:_ ->
      let argt = Retyping.get_type_of env sigma (EConstr.of_constr arg) in
      let argt = EConstr.Unsafe.to_constr (Reductionops.nf_evar sigma argt) in
      match snd (Reduction.dest_arity env argt) with
      | exception Reduction.NotArity ->
        template_error Pp.(str "a parameter argument of " ++ what () ++ str " is not a type")
      | Sorts.SProp ->
        template_error Pp.(str "a parameter argument of " ++ what () ++ str " is in SProp")
      | Sorts.Prop -> Inductive.TemplateProp
      | Sorts.Set -> Inductive.TemplateUniv Univ.Universe.type0
      | Sorts.Type u | Sorts.GSort (_, u) -> Inductive.TemplateUniv u
      | Sorts.VSort (q, u) -> Inductive.TemplateAboveProp (q, u)) args

  (* Collector for the universes of the instances computed while quoting
     the constructor arguments of a template block (variance decision). *)
  let template_instance_log : Univ.Level.Set.t ref option ref = ref None

  (* Specialised copies at [Prop].  An occurrence that Rocq lowers to
     [Prop] (the conclusion quality of the block is instantiated at [Prop],
     i.e. all the template parameters carrying it are propositions) is quoted
     as an occurrence of a copy of the whole block: the qualities are
     substituted ([Prop] for the lowered ones, [Type] for the others), the
     template levels still occurring are renumbered into the polymorphic
     context of the copy (monomorphic if none remains), the own occurrences
     point to the copy, and the copy is checked by the kernel
     ([IndTyping.typecheck_inductive]), which also computes its eliminations.
     The copy is named [<label>@Prop] (or [<label>@Prop_<code>] when only some
     qualities are lowered, [code] giving P/T per quality); ['@'] cannot occur
     in a Rocq identifier, so no user name clashes. *)

  (* copy (canonical name, as a string) -> number of levels of the copy *)
  let template_copies : (string, int) Hashtbl.t = Hashtbl.create 17
  (* (original, quality code) -> copy, its body and the retained levels *)
  let template_copy_table :
    (string, MutInd.t * Declarations.mutual_inductive_body * int array) Hashtbl.t = Hashtbl.create 17

  let template_copy_suffix = "@Prop"

  let is_template_copy mind = Hashtbl.mem template_copies (MutInd.to_string mind)

  let template_copy env mind mib templ qsubst =
    let nq, nl = UVars.AbstractContext.size templ.template_context in
    let quals = Array.init nq (fun j ->
      match Int.Map.find_opt j qsubst with
      | Some q when Sorts.Quality.equal q Sorts.Quality.qprop -> Sorts.Quality.qprop
      | _ -> Sorts.Quality.qtype) in
    let code = String.concat "" (Array.to_list (Array.map (fun q ->
      if Sorts.Quality.equal q Sorts.Quality.qprop then "P" else "T") quals)) in
    let key = MutInd.to_string mind ^ "|" ^ code in
    match Hashtbl.find_opt template_copy_table key with
    | Some c -> c
    | None ->
      let suffix =
        if Array.for_all (Sorts.Quality.equal Sorts.Quality.qprop) quals then template_copy_suffix
        else template_copy_suffix ^ "_" ^ code in
      let suffixed id = Id.of_string_soft (Id.to_string id ^ suffix) in
      let canon = MutInd.canonical mind in
      let mind' = MutInd.make1 (KerName.make (KerName.modpath canon) (suffixed (KerName.label canon))) in
      (* the levels still occurring once the qualities are substituted *)
      let qinst = UVars.Instance.of_array (quals, Array.init nl Univ.Level.var) in
      let occurring =
        let acc = ref Univ.Level.Set.empty in
        let add c = acc := Vars.universes_of_constr ~init:!acc (Vars.subst_instance_constr qinst c) in
        let addctx = List.iter (Context.Rel.Declaration.iter_constr add) in
        addctx mib.mind_params_ctxt;
        Array.iter (fun oib ->
          addctx oib.mind_arity_ctxt; add (Constr.mkSort oib.mind_sort);
          Array.iter add oib.mind_user_lc) mib.mind_packets;
        !acc in
      let retained = Array.of_list (List.filter (fun i ->
        Univ.Level.Set.mem (Univ.Level.var i) occurring) (List.init nl Fun.id)) in
      let nr = Array.length retained in
      let rank = Array.make nl (-1) in
      let () = Array.iteri (fun k i -> rank.(i) <- k) retained in
      let inst = UVars.Instance.of_array (quals, Array.init nl (fun i ->
        if rank.(i) >= 0 then Univ.Level.var rank.(i) else Univ.Level.set)) in
      let rec rename c = match Constr.kind c with
        | Constr.Ind ((m, i), u) when MutInd.CanOrd.equal m mind -> Constr.mkIndU ((mind', i), u)
        | Constr.Construct (((m, i), j), u) when MutInd.CanOrd.equal m mind ->
          Constr.mkConstructU (((mind', i), j), u)
        | _ -> Constr.map rename c in
      let tr c = rename (Vars.subst_instance_constr inst c) in
      let trctx = Context.Rel.map tr in
      let universes =
        if nr = 0 then Monomorphic
        else
          let names = UVars.AbstractContext.names templ.template_context in
          let lmap = Array.fold_left (fun m i ->
            Univ.Level.Map.add (Univ.Level.var i) (Univ.Level.var rank.(i)) m) Univ.Level.Map.empty retained in
          let keep l = match Univ.Level.var_index l with None -> true | Some i -> rank.(i) >= 0 in
          let cstrs = Univ.UnivConstraints.filter (fun (l, _, r) -> keep l && keep r)
              (PConstraints.univs (UVars.AbstractContext.constraints templ.template_context)) in
          let cstrs = UVars.subst_univs_constraints lmap cstrs in
          Polymorphic (UVars.AbstractContext.make
            { UVars.quals = [||]; univs = Array.map (fun i -> names.UVars.univs.(i)) retained }
            (PConstraints.of_univs cstrs)) in
      let packets = Array.map (fun oib ->
        { oib with
          mind_typename = suffixed oib.mind_typename;
          mind_arity_ctxt = trctx oib.mind_arity_ctxt;
          mind_sort = UVars.subst_instance_sort inst oib.mind_sort;
          mind_user_arity = tr oib.mind_user_arity;
          mind_user_lc = Array.map tr oib.mind_user_lc;
          mind_nf_lc = Array.map (fun (ctx, ty) -> (trctx ctx, tr ty)) oib.mind_nf_lc;
          mind_relevance = UVars.subst_instance_relevance inst oib.mind_relevance;
          mind_record = (match oib.mind_record with
            | PrimRecord r -> PrimRecord { r with
                relevances = Array.map (UVars.subst_instance_relevance inst) r.relevances;
                tys = Array.map tr r.tys }
            | r -> r) }) mib.mind_packets in
      (* the kernel checks the copy and computes its eliminations *)
      let ntyps = Array.length packets in
      let nparamdecls = List.length mib.mind_params_ctxt in
      let entry_of oib =
        let arity = Term.it_mkProd_or_LetIn (Constr.mkSort oib.mind_sort)
            (fst (CList.chop (List.length oib.mind_arity_ctxt - nparamdecls) oib.mind_arity_ctxt)) in
        let lc = Array.to_list (Array.map (fun (ctx, ty) ->
          let ty = Inductive.abstract_constructor_type_relatively_to_inductive_types_context ntyps mind'
              (Term.it_mkProd_or_LetIn ty ctx) in
          let ctx, concl = Term.decompose_prod_decls ty in
          Term.it_mkProd_or_LetIn concl (fst (CList.chop (List.length ctx - nparamdecls) ctx)))
          oib.mind_nf_lc) in
        { Entries.mind_entry_typename = oib.mind_typename; mind_entry_arity = arity;
          mind_entry_consnames = Array.to_list oib.mind_consnames; mind_entry_lc = lc } in
      let entry = {
        Entries.mind_entry_record = (match packets with
          | [| { mind_record = PrimRecord { id; _ }; _ } |] -> Some (Some [| id |])
          | [| { mind_record = FakeRecord; _ } |] -> Some None
          | _ -> None);
        mind_entry_finite = mib.mind_finite;
        mind_entry_params = trctx mib.mind_params_ctxt;
        mind_entry_inds = Array.to_list (Array.map entry_of packets);
        mind_entry_universes = (match universes with
          | Monomorphic -> Entries.Monomorphic_ind_entry
          | Polymorphic ctx -> Entries.Polymorphic_ind_entry ctx);
        mind_entry_variance = None;
        mind_entry_private = mib.mind_private } in
      let _, _, _, _, _, _, _, data =
        (* the copy is a closed block: check it outside the local context the
           occurrence was met in *)
        let env = Environ.pop_rel_context (Environ.nb_rel env) env in
        try IndTyping.typecheck_inductive env ~sec_univs:None entry
        with e when CErrors.noncritical e ->
          template_error Pp.(str "the kernel rejects the copy of " ++ MutInd.print mind ++
                             str " at Prop: " ++ CErrors.print e) in
      let packets = Array.mapi (fun k oib ->
        let _, _, squashed, _ = data.(k) in
        (* Rocq eliminates a lowered occurrence as the original block *)
        let () = match mib.mind_packets.(k).mind_squashed, squashed with
          | None, Some _ ->
            template_error Pp.(str "the copy of " ++ MutInd.print mind ++
              str " at Prop has fewer eliminations than Rocq allows on its lowered occurrences")
          | _ -> () in
        { oib with mind_squashed = squashed }) packets in
      let mib' = { mib with
        mind_packets = packets;
        mind_params_ctxt = trctx mib.mind_params_ctxt;
        mind_universes = universes;
        mind_template = None;
        mind_variance = None } in
      let c = (mind', mib', retained) in
      Hashtbl.add template_copy_table key c;
      Hashtbl.replace template_copies (MutInd.to_string mind') nr;
      c

  (* The target of an occurrence of the template inductive [mind] applied
     to [args] (all its arguments; only the parameters are read): the block
     itself or its copy at [Prop], with the universe instance. *)
  let template_occurrence env sigma mind mib what args =
    match mib.Declarations.mind_template with
    | None -> None
    | Some templ ->
      let _, _, subst =
        Inductive.instantiate_template_universes mib (template_param_univs env sigma what args) in
      let inst = Array.init (template_nlevels templ) (fun i ->
        match Int.Map.find_opt i (snd subst) with
        | Some u -> u
        | None -> UVars.subst_instance_universe templ.template_defaults
                    (Univ.Universe.make (Univ.Level.var i))) in
      (* a block whose conclusion is [Prop] itself (e.g. [eq]) is not
         lowered: its translation concludes in [Prop] too *)
      let target = match templ.template_concl, Inductive.Template.template_subst_sort subst templ.template_concl with
        | (Sorts.Prop | Sorts.SProp), _ -> (mind, mib, inst)
        | _, Sorts.SProp ->
          template_error Pp.(str "the occurrence " ++ what () ++
            str " has its sort lowered to SProp, which this translation does not handle")
        | _, Sorts.Prop ->
          let mind', mib', retained = template_copy env mind mib templ (fst subst) in
          (mind', mib', Array.map (fun i -> inst.(i)) retained)
        | _ -> (mind, mib, inst) in
      let (_, _, inst) = target in
      let () = match !template_instance_log with
        | None -> ()
        | Some r -> Array.iter (fun u -> r := Univ.Level.Set.union (Univ.Universe.levels u) !r) inst in
      Some target

  (* The universe context of the translated block: the template levels
     with their universe constraints, without sort qualities. *)
  let template_universes_decl templ =
    let names = UVars.AbstractContext.names templ.template_context in
    let cstrs = UVars.AbstractContext.constraints templ.template_context in
    let ctx = UVars.AbstractContext.make { UVars.quals = [||]; univs = names.UVars.univs }
        (PConstraints.of_univs (PConstraints.univs cstrs)) in
    Q.mkPolymorphic_ctx (Q.quote_abstract_univ_context ctx)

  (* Template level [i] is [Irrelevant] unless it occurs in [used] (the
     levels of the constructor arguments and indices and of the projection
     types, including the instances computed for nested template
     occurrences), where the irrelevant variance condition forbids it; it is
     then [Invariant]. *)
  let template_variance templ used =
    List.init (template_nlevels templ) (fun i ->
      if Univ.Level.Set.mem (Univ.Level.var i) used then UVars.Variance.Invariant
      else UVars.Variance.Irrelevant)

  let quote_universes_entry = function
    (* this tree's [Monomorphic_entry] carries no context set: monomorphic
       universes are the global ones *)
    | Monomorphic_entry -> Q.mkMonomorphic_entry ()
    | Polymorphic_entry ctx ->
      Q.mkPolymorphic_entry (Q.quote_univ_context (UVars.AbstractContext.repr ctx))

  let quote_universes_decl decl _templ =
    match decl with
    | Monomorphic -> Q.mkMonomorphic_ctx ()
    | Polymorphic ctx -> Q.mkPolymorphic_ctx (Q.quote_abstract_univ_context ctx)

  let quote_ugraph ?kept (g : UGraph.t) =
    let uctx = ugraph_contextset ?kept g in
    time (Pp.str"Quoting universe context")
    (fun uctx -> Q.quote_contextset uctx) uctx

  let quote_inductive' (ind, i) : Q.quoted_inductive =
    Q.quote_inductive (Q.quote_kn (Names.MutInd.canonical ind), Q.quote_int i)

  let quote_rel_decl quote_term acc env sigma = function
      | Context.Rel.Declaration.LocalAssum (na, t) ->
        let t', acc = quote_term acc env sigma t in
        (Q.quote_context_decl (Q.quote_aname na) None t', acc)
      | Context.Rel.Declaration.LocalDef (na, b, t) ->
        let b', acc = quote_term acc env sigma b in
        let t', acc = quote_term acc env sigma t in
        (Q.quote_context_decl (Q.quote_aname na) (Some b') t', acc)

  let quote_rel_context quote_term acc env sigma ctx =
      let decls, env, acc =
        List.fold_right (fun decl (ds, env, acc) ->
            let x, acc = quote_rel_decl quote_term acc env sigma decl in
            (x :: ds, push_rel decl env, acc))
          ctx ([],env,acc) in
      Q.quote_context decls, acc

  let quote_binder b =
    Q.quote_aname b

  let quote_name_annots nas =
    Array.map quote_binder nas

  let quote_terms quote_term acc env sigma ts =
    let acc, ts =
      CArray.fold_left_map (fun acc t -> let (x, acc) = quote_term acc env sigma t in acc, x) acc ts
    in ts, acc

  let cofixpoint_arities ts =
    let cofix_arity t =
      let ctx, _concl = Term.decompose_prod_decls t in
      Context.Rel.nhyps ctx
    in Array.map cofix_arity ts

  (* MetaLean forbids matching on a type it gives eta: one constructor, no
     indices, and a projection for each field, which includes a structure
     with no fields. Such a match is quoted in the form of Rocq's
     compatibility layer ([Inductiveops.make_project]): the branch, with
     each field replaced by the projection of the scrutinee and each let by
     its body. Rocq itself only has primitive records with at least one
     field, so the importer keeps the match for structures without fields,
     which Rocq's kernel needs. *)
  let eta_record_projections env ci =
    let (_, mip) = Inductive.lookup_mind_specif env ci.Constr.ci_ind in
    if Array.length mip.Declarations.mind_consnames <> 1 || mip.Declarations.mind_nrealargs <> 0 then None
    else
      let fields = mip.Declarations.mind_consnrealargs.(0) in
      match Environ.get_projections env ci.Constr.ci_ind with
      | Some ps when Array.length ps = fields -> Some ps
      | None when fields = 0 -> Some [||]
      | _ -> None

  let case_as_projections u ps discr brctx bbody =
    let rec go k subst = function
      | [] -> Vars.substl subst bbody
      | Context.Rel.Declaration.LocalAssum _ :: rest ->
        let (p, r) = ps.(k) in
        let r = UVars.subst_instance_relevance u r in
        go (k + 1) (Constr.mkProj (Names.Projection.make p false, r, discr) :: subst) rest
      | Context.Rel.Declaration.LocalDef (_, b, _) :: rest ->
        go k (Vars.substl subst b :: subst) rest
    in
    go 0 [] (List.rev brctx)

  (* Imported Lean terms are DAGs: the export shares subterms, and so do the
     constrs the importer builds. Quoting them as trees is exponential in the
     nesting depth, so each physically shared subterm is quoted once and its
     quotation shared. A quotation depends on the declaration's universe names
     (polymorphic levels are decoded through them), so the table is scoped to
     one declaration. Open terms also depend on the local context: recursive
     annotation exposure, case indices and projection instances read it.
     Closed terms still share across contexts. Free de Bruijn depths are
     computed once per physical node, so this test also preserves DAG sharing. *)
  module Shared = Hashtbl.Make (struct
    type t = Constr.t
    let equal = (==)
    let hash c = Hashtbl.hash_param 40 200 c
  end)
  module ContextShared = Hashtbl.Make (struct
    type t = Constr.t * Constr.rel_context
    let equal (t, ctx) (t', ctx') = t == t' && ctx == ctx'
    let hash (t, _) = Hashtbl.hash_param 40 200 t
  end)
  let shared = ref (ContextShared.create 1024)
  let free_depths = ref (Shared.create 1024)
  let rec free_depth t =
    match Shared.find_opt !free_depths t with
    | Some depth -> depth
    | None ->
        let depth = match Constr.kind t with
          | Constr.Rel n -> n
          | _ -> Constr.fold_constr_with_binders succ
              (fun binders depth child -> max depth (free_depth child - binders))
              0 0 t in
        Shared.add !free_depths t depth;
        depth
  let with_fresh_sharing f =
    let saved, saved_depths = !shared, !free_depths in
    shared := ContextShared.create 1024;
    free_depths := Shared.create 1024;
    Fun.protect ~finally:(fun () -> shared := saved; free_depths := saved_depths) f
  let with_names names f =
    Q.with_universe_names names (fun () -> with_fresh_sharing f)
  let worth_sharing c =
    match Constr.kind c with
    | Constr.Rel _ | Constr.Var _ | Constr.Sort _ | Constr.Const _
    | Constr.Ind _ | Constr.Construct _ | Constr.Int _ | Constr.Float _
    | Constr.String _ -> false
    | _ -> true

  (* [Vars.universes_of_constr] walks a term as a tree. On a shared DAG,
     visit each physical node once: the levels of a node are those of the
     node with its children replaced by [Prop], plus its children's. *)
  let universes_of_dag c =
    let seen = Shared.create 1024 in
    let rec aux acc c =
      if Shared.mem seen c then acc else begin
        Shared.add seen c ();
        let shallow = Constr.map (fun _ -> Constr.mkProp) c in
        let acc = Vars.universes_of_constr ~init:acc shallow in
        Constr.fold aux acc c
      end in
    aux Univ.Level.Set.empty c

  let quote_term_remember
      ?(remember_universes = fun _ -> ())
      ?(rewrite_eliminators = true)
      ?(expose_inductive_annotations = false)
      (add_constant : KerName.t -> UVars.Instance.t -> 'a -> KerName.t * 'a)
      (add_inductive : Names.inductive -> UVars.Instance.t -> Declarations.mutual_inductive_body -> 'a -> Names.inductive * 'a) =
    let rec quote_term (acc : 'a) env sigma trm =
      if not (worth_sharing trm) then quote_term_node acc env sigma trm else
      let ctx = if free_depth trm = 0 then [] else Environ.rel_context (snd env) in
      let key = (trm, ctx) in
      match ContextShared.find_opt !shared key with
      | Some q -> (q, acc)
      | None ->
        let (q, acc) = quote_term_node acc env sigma trm in
        ContextShared.add !shared key q; (q, acc)
    and quote_term_node (acc : 'a) env sigma trm =
      let aux acc env trm =
      match (if rewrite_eliminators then normalize_eliminator (snd env) sigma trm else None) with
      | Some reduced ->
          remember_universes (universes_of_dag reduced);
          quote_term acc env sigma reduced
      | None -> match Constr.kind trm with
      | Constr.Rel i -> (Q.mkRel (Q.quote_int (i - 1)), acc)
      | Constr.Var v -> (Q.mkVar (Q.quote_ident v), acc)
      | Constr.Evar (n,args) ->
        let args = Evd.expand_existential0 sigma (n, args) in
	      let (args',acc) = quote_terms quote_term acc env sigma (Array.of_list args) in
         (Q.mkEvar (Q.quote_int (Evar.repr n)) args', acc)
      | Constr.Sort s -> (Q.mkSort (Q.quote_sort s), acc)
      | Constr.Cast (c,k,t) ->
              let (c',acc) = quote_term acc env sigma c in
              let (t',acc) = quote_term acc env sigma t in
        let k' = Q.quote_cast_kind k in
        (Q.mkCast c' k' t', acc)

      | Constr.Prod (n,t,b) ->
              let (t',acc) = quote_term acc env sigma t in
        let env = push_rel (toDecl (n, None, t)) env in
        let (b',acc) = quote_term acc env sigma b in
        (Q.mkProd (Q.quote_aname n) t' b', acc)

      | Constr.Lambda (n,t,b) ->
	      let (t',acc) = quote_term acc env sigma t in
              let (b',acc) = quote_term acc (push_rel (toDecl (n, None, t)) env) sigma b in
        (Q.mkLambda (Q.quote_aname n) t' b', acc)

      | Constr.LetIn (n,e,t,b) ->
	      let (e',acc) = quote_term acc env sigma e in
	      let (t',acc) = quote_term acc env sigma t in
	      let (b',acc) = quote_term acc (push_rel (toDecl (n, Some e, t)) env) sigma b in
      	(Q.mkLetIn (Q.quote_aname n) e' t' b', acc)

      | Constr.App (f,xs) ->
        let (f',acc) = quote_head acc env sigma f (Array.to_list xs) in
        let (xs',acc) = quote_terms quote_term acc env sigma xs in
        (Q.mkApp f' xs', acc)

      | Constr.Const (c,pu) ->
        let kn = Constant.canonical c in
        let kn, acc = add_constant kn pu acc in
        (Q.mkConst (Q.quote_kn kn) (Q.quote_univ_instance (Sort_specialization.erase pu)), acc)

      | Constr.Construct _ | Constr.Ind _ -> quote_head acc env sigma trm []

      | Constr.Case (ci,u,pars, _, _, discr, brs)
        when eta_record_projections (snd env) ci <> None ->
        let ps = Option.get (eta_record_projections (snd env) ci) in
        let (_, brctx, bbody) = (CaseCompat.case_branches_contexts (snd env) ci u pars brs).(0) in
        let mind = ci.Constr.ci_ind in
        let mib = Environ.lookup_mind (fst mind) (snd env) in
        let (t, acc) = quote_term acc env sigma (case_as_projections u ps discr brctx bbody) in
        let _, acc = add_inductive mind u mib acc in (t, acc)

      | Constr.Case (ci,u,pars, ((predctx, pred), relevance), iv, discr, brs) ->
        let mib = Environ.lookup_mind (fst ci.Constr.ci_ind) (snd env) in
        let what () = Printer.pr_constr_env (snd env) sigma trm in
        let target = template_occurrence (snd env) sigma (fst ci.Constr.ci_ind) mib what (Array.to_list pars) in
        (* a lowered occurrence is a case on the copy at [Prop] *)
        let ind, acc = match target with
          | None -> add_inductive ci.Constr.ci_ind u mib acc
          | Some (mind', mib', _) ->
            let _, acc = add_inductive ci.Constr.ci_ind u mib acc in
            add_inductive (mind', snd ci.Constr.ci_ind) UVars.Instance.empty mib' acc in
        let ind = quote_inductive' ind in
        let npar = Q.quote_int ci.Constr.ci_npar in
        let q_relevance = Q.quote_relevance relevance in
        let acc, q_pars = CArray.fold_left_map (fun acc par -> let (qt, acc) = quote_term acc env sigma par in acc, qt) acc pars in
        let qu = match target with
          | Some (_, _, inst) -> Q.quote_univ_instance_universes inst
          | None -> Q.quote_univ_instance (Sort_specialization.erase u) in
        let pctx = CaseCompat.case_predicate_context (snd env) ci u pars predctx in
        let qpctx = quote_name_annots predctx in
        let (qpred,acc) = quote_term acc (push_rel_context pctx env) sigma pred in
        let (qinv,acc) =
          let indices = match iv with
            | Constr.NoInvert -> case_indices (snd env) ci discr
            | Constr.CaseInvert { indices } -> indices in
          let acc, qindices = CArray.fold_left_map (fun acc i -> let (qt, acc) = quote_term acc env sigma i in acc, qt) acc indices in
          (Some qindices, acc) in
        let (qdiscr,acc) = quote_term acc env sigma discr in
        let cbrs = CaseCompat.case_branches_contexts (snd env) ci u pars brs in
        let (branches,acc) =
          CArray.fold_left2 (fun (bodies,acc) (brnas, brctx, bbody) narg ->
            let (qbody,acc) = quote_term acc (push_rel_context brctx env) sigma bbody in
            let qctx = quote_name_annots brnas in
              ((qctx, qbody) :: bodies, acc))
          ([],acc) cbrs ci.Constr.ci_cstr_nargs in
        (Q.mkCase (ind, npar, q_relevance) (qu, q_pars, qpctx, qpred, qinv) qdiscr (List.rev branches), acc)

      | Constr.Fix fp -> quote_fixpoint acc env sigma fp
      | Constr.CoFix fp -> quote_cofixpoint acc env sigma fp
      | Constr.Proj (p,_,c) ->
         let original = Projection.inductive p in
         let mib = Environ.lookup_mind (fst original) (snd env) in
         let nq, _ = UVars.AbstractContext.size (Declareops.universes_context mib.mind_universes) in
         let cty = lazy (Reduction.whd_all (snd env) (getType (snd env) c)) in
         let u = if nq = 0 then UVars.Instance.empty else
           match Constr.kind (fst (Constr.decompose_app (Lazy.force cty))) with
           | Constr.Ind (_, u) -> u
           | _ -> CErrors.user_err Pp.(str "Cannot expose sort-polymorphic projection instance.") in
         (* a projection out of a lowered occurrence projects out of the copy *)
         let target = match mib.Declarations.mind_template with
           | None -> None
           | Some _ ->
             let _, args = Constr.decompose_app_list (Lazy.force cty) in
             let what () = Printer.pr_constr_env (snd env) sigma trm in
             template_occurrence (snd env) sigma (fst original) mib what args in
         let ind, acc = match target with
           | None -> add_inductive original u mib acc
           | Some (mind', mib', _) ->
             let _, acc = add_inductive original u mib acc in
             add_inductive (mind', snd original) UVars.Instance.empty mib' acc in
         let ind = quote_inductive' ind in
         let pars = Q.quote_int (Projection.npars p) in
         let arg  = Q.quote_int (Projection.arg p)   in
         let p' = Q.quote_proj ind pars arg in
         let t', acc = quote_term acc env sigma c in
         (Q.mkProj p' t', acc)
      | Constr.Int i -> (Q.mkInt (Q.quote_int63 i), acc)
      | Constr.Float f -> (Q.mkFloat (Q.quote_float64 f), acc)
      | Constr.String s -> (Q.mkString (Q.quote_pstring s), acc)
      | Constr.Meta _ -> failwith "Meta not supported by TemplateRocq"
      | Constr.Array (u, ar, def, ty) ->
        let u = match UVars.Instance.to_array u with (_, [| u |]) -> u | _ -> assert false in
        let def', acc = quote_term acc env sigma def in
        let ty', acc = quote_term acc env sigma ty in
        let acc, arr' = CArray.fold_left_map (fun acc t -> let t', acc = quote_term acc env sigma t in acc, t') acc ar in
        Q.mkArray (Q.universe_of_level (Q.quote_univ_level u)) arr' ~default:def' ~ty:ty', acc
      in
      aux acc env trm
    (* an inductive or constructor head applied to [args]: a template
       inductive gets the instance computed from its parameter arguments *)
    and quote_head ?template_context acc env sigma f args =
      (* the target block (the original, or its copy at [Prop] after the
         original), its instance and the accumulator *)
      let template_inst mind pu =
        let mib = Environ.lookup_mind (fst mind) (snd env) in
        let what () = Printer.pr_constr_env (snd env) sigma (Constr.mkApp (f, Array.of_list args)) in
        let instance_env, instance_args =
          Stdlib.Option.value ~default:(snd env, args) template_context in
        match template_occurrence instance_env sigma (fst mind) mib what instance_args with
        | None ->
          let mind, acc = add_inductive mind pu mib acc in
          mind, Q.quote_univ_instance (Sort_specialization.erase pu), acc
        | Some (mind', mib', inst) ->
          let _, acc = add_inductive mind pu mib acc in
          let ind', acc = add_inductive (mind', snd mind) UVars.Instance.empty mib' acc in
          ind', Q.quote_univ_instance_universes inst, acc in
      match Constr.kind f with
      | Constr.Construct ((mind,c),pu) ->
        let mind, qu, acc = template_inst mind pu in
        (Q.mkConstruct (quote_inductive' mind, Q.quote_int (c - 1)) qu, acc)
      | Constr.Ind (mind,pu) ->
        let mind, qu, acc = template_inst mind pu in
        (Q.mkInd (quote_inductive' mind) qu, acc)
      | _ -> quote_term acc env sigma f
    (* In a transparent constant body, a saturated template constructor can
       be checked against a result that is a direct alias for its inductive.
       Infer the instance in the alias's own parameter context, just as for the
       alias declaration. The lambda annotations and constructor arguments
       continue to come from the original body. *)
    and quote_body acc env sigma body expected =
      match Constr.kind body with
      | Constr.Lambda (na, ty, inner) ->
        begin match Constr.kind expected with
        | Constr.Prod (_, expected_ty, expected_inner) when Constr.equal ty expected_ty ->
          let ty', acc = quote_term acc env sigma ty in
          let inner_env = push_rel (toDecl (na, None, ty)) env in
          let inner', acc = quote_body acc inner_env sigma inner expected_inner in
          Q.mkLambda (Q.quote_aname na) ty' inner', acc
        | _ -> quote_term acc env sigma body
        end
      | Constr.App (head, args) ->
        let expected_head, expected_args = Constr.decompose_app expected in
        begin match Constr.kind head, Constr.kind expected_head with
        | Constr.Construct ((ind, ctor), _), Constr.Const (alias, u)
            when UVars.Instance.is_empty u ->
          let mib = Environ.lookup_mind (fst ind) (snd env) in
          let oib = mib.mind_packets.(snd ind) in
          let nparams = mib.mind_nparams in
          let cd = Environ.lookup_constant alias (snd env) in
          begin match mib.mind_template, cd.const_universes, cd.const_body with
          | Some _, Monomorphic, Def target
              when Array.length expected_args = nparams &&
                   Array.length args = nparams + oib.mind_consnrealargs.(ctor - 1)
                   && CArray.for_all2 Constr.equal (Array.sub args 0 nparams) expected_args ->
            begin match Constr.kind target with
            | Constr.Ind (expected_ind, _) when Names.Ind.CanOrd.equal ind expected_ind ->
              let binders, _ = Term.decompose_prod_decls cd.const_type in
              if List.length binders <> nparams ||
                 not (List.for_all Context.Rel.Declaration.is_local_assum binders)
              then quote_term acc env sigma body
              else
                let alias_env = Environ.push_rel_context binders (snd env) in
                let alias_args = List.init nparams (fun i -> Constr.mkRel (nparams - i)) in
                let head', acc = quote_head ~template_context:(alias_env, alias_args)
                  acc env sigma head (Array.to_list args) in
                let args', acc = quote_terms quote_term acc env sigma args in
                Q.mkApp head' args', acc
            | _ -> quote_term acc env sigma body
            end
          | _ -> quote_term acc env sigma body
          end
        | _ -> quote_term acc env sigma body
        end
      | _ -> quote_term acc env sigma body
    and quote_recdecl (acc : 'a) env sigma b (ns,ts,ds) exposed_types =
      let ctxt =
        CArray.map2_i (fun i na t -> (Context.Rel.Declaration.LocalAssum (na, Vars.lift i t))) ns ts in
      let envfix = push_rel_context (CArray.rev_to_list ctxt) env in
      let ns' = Array.map quote_binder ns in
      let b' = Q.quote_int b in
      (* Retain dependencies and universe levels from the original annotation,
         even when exposure removes its only reference to an alias. Keep the
         original recursive context for kernel retyping during body quotation. *)
      let original_types, acc = quote_terms quote_term acc env sigma ts in
      let ts', acc =
        if CArray.for_all2 (==) ts exposed_types then original_types, acc
        else quote_terms quote_term acc env sigma exposed_types in
      let ds', acc = quote_terms quote_term acc envfix sigma ds in
      ((b',(ns',ts',ds')), acc)
    and quote_fixpoint acc env sigma ((a,b),(_,ts,_ as decl)) =
      let a' = Array.map Q.quote_int a in
      let exposed = CArray.map2 (fun arg ty ->
        expose_recursive_type (snd env) (Some arg) ty) a ts in
      let (b',decl'),acc = quote_recdecl acc env sigma b decl exposed in
      (Q.mkFix ((a',b'),decl'), acc)
    and quote_cofixpoint acc env sigma (a,(_, ts, _ as decl)) =
      let exposed = Array.map (expose_recursive_type (snd env) None) ts in
      let arities = cofixpoint_arities exposed in
      let qarities = Array.map Q.quote_int arities in
      let (a',decl'),acc = quote_recdecl acc env sigma a decl exposed in
      (Q.mkCoFix ((qarities,a'),decl'), acc)
    and quote_minductive_type (acc : 'a) env sigma (t : MutInd.t) mib inst =
      with_names (universe_names mib.Declarations.mind_universes) (fun () ->
      (* a template block is quoted over its abstract template levels: its
         raw contexts, arities and sorts mention them as bound variables *)
      let templ = mib.Declarations.mind_template in
      let type_of_inductive oib = match templ with
        | None ->
          let inst = Sort_specialization.erase inst in
          let ty = Inductive.type_of_inductive ((mib,oib),inst) in
          if expose_inductive_annotations &&
             not (Constr.isSort (snd (Term.decompose_prod_decls ty))) then
            Vars.subst_instance_constr inst
              (Term.mkArity (oib.mind_arity_ctxt, inductive_sort oib))
          else ty
        | Some _ -> Term.mkArity (oib.mind_arity_ctxt, inductive_sort oib) in
      let used = ref Univ.Level.Set.empty in
      let record_levels c = used := Vars.universes_of_constr ~init:!used c in
      let copy = is_template_copy t in
      let logging f = match templ with
        | None when not copy -> f ()
        | _ ->
          let saved = !template_instance_log in
          template_instance_log := Some used;
          Fun.protect ~finally:(fun () -> template_instance_log := saved) f in
      let indtys =
        (CArray.map_to_list (fun oib ->
           let ty = type_of_inductive oib in
           (Context.Rel.Declaration.LocalAssum (Context.annotR (Names.Name oib.mind_typename), ty))) mib.mind_packets)
      in
      let envind = push_rel_context (List.rev indtys) env in
      let ref_name = Q.quote_kn (MutInd.canonical t) in
      let ntyps = Array.length mib.mind_packets in
      let (ls,acc) =
        List.fold_left (fun (ls,acc) oib ->
          let named_ctors =
            CList.combine3
              (Array.to_list oib.mind_consnames)
              (Array.to_list oib.mind_nf_lc)
              (Array.to_list oib.mind_consnrealargs)
          in
          let indty = type_of_inductive oib in
          let indices, pars =
            let ctx = oib.mind_arity_ctxt in
            CList.chop (List.length ctx - List.length mib.mind_params_ctxt) ctx
          in
          let indices, acc = quote_rel_context quote_term acc (push_rel_context pars env) sigma indices in
          let indty, acc = quote_term acc env sigma indty in
          let indsort = Q.quote_sort (inductive_sort oib) in
          let (reified_ctors,acc) =
            List.fold_left (fun (ls,acc) (nm,(ctx, ty),ar) ->
              let ty = Term.it_mkProd_or_LetIn ty ctx in
              let ty = Inductive.abstract_constructor_type_relatively_to_inductive_types_context ntyps t ty in
              let ctx, concl = Term.decompose_prod_decls ty in
              let argctx, parsctx =
                CList.chop (List.length ctx - List.length mib.mind_params_ctxt) ctx
              in
              let argctx, ty =
                match templ with
                | Some _ when expose_inductive_annotations ->
                  let fields = List.map
                    (Context.Rel.Declaration.map_type (expose_template_field (snd env))) argctx in
                  fields, Term.it_mkProd_or_LetIn concl (fields @ parsctx)
                | _ -> argctx, ty
              in
              let envcstr = push_rel_context parsctx envind in
              let () = List.iter (Context.Rel.Declaration.iter_constr record_levels) argctx in
              let qargctx, acc = logging (fun () -> quote_rel_context quote_term acc envcstr sigma argctx) in
              let qindices, acc =
                let hd, args = Constr.decompose_app concl in
                let pars, args = CArray.chop mib.mind_nparams args in
                let envconcl = push_rel_context argctx envcstr in
                let () = Array.iter record_levels args in
                logging (fun () -> quote_terms quote_term acc envconcl sigma args)
              in
              let (ty,acc) = quote_term acc envind sigma ty in
              ((Q.quote_ident nm, qargctx, Array.to_list qindices, ty, Q.quote_int ar) :: ls, acc))
              ([],acc) named_ctors
          in
          let projs, acc =
            match mib.Declarations.mind_packets with
            (* TODO handle mutual records *)
            | [| { mind_record = PrimRecord { id; projections ; relevances; tys ; has_eta = _ } } |] ->
                let ctxwolet = Vars.smash_rel_context mib.mind_params_ctxt in
                let indty = Constr.mkApp (Constr.mkIndU ((t,0),inst),
                                        Context.Rel.instance Constr.mkRel 0 ctxwolet) in
                let indbinder = Context.Rel.Declaration.LocalAssum (Context.annotR (Names.Name id),indty) in
                let envpars = push_rel_context (indbinder :: ctxwolet) env in
                let ps, acc = CArray.fold_right3 (fun proj ty rel (ls,acc) ->
                  let () = record_levels ty in
                  let (ty, acc) = logging (fun () -> quote_term acc envpars sigma ty) in
                  let na = Q.quote_ident (Names.Label.to_id proj) in
                  let rel = Q.quote_relevance rel in
                  ((na, rel, ty) :: ls, acc)) projections tys relevances ([],acc)
                in ps, acc
            | _ -> [], acc
          in
          (* TODO quote the real squash data instead of approximating with a quality or set *)
          let kelim = match oib.Declarations.mind_squashed with
            | None -> UnivGen.QualityOrSet.qtype
            | Some _ -> UnivGen.QualityOrSet.of_sort oib.mind_sort
          in
          let sf = Q.quote_sort_quality_or_set kelim in
            (Q.quote_ident oib.mind_typename, indices, indsort, indty, sf,
             (List.rev reified_ctors), projs, Q.quote_relevance oib.mind_relevance) :: ls, acc)
        ([],acc) (Array.to_list mib.mind_packets)
      in
      let nparams = Q.quote_int mib.Declarations.mind_nparams in
      let paramsctx, acc = quote_rel_context quote_term acc env sigma mib.Declarations.mind_params_ctxt in
      let uctx, var = match templ with
        | None when copy ->
          (* a copy at [Prop]: its levels are irrelevant unless used *)
          let n = Hashtbl.find template_copies (MutInd.to_string t) in
          quote_universes_decl mib.Declarations.mind_universes None,
          if n = 0 then None
          else Some (List.init n (fun i -> Q.quote_variance
            (if Univ.Level.Set.mem (Univ.Level.var i) !used then UVars.Variance.Invariant
             else UVars.Variance.Irrelevant)))
        | None ->
          quote_universes_decl mib.Declarations.mind_universes None,
          Option.map (CArray.map_to_list Q.quote_variance) mib.Declarations.mind_variance
        | Some templ ->
          template_universes_decl templ,
          Some (List.map Q.quote_variance (template_variance templ !used)) in
      let bodies = List.map Q.mk_one_inductive_body (List.rev ls) in
      let finite = Q.quote_mind_finiteness mib.Declarations.mind_finite in
      (* let templatePoly = Q.quote_bool mi.mind_template in *)
      let nparams_rec = Q.quote_int mib.Declarations.mind_nparams_rec in
      let mind = Q.mk_mutual_inductive_body finite nparams nparams_rec paramsctx bodies uctx var in
      (ref_name, Q.mk_inductive_decl mind, acc))
    in ((fun ?expected acc env sigma term ->
        match expected with
        | None -> quote_term acc (false, env) sigma term
        | Some ty -> quote_body acc (false, env) sigma term ty),
        (fun acc env sigma t mib inst ->
        (* a copy at [Prop] is not in the global environment *)
        let env = if Environ.mem_mind t env then env else Environ.add_mind t mib env in
        quote_minductive_type acc (false, env) sigma t mib inst))

  let require_plain_instance u =
    if Array.length (Sort_specialization.qualities u) <> 0 then
      CErrors.user_err Pp.(str "Sort-polymorphic references require recursive environment quotation.")

  let quote_term env sigma trm =
    let (fn,_) = quote_term_remember (fun k u () -> require_plain_instance u; k, ()) (fun i u _ () -> require_plain_instance u; i, ()) in
    with_fresh_sharing (fun () -> fst (fn () env sigma trm))

  let quote_mind_decl env sigma trm mib =
    let (_,fn) = quote_term_remember (fun k u () -> require_plain_instance u; k, ()) (fun i u _ () -> require_plain_instance u; i, ()) in
    let inst = UVars.make_abstract_instance (Declareops.universes_context mib.mind_universes) in
    require_plain_instance inst;
    let (_, indd, _) = fn () env sigma trm mib inst in indd

  type defType =
    Ind of Names.inductive * UVars.Instance.t * mutual_inductive_body
  | Const of KerName.t * UVars.Instance.t

  let universes_of_ctx ctx =
    Context.Rel.fold_inside (fun univs d -> Univ.Level.Set.union univs
      (Context.Rel.Declaration.fold_constr (fun c univs -> Univ.Level.Set.union univs (Vars.universes_of_constr c)) d univs))
      ~init:Univ.Level.Set.empty ctx

  (* The global levels of what [quote_minductive_type] emits: the
     parameters, arities (with their conclusion sort), sorts, constructor and
     projection types.  A template block is emitted over its abstract
     template levels (bound variables, dropped from the kept levels); its
     [template_defaults] are kept too, since an occurrence missing parameter
     arguments is quoted at those, and so are the global levels of its
     template constraints. *)
  let universes_of_mib mib =
    let inst = UVars.UContext.instance (get_abstract_inductive_universes mib.mind_universes) in
    let of_constr univs c = Vars.universes_of_constr ~init:univs c in
    let univs = universes_of_ctx mib.mind_params_ctxt in
    let univs = match mib.mind_template with
      | None -> univs
      | Some templ ->
        let _, defaults = UVars.Instance.to_array templ.template_defaults in
        let univs = Array.fold_left (fun univs l -> Univ.Level.Set.add l univs) univs defaults in
        let cstrs = PConstraints.univs (UVars.AbstractContext.constraints templ.template_context) in
        Univ.UnivConstraints.fold (fun (l, _, l') univs ->
          Univ.Level.Set.add l (Univ.Level.Set.add l' univs)) cstrs univs in
    Array.fold_left (fun univs oib ->
      let univs = Univ.Level.Set.union univs (universes_of_ctx oib.mind_arity_ctxt) in
      let univs = match mib.mind_template with
        | None -> of_constr univs (Inductive.type_of_inductive ((mib,oib),inst))
        | Some _ -> univs in
      let univs = of_constr univs (Constr.mkSort (inductive_sort oib)) in
      let univs = Array.fold_left (fun univs (ctx, ty) ->
        of_constr univs (Term.it_mkProd_or_LetIn ty ctx)) univs oib.mind_nf_lc in
      let univs = Array.fold_left of_constr univs oib.mind_user_lc in
      match oib.mind_record with
      | PrimRecord { tys; _ } -> Array.fold_left of_constr univs tys
      | NotRecord | FakeRecord -> univs)
      univs mib.mind_packets

  let rec term_dependency_height lookup t =
    match Constr.kind t with
    | Constr.Const (c, _) -> lookup (Names.Constant.canonical c)
    | _ -> Constr.fold (fun h child -> max h (term_dependency_height lookup child)) 0 t

  let definition_heights env =
  let cache = Hashtbl.create 127 in
    let rec height kn =
      match Hashtbl.find_opt cache kn with
      | Some h -> h
      | None ->
        Hashtbl.add cache kn 0;
        let decl = Environ.lookup_constant (Names.Constant.make kn kn) env in
        let h = match decl.const_body with
          | Def t -> 1 + term_dependency_height height t
          | _ -> 0 in
        Hashtbl.replace cache kn h; h in
    height

  let quote_term_rec ~bypass ~opaque_access ?(with_universes=true) ?(with_restriction=true)
      ?(original_definitions=false) ?opaque_proof env sigma trm =
    with_fresh_sharing (fun () ->
    let specialized_name = Sort_specialization.allocator env in
    let visited_terms = ref Names.KNset.empty in
    let visited_types = ref Mindset.empty in
    let universes = ref Univ.Level.Set.empty in
    let constants = ref [] in
    let dependency_height = definition_heights env in
    let remember_constraint_levels = function
      | Monomorphic -> ()
      | Polymorphic ctx ->
        let constraints = UVars.UContext.univ_constraints (UVars.AbstractContext.repr ctx) in
        universes := Univ.UnivConstraints.fold
          (fun (left, _, right) levels -> Univ.Level.Set.add left (Univ.Level.Set.add right levels))
          constraints !universes
    in
    let add quote_term quote_type trm acc =
      match trm with
      | Ind ((mi,idx), u, mib) ->
        let kn = specialized_name (MutInd.canonical mi) u in
        let t = MutInd.make kn kn in
        if Mindset.mem t !visited_types then ()
        else
          begin
            visited_types := Mindset.add t !visited_types;
            let subst, univs = Sort_specialization.universe_context mib.mind_universes u in
            remember_constraint_levels univs;
            let mib = if Array.length (Sort_specialization.qualities u) = 0 then mib else
                Sort_specialization.specialize_mind subst univs mib in
            let univs = universes_of_mib mib in
            let () = universes := Univ.Level.Set.union univs !universes in
            let (_,d,acc) =
              try quote_type acc env sigma mi mib subst
              with e ->
                Feedback.msg_debug (str"Exception raised while checking " ++ MutInd.print mi);
                raise e
            in
            constants := (Q.quote_kn (MutInd.canonical t),d) :: !constants
          end
      | Const (original, u) ->
        let kn = specialized_name original u in
        if Names.KNset.mem kn !visited_terms then ()
        else
          begin
            visited_terms := Names.KNset.add kn !visited_terms ;
            if Sys.getenv_opt "METALEAN_TRACE" <> None then
              Printf.eprintf "quote constant %s\n%!" (KerName.to_string kn);
            let c = Names.Constant.make original original in
            let cd = Environ.lookup_constant c env in
            let selected_proof = match opaque_proof with
              | Some proof -> KerName.equal proof (Constant.canonical c)
              | None -> false
            in
            let subst, univs = Sort_specialization.universe_context cd.const_universes u in
            remember_constraint_levels univs;
            let specialize = if Array.length (Sort_specialization.qualities u) = 0
              then (fun t -> t) else Vars.subst_instance_constr subst in
            with_names (universe_names cd.const_universes) (fun () ->
            let body = match (if original_definitions then None else induction_body env c) with
              | Some body -> Some body
              | None -> (match cd.const_body with
              | Undef _ -> None
              | Primitive t ->
                  warn_primitive_turned_into_axiom (CPrimitives.to_string t);
                  None
              | Symbol _ ->
                  warn_symbol_turned_into_axiom (Constant.debug_to_string c);
                  None
              | Def cs -> Some cs
              | OpaqueDef lc ->
                if bypass || selected_proof then
                  let c, univs = Global.force_proof opaque_access lc in
                  match univs with
                  | Opaqueproof.PrivateMonomorphic () -> Some c
                  | Opaqueproof.PrivatePolymorphic csts ->
                    let () =
                      if not (Univ.ContextSet.is_empty csts) then
                        if selected_proof then
                          CErrors.user_err (str "selected proof has private polymorphic universes")
                        else warn_ignoring_private_polymorphic_universes ()
                    in Some c
                else None)
            in
            let tm, acc =
              match body with
              | None -> None, acc
              | Some tm ->
                let tm = specialize tm in
                let univs = universes_of_dag tm in
                let () = universes := Univ.Level.Set.union univs !universes in
                let env = Global.env () in
                let sigma = Evd.from_env env in
                let expected = if original_definitions then Some (specialize cd.const_type) else None in
                try let (tm, acc) = quote_term ?expected acc env sigma tm in
                  (Some tm, acc)
                with e ->
                  Feedback.msg_debug (str"Exception raised while checking body of " ++ KerName.print kn);
                  raise e
            in
            let uctx = quote_universes_decl univs None in
            let ty, acc =
              let ty = specialize cd.const_type in
              let univs = Vars.universes_of_constr ty in
              let () = universes := Univ.Level.Set.union univs !universes in
              (try quote_term ?expected:None acc (Global.env ()) (Evd.from_env @@ Global.env ()) ty
                with e ->
                  Feedback.msg_debug (str"Exception raised while checking type of " ++ KerName.print kn);
                  raise e)
            in
            let rel = Q.quote_relevance (UVars.subst_instance_relevance subst cd.const_relevance) in
            let height = match body with None -> 0 | Some b -> 1 + term_dependency_height dependency_height b in
            let opaque = (match cd.const_body with OpaqueDef _ -> true | _ -> false) && Option.has_some tm in
            let cst_bdy = Q.mk_constant_body ty tm uctx rel (Q.quote_int height) opaque in
            let decl = Q.mk_constant_decl cst_bdy in
            constants := (Q.quote_kn kn, decl) :: !constants)
          end
    in
    let (quote_rem,quote_typ) =
      let a = ref (fun ?expected:_ _ _ _ _ -> assert false) in
      let b = ref (fun _ _ _ -> assert false) in
      let (x,y) =
	      quote_term_remember ~remember_universes:(fun levels ->
            universes := Univ.Level.Set.union levels !universes)
          ~rewrite_eliminators:(not original_definitions)
          ~expose_inductive_annotations:original_definitions
          (fun k u () -> add !a !b (Const (k,u)) (); specialized_name k u, ())
          (fun (mi,i) u mib () -> add !a !b (Ind ((mi,i), u, mib)) ();
            let kn = specialized_name (MutInd.canonical mi) u in (MutInd.make kn kn, i), ())
      in
      a := x ;
      b := y ;
      (x,y)
    in
    let (tm, _) = quote_rem () env sigma trm in
    let decls = List.fold_right (fun (kn, d) acc -> Q.add_global_decl kn d acc) !constants (Q.empty_global_declarations ()) in
    let univs =
      if with_universes then
        if with_restriction then
          let univs = Univ.Level.Set.union (Vars.universes_of_constr trm) !universes in
          let univs = Univ.Level.Set.filter (fun l -> Option.is_empty (Univ.Level.var_index l)) univs in
          quote_ugraph ~kept:univs (Environ.universes env)
        else quote_ugraph (Environ.universes env)
      else
        (debug Pp.(fun () -> str"Skipping universes: ");
         time (Pp.str"Quoting empty universe context")
           (fun uctx -> Q.quote_contextset uctx) Univ.ContextSet.empty)
    in
    let retro =
      let retro = Environ.retroknowledge env in
      let quote_retro = Option.map (fun c -> Q.quote_kn (Names.Constant.canonical c)) in
      let pre =
        { Q.retro_int63 = quote_retro retro.Retroknowledge.retro_int63 ;
          Q.retro_float64 = quote_retro retro.Retroknowledge.retro_float64 ;
          Q.retro_string = quote_retro retro.Retroknowledge.retro_string ;
          Q.retro_array = quote_retro retro.Retroknowledge.retro_array }
      in Q.quote_retroknowledge pre
    in
    let env = Q.mk_global_env univs decls retro in
    Q.mk_program env tm)

  let quote_rel_context env sigma ctx =
    fst (quote_rel_context (fun acc env sigma t -> (quote_term (snd env) sigma t, acc)) () ((), env) sigma ctx)

  let quote_one_ind envA envC (mi:Entries.one_inductive_entry) =
    let iname = Q.quote_ident mi.mind_entry_typename  in
    let arity = quote_term envA (Evd.from_env envA) mi.mind_entry_arity in
    let consnames = List.map Q.quote_ident (mi.mind_entry_consnames) in
    let constypes = List.map (quote_term envC (Evd.from_env envC)) (mi.mind_entry_lc) in
    (iname, arity, consnames, constypes)

  let quote_mind_params env (params: Constr.rel_context) =
    let qparams = quote_rel_context env (Evd.from_env env) params in
    (Environ.push_rel_context params env, qparams)

  let mind_params_as_types ((env,t):Environ.env*Constr.t) (params:Constr.rel_context) :
        Environ.env*Constr.t =
    (env, Term.it_mkProd_or_LetIn t params)

(*
  let empty_segment = Cooking.empty_cooking_info
  let quote_mut_ind env (mi:Declarations.mutual_inductive_body) =
   let t= Discharge.process_inductive empty_segment (Names.Cmap.empty,Names.Mindmap.empty) mi in
    let mf = Q.quote_mind_finiteness t.mind_entry_finite in
    let mp = (snd (quote_mind_params env (t.mind_entry_params))) in
    (* before quoting the types of constructors, we need to enrich the environment with the inductives *)
    let one_arities =
      List.map
        (fun x -> (x.mind_entry_typename,
                   snd (mind_params_as_types (env,x.mind_entry_arity) (t.mind_entry_params))))
        t.mind_entry_inds in
    (* env for quoting constructors of inductives. First push inductices, then params *)
    let envC = List.fold_left (fun env p -> Environ.push_rel (toDecl (Context.annotR (Names.Name (fst p)), None, snd p)) env) env (one_arities) in
    let envC = Environ.push_rel_context t.mind_entry_params envC in
    (* env for quoting arities of inductives -- just push the params *)
    let envA = Environ.push_rel_context t.mind_entry_params env in
    let is = List.map (quote_one_ind envA envC) t.mind_entry_inds in
    let uctx = quote_universes_entry t.mind_entry_universes in
    let variance = Option.map (CArray.map_to_list Q.quote_variance) t.mind_entry_variance in
    Q.quote_mutual_inductive_entry (mf, mp, is, uctx, variance) *)

  let quote_constant_body_aux bypass opaque_access env evm (cd : constant_body) =
    let ty = quote_term env evm cd.const_type in
    let body =
      match cd.const_body with
      | Undef _ -> None
      | Def cs -> Some (quote_term env evm cs)
      | OpaqueDef cs ->
        if bypass
        then Some (quote_term env evm (fst (Global.force_proof opaque_access cs)))
        else None
      | Primitive _ -> failwith "Primitive types not supported by TemplateRocq"
      | Symbol _ -> failwith "Symbols are not supported by TemplateRocq"
    in
    (ty, body)

  let quote_constant_body bypass opaque_access env evm cd =
    let ty, body = quote_constant_body_aux bypass opaque_access env evm cd in
    let height = match cd.const_body with
      | Def t -> 1 + term_dependency_height (definition_heights env) t
      | _ -> 0 in
    Q.mk_constant_body ty body (quote_universes_decl cd.const_universes None)
      (Q.quote_relevance cd.const_relevance) (Q.quote_int height)
      ((match cd.const_body with OpaqueDef _ -> true | _ -> false) && Option.has_some body)

  let quote_constant_entry bypass opaque_access env evm cd =
    let (ty, body) = quote_constant_body_aux bypass opaque_access env evm cd in
    let uctx = match cd.const_universes with
      | Polymorphic auctx -> Polymorphic_entry auctx
      | Monomorphic -> Monomorphic_entry
    in
    let univs = quote_universes_entry uctx in
    match body with
    | None -> Q.quote_constant_entry (Right (Q.quote_parameter_entry ty univs))
    | Some body -> Q.quote_constant_entry (Left (Q.quote_definition_entry (Some ty) body univs
        (match cd.const_body with OpaqueDef _ -> true | _ -> false)))

  (* let quote_entry_aux bypass env evm (name:string) =
    let (dp, nm) = split_name name in
    match Nametab.locate (Libnames.make_qualid dp nm) with
    | Globnames.ConstRef c ->
      let cd = Environ.lookup_constant c env in
      (*CHANGE :  template polymorphism for definitions was removed.
                  See: https://github.com/coq/coq/commit/d9530632321c0b470ece6337cda2cf54d02d61eb *)
      Q.quote_entry (Left (quote_constant_entry bypass env evm cd))
    | Globnames.IndRef ni ->
      let c = Environ.lookup_mind (fst ni) env in (* FIX: For efficienctly, we should also export (snd ni)*)
      let miq = quote_mut_ind env c in
      Q.quote_entry (Right miq)
    | Globnames.ConstructRef _ -> raise Not_found (* FIX?: return the enclusing mutual inductive *)
    | Globnames.VarRef _ -> raise Not_found


  let quote_entry_of bypass env evm t =
    try Some (quote_entry_aux bypass env evm t)
    with Not_found -> None *)
end
