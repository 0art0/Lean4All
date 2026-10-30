(* Specialize qualities, keeping universe levels polymorphic. Definition
   copies retain their bodies; specialization does not replace proofs by axioms. *)
open Names
open Declarations

let qualities u = fst (UVars.Instance.to_array u)
let erase u = UVars.Instance.of_array ([||], snd (UVars.Instance.to_array u))

let code = function
  | Sorts.Quality.QConstant QProp -> "P"
  | Sorts.Quality.QConstant QSProp -> "S"
  | Sorts.Quality.QConstant QType -> "T"
  | _ -> CErrors.user_err Pp.(str "Sort specialization needs a concrete quality instance.")

let universe_context univs u =
  let ctx = Declareops.universes_context univs in
  let nq, nu = UVars.AbstractContext.size ctx in
  let qs = qualities u in
  if Array.length qs <> nq then
    CErrors.user_err Pp.(str "Sort specialization: inconsistent quality instance size.");
  Array.iter (fun q -> ignore (code q)) qs;
  let subst = UVars.Instance.of_array (qs, Array.init nu Univ.Level.var) in
  let constraints = UVars.AbstractContext.instantiate subst ctx in
  if not (QGraph.check_constraints (PConstraints.qualities constraints) QGraph.initial_graph) then
    CErrors.user_err Pp.(str "Sort specialization: invalid elimination constraints.");
  let names = UVars.AbstractContext.names ctx in
  let ctx = UVars.AbstractContext.make { names with quals = [||] }
      (PConstraints.of_univs (PConstraints.univs constraints)) in
  let univs = match univs with Monomorphic -> Monomorphic | Polymorphic _ -> Polymorphic ctx in
  subst, univs

let specialize_mind subst univs mib =
  let term = Vars.subst_instance_constr subst in
  let context = Vars.subst_instance_context subst in
  let relevance = UVars.subst_instance_relevance subst in
  let packet p =
    let sort = UVars.subst_instance_sort subst p.mind_sort in
    let squashed = match p.mind_squashed with
      | Some (SometimesSquashed qs) ->
        if Sorts.Quality.Set.for_all (fun q ->
            QGraph.ElimTable.eliminates_to (Sorts.quality sort)
              (UVars.subst_instance_quality subst q)) qs
        then None else Some AlwaysSquashed
      | s -> s in
    let record = match p.mind_record with
      | PrimRecord r -> PrimRecord { r with tys = Array.map term r.tys;
                                          relevances = Array.map relevance r.relevances }
      | r -> r in
    { p with mind_arity_ctxt = context p.mind_arity_ctxt;
      mind_sort = sort; mind_user_arity = term p.mind_user_arity;
      mind_record = record; mind_squashed = squashed;
      mind_user_lc = Array.map term p.mind_user_lc;
      mind_nf_lc = Array.map (fun (c,t) -> context c, term t) p.mind_nf_lc;
      mind_relevance = relevance p.mind_relevance } in
  { mib with mind_universes = univs;
    mind_params_ctxt = context mib.mind_params_ctxt;
    mind_packets = Array.map packet mib.mind_packets }

(* Names are allocated per quotation, checked against both original and
   generated declarations. Different quality vectors cannot alias. *)
let allocator env =
  let names = Hashtbl.create 31 in
  let allocated = ref KNset.empty in
  fun kn u ->
    let qs = qualities u in
    if Array.length qs = 0 then kn else
    let suffix = String.concat "" (Array.to_list (Array.map code qs)) in
    let key = KerName.to_string kn, suffix in
    match Hashtbl.find_opt names key with
    | Some k -> k
    | None ->
      let rec fresh n =
        let label = Label.of_id (Id.of_string
          (Id.to_string (Label.to_id (KerName.label kn)) ^ "__sort_" ^ suffix ^
           (if n = 0 then "" else "_" ^ string_of_int n))) in
        let k = KerName.make (KerName.modpath kn) label in
        if KNset.mem k !allocated ||
           Environ.mem_constant (Constant.make k k) env ||
           Environ.mem_mind (MutInd.make k k) env then fresh (n + 1) else k in
      let k = fresh 0 in
      allocated := KNset.add k !allocated;
      Hashtbl.add names key k;
      k

(* An explicitly requested polymorphic root has no caller choosing its
   qualities. Check all constraint-satisfying concrete copies. *)
let root_instances univs =
  let ctx = Declareops.universes_context univs in
  let nq, nu = UVars.AbstractContext.size ctx in
  let rec vectors n = if n = 0 then [[]] else
    List.concat_map (fun tail -> List.map (fun q -> q :: tail)
      [Sorts.Quality.qprop; Sorts.Quality.qsprop; Sorts.Quality.qtype]) (vectors (n - 1)) in
  List.filter_map (fun qs ->
    let u = UVars.Instance.of_array (Array.of_list qs, Array.init nu Univ.Level.var) in
    let constraints = UVars.AbstractContext.instantiate u ctx in
    if QGraph.check_constraints (PConstraints.qualities constraints) QGraph.initial_graph
    then Some u else None) (vectors nq)
