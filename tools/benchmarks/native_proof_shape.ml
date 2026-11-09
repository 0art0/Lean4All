(* Read-only Rocq 9.4+alpha diagnostic for the native Case positivity proofs.
   Compile with:
     ocamlfind ocamlopt -rectypes -shared -package rocq-runtime.vernac \
       -o proofshape.cmxs native_proof_shape.ml
   Put the following META.proofshape beside the resulting plugin and add that
   directory to OCAMLPATH:
     directory = "."
     package "plugin" ( requires = "rocq-runtime.vernac"
                        plugin(native) = "proofshape.cmxs" )
   Import
   PCUICNativeTypingCasePositivityTests, then run:
     Declare ML Module "proofshape.plugin".
     CountProofShape.
   The expanded counts include repeated occurrences of physically shared terms;
   they are not heap-size measurements. This plugin does not construct proofs.
*)
module Memo = Hashtbl.Make(struct
 type t = Constr.t
 let equal x y = x == y
 let hash x = Hashtbl.hash x
end)
let targets = [|"npa_nested";"npc_product";"npa_closed";"npa_head";"anc_product";"anc_inductive";"anc_reduction";"checked_native_abstraction_sound";"checked_native_compact_abstraction_sound";"native_compact_goal";"native_compact_context_goal";"All_cons"|]
let analyze access name =
 let c = match Nametab.locate (Libnames.qualid_of_string name) with Names.GlobRef.ConstRef c -> c | _ -> failwith name in
 let t = match Global.body_of_constant access c with Some(t,_,_) -> t | None -> failwith "no proof" in
 let memo = Memo.create 100003 in
 let order=ref [] in
 let rec visit t = match Memo.find_opt memo t with Some s -> s | None ->
  let s = Array.make (Array.length targets+1) 0L in
  s.(0) <- 1L;
  let label = match Constr.kind t with
  | Constr.Construct (((mind,i),j),_) -> Names.Id.to_string (Global.lookup_mind mind).Declarations.mind_packets.(i).Declarations.mind_consnames.(j-1)
  | Constr.Const(c,_) -> Names.Id.to_string (Names.Constant.label c)
  | _ -> "" in
  Array.iteri (fun i n -> if label=n then s.(i+1)<-1L) targets;
  Constr.iter (fun child -> let c=visit child in Array.iteri (fun i n -> s.(i)<-Int64.add s.(i) n) c) t;
  Memo.add memo t s; order:=t :: !order; s in
 let stats=visit t in
 Printf.printf "PROOF %s distinct_nodes=%d expanded_nodes=%Ld\n" name (Memo.length memo) stats.(0);
 Array.iteri(fun i n -> Printf.printf "%s=%Ld\n" n stats.(i+1)) targets;
 let weights=Memo.create 100003 in Memo.add weights t 1L;
 List.iter(fun term -> let weight=Memo.find weights term in
  Constr.iter(fun child -> let old=Stdlib.Option.value (Memo.find_opt weights child) ~default:0L in Memo.replace weights child (Int64.add old weight)) term) !order;
 let rec label term = match Constr.kind term with
 | Constr.App(f,args) -> label f ^ "[" ^ string_of_int(Array.length args) ^ "]"
 | Constr.Const(c,_) -> Names.Constant.to_string c
 | Constr.Construct(((m,i),j),_) -> Names.Id.to_string (Global.lookup_mind m).Declarations.mind_packets.(i).Declarations.mind_consnames.(j-1)
 | Constr.Lambda _ -> "lambda" | Constr.Prod _ -> "forall" | Constr.Cast _ -> "cast" | _ -> "other" in
 let candidates=List.filter_map(fun term -> let weight=Memo.find weights term in let size=(Memo.find memo term).(0) in
  if weight>1L && size>10000L then Some(Int64.mul weight size,weight,size,label term) else None) !order in
 let candidates=List.sort(fun (x,_,_,_) (y,_,_,_) -> Int64.compare y x) candidates in
 List.iteri(fun i (cost,w,s,label) -> if i<12 then Printf.printf "REPEATED %s occurrences=%Ld size=%Ld weighted=%Ld\n" label w s cost) candidates; flush stdout
let () =
 let open Vernacextend in
 static_vernac_extend ~plugin:(Some "proofshape.plugin") ~command:"CountProofShape" ~ignore_kw:false
 [TyML(false,TyTerminal("CountProofShape",TyNil),
  (fun ?loc:_ ~atts:_ () -> Vernactypes.vtopaqueaccess (fun ~opaque_access ->
    List.iter (analyze opaque_access) ["native_cumul_Case_constructor_positive";"typing_type_Case_positive";"typing_type_Proj_positive"])),
  Some(fun ~atts:_ -> VtQuery))]
