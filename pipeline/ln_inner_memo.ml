(* Distributed under the terms of the MIT license. *)

(* Cache completed recursive requests inside the LN shortcut runner. The
   cached answer comes from the same request and options. A hit keeps the
   current exposure and closing caches, both of which only save work.
   Contexts are matched in full by same_encoded_context. *)
module Kernel = TemplateLNKernelConversion.TemplateLNKernelConversion

let enabled = Sys.getenv_opt "ROCQ4ALL_LN_INNER_MEMO" <> Some "0"
let stats = match Sys.getenv_opt "ROCQ4ALL_LN_INNER_MEMO_STATS" with
  | None | Some "" | Some "0" -> false
  | Some _ -> true
let requests = ref 0
let hits = ref 0
let () =
  if stats then at_exit (fun () ->
    Printf.eprintf "LN INNER MEMO requests=%d hits=%d\n" !requests !hits)

type kind = Exposure | Comparison | Neutral | Sorted

module Key = struct
  type t = {
    guard : Obj.t;
    environment : int;
    fuel : Datatypes.nat;
    unfolds : Obj.t;
    valid_sort : Obj.t;
    valid_instance : Obj.t;
    kind : kind;
    context : TemplateLNKernelReadback.TemplateLNKernelReadback.context;
    left : Ast.term;
    right : Ast.term;
  }

  let equal a b =
    a.guard == b.guard && a.environment = b.environment && a.kind = b.kind &&
    a.fuel == b.fuel && a.unfolds == b.unfolds &&
    a.valid_sort == b.valid_sort && a.valid_instance == b.valid_instance &&
    a.left == b.left && a.right == b.right &&
    (a.context == b.context || Kernel.same_encoded_context a.context b.context)

  let hash k =
    Hashtbl.hash (k.environment, k.kind, Stdlib.List.length k.context,
      Syntax_sharing.hash k.left, Syntax_sharing.hash k.right)
end

module Answers = Hashtbl.Make (Key)
let answers : Kernel.kernel_response Answers.t = Answers.create 1024
let () = Whnf_memo.on_scope_end (fun () -> Answers.clear answers)

let request_key = function
  | Kernel.Rocq_exposure_request (ctx, BasicAst.Relevant, subject)
      when Whnf_memo.reducible subject ||
           (match subject with Ast.Rocq_tVar _ -> true | _ -> false) ->
      Some (Exposure, ctx, subject, subject)
  | Kernel.Rocq_comparison_request (Kernel.Rocq_compare (ctx, left, right))
      when left != right -> Some (Comparison, ctx, left, right)
  | Kernel.Rocq_comparison_request (Kernel.Rocq_compare_neutral (ctx, left, right))
      when left != right -> Some (Neutral, ctx, left, right)
  | Kernel.Rocq_sorted_comparison_request (ctx, left, right)
      when left != right -> Some (Sorted, ctx, left, right)
  | _ -> None

let rec on_return finish = function
  | PFix.Rocq_o_ret value -> finish value; PFix.Rocq_o_ret value
  | PFix.Rocq_o_grd (ready, next) ->
      PFix.Rocq_o_grd (ready, fun proof -> on_return finish (next proof))
  | PFix.Rocq_o_rec (request, next) ->
      PFix.Rocq_o_rec (request, fun answer -> on_return finish (next answer))

let share guard fuel declarations universes unfolds valid_sort valid_instance request memo run =
  if not enabled then run () else
  match !Whnf_memo.active, request_key request with
  | Some scope, Some (kind, context, left, right) ->
      if stats then incr requests;
      let key = {
        Key.guard = Obj.repr guard;
        environment = Whnf_memo.environment scope
          (Obj.repr declarations) (Obj.repr universes);
        fuel; unfolds = Obj.repr unfolds; valid_sort = Obj.repr valid_sort;
        valid_instance = Obj.repr valid_instance; kind; context; left; right
      } in
      (match Answers.find_opt answers key with
       | Some answer when not !Whnf_memo.check ->
           if stats then incr hits;
           PFix.Rocq_o_ret (answer, memo)
       | known ->
           on_return (fun (answer, _) ->
             match !Whnf_memo.active with
             | Some owner when owner == scope ->
                 (match known with
                  | Some old ->
                      let equal = match kind with
                        | Exposure -> Whnf_memo.same_answer
                            (Some (Obj.magic old)) (Some (Obj.magic answer))
                        | Comparison | Neutral | Sorted ->
                            (Obj.magic old : bool option) = (Obj.magic answer : bool option)
                      in
                      if not equal then failwith "LN inner memo: replay mismatch"
                  | None ->
                      if Answers.length answers >= 65_536 then Answers.clear answers;
                      Answers.replace answers key answer)
             | _ -> ()) (run ()))
  | _ -> run ()
