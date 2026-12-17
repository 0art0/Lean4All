open LeanQuotient
open LeanTranslate

(* Translation of inductive types and constructors bypasses the skeleton
   table. Keep the recursive interpreter, and share successful answers for
   identical requests. Import and dependency registration still run in order. *)
module TranslationRequests = Hashtbl.Make (struct
  type t = int * call

  let equal (i,a) (j,b) =
    i = j &&
    match a,b with
    | CTranslate (s,u,e), CTranslate (s',u',e') ->
        s == s' && u == u' && e == e'
    | CWhnf (g,t), CWhnf (g',t')
    | CInfer (g,_,t), CInfer (g',_,t')
    | CAnnotate (g,_,t), CAnnotate (g',_,t') ->
        g == g' && t == t'
    | CProject (g,_,k,t), CProject (g',_,k',t') ->
        g == g' && k = k' && t == t'
    | _ -> a == b

  let hash (context,request) =
    match request with
    | CTranslate (_,_,expr) -> Hashtbl.hash_param 32 64 expr
    | CWhnf (_,term) -> Ast.cached_hash term
    | CInfer (_,_,term) -> Ast.cached_hash term lxor (65599 * context + 1)
    | CAnnotate (_,_,term) -> Ast.cached_hash term lxor (65599 * context + 2)
    | CProject (_,_,_,term) -> Ast.cached_hash term lxor (65599 * context + 3)
    | CEnsure _ | CImport _ -> 0
end)

(* This table lives for one declaration. The context identifier describes
   the complete context, including binder names, relevance, types and bodies.
   Keep the environment and universe assignment in the key. *)
let share_requests program =
  let cache = TranslationRequests.create 32 in
  let scope = Fast_annotation.context_index () in
  let rec run = function
    | (CEnsure _ | CImport _) as request -> compute request
    | request ->
        let context = match request with
          | CInfer (_,ctx,_) | CAnnotate (_,ctx,_) | CProject (_,ctx,_,_) ->
              Fast_annotation.context_id scope ctx
          | _ -> 0 in
        let key = context, request in
        match TranslationRequests.find_opt cache key with
        | Some answer -> answer
        | None ->
            let answer = compute request in
            (match answer with
             | IOk _ -> TranslationRequests.add cache key answer
             | _ -> ());
            answer
  and compute request =
    PFix.orec_inst program request (program request) (fun next _ _ -> run next)
  in
  fun request -> PFix.Rocq_o_ret (run request)

let translate program state declaration =
  let step = Driver.template_first_translate (share_requests program) state declaration in
  { step with Partial.value = (fun proof -> with_expansion (fun () -> step.Partial.value proof)) }
