(* Distributed under the terms of the MIT license. *)
(** Fused record validation with a resumable consumer at declaration boundaries.
    A consumer records its own failures instead of ending the scan: malformed
    later records retain priority. No callback runs for individual expression,
    name or universe records. *)
From Stdlib Require Import List.
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Export Require Import ExportJson ExportMeta LeanAst LeanFormat
  LeanQuotient LeanTranslate LeanImport ImportUnified LeanStream.
Import ListNotations.
Set Default Goal Selector "!".

Section Scan.
Context {A : Type} (consume : pending_state -> ldecl -> A -> partial A).
(** Sees each line that is not a declaration (sharing skeletons, [sk_line]). *)
Context (observe : lline -> A -> A).
Fixpoint incremental_items (ticks s : string) ws pending (state : A) {struct ticks} :
 partial (option (pending_state * A)) :=
 match skip_ws s with
 | String.EmptyString => p_ret (Some (resolve_tail pending [],state))
 | s => match ticks with
   | String.EmptyString => p_ret None
   | String.String _ ticks => match parse_line s with
     | None => p_ret None
     | Some (j,rest) => match jdec_line j with
       | None => p_ret None
       | Some line => match line_wf ws line with
         | None => p_ret None
         | Some ws =>
           let pending := resolve_next pending line in
           match line with
           | LDecl decl => p_bind (consume pending decl state)
               (fun next => incremental_items ticks rest ws pending next)
           | _ => incremental_items ticks rest ws pending (observe line state)
           end
         end
       end
     end
   end
 end.

Lemma incremental_items_resolution ticks s ws pending state resolved final :
 incremental_items ticks s ws pending state ↦ Some (resolved,final) ->
 parse_resolve_items ticks s ws pending = Some resolved.
Proof.
 induction ticks in s,ws,pending,state |- *;
   cbn [incremental_items parse_resolve_items];
   destruct (skip_ws s); try (intro run; apply hasdef_ret_inv in run; now injection run);
   try (intro run; apply hasdef_ret_inv in run; discriminate).
 destruct (parse_line (String.String b0 t)) as [[j rest]|];
   [|intro run; now apply hasdef_ret_inv in run].
 destruct (jdec_line j) as [line|]; [|intro run; now apply hasdef_ret_inv in run].
 destruct (line_wf ws line) as [next|]; [|intro run; now apply hasdef_ret_inv in run].
 destruct line; try apply IHticks.
 all: intro run.
 all: apply hasdef_bind_inv in run as [next_state [observed remaining]].
 now apply (IHticks _ _ _ next_state).
Qed.

Definition incremental_lean (s : string) (state : A) : partial (option (pending_state * A)) :=
 match parse_line s with
 | Some (j,rest) => match jdec_meta j with
   | Some meta => if meta_wf meta then
       incremental_items rest rest wf_init (IOk (rs_start meta,[])) state
     else p_ret None
   | None => p_ret None end
 | None => p_ret None end.

Theorem incremental_lean_resolution s state resolved final :
 incremental_lean s state ↦ Some (resolved,final) ->
 parse_resolve_lean s = Some resolved.
Proof.
 unfold incremental_lean,parse_resolve_lean.
 destruct (parse_line s) as [[j rest]|]; [|intro run; now apply hasdef_ret_inv in run].
 destruct (jdec_meta j) as [meta|]; [|intro run; now apply hasdef_ret_inv in run].
 destruct (meta_wf meta); [apply incremental_items_resolution|intro run; now apply hasdef_ret_inv in run].
Qed.
End Scan.
