(* Distributed under the terms of the MIT license. *)
(** Fused Lean parsing, reference validation and resolution. No list of all
    parsed records is retained. A resolution error is remembered while the
    remainder is validated: a later parse/reference error still takes priority.
    Acceptance and round-trip validation use the existing pipeline unchanged. *)
From Stdlib Require Import List.
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Export Require Import ExportJson ExportMeta LeanAst LeanFormat LeanQuotient LeanTranslate LeanMutualTranslate LeanImport ImportUnified.
Import ListNotations.
Local Open Scope ires_scope.
Set Default Goal Selector "!".

Definition pending_state := ires (rstate * list (list xind)).
Definition resolve_next (pending : pending_state) (l : lline) : pending_state :=
 match pending with
 | IOk (st,groups) =>
   match l with
   | LDecl (LInductive (i::j::rest) ctors recs) =>
     ilet (st,group) := mutual_resolve_block st (i::j::rest) ctors recs in
     IOk (st,group::groups)
   | _ => ilet st := r_line st l in IOk (st,groups)
   end
 | IReject m => IReject m | IDecline m => IDecline m
 end.
Definition resolve_tail (pending : pending_state) ls : pending_state :=
 match pending with
 | IOk (st,groups) => mutual_resolve_lines st groups ls
 | IReject m => IReject m | IDecline m => IDecline m
 end.
Lemma resolve_tail_step pending l ls :
 resolve_tail pending (l::ls) = resolve_tail (resolve_next pending l) ls.
Proof.
 destruct pending as [[st groups]|msg|msg]; [|reflexivity|reflexivity].
 destruct l as [id n|id u|id e|decl];
   try (cbn [resolve_tail resolve_next mutual_resolve_lines]; destruct r_line; reflexivity).
 destruct decl; try (cbn [resolve_tail resolve_next mutual_resolve_lines]; destruct r_line; reflexivity).
 destruct types as [|first [|second rest]];
   try (cbn [resolve_tail resolve_next mutual_resolve_lines]; destruct r_line; reflexivity).
 cbn [resolve_tail resolve_next mutual_resolve_lines].
 destruct mutual_resolve_block as [[next group]|msg|msg]; reflexivity.
Qed.
Fixpoint checked_records ws pending ls : option pending_state :=
  match ls with
  | [] => Some (resolve_tail pending [])
  | l :: ls => match line_wf ws l with
    | None => None
    | Some ws => checked_records ws (resolve_next pending l) ls
    end
  end.
Lemma checked_records_spec ws pending ls : checked_records ws pending ls =
  if lines_wf ws ls then Some (resolve_tail pending ls) else None.
Proof.
 induction ls in ws,pending |- *.
 - reflexivity.
 - cbn [checked_records lines_wf]. destruct (line_wf ws a); [|reflexivity].
   rewrite IHls, resolve_tail_step. destruct (lines_wf w ls); reflexivity.
Qed.

Fixpoint parse_resolve_items (ticks s : string) ws pending {struct ticks} : option pending_state :=
  match skip_ws s with
  | String.EmptyString => Some (resolve_tail pending [])
  | s => match ticks with
    | String.EmptyString => None
    | String.String _ ticks => match parse_line s with
      | None => None
      | Some (j, rest) => match jdec_line j with
        | None => None
        | Some l => match line_wf ws l with
          | None => None
          | Some ws => parse_resolve_items ticks rest ws (resolve_next pending l)
          end
        end
      end
    end
  end.

Lemma parse_items_acc ticks s acc : parse_items ticks s acc =
  option_map (fun ls => List.rev acc ++ ls) (parse_items ticks s []).
Proof.
  induction ticks in s, acc |- *; cbn [parse_items]; destruct (skip_ws s) eqn:space.
  - cbn -[List.rev']. now rewrite rev'_rev, app_nil_r.
  - reflexivity.
  - cbn -[List.rev']. now rewrite rev'_rev, app_nil_r.
  - destruct (parse_line (String.String b0 t)) as [[j rest]|]; [|reflexivity].
    destruct (jdec_line j) as [l|]; [|reflexivity].
    rewrite (IHticks rest (l :: acc)), (IHticks rest [l]).
    destruct (parse_items ticks rest []); cbn; [|reflexivity].
    now rewrite <- app_assoc.
Qed.

Lemma parse_resolve_items_spec ticks s ws pending : parse_resolve_items ticks s ws pending =
  match parse_items ticks s [] with Some ls => checked_records ws pending ls | None => None end.
Proof.
  induction ticks in s, ws, pending |- *; cbn [parse_resolve_items parse_items];
    destruct (skip_ws s) eqn:space; try reflexivity.
  destruct (parse_line (String.String b0 t)) as [[j rest]|]; [|reflexivity].
  destruct (jdec_line j) as [l|]; [|reflexivity].
  rewrite (parse_items_acc ticks rest [l]).
  destruct (line_wf ws l) eqn:valid.
  - rewrite IHticks. destruct (parse_items ticks rest []); cbn; now rewrite ?valid.
  - destruct (parse_items ticks rest []); cbn; now rewrite ?valid.
Qed.

Definition parse_resolve_lean (s : string) : option pending_state :=
 match parse_line s with
 | Some (j,rest) => match jdec_meta j with
   | Some m => if meta_wf m then
       parse_resolve_items rest rest wf_init (IOk (rs_start m,[]))
     else None
   | None => None end
 | None => None end.

Theorem parse_resolve_lean_spec s : parse_resolve_lean s = option_map LeanImport.resolve_lean (parse_lean s).
Proof.
  unfold parse_resolve_lean, parse_lean, parse_lean_with.
  destruct (parse_line s) as [[j rest]|]; [|reflexivity].
  destruct (jdec_meta j) as [m|]; [|reflexivity].
  destruct (meta_wf m) eqn:meta; [|reflexivity].
  rewrite parse_resolve_items_spec. destruct (parse_items rest rest []) as [ls|]; [|reflexivity].
  rewrite checked_records_spec. cbn [option_map]. unfold lean_wf.
  cbn [lf_meta lf_lines]. rewrite meta. cbn [andb].
  destruct (lines_wf wf_init ls); [|reflexivity].
  cbn [option_map]. reflexivity.
Qed.

Definition import_lean_stream (s : string) : partial import_result :=
 match parse_resolve_lean s with
 | None => p_ret ImportParseError
 | Some resolved => LeanImport.resolved_import resolved
 end.
Theorem import_lean_stream_spec s : import_lean_stream s =
 match parse_lean s with Some f => LeanImport.import_lean f | None => p_ret ImportParseError end.
Proof.
 unfold import_lean_stream. rewrite parse_resolve_lean_spec.
 destruct (parse_lean s); reflexivity.
Qed.
Definition import_env_stream s : partial import_result :=
  match detect_dialect s with
  | Some DLean => import_lean_stream s
  | Some DRocq => p_ret (import_rocq s)
  | None => p_ret ImportParseError
  end.
Theorem import_env_stream_spec s : import_env_stream s = import_env s.
Proof.
  unfold import_env_stream, import_env. destruct (detect_dialect s) as [[|]|];
    try reflexivity. exact (import_lean_stream_spec s).
Qed.
