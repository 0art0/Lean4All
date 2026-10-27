(* Distributed under the terms of the MIT license. *)
(** Fused Lean parsing, reference validation and resolution. No list of all
    parsed records is retained. A resolution error is remembered while the
    remainder is validated: a later parse/reference error still takes priority.
    Acceptance and round-trip validation use the existing pipeline unchanged. *)
From Stdlib Require Import List.
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Export Require Import ExportJson ExportMeta LeanAst LeanFormat LeanQuotient LeanTranslate ImportUnified.
Import ListNotations.
Set Default Goal Selector "!".

Definition resolve_next (pending : ires rstate) (l : lline) : ires rstate :=
  match pending with IOk st => r_line st l | IReject m => IReject m | IDecline m => IDecline m end.
Definition resolve_tail (pending : ires rstate) (ls : list lline) : ires rstate :=
  match pending with IOk st => r_lines st ls | IReject m => IReject m | IDecline m => IDecline m end.
Fixpoint checked_records ws pending ls : option (ires rstate) :=
  match ls with
  | [] => Some pending
  | l :: ls => match line_wf ws l with
    | None => None
    | Some ws => checked_records ws (resolve_next pending l) ls
    end
  end.
Lemma checked_records_spec ws pending ls : checked_records ws pending ls =
  if lines_wf ws ls then Some (resolve_tail pending ls) else None.
Proof.
  induction ls in ws, pending |- *; [now destruct pending|].
  cbn [checked_records lines_wf]. destruct (line_wf ws a); [|reflexivity].
  rewrite IHls. destruct pending; cbn [resolve_tail resolve_next r_lines];
    try destruct (r_line r a); reflexivity.
Qed.

Fixpoint parse_resolve_items (ticks s : string) ws pending {struct ticks} : option (ires rstate) :=
  match skip_ws s with
  | String.EmptyString => Some pending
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

Definition finish_resolve (pending : ires rstate) : ires (list xdecl) :=
  match pending with IOk st => IOk (List.rev (rs_decls st))
  | IReject m => IReject m | IDecline m => IDecline m end.
Definition parse_resolve_lean (s : string) : option (ires (list xdecl)) :=
  match parse_line s with
  | Some (j, rest) => match jdec_meta j with
    | Some m => if meta_wf m then
        option_map finish_resolve (parse_resolve_items rest rest wf_init (IOk rs_init))
      else None
    | None => None end
  | None => None end.

Theorem parse_resolve_lean_spec s : parse_resolve_lean s = option_map resolve (parse_lean s).
Proof.
  unfold parse_resolve_lean, parse_lean, parse_lean_with.
  destruct (parse_line s) as [[j rest]|]; [|reflexivity].
  destruct (jdec_meta j) as [m|]; [|reflexivity].
  destruct (meta_wf m) eqn:meta; [|reflexivity].
  rewrite parse_resolve_items_spec. destruct (parse_items rest rest []) as [ls|]; [|reflexivity].
  rewrite checked_records_spec. cbn [option_map]. unfold lean_wf.
  cbn [lf_meta lf_lines]. rewrite meta. cbn [andb].
  destruct (lines_wf wf_init ls); [|reflexivity].
  cbn [option_map]. unfold resolve. cbn [lf_lines resolve_tail].
  destruct (r_lines rs_init ls); reflexivity.
Qed.

Definition import_lean_stream (s : string) : partial import_result :=
  match parse_resolve_lean s with
  | None => p_ret ImportParseError
  | Some (IReject msg) => p_ret (ImportRejected msg)
  | Some (IDecline msg) => p_ret (ImportDeclined msg)
  | Some (IOk ds) => p_bind (translator_pfix (step (symbol_table ds)) (CImport st_init ds))
      (fun r : ires istate => p_ret (import_of_ires r))
  end.
Theorem import_lean_stream_spec s : import_lean_stream s =
  match parse_lean s with Some f => import_lean f | None => p_ret ImportParseError end.
Proof.
  unfold import_lean_stream. rewrite parse_resolve_lean_spec.
  destruct (parse_lean s) as [f|]; [|reflexivity]. cbn [option_map].
  unfold import_lean. now destruct (resolve f).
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
