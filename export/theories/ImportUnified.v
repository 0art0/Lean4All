(* Distributed under the terms of the MIT license. *)
(** * One entry point for both dialects

    A file starts with a meta line [{"meta":{...}}] in both dialects
    ([ExportMeta]).  [detect_dialect] reads that line alone: the
    [rocq4all] dialect ([ExportJsonEnv], [export/FORMAT.md]) carries
    [meta.format.dialect], a Lean export ([LeanFormat]) does not.
    [import_env] then parses the file with the parser of its dialect and,
    for a Lean export, translates it ([LeanTranslate.import_lean],
    unverified); the result is an [import_result] of [LeanTranslate].

    - [dialects_disjoint]: no file parses in both dialects;
    - [detect_rocq], [detect_lean]: a file that parses is detected as its
      dialect;
    - [import_env_rocq], [import_env_lean], [import_env_parse_error],
      [import_env_parse_error_inv]: [import_env] is the parser of the
      dialect, and a parse error exactly when neither parser accepts the
      file;
    - [import_env_print]: a printed environment is imported as the
      canonical form of the environment;
    - [reprint_print_env]: a printed environment reprints to itself.

    [import_env] is [partial] only because of the translation of Lean
    exports; on the [rocq4all] dialect it is a [p_ret]. *)
From Stdlib Require Import List.
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Template Require Ast.
From MetaRocq.Export Require Import ExportJson ExportMeta.
From MetaRocq.Export Require ExportJsonEnv LeanAst LeanFormat LeanTranslate.
Import ExportJsonEnv(exportable_env, print_env, parse_env, canon_env,
  parse_print_env_canon, parse_env_has_dialect, print_env_canon).
Import LeanAst(lfile, lf_meta, lean_wf, meta_wf, meta_wf_no_dialect).
Import LeanFormat(parse_lean, print_lean, parse_lean_meta, parse_lean_wf).
Import LeanTranslate(import_result(..), import_lean, import_of_ires).

Set Default Goal Selector "!".

(** ** Partial lemmas *)

Lemma hasdef_bind_inv {A B} (a : partial A) (f : A -> partial B) v :
  p_bind a f ↦ v -> exists w, a ↦ w /\ f w ↦ v.
Proof.
  destruct a as [da va]. intros [[p hp] e]. exists (va p). split.
  - split; [exact p|]. intros q. exact (unique_value (guarded da va) q p).
  - split; [exact hp|]. intros q.
    transitivity (value (f (va p)) hp); [apply unique_value|].
    exact (e (ex_intro _ p hp)).
Qed.

Lemma hasdef_ret_inv {A} (a v : A) : p_ret a ↦ v -> a = v.
Proof. intros [d e]. exact (e d). Qed.

Lemma hasdef_fun {A} (a : partial A) v w : a ↦ v -> a ↦ w -> v = w.
Proof. intros [d e] [_ e']. now rewrite <- (e d), <- (e' d). Qed.

(** ** Dialect detection *)

Inductive dialect := DRocq | DLean.

Definition dialect_eqb (d d' : dialect) : bool :=
  match d, d' with
  | DRocq, DRocq | DLean, DLean => true
  | _, _ => false
  end.

Lemma dialect_eqb_spec d d' : dialect_eqb d d' = true <-> d = d'.
Proof. destruct d, d'; cbn; split; congruence. Qed.

(** The first line decodes as a meta line; the dialect is [DRocq] iff it
    has [format.dialect].  The rest of the file is not read. *)
Definition detect_dialect (s : string) : option dialect :=
  match parse_line s with
  | Some (j, _) =>
    match jdec_meta j with
    | Some m => Some (if meta_has_dialect m then DRocq else DLean)
    | None => None
    end
  | None => None
  end.

Lemma detect_dialect_meta s m rest :
  parse_line s = Some (jenc_meta m, rest) ->
  detect_dialect s = Some (if meta_has_dialect m then DRocq else DLean).
Proof. intros e. unfold detect_dialect. now rewrite e, jdec_jenc_meta. Qed.

Theorem detect_rocq s Σ : parse_env s = Some Σ -> detect_dialect s = Some DRocq.
Proof.
  intros h. destruct (parse_env_has_dialect s Σ h) as (m & rest & e & hd).
  rewrite (detect_dialect_meta s m rest e), hd. reflexivity.
Qed.

Theorem detect_lean s f : parse_lean s = Some f -> detect_dialect s = Some DLean.
Proof.
  intros h. destruct (parse_lean_meta s f h) as (rest & e).
  rewrite (detect_dialect_meta s _ rest e).
  pose proof (parse_lean_wf s f h) as hwf. unfold lean_wf in hwf.
  apply andb_prop in hwf as [hm _]. now rewrite (meta_wf_no_dialect _ hm).
Qed.

Theorem dialects_disjoint s Σ f : parse_env s = Some Σ -> parse_lean s = Some f -> False.
Proof.
  intros hr hl. pose proof (detect_rocq s Σ hr) as e. now rewrite (detect_lean s f hl) in e.
Qed.

(** ** Import *)

Definition import_rocq (s : string) : import_result :=
  match parse_env s with
  | Some Σ => ImportOk Σ
  | None => ImportParseError
  end.

Definition import_in (d : dialect) (s : string) : partial import_result :=
  match d with
  | DRocq => p_ret (import_rocq s)
  | DLean =>
    match parse_lean s with
    | Some f => import_lean f
    | None => p_ret ImportParseError
    end
  end.

Definition import_env (s : string) : partial import_result :=
  match detect_dialect s with
  | Some d => import_in d s
  | None => p_ret ImportParseError
  end.

Theorem import_env_rocq s Σ : parse_env s = Some Σ -> import_env s ↦ ImportOk Σ.
Proof.
  intros h. unfold import_env. rewrite (detect_rocq s Σ h). cbn.
  unfold import_rocq. rewrite h. apply hasdef_ret.
Qed.

Lemma import_env_lean_eq s f : parse_lean s = Some f -> import_env s = import_lean f.
Proof.
  intros h. unfold import_env. rewrite (detect_lean s f h). cbn. now rewrite h.
Qed.

Theorem import_env_lean s f : parse_lean s = Some f -> import_env s ≈ import_lean f.
Proof. intros h. rewrite (import_env_lean_eq s f h). reflexivity. Qed.

Theorem import_env_parse_error s :
  parse_env s = None -> parse_lean s = None -> import_env s ↦ ImportParseError.
Proof.
  intros hr hl. unfold import_env.
  destruct (detect_dialect s) as [[|]|]; cbn.
  - unfold import_rocq. rewrite hr. apply hasdef_ret.
  - rewrite hl. apply hasdef_ret.
  - apply hasdef_ret.
Qed.

(** The translation of a parsed Lean file is never a parse error. *)
Lemma import_lean_not_parse_error f : ~ (import_lean f ↦ ImportParseError).
Proof.
  unfold import_lean. destruct LeanTranslate.resolve as [ds|msg|msg].
  - intros h. apply hasdef_bind_inv in h as [r [_ h]].
    apply hasdef_ret_inv in h. now destruct r.
  - intros h. now apply hasdef_ret_inv in h.
  - intros h. now apply hasdef_ret_inv in h.
Qed.

Theorem import_env_parse_error_inv s :
  import_env s ↦ ImportParseError -> parse_env s = None /\ parse_lean s = None.
Proof.
  intros h.
  destruct (parse_env s) as [Σ|] eqn:hr.
  { pose proof (import_env_rocq s Σ hr) as h'.
    pose proof (unique_value (import_env s) (proj1 h) (proj1 h')) as e.
    rewrite (proj2 h), (proj2 h') in e. discriminate. }
  split; [reflexivity|].
  destruct (parse_lean s) as [f|] eqn:hl; [|reflexivity].
  rewrite (import_env_lean_eq s f hl) in h. now apply import_lean_not_parse_error in h.
Qed.

Corollary import_env_print Σ :
  exportable_env Σ = true -> import_env (print_env Σ) ↦ ImportOk (canon_env Σ).
Proof. intros h. apply import_env_rocq. now apply parse_print_env_canon. Qed.

(** What an import means: a [rocq4all] file parsed to the environment,
    or a Lean export parsed and translated to it. *)
Lemma import_env_ok_inv s Σ :
  import_env s ↦ ImportOk Σ ->
  parse_env s = Some Σ \/ exists f, parse_lean s = Some f /\ import_lean f ↦ ImportOk Σ.
Proof.
  unfold import_env. intros [d e].
  destruct (detect_dialect s) as [[|]|]; cbn in *.
  - left. specialize (e d). unfold import_rocq in e.
    destruct (parse_env s); congruence.
  - destruct (parse_lean s) as [f|].
    + right. exists f. split; [reflexivity|]. now split.
    + discriminate (e d).
  - discriminate (e d).
Qed.

(** ** Reprinting

    A file printed back with the printer of its dialect (no translation):
    the [rocq4all] dialect by [print_env], a Lean export by [print_lean]. *)
Definition reprint (s : string) : option string :=
  match detect_dialect s with
  | Some DRocq => option_map print_env (parse_env s)
  | Some DLean => option_map print_lean (parse_lean s)
  | None => None
  end.

(** A printed environment reprints to itself. *)
Corollary reprint_print_env Σ : exportable_env Σ = true -> reprint (print_env Σ) = Some (print_env Σ).
Proof.
  intros hex. pose proof (parse_print_env_canon Σ hex) as hp.
  unfold reprint. rewrite (detect_rocq _ _ hp), hp. exact (f_equal Some (print_env_canon Σ)).
Qed.
