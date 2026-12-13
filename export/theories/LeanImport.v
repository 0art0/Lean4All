(* Distributed under the terms of the MIT license. *)
(** Production Lean import. Ordinary blocks retain their existing translator;
    a resolved mutual registry selects simultaneous native recursor closure.
    All resulting declarations are checked by the public kernel checker.
    Ordinary-source read-back guarantees are preserved by [import_ordinary]. *)
From Stdlib Require Import List.
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanMutualTranslate LeanStringTranslate LeanStringNorm LeanNorm.
Import ListNotations.
Local Open Scope ires_scope.

Definition resolved_import (resolved : ires (rstate * list (list xind))) : partial import_result :=
 match resolved with
 | IReject message => p_ret (ImportRejected message)
 | IDecline message => p_ret (ImportDeclined message)
 | IOk (state,groups) =>
   let ds := List.rev (rs_decls state) in
   let body := match groups with
      | [] => import_step ds
      | _ => mutual_step (symbol_table ds) groups (KernameMap.empty _)
      end in
   p_bind (translator_pfix (string_import_step ds body) (CImport st_init ds))
     (fun r => p_ret (import_of_ires r))
 end.

Definition resolve_lean (f : lfile) := mutual_resolve_lines (rs_start (lf_meta f)) [] (lf_lines f).

Definition import_lean (f : lfile) : partial import_result :=
 resolved_import (resolve_lean f).

Lemma resolve_ordinary st lines final groups :
 r_lines st lines = IOk final ->
 mutual_resolve_lines st groups lines = IOk (final,List.rev groups).
Proof.
 induction lines as [|line lines IH] in st |- *.
 - cbn. intros [= <-]. reflexivity.
 - cbn [r_lines]. destruct (r_line st line) as [next|msg|msg] eqn:checked;
     cbn; try discriminate. intro completed.
   specialize (IH next completed).
   destruct line as [id name|id level|id expression|decl];
     try (cbn [mutual_resolve_lines]; rewrite checked; exact IH).
   destruct decl; try (cbn [mutual_resolve_lines]; rewrite checked; exact IH).
   destruct types as [|first [|second rest]];
     try (cbn [mutual_resolve_lines]; rewrite checked; exact IH).
   cbn [r_line r_decl r_inductive] in checked. discriminate.
Qed.

Theorem import_ordinary f ds canonical :
 resolve f = IOk ds -> canon_x ds = Some canonical -> import_lean f = LeanTranslate.import_lean f.
Proof.
 unfold resolve. destruct (r_lines (rs_start (lf_meta f)) (lf_lines f)) as [state|msg|msg] eqn:checked;
   cbn; try discriminate. intros [= <-] canonical_ok.
 unfold import_lean, resolve_lean, LeanTranslate.import_lean.
 rewrite (resolve_ordinary _ _ _ [] checked). cbn [resolved_import].
 unfold resolve. rewrite checked.
 rewrite (string_import_step_ordinary _ _ (canon_x_without_strings _ _ canonical_ok)). reflexivity.
Qed.

Lemma result_not_parse_error (program : partial (ires istate)) :
 ~ (p_bind program (fun r => p_ret (import_of_ires r)) ↦ ImportParseError).
Proof.
 destruct program as [defined result]. intros [[p q] same].
 specialize (same (proof_pair p q)). cbn in same.
 destruct (result p); discriminate.
Qed.

Lemma import_not_parse_error f : ~ (import_lean f ↦ ImportParseError).
Proof.
 unfold import_lean,resolve_lean,resolved_import.
 destruct (mutual_resolve_lines (rs_start (lf_meta f)) [] (lf_lines f)) as [[state groups]|msg|msg].
 - apply result_not_parse_error.
 - intros [_ same]. specialize (same I). discriminate.
 - intros [_ same]. specialize (same I). discriminate.
Qed.

Lemma result_retro (program : partial (ires istate)) raw :
 p_bind program (fun r => p_ret (import_of_ires r)) ↦ ImportOk raw ->
 raw.(Env.retroknowledge).(Environment.Retroknowledge.retro_int63) = None /\
 raw.(Env.retroknowledge).(Environment.Retroknowledge.retro_float64) = None /\
 raw.(Env.retroknowledge).(Environment.Retroknowledge.retro_string) = None /\
 raw.(Env.retroknowledge).(Environment.Retroknowledge.retro_array) = None.
Proof.
 destruct program as [defined result]. intros [[p q] same].
 specialize (same (proof_pair p q)). cbn in same.
 destruct (result p); cbn in same; try discriminate.
 injection same as <-. cbn. now repeat split.
Qed.

Theorem import_retro f raw :
 import_lean f ↦ ImportOk raw ->
 raw.(Env.retroknowledge).(Environment.Retroknowledge.retro_int63) = None /\
 raw.(Env.retroknowledge).(Environment.Retroknowledge.retro_float64) = None /\
 raw.(Env.retroknowledge).(Environment.Retroknowledge.retro_string) = None /\
 raw.(Env.retroknowledge).(Environment.Retroknowledge.retro_array) = None.
Proof.
 unfold import_lean,resolve_lean,resolved_import.
 destruct (mutual_resolve_lines (rs_start (lf_meta f)) [] (lf_lines f)) as [[state groups]|msg|msg].
 - apply result_retro.
 - intros [_ same]. specialize (same I). discriminate.
 - intros [_ same]. specialize (same I). discriminate.
Qed.
