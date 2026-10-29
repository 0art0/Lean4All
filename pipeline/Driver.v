(* Distributed under the terms of the MIT license. *)
(** * Extraction of the import, check, print pipeline

    The executable runs [streamed_main], proved equal to
    [TemplateExportPipeline.unified_main], whose
    checker is the direct kernel checker
    ([TemplateDirectKernelEnvironment.check_template_kernel_environment]).
    Like that checker, [unified_main] takes the guard checkers as
    parameters, [gc : GuardChecker] (the PCUIC guard condition and fixpoint
    obligations) and [tgc : TemplateGuardChecker] (the Template guard the
    checker runs), the flag [sprop] (the shell's [--sprop], the default:
    [true], SProp and no Prop; [--prop]: [false], Prop and no SProp), the
    certificate [direct_kernel_environment_certificate sprop], and the
    definedness of [import_env s] (partial because the translation of a
    Lean export may not terminate).  The certificate and the definedness
    are propositions, erased by extraction: the extracted [unified_main]
    takes the guard checkers, [sprop] and the input, and evaluates
    [(import_env s).value __]; a run that does not terminate gives no
    verdict.  Both dialects are read ([ImportUnified.import_env]: a
    [rocq4all] file or a Lean export, detected by its meta line).

    [unified_main_sound] is its specification.  What it trusts beyond the
    Rocq theorem:

    - the certificate [direct_kernel_environment_certificate sprop], which
      the theorem assumes and the executable never builds: checker flags
      [cf] with [use_sprop = sprop], the correctness of the PCUIC guard
      ([PCUICGuardSpecification.GuardCheckerCorrect]), the coincidence of the
      Template guard with it ([TemplateGuardCoincide], for fixpoints and
      cofixpoints; the kernel's syntactic restrictions on recursive blocks
      are not part of it: [template_recursive_guard] decides them with a
      proof, [TemplateRecursiveWellformed]), its fixpoint obligation
      soundness ([TemplateGuardObligations]), and
      [direct_kernel_assumptions]: [Property1], [DeepNormalizationIn] and
      [DeclarativeComparisonInjectivity] of every well-formed environment;
    - the guard: the shell passes [accept_all_guard] and
      [direct_unguarded_template_guard], as the arena extraction does.
      The syntactic [wf_fixpoint]/[wf_cofixpoint] restrictions are checked
      ([template_recursive_guard]); termination and productivity are not.
      At this pair the coincidence is [direct_unguarded_guard_coincide] and
      the obligations [direct_unguarded_guard_obligations]; the rest of the
      certificate above is still assumed: no closed normalization
      certificate for this unguarded kernel is claimed. The set-model consistency theorems apply to
      [structural_guard_checker], not to these executable verdicts;
    - Rocq's extraction, the OCaml realizations of [bool], [list], [option],
      [byte] (as [char]) and of the primitive integers, floats and strings,
      and the shell [main.ml], which converts OCaml strings to bytestrings.

    The other entry points have no theorem and cannot accept: [reprint]
    prints a file back in its dialect ([ImportUnified.reprint]),
    [detect_dialect] serves the shell's [--rocq]/[--lean], [bisect] locates
    the first declaration whose prefix the checker rejects, [explain] the
    first declaration that fails the round-trip check
    ([DialectSpec.first_mismatch_rocq], [first_mismatch_lean]), and
    [back_of] prints the back-translation of an accepted file.

    [Inputs.v] holds the test inputs and the extraction command. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config Kernames.
From MetaRocq.PCUIC Require Import PCUICGuard.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelEnvironment
  TemplateExportPipeline.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICUncheckedGuard TemplateDirectUnguardedGuard.
From MetaRocq.Export Require ExportJsonEnv LeanFormat LeanTranslate ImportUnified DialectSpec LeanStream.
Import LeanTranslate(import_result(..)).
Import ImportUnified(dialect(..), detect_dialect, import_env, reprint).
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlChar ExtrOCamlInt63
  ExtrOCamlFloats ExtrOCamlPString.

(** Compact trusted representation, preserving the two string constructors
    and their eliminator. The parser itself remains extracted Rocq code. *)
Extract Inductive bytestring.String.t => "Byte_string.t"
  [ "Byte_string.empty" "Byte_string.cons" ] "Byte_string.case".
Extract Constant bytestring.String.append => "Byte_string.append".
Extract Constant bytestring.String.eqb => "Byte_string.eqb".
Extract Constant bytestring.String.compare =>
  "(fun a b -> match Byte_string.compare a b with 0 -> Eq | n -> if n < 0 then Lt else Gt)".

(** ** The executable *)

(** The same guard pair as the arena extraction. Recursive-block shape is
    checked; termination and productivity remain unchecked. *)
Definition executable_guard : GuardChecker := accept_all_guard.
Definition executable_template_guard : TemplateGuardChecker :=
  direct_unguarded_template_guard.

(** The optimized reader has exactly the original entry point's result;
    the kernel checker and read-back validation are unchanged. *)
Definition streamed_main {gc : GuardChecker} {tgc : TemplateGuardChecker} (sprop : bool)
    (certificate : direct_kernel_environment_certificate sprop) (s : string)
    (h : defined (LeanStream.import_env_stream s)) : checker_outcome :=
  outcome_of_import sprop certificate s (value (LeanStream.import_env_stream s) h).

Theorem streamed_main_equiv {gc : GuardChecker} {tgc : TemplateGuardChecker}
    sprop certificate s h h' : streamed_main sprop certificate s h = unified_main sprop certificate s h'.
Proof.
  unfold streamed_main, unified_main. f_equal.
  apply value_cong. apply LeanStream.import_env_stream_spec.
Qed.

(** ** Bisection (diagnostics only)

    The declarations of [Σ] are newest first; [prefix Σ k] keeps the [k]
    oldest.  The binary search keeps a [lo] whose prefix is accepted (the
    empty one, at first) and a [hi] whose prefix is rejected (the whole
    environment), and returns the first rejected prefix length [k] with
    the name of its newest declaration. *)
Definition prefix (Σ : Ast.Env.global_env) (k : nat) : Ast.Env.global_env :=
  let ds := Σ.(Ast.Env.declarations) in
  {| Ast.Env.universes := Σ.(Ast.Env.universes);
     Ast.Env.declarations := skipn (#|ds| - k) ds;
     Ast.Env.retroknowledge := Σ.(Ast.Env.retroknowledge) |}.

Section Diagnostics.
Context {gc : GuardChecker} {tgc : TemplateGuardChecker} (sprop : bool)
  (certificate : direct_kernel_environment_certificate sprop).

Definition accepts (Σ : Ast.Env.global_env) : bool :=
  match check_template_kernel_environment sprop Σ certificate with
  | Some _ => true
  | None => false
  end.

Fixpoint bisect_search (Σ : Ast.Env.global_env) (steps lo hi : nat) : nat :=
  match steps with
  | 0 => hi
  | S steps =>
    if hi - lo <=? 1 then hi
    else
      let mid := Nat.div (lo + hi) 2 in
      if accepts (prefix Σ mid) then bisect_search Σ steps mid hi
      else bisect_search Σ steps lo mid
  end.

Definition bisect (s : string) (h : defined (import_env s)) : option (nat * string) :=
  match value (import_env s) h with
  | ImportOk Σ =>
    let ds := Σ.(Ast.Env.declarations) in
    if accepts Σ then None
    else
      let k := bisect_search Σ #|ds| 0 #|ds| in
      match nth_error ds (#|ds| - k) with
      | Some (kn, _) => Some (k, string_of_kername kn)
      | None => None
      end
  | _ => None
  end.

(** ** Explaining [CheckUnvalidated] (diagnostics only)

    The checker is run again as in [bisect], and the normal forms of the
    input and of the environment the checker returned are compared
    declaration by declaration ([DialectSpec.first_mismatch_rocq],
    [DialectSpec.first_mismatch_lean]): [(name, input, checked)] for the
    first that differs, or for Lean input the declaration that does not
    read back, [None] when they agree (or the input is not accepted). *)
Definition explain (s : string) (h : defined (import_env s)) :
    option (string * string * string) :=
  match value (import_env s) h with
  | ImportOk Σ =>
    match check_template_kernel_environment sprop Σ certificate with
    | Some Σt =>
      match ExportJsonEnv.parse_env s, LeanFormat.parse_lean s with
      | Some f, _ => DialectSpec.first_mismatch_rocq f Σt
      | None, Some f => DialectSpec.first_mismatch_lean f Σt
      | _, _ => None
      end
    | None => None
    end
  | _ => None
  end.

End Diagnostics.

(** ** The back-translation of an accepted file (diagnostics only)

    [back_of s out]: the read-back ([DialectSpec.back_d]) of the output
    [out] of an accepted input [s], printed in the dialect of [s] (for a
    Lean input, a lean4export 3.1 file).  [out] parses to the canonical
    form of the environment [Σt] the checker returned, and the read-back does not see
    the canonical form ([DialectSpec.back_d_canon]): this is the
    read-back of [Σt] that the round-trip check compared. *)
Definition back_of (s out : string) : option string :=
  match ImportUnified.detect_dialect s, ExportJsonEnv.parse_env out with
  | Some d, Some Σ =>
    let D := DialectSpec.spec_of d in
    match DialectSpec.parse_d D s with
    | Some f => option_map (DialectSpec.print_d D) (DialectSpec.back_d D f Σ)
    | None => None
    end
  | _, _ => None
  end.
