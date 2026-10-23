(* Distributed under the terms of the MIT license. *)
(** * Dialect specifications and the round-trip check

    A dialect is a file format with a parser, a printer and two normal
    forms ([dialect_spec]):

    - [canon_d], the parser's canonical form: a well-formed [f] prints and
      parses back to [canon_d f] ([parse_print_d]), and [canon_d] neither
      changes the printed file nor itself;
    - [norm_d], the normal form under which input and output are compared:
      it keeps well-formedness and is already canonical.

    [back_d f] reads a checked Template environment back in the dialect;
    it may consult the input [f] (the Lean dialect checks the
    specialisations of a declaration at other sort masks against the
    input's declaration), but what it returns is then compared with the
    normal form of [f].
    [validate_d D f Σt] compares, as printed files, the read-back of [Σt]
    with the normal form of the input [f]; [validate_d_spec] states what a
    successful check means: the printed read-back is the printed normal
    form of the input, and it parses to that normal form.

    [rocq_spec] is the [rocq4all] dialect: [canon_env] is the parser's
    canonical form, [norm_template] ([TemplateContract]) the comparison
    normal form, and the read-back is [norm_template] itself (it does not
    look at the input), which is honest by [rocq_back_inj].

    [lean_spec] is the dialect of Lean exports (lean4export 3.1,
    [LeanFormat]): the parser has no canonical form of its own (it reads
    a printed file back exactly), the comparison normal form is
    [LeanNorm.norm_lean], and the read-back is [LeanBack.back_lean],
    which checks the declarations of the checked environment at other
    sort masks against the input's.  [spec_of] gives the specification
    of a dialect; [parse_spec_of], a file parsed in a dialect is detected
    as that dialect; [back_d_canon], the read-back does not depend on the
    parser's canonical form of the checked environment (so that it can
    be computed from the printed output); [lean_validated_normal_form],
    a Lean input that validates has a normal form.

    [first_mismatch_rocq] and [first_mismatch_lean] (diagnostics, no
    theorem) locate the first declaration whose normal forms print
    differently. *)
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJsonCodec ExportJsonEnv TemplateContract LeanAst LeanQuotient LeanFormat
  LeanTranslate LeanNorm LeanBack ImportUnified.
Import ListNotations.
Local Open Scope bs_scope.

Set Default Goal Selector "!".

(** ** Dialects *)

Record dialect_spec := {
  F : Type;
  parse_d : string -> option F;
  print_d : F -> string;
  wf_d : F -> bool;
  canon_d : F -> F;
  norm_d : F -> F;
  back_d : F -> global_env -> option F;
  parse_wf_d : forall s f, parse_d s = Some f -> wf_d f = true;
  parse_print_d : forall f, wf_d f = true -> parse_d (print_d f) = Some (canon_d f);
  canon_idem_d : forall f, canon_d (canon_d f) = canon_d f;
  print_canon_d : forall f, print_d (canon_d f) = print_d f;
  norm_wf_d : forall f, wf_d f = true -> wf_d (norm_d f) = true;
  norm_canon_d : forall f, wf_d f = true -> canon_d (norm_d f) = norm_d f }.

Definition validate_d (D : dialect_spec) (f : F D) (Σt : global_env) : bool :=
  match back_d D f Σt with
  | Some g => String.eqb (print_d D g) (print_d D (norm_d D f))
  | None => false
  end.

Theorem validate_d_spec D f Σt :
  wf_d D f = true -> validate_d D f Σt = true ->
  exists g, back_d D f Σt = Some g /\ print_d D g = print_d D (norm_d D f) /\
    parse_d D (print_d D g) = Some (norm_d D f).
Proof.
  intros hwf. unfold validate_d. destruct (back_d D f Σt) as [g|]; [|discriminate].
  intros e. apply string_eqb_spec in e. exists g. split; [reflexivity|]. split; [exact e|].
  rewrite e, (parse_print_d D _ (norm_wf_d D f hwf)). f_equal. exact (norm_canon_d D f hwf).
Qed.

(** ** The [rocq4all] dialect *)

Definition rocq_spec : dialect_spec := {|
  F := global_env;
  parse_d := parse_env;
  print_d := print_env;
  wf_d := exportable_env;
  canon_d := canon_env;
  norm_d := norm_template;
  back_d := fun _ Σ => Some (norm_template Σ);
  parse_wf_d := parse_env_exportable;
  parse_print_d := parse_print_env_canon;
  canon_idem_d := canon_env_idem;
  print_canon_d := print_env_canon;
  norm_wf_d := norm_template_exportable;
  norm_canon_d := fun f _ => canon_norm_template f |}.

(** The read-back of the Rocq dialect determines the checked environment
    up to its normal form. *)
Theorem rocq_back_inj f f' Σ Σ' g :
  back_d rocq_spec f Σ = Some g -> back_d rocq_spec f' Σ' = Some g -> norm_template Σ = norm_template Σ'.
Proof. cbn. congruence. Qed.

(** ** Lean exports *)

Definition lean_spec : dialect_spec := {|
  F := lfile;
  parse_d := parse_lean;
  print_d := print_lean;
  wf_d := lean_wf;
  canon_d := fun f => f;
  norm_d := norm_lean;
  back_d := back_lean;
  parse_wf_d := parse_lean_wf;
  parse_print_d := parse_print_lean;
  canon_idem_d := fun _ => eq_refl;
  print_canon_d := fun _ => eq_refl;
  norm_wf_d := norm_lean_wf;
  norm_canon_d := fun _ _ => eq_refl |}.

(** ** The dialects of [ImportUnified] *)

Definition spec_of (d : dialect) : dialect_spec :=
  match d with
  | DRocq => rocq_spec
  | DLean => lean_spec
  end.

Theorem parse_spec_of d s f : parse_d (spec_of d) s = Some f -> detect_dialect s = Some d.
Proof. destruct d; cbn; [apply detect_rocq|apply detect_lean]. Qed.

Theorem back_d_canon d f Σ : back_d (spec_of d) f (canon_env Σ) = back_d (spec_of d) f Σ.
Proof. destruct d; cbn; [|unfold back_lean]; now rewrite norm_template_canon. Qed.

(** A Lean input that validates has a normal form: when [resolve] or
    [canon_x] fails, [norm_lean] is [no_normal_form], which no read-back
    prints as ([print_no_normal_form]). *)
Theorem lean_validated_normal_form f Σ :
  validate_d lean_spec f Σ = true ->
  exists ds xs, resolve f = IOk ds /\ canon_x ds = Some xs /\ norm_lean f = lfile_of xs.
Proof.
  unfold validate_d. cbn [back_d lean_spec print_d norm_d]. unfold back_lean.
  destruct (resolve f) as [ds| |] eqn:hr; [|discriminate..].
  destruct (canon_x ds) as [xs|]; [|discriminate].
  destruct (back_x ds (norm_template Σ)) as [ys|]; [|discriminate].
  destruct (list_eqb xdecl_eqb ys xs); [|discriminate].
  intros e. apply string_eqb_spec in e. rewrite <- hr. exact (norm_lean_print f ys e).
Qed.

(** ** Explaining a failed check (diagnostics)

    Every declaration of the two normal forms, as the file that prints
    it alone in its environment; the first that differs, oldest first, is
    reported with both files.  A difference in the header (universes,
    retroknowledge) is reported as ["header"]. *)

Definition single (Σ : global_env) (kd : kername * global_decl) : global_env :=
  {| universes := Σ.(universes); declarations := [kd]; retroknowledge := Σ.(retroknowledge) |}.

Definition print_decl_line (Σ : global_env) (kd : kername * global_decl) : string :=
  print_env (single Σ kd).

Definition header_only (Σ : global_env) : global_env :=
  {| universes := Σ.(universes); declarations := []; retroknowledge := Σ.(retroknowledge) |}.

Fixpoint first_mismatch (Σ Σ' : global_env) (ds ds' : global_declarations) :
    option (string * string * string) :=
  match ds, ds' with
  | [], [] => None
  | kd :: ds, kd' :: ds' =>
    let l := print_decl_line Σ kd in
    let l' := print_decl_line Σ' kd' in
    if String.eqb (string_of_kername (fst kd)) (string_of_kername (fst kd')) && String.eqb l l'
    then first_mismatch Σ Σ' ds ds'
    else Some (string_of_kername (fst kd), l, l')
  | kd :: _, [] => Some (string_of_kername (fst kd), print_decl_line Σ kd, "<missing>")
  | [], kd' :: _ => Some (string_of_kername (fst kd'), "<missing>", print_decl_line Σ' kd')
  end.

(** [(name, input, checked)] for the input [f] and the checked [Σt]. *)
Definition first_mismatch_rocq (f Σt : global_env) : option (string * string * string) :=
  let nf := norm_template f in
  let nt := norm_template Σt in
  let hf := print_env (header_only nf) in
  let ht := print_env (header_only nt) in
  if String.eqb hf ht then
    first_mismatch nf nt (List.rev nf.(declarations)) (List.rev nt.(declarations))
  else Some ("header", hf, ht).

(** [(name, input, checked)] for the Lean input [f] and the checked
    [Σt], as lines: that the input has no normal form (and why,
    [canon_x_explain]), or why the
    back-translation fails, or the first declaration (in the order of the
    normal form) whose normal forms differ, by [print_xdecl]. *)
Definition first_mismatch_lean (f : lfile) (Σt : global_env) : option (string * string * string) :=
  let line := fun s => s ^ String.String "010"%byte String.EmptyString in
  match resolve f with
  | IOk ds =>
    match canon_x ds with
    | None => Some ("input", line ("no normal form: " ^ canon_x_explain ds), line "(not compared)")
    | Some xs =>
      match back_x_explain ds (norm_template Σt) with
      | inl msg => Some ("back-translation", line "(not compared)", line msg)
      | inr bs =>
        let keys := List.app (map xdecl_key xs)
          (filter (fun k => negb (existsb (String.eqb k) (map xdecl_key xs))) (map xdecl_key bs)) in
        let pr := fun ys k => match find (fun d => String.eqb (xdecl_key d) k) ys with
          | Some d => print_xdecl d
          | None => "<missing>"
          end in
        match find (fun k => negb (String.eqb (pr xs k) (pr bs k))) keys with
        | Some k => Some (k, line (pr xs k), line (pr bs k))
        | None => None
        end
      end
    end
  | _ => Some ("input", line "resolve fails", line "(not compared)")
  end.
