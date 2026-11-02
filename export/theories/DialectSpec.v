(* Distributed under the terms of the MIT license. *)
(** * Dialect specifications and the round-trip comparison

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

    What the two normal forms forget is part of the specification:
    [equiv_d] is exactly what [norm_d] identifies ([norm_kernel_d],
    [norm_d f = norm_d f' <-> equiv_d f f'] on well-formed files), and
    [back_equiv_d] is what the read-back of one input does not tell apart
    ([back_inj_d]: two environments read back as the same file are
    [back_equiv_d]).  The laws do not make a dialect honest by
    themselves: a constant [norm_d] satisfies [norm_kernel_d] with
    [equiv_d := fun _ _ => True].  They make the two relations the place
    to read what a passed check means, and [rocq_spec] and [lean_spec]
    give them non-trivial content: for [rocq4all] the relation is
    [TemplateErase.env_erased], a stated syntactic erasure (casts,
    [pinvert], eta-expanded inductive heads, universe sets as sets), on
    both sides; for Lean, [back_equiv_d] is [lean_back_equiv], the
    injectivity of the read-back up to [LeanBackInj.erase_decl], and
    [equiv_d] is [LeanEquiv.lean_equiv], a stated equivalence of Lean
    declarations (names that render alike, levels of equal value,
    literals as [Nat.succ] chains, eta-expanded heads, order of
    declarations, recursors and rules, binder names of constructor
    parameters, the theorem flag).

    The read-back is well formed and canonical ([back_wf_d],
    [back_canon_d]), so [back_agrees_d D f Σt], which compares, as printed
    files, the read-back of [Σt] with the normal form of the input [f],
    decides [back_d f Σt = Some (norm_d f)] ([back_agrees_d_spec]), and
    two environments that agree with one input are [back_equiv_d]
    ([back_agrees_d_inj]).  The tests compute it on fixtures; the
    pipeline does not run it.

    [rocq_spec] is the [rocq4all] dialect: [canon_env] is the parser's
    canonical form, [norm_template] ([TemplateContract]) the comparison
    normal form, and the read-back is [norm_template] of an exportable
    environment ([back_rocq]; it does not look at the input), so it is
    the environment up to the erasure ([rocq_back_erased]) and injective
    up to it ([rocq_back_inj]).

    [lean_spec] is the dialect of Lean exports (lean4export 3.1,
    [LeanFormat]): the parser has no canonical form of its own (it reads
    a printed file back exactly), the comparison normal form is
    [LeanNorm.norm_lean], and the read-back is [LeanBack.back_lean],
    which checks the declarations of the checked environment at other
    sort masks against the input's.  [spec_of] gives the specification
    of a dialect; [parse_spec_of], a file parsed in a dialect is detected
    as that dialect; [back_d_canon], the read-back does not depend on the
    parser's canonical form of the checked environment (so that it can
    be computed from the printed output); [lean_back_agrees_normal_form],
    a Lean input whose read-back agrees has a normal form.

    The statements about a checked input speak about the checker, so
    they are stated in [safechecker]
    ([TemplateNestedExportPipeline.run_unified_roundtrip], with the instances
    [run_unified_roundtrip_rocq] and [run_unified_roundtrip_lean]); their clauses
    (R1) to (R4) are tabulated in export/FORMAT.md section 15.

    [first_mismatch_rocq] and [first_mismatch_lean] (diagnostics, no
    theorem) locate the first declaration whose normal forms print
    differently. *)
From Stdlib Require Import List NArith.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJsonCodec ExportJsonEnv TemplateContract TemplateErase LeanAst LeanQuotient
  LeanFormat LeanTranslate LeanNorm LeanBack LeanErase LeanBackInj LeanEquiv ImportUnified.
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
  (** What [norm_d] identifies, and what [back_d] does not tell apart. *)
  equiv_d : F -> F -> Prop;
  back_equiv_d : global_env -> global_env -> Prop;
  parse_wf_d : forall s f, parse_d s = Some f -> wf_d f = true;
  parse_print_d : forall f, wf_d f = true -> parse_d (print_d f) = Some (canon_d f);
  canon_idem_d : forall f, canon_d (canon_d f) = canon_d f;
  print_canon_d : forall f, print_d (canon_d f) = print_d f;
  norm_wf_d : forall f, wf_d f = true -> wf_d (norm_d f) = true;
  norm_canon_d : forall f, wf_d f = true -> canon_d (norm_d f) = norm_d f;
  norm_kernel_d : forall f f', wf_d f = true -> wf_d f' = true -> (norm_d f = norm_d f' <-> equiv_d f f');
  back_wf_d : forall f Σ g, back_d f Σ = Some g -> wf_d g = true;
  back_canon_d : forall f Σ g, back_d f Σ = Some g -> canon_d g = g;
  back_inj_d : forall f Σ Σ' g, back_d f Σ = Some g -> back_d f Σ' = Some g -> back_equiv_d Σ Σ' }.

Definition back_agrees_d (D : dialect_spec) (f : F D) (Σt : global_env) : bool :=
  match back_d D f Σt with
  | Some g => String.eqb (print_d D g) (print_d D (norm_d D f))
  | None => false
  end.

(** Agreement: the read-back of [Σt] is the normal form of the input. *)
Theorem back_agrees_d_spec D f Σt :
  wf_d D f = true -> back_agrees_d D f Σt = true -> back_d D f Σt = Some (norm_d D f).
Proof.
  intros hwf. unfold back_agrees_d. destruct (back_d D f Σt) as [g|] eqn:hb; [|discriminate].
  intros e. apply string_eqb_spec in e. f_equal.
  pose proof (parse_print_d D _ (back_wf_d D _ _ _ hb)) as p.
  rewrite (back_canon_d D _ _ _ hb), e, (parse_print_d D _ (norm_wf_d D f hwf)), (norm_canon_d D f hwf) in p.
  congruence.
Qed.

(** Two environments that agree with one input. *)
Theorem back_agrees_d_inj D f Σ Σ' :
  wf_d D f = true -> back_agrees_d D f Σ = true -> back_agrees_d D f Σ' = true -> back_equiv_d D Σ Σ'.
Proof.
  intros hwf h h'. exact (back_inj_d D f Σ Σ' _ (back_agrees_d_spec D f Σ hwf h) (back_agrees_d_spec D f Σ' hwf h')).
Qed.

(** ** The [rocq4all] dialect *)

(** The read-back: the normal form of an exportable environment. *)
Definition back_rocq (_ : global_env) (Σ : global_env) : option global_env :=
  if exportable_env Σ then Some (norm_template Σ) else None.

Lemma back_rocq_inv f Σ g : back_rocq f Σ = Some g -> exportable_env Σ = true /\ g = norm_template Σ.
Proof. unfold back_rocq. destruct exportable_env; [intros [= <-]; auto|discriminate]. Qed.

Lemma back_rocq_wf f Σ g : back_rocq f Σ = Some g -> exportable_env g = true.
Proof. intros h. destruct (back_rocq_inv _ _ _ h) as [he ->]. now apply norm_template_exportable. Qed.

Lemma back_rocq_canon f Σ g : back_rocq f Σ = Some g -> canon_env g = g.
Proof. intros h. destruct (back_rocq_inv _ _ _ h) as [_ ->]. apply canon_norm_template. Qed.

(** The read-back is the environment up to the erasure. *)
Theorem rocq_back_erased f Σ g : back_rocq f Σ = Some g -> env_erased Σ g.
Proof.
  intros h. destruct (back_rocq_inv _ _ _ h) as [he ->].
  apply norm_template_erased; [exact he|now apply norm_template_exportable|].
  symmetry. now apply norm_template_idem.
Qed.

(** Two environments read back as one are equal up to the erasure. *)
Theorem rocq_back_inj f Σ Σ' g : back_rocq f Σ = Some g -> back_rocq f Σ' = Some g -> env_erased Σ Σ'.
Proof.
  intros h h'. destruct (back_rocq_inv _ _ _ h) as [he ->]. destruct (back_rocq_inv _ _ _ h') as [he' e].
  now apply norm_template_erased.
Qed.

Definition rocq_spec : dialect_spec := {|
  F := global_env;
  parse_d := parse_env;
  print_d := print_env;
  wf_d := exportable_env;
  canon_d := canon_env;
  norm_d := norm_template;
  back_d := back_rocq;
  equiv_d := env_erased;
  back_equiv_d := env_erased;
  parse_wf_d := parse_env_exportable;
  parse_print_d := parse_print_env_canon;
  canon_idem_d := canon_env_idem;
  print_canon_d := print_env_canon;
  norm_wf_d := norm_template_exportable;
  norm_canon_d := fun f _ => canon_norm_template f;
  norm_kernel_d := norm_template_erased;
  back_wf_d := back_rocq_wf;
  back_canon_d := back_rocq_canon;
  back_inj_d := rocq_back_inj |}.

(** ** Lean exports *)

(** What the Lean read-back of one input does not tell apart
    ([LeanBackInj.lean_back_inj], [lean_back_cover] in both directions):
    declarations of the same name after [canon_kn] (other than the
    quotient primitives and the constructor-parameter certificates) are
    read at the same universe parameters and mask and are equal up to
    [erase_decl]; every declaration at mask 0 whose kernel name decodes,
    other than a quotient primitive, has one of its name in the other. *)
Definition lean_back_equiv (Σ Σ' : global_env) : Prop :=
  (forall k d k' d',
    In (k, d) (declarations (norm_template Σ)) -> In (k', d') (declarations (norm_template Σ')) ->
    canon_kn k = canon_kn k' ->
    is_ctor_params_cert k = false -> is_ctor_params_cert k' = false -> quot_fixed k = false -> quot_fixed k' = false ->
    exists be, decl_env (benv_of (norm_template Σ)) k d = Some be /\
      decl_env (benv_of (norm_template Σ')) k' d' = Some be /\ names_unique (be_names be) = true /\
      decl_equiv (erase_decl (benv_of (norm_template Σ)) be k d) (erase_decl (benv_of (norm_template Σ')) be k' d')) /\
  (forall k d n r, In (k, d) (declarations (norm_template Σ)) -> decode_kn k = Some (n, 0%N, r) ->
    quot_fixed k = false ->
    exists k' d', In (k', d') (declarations (norm_template Σ')) /\ canon_kn k = canon_kn k') /\
  (forall k' d' n r, In (k', d') (declarations (norm_template Σ')) -> decode_kn k' = Some (n, 0%N, r) ->
    quot_fixed k' = false ->
    exists k d, In (k, d) (declarations (norm_template Σ)) /\ canon_kn k' = canon_kn k).

Theorem lean_back_equiv_of f Σ Σ' g :
  back_lean f Σ = Some g -> back_lean f Σ' = Some g -> lean_back_equiv Σ Σ'.
Proof.
  intros h h'. split; [|split].
  - exact (lean_back_inj f Σ Σ' g h h').
  - exact (lean_back_cover f Σ Σ' g h h').
  - exact (lean_back_cover f Σ' Σ g h' h).
Qed.

Lemma back_lean_wf f Σ g : back_lean f Σ = Some g -> lean_wf g = true.
Proof.
  unfold back_lean. destruct (resolve f) as [ds| |]; try discriminate.
  destruct (canon_x ds); [|discriminate]. destruct (back_x ds (norm_template Σ)); [|discriminate].
  destruct list_eqb; [|discriminate]. intros [= <-]. apply lfile_of_wf.
Qed.

Definition lean_spec : dialect_spec := {|
  F := lfile;
  parse_d := parse_lean;
  print_d := print_lean;
  wf_d := lean_wf;
  canon_d := fun f => f;
  norm_d := norm_lean;
  back_d := back_lean;
  equiv_d := lean_equiv;
  back_equiv_d := lean_back_equiv;
  parse_wf_d := parse_lean_wf;
  parse_print_d := parse_print_lean;
  canon_idem_d := fun _ => eq_refl;
  print_canon_d := fun _ => eq_refl;
  norm_wf_d := norm_lean_wf;
  norm_canon_d := fun _ _ => eq_refl;
  norm_kernel_d := fun f f' _ _ => norm_lean_equiv f f';
  back_wf_d := back_lean_wf;
  back_canon_d := fun _ _ _ _ => eq_refl;
  back_inj_d := lean_back_equiv_of |}.

(** ** The dialects of [ImportUnified] *)

Definition spec_of (d : dialect) : dialect_spec :=
  match d with
  | DRocq => rocq_spec
  | DLean => lean_spec
  end.

Theorem parse_spec_of d s f : parse_d (spec_of d) s = Some f -> detect_dialect s = Some d.
Proof. destruct d; cbn; [apply detect_rocq|apply detect_lean]. Qed.

Theorem back_d_canon d f Σ : back_d (spec_of d) f (canon_env Σ) = back_d (spec_of d) f Σ.
Proof.
  destruct d; cbn; [unfold back_rocq; rewrite exportable_env_canon|unfold back_lean];
    now rewrite norm_template_canon.
Qed.

(** A Lean input whose read-back agrees has a normal form: when [resolve] or
    [canon_x] fails, [norm_lean] is [no_normal_form], which no read-back
    prints as ([print_no_normal_form]). *)
Theorem lean_back_agrees_normal_form f Σ :
  back_agrees_d lean_spec f Σ = true ->
  exists ds xs, resolve f = IOk ds /\ canon_x ds = Some xs /\ norm_lean f = lfile_of xs.
Proof.
  unfold back_agrees_d. cbn [back_d lean_spec print_d norm_d]. unfold back_lean.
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
