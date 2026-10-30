(* Distributed under the terms of the MIT license. *)
(** * The proved round trip of the [rocq4all] dialect

    The per-dialect statements of [DialectSpec] (header), for [rocq4all],
    where the imported environment is the parsed file [f]:

    - (R1) [check_template_kernel_environment_view]
      ([TemplateKernelView]): the checker returns [kernel_env_view f];
    - (R2) [rocq_roundtrip_proved]: on an admissible input
      ([rocq_admissible]: the checker's view leaves its constructors
      unchanged, [ctors_plain]), the read-back of the checked environment
      is the normal form of the input;
    - (R3) [rocq_decls_in]: on an admissible input, every declaration of
      the input is in the checked environment up to the erasure
      ([rocq_decl_in]); [rocq_decls_cover]: every declaration of the
      checked environment is one of the input ([rocq_entry]), on every
      accepted input; [rocq_decls_verbatim]: on an input whose types
      the view leaves unchanged ([types_plain]), every declaration of the
      input is in the checked environment with the same types
      ([rocq_decl_verbatim]);
    - (R4) the kernel of the normal form, [TemplateErase.norm_template_erased].

    On every accepted input, admissible or not,
    [rocq_named_erased]: the checked environment is the input up to the
    erasure once the references of constructors to their own block are
    named ([TemplateKernelViewErase.kernel_name_env]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelEnvironment
  TemplateKernelView TemplateKernelViewErase TemplateKernelViewExport.
From MetaRocq.Template Require Ast.
From MetaRocq.Export Require ExportJsonEnv TemplateContract TemplateErase DialectSpec.
Import ExportJsonEnv(exportable_env).
Import TemplateContract(norm_template).
Import TemplateErase(env_erased, decl_erased, norm_template_erased).
Import DialectSpec(back_rocq).

Set Default Goal Selector "!".

(** The side condition of the proved round trip, computed from the input
    alone. *)
Definition rocq_admissible (f : Ast.Env.global_env) : bool := ctors_plain f.

(** [Σt] contains the declaration [kd] up to the erasure. *)
Definition rocq_decl_in (Σt : Ast.Env.global_env) (kd : kername * Ast.Env.global_decl) : Prop :=
  exists d', In (kd.1, d') Σt.(Ast.Env.declarations) /\ decl_erased kd.2 d'.

(** The declaration [(k, d)] of the checked environment is one of the
    input [f]: [f] has a declaration of the name [k]. *)
Definition rocq_entry (f : Ast.Env.global_env) (k : kername) (d : Ast.Env.global_decl) : Prop :=
  exists d0, In (k, d0) f.(Ast.Env.declarations).

(** [Σt] contains the declaration [kd] with the same types
    ([kernel_same_types]: a constant's type, universes and relevance, an
    inductive block whole). *)
Definition rocq_decl_verbatim (Σt : Ast.Env.global_env) (kd : kername * Ast.Env.global_decl) : Prop :=
  exists d', In (kd.1, d') Σt.(Ast.Env.declarations) /\ kernel_same_types kd.2 d'.

(** The checked environment of a parsed file is exportable: it is the
    view of the input ([check_template_kernel_environment_view]), and the
    view preserves exportability ([kernel_env_view_exportable]).  (Not by
    [TemplateExportSupport.wf_trans_global_env_supported], which needs a
    retroknowledge without primitive types, and a parsed file may
    register them.) *)
Lemma rocq_checked_exportable_of_view f Σt :
  exportable_env f = true ->
  (Σt = kernel_env_view f /\ kernel_env_ok f) -> exportable_env Σt = true.
Proof.
  intros hf hcheck. destruct hcheck as [-> _].
  exact (kernel_env_view_exportable f hf).
Qed.

Lemma rocq_checked_exportable {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop f certificate Σt :
  exportable_env f = true ->
  check_template_kernel_environment sprop f certificate = Some Σt -> exportable_env Σt = true.
Proof. intros; eapply rocq_checked_exportable_of_view; eauto using check_template_kernel_environment_view. Qed.

Lemma rocq_view_norm_of_view f Σt :
  rocq_admissible f = true -> (Σt = kernel_env_view f /\ kernel_env_ok f) ->
  norm_template Σt = norm_template f.
Proof.
  intros adm hcheck. destruct hcheck as [-> ok].
  unfold norm_template. now rewrite (kernel_view_ctors_norm f ok adm).
Qed.

Lemma rocq_view_norm {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop f certificate Σt :
  rocq_admissible f = true -> check_template_kernel_environment sprop f certificate = Some Σt ->
  norm_template Σt = norm_template f.
Proof. intros; eapply rocq_view_norm_of_view; eauto using check_template_kernel_environment_view. Qed.

(** (R2) *)
Theorem rocq_roundtrip_proved_of_view f Σt :
  exportable_env f = true ->
  rocq_admissible f = true -> (Σt = kernel_env_view f /\ kernel_env_ok f) ->
  back_rocq f Σt = Some (norm_template f).
Proof.
  intros hf adm hcheck. unfold back_rocq. rewrite (rocq_checked_exportable_of_view f Σt hf hcheck).
  now rewrite (rocq_view_norm_of_view f Σt adm hcheck).
Qed.

Theorem rocq_roundtrip_proved {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop f certificate Σt :
  exportable_env f = true ->
  rocq_admissible f = true -> check_template_kernel_environment sprop f certificate = Some Σt ->
  back_rocq f Σt = Some (norm_template f).
Proof. intros; eapply rocq_roundtrip_proved_of_view; eauto using check_template_kernel_environment_view. Qed.

Lemma rocq_erased_of_view f Σt :
  exportable_env f = true -> rocq_admissible f = true ->
  (Σt = kernel_env_view f /\ kernel_env_ok f) -> env_erased f Σt.
Proof.
  intros hf adm hcheck. apply norm_template_erased;
    [exact hf|exact (rocq_checked_exportable_of_view f Σt hf hcheck)|].
  symmetry. exact (rocq_view_norm_of_view f Σt adm hcheck).
Qed.

Lemma rocq_erased {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop f certificate Σt :
  exportable_env f = true -> rocq_admissible f = true ->
  check_template_kernel_environment sprop f certificate = Some Σt -> env_erased f Σt.
Proof. intros; eapply rocq_erased_of_view; eauto using check_template_kernel_environment_view. Qed.

Lemma Forall2_In_left {A B} (R : A -> B -> Prop) l l' a :
  Forall2 R l l' -> In a l -> exists b, In b l' /\ R a b.
Proof.
  induction 1 as [|x y l l' r _ ih]; [intros []|]. intros [<-|i].
  - exists y. split; [now left|exact r].
  - destruct (ih i) as [b [ib rb]]. exists b. split; [now right|exact rb].
Qed.

Lemma Forall2_In_right {A B} (R : A -> B -> Prop) l l' b :
  Forall2 R l l' -> In b l' -> exists a, In a l /\ R a b.
Proof.
  induction 1 as [|x y l l' r _ ih]; [intros []|]. intros [<-|i].
  - exists x. split; [now left|exact r].
  - destruct (ih i) as [a [ia ra]]. exists a. split; [now right|exact ra].
Qed.

(** (R3) *)
Theorem rocq_decls_in_of_view f Σt :
  exportable_env f = true -> rocq_admissible f = true ->
  (Σt = kernel_env_view f /\ kernel_env_ok f) ->
  forall kd, In kd f.(Ast.Env.declarations) -> rocq_decl_in Σt kd.
Proof.
  intros hf adm hcheck kd i.
  destruct (rocq_erased_of_view f Σt hf adm hcheck) as (_ & _ & hdecls & _).
  destruct (Forall2_In_left _ _ _ _ hdecls i) as [[kn d'] [i' [e r]]].
  exists d'. cbn in e. rewrite e. split; [exact i'|exact r].
Qed.

Theorem rocq_decls_in {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop f certificate Σt :
  exportable_env f = true -> rocq_admissible f = true ->
  check_template_kernel_environment sprop f certificate = Some Σt ->
  forall kd, In kd f.(Ast.Env.declarations) -> rocq_decl_in Σt kd.
Proof. intros; eapply rocq_decls_in_of_view; eauto using check_template_kernel_environment_view. Qed.

Lemma kernel_decls_view_names univs retro decls :
  map fst (kernel_decls_view univs retro decls) = map fst decls.
Proof. induction decls as [|[kn d] decls ih]; cbn; [reflexivity|]. now rewrite ih. Qed.

Theorem rocq_decls_cover_of_view f Σt :
  (Σt = kernel_env_view f /\ kernel_env_ok f) ->
  forall k d, In (k, d) Σt.(Ast.Env.declarations) -> rocq_entry f k d.
Proof.
  intros hcheck k d' i. destruct hcheck as [-> _].
  cbn in i. apply (in_map fst) in i. rewrite kernel_decls_view_names in i.
  apply in_map_iff in i as [[kn d] [e i]]. exists d. cbn in e. now subst.
Qed.

Theorem rocq_decls_cover {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop f certificate Σt :
  check_template_kernel_environment sprop f certificate = Some Σt ->
  forall k d, In (k, d) Σt.(Ast.Env.declarations) -> rocq_entry f k d.
Proof. intros; eapply rocq_decls_cover_of_view; eauto using check_template_kernel_environment_view. Qed.

Theorem rocq_decls_verbatim_of_view f Σt :
  types_plain f = true -> (Σt = kernel_env_view f /\ kernel_env_ok f) ->
  forall kd, In kd f.(Ast.Env.declarations) -> rocq_decl_verbatim Σt kd.
Proof.
  intros plain hcheck kd i. destruct hcheck as [-> _].
  destruct (kernel_view_plain f plain) as (_ & _ & hdecls).
  destruct (Forall2_In_left _ _ _ _ hdecls i) as [[kn d'] [i' [e r]]].
  exists d'. cbn in e. rewrite <- e. split; [exact i'|exact r].
Qed.

Theorem rocq_decls_verbatim {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop f certificate Σt :
  types_plain f = true -> check_template_kernel_environment sprop f certificate = Some Σt ->
  forall kd, In kd f.(Ast.Env.declarations) -> rocq_decl_verbatim Σt kd.
Proof. intros; eapply rocq_decls_verbatim_of_view; eauto using check_template_kernel_environment_view. Qed.

(** On every accepted input. *)
Theorem rocq_named_erased_of_view f Σt :
  exportable_env f = true -> (Σt = kernel_env_view f /\ kernel_env_ok f) ->
  env_erased (kernel_name_env f) (kernel_name_env Σt).
Proof.
  intros hf hcheck. pose proof (rocq_checked_exportable_of_view f Σt hf hcheck) as hΣt.
  destruct hcheck as [-> ok].
  exact (kernel_view_named_env_erased f hf hΣt ok).
Qed.

Theorem rocq_named_erased {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop f certificate Σt :
  exportable_env f = true -> check_template_kernel_environment sprop f certificate = Some Σt ->
  env_erased (kernel_name_env f) (kernel_name_env Σt).
Proof. intros; eapply rocq_named_erased_of_view; eauto using check_template_kernel_environment_view. Qed.

Lemma rocq_types_admissible f : types_plain f = true -> rocq_admissible f = true.
Proof. exact (kernel_types_ctors_plain f). Qed.
