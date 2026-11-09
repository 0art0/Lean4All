(* Distributed under the terms of the MIT license. *)
(** * The proved round trip of the [rocq4all] dialect

    The per-dialect statements of [DialectSpec] (header), for [rocq4all],
    where the imported environment is the parsed file [f]:

    - (R1) [run_template_nested_kernel_environment_view]
      ([TemplateKernelView]): the checker returns an environment related
      to [f] by [kernel_env_rel] (note 74), which is [kernel_env_view f]
      but for the bodies of the constants checked by the Cumul fallback
      (note 69), each an eta expansion of the viewed body
      ([TemplateKernelEtaView.kernel_env_rel_view]);
    - (R2) [rocq_roundtrip_proved]: on an admissible input
      ([rocq_admissible]: the checker's view leaves its constructors
      unchanged, [ctors_plain]), the read-back of the checked environment
      is the normal form of the input up to eta at the bodies of fallback
      constants ([env_body_rel (norm_rel eta_rel)]);
    - (R3) [rocq_decls_in]: on an admissible input, every declaration of
      the input is in the checked environment up to the erasure and, at a
      fallback constant, eta ([rocq_decl_in_eta]); [rocq_decls_cover]: every
      declaration of the checked environment is one of the input
      ([rocq_entry]), on every accepted input; [rocq_decls_verbatim]: on
      an input whose types the view leaves unchanged ([types_plain]),
      every declaration of the input is in the checked environment with
      the same types ([rocq_decl_verbatim]);
    - (R4) the kernel of the normal form, [TemplateErase.norm_template_erased].

    On every accepted input, admissible or not,
    [rocq_named_erased]: the view of the input is the input up to the
    erasure once the references of constructors to their own block are
    named ([TemplateKernelViewErase.kernel_name_env]), and the checked
    environment is the view up to eta at fallback constant bodies. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelEnvironment
  TemplateNestedKernelEnvironment TemplateNestedKernelView
  TemplateKernelView TemplateKernelViewErase TemplateKernelViewExport TemplateKernelEtaExport
  TemplateKernelEtaView.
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

(** [Σt] contains the declaration [kd] up to the erasure and, at a
    constant checked by the Cumul fallback, up to eta at its body. *)
Definition rocq_decl_in_eta (Σt : Ast.Env.global_env) (kd : kername * Ast.Env.global_decl) : Prop :=
  exists d' d'', In (kd.1, d'') Σt.(Ast.Env.declarations) /\ decl_erased kd.2 d' /\ decl_body_rel eta_rel d' d''.

(** The declaration [(k, d)] of the checked environment is one of the
    input [f]: [f] has a declaration of the name [k]. *)
Definition rocq_entry (f : Ast.Env.global_env) (k : kername) (d : Ast.Env.global_decl) : Prop :=
  exists d0, In (k, d0) f.(Ast.Env.declarations).

(** [Σt] contains the declaration [kd] with the same types
    ([kernel_same_types]: a constant's type, universes and relevance, an
    inductive block whole). *)
Definition rocq_decl_verbatim (Σt : Ast.Env.global_env) (kd : kername * Ast.Env.global_decl) : Prop :=
  exists d', In (kd.1, d') Σt.(Ast.Env.declarations) /\ kernel_same_types kd.2 d'.

Local Notation checked f Σt := (kernel_env_rel f Σt /\ kernel_env_ok f).

(** The checked environment of a parsed file is exportable: the view
    preserves exportability, and so does the Cumul fallback
    ([kernel_env_rel_exportable]).  (Not by
    [TemplateExportSupport.wf_trans_global_env_supported], which needs a
    retroknowledge without primitive types, and a parsed file may
    register them.) *)
Lemma rocq_checked_exportable_of_rel f Σt :
  exportable_env f = true -> checked f Σt -> exportable_env Σt = true.
Proof. intros hf [rel _]. exact (kernel_env_rel_exportable f Σt rel hf). Qed.

Lemma rocq_checked_exportable {tgc : TemplateGuardChecker} sprop f Σt :
  exportable_env f = true ->
  run_template_nested_kernel_environment sprop f ↦ Some Σt -> exportable_env Σt = true.
Proof. intros; eapply rocq_checked_exportable_of_rel; eauto using run_template_nested_kernel_environment_view. Qed.

Lemma rocq_view_norm f :
  rocq_admissible f = true -> kernel_env_ok f -> norm_template (kernel_env_view f) = norm_template f.
Proof. intros adm ok. unfold norm_template. now rewrite (kernel_view_ctors_norm f ok adm). Qed.

(** (R2) *)
Theorem rocq_roundtrip_proved_of_rel f Σt :
  exportable_env f = true ->
  rocq_admissible f = true -> checked f Σt ->
  exists g, back_rocq f Σt = Some g /\ env_body_rel (norm_rel eta_rel) (norm_template f) g.
Proof.
  intros hf adm hcheck. exists (norm_template Σt). unfold back_rocq.
  rewrite (rocq_checked_exportable_of_rel f Σt hf hcheck). split; [reflexivity|].
  destruct hcheck as [rel ok]. rewrite <- (rocq_view_norm f adm ok).
  exact (norm_template_body_rel _ _ _ (kernel_env_rel_view f Σt rel)).
Qed.

Theorem rocq_roundtrip_proved {tgc : TemplateGuardChecker} sprop f Σt :
  exportable_env f = true ->
  rocq_admissible f = true -> run_template_nested_kernel_environment sprop f ↦ Some Σt ->
  exists g, back_rocq f Σt = Some g /\ env_body_rel (norm_rel eta_rel) (norm_template f) g.
Proof. intros; eapply rocq_roundtrip_proved_of_rel; eauto using run_template_nested_kernel_environment_view. Qed.

(** The view of an admissible input is the input up to the erasure, and
    the checked environment is the view up to eta at fallback constants. *)
Lemma rocq_erased_of_rel f Σt :
  exportable_env f = true -> rocq_admissible f = true -> checked f Σt ->
  env_erased f (kernel_env_view f) /\ env_body_rel eta_rel (kernel_env_view f) Σt.
Proof.
  intros hf adm [rel ok]. split; [|exact (kernel_env_rel_view f Σt rel)].
  apply norm_template_erased; [exact hf|exact (kernel_env_view_exportable f hf)|].
  symmetry. exact (rocq_view_norm f adm ok).
Qed.

Lemma rocq_erased {tgc : TemplateGuardChecker} sprop f Σt :
  exportable_env f = true -> rocq_admissible f = true ->
  run_template_nested_kernel_environment sprop f ↦ Some Σt ->
  env_erased f (kernel_env_view f) /\ env_body_rel eta_rel (kernel_env_view f) Σt.
Proof. intros; eapply rocq_erased_of_rel; eauto using run_template_nested_kernel_environment_view. Qed.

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

(** The round trip of the view of the input, which the checked
    environment is up to eta at fallback constant bodies. *)
Theorem rocq_roundtrip_view f :
  exportable_env f = true -> rocq_admissible f = true -> kernel_env_ok f ->
  back_rocq f (kernel_env_view f) = Some (norm_template f).
Proof.
  intros hf adm ok. unfold back_rocq. rewrite (kernel_env_view_exportable f hf).
  now rewrite (rocq_view_norm f adm ok).
Qed.

Theorem rocq_decls_in_view f :
  exportable_env f = true -> rocq_admissible f = true -> kernel_env_ok f ->
  forall kd, In kd f.(Ast.Env.declarations) -> rocq_decl_in (kernel_env_view f) kd.
Proof.
  intros hf adm ok kd i.
  assert (h : env_erased f (kernel_env_view f)).
  { apply norm_template_erased; [exact hf|exact (kernel_env_view_exportable f hf)|].
    symmetry. exact (rocq_view_norm f adm ok). }
  destruct h as (_ & _ & hdecls & _).
  destruct (Forall2_In_left _ _ _ _ hdecls i) as [[kn d'] [i' [e r]]].
  exists d'. cbn in e. rewrite e. split; [exact i'|exact r].
Qed.

Lemma kernel_decls_view_names univs retro decls :
  map fst (kernel_decls_view univs retro decls) = map fst decls.
Proof. induction decls as [|[kn d] decls ih]; cbn; [reflexivity|]. now rewrite ih. Qed.

Theorem rocq_decls_cover_view f :
  forall k d, In (k, d) (kernel_env_view f).(Ast.Env.declarations) -> rocq_entry f k d.
Proof.
  intros k d' i. cbn in i. apply (in_map fst) in i. rewrite kernel_decls_view_names in i.
  apply in_map_iff in i as [[kn d] [e i]]. exists d. cbn in e. now subst.
Qed.

(** (R3) *)
Theorem rocq_decls_in_of_rel f Σt :
  exportable_env f = true -> rocq_admissible f = true -> checked f Σt ->
  forall kd, In kd f.(Ast.Env.declarations) -> rocq_decl_in_eta Σt kd.
Proof.
  intros hf adm hcheck kd i.
  destruct (rocq_erased_of_rel f Σt hf adm hcheck) as [(_ & _ & hdecls & _) (_ & _ & hbody)].
  destruct (Forall2_In_left _ _ _ _ hdecls i) as [[kn d'] [i' [e r]]].
  destruct (Forall2_In_left _ _ _ _ hbody i') as [[kn' d''] [i'' [e' r']]].
  exists d', d''. cbn in e, e', r, r'. rewrite e, e'. split; [exact i''|split; [exact r|exact r']].
Qed.

Theorem rocq_decls_in {tgc : TemplateGuardChecker} sprop f Σt :
  exportable_env f = true -> rocq_admissible f = true ->
  run_template_nested_kernel_environment sprop f ↦ Some Σt ->
  forall kd, In kd f.(Ast.Env.declarations) -> rocq_decl_in_eta Σt kd.
Proof. intros; eapply rocq_decls_in_of_rel; eauto using run_template_nested_kernel_environment_view. Qed.

Lemma kernel_decls_rel_names univs retro raws ds :
  kernel_decls_rel univs retro raws ds -> map fst ds = map fst raws.
Proof. induction 1 as [|kn raw d raws ds _ ih _]; cbn; [reflexivity|]. now rewrite ih. Qed.

Theorem rocq_decls_cover_of_rel f Σt :
  checked f Σt -> forall k d, In (k, d) Σt.(Ast.Env.declarations) -> rocq_entry f k d.
Proof.
  intros [(_ & _ & rel) _] k d' i.
  apply (in_map fst) in i. rewrite (kernel_decls_rel_names _ _ _ _ rel) in i.
  apply in_map_iff in i as [[kn d] [e i]]. exists d. cbn in e. now subst.
Qed.

Theorem rocq_decls_cover {tgc : TemplateGuardChecker} sprop f Σt :
  run_template_nested_kernel_environment sprop f ↦ Some Σt ->
  forall k d, In (k, d) Σt.(Ast.Env.declarations) -> rocq_entry f k d.
Proof. intros; eapply rocq_decls_cover_of_rel; eauto using run_template_nested_kernel_environment_view. Qed.

Lemma kernel_same_types_body R d dv d' :
  kernel_same_types d dv -> decl_body_rel R dv d' -> kernel_same_types d d'.
Proof.
  intros h [<-|(c & b & b' & -> & _ & _ & ->)]; [exact h|].
  destruct d; cbn in h |- *; [exact h|contradiction].
Qed.

Theorem rocq_decls_verbatim_of_rel f Σt :
  types_plain f = true -> checked f Σt ->
  forall kd, In kd f.(Ast.Env.declarations) -> rocq_decl_verbatim Σt kd.
Proof.
  intros plain [rel _] kd i.
  destruct (kernel_view_plain f plain) as (_ & _ & hdecls).
  destruct (kernel_env_rel_view f Σt rel) as (_ & _ & hbody).
  destruct (Forall2_In_left _ _ _ _ hdecls i) as [[kn d'] [i' [e r]]].
  destruct (Forall2_In_left _ _ _ _ hbody i') as [[kn' d''] [i'' [e' r']]].
  exists d''. cbn in e, e', r, r'. rewrite <- e, e'. split; [exact i''|].
  exact (kernel_same_types_body _ _ _ _ r r').
Qed.

Theorem rocq_decls_verbatim {tgc : TemplateGuardChecker} sprop f Σt :
  types_plain f = true -> run_template_nested_kernel_environment sprop f ↦ Some Σt ->
  forall kd, In kd f.(Ast.Env.declarations) -> rocq_decl_verbatim Σt kd.
Proof. intros; eapply rocq_decls_verbatim_of_rel; eauto using run_template_nested_kernel_environment_view. Qed.

(** On every accepted input. *)
Theorem rocq_named_erased_of_rel f Σt :
  exportable_env f = true -> checked f Σt ->
  env_erased (kernel_name_env f) (kernel_name_env (kernel_env_view f)) /\
  env_body_rel eta_rel (kernel_env_view f) Σt.
Proof.
  intros hf [rel ok]. split; [|exact (kernel_env_rel_view f Σt rel)].
  exact (kernel_view_named_env_erased f hf (kernel_env_view_exportable f hf) ok).
Qed.

Theorem rocq_named_erased {tgc : TemplateGuardChecker} sprop f Σt :
  exportable_env f = true -> run_template_nested_kernel_environment sprop f ↦ Some Σt ->
  env_erased (kernel_name_env f) (kernel_name_env (kernel_env_view f)) /\
  env_body_rel eta_rel (kernel_env_view f) Σt.
Proof. intros; eapply rocq_named_erased_of_rel; eauto using run_template_nested_kernel_environment_view. Qed.

Lemma rocq_types_admissible f : types_plain f = true -> rocq_admissible f = true.
Proof. exact (kernel_types_ctors_plain f). Qed.
