(* Distributed under the terms of the MIT license. *)
(** * Run 31 (D3, option (ii)): the gate conjuncts reading the shared pieces

    The conjuncts [mvp_copies_validb] (4) and [mvp_copy_capb] (7) of the
    capture gate evaluate [mvp_compile], [mvp_copies], [mvp_keys] and
    [mvp_key_caps] at every textual call; under the call-by-value
    [vm_compute] this is what makes them unanswerable on the real [typing]
    block (run 30, D3).

    The [_sh] variants below read the record [mvp_shared] of
    [NestedMvpShare.v] instead.  They are restructurings, not new checks:
    at [sh := mvp_share Σ kn target md] each one is EQUAL to the conjunct
    of [NestedMvpTarget.v] ([mvp_copies_validb_sh_eq],
    [mvp_copy_capb_sh_eq]), so the value of the gate is unchanged on every
    input and every lemma about the old conjuncts applies after rewriting
    with the equation. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICClosed PCUICInductiveRenamingFacts PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations
 NestedSupportedTarget NestedMvpCompile ModelNestedBlockRealization NestedMvpInfer NestedMvpILead NestedMvpConv NestedMvpCvLead NestedMvpInferX.
From MetaRocq.SetModel Require Import NestedMvpTarget NestedMvpShare.

Section ShareChecks.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

(** [mvp_container_capb_atl] with the compiled block [mt] and the captures
    [caps] of the key given as values. *)
Definition mvp_container_capb_atl_sh (ue : option LevelSet.t) (Σ : global_declarations) (k : mvp_key)
  (cmd : mutual_inductive_body) (target : kername) (md mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if closedu_instance 0 k.1.2 then
  if mvp_args_capb_mt ue Σ target md mt caps k cmd then
  if mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0) then
  if mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) then
  if mvp_copy_lead_cvb (mvp_copy_cv Σ) Σ k.1.1 cmd then
  if mvp_copy_indices_wb mvp_wx (mvp_copy_cv Σ) ue Σ k cmd then
    if mvp_beta_key_okb ue Σ target md (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd then true
    else if mvp_bx then
      mvp_beta_key_okb_w ue Σ target md (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
    else false
  else false else false else false else false else false else false.

Lemma mvp_container_capb_atl_sh_eq ue Σ kn k cmd target md :
  mvp_container_capb_atl_sh ue Σ k cmd target md (mvp_compile Σ kn target md) (mvp_key_caps Σ kn target md k) =
  mvp_container_capb_atl ue Σ kn k cmd target md.
Proof. reflexivity. Qed.

Definition mvp_container_capb_sh (Σ : global_declarations) (k : mvp_key) (cmd : mutual_inductive_body) (target : kername)
  (md mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if mvp_container_capb_atl_sh None Σ k cmd target md mt caps then true
  else mvp_container_capb_atl_sh (Some (mvp_levels md cmd)) Σ k cmd target md mt caps.

Lemma mvp_container_capb_sh_eq Σ kn k cmd target md :
  mvp_container_capb_sh Σ k cmd target md (mvp_compile Σ kn target md) (mvp_key_caps Σ kn target md k) =
  mvp_container_capb Σ kn k cmd target md.
Proof. reflexivity. Qed.

(** [mvp_copies_recb] with the number of originals and the copies as values. *)
Definition mvp_copies_recb_sh (target : kername) (md : mutual_inductive_body) (no : nat) (cps : list nested_body_view) : bool :=
  forallb (nested_mvp_orig_bodyb target (Instance.of_level_instance (abstract_instance md.(ind_universes)))
    no (mvp_params md)) cps.

Lemma mvp_copies_recb_sh_eq Σ kn target md :
  mvp_copies_recb_sh target md #|mvp_originals Σ kn target md| (mvp_copies Σ kn target md) = mvp_copies_recb Σ kn target md.
Proof. reflexivity. Qed.

(** Conjunct 7.  The captures of a key are read in the table exactly where
    [mvp_container_capb_atl] computes them (for a key that has a container). *)
Definition mvp_copy_capb_sh Σ kn target md (sh : mvp_shared) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => mvp_container_capb_sh Σ k cmd target md sh.(msh_mt) (mvp_caps_of Σ kn target md sh.(msh_tbl) k)
    | None => true end) sh.(msh_keys) &&
  mvp_copies_recb_sh target md #|sh.(msh_origs)| sh.(msh_cps) && mvp_caps_closedb Σ kn target md.

Lemma mvp_copy_capb_sh_eq Σ kn target md :
  mvp_copy_capb_sh Σ kn target md (mvp_share Σ kn target md) = mvp_copy_capb Σ kn target md.
Proof.
  rewrite /mvp_copy_capb_sh /mvp_copy_capb mvp_share_keys mvp_share_mt mvp_share_origs mvp_share_cps mvp_copies_recb_sh_eq.
  f_equal. f_equal. apply forallb_ext => k. rewrite mvp_share_caps.
  destruct (mvp_container Σ k) as [cmd|]; [|reflexivity]. exact (mvp_container_capb_sh_eq Σ kn k cmd target md).
Qed.

(** Conjunct 4. *)
Definition mvp_copies_validb_sh Σ kn target md (sh : mvp_shared) : bool :=
  mvp_caps_okb_sh Σ kn target md sh.(msh_ik) sh.(msh_tbl) &&
  mvp_copies_validb_in kn target sh.(msh_mt) #|sh.(msh_origs)| (mvp_npars md) sh.(msh_cps).

Lemma mvp_copies_validb_sh_eq Σ kn target md :
  mvp_copies_validb_sh Σ kn target md (mvp_share Σ kn target md) = mvp_copies_validb Σ kn target md.
Proof.
  rewrite /mvp_copies_validb_sh /mvp_copies_validb mvp_share_caps_okb mvp_share_mt mvp_share_origs mvp_share_cps.
  reflexivity.
Qed.

End ShareChecks.
