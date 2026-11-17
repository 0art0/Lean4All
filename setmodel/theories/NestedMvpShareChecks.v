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
  if mvp_lead_yb mvp_yx Σ k.1.1 cmd then
  if mvp_copy_indices_wb mvp_wx (mvp_copy_cv Σ) ue Σ k cmd then
    if mvp_beta_key_okb_y ue Σ target md mvp_yx (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd then true
    else if mvp_bx then
      mvp_beta_key_okb_wyl ue Σ target md mvp_yx (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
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

(** ** Run 50: the readers of the capture gate with the inner keys read once

    The definitions of [NestedMvpTarget.v] that call [mvp_occurrence]
    recompute [mvp_inner_keys] (a traversal of the whole block) for every
    key argument that has an inner view, and those that call [mvp_keys] or
    [mvp_key_caps] traverse the block once more per call.  Under the
    call-by-value [vm_compute] this is what made the refusal of the real
    [typing] block slower in run 49 (11 inner keys instead of 1: about
    32 s per pass).

    The [_k] twins below are the SAME texts with [mvp_occurrence_k K] in
    place of [mvp_occurrence] ([K] is the list of the inner keys, an
    explicit argument), and the [_in] twins take the list of the keys as an
    argument.  Each twin is EQUAL to the definition of
    [NestedMvpTarget.v] at [K := mvp_inner_keys] (resp. at the keys of the
    block): they are restructurings, not new checks, and the gate's value
    is unchanged on every input. *)
Section KeyedReaders.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (K : list mvp_key).

Definition mvp_fixedb_k g q (t : term) : bool :=
  no_ind_occ kn t && negb (isSome (mvp_occurrence_k Σ kn target md K g q t)).

Fixpoint mvp_depsgb_k (w : bool) g (nf : list nat) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    is_assumption d &&
    (if mvp_fixedb_k g q d.(decl_type)
     then forallb (fun i => noccur_between i 1 d.(decl_type)) nf
     else if q <? g then forallb (fun i => noccur_between i 1 d.(decl_type)) nf
     else if isSome (mvp_occurrence_k Σ kn target md K g q d.(decl_type)) then mvp_occ_depsgb w Σ nf q d.(decl_type)
     else noccur_between 0 q d.(decl_type) || forallb (fun i => noccur_between i 1 d.(decl_type)) nf) &&
    mvp_depsgb_k w g (if mvp_fixedb_k g q d.(decl_type) then map S nf else 0 :: map S nf)
      (S q) T
  end.

Definition mvp_deps_gokb_k (w : bool) : bool :=
  forallb (fun b => forallb (fun c =>
    mvp_depsgb_k w (mvp_first_occ Σ kn (List.rev c.(cstr_args))) [] 0 (List.rev c.(cstr_args)))
    b.(ind_ctors)) md.(ind_bodies).

Fixpoint mvp_occ_sorts_okb_k (g q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match mvp_occurrence_k Σ kn target md K g q d.(decl_type) with
    | Some (ind, k) =>
      match mvp_container Σ k with
      | Some cmd =>
        match nth_error cmd.(ind_bodies) ind.(inductive_ind) with
        | Some b => eqb (subst_instance k.1.2 b.(ind_sort)) d.(decl_sort)
        | None => false
        end
      | None => false
      end
    | None => true
    end && mvp_occ_sorts_okb_k g (S q) T
  end.

Definition mvp_copy_sorts_okb_k : bool :=
  forallb (fun b => forallb (fun c => mvp_occ_sorts_okb_k (mvp_first_occ Σ kn (List.rev c.(cstr_args))) 0
    (List.rev c.(cstr_args)))
    b.(ind_ctors)) md.(ind_bodies).

Fixpoint mvp_late_fieldsb_d_k (dx : bool) (cv : context -> Sort.t -> term -> term -> bool) (Γg : context) g q
  (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    if (if q <? g then true
        else if isSome (mvp_occurrence_k Σ kn target md K g q d.(decl_type)) then true
        else mvp_late_fieldb_d dx cv Σ kn md Γg g q d)
    then mvp_late_fieldsb_d_k dx cv Γg g (S q) T
    else false
  end.

Definition mvp_late_okb_d_k (dx : bool) (cv : context -> Sort.t -> term -> term -> bool) : bool :=
  forallb (fun b => forallb (fun c => let T := List.rev c.(cstr_args) in let g := mvp_first_occ Σ kn T in
    mvp_late_fieldsb_d_k dx cv (md.(ind_params) ,,, List.rev (firstn g T)) g 0 T) b.(ind_ctors)) md.(ind_bodies).

Fixpoint mvp_orig_leads_cvb_k (cv : context -> Sort.t -> term -> term -> bool) (Γ : context) g q
  (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match mvp_occurrence_k Σ kn target md K g q d.(decl_type) with
    | Some ik => mvp_orig_inst_cvb cv Σ kn md Γ (q - g) ik.2 d.(decl_type)
    | None => true
    end && mvp_orig_leads_cvb_k cv Γ g (S q) T
  end.

Definition mvp_orig_lead_cvb_k (cv : context -> Sort.t -> term -> term -> bool) : bool :=
  forallb (fun b => forallb (fun c => let T := List.rev c.(cstr_args) in let g := mvp_first_occ Σ kn T in
    mvp_orig_leads_cvb_k cv (md.(ind_params) ,,, List.rev (firstn g T)) g 0 T) b.(ind_ctors)) md.(ind_bodies).

Definition mvp_orig_lead_dvb_k (dx : bool) (cvl cv : context -> Sort.t -> term -> term -> bool) : bool :=
  if dx then mvp_orig_lead_cvb_k cvl else mvp_orig_lead_cvb_k cv.

Fixpoint mvp_fields_caps_closedb_k (Tc : context) (g q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match mvp_occurrence_k Σ kn target md K g q d.(decl_type) with
    | Some _ => forallb (fun i => match nth_error Tc (q - S i) with Some e => closedn 0 e.(decl_type) | None => false end)
        (mvp_occ_captures Σ q d.(decl_type))
    | None => true
    end && mvp_fields_caps_closedb_k Tc g (S q) T
  end.

Definition mvp_caps_closedb_k : bool :=
  forallb (fun b => forallb (fun c => let Tc := List.rev c.(cstr_args) in
    mvp_fields_caps_closedb_k Tc (mvp_first_occ Σ kn Tc) 0 Tc) b.(ind_ctors)) md.(ind_bodies).

(** The readers of the keys, with the keys given as a value. *)
Definition mvp_containers_orderb_in (keys : list mvp_key) : bool :=
  forallb (fun k => match mvp_container Σ k with Some cmd => mvp_copy_orderb Σ k.1.1 cmd | None => true end) keys.

Definition mvp_order_dvb_k (dx : bool) (cvl cv : context -> Sort.t -> term -> term -> bool) (keys : list mvp_key) : bool :=
  mvp_late_okb_d_k dx cvl && mvp_containers_orderb_in keys && mvp_orig_lead_dvb_k dx cvl cv.

Definition mvp_order_capb_k (keys : list mvp_key) : bool :=
  mvp_order_dvb_k mvp_dx (mvp_late_cve mvp_ex Σ kn md) (mvp_gate_cv Σ kn md) keys.

Definition mvp_s2_keys_okb_in (keys : list mvp_key) : bool :=
  if mvp_ssw then
    forallb (fun k => match mvp_container Σ k with
                      | Some cmd => mvp_s2_key_okb Σ target true k cmd
                      | None => true
                      end) keys
  else true.

(** [mvp_tbl_fok] with the keys and the table of their captures as values. *)
Definition mvp_tbl_fok_in (keys : list mvp_key) (tbl : mvp_ctab) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => mvp_ctors_allb cmd (mvp_tbl_fieldsb Σ target md k (mvp_cap_doms (mvp_caps_of Σ kn target md tbl k)) [] 0)
    | None => true end) keys.

End KeyedReaders.

Section KeyedReadersEq.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Notation ik := (mvp_inner_keys Σ kn target md).

Lemma mvp_fixedb_k_eq g q t : mvp_fixedb_k Σ kn target md ik g q t = mvp_fixedb Σ kn target md g q t.
Proof. reflexivity. Qed.

Lemma mvp_depsgb_k_eq w g nf q T :
  mvp_depsgb_k Σ kn target md ik w g nf q T = mvp_depsgb w Σ kn target md g nf q T.
Proof.
  induction T as [|d T IH] in nf, q |- *; cbn [mvp_depsgb_k mvp_depsgb]; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Lemma mvp_deps_gokb_k_eq w : mvp_deps_gokb_k Σ kn target md ik w = mvp_deps_gokb w Σ kn target md.
Proof.
  unfold mvp_deps_gokb_k, mvp_deps_gokb. apply forallb_ext => b. apply forallb_ext => c.
  exact (mvp_depsgb_k_eq w _ [] 0 _).
Qed.

Lemma mvp_occ_sorts_okb_k_eq g q T :
  mvp_occ_sorts_okb_k Σ kn target md ik g q T = mvp_occ_sorts_okb Σ kn target md g q T.
Proof.
  induction T as [|d T IH] in q |- *; cbn [mvp_occ_sorts_okb_k mvp_occ_sorts_okb]; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Lemma mvp_copy_sorts_okb_k_eq : mvp_copy_sorts_okb_k Σ kn target md ik = mvp_copy_sorts_okb Σ kn target md.
Proof.
  unfold mvp_copy_sorts_okb_k, mvp_copy_sorts_okb. apply forallb_ext => b. apply forallb_ext => c.
  exact (mvp_occ_sorts_okb_k_eq _ 0 _).
Qed.

Lemma mvp_late_fieldsb_d_k_eq dx cv Γg g q T :
  mvp_late_fieldsb_d_k Σ kn target md ik dx cv Γg g q T = mvp_late_fieldsb_d dx cv Σ kn target md Γg g q T.
Proof.
  induction T as [|d T IH] in q |- *; cbn [mvp_late_fieldsb_d_k mvp_late_fieldsb_d]; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Lemma mvp_late_okb_d_k_eq dx cv : mvp_late_okb_d_k Σ kn target md ik dx cv = mvp_late_okb_d dx cv Σ kn target md.
Proof.
  unfold mvp_late_okb_d_k, mvp_late_okb_d. apply forallb_ext => b. apply forallb_ext => c.
  exact (mvp_late_fieldsb_d_k_eq dx cv _ _ 0 _).
Qed.

Lemma mvp_orig_leads_cvb_k_eq cv Γ g q T :
  mvp_orig_leads_cvb_k Σ kn target md ik cv Γ g q T = mvp_orig_leads_cvb cv Σ kn target md Γ g q T.
Proof.
  induction T as [|d T IH] in q |- *; cbn [mvp_orig_leads_cvb_k mvp_orig_leads_cvb]; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Lemma mvp_orig_lead_cvb_k_eq cv : mvp_orig_lead_cvb_k Σ kn target md ik cv = mvp_orig_lead_cvb cv Σ kn target md.
Proof.
  unfold mvp_orig_lead_cvb_k, mvp_orig_lead_cvb. apply forallb_ext => b. apply forallb_ext => c.
  exact (mvp_orig_leads_cvb_k_eq cv _ _ 0 _).
Qed.

Lemma mvp_orig_lead_dvb_k_eq dx cvl cv :
  mvp_orig_lead_dvb_k Σ kn target md ik dx cvl cv = mvp_orig_lead_dvb dx cvl cv Σ kn target md.
Proof. unfold mvp_orig_lead_dvb_k, mvp_orig_lead_dvb. rewrite !mvp_orig_lead_cvb_k_eq. reflexivity. Qed.

Lemma mvp_fields_caps_closedb_k_eq Tc g q T :
  mvp_fields_caps_closedb_k Σ kn target md ik Tc g q T = mvp_fields_caps_closedb Σ kn target md Tc g q T.
Proof.
  induction T as [|d T IH] in q |- *; cbn [mvp_fields_caps_closedb_k mvp_fields_caps_closedb]; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Lemma mvp_caps_closedb_k_eq : mvp_caps_closedb_k Σ kn target md ik = mvp_caps_closedb Σ kn target md.
Proof.
  unfold mvp_caps_closedb_k, mvp_caps_closedb. apply forallb_ext => b. apply forallb_ext => c.
  exact (mvp_fields_caps_closedb_k_eq _ _ 0 _).
Qed.

Lemma mvp_containers_orderb_in_eq :
  mvp_containers_orderb_in Σ (mvp_keys Σ kn target md) = mvp_containers_orderb Σ kn target md.
Proof. reflexivity. Qed.

Lemma mvp_order_dvb_k_eq dx cvl cv :
  mvp_order_dvb_k Σ kn target md ik dx cvl cv (mvp_keys Σ kn target md) = mvp_order_dvb dx cvl cv Σ kn target md.
Proof.
  unfold mvp_order_dvb_k, mvp_order_dvb.
  rewrite mvp_late_okb_d_k_eq mvp_orig_lead_dvb_k_eq. reflexivity.
Qed.

Lemma mvp_order_capb_k_eq :
  mvp_order_capb_k Σ kn target md ik (mvp_keys Σ kn target md) = mvp_order_capb Σ kn target md.
Proof. exact (mvp_order_dvb_k_eq _ _ _). Qed.

Lemma mvp_s2_keys_okb_in_eq :
  mvp_s2_keys_okb_in Σ target (mvp_keys Σ kn target md) = mvp_s2_keys_okb Σ kn target md.
Proof. reflexivity. Qed.

Lemma mvp_tbl_fok_in_eq tbl : mvp_ctab_ok Σ kn target md tbl ->
  mvp_tbl_fok_in Σ kn target md (mvp_keys Σ kn target md) tbl = mvp_tbl_fok Σ target md kn.
Proof.
  intros htbl. unfold mvp_tbl_fok_in, mvp_tbl_fok. apply forallb_ext => k.
  rewrite (mvp_caps_of_eq Σ kn target md tbl k htbl). reflexivity.
Qed.

End KeyedReadersEq.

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
  mvp_copies_recb_sh target md #|sh.(msh_origs)| sh.(msh_cps) && mvp_caps_closedb_k Σ kn target md sh.(msh_ik).

Lemma mvp_copy_capb_sh_eq Σ kn target md :
  mvp_copy_capb_sh Σ kn target md (mvp_share Σ kn target md) = mvp_copy_capb Σ kn target md.
Proof.
  rewrite /mvp_copy_capb_sh /mvp_copy_capb mvp_share_keys mvp_share_mt mvp_share_origs mvp_share_cps mvp_copies_recb_sh_eq.
  rewrite mvp_share_ik mvp_caps_closedb_k_eq.
  apply (f_equal2 andb); [apply (f_equal2 andb); [|reflexivity]|reflexivity]. apply forallb_ext => k. rewrite mvp_share_caps.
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

(** Run 50: the order check, the copy-sort check and the dependency check
    read the inner keys and the keys of the record. *)
Definition mvp_order_capb_sh Σ kn target md (sh : mvp_shared) : bool :=
  mvp_order_capb_k Σ kn target md sh.(msh_ik) sh.(msh_keys).

Lemma mvp_order_capb_sh_eq Σ kn target md :
  mvp_order_capb_sh Σ kn target md (mvp_share Σ kn target md) = mvp_order_capb Σ kn target md.
Proof. rewrite /mvp_order_capb_sh mvp_share_keys mvp_share_ik. exact (mvp_order_capb_k_eq Σ kn target md). Qed.

Definition mvp_copy_sorts_okb_sh Σ kn target md (sh : mvp_shared) : bool :=
  mvp_copy_sorts_okb_k Σ kn target md sh.(msh_ik).

Lemma mvp_copy_sorts_okb_sh_eq Σ kn target md :
  mvp_copy_sorts_okb_sh Σ kn target md (mvp_share Σ kn target md) = mvp_copy_sorts_okb Σ kn target md.
Proof. rewrite /mvp_copy_sorts_okb_sh mvp_share_ik. exact (mvp_copy_sorts_okb_k_eq Σ kn target md). Qed.

Definition mvp_deps_capb_sh Σ kn target md (sh : mvp_shared) : bool :=
  mvp_deps_gokb_k Σ kn target md sh.(msh_ik) true.

Lemma mvp_deps_capb_sh_eq Σ kn target md :
  mvp_deps_capb_sh Σ kn target md (mvp_share Σ kn target md) = mvp_deps_capb Σ kn target md.
Proof. rewrite /mvp_deps_capb_sh mvp_share_ik. exact (mvp_deps_gokb_k_eq Σ kn target md true). Qed.

(** The per-key checks of the arms ([mvp_s2_keys_okb], [mvp_tbl_fok]). *)
Definition mvp_s2_keys_okb_sh Σ target (sh : mvp_shared) : bool := mvp_s2_keys_okb_in Σ target sh.(msh_keys).

Lemma mvp_s2_keys_okb_sh_eq Σ kn target md :
  mvp_s2_keys_okb_sh Σ target (mvp_share Σ kn target md) = mvp_s2_keys_okb Σ kn target md.
Proof. rewrite /mvp_s2_keys_okb_sh mvp_share_keys. exact (mvp_s2_keys_okb_in_eq Σ kn target md). Qed.

Definition mvp_tbl_fok_sh Σ kn target md (sh : mvp_shared) : bool :=
  mvp_tbl_fok_in Σ kn target md sh.(msh_keys) sh.(msh_tbl).

Lemma mvp_tbl_fok_sh_eq Σ kn target md :
  mvp_tbl_fok_sh Σ kn target md (mvp_share Σ kn target md) = mvp_tbl_fok Σ target md kn.
Proof.
  rewrite /mvp_tbl_fok_sh mvp_share_keys. exact (mvp_tbl_fok_in_eq Σ kn target md _ (mvp_share_tbl Σ kn target md)).
Qed.

End ShareChecks.
