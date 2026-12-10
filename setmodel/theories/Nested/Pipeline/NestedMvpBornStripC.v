(** * Run 89: lifted container occurrences in the born compile (decision D88-2 (a))

    On the real environment, the reduct of a fixed field of [case_side_info]
    / [case_branch_info] is a LIFTED container occurrence
    [tUp s s' (tInd All_local_env_c .. (.. target ..))] (B2 of run 88): the
    born table walk ([mvp_bixk_field]) does not read it (it is not a
    [tInd]), and the field is a constant mentioning the target (invalid).

    The born compile of [NestedMvpBornStrip] (B1) reads a lifted RECURSIVE
    occurrence at its body.  This file extends the strip to every lifted
    inductive occurrence mentioning the target ([mvp_up_occ], which contains
    [mvp_up_ref], [mvp_up_ref_occ]): the reduct [r] is read at
    [mvp_strip_up r] and at the source sort [mvp_up_src r] of the innermost
    lift.  The lift is recorded in the typing: every inhabitant of the
    stripped reduct raises to [r] ([mvp_red_sw2_typed], [type_Raise]); the
    interpretation erases [tUp] ([interp_strip_up]), so the stripped and the
    lifted field have the same interpretation.

    Since the stripped reduct can now be a born container occurrence, the
    born table walk reads it too: the walk ([mvp_bixk_at] .. [mvp_btab_bixk])
    and the compile are restated with the switched reduct, under a switch
    [sb]; with [sb = false] every definition is the old one
    ([mvp_btab_bixk_s2_false], [mvp_bshare_bixk_s2_false]).  Nothing old
    changes; no field-view syntax changes. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping.
From MetaRocq.SetModel Require Import GuardInst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpShare NestedMvpBorn
  NestedMvpBornChecks NestedMvpBornIxK NestedMvpBornIxW NestedMvpBornStrip.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStrip.NestedMvpNormGenCopy.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

(** ** Lifted occurrences and the switched reduct *)
Definition mvp_is_ind (t : term) : bool := match t with tInd _ _ _ => true | _ => false end.

Definition mvp_up_occ (target : kername) (r : term) : bool :=
  negb (mvp_noup r) && mvp_is_ind (mvp_strip_up r) && negb (no_ind_occ target (mvp_strip_up r)).

Lemma mvp_up_occ_noup target r : mvp_up_occ target r = true -> mvp_noup r = false.
Proof. rw /mvp_up_occ. by destruct (mvp_noup r). Qed.

Section Red2.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (target : kername).

Definition mvp_red_sw2 (sb : bool) (t : term) : term :=
  let r := mvp_ored Σ target t in if sb && mvp_up_occ target r then mvp_strip_up r else r.

Definition mvp_src_sw2 (sb : bool) (t : term) (s : sort) : sort :=
  let r := mvp_ored Σ target t in
  if sb && mvp_up_occ target r then (match mvp_up_src r with Some s0 => s0 | None => s end)
  else mvp_osrc target t s.

Lemma mvp_red_sw2_false t : mvp_red_sw2 false t = mvp_fix_red_b Σ target mvp_ssw t.
Proof. reflexivity. Qed.
Lemma mvp_src_sw2_false t s : mvp_src_sw2 false t s = mvp_osrc target t s.
Proof. reflexivity. Qed.

(** The born reduct ([mvp_born_red]) with the switch. *)
Definition mvp_born_red_s2 (sb : bool) (k : mvp_key) (q : nat) (tc : term) : term :=
  mvp_red_sw2 sb (subst (List.rev k.2) q (subst_instance k.1.2 tc)).

Lemma mvp_born_red_s2_false k q tc : mvp_born_red_s2 false k q tc = mvp_born_red Σ target k q tc.
Proof. reflexivity. Qed.
End Red2.

(** Soundness of the strip: same shape as [mvp_red_sw_typed]. *)
Lemma mvp_red_sw2_typed {cf : checker_flags} (Σt : global_env_ext) {hxf : mvp_hxf} {ft : mvp_ftab}
  (Σ : global_declarations) target sb t s Γ :
  Σt ;;; Γ |- mvp_ored Σ target t : tSort (mvp_osrc target t s) ->
  (Σt ;;; Γ |- mvp_red_sw2 Σ target sb t : tSort (mvp_src_sw2 Σ target sb t s)) ×
  (forall x, Σt ;;; Γ |- x : mvp_red_sw2 Σ target sb t -> Σt ;;; Γ |- x : mvp_ored Σ target t).
Proof.
  rw /mvp_red_sw2 /mvp_src_sw2. intros hr.
  destruct (sb && mvp_up_occ target (mvp_ored Σ target t)) eqn:e; [|split; [exact hr|exact (fun x hx => hx)]].
  move/andP: e => [_ e].
  destruct (mvp_up_src (mvp_ored Σ target t)) as [s0|] eqn:hs; last first.
  { exfalso. by destruct (mvp_noup_up_src _ (mvp_up_occ_noup target _ e)) as [? h]; rw hs in h. }
  split.
  - exact (mvp_strip_typed_g Σt Γ _ _ s0 hr hs).
  - intros x hx. exact (mvp_raise_typed_g Σt Γ _ _ x hr hx).
Qed.

(** The stripped reduct is an inductive occurrence mentioning the target. *)
Lemma mvp_red_sw2_occ {hxf : mvp_hxf} {ft : mvp_ftab} Σ target t :
  mvp_up_occ target (mvp_ored Σ target t) = true ->
  exists ind u args, mvp_red_sw2 Σ target true t = tInd ind u args /\ no_ind_occ target (tInd ind u args) = false.
Proof.
  rw /mvp_red_sw2 /mvp_up_occ => h. rw h /=.
  move/andP: h => [/andP [_ hi] ho].
  destruct (mvp_strip_up (mvp_ored Σ target t)) => //. do 3 eexists. split; [reflexivity|]. by apply negbTE.
Qed.

(** ** The switched born table walk *)
Section BornIxS2.
Context {hxf : mvp_hxf}.
Context (sb : bool).
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context {ft : mvp_ftab}.

Definition mvp_bixk_at_s2 (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (tc : term)
  : option (mvp_btab * inductive * mvp_key * list term) :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc with
  | mk_fixed => mvp_bixk_field Σ target md T (#|kc| + q) (mvp_born_capty Σ target k kc C cmd Tc q)
                  (mvp_born_red_s2 Σ target sb k q tc)
  | _ => None
  end.

Fixpoint mvp_bixk_fields_s2 (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (F : context) : mvp_btab :=
  match F with
  | [] => T
  | d :: F =>
    let T' := match mvp_bixk_at_s2 T C cmd k kc Tc q d.(decl_type) with Some r => r.1.1.1 | None => T end in
    mvp_bixk_fields_s2 T' C cmd k kc Tc (S q) F
  end.

Definition mvp_bixk_step_s2 (T : mvp_btab) (k : mvp_key) : mvp_btab :=
  match mvp_container Σ k with
  | Some cmd =>
    let kc := mvp_bcaps T k in
    fold_left (fun T b => fold_left (fun T c =>
      let Tc := List.rev c.(cstr_args) in mvp_bixk_fields_s2 T k.1.1 cmd k kc Tc 0 Tc)
      b.(ind_ctors) T) cmd.(ind_bodies) T
  | None => T
  end.

Fixpoint mvp_bixk_pass_s2 (Σr : global_declarations) (T : mvp_btab) (todo : list mvp_key) : mvp_btab :=
  match Σr with
  | [] => T
  | (c, _) :: Σr' =>
    let T' := fold_left mvp_bixk_step_s2 (filter (fun k => k.1.1 == c) todo) T in
    mvp_bixk_pass_s2 Σr' T' (filter (fun k => negb (k.1.1 == c)) todo ++ mvp_bkeys (skipn #|T| T'))
  end.

Definition mvp_btab_bixk_s2 : mvp_btab :=
  let T0 := mvp_btab_init Σ kn target md in mvp_bixk_pass_s2 Σ T0 (mvp_bkeys T0).

Definition mvp_bixk_closedb_s2 (T : mvp_btab) : bool :=
  (#|mvp_dedup (mvp_bkeys T)| =? #|T|) && forallb (fun k => #|mvp_bixk_step_s2 T k| =? #|T|) (mvp_bkeys T).
End BornIxS2.

Section BornIxF2.
Context {hxf : mvp_hxf}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context {ft : mvp_ftab}.

Lemma mvp_bixk_at_s2_false T C cmd k kc Tc q tc :
  mvp_bixk_at_s2 false Σ target md T C cmd k kc Tc q tc = mvp_bixk_at Σ target md T C cmd k kc Tc q tc.
Proof. reflexivity. Qed.

Lemma mvp_bixk_fields_s2_false T C cmd k kc Tc q F :
  mvp_bixk_fields_s2 false Σ target md T C cmd k kc Tc q F = mvp_bixk_fields Σ target md T C cmd k kc Tc q F.
Proof. reflexivity. Qed.

Lemma mvp_bixk_step_s2_false T k : mvp_bixk_step_s2 false Σ target md T k = mvp_bixk_step Σ target md T k.
Proof. reflexivity. Qed.

Lemma mvp_bixk_pass_s2_false Σr T todo :
  mvp_bixk_pass_s2 false Σ target md Σr T todo = mvp_bixk_pass Σ target md Σr T todo.
Proof. reflexivity. Qed.

Lemma mvp_btab_bixk_s2_false : mvp_btab_bixk_s2 false Σ kn target md = mvp_btab_bixk Σ kn target md.
Proof. by rw /mvp_btab_bixk_s2 /mvp_btab_bixk mvp_bixk_pass_s2_false. Qed.

Lemma mvp_bixk_closedb_s2_false T : mvp_bixk_closedb_s2 false Σ target md T = mvp_bixk_closedb Σ target md T.
Proof. reflexivity. Qed.
End BornIxF2.

(** ** The compile over the switched table, with the switched reduct *)
Section BixCompileS2.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (sb : bool).
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (ik keys : list mvp_key).

(** The old-key field ([mvp_copy_field_m_sh]) with the switched reduct. *)
Definition mvp_copy_field_m_sh_s2 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (m q : nat) (tc : term) : nested_field_view :=
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d idx := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (m + d))
    (mvp_cap_args m d ++ map (fun t => subst (List.rev k.2) d (subst_instance k.1.2 t)) idx) (mvp_base_in Σ keys k + b) in
  match mvp_classify C uv n (mvp_icounts cmd) q tc with
  | mk_rec b idx => ref b q idx
  | mk_pi na s1 s2 X b idx =>
    nfv_product na (subst_instance k.1.2 s1) (mvp_cap_sort kc k.1.2 cmd (subst_instance k.1.2 s2))
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q) idx)
  | mk_fixed =>
    mvp_view_c_sh Σ md ik keys (mvp_view_of_term target (mvp_instance md)
      (mvp_red_sw2 Σ target sb (subst (List.rev k.2) q (subst_instance k.1.2 tc))))
  end.

(** The new-key field ([mvp_copy_field_K]) with the switched reduct. *)
Definition mvp_copy_field_K_s2 (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (m q : nat) (tc : term) : nested_field_view :=
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d idx := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (m + d))
    (mvp_cap_args m d ++ map (fun t => subst (List.rev k.2) d (subst_instance k.1.2 t)) idx)
    (mvp_base_in Σ (mvp_bkeys T) k + b) in
  match mvp_classify C uv n (mvp_icounts cmd) q tc with
  | mk_rec b idx => ref b q idx
  | mk_pi na s1 s2 X b idx =>
    nfv_product na (subst_instance k.1.2 s1) (mvp_cap_sort kc k.1.2 cmd (subst_instance k.1.2 s2))
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q) idx)
  | mk_fixed => mvp_view_ccK Σ md (mvp_bkeys T) (mvp_view_of_term target (mvp_instance md)
      (mvp_red_sw2 Σ target sb (subst (List.rev k.2) q (subst_instance k.1.2 tc))))
  end.

Definition mvp_copy_field_bixk_s2 (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (tc : term) : nested_field_view :=
  match mvp_bixk_at_s2 sb Σ target md T C cmd k kc Tc q tc with
  | Some (_, ind', k', idx) =>
    nfv_container ind' k'.1.2 k'.2 (mvp_params_at (mvp_npars md) (#|kc| + q)) idx
      (mvp_base_in Σ (mvp_bkeys T) k' + ind'.(inductive_ind))
  | None =>
    if existsb (fun k0 => k == k0) keys then mvp_copy_field_m_sh_s2 C cmd k kc #|kc| q tc
    else mvp_copy_field_K_s2 T C cmd k kc #|kc| q tc
  end.

Definition mvp_copy_sort_sh_s2 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (q : nat) (d : context_decl) : sort :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
  | mk_rec _ _ => mvp_cap_sort_u kc k.1.2 cmd d.(decl_sort)
  | mk_pi _ s1 s2 _ _ _ =>
    if mvp_cap_sorts_okb_u kc k.1.2 cmd then d.(decl_sort)
    else Sort.sort_of_product (subst_instance k.1.2 s1) (mvp_cap_sort_u kc k.1.2 cmd (subst_instance k.1.2 s2))
  | mk_fixed => mvp_src_sw2 Σ target sb (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)
  end.

Fixpoint mvp_copy_sorts_sh_s2 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_copy_sort_sh_s2 C cmd k kc q d) d :: mvp_copy_sorts_sh_s2 C cmd k kc (S q) T
  end.

Definition mvp_copy_constructor_bixk_s2 (T : mvp_btab) C cmd k (kc : list nested_binder) (c : constructor_body)
  : ident * nested_constructor_view :=
  let m := #|kc| in
  (c.(cstr_name), nested_parameters_prepend kc
     (mvp_fields (mvp_copy_field_bixk_s2 T C cmd k kc (List.rev c.(cstr_args))) 0
       (mvp_copy_sorts_sh_s2 C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).

Definition mvp_copy_body_bixk_s2 (T : mvp_btab) C cmd k (kc : list nested_binder) (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := kc; nbv_indices := mvp_copy_indices k b;
     nbv_sort := mvp_cap_sort_u kc k.1.2 cmd (subst_instance k.1.2 b.(ind_sort));
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (mvp_copy_constructor_bixk_s2 T C cmd k kc) b.(ind_ctors) |}.

Definition mvp_copies_of_bixk_s2 (T : mvp_btab) (k : mvp_key) : list nested_body_view :=
  match mvp_container Σ k with
  | Some cmd => let kc := mvp_bcaps T k in map (mvp_copy_body_bixk_s2 T k.1.1 cmd k kc) cmd.(ind_bodies)
  | None => []
  end.

Definition mvp_copies_T_bixk_s2 (T : mvp_btab) : list nested_body_view :=
  concat (map (mvp_copies_of_bixk_s2 T) (mvp_bkeys T)).

End BixCompileS2.

Definition mvp_bshare_bixk_s2 {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} (sb : bool) (Σ : global_declarations)
  (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  let sh := mvp_share Σ kn target md in
  let T := mvp_btab_bixk_s2 sb Σ kn target md in
  let cps := mvp_copies_T_bixk_s2 sb Σ target md sh.(msh_ik) sh.(msh_keys) T in
  {| bsh_sh := sh ; bsh_T := T ; bsh_cps := cps ;
     bsh_mt := nested_declaration_block target md.(ind_universes) (mvp_params md) sh.(msh_origs) cps |}.

Lemma mvp_bshare_bixk_s2_false {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} Σ kn target md :
  mvp_bshare_bixk_s2 false Σ kn target md = mvp_bshare_bixk_u Σ kn target md.
Proof. reflexivity. Qed.

(** The run-88 certificate table with the switch. *)
Definition mvp_bshare_bixk_ns2 {orc : mvp_orc} {hxf : mvp_hxf} (sb lamonly : bool) (Σ : global_declarations)
  (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  mvp_bshare_bixk_s2 (ft := mvp_ngen_copy_ft lamonly Σ kn target md) sb Σ kn target md.

Lemma mvp_bshare_bixk_ns2_false {orc : mvp_orc} {hxf : mvp_hxf} lamonly Σ kn target md :
  mvp_bshare_bixk_ns2 false lamonly Σ kn target md = mvp_bshare_bixk_n lamonly Σ kn target md.
Proof. reflexivity. Qed.

(** With the switch on, B2 contains B1: a lifted recursive occurrence is a
    lifted inductive occurrence mentioning the target. *)
Lemma mvp_up_ref_occ target r : mvp_up_ref target r = true -> mvp_up_occ target r = true.
Proof.
  rw /mvp_up_ref /mvp_up_occ. move/andP => [hn hr]. rw hn /=.
  destruct (mvp_strip_up r) => //=. destruct (eqb_spec (inductive_mind ind) target) as [<-|] => //. by rw eqb_refl.
Qed.
