(** * Run 89: the born compile reading a lifted certificate reduct at its body
    (decision D88-1)

    A fixed copy field is read at [mvp_fix_red_b] of its key-specialised
    type: the β-reduct, or the reduct of its certificate.  The β path and
    the S2 arm already read a lifted recursive occurrence
    [tUp s s' (tInd target ..)] at its body, at the source sort of the
    innermost lift ([mvp_strip_up], [mvp_up_src]); a certificate reduct is
    taken as it is.  On the real environment the generated certificates
    (run 88) leave such lifts, and the field is then a constant mentioning
    the target (invalid).

    This file restates the born compile over the key-only table
    ([mvp_bshare_bixk_u] of [NestedMvpBornIxW]) with a switch [sb]: with
    [sb = true], the reduct [r] of a fixed field is read at [mvp_strip_up r]
    and at the sort [mvp_up_src r] when [mvp_up_ref r]; with [sb = false]
    every definition is the old one ([mvp_bshare_bixk_s_false],
    [mvp_bshare_bixk_ns_false], by unfolding).  Old definitions and
    statements are untouched.

    The table walk ([mvp_btab_bixk]) and the born fields ([mvp_bixk_at]) are
    reused unchanged: a stripped reduct is a recursive occurrence, which is
    neither a born container nor a target-free capture, before and after the
    strip.

    Soundness of the strip ([mvp_red_sw_typed]): if the old reduct is typed at
    the old field sort, the new one is typed at the new field sort, and every
    inhabitant of the new one is raised to the old one ([type_Raise]).  The
    proofs are the ones of [up_strip_typed] / [up_raise_typed]
    ([NestedMvpCtorTyping], run 30), restated for any environment. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpShare NestedMvpBorn
  NestedMvpBornChecks NestedMvpBornIxK NestedMvpBornIxW NestedMvpNormGenCopy.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

(** ** The reduct and its sort *)
Section Red.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (target : kername).

(** The old reduct and the old field sort of a fixed field. *)
Definition mvp_ored (t : term) : term := mvp_fix_red_b Σ target mvp_ssw t.

Definition mvp_osrc (t : term) (s : sort) : sort :=
  match mvp_beta_src_b target mvp_ssw t with Some b => b | None => s end.

(** The new ones: a lifted recursive occurrence is read at its body. *)
Definition mvp_red_sw (sb : bool) (t : term) : term :=
  let r := mvp_ored t in if sb && mvp_up_ref target r then mvp_strip_up r else r.

Definition mvp_src_sw (sb : bool) (t : term) (s : sort) : sort :=
  let r := mvp_ored t in
  if sb && mvp_up_ref target r then (match mvp_up_src r with Some s0 => s0 | None => s end)
  else mvp_osrc t s.

Lemma mvp_red_sw_false t : mvp_red_sw false t = mvp_fix_red_b Σ target mvp_ssw t.
Proof. reflexivity. Qed.
Lemma mvp_src_sw_false t s : mvp_src_sw false t s = mvp_osrc t s.
Proof. reflexivity. Qed.

(** Without a lifted reduct, the switch changes nothing. *)
Lemma mvp_red_sw_noref sb t : mvp_up_ref target (mvp_ored t) = false -> mvp_red_sw sb t = mvp_ored t.
Proof. rewrite /mvp_red_sw => ->. by rewrite andbF. Qed.
Lemma mvp_src_sw_noref sb t s : mvp_up_ref target (mvp_ored t) = false -> mvp_src_sw sb t s = mvp_osrc t s.
Proof. rewrite /mvp_src_sw => ->. by rewrite andbF. Qed.

(** A lifted reduct strips to a recursive occurrence. *)
Lemma mvp_red_sw_ref t : mvp_up_ref target (mvp_ored t) = true ->
  exists ind u pars, mvp_red_sw true t = tInd ind u pars /\ ind.(inductive_mind) = target.
Proof.
  intros h. rewrite /mvp_red_sw h /=. exact (mvp_s2b_strip target true _ h).
Qed.
End Red.

(** ** Soundness of the strip *)
Section StripSound.
Context {cf : checker_flags} (Σt : global_env_ext).

Lemma mvp_strip_typed_g Γ X : forall T s0, Σt ;;; Γ |- X : T -> mvp_up_src X = Some s0 ->
  Σt ;;; Γ |- mvp_strip_up X : tSort s0.
Proof.
  induction X; intros T s0 hX hs; try discriminate.
  cbn [mvp_up_src] in hs. cbn [mvp_strip_up].
  destruct (PCUICConversionBoundary.inversion_tUp hX) as [hA _].
  destruct (mvp_up_src X) as [s1|] eqn:e.
  - injection hs as <-. exact (IHX _ _ hA eq_refl).
  - injection hs as <-. rewrite (mvp_up_src_none _ e). exact hA.
Qed.

Lemma mvp_raise_typed_g Γ X : forall T t, Σt ;;; Γ |- X : T -> Σt ;;; Γ |- t : mvp_strip_up X -> Σt ;;; Γ |- t : X.
Proof.
  induction X; intros T t hX ht; try exact ht.
  cbn [mvp_strip_up] in ht.
  destruct (PCUICConversionBoundary.inversion_tUp hX) as [hA [hwf hle]].
  eapply type_Raise; [exact (IHX _ _ hA ht)|exact hA|exact hwf|exact hle].
Qed.

(** The new reduct of a fixed field is typed at the new sort, and its
    inhabitants are inhabitants of the old reduct. *)
Lemma mvp_red_sw_typed {hxf : mvp_hxf} {ft : mvp_ftab} (Σ : global_declarations) target sb t s Γ :
  Σt ;;; Γ |- mvp_ored Σ target t : tSort (mvp_osrc target t s) ->
  (Σt ;;; Γ |- mvp_red_sw Σ target sb t : tSort (mvp_src_sw Σ target sb t s)) ×
  (forall x, Σt ;;; Γ |- x : mvp_red_sw Σ target sb t -> Σt ;;; Γ |- x : mvp_ored Σ target t).
Proof.
  rewrite /mvp_red_sw /mvp_src_sw. intros hr.
  destruct (sb && mvp_up_ref target (mvp_ored Σ target t)) eqn:e; [|split; [exact hr|exact (fun x hx => hx)]].
  move/andP: e => [_ e].
  destruct (mvp_up_src (mvp_ored Σ target t)) as [s0|] eqn:hs; last first.
  { exfalso. by destruct (mvp_noup_up_src _ (mvp_up_ref_noup target _ e)) as [? h]; rewrite hs in h. }
  split.
  - exact (mvp_strip_typed_g Γ _ _ s0 hr hs).
  - intros x hx. exact (mvp_raise_typed_g Γ _ _ x hr hx).
Qed.
End StripSound.

(** ** The switched born compile over the key-only table *)
Section BixCompileS.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (sb : bool).
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (ik keys : list mvp_key).

(** The old-key field ([mvp_copy_field_m_sh]) with the switched reduct. *)
Definition mvp_copy_field_m_sh_s (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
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
      (mvp_red_sw Σ target sb (subst (List.rev k.2) q (subst_instance k.1.2 tc))))
  end.

(** The new-key field ([mvp_copy_field_K]) with the switched reduct. *)
Definition mvp_copy_field_K_s (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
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
      (mvp_red_sw Σ target sb (subst (List.rev k.2) q (subst_instance k.1.2 tc))))
  end.

Definition mvp_copy_field_bixk_s (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (tc : term) : nested_field_view :=
  match mvp_bixk_at Σ target md T C cmd k kc Tc q tc with
  | Some (_, ind', k', idx) =>
    nfv_container ind' k'.1.2 k'.2 (mvp_params_at (mvp_npars md) (#|kc| + q)) idx
      (mvp_base_in Σ (mvp_bkeys T) k' + ind'.(inductive_ind))
  | None =>
    if existsb (fun k0 => k == k0) keys then mvp_copy_field_m_sh_s C cmd k kc #|kc| q tc
    else mvp_copy_field_K_s T C cmd k kc #|kc| q tc
  end.

Definition mvp_copy_sort_sh_s (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (q : nat) (d : context_decl) : sort :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
  | mk_rec _ _ => mvp_cap_sort_u kc k.1.2 cmd d.(decl_sort)
  | mk_pi _ s1 s2 _ _ _ =>
    if mvp_cap_sorts_okb_u kc k.1.2 cmd then d.(decl_sort)
    else Sort.sort_of_product (subst_instance k.1.2 s1) (mvp_cap_sort_u kc k.1.2 cmd (subst_instance k.1.2 s2))
  | mk_fixed => mvp_src_sw Σ target sb (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)
  end.

Fixpoint mvp_copy_sorts_sh_s (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_copy_sort_sh_s C cmd k kc q d) d :: mvp_copy_sorts_sh_s C cmd k kc (S q) T
  end.

Definition mvp_copy_constructor_bixk_s (T : mvp_btab) C cmd k (kc : list nested_binder) (c : constructor_body)
  : ident * nested_constructor_view :=
  let m := #|kc| in
  (c.(cstr_name), nested_parameters_prepend kc
     (mvp_fields (mvp_copy_field_bixk_s T C cmd k kc (List.rev c.(cstr_args))) 0
       (mvp_copy_sorts_sh_s C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).

Definition mvp_copy_body_bixk_s (T : mvp_btab) C cmd k (kc : list nested_binder) (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := kc; nbv_indices := mvp_copy_indices k b;
     nbv_sort := mvp_cap_sort_u kc k.1.2 cmd (subst_instance k.1.2 b.(ind_sort));
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (mvp_copy_constructor_bixk_s T C cmd k kc) b.(ind_ctors) |}.

Definition mvp_copies_of_bixk_s (T : mvp_btab) (k : mvp_key) : list nested_body_view :=
  match mvp_container Σ k with
  | Some cmd => let kc := mvp_bcaps T k in map (mvp_copy_body_bixk_s T k.1.1 cmd k kc) cmd.(ind_bodies)
  | None => []
  end.

Definition mvp_copies_T_bixk_s (T : mvp_btab) : list nested_body_view :=
  concat (map (mvp_copies_of_bixk_s T) (mvp_bkeys T)).

End BixCompileS.

Section BixCompileF.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).
Context (ik keys : list mvp_key).

(** With the switch off, every piece is the old one. *)
Lemma mvp_copy_field_m_sh_s_false C cmd k kc m q tc :
  mvp_copy_field_m_sh_s false Σ target md ik keys C cmd k kc m q tc = mvp_copy_field_m_sh Σ target md ik keys C cmd k kc m q tc.
Proof. reflexivity. Qed.

Lemma mvp_copy_field_K_s_false T C cmd k kc m q tc :
  mvp_copy_field_K_s false Σ target md T C cmd k kc m q tc = mvp_copy_field_K Σ target md T C cmd k kc m q tc.
Proof. reflexivity. Qed.

Lemma mvp_copy_field_bixk_s_false T C cmd k kc Tc q tc :
  mvp_copy_field_bixk_s false Σ target md ik keys T C cmd k kc Tc q tc = mvp_copy_field_bixk Σ target md ik keys T C cmd k kc Tc q tc.
Proof.
  rewrite /mvp_copy_field_bixk_s /mvp_copy_field_bixk.
  destruct mvp_bixk_at as [[[[? ?] ?] ?]|] => //.
Qed.

Lemma mvp_copy_sort_sh_s_false C cmd k kc q d :
  mvp_copy_sort_sh_s false Σ target C cmd k kc q d = mvp_copy_sort_sh_u target C cmd k kc q d.
Proof. reflexivity. Qed.

Lemma mvp_copy_sorts_sh_s_false C cmd k kc q T :
  mvp_copy_sorts_sh_s false Σ target C cmd k kc q T = mvp_copy_sorts_sh_u target C cmd k kc q T.
Proof.
  induction T as [|d T IH] in q |- *; [reflexivity|].
  cbn [mvp_copy_sorts_sh_s mvp_copy_sorts_sh_u]. by rewrite IH mvp_copy_sort_sh_s_false.
Qed.

Lemma mvp_copy_constructor_bixk_s_false T C cmd k kc c :
  mvp_copy_constructor_bixk_s false Σ target md ik keys T C cmd k kc c = mvp_copy_constructor_bixk_u Σ target md ik keys T C cmd k kc c.
Proof.
  rewrite /mvp_copy_constructor_bixk_s /mvp_copy_constructor_bixk_u mvp_copy_sorts_sh_s_false //.
Qed.

Lemma mvp_copies_T_bixk_s_false T :
  mvp_copies_T_bixk_s false Σ target md ik keys T = mvp_copies_T_bixk_u Σ target md ik keys T.
Proof. reflexivity. Qed.
End BixCompileF.

Definition mvp_bshare_bixk_s {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} (sb : bool) (Σ : global_declarations)
  (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  let sh := mvp_share Σ kn target md in
  let T := mvp_btab_bixk Σ kn target md in
  let cps := mvp_copies_T_bixk_s sb Σ target md sh.(msh_ik) sh.(msh_keys) T in
  {| bsh_sh := sh ; bsh_T := T ; bsh_cps := cps ;
     bsh_mt := nested_declaration_block target md.(ind_universes) (mvp_params md) sh.(msh_origs) cps |}.

Lemma mvp_bshare_bixk_s_false {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} Σ kn target md :
  mvp_bshare_bixk_s false Σ kn target md = mvp_bshare_bixk_u Σ kn target md.
Proof. rewrite /mvp_bshare_bixk_s /mvp_bshare_bixk_u. by rewrite mvp_copies_T_bixk_s_false. Qed.

(** The run-88 certificate table ([mvp_bshare_bixk_n]) with the switch. *)
Definition mvp_bshare_bixk_ns {orc : mvp_orc} {hxf : mvp_hxf} (sb lamonly : bool) (Σ : global_declarations)
  (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  mvp_bshare_bixk_s (ft := mvp_ngen_copy_ft lamonly Σ kn target md) sb Σ kn target md.

Lemma mvp_bshare_bixk_ns_false {orc : mvp_orc} {hxf : mvp_hxf} lamonly Σ kn target md :
  mvp_bshare_bixk_ns false lamonly Σ kn target md = mvp_bshare_bixk_n lamonly Σ kn target md.
Proof. by rewrite /mvp_bshare_bixk_ns mvp_bshare_bixk_s_false mvp_bshare_bixk_n_eq. Qed.
