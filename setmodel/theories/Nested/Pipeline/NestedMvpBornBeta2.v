(** * Run 92 (D91-1): the born route with the oracle β certificates

    A second certificate table [mvp_ftab2] (certificates [mvp_nc2] of
    [NestedMvpNorm2], replayed by the sound [mvp_nred2]) is consulted
    before the run 16 reduct [mvp_ored]: when it has an entry for a fixed
    field that the target β recogniser does not reduce, and the entry
    replays, the field is read at the replayed reduct, at the field's own
    sort ([mvp_ored_b2_hit_typed]: the reduct is a type of the same sort
    and inhabits the same terms).  Otherwise the reduct is the old one.

    The switched walk / iterated table / compile of [NestedMvpBornStripC]
    and [NestedMvpBornFix] are restated over the new reduct (suffix [_b2],
    [_b3]); the definitions are copies with only the reduct changed.  The
    certificate generator for the new table is untrusted. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICAnnotatedCumulTyping.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpShare NestedMvpBorn
  NestedMvpBornChecks NestedMvpBornIx NestedMvpBornIxK NestedMvpBornIxW NestedMvpNorm NestedMvpNormGen
  NestedMvpBornStrip NestedMvpBornStripC NestedMvpBornFix
  NestedMvpBetaChain NestedMvpNorm2.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStrip.NestedMvpNormGenCopy MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFix.NestedMvpNormGenWl.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

(** ** The second table *)
(** [mvp_ftk] (run 120) is the mode flag of the born key of
    [NestedMvpBornNu.v]: on, arguments at sort-typed parameters are not
    moved (D118-1, option B); off, the run 107 key. *)
Class mvp_ftab2 := { mvp_ftl2 : list (term × mvp_nc2) ; mvp_ftk : bool }.
#[global] Instance mvp_ft2_nil : mvp_ftab2 | 100 := {| mvp_ftl2 := [] ; mvp_ftk := false |}.

Definition mvp_ft2cert {ft2 : mvp_ftab2} (t : term) : option mvp_nc2 :=
  option_map snd (find (fun p => p.1 == t) mvp_ftl2).

Section RedB2.
Context {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}.
Context (Σ : global_declarations) (target : kername).

(** The replayed reduct, if the second table certifies [t]. *)
Definition mvp_hit_b2 (t : term) : option term :=
  match mvp_ft2cert t with
  | Some c =>
    match mvp_beta target t with
    | Some _ => None
    | None => mvp_nred2 (nfl := mvp_ft_nfl) (lookup_global Σ) c t
    end
  | None => None
  end.

Definition mvp_ored_b2 (t : term) : term :=
  match mvp_hit_b2 t with Some t' => t' | None => mvp_ored Σ target t end.

Definition mvp_osrc_b2 (t : term) (s : sort) : sort :=
  match mvp_hit_b2 t with Some _ => s | None => mvp_osrc target t s end.

Definition mvp_red_sw_b2 (sb : bool) (t : term) : term :=
  let r := mvp_ored_b2 t in if sb && mvp_up_occ target r then mvp_strip_up r else r.

Definition mvp_src_sw_b2 (sb : bool) (t : term) (s : sort) : sort :=
  let r := mvp_ored_b2 t in
  if sb && mvp_up_occ target r then (match mvp_up_src r with Some s0 => s0 | None => s end)
  else mvp_osrc_b2 t s.

Definition mvp_born_red_b2 (sb : bool) (k : mvp_key) (q : nat) (tc : term) : term :=
  mvp_red_sw_b2 sb (subst (List.rev k.2) q (subst_instance k.1.2 tc)).

End RedB2.

(** With the empty second table, everything is the run 89 reduct. *)
Lemma mvp_hit_b2_nil {hxf : mvp_hxf} {ft : mvp_ftab} {orc : mvp_orc} Σ target t :
  mvp_hit_b2 (ft2 := mvp_ft2_nil) Σ target t = None.
Proof. reflexivity. Qed.
Lemma mvp_red_sw_b2_nil {hxf : mvp_hxf} {ft : mvp_ftab} {orc : mvp_orc} Σ target sb t :
  mvp_red_sw_b2 (ft2 := mvp_ft2_nil) Σ target sb t = mvp_red_sw2 Σ target sb t.
Proof. reflexivity. Qed.
Lemma mvp_src_sw_b2_nil {hxf : mvp_hxf} {ft : mvp_ftab} {orc : mvp_orc} Σ target sb t s :
  mvp_src_sw_b2 (ft2 := mvp_ft2_nil) Σ target sb t s = mvp_src_sw2 Σ target sb t s.
Proof. reflexivity. Qed.

(** ** Soundness of a hit: the replayed reduct is a type of the field's sort,
    and every inhabitant of it inhabits the field. *)
Section HitSound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σt : global_env_ext) (wfΣ : wf Σt).
Context {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}
  {hs : mvp_up_sound (global_ext_constraints Σt)}.
Context (Σ : global_declarations) (target : kername)
  (hlk : forall k d, lookup_global Σ k = Some d -> lookup_env Σt.1 k = Some d).

Lemma mvp_hit_b2_typed Γ t t' s :
  Σt ;;; Γ |- t : tSort s -> mvp_hit_b2 Σ target t = Some t' ->
  (Σt ;;; Γ |- t' : tSort s) × (forall x, Σt ;;; Γ |- x : t' -> Σt ;;; Γ |- x : t).
Proof.
  rw /mvp_hit_b2. intros ht.
  destruct (mvp_ft2cert t) as [c|]; [|discriminate].
  destruct (mvp_beta target t); [discriminate|]. intros hr.
  have hc := @mvp_nred2_sound (lookup_global Σ) mvp_ft_nfl orc cf gc pc pst gcc Σt wfΣ hlk hs c Γ t t' _ ht hr.
  pose proof (snd (conv_typing wfΣ Γ t t' _ hc)) as ht'.
  split; [exact ht'|].
  intros x hx. exact (type_Conv Σt Γ x t' t s hx ht (conv_Sym typing Σt Γ t t' (tSort s) hc)).
Qed.

Lemma mvp_ored_b2_hit_typed Γ t s :
  Σt ;;; Γ |- t : tSort s -> isSome (mvp_hit_b2 Σ target t) ->
  (Σt ;;; Γ |- mvp_ored_b2 Σ target t : tSort (mvp_osrc_b2 Σ target t s)) ×
  (forall x, Σt ;;; Γ |- x : mvp_ored_b2 Σ target t -> Σt ;;; Γ |- x : t).
Proof.
  rw /mvp_ored_b2 /mvp_osrc_b2. intros ht.
  destruct (mvp_hit_b2 Σ target t) as [t'|] eqn:e; [|discriminate]. intros _.
  exact (mvp_hit_b2_typed Γ t t' s ht e).
Qed.
End HitSound.

(** ** The walk, the iterated table and the compile over the new reduct *)
Section BornIxB2.
Context {hxf : mvp_hxf}.
Context (sb : bool).
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}.

Definition mvp_bixk_at_b2 (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (tc : term)
  : option (mvp_btab * inductive * mvp_key * list term) :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc with
  | mk_fixed => mvp_bixk_field Σ target md T (#|kc| + q) (mvp_born_capty Σ target k kc C cmd Tc q)
                  (mvp_born_red_b2 Σ target sb k q tc)
  | _ => None
  end.

Fixpoint mvp_bixk_fields_b2 (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (F : context) : mvp_btab :=
  match F with
  | [] => T
  | d :: F =>
    let T' := match mvp_bixk_at_b2 T C cmd k kc Tc q d.(decl_type) with Some r => r.1.1.1 | None => T end in
    mvp_bixk_fields_b2 T' C cmd k kc Tc (S q) F
  end.

Definition mvp_bixk_step_b2 (T : mvp_btab) (k : mvp_key) : mvp_btab :=
  match mvp_container Σ k with
  | Some cmd =>
    let kc := mvp_bcaps T k in
    fold_left (fun T b => fold_left (fun T c =>
      let Tc := List.rev c.(cstr_args) in mvp_bixk_fields_b2 T k.1.1 cmd k kc Tc 0 Tc)
      b.(ind_ctors) T) cmd.(ind_bodies) T
  | None => T
  end.

Fixpoint mvp_bixk_pass_b2 (Σr : global_declarations) (T : mvp_btab) (todo : list mvp_key) : mvp_btab :=
  match Σr with
  | [] => T
  | (c, _) :: Σr' =>
    let T' := fold_left mvp_bixk_step_b2 (filter (fun k => k.1.1 == c) todo) T in
    mvp_bixk_pass_b2 Σr' T' (filter (fun k => negb (k.1.1 == c)) todo ++ mvp_bkeys (skipn #|T| T'))
  end.

Definition mvp_btab_bixk_b2 : mvp_btab :=
  let T0 := mvp_btab_init Σ kn target md in mvp_bixk_pass_b2 Σ T0 (mvp_bkeys T0).

Definition mvp_bixk_closedb_b2 (T : mvp_btab) : bool :=
  (#|mvp_dedup (mvp_bkeys T)| =? #|T|) && forallb (fun k => #|mvp_bixk_step_b2 T k| =? #|T|) (mvp_bkeys T).
End BornIxB2.

Section BixCompileB2.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (sb : bool).
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (ik keys : list mvp_key).

(** The old-key field ([mvp_copy_field_m_sh]) with the switched reduct. *)
Definition mvp_copy_field_m_sh_b2 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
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
      (mvp_red_sw_b2 Σ target sb (subst (List.rev k.2) q (subst_instance k.1.2 tc))))
  end.

(** The new-key field ([mvp_copy_field_K]) with the switched reduct. *)
Definition mvp_copy_field_K_b2 (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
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
      (mvp_red_sw_b2 Σ target sb (subst (List.rev k.2) q (subst_instance k.1.2 tc))))
  end.

Definition mvp_copy_field_bixk_b2 (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (tc : term) : nested_field_view :=
  match mvp_bixk_at_b2 sb Σ target md T C cmd k kc Tc q tc with
  | Some (_, ind', k', idx) =>
    nfv_container ind' k'.1.2 k'.2 (mvp_params_at (mvp_npars md) (#|kc| + q)) idx
      (mvp_base_in Σ (mvp_bkeys T) k' + ind'.(inductive_ind))
  | None =>
    if existsb (fun k0 => k == k0) keys then mvp_copy_field_m_sh_b2 C cmd k kc #|kc| q tc
    else mvp_copy_field_K_b2 T C cmd k kc #|kc| q tc
  end.

Definition mvp_copy_sort_sh_b2 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (q : nat) (d : context_decl) : sort :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
  | mk_rec _ _ => mvp_cap_sort_u kc k.1.2 cmd d.(decl_sort)
  | mk_pi _ s1 s2 _ _ _ =>
    if mvp_cap_sorts_okb_u kc k.1.2 cmd then d.(decl_sort)
    else Sort.sort_of_product (subst_instance k.1.2 s1) (mvp_cap_sort_u kc k.1.2 cmd (subst_instance k.1.2 s2))
  | mk_fixed => mvp_src_sw_b2 Σ target sb (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)
  end.

Fixpoint mvp_copy_sorts_sh_b2 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_copy_sort_sh_b2 C cmd k kc q d) d :: mvp_copy_sorts_sh_b2 C cmd k kc (S q) T
  end.

Definition mvp_copy_constructor_bixk_b2 (T : mvp_btab) C cmd k (kc : list nested_binder) (c : constructor_body)
  : ident * nested_constructor_view :=
  let m := #|kc| in
  (c.(cstr_name), nested_parameters_prepend kc
     (mvp_fields (mvp_copy_field_bixk_b2 T C cmd k kc (List.rev c.(cstr_args))) 0
       (mvp_copy_sorts_sh_b2 C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).

Definition mvp_copy_body_bixk_b2 (T : mvp_btab) C cmd k (kc : list nested_binder) (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := kc; nbv_indices := mvp_copy_indices k b;
     nbv_sort := mvp_cap_sort_u kc k.1.2 cmd (subst_instance k.1.2 b.(ind_sort));
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (mvp_copy_constructor_bixk_b2 T C cmd k kc) b.(ind_ctors) |}.

Definition mvp_copies_of_bixk_b2 (T : mvp_btab) (k : mvp_key) : list nested_body_view :=
  match mvp_container Σ k with
  | Some cmd => let kc := mvp_bcaps T k in map (mvp_copy_body_bixk_b2 T k.1.1 cmd k kc) cmd.(ind_bodies)
  | None => []
  end.

Definition mvp_copies_T_bixk_b2 (T : mvp_btab) : list nested_body_view :=
  concat (map (mvp_copies_of_bixk_b2 T) (mvp_bkeys T)).

End BixCompileB2.

Definition mvp_bshare_bixk_b2 {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} (sb : bool) (Σ : global_declarations)
  (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  let sh := mvp_share Σ kn target md in
  let T := mvp_btab_bixk_b2 sb Σ kn target md in
  let cps := mvp_copies_T_bixk_b2 sb Σ target md sh.(msh_ik) sh.(msh_keys) T in
  {| bsh_sh := sh ; bsh_T := T ; bsh_cps := cps ;
     bsh_mt := nested_declaration_block target md.(ind_universes) (mvp_params md) sh.(msh_origs) cps |}.
Section BornFixB2.
Context {hxf : mvp_hxf}.
Context (sb : bool).
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}.

Fixpoint mvp_bixk_pass_b3 (Σr : global_declarations) (T : mvp_btab) (todo : list mvp_key)
  : mvp_btab * list mvp_key :=
  match Σr with
  | [] => (T, todo)
  | (c, _) :: Σr' =>
    let T' := fold_left (mvp_bixk_step_b2 sb Σ target md) (filter (fun k => k.1.1 == c) todo) T in
    mvp_bixk_pass_b3 Σr' T' (filter (fun k => negb (k.1.1 == c)) todo ++ mvp_bkeys (skipn #|T| T'))
  end.

Lemma mvp_bixk_pass_b3_fst Σr T todo :
  (mvp_bixk_pass_b3 Σr T todo).1 = mvp_bixk_pass_b2 sb Σ target md Σr T todo.
Proof. induction Σr as [|[c ?] Σr IH] in T, todo |- *; [reflexivity|]. cbn. apply IH. Qed.

(** One more pass on the leftover keys, while there are some and the
    table grows; the copy [Σc] of the environment is the measure. *)
Fixpoint mvp_bixk_iter_b3 (Σc : global_declarations) (T : mvp_btab) (todo : list mvp_key) : mvp_btab :=
  match Σc, todo with
  | [], _ => T
  | _, [] => T
  | _ :: Σc', _ =>
    let r := mvp_bixk_pass_b3 Σ T todo in
    if #|r.1| =? #|T| then r.1 else mvp_bixk_iter_b3 Σc' r.1 r.2
  end.

Definition mvp_bixk_left_b3 : list mvp_key :=
  let T0 := mvp_btab_init Σ kn target md in (mvp_bixk_pass_b3 Σ T0 (mvp_bkeys T0)).2.

Definition mvp_btab_bixk_b3 : mvp_btab :=
  let T0 := mvp_btab_init Σ kn target md in
  let r := mvp_bixk_pass_b3 Σ T0 (mvp_bkeys T0) in
  mvp_bixk_iter_b3 Σ r.1 r.2.
End BornFixB2.

(** ** The compile over the iterated table *)
Definition mvp_bshare_bixk_b3 {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} (sb : bool) (Σ : global_declarations)
  (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  let sh := mvp_share Σ kn target md in
  let T := mvp_btab_bixk_b3 sb Σ kn target md in
  let cps := mvp_copies_T_bixk_b2 sb Σ target md sh.(msh_ik) sh.(msh_keys) T in
  {| bsh_sh := sh ; bsh_T := T ; bsh_cps := cps ;
     bsh_mt := nested_declaration_block target md.(ind_universes) (mvp_params md) sh.(msh_origs) cps |}.

(** With the empty second table, the new compile IS the run 91 compile. *)
Lemma mvp_bshare_bixk_b3_nil {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} sb Σ kn target md :
  @mvp_bshare_bixk_b3 orc hxf ft mvp_ft2_nil sb Σ kn target md = mvp_bshare_bixk_s3 sb Σ kn target md.
Proof. reflexivity. Qed.
