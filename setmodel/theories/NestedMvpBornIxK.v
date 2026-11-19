(** * Run 85: born keys deduplicated by key only (decision D84-1 (b))

    The run 84 pass ([NestedMvpBornIx]) adds a born entry unless the
    identical (key, telescope) pair is present ([mvp_badd]); on the real
    environment two occurrences of the same key ([All] with three captures)
    carry capture telescopes that differ by delta-unfolding of a constant
    ([mfixpoint] vs [list (def ...)]), so the table holds the key twice and
    [mvp_bix_closedb] fails.  Decision D84-1 (b): the table keeps the FIRST
    telescope of a key ([mvp_badd_key]), and every occurrence telescope is
    checked convertible, binder by binder, to the table's
    ([mvp_bixk_capsb]), with the delta oracle [mvp_cv_d2] of
    [NestedMvpConvD] (sound by [mvp_cv_d2_sound]).  The soundness lemma
    [mvp_bixk_bcv_sound] retypes a capture argument typed against the
    occurrence binder against the table binder, which is the shape of the
    hypothesis of [born_copy_ref_typed].  The restriction is local to the
    born path; nothing upstream changes. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst
  PCUICTyping PCUICGuardSpecification PCUICClosed PCUICWfUniverses.
From MetaRocq.PCUIC Require PCUICWeakeningEnvTyp PCUICWeakeningTyp PCUICSubstitution.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn NestedMvpBornIx NestedMvpBornChecks
  NestedMvpInfer NestedMvpConv NestedMvpConvD.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Import PCUICEnvironment.

(** ** Key-only addition *)

Definition mvp_badd_key (k : mvp_key) (bs : list nested_binder) (T : mvp_btab) : mvp_btab :=
  if existsb (fun e => k == e.1) T then T else T ++ [(k, bs)].

Lemma mvp_badd_key_bcaps k k0 bs T : In k0 (mvp_bkeys T) -> mvp_bcaps (mvp_badd_key k bs T) k0 = mvp_bcaps T k0.
Proof.
  rw /mvp_badd_key. destruct existsb; [reflexivity|].
  induction T as [|[k1 b1] T IH]; [done|]. rw /mvp_bkeys /=. intros h.
  rw /mvp_bcaps /=. destruct (k0 == k1) eqn:e; [reflexivity|].
  apply IH. destruct h as [h|h]; [|exact h]. cbn in h. subst. by rw eqb_refl in e.
Qed.

Section BornIxK.
Context {hxf : mvp_hxf}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context {ft : mvp_ftab}.

Fixpoint mvp_bixk_norm (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (t : term) {struct t}
  : mvp_btab * term :=
  match t with
  | tInd ind u args =>
    let fix go (T : mvp_btab) (l : list term) : mvp_btab * list term :=
      match l with
      | [] => (T, [])
      | a :: l => let r := mvp_bixk_norm T d cty a in let r' := go r.1 l in (r'.1, r.2 :: r'.2)
      end in
    let r := go T args in
    match mvp_bix_key Σ target d cty (tInd ind u r.2) with
    | Some (ind', k', cs, bs, mvs) =>
      let T' := mvp_badd_key k' bs r.1 in
      match mvp_bcontainer Σ ind' with
      | Some (c, _) => (T', mvp_born_ref Σ target md T' d ind' k' (mvp_bix_idx cs mvs c r.2))
      | None => (T, t)
      end
    | None => (r.1, tInd ind u r.2)
    end
  | _ => (T, t)
  end.

Fixpoint mvp_bixk_norms (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (l : list term)
  : mvp_btab * list term :=
  match l with
  | [] => (T, [])
  | a :: l => let r := mvp_bixk_norm T d cty a in let r' := mvp_bixk_norms r.1 d cty l in (r'.1, r.2 :: r'.2)
  end.

Definition mvp_bixk_field (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (t : term)
  : option (mvp_btab * inductive * mvp_key * list term) :=
  if no_ind_occ target t then None else
  match t with
  | tInd ind u args =>
    if ind.(inductive_mind) == target then None else
    let r := mvp_bixk_norms T d cty args in
    match mvp_bix_key Σ target d cty (tInd ind u r.2) with
    | Some (ind', k', cs, bs, mvs) =>
      match mvp_bcontainer Σ ind' with
      | Some (c, _) => Some (mvp_badd_key k' bs r.1, ind', k', mvp_bix_idx cs mvs c r.2)
      | None => None
      end
    | None => None
    end
  | _ => None
  end.

Definition mvp_bixk_at (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (tc : term)
  : option (mvp_btab * inductive * mvp_key * list term) :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc with
  | mk_fixed => mvp_bixk_field T (#|kc| + q) (mvp_born_capty Σ target k kc C cmd Tc q) (mvp_born_red Σ target k q tc)
  | _ => None
  end.

Fixpoint mvp_bixk_fields (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (F : context) : mvp_btab :=
  match F with
  | [] => T
  | d :: F =>
    let T' := match mvp_bixk_at T C cmd k kc Tc q d.(decl_type) with Some r => r.1.1.1 | None => T end in
    mvp_bixk_fields T' C cmd k kc Tc (S q) F
  end.

Definition mvp_bixk_step (T : mvp_btab) (k : mvp_key) : mvp_btab :=
  match mvp_container Σ k with
  | Some cmd =>
    let kc := mvp_bcaps T k in
    fold_left (fun T b => fold_left (fun T c =>
      let Tc := List.rev c.(cstr_args) in mvp_bixk_fields T k.1.1 cmd k kc Tc 0 Tc)
      b.(ind_ctors) T) cmd.(ind_bodies) T
  | None => T
  end.

Fixpoint mvp_bixk_pass (Σr : global_declarations) (T : mvp_btab) (todo : list mvp_key) : mvp_btab :=
  match Σr with
  | [] => T
  | (c, _) :: Σr' =>
    let T' := fold_left mvp_bixk_step (filter (fun k => k.1.1 == c) todo) T in
    mvp_bixk_pass Σr' T' (filter (fun k => negb (k.1.1 == c)) todo ++ mvp_bkeys (skipn #|T| T'))
  end.

Definition mvp_btab_bixk : mvp_btab :=
  let T0 := mvp_btab_init Σ kn target md in mvp_bixk_pass Σ T0 (mvp_bkeys T0).

Definition mvp_bixk_closedb (T : mvp_btab) : bool :=
  (#|mvp_dedup (mvp_bkeys T)| =? #|T|) && forallb (fun k => #|mvp_bixk_step T k| =? #|T|) (mvp_bkeys T).

End BornIxK.

(** ** The born compile over the key-only table

    As [mvp_copies_T] / [mvp_compile_born] of [NestedMvpBorn], with the
    born field read by [mvp_bixk_at]: a born reference passes the captured
    variables, then the moved arguments, then the indices
    ([mvp_bix_idx]); the moved binders are capture binders of the copy, so
    the generic block is unchanged. *)
Section BixCompile.
Context {hxf : mvp_hxf}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context {ft : mvp_ftab}.
Context (ik keys : list mvp_key).

Definition mvp_copy_field_bixk (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (tc : term) : nested_field_view :=
  match mvp_bixk_at Σ target md T C cmd k kc Tc q tc with
  | Some (_, ind', k', idx) =>
    nfv_container ind' k'.1.2 k'.2 (mvp_params_at (mvp_npars md) (#|kc| + q)) idx
      (mvp_base_in Σ (mvp_bkeys T) k' + ind'.(inductive_ind))
  | None =>
    if existsb (fun k0 => k == k0) keys then mvp_copy_field_m_sh Σ target md ik keys C cmd k kc #|kc| q tc
    else mvp_copy_field_K Σ target md T C cmd k kc #|kc| q tc
  end.

Definition mvp_copy_constructor_bixk (T : mvp_btab) C cmd k (kc : list nested_binder) (c : constructor_body)
  : ident * nested_constructor_view :=
  let m := #|kc| in
  (c.(cstr_name), nested_parameters_prepend kc
     (mvp_fields (mvp_copy_field_bixk T C cmd k kc (List.rev c.(cstr_args))) 0
       (mvp_copy_sorts_sh target C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).

Definition mvp_copy_body_bixk (T : mvp_btab) C cmd k (kc : list nested_binder) (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := kc; nbv_indices := mvp_copy_indices k b;
     nbv_sort := mvp_cap_sort kc k.1.2 cmd (subst_instance k.1.2 b.(ind_sort));
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (mvp_copy_constructor_bixk T C cmd k kc) b.(ind_ctors) |}.

Definition mvp_copies_of_bixk (T : mvp_btab) (k : mvp_key) : list nested_body_view :=
  match mvp_container Σ k with
  | Some cmd => let kc := mvp_bcaps T k in map (mvp_copy_body_bixk T k.1.1 cmd k kc) cmd.(ind_bodies)
  | None => []
  end.

Definition mvp_copies_T_bixk (T : mvp_btab) : list nested_body_view :=
  concat (map (mvp_copies_of_bixk T) (mvp_bkeys T)).

End BixCompile.

(** The shared record of the born checks over the key-only table and its
    compile; the record-level checks of [NestedMvpBornChecks]
    ([mvp_copies_validb_bsh], [mvp_copy_capb_bsh], [mvp_origs_validb_bsh],
    [mvp_born_keyb]) read it unchanged. *)
Definition mvp_bshare_bixk {hxf : mvp_hxf} {ft : mvp_ftab} (Σ : global_declarations) (kn target : kername)
  (md : mutual_inductive_body) : mvp_bshared :=
  let sh := mvp_share Σ kn target md in
  let T := mvp_btab_bixk Σ kn target md in
  let cps := mvp_copies_T_bixk Σ target md sh.(msh_ik) sh.(msh_keys) T in
  {| bsh_sh := sh ; bsh_T := T ; bsh_cps := cps ;
     bsh_mt := nested_declaration_block target md.(ind_universes) (mvp_params md) sh.(msh_origs) cps |}.

Definition mvp_bix_compile {hxf : mvp_hxf} {ft : mvp_ftab} (Σ : global_declarations) (kn target : kername)
  (md : mutual_inductive_body) : mutual_inductive_body :=
  bsh_mt (mvp_bshare_bixk Σ kn target md).

(** ** The capture-conversion check *)

Section CapsCheck.
Context {orc : mvp_orc} (lk : kername -> option global_decl) (decls : global_declarations) (wfu : term -> bool).

(** An occurrence binder [bo] against the table binder [b]: identical, or
    both types closed, both sorted in the empty context, and the type of
    the occurrence convertible to the table's under the delta oracle (in
    the context of one variable of the occurrence type). *)
Definition mvp_bixk_an (s : sort) : aname := {| binder_name := nAnon; binder_relevance := relevance_of_sort s |}.

Definition mvp_bixk_bcvb (bo b : nested_binder) : bool :=
  mvp_binder_eqb bo b ||
  (closedn 0 bo.(nb_type) && closedn 0 b.(nb_type) && wfu bo.(nb_type) && wfu b.(nb_type) &&
   match mvp_infer_app lk mvp_poly_inst [] bo.(nb_type), mvp_infer_app lk mvp_poly_inst [] b.(nb_type) with
   | Some (tSort so), Some (tSort sb) =>
     mvp_cv_d2 lk mvp_poly_inst decls [vass (mvp_bixk_an so) so bo.(nb_type)] sb bo.(nb_type) b.(nb_type)
   | _, _ => false
   end).

Definition mvp_bixk_telb (bos bs : list nested_binder) : bool :=
  (#|bos| =? #|bs|) && forallb2 mvp_bixk_bcvb bos bs.

End CapsCheck.

(** The check over a table [T]: every (key, occurrence telescope) pair met
    by the run 84 walk ([mvp_bix_step], which records every distinct pair)
    from [T] is compatible with the table telescope of its key. *)
Definition mvp_bixk_capsb {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} (lk : kername -> option global_decl)
  (wfu : term -> bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) (T : mvp_btab) : bool :=
  forallb (fun k => forallb (fun e => mvp_bixk_telb lk Σ wfu e.2 (mvp_bcaps T e.1))
    (skipn #|T| (mvp_bix_step Σ target md T k))) (mvp_bkeys T).

(** ** Soundness *)

Section CapsSound.
Context {orc : mvp_orc} {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ) (lk : kername -> option global_decl)
  (hlk : forall k, lk k = lookup_env Σ.1 k) {hup : mvp_up_sound (global_constraints Σ.1)}
  (wfu : term -> bool) (hwfu : forall t, wfu t -> wf_universes Σ t)
  (Σt0 : global_env) (wft : wf Σt0) (hext : extends Σ.1 Σt0).

Lemma mvp_bixk_bcv_sound decls bo b Γ a :
  mvp_bixk_bcvb lk decls wfu bo b -> wf_local (Σt0, Σ.2) Γ ->
  (Σt0, Σ.2) ;;; Γ |- a : bo.(nb_type) -> (Σt0, Σ.2) ;;; Γ |- a : b.(nb_type).
Proof.
  rw /mvp_bixk_bcvb. destruct (mvp_binder_eqb bo b) eqn:he.
  { move=> _ _ ha. by rw -(mvp_binder_eqb_eq _ _ he). }
  cbn. move=> h wfΓ ha.
  move: h => /andP [/andP [/andP [/andP [cT cB] uT] uB] hm].
  destruct (mvp_infer_app lk mvp_poly_inst [] bo.(nb_type)) as [t1|] eqn:e1; [|discriminate].
  destruct t1; try discriminate. rename u into so.
  destruct (mvp_infer_app lk mvp_poly_inst [] b.(nb_type)) as [t2|] eqn:e2; [|discriminate].
  destruct t2; try discriminate. rename u into sb.
  have tT := mvp_infer_app_sound (gc := gc) lk mvp_poly_inst Σ hlk (@mvp_poly_inst_sound _ Σ) (hup := hup) _ [] _ e1 localenv_nil (hwfu _ uT).
  have tB := mvp_infer_app_sound (gc := gc) lk mvp_poly_inst Σ hlk (@mvp_poly_inst_sound _ Σ) (hup := hup) _ [] _ e2 localenv_nil (hwfu _ uB).
  have wfv : wf_local Σ [vass (mvp_bixk_an so) so bo.(nb_type)].
  { apply (localenv_cons_abs (na := mvp_bixk_an so) localenv_nil). split; [exact tt|]. exists so. split; [exact tT|]. constructor. cbn. split; [reflexivity|]. reflexivity. }
  have tR : Σ ;;; [vass (mvp_bixk_an so) so bo.(nb_type)] |- tRel 0 : bo.(nb_type).
  { have := type_Rel _ _ 0 _ wfv eq_refl. cbn. by rw lift_closed. }
  have tB' := PCUICWeakeningTyp.weaken_ctx (gcc := gcc) (wfΣ := wfΣ) (Γ := []) _ wfv tB.
  have hc := mvp_cv_d2_sound (pst := pst) (gcc := gcc) lk mvp_poly_inst Σ wfΣ hlk (@mvp_poly_inst_sound _ Σ) (hup := hup) decls _ _ _ _ hm wfv _ tR tB'.
  have hev := PCUICWeakeningEnvTyp.weakening_env_typing (gcc := gcc) Σ _ _ _ hc Σt0 wft hext.
  have hw := PCUICWeakeningTyp.weaken_ctx (gcc := gcc) (Σ := (Σt0, Σ.2)) (wfΣ := wft) Γ wfΓ hev.
  have hs := PCUICSubstitution.substitution0 (positivity_stable := pst) (gcc := gcc) (Σ := (Σt0, Σ.2)) (wfΣ := wft) hw ha.
  move: hs. rw /subst1 (subst_closedn _ _ _ cB) /= lift0_p. exact id.
Qed.

Lemma mvp_bixk_tel_sound decls bos bs Γ args :
  mvp_bixk_telb lk decls wfu bos bs -> wf_local (Σt0, Σ.2) Γ ->
  All2 (fun a nb => (Σt0, Σ.2) ;;; Γ |- a : nb.(nb_type)) args bos ->
  All2 (fun a nb => (Σt0, Σ.2) ;;; Γ |- a : nb.(nb_type)) args bs.
Proof.
  move=> /andP [_ h] wfΓ ha. induction ha in bs, h |- *.
  - destruct bs; [constructor|discriminate].
  - destruct bs as [|b bs]; [discriminate|]. move: h => /= /andP [h1 h2].
    constructor; [exact (mvp_bixk_bcv_sound decls _ _ _ _ h1 wfΓ r)|exact (IHha _ h2)].
Qed.

End CapsSound.
