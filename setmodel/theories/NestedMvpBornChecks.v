(** * Decision F stage 3, layer 1 (run 59): the decidable checks over the born table

    The gate-side checks that a gate reading the born keys (decision F,
    stage 3) evaluates, computed once through a shared record built on top
    of [NestedMvpShare.mvp_share] (the inner keys, the old keys and the old
    originals are reused; only the born pass, the born copies and the born
    block are added).  NOT read by any gate yet: the consumers (constructor
    typing of a born-copy reference, the τ side) are the next layer, see the
    run 59 RESUME block of [NESTED_MODEL_HANDOFF.md].

    - [mvp_rec_fields_okb_b]: the recursive-field check of a container
      copy, where a fixed field that the born pass turns into a born-copy
      reference ([mvp_born_at] gives [Some]) is accepted like a recursive
      field (design §5: a born field is typed like a [mk_rec] field of the
      copy it references).
    - [mvp_container_capb_bsh]: the per-entry capture check
      ([mvp_container_capb_sh]) with that recursive-field check, read on the
      born block and the entry's own telescope.
    - [mvp_copy_capb_bsh], [mvp_copies_validb_bsh]: the copy conjuncts over
      the born table; [mvp_born_okb_bsh]: closure + both.

    Equations: [mvp_bshare_mt] (the shared born block is [mvp_compile_born]),
    [mvp_bshare_T] (its table is [mvp_btab_born]). *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations
  NestedSupportedTarget NestedMvpCompile NestedMvpInfer NestedMvpConv NestedMvpCvLead NestedMvpTarget NestedMvpShare
  NestedMvpShareChecks NestedMvpBorn.

Import PCUICEnvironment.

Section BornChecks.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

(** ** The shared born record *)
Record mvp_bshared := {
  bsh_sh : mvp_shared ;
  bsh_T : mvp_btab ;
  bsh_cps : list nested_body_view ;
  bsh_mt : mutual_inductive_body }.

Definition mvp_bshare_of (sh : mvp_shared) : mvp_bshared :=
  let ik := sh.(msh_ik) in
  let keys := sh.(msh_keys) in
  let T := mvp_born_pass Σ target md Σ (mvp_btab0 Σ kn target md ik keys) keys in
  let cps := mvp_copies_T Σ target md ik keys T in
  {| bsh_sh := sh ; bsh_T := T ; bsh_cps := cps ;
     bsh_mt := nested_declaration_block target md.(ind_universes) (mvp_params md) sh.(msh_origs) cps |}.

Definition mvp_bshare : mvp_bshared := mvp_bshare_of (mvp_share Σ kn target md).

Lemma mvp_bshare_T : bsh_T mvp_bshare = mvp_btab_born Σ kn target md.
Proof.
  rewrite /mvp_btab_born /mvp_btab_init /mvp_bkeys /mvp_btab0 map_map map_id. reflexivity.
Qed.

Lemma mvp_bshare_cps : bsh_cps mvp_bshare = mvp_copies_born Σ kn target md.
Proof. reflexivity. Qed.

Lemma mvp_bshare_mt : bsh_mt mvp_bshare = mvp_compile_born Σ kn target md.
Proof.
  rewrite /mvp_bshare /mvp_bshare_of /mvp_compile_born. cbn [bsh_mt].
  rewrite mvp_share_origs. reflexivity.
Qed.

(** ** The recursive-field check with born fields *)
Section RecB.
Context (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (Tc : context).
Let classify q t := mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q t.

Definition mvp_rec_field_oldb (q : nat) (t : term) : bool :=
  no_ind_occ C t || match classify q t with mk_fixed => false | _ => true end.

Fixpoint mvp_rec_fields_okb_b (q : nat) (F : context) : bool :=
  match F with
  | [] => true
  | d :: F =>
    (if mvp_rec_field_oldb q d.(decl_type) then true
     else isSome (mvp_born_at Σ target md T C cmd k kc Tc q d.(decl_type))) &&
    mvp_rec_fields_okb_b (S q) F
  end.

Lemma mvp_rec_fields_okb_b_of q F : mvp_rec_fields_okb C cmd q F -> mvp_rec_fields_okb_b q F.
Proof.
  induction F as [|d F IH] in q |- *; [done|]. cbn.
  move/andP => [h1 h2]. apply/andP; split; [|exact (IH _ h2)].
  rewrite /mvp_rec_field_oldb. by rewrite h1.
Qed.
End RecB.

Definition mvp_rec_ctors_okb_b (T : mvp_btab) (k : mvp_key) (kc : list nested_binder) (cmd : mutual_inductive_body) : bool :=
  mvp_ctors_allb cmd (fun Tc => mvp_rec_fields_okb_b T k.1.1 cmd k kc Tc 0 Tc).

(** ** The per-entry capture check *)
Definition mvp_container_capb_atl_bsh (T : mvp_btab) (ue : option LevelSet.t) (k : mvp_key)
  (cmd : mutual_inductive_body) (mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if closedu_instance 0 k.1.2 then
  if mvp_args_capb_mt ue Σ target md mt caps k cmd then
  if mvp_rec_ctors_okb_b T k caps cmd then
  if mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) then
  if mvp_lead_yb mvp_yx Σ k.1.1 cmd then
  if mvp_copy_indices_wb mvp_wx (mvp_copy_cv Σ) ue Σ k cmd then
    if mvp_beta_key_okb_y ue Σ target md mvp_yx (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd then true
    else if mvp_bx then
      mvp_beta_key_okb_wyl ue Σ target md mvp_yx (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
    else false
  else false else false else false else false else false else false.

Definition mvp_container_capb_bsh (T : mvp_btab) (k : mvp_key) (cmd mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if mvp_container_capb_atl_bsh T None k cmd mt caps then true
  else mvp_container_capb_atl_bsh T (Some (mvp_levels md cmd)) k cmd mt caps.

Lemma mvp_ctors_allb_impl cmd (p p' : context -> bool) :
  (forall c, p c -> p' c) -> mvp_ctors_allb cmd p -> mvp_ctors_allb cmd p'.
Proof.
  intros h a. apply (proj2 (mvp_ctors_allb_spec cmd _)). intros b c hb hc.
  apply h. exact (proj1 (mvp_ctors_allb_spec cmd _) a b c hb hc).
Qed.

Lemma mvp_container_capb_atl_bsh_of T ue k cmd mt caps :
  mvp_container_capb_atl_sh ue Σ k cmd target md mt caps -> mvp_container_capb_atl_bsh T ue k cmd mt caps.
Proof.
  rewrite /mvp_container_capb_atl_sh /mvp_container_capb_atl_bsh /mvp_rec_ctors_okb_b.
  destruct closedu_instance; [|done]. destruct mvp_args_capb_mt; [|done].
  destruct (mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0)) eqn:hr; [|done].
  rewrite (mvp_ctors_allb_impl cmd _ _ (fun Tc => mvp_rec_fields_okb_b_of T k.1.1 cmd k caps Tc 0 Tc) hr).
  exact id.
Qed.

Lemma mvp_container_capb_bsh_of T k cmd mt caps :
  mvp_container_capb_sh Σ k cmd target md mt caps -> mvp_container_capb_bsh T k cmd mt caps.
Proof.
  rewrite /mvp_container_capb_sh /mvp_container_capb_bsh.
  destruct (mvp_container_capb_atl_sh None _ _ _ _ _ _ _) eqn:h1.
  - by rewrite (mvp_container_capb_atl_bsh_of T _ _ _ _ _ h1).
  - intros h2. destruct mvp_container_capb_atl_bsh; [done|]. exact (mvp_container_capb_atl_bsh_of T _ _ _ _ _ h2).
Qed.

(** ** The copy conjuncts over the born table *)
Definition mvp_copy_capb_bsh (b : mvp_bshared) : bool :=
  forallb (fun e : mvp_key * list nested_binder => match mvp_container Σ e.1 with
    | Some cmd => mvp_container_capb_bsh b.(bsh_T) e.1 cmd b.(bsh_mt) e.2
    | None => true end) b.(bsh_T) &&
  mvp_copies_recb_sh target md #|b.(bsh_sh).(msh_origs)| b.(bsh_cps) &&
  mvp_caps_closedb_k Σ kn target md b.(bsh_sh).(msh_ik).

Definition mvp_copies_validb_bsh (b : mvp_bshared) : bool :=
  mvp_caps_okb_sh Σ kn target md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_tbl) &&
  mvp_copies_validb_in kn target b.(bsh_mt) #|b.(bsh_sh).(msh_origs)| (mvp_npars md) b.(bsh_cps).

Definition mvp_born_okb_bsh (b : mvp_bshared) : bool :=
  if mvp_born_closedb Σ target md b.(bsh_T) then
  if mvp_copies_validb_bsh b then mvp_copy_capb_bsh b else false else false.

End BornChecks.
