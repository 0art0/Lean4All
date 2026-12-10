(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.SetModel.Nested.SupportedNestedSpec.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead.
Require MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer.
Require MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpILead.
Require MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpShare.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornTyping MetaRocq.SetModel.Nested.NestedMvpConv.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxC.
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool MetaRocq.SetModel.Nested.NestedMvpCapT.
(** * Run 87: the key-only born compile with the born-only capture sort test,
    and its field check with the conversion-aware index instance check

    Coordinator decisions of run 87:
    - D86-1 = (b): the copy of a born key keeps the container sort when every
      capture sort is below it by the universe oracle ([mvp_upb], sound by
      [mvp_up_sound]); the born-only test [mvp_cap_sorts_okb_u] adds that
      disjunct to [mvp_cap_sorts_okb], and the born compile over the key-only
      table ([NestedMvpBornIxK]) is restated with it ([mvp_bshare_bixk_u]).
      Nothing of the old compile or of the gate changes: every old definition
      is kept byte-identical; with the oracle [mvp_orc_none] the new
      definitions are the old ones ([mvp_cap_sorts_okb_u_none] ...).
    - The born field check uses [mvp_born_ixcvb] (run 86) on the whole index
      instance of the reference in place of [mvp_born_ixb]
      ([mvp_born_fieldb_cv]), and its [ctx_inst] conclusion types the copy
      reference in the compiled block ([born_copy_ref_typed_cv]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses.
From MetaRocq.SetModel Require Import GuardInst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornTyping NestedMvpConv
  NestedMvpBornIxK NestedMvpBornIxC.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

(** ** The born-only capture sort test (D86-1 (b)) *)
Section CapSortU.
Context {orc : mvp_orc}.

Definition mvp_cap_sort_okb_u (s : sort) (nb : nested_binder) : bool :=
  mvp_cap_sort_okb s nb || mvp_upb nb.(nb_sort) s.

Definition mvp_cap_sorts_okb_u (caps : list nested_binder) (ui : Instance.t) (cmd : mutual_inductive_body) : bool :=
  forallb (fun bc => forallb (mvp_cap_sort_okb_u bc.(ind_sort)@[ui]) caps) cmd.(ind_bodies).

Definition mvp_cap_sort_u (caps : list nested_binder) (ui : Instance.t) (cmd : mutual_inductive_body) (s : sort) : sort :=
  if mvp_cap_sorts_okb_u caps ui cmd then s else mvp_sort_lift caps s.

Lemma mvp_cap_sorts_okb_u_old caps ui cmd : mvp_cap_sorts_okb caps ui cmd -> mvp_cap_sorts_okb_u caps ui cmd.
Proof.
  rw /mvp_cap_sorts_okb /mvp_cap_sorts_okb_u => /forallb_forall h. apply forallb_forall => bc hbc.
  move: (h bc hbc) => /forallb_forall h'. apply forallb_forall => nb hnb. by rw /mvp_cap_sort_okb_u h'.
Qed.

Lemma mvp_cap_sort_u_old caps ui cmd s : mvp_cap_sorts_okb caps ui cmd -> mvp_cap_sort_u caps ui cmd s = mvp_cap_sort caps ui cmd s.
Proof. intros h. by rw /mvp_cap_sort_u /mvp_cap_sort (mvp_cap_sorts_okb_u_old _ _ _ h) h. Qed.

Lemma mvp_cap_sort_u_id caps ui cmd s : mvp_cap_sorts_okb_u caps ui cmd -> mvp_cap_sort_u caps ui cmd s = s.
Proof. rw /mvp_cap_sort_u. now intros ->. Qed.

Lemma mvp_cap_sort_u_relevance caps ui cmd s : relevance_of_sort (mvp_cap_sort_u caps ui cmd s) = relevance_of_sort s.
Proof. rw /mvp_cap_sort_u. destruct mvp_cap_sorts_okb_u; [reflexivity|apply mvp_sort_lift_relevance]. Qed.

(** Soundness of the new disjunct: a capture accepted by the born-only test
    fits in the copy sort. *)
Lemma mvp_cap_sort_okb_u_smaller {cf : checker_flags} φ {hup : mvp_up_sound φ} s nb :
  Sort.is_propositional s = false -> mvp_cap_sort_okb_u s nb -> constructor_arg_smaller φ nb.(nb_sort) s.
Proof.
  intros hs. rw /mvp_cap_sort_okb_u => /orP [h|h].
  - exact (mvp_cap_sort_okb_smaller φ s nb hs h).
  - right. exact (mvp_up_sound_prf _ _ h).
Qed.

End CapSortU.

(** With the oracle that accepts nothing, the born-only test is the old one. *)
Lemma mvp_cap_sorts_okb_u_none caps ui cmd :
  @mvp_cap_sorts_okb_u mvp_orc_none caps ui cmd = mvp_cap_sorts_okb caps ui cmd.
Proof.
  rw /mvp_cap_sorts_okb_u /mvp_cap_sorts_okb. apply forallb_ext => bc. apply forallb_ext => nb.
  by rw /mvp_cap_sort_okb_u /= orbF.
Qed.

Lemma mvp_cap_sort_u_none caps ui cmd s : @mvp_cap_sort_u mvp_orc_none caps ui cmd s = mvp_cap_sort caps ui cmd s.
Proof. by rw /mvp_cap_sort_u /mvp_cap_sort mvp_cap_sorts_okb_u_none. Qed.

(** ** The key-only born compile with the born-only capture sort *)
Section BixCompileU.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (ik keys : list mvp_key).

Definition mvp_copy_sort_sh_u (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (q : nat) (d : context_decl) : sort :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
  | mk_rec _ _ => mvp_cap_sort_u kc k.1.2 cmd d.(decl_sort)
  | mk_pi _ s1 s2 _ _ _ =>
    if mvp_cap_sorts_okb_u kc k.1.2 cmd then d.(decl_sort)
    else Sort.sort_of_product (subst_instance k.1.2 s1) (mvp_cap_sort_u kc k.1.2 cmd (subst_instance k.1.2 s2))
  | mk_fixed =>
    match mvp_beta_src_b target mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) with
    | Some b => b
    | None => d.(decl_sort)
    end
  end.

Fixpoint mvp_copy_sorts_sh_u (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_copy_sort_sh_u C cmd k kc q d) d :: mvp_copy_sorts_sh_u C cmd k kc (S q) T
  end.

Lemma mvp_copy_sort_sh_u_old C cmd k kc q d : mvp_cap_sorts_okb kc k.1.2 cmd ->
  mvp_copy_sort_sh_u C cmd k kc q d = mvp_copy_sort_sh target C cmd k kc q d.
Proof.
  intros h. rw /mvp_copy_sort_sh_u /mvp_copy_sort_sh.
  destruct mvp_classify; rw ?(mvp_cap_sort_u_old _ _ _ _ h) ?(mvp_cap_sorts_okb_u_old _ _ _ h) ?h //.
Qed.

Definition mvp_copy_constructor_bixk_u (T : mvp_btab) C cmd k (kc : list nested_binder) (c : constructor_body)
  : ident * nested_constructor_view :=
  let m := #|kc| in
  (c.(cstr_name), nested_parameters_prepend kc
     (mvp_fields (mvp_copy_field_bixk Σ target md ik keys T C cmd k kc (List.rev c.(cstr_args))) 0
       (mvp_copy_sorts_sh_u C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).

Definition mvp_copy_body_bixk_u (T : mvp_btab) C cmd k (kc : list nested_binder) (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := kc; nbv_indices := mvp_copy_indices k b;
     nbv_sort := mvp_cap_sort_u kc k.1.2 cmd (subst_instance k.1.2 b.(ind_sort));
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (mvp_copy_constructor_bixk_u T C cmd k kc) b.(ind_ctors) |}.

Definition mvp_copies_of_bixk_u (T : mvp_btab) (k : mvp_key) : list nested_body_view :=
  match mvp_container Σ k with
  | Some cmd => let kc := mvp_bcaps T k in map (mvp_copy_body_bixk_u T k.1.1 cmd k kc) cmd.(ind_bodies)
  | None => []
  end.

Definition mvp_copies_T_bixk_u (T : mvp_btab) : list nested_body_view :=
  concat (map (mvp_copies_of_bixk_u T) (mvp_bkeys T)).

Lemma mvp_copies_of_bixk_u_length T k : #|mvp_copies_of_bixk_u T k| = mvp_width Σ k.
Proof. rw /mvp_copies_of_bixk_u mvp_width_container. destruct (mvp_container Σ k); [apply length_map|reflexivity]. Qed.

Lemma mvp_copies_T_bixk_u_nth T k cmd b bc : In k (mvp_bkeys T) -> mvp_container Σ k = Some cmd ->
  nth_error cmd.(ind_bodies) b = Some bc ->
  nth_error (mvp_copies_T_bixk_u T) (mvp_base_in Σ (mvp_bkeys T) k + b) =
  Some (mvp_copy_body_bixk_u T k.1.1 cmd k (mvp_bcaps T k) bc).
Proof.
  intros hin hc hb.
  have hw : b < mvp_width Σ k by rw mvp_width_container hc; apply nth_error_Some_length in hb.
  have e : nth_error (mvp_copies_of_bixk_u T k) b = Some (mvp_copy_body_bixk_u T k.1.1 cmd k (mvp_bcaps T k) bc)
    by rw /mvp_copies_of_bixk_u hc nth_error_map hb.
  rw -e /mvp_copies_T_bixk_u. clear e hc hb. generalize (mvp_bkeys T) hin. intros K hK.
  induction K as [|k' K IH]; [destruct hK|]. cbn [map concat mvp_base_in].
  destruct (eqb_spec k k') as [<-|ne].
  - rw nth_error_app_lt //. now rw mvp_copies_of_bixk_u_length.
  - destruct hK as [->|hK]; [congruence|].
    rw nth_error_app_ge; rw mvp_copies_of_bixk_u_length; [lia|].
    rw -(IH hK). f_equal. lia.
Qed.

Lemma mvp_block_T_bixk_u_body univs T k cmd b bc : In k (mvp_bkeys T) -> mvp_container Σ k = Some cmd ->
  nth_error cmd.(ind_bodies) b = Some bc ->
  ∑ bt, (nth_error (nested_declaration_block target univs (mvp_params md) (mvp_originals Σ kn target md)
           (mvp_copies_T_bixk_u T)).(ind_bodies) (#|md.(ind_bodies)| + (mvp_base_in Σ (mvp_bkeys T) k + b)) = Some bt) ×
    (bt.(ind_sort) = mvp_cap_sort_u (mvp_bcaps T k) k.1.2 cmd bc.(ind_sort)@[k.1.2]) ×
    (bt.(ind_indices) = nested_binders_context (mvp_bcaps T k ++ mvp_copy_indices k bc)).
Proof.
  intros hin hc hb. cbn [nested_declaration_block ind_bodies]. rw nth_error_mapi.
  have lo : #|mvp_originals Σ kn target md| = #|md.(ind_bodies)| by rw /mvp_originals length_map.
  rw nth_error_app_ge; [lia|]. rw lo.
  replace (#|md.(ind_bodies)| + _ - #|md.(ind_bodies)|) with (mvp_base_in Σ (mvp_bkeys T) k + b) by lia.
  rw (mvp_copies_T_bixk_u_nth T k cmd b bc hin hc hb). cbn.
  eexists; split; [reflexivity|split; reflexivity].
Qed.

End BixCompileU.

Definition mvp_bshare_bixk_u {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} (Σ : global_declarations)
  (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  let sh := mvp_share Σ kn target md in
  let T := mvp_btab_bixk Σ kn target md in
  let cps := mvp_copies_T_bixk_u Σ target md sh.(msh_ik) sh.(msh_keys) T in
  {| bsh_sh := sh ; bsh_T := T ; bsh_cps := cps ;
     bsh_mt := nested_declaration_block target md.(ind_universes) (mvp_params md) sh.(msh_origs) cps |}.

(** ** The copy reference of the born-only compile, with its whole index instance

    In the block compiled by [mvp_bshare_bixk_u], the copy of body [b0] of a
    born key [k'] has the sort [mvp_cap_sort_u] and the index telescope
    [mvp_bixk_ixtele T k' bc] (captures, moved arguments, container indices).
    A reference applied to the parameters and to an index instance [idx] of
    that telescope (the [ctx_inst] given by [mvp_born_ixcvb_sound]) is typed
    at the copy sort.  The proof is the one of [copy_ref_typed_g]
    ([mvp_type_iind] and [copy_target_tele]), with the sort of the body
    abstracted; the instance is read on the whole telescope, so no splitting
    of [idx] into capture and index arguments is needed. *)
Section BornTypingU.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let D := Σ0.(declarations).
Context (ik keys : list mvp_key) (T : mvp_btab).
Let cps := mvp_copies_T_bixk_u D target md ik keys T.
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let Σt := arities_env Σ target mt.
Let uabs := abstract_ind_instance mt.
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context {hpxs : mvp_px_sound hxf}.
(* Run 117 (T3 / D116-3): the conversion oracle of the index test is a
   parameter, with its soundness [mvp_cvx_sound] (NestedMvpCtorTyping.v);
   both implicit, the instance [mvp_copy_cv D] being found by a hint. *)
Context {cvx : context -> Sort.t -> term -> term -> bool} {hcvx : mvp_cvx_sound Σ0 cvx}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hpa : forallb is_assumption md.(ind_params)).

Lemma mvp_bixk_ixtele_split ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) k' cmd' b0 bc'
  (hc : mvp_container D k' = Some cmd')
  (hcons : consistent_instance_ext Σ cmd'.(ind_universes) k'.1.2)
  (hb : nth_error cmd'.(ind_bodies) b0 = Some bc')
  (hix : mvp_copy_ix_wb mvp_wx cvx ue D k' bc') :
  mvp_bixk_ixtele T k' bc' = map nested_binder_decl (mvp_bcaps T k') ++ List.rev (mvp_key_indices k' bc').
Proof.
  have e := fst (copy_indices_wf Σ0 kn md wfΣ0 onI ue hue k' cmd' hc hcons b0 bc' hb hix).
  rw /mvp_bixk_ixtele /nested_binders_context List.rev_involutive map_app -e.
  by rw /nested_binders_context List.rev_involutive.
Qed.

Lemma copy_sort_u_wf ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) k' cmd'
  (hargs : mvp_args_capb_mt ue D target md mt (mvp_bcaps T k') k' cmd' = true) s :
  wf_sort Σ s -> wf_sort Σ (mvp_cap_sort_u (mvp_bcaps T k') k'.1.2 cmd' s).
Proof.
  intros hs. rw /mvp_cap_sort_u. destruct mvp_cap_sorts_okb_u; [exact hs|].
  destruct s as [| |u]; try exact hs. apply mvp_sort_lift_wf; [exact hs|].
  apply Forall_forall. intros nb hin.
  exact (typing_wf_sort (Σ := Σ) wfΣ0 (fst (copy_cap_typed Σ0 target md ue hue k' cmd' (mvp_bcaps T k') mt hargs nb hin))).
Qed.

Theorem born_copy_ref_typed_u ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) k' cmd' b0 bc'
  (hin : In k' (mvp_bkeys T)) (hc : mvp_container D k' = Some cmd')
  (hcons : consistent_instance_ext Σ cmd'.(ind_universes) k'.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (mvp_bcaps T k') k' cmd' = true)
  (hb : nth_error cmd'.(ind_bodies) b0 = Some bc')
  (hix : mvp_copy_ix_wb mvp_wx cvx ue D k' bc')
  (hs : wf_sort Σ bc'.(ind_sort)@[k'.1.2]) (Ξ : context) idx
  (hw : wf_local Σt (md.(ind_params) ,,, Ξ))
  (hi : ctx_inst (typing Σt) (md.(ind_params) ,,, Ξ) idx (mvp_bixk_ixtele T k' bc')) :
  Σt ;;; md.(ind_params) ,,, Ξ |- tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k' + b0))) uabs
    (mvp_params_at #|md.(ind_params)| #|Ξ| ++ idx) : tSort (mvp_cap_sort_u (mvp_bcaps T k') k'.1.2 cmd' bc'.(ind_sort)@[k'.1.2]).
Proof.
  destruct (mvp_block_T_bixk_u_body D kn target md ik keys univs T k' cmd' b0 bc' hin hc hb) as [bt [hbt [ebs ebi]]].
  rw -ebs. apply (mvp_type_iind Σ0 kn target md cps wfΣ0 hud onI hpa Ξ _ bt idx hbt);
    [rw ebs; exact (copy_sort_u_wf ue hue k' cmd' hargs _ hs)|exact hw|].
  rw ebi (copy_target_tele Σ0 kn target md cps wfΣ0 hud onI ue hue k' cmd' hc hcons (mvp_bcaps T k') mt hargs
    b0 bc' #|md.(ind_params)| #|Ξ| hb hix).
  rw -(mvp_bixk_ixtele_split ue hue k' cmd' b0 bc' hc hcons hb hix). exact hi.
Qed.

(** The born field check's index instance, run in the copy context with any
    sound conversion oracle at the lookup of [Σt], gives that typing. *)
Theorem born_copy_ref_typed_cv (wfΣt : wf Σt) {hupt : mvp_up_sound (global_constraints Σt.1)}
  (oki : universes_decl -> Instance.t -> bool)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σt) u -> consistent_instance_ext Σt ud u)
  (cv : context -> Sort.t -> term -> term -> bool) (hcv : mvp_cv_sound Σt cv)
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) (huet : mvp_ue_ok ue (global_ext_levels Σt)) k' cmd' b0 bc'
  (hin : In k' (mvp_bkeys T)) (hc : mvp_container D k' = Some cmd')
  (hcons : consistent_instance_ext Σ cmd'.(ind_universes) k'.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (mvp_bcaps T k') k' cmd' = true)
  (hb : nth_error cmd'.(ind_bodies) b0 = Some bc')
  (hix : mvp_copy_ix_wb mvp_wx cvx ue D k' bc')
  (hs : wf_sort Σ bc'.(ind_sort)@[k'.1.2]) (Ξ : context) idx
  (hw : wf_local Σt (md.(ind_params) ,,, Ξ))
  (hck : mvp_born_ixcvb (lookup_env Σt.1) oki cv ue (md.(ind_params) ,,, Ξ) T k' bc' idx) :
  Σt ;;; md.(ind_params) ,,, Ξ |- tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k' + b0))) uabs
    (mvp_params_at #|md.(ind_params)| #|Ξ| ++ idx) : tSort (mvp_cap_sort_u (mvp_bcaps T k') k'.1.2 cmd' bc'.(ind_sort)@[k'.1.2]).
Proof.
  apply (born_copy_ref_typed_u ue hue k' cmd' b0 bc' hin hc hcons hargs hb hix hs Ξ idx hw).
  exact (mvp_born_ixcvb_sound (lookup_env Σt.1) oki cv Σt wfΣt (fun _ => eq_refl) hoki hcv ue huet _ T k' bc' idx hck hw).
Qed.

End BornTypingU.

(** ** The born field check over the key-only table with the index instance
    check up to conversion

    As the run 63 field check [mvp_born_fieldb] of [NestedMvpBornChecks],
    read on the key-only walk [mvp_bixk_at] and the born-only compile
    [mvp_bshare_bixk_u]:
    - index instance: [mvp_born_ixcvb] on the WHOLE index instance [idx]
      (captures ++ moved ++ container indices) against the copy telescope
      [mvp_bixk_ixtele], in the copy context of the field [mvp_bixk_fctx q]
      (params ,,, captures ,,, the earlier copy fields, read as targets of
      the compiled block [mt]), at the lookup [lk] with the conversion
      oracle [cv] (on the real environment: [mvp_cv_d2]); it replaces
      [mvp_born_ixb] (which refuses indexed containers);
    - sort: the recorded copy field sort is the born-only copy sort of the
      referenced copy ([mvp_born_sortb_u]);
    - captures: [mvp_born_capb_bixk], the run 63 capture check on the
      key-only walk. *)
Section BornFieldCv.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (ik keys : list mvp_key) (mt : mutual_inductive_body) (norigs : nat).
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool)
  (cv : context -> Sort.t -> term -> term -> bool) (ue : option LevelSet.t).
Context (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (Tc : context).

Definition mvp_bixk_ftgt (q : nat) (tc : term) : term :=
  nested_field_target target (abstract_ind_instance mt) norigs (mvp_copy_field_bixk Σ target md ik keys T C cmd k kc Tc q tc).

Definition mvp_bixk_fctx (q : nat) : context :=
  md.(ind_params) ,,, nested_binders_context kc ,,,
  List.rev (mapi (fun q' d' => vass d'.(decl_name) d'.(decl_sort) (mvp_bixk_ftgt q' d'.(decl_type))) (firstn q Tc)).

Definition mvp_born_sortb_u (q : nat) (d : context_decl) (r : option (mvp_btab * inductive * mvp_key * list term)) : bool :=
  match r with
  | Some (_, ind', k', _) =>
    match mvp_bcontainer Σ ind' with
    | Some (c', b) =>
      let σ := mvp_copy_sort_sh_u target C cmd k kc q (mvp_set_sort (subst_instance k.1.2 d.(decl_sort)) d) in
      (σ == mvp_cap_sort_u (mvp_bcaps T k') k'.1.2 c' (subst_instance k'.1.2 b.(ind_sort))) &&
      (relevance_of_sort σ == relevance_of_sort d.(decl_sort))
    | None => false
    end
  | None => false
  end.

Definition mvp_born_capb_bixk (q : nat) (idx : list term) : bool :=
  forallb (fun t => match t with
    | tRel i =>
      if i <? q then
        match nth_error Tc (q - 1 - i) with
        | Some dc => no_ind_occ C dc.(decl_type) &&
            match mvp_bixk_at Σ target md T C cmd k kc Tc (q - 1 - i) dc.(decl_type) with None => true | Some _ => false end &&
            (mvp_born_red Σ target k (q - 1 - i) dc.(decl_type) ==
             mvp_beta_or_b target mvp_ssw (subst (List.rev k.2) (q - 1 - i) (subst_instance k.1.2 dc.(decl_type)))) &&
            closedn 0 (mvp_born_red Σ target k (q - 1 - i) dc.(decl_type))
        | None => false
        end
      else (i - q <? #|kc|) && match nth_error kc (#|kc| - 1 - (i - q)) with
        | Some b => closedn 0 b.(nb_type)
        | None => false
        end
    | _ => true
    end) idx.

Definition mvp_born_ixcv_at (q : nat) (r : option (mvp_btab * inductive * mvp_key * list term)) : bool :=
  match r with
  | Some (_, ind', k', idx) =>
    match mvp_bcontainer Σ ind' with
    | Some (_, b) => mvp_born_ixcvb lk oki cv ue (mvp_bixk_fctx q) T k' b idx
    | None => false
    end
  | None => false
  end.

Definition mvp_born_fieldb_cv (q : nat) (d : context_decl) : bool :=
  let r := mvp_bixk_at Σ target md T C cmd k kc Tc q d.(decl_type) in
  mvp_born_ixcv_at q r && mvp_born_sortb_u q d r &&
  match r with Some (_, _, _, idx) => mvp_born_capb_bixk q idx | None => false end.

(** Every born field of the copy passes. *)
Fixpoint mvp_born_fields_okb_cv (q : nat) (F : context) : bool :=
  match F with
  | [] => true
  | d :: F =>
    match mvp_bixk_at Σ target md T C cmd k kc Tc q d.(decl_type) with
    | Some _ => mvp_born_fieldb_cv q d
    | None => true
    end && mvp_born_fields_okb_cv (S q) F
  end.

(** The index instance of an accepted born field is an instance of the copy
    telescope (the hypothesis [hi] of [born_copy_ref_typed_u]). *)
Lemma mvp_born_fieldb_cv_inst q d : mvp_born_fieldb_cv q d ->
  ∑ T' ind' k' idx c' b, (mvp_bixk_at Σ target md T C cmd k kc Tc q d.(decl_type) = Some (T', ind', k', idx)) ×
    (mvp_bcontainer Σ ind' = Some (c', b)) × mvp_born_ixcvb lk oki cv ue (mvp_bixk_fctx q) T k' b idx.
Proof.
  rw /mvp_born_fieldb_cv /mvp_born_ixcv_at.
  destruct mvp_bixk_at as [[[[T' ind'] k'] idx]|]; [|move=> /=; rw ?andbF ?andFb //].
  destruct (mvp_bcontainer Σ ind') as [[c' b]|] eqn:e; [|move=> /=; rw ?andbF ?andFb //].
  move=> /andP [/andP [h _] _]. by exists T', ind', k', idx, c', b.
Qed.

End BornFieldCv.

Definition mvp_born_allb_cv_k {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} (Σ : global_declarations) (target : kername)
  (md : mutual_inductive_body) (ik keys : list mvp_key) (mt : mutual_inductive_body) (norigs : nat)
  lk oki cv ue (T : mvp_btab) (k : mvp_key) : bool :=
  match mvp_container Σ k with
  | Some cmd => let kc := mvp_bcaps T k in
    forallb (fun b => forallb (fun c => let Tc := List.rev c.(cstr_args) in
      mvp_born_fields_okb_cv Σ target md ik keys mt norigs lk oki cv ue T k.1.1 cmd k kc Tc 0 Tc) b.(ind_ctors)) cmd.(ind_bodies)
  | None => true
  end.

(** The born field check of a born-only compile record. *)
Definition mvp_born_allb_cv {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} (Σ : global_declarations) (target : kername)
  (md : mutual_inductive_body) lk oki cv ue (b : mvp_bshared) : bool :=
  forallb (mvp_born_allb_cv_k Σ target md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) b.(bsh_mt) #|b.(bsh_sh).(msh_origs)|
    lk oki cv ue b.(bsh_T)) (mvp_bkeys b.(bsh_T)).

Module NestedMvpBornSortA.
(** * Run 119, D118-1 option A: a capture whose type is a sort counts at
    that sort in the sort of the copy

    Every capture of a copy is an index of the copy and an argument of each
    of its constructors, so at given indices it takes one value.  What the
    copy's fibre needs is that value in the universe of the copy
    ([ModelFibreSmall.tsmallF_forced]), not the type of the capture.  For a
    capture [c : A] with [A : s] the value is in the universe of [s], so
    nothing changes.  For a capture [X : Type@{l}], declared at sort
    [Type@{l+1}], the value is a type of [Type@{l}]: it counts at
    [Type@{l}].

    [mvp_cap_sort_a] is [mvp_cap_sort_u] with that count.  Nothing consumes
    it yet: the born compile and the acceptance still use [mvp_cap_sort_u],
    and the copy at [mvp_cap_sort_a] does not satisfy [check_ind_sorts] of
    PCUIC (design/D118-1-copy-sort.md).  The old definitions are kept
    byte-identical; the new tests answer the old ones first. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWfUniverses.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpILead MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornTyping MetaRocq.SetModel.Nested.NestedMvpConv MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxC.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section CapSortA.
Context {orc : mvp_orc}.

(** The sort a capture is, when its type is a sort. *)
Definition mvp_cap_vsort (nb : nested_binder) : option sort :=
  match nb.(nb_type) with tSort s => Some s | _ => None end.

(** The sort a capture counts at. *)
Definition mvp_cap_asort (nb : nested_binder) : sort :=
  match mvp_cap_vsort nb with Some s' => s' | None => nb.(nb_sort) end.

Definition mvp_cap_sort_okb_a (s : sort) (nb : nested_binder) : bool :=
  if mvp_cap_sort_okb_u s nb then true
  else match mvp_cap_vsort nb with
       | Some s' => Sort.is_propositional s' || (s' == s) || mvp_upb s' s
       | None => false
       end.

Definition mvp_cap_sorts_okb_a (caps : list nested_binder) (ui : Instance.t) (cmd : mutual_inductive_body) : bool :=
  if mvp_cap_sorts_okb_u caps ui cmd then true
  else forallb (fun bc => forallb (mvp_cap_sort_okb_a bc.(ind_sort)@[ui]) caps) cmd.(ind_bodies).

Definition mvp_sort_lift_a (caps : list nested_binder) (s : sort) : sort :=
  match s with
  | sType _ => fold_left (fun a nb => Sort.sup a (mvp_cap_asort nb)) caps s
  | _ => s
  end.

Definition mvp_cap_sort_a (caps : list nested_binder) (ui : Instance.t) (cmd : mutual_inductive_body) (s : sort) : sort :=
  if mvp_cap_sorts_okb_a caps ui cmd then s else mvp_sort_lift_a caps s.

(** *** The old tests imply the new ones *)

Lemma mvp_cap_sort_okb_a_old s nb : mvp_cap_sort_okb_u s nb -> mvp_cap_sort_okb_a s nb.
Proof. rw /mvp_cap_sort_okb_a. by move=> ->. Qed.

Lemma mvp_cap_sorts_okb_a_old caps ui cmd : mvp_cap_sorts_okb_u caps ui cmd -> mvp_cap_sorts_okb_a caps ui cmd.
Proof. rw /mvp_cap_sorts_okb_a. by move=> ->. Qed.

Lemma mvp_cap_sort_a_old caps ui cmd s :
  mvp_cap_sorts_okb_u caps ui cmd -> mvp_cap_sort_a caps ui cmd s = mvp_cap_sort_u caps ui cmd s.
Proof. intros h. by rw /mvp_cap_sort_a /mvp_cap_sort_u (mvp_cap_sorts_okb_a_old _ _ _ h) h. Qed.

Lemma mvp_cap_sort_a_id caps ui cmd s : mvp_cap_sorts_okb_a caps ui cmd -> mvp_cap_sort_a caps ui cmd s = s.
Proof. rw /mvp_cap_sort_a. now intros ->. Qed.

(** *** Without a capture whose type is a sort, nothing changes *)

Definition mvp_cap_nosortb (nb : nested_binder) : bool :=
  match mvp_cap_vsort nb with Some _ => false | None => true end.

Lemma mvp_cap_sort_okb_a_nosort s nb : mvp_cap_nosortb nb -> mvp_cap_sort_okb_a s nb = mvp_cap_sort_okb_u s nb.
Proof.
  rw /mvp_cap_nosortb /mvp_cap_sort_okb_a. destruct (mvp_cap_vsort nb); [done|].
  by destruct (mvp_cap_sort_okb_u s nb).
Qed.

Lemma mvp_forallb_ext_in {A} (f g : A -> bool) l : (forall x, In x l -> f x = g x) -> forallb f l = forallb g l.
Proof.
  induction l as [|a l IH]; cbn; [reflexivity|]. intros h.
  rw (h a (or_introl eq_refl)) IH; [|reflexivity]. intros x hx. exact (h x (or_intror hx)).
Qed.

Lemma mvp_cap_sorts_okb_a_nosort caps ui cmd :
  forallb mvp_cap_nosortb caps -> mvp_cap_sorts_okb_a caps ui cmd = mvp_cap_sorts_okb_u caps ui cmd.
Proof.
  move=> /forallb_forall h. rw /mvp_cap_sorts_okb_a.
  destruct (mvp_cap_sorts_okb_u caps ui cmd) eqn:e; [reflexivity|]. rw -e /mvp_cap_sorts_okb_u.
  apply forallb_ext => bc. apply mvp_forallb_ext_in => nb hnb.
  exact (mvp_cap_sort_okb_a_nosort _ _ (h nb hnb)).
Qed.

Lemma mvp_sort_lift_a_nosort caps s : forallb mvp_cap_nosortb caps -> mvp_sort_lift_a caps s = mvp_sort_lift caps s.
Proof.
  rw /mvp_sort_lift_a /mvp_sort_lift. destruct s as [| |u]; try reflexivity.
  generalize (sType u). induction caps as [|nb caps IH]; intros a; cbn; [reflexivity|].
  move=> /andP [hnb hc]. rw (IH _ hc). f_equal. f_equal.
  move: hnb. rw /mvp_cap_nosortb /mvp_cap_asort. by destruct (mvp_cap_vsort nb).
Qed.

Lemma mvp_cap_sort_a_nosort caps ui cmd s :
  forallb mvp_cap_nosortb caps -> mvp_cap_sort_a caps ui cmd s = mvp_cap_sort_u caps ui cmd s.
Proof.
  intros h. by rw /mvp_cap_sort_a /mvp_cap_sort_u (mvp_cap_sorts_okb_a_nosort _ _ _ h) (mvp_sort_lift_a_nosort _ _ h).
Qed.

(** *** What an accepted capture provides

    Either the old bound on the sort of the capture, or the capture is a
    sort that is a proposition's or lies below the copy sort: the level
    check on the value of the capture. *)
Lemma mvp_cap_sort_okb_a_spec {cf : checker_flags} φ {hup : mvp_up_sound φ} s nb :
  Sort.is_propositional s = false -> mvp_cap_sort_okb_a s nb ->
  constructor_arg_smaller φ nb.(nb_sort) s \/
  exists s', nb.(nb_type) = tSort s' /\ (Sort.is_propositional s' \/ leq_sort φ s' s).
Proof.
  intros hs. rw /mvp_cap_sort_okb_a.
  destruct (mvp_cap_sort_okb_u s nb) eqn:e.
  - intros _. left. exact (mvp_cap_sort_okb_u_smaller φ s nb hs e).
  - rw /mvp_cap_vsort. destruct (nb_type nb) as [| | | s' | | | | | | | | | | | | | |  | | ]; try discriminate.
    intros h. right. exists s'. split; [reflexivity|].
    move: h => /orP [/orP [h|h]|h].
    + left. exact h.
    + right. destruct (eqb_spec s' s) as [e'|]; [|discriminate]. rw e'. reflexivity.
    + right. exact (mvp_up_sound_prf _ _ h).
Qed.

End CapSortA.

(** With the oracle that accepts nothing and no capture whose type is a
    sort, the new sort is the oldest one. *)
Lemma mvp_cap_sort_a_none caps ui cmd s :
  forallb mvp_cap_nosortb caps -> @mvp_cap_sort_a mvp_orc_none caps ui cmd s = mvp_cap_sort caps ui cmd s.
Proof. intros h. by rw (mvp_cap_sort_a_nosort _ _ _ _ h) mvp_cap_sort_u_none. Qed.
End NestedMvpBornSortA.

Module NestedMvpCapTSound.
(** * Run 124 (T1, L2a): the two instances of the capture-sort test

    The typing chain of the copies is generic in the per-binder capture-sort
    test [cso] ([NestedMvpCapT.v], Section CopyT of [NestedMvpCtorTyping.v],
    [NestedMvpBornBody.v]).  The only property of the test that the body
    checks read is [mvp_cso_sound]: an accepted capture is smaller than the
    sort of the body.  This file gives

    - the syntactic test [mvp_cap_sort_okb] (the gate's) as an instance,
      unconditionally ([mvp_cap_sort_okb_smaller], NestedMvpTarget.v);
    - the oracle test [mvp_cap_sort_okb_u] (the emitted born block's,
      NestedMvpBornIxW.v) as an instance under [mvp_up_sound];
    - the oracle definitions [mvp_cap_sorts_okb_u], [mvp_cap_sort_u],
      [mvp_copy_sort_sh_u] as the generic ones at [mvp_cap_sort_okb_u]
      (conversions). *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpCapT.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".

(** The soundness of a capture-sort test for the universe constraints [φ]. *)
Class mvp_cso_sound {cf : checker_flags} (φ : UnivConstraintSet.t) (cso : sort -> nested_binder -> bool) : Prop :=
  mvp_cso_sound_prf : forall s nb, Sort.is_propositional s = false -> cso s nb ->
    constructor_arg_smaller φ nb.(nb_sort) s.

#[export] Instance mvp_cso_sound_syn {cf : checker_flags} φ : mvp_cso_sound φ mvp_cap_sort_okb.
Proof. intros s nb. exact (mvp_cap_sort_okb_smaller φ s nb). Qed.

#[export] Instance mvp_cso_sound_u {cf : checker_flags} {orc : mvp_orc} φ {hup : mvp_up_sound φ} :
  mvp_cso_sound φ mvp_cap_sort_okb_u.
Proof. intros s nb. exact (mvp_cap_sort_okb_u_smaller φ s nb). Qed.

(** The capture sort of the generic chain, at a sound test, on a body sort:
    the identity when the test accepts all captures. *)
Lemma mvp_cso_sound_caps {cf : checker_flags} φ cso {hc : mvp_cso_sound φ cso} caps ui cmd bc :
  mvp_cap_sorts_okb_t cso caps ui cmd -> In bc cmd.(ind_bodies) ->
  Sort.is_propositional bc.(ind_sort)@[ui] = false ->
  forall nb, In nb caps -> constructor_arg_smaller φ nb.(nb_sort) bc.(ind_sort)@[ui].
Proof.
  rw /mvp_cap_sorts_okb_t. move/forallb_forall => h hb hs nb hnb.
  apply hc; [exact hs|]. exact (proj1 (forallb_forall _ _) (h bc hb) nb hnb).
Qed.

(** The oracle definitions are the generic ones at the oracle test. *)
Section OracleInstance.
Context {orc : mvp_orc}.
Lemma mvp_cap_sorts_okb_u_t caps ui cmd : mvp_cap_sorts_okb_u caps ui cmd = mvp_cap_sorts_okb_t mvp_cap_sort_okb_u caps ui cmd.
Proof. reflexivity. Qed.
Lemma mvp_cap_sort_u_t caps ui cmd s : mvp_cap_sort_u caps ui cmd s = mvp_cap_sort_t mvp_cap_sort_okb_u caps ui cmd s.
Proof. reflexivity. Qed.
Lemma mvp_copy_sort_sh_u_t {hxf : mvp_hxf} target C cmd k kc q d :
  mvp_copy_sort_sh_u target C cmd k kc q d = mvp_copy_sort_sh_t mvp_cap_sort_okb_u target C cmd k kc q d.
Proof. reflexivity. Qed.
Lemma mvp_copy_sorts_sh_u_t {hxf : mvp_hxf} target C cmd k kc q T :
  mvp_copy_sorts_sh_u target C cmd k kc q T = mvp_copy_sorts_sh_t mvp_cap_sort_okb_u target C cmd k kc q T.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rw IH. Qed.
End OracleInstance.
End NestedMvpCapTSound.
