(* Distributed under the terms of the MIT license. *)
(** * M6 (B3b): transfer of the source constructor fields to the compiled target

    A nested source block [md] named [kn], declared after [rest], is read by
    [nested_step g0 kn tg mt] through its MVP compilation
    [mt := mvp_compile rest kn tg md], installed as [(tg, mt) :: rest] and
    read by [block_step g0 tg mt] (B2, [nested_target_step]).  This file
    proves that a source constructor field and the corresponding compiled
    field denote the same set:

    - fixed fields are renamed ([GR.nested_step_interp_renamed]);
    - a container occurrence [tInd (C,b) ui args] is compiled to a reference
      to the copy [o + base + b] of the target; both denote the container
      read at the occurrence instance and arguments
      ([GR.nested_compiled_block_realization],
      certificate [mvp_compile_copies_certb]).

    The transfer is stated for monomorphic source blocks under the decidable
    [mvp_transfer_okb].  Since G2 the nested occurrences may carry any
    universe instance [ui] (universe-polymorphic containers): [ui] is
    closed ([mvp_copy_okb]) and consistent (hypothesis [keys_consistent],
    derived from typing by [mvp_key_consistent]) (see "MVP restriction" in NESTED_MODEL_HANDOFF.md). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICInductiveRenaming PCUICInductiveRenamingFacts PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnv.
From MetaRocq.SetModel Require Import SetTheory SetLogic SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import ModelNestedContainerRealization ModelNestedBlockRealization.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpTarget ModelNestedMvpCorr ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import NestedMvpCtorTyping NestedMvpBodyCheck.

Module ModelNestedSourceTransfer (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedMvpCorr.ModelNestedMvpCorr Z C.
Import L.
Set Default Goal Selector "!".

(** A consistent instance stays consistent under more local constraints. *)
Lemma consistent_instance_ext_mono_ext {cf : checker_flags} (Σ : global_env) φ univs u :
  consistent_instance_ext (Σ, Monomorphic_ctx) univs u -> consistent_instance_ext (Σ, φ) univs u.
Proof.
  destruct univs as [|[names ctrs]]; cbn; [easy|]. intros [hl [hlen hv]].
  split; [|split; [exact hlen|]].
  - eapply forallb_impl; [|exact hl]. intros l _ hs. apply LevelSet.subset_spec in hs. apply LevelSet.subset_spec.
    intros x hx. specialize (hs x hx). unfold global_ext_levels in *. cbn in *.
    apply LevelSet.union_spec in hs. apply LevelSet.union_spec. destruct hs as [hs|hs]; [|now right].
    cbn in hs. apply LevelSet.empty_spec in hs; easy.
  - eapply valid_subset; [|exact hv]. unfold global_ext_constraints. cbn. intros x hx.
    apply UnivConstraintSet.union_spec in hx. apply UnivConstraintSet.union_spec.
    destruct hx as [hx|hx]; [|now right]. cbn in hx. apply UnivConstraintSet.empty_spec in hx; easy.
Qed.

(** The decidable transfer restriction: the occurrence certificates of
    [mvp_compile_copies_certb] and a monomorphic source block. *)
(** The parameter types mention neither the block nor its target name. *)
Definition mvp_params_noocb (kn tg : kername) (md : mutual_inductive_body) : bool :=
  forallb (fun d => no_ind_occ kn d.(decl_type) && no_ind_occ tg d.(decl_type)) md.(ind_params).

Section TransferX.
Context {hxf : NestedMvpIContainer.mvp_hxf}.
Definition mvp_transfer_okb (rest : global_declarations) kn tg md : bool :=
  mvp_occurrences_okb rest kn tg md && mvp_monomorphicb md && mvp_counts_okb rest kn tg md.

End TransferX.
(** G5 stage 2: the actual parameters of a container occurrence (its key
    arguments) do not mention the earlier fields [0, q); its index arguments
    may. *)
Definition mvp_key_free (rest : global_declarations) (q : nat) (t : term) : bool :=
  match t with
  | tInd ind _ args => forallb (noccur_between 0 q) (firstn (mvp_ind_npars rest ind args) args)
  | _ => true
  end.

(** Every [mvp_icontainer] is an [iblock_shape] (for any selection). *)
Lemma mvp_icontainer_iblock_shape cdecl sel : mvp_icontainer cdecl -> iblock_shape cdecl sel.
Proof.
  move/mvp_icontainer_spec => [_ count params bodies]. split; [exact count|exact (bodies_assumption_context _ params)|].
  intros b body hb. move: (proj1 (Forall_forall _ _) bodies body (nth_error_In _ _ hb)) => [hp hc].
  split; [exact hp|]. intros k cd hk _. apply Forall_rev.
  exact (proj1 (Forall_forall _ _) hc cd (nth_error_In _ _ hk)).
Qed.

(** Decision (a): every reference [tInd kn j] (more generally every
    reference to the block [kn]) in a source constructor argument is in
    range, [j < #|ind_bodies md|].  Implied by typing; checked here. *)
Definition mvp_bounded_okb (kn : kername) (md : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (fun c => forallb (fun d =>
    ind_occ_ok (kn_bounded kn #|md.(ind_bodies)|) d.(decl_type)) c.(cstr_args)) b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_bounded_okb_spec kn md : mvp_bounded_okb kn md ->
  forall b c d, In b md.(ind_bodies) -> In c b.(ind_ctors) -> In d c.(cstr_args) ->
  ind_occ_ok (kn_bounded kn #|md.(ind_bodies)|) d.(decl_type).
Proof.
  move=> /forallb_forall h b c d hb hc hd.
  move: (h b hb) => /forallb_forall /(_ c hc) /forallb_forall /(_ d hd). exact.
Qed.

(** G4: the constructor result indices of the source mention neither the
    target name nor out-of-range references to the block ([src_occb]).
    Vacuous for index-free sources. *)
Definition mvp_indices_okb (kn tg : kername) (md : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (fun c => forallb (src_occb kn tg #|md.(ind_bodies)|) c.(cstr_indices)) b.(ind_ctors) &&
    forallb (fun d => is_assumption d && src_occb kn tg #|md.(ind_bodies)| d.(decl_type)) b.(ind_indices))
    md.(ind_bodies).

Lemma mvp_indices_okb_spec kn tg md : mvp_indices_okb kn tg md ->
  forall b c t, In b md.(ind_bodies) -> In c b.(ind_ctors) -> In t c.(cstr_indices) -> src_occb kn tg #|md.(ind_bodies)| t.
Proof.
  move=> /forallb_forall h b c t hb hc ht.
  move: (h b hb) => /andP [/forallb_forall /(_ c hc) /forallb_forall /(_ t ht) e _]. exact e.
Qed.

Lemma mvp_indices_okb_body kn tg md : mvp_indices_okb kn tg md -> forall b, In b md.(ind_bodies) ->
  forallb (fun d => is_assumption d && src_occb kn tg #|md.(ind_bodies)| d.(decl_type)) b.(ind_indices).
Proof. move=> /forallb_forall h b hb. by move: (h b hb) => /andP [_ e]. Qed.

Lemma mvp_indices_okb_of_empty kn tg md :
  (forall b, In b md.(ind_bodies) -> b.(ind_indices) = []) ->
  (forall b c, In b md.(ind_bodies) -> In c b.(ind_ctors) -> c.(cstr_indices) = []) -> mvp_indices_okb kn tg md.
Proof.
  intros hi h. apply forallb_forall. intros b hb. rw (hi b hb) andb_true_r.
  apply forallb_forall. intros c hc. by rw (h b c hb hc).
Qed.

(** The pre-G4 restriction (no index on the bodies nor on the constructor
    results) implies it. *)
Lemma mvp_indices_okb_of_source kn tg md :
  mvp_block_nil_indicesb md -> mvp_source_nil_indicesb md -> mvp_indices_okb kn tg md.
Proof.
  move=> /forallb_forall hbi /forallb_forall hci. apply mvp_indices_okb_of_empty.
  { intros b hb. move: (hbi b hb). by destruct (ind_indices b). }
  intros b c hb hc. move: (hci b hb) => /forallb_forall /(_ c hc). by destruct (cstr_indices c).
Qed.


Lemma mvp_bounded_okb_complete kn md :
  (forall b c d, In b md.(ind_bodies) -> In c b.(ind_ctors) -> In d c.(cstr_args) ->
     ind_occ_ok (kn_bounded kn #|md.(ind_bodies)|) d.(decl_type)) -> mvp_bounded_okb kn md.
Proof.
  intros h. apply/forallb_forall => b hb. apply/forallb_forall => c hc. apply/forallb_forall => d hd.
  exact (h b c d hb hc hd).
Qed.

Module ST.
Section WithOrc1.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.


Lemma map_eqS {A} (f h : A -> ZFSet) (l : list A) :
  (forall a, In a l -> f a ≡ h a) -> map f l ≡ map h l.
Proof.
  induction l as [|a l IH]; cbn; intros e; [reflexivity|].
  refine (transpS (fun x => f a :: map f l ≡ x :: map h l) (e a (or_introl eq_refl)) _).
  exact (transpS (fun y => f a :: map f l ≡ f a :: y) (IH (fun b hb => e b (or_intror hb))) (eqS_refl _)).
Qed.

(** A telescope of assumptions is read identically after renaming the
    source block to the target (G4: the indices of an original). *)
Lemma tsat_renamed g0 kn tg mt nb v T γ γ' bs :
  forallb (fun d => is_assumption d && src_occb kn tg nb d.(decl_type)) T ->
  (forall i, γ i ≡ γ' i) ->
  tsat (nested_step g0 kn tg mt nb) v T γ bs ↔
  tsat (block_step g0 tg mt) v (map (fun d => nested_binder_decl (mvp_index_binder kn tg d)) T) γ' bs.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; cbn; [intros; split; intros h; exact h|].
  intros hc e. destruct (andb_prop _ _ hc) as [hc1 hT]. destruct (andb_prop _ _ hc1) as [ha ho].
  unfold is_assumption in ha. destruct (decl_body d); [discriminate|]. cbn.
  have hi := trans (GR.nested_step_interp_renamed g0 kn tg mt nb v γ _ ho) (interp_ext _ _ _ _ _ e).
  have IH' := IH _ _ (tl bs) hT (scons_ext _ _ _ _ (eqS_refl (hd ∅ bs)) e).
  split; intros [h1 h2]; split.
  - exact (transpS (fun X => _ ∈ X) hi h1).
  - exact (fstS IH' h2).
  - exact (transpS (fun X => _ ∈ X) (sym hi) h1).
  - exact (sndS IH' h2).
Qed.

Lemma wfm_container_args P n : forallb (wfm P n) (container_args n 0).
Proof.
  unfold container_args. apply forallb_forall. intros x hx. apply in_map_iff in hx as [p [<- hp]].
  apply in_seq in hp. cbn. apply Nat.ltb_lt. lia.
Qed.

(** Lowering a term that does not mention the [q] innermost locals. *)
Lemma interp_lower g v γ q b : noccur_between 0 q b ->
  interp g v γ b ≡ interp g v (fun i => γ (q + i)) (mvp_lower q b).
Proof.
  intros hb. unfold mvp_lower. apply sym. refine (trans (interp_subst g v _ 0 b _) _).
  apply (interp_noccur g v b (fun i => i <? q)).
  - intros k hk. apply Nat.ltb_lt in hk. apply (noccur_between_sub b 0 q k 1 hb); lia.
  - intros i hi. apply Nat.ltb_ge in hi. unfold subst_env.
    destruct (Nat.ltb_spec i 0); [lia|].
    rw List.repeat_length Nat.sub_0_r.
    destruct (Nat.ltb_spec i q); [lia|].
    now replace (q + (i - q)) with i by lia.
Qed.

Lemma mvp_lower_rename f q a : mvp_lower q (nested_map_names f a) = nested_map_names f (mvp_lower q a).
Proof. by rw /mvp_lower nested_map_names_subst map_repeat. Qed.

Lemma Forall2_in_left {A B} (P : A -> B -> Prop) l l' x : Forall2 P l l' -> In x l -> exists y, P x y.
Proof. induction 1; cbn; [easy|]. intros [<-|h]; [now eexists|now apply IHForall2]. Qed.


Lemma assumption_context_forallb Γ : PCUICLiftSubst.assumption_context Γ -> forallb is_assumption Γ.
Proof. induction 1; cbn; [reflexivity|exact IHassumption_context]. Qed.

Lemma tenv_assumptions g v g' v' T T' γ bs :
  forallb is_assumption T -> forallb is_assumption T' -> #|T| = #|T'| ->
  forall i, tenv g v T γ bs i ≡ tenv g' v' T' γ bs i.
Proof.
  induction T as [|d T IH] in T', γ, bs |- *; destruct T' as [|d' T']; cbn; try discriminate; [reflexivity|].
  rw /is_assumption. destruct (decl_body d), (decl_body d'); try discriminate.
  intros h h' hl. apply IH; [exact h|exact h'|lia].
Qed.

Lemma tenv_assumptions_env g v g' v' T T' γ γ' bs :
  forallb is_assumption T -> forallb is_assumption T' -> #|T| = #|T'| -> (forall i, γ i ≡ γ' i) ->
  forall i, tenv g v T γ bs i ≡ tenv g' v' T' γ' bs i.
Proof.
  induction T as [|d T IH] in T', γ, γ', bs |- *; destruct T' as [|d' T']; cbn; try discriminate;
    [intros _ _ _ e; exact e|].
  rw /is_assumption. destruct (decl_body d), (decl_body d'); try discriminate.
  intros h h' hl e. apply IH; [exact h|exact h'|lia|]. apply scons_ext; [reflexivity|exact e].
Qed.

Lemma nondep_fields_nth n T i d : nondep_fields n T -> nth_error T i = Some d ->
  decl_body d = None /\ noccur_between 0 (n + i) (decl_type d).
Proof.
  induction T as [|d' T IH] in n, i |- *; [destruct i; discriminate|]. cbn.
  destruct (decl_body d') eqn:hb; [discriminate|]. move=> /andP [hno hT].
  destruct i as [|i]; cbn.
  - intros [= <-]. rw Nat.add_0_r. now split.
  - intros hi. rw -plus_n_Sm -Nat.add_succ_l. exact (IH _ _ hT hi).
Qed.

Lemma nested_fields_length tg u o f q L res :
  #|nested_constructor_fields tg u o (mvp_fields f q L res)| = #|L|.
Proof. induction L in q |- *; cbn; [reflexivity|]. now rw IHL. Qed.

Lemma nested_fields_result f q L res :
  nested_constructor_result (mvp_fields f q L res) = res (q + #|L|).
Proof. induction L in q |- *; cbn; [now rw Nat.add_0_r|]. rw IHL. now rw -plus_n_Sm. Qed.

Lemma context_assumptions_forallb Γ : forallb is_assumption Γ -> context_assumptions Γ = #|Γ|.
Proof.
  induction Γ as [|d Γ IH]; cbn; [reflexivity|]. rw /is_assumption.
  destruct (decl_body d); [discriminate|]. intros h. now rw IH.
Qed.

Lemma nested_fields_assumptions tg u o f q L res :
  forallb is_assumption (nested_constructor_fields tg u o (mvp_fields f q L res)).
Proof. induction L in q |- *; cbn; [reflexivity|]. exact (IHL _). Qed.

Section Container.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn tg : kername) (md : mutual_inductive_body) (g0 : genv) (hftnil : NestedMvpCompile.mvp_ftl = []).
Let mt := mvp_compile rest kn tg md.
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let gt := block_step g0 tg mt.
Let gs := nested_step g0 kn tg mt #|md.(ind_bodies)|.
Context (wft : wf Σt) (modeled : realized_env_model Σt gt) (ne : kn <> tg) (ftg : fresh_global tg rest)
  (sht : forall sel, iblock_shape mt sel)
  (transfer : mvp_transfer_okb rest kn tg md)
  (hcx : NestedMvpIContainer.mvp_cx = false) (hssw : NestedMvpIContainer.mvp_ssw = false)
  (copy : mvp_copy_okb rest kn tg md)
  (deps : mvp_deps_okb rest kn tg md)
  (keys_consistent : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     consistent_instance_ext (mk_global_env univs rest retro, md.(ind_universes)) cmd.(ind_universes) k.1.2)
  φ v (valid : satisfies v (global_ext_constraints (Σt, φ))).
Let w := subst_instance_valuation [] v.
Let np := #|md.(ind_params)|.

Lemma target_selection_copies b : mvp_target_selection md b = true -> #|mvp_originals rest kn tg md| <= b.
Proof. rw /mvp_target_selection mvp_originals_length. by move/Nat.leb_le. Qed.

Let shs := sht (mvp_target_selection md).
Let shs0 := iblock_shape_block_shape_none tg mt (mvp_target_selection md) shs.

Lemma declared_target : declared_minductive Σt tg mt.
Proof. rw /declared_minductive /lookup_env /=. now left. Qed.

Lemma declared_rest C cmd : lookup_global rest C = Some (InductiveDecl cmd) -> declared_minductive Σt C cmd.
Proof.
  intros hl. rw /declared_minductive /lookup_env /=. right.
  exact (lookup_global_Some_if_In _ _ _ hl).
Qed.

Lemma target_npars : mt.(ind_npars) = np.
Proof. by rw /mt /= /mvp_params List.length_rev length_map. Qed.

Lemma source_mono : md.(ind_universes) = Monomorphic_ctx.
Proof. move: transfer => /andP [/andP [_ /mvp_monomorphicb_spec h] _]. exact h. Qed.

Lemma target_instance : consistent_instance_ext (Σt, φ) mt.(ind_universes) [].
Proof. cbn. rw source_mono. reflexivity. Qed.

Lemma source_instance : consistent_instance_ext (Σt, φ) md.(ind_universes) [].
Proof. rw source_mono. reflexivity. Qed.

(** A container occurrence denotes the copy it is compiled to. *)
Theorem container_field_transfer g q t ind k Bs γ :
  mvp_occurrence rest kn tg md g q t = Some (ind, k) -> In k (mvp_keys rest kn tg md) ->
  mvp_key_free rest q t -> src_occb kn tg #|md.(ind_bodies)| t ->
  #|Bs| = np -> pars_fit gt mt w Bs -> (forall i, γ (q + i) ≡ penv gt w mt Bs i) ->
  interp gs w γ t ≡
  interp gt w γ (nested_field_target tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_original_field rest kn tg md g q t)).
Proof.
  intros hocc hin hno htg hl fit hγ.
  rw /mvp_original_field hocc.
  move: hocc. rw /mvp_occurrence. destruct (mvp_iocc rest kn t) eqn:hn; [|discriminate]. destruct (g <=? q); [|discriminate].
  destruct t; try discriminate.
  destruct (mvp_iocc_split _ _ _ _ _ hn) as (cdecl & body & hlk & hb & hic & hnp' & hlen' & _ & _ & hneq').
  cbn [mvp_key_free] in hno.
  (* G6b: a key-free occurrence has no captures, so its abstracted key is the lowered key. *)
  have hcaps := mvp_occ_captures_nil rest q ind0 ui args hno.
  rw !hcaps.
  intros heq; injection heq; clear heq; intros hk hind; subst ind k.
  cbn [List.rev map app].
  (* run 9: the closed gate accepts no key with an inner occurrence *)
  have ekc : map (fun a => mvp_arg_c rest kn tg md g q [] a) (firstn (mvp_ind_npars rest ind0 args) args)
    = map (fun a => nested_map_names (mvp_rename kn tg) (mvp_abstract [] q a)) (firstn (mvp_ind_npars rest ind0 args) args).
  { have hcmd0 : mvp_container rest (inductive_mind ind0, ui,
        map (fun a => mvp_arg_c rest kn tg md g q [] a) (firstn (mvp_ind_npars rest ind0 args) args)) = Some cdecl
      by apply mvp_container_lookup; [exact hlk|apply mvp_icontainer_noletb; assumption].
    destruct (proj1 (proj1 (mvp_copy_okb_spec rest kn tg md) copy) _ _ hin hcmd0) as (_ & hargs0 & _).
    apply (mvp_args_okb_arg_c None rest tg md kn g q [] _ (inductive_mind ind0) ui cdecl).
    - move: ftg => /fresh_global_iff_lookup_global_None. exact.
    - apply/mvp_args_okb_spec. exact hargs0. }
  rw !ekc in hin |- *.
  have ek : forall l, map (fun a => nested_map_names (mvp_rename kn tg) (mvp_abstract [] q a)) l
    = map (fun a => nested_map_names (mvp_rename kn tg) (mvp_lower q a)) l.
  { intros l. apply map_ext. intros a. now rw mvp_abstract_nil. }
  rw !ek in hin |- *.
  rw /mvp_occ_indices. rw hnp' in hno hin |- *.
  set P := firstn (ind_npars cdecl) args in hno hin |- *.
  set I := skipn (ind_npars cdecl) args.
  have hsplit : args = P ++ I by rw /P /I firstn_skipn.
  have hPl : #|P| = ind_npars cdecl by rw /P length_firstn; lia.
  have hics := proj1 (mvp_icontainer_spec _) hic.
  have count := ics_count _ hics. have hpar0 := ics_parameters _ hics.
  have hass : forallb is_assumption (ind_params cdecl) by apply/forallb_assumption_spec.
  have ishc : iblock_shape cdecl xpredT := mvp_icontainer_iblock_shape cdecl xpredT hic.
  clear hnp' hn.
  destruct ind0 as [C b]. cbn [inductive_mind inductive_ind fst snd] in *.
  have hneq : negb (C == kn) by destruct (eqb_spec C kn); [contradiction|reflexivity].
  set k2 := map (fun a => nested_map_names (mvp_rename kn tg) (mvp_lower q a)) P.
  have hcmd : mvp_container rest (C, ui, k2) = Some cdecl by apply mvp_container_lookup; [exact hlk|apply mvp_icontainer_noletb; assumption].
  have hocc : mvp_ioccurrences_okb rest kn tg md.
  { move: transfer => /andP [/andP [h1 _] h2]. exact (mvp_ioccurrences_okb_of (hxf:=hxf) _ _ _ _ h1 h2). }
  destruct (mvp_compile_icopies_certb hftnil rest kn tg md hcx hssw hocc copy deps _ hin) as (cmd & hc & cert).
  rw hcmd in hc. injection hc as <-.
  destruct (proj1 (proj1 (mvp_copy_okb_spec rest kn tg md) copy) _ _ hin hcmd) as (cu & hargs & _).
  cbn [fst snd] in cert, hargs.
  have hlen : #|k2| = ind_npars cdecl by rw /k2 length_map.
  have instc : consistent_instance_ext (Σt, φ) (ind_universes cdecl) ui.
  { have h0 := keys_consistent _ _ hin hcmd. cbn [fst snd] in h0. rw source_mono in h0.
    have h1 : consistent_instance_ext (Σt, Monomorphic_ctx) (ind_universes cdecl) ui.
    { refine (weakening_env_consistent_instance _ _ _ _ _ _ h0).
      apply strictly_extends_decls_extends_subrel. split; cbn; try reflexivity.
      exists [(tg, InductiveDecl mt)]. reflexivity. }
    exact (consistent_instance_ext_mono_ext Σt φ _ ui h1). }
  set As := map (interp gt w (penv gt w mt Bs)) k2.
  have hpars := GR.nested_copy_parameters_of_args gt cdecl mt ui [] v k2 Bs (ibs_parameters _ _ ishc) count hlen.
  have hAs : #|As| = ind_npars cdecl by rw /As length_map.
  have hok2 : mvp_args_okb None rest tg md (C, ui, k2) cdecl by apply/mvp_args_okb_spec.
  have hD : forall c d, lookup_global rest c = Some d -> lookup_global (declarations Σt) c = Some d.
  { intros c d h. cbn. case: eqb_spec => [e|_]; [|exact h]. subst c.
    move: ftg => /fresh_global_iff_lookup_global_None. congruence. }
  pose proof (GR.mvp_copy_pars_fit Σt wft eq_refl gt modeled rest kn tg md ne _ shs declared_target φ []
      source_instance v valid hD (C, ui, k2) cdecl Bs cu count hass hok2 hl fit) as fitA.
  set J := #|ind_bodies md| + (mvp_base rest kn tg md (C, ui, k2) + b).
  have hnth : nth_error (mvp_copy_indices rest kn tg md (C, ui, k2) cdecl) b = Some J.
  { rw /mvp_copy_indices nth_error_map nth_error_seq.
    have := nth_error_Some_length hb. destruct (Nat.ltb_spec b #|ind_bodies cdecl|); [|lia]. cbn. intros _. f_equal. rw /J. lia. }
  set Is := map (interp gt w γ) (map (nested_map_names (mvp_rename kn tg)) I).
  have e4 := GR.nested_compiled_iblock_realization Σt gt modeled C cdecl xpredT ishc (declared_rest C cdecl hlk)
    tg mt (mvp_target_selection md) shs declared_target φ v valid ui instc [] target_instance cu
    _ k2 As Bs hlen hpars b J Is cert hAs fitA (eq_trans hl (eq_sym target_npars)) fit hnth.
  unfold iblock_original in e4. rw ?app_nil_r in e4.
  have hok := rm_ok _ _ modeled.
  assert (e3u : forall ind l, g_ind gt ind ui w l ≡ g_ind gt ind ui v l).
  { intros ind l. destruct hok as [_ [hi _]]. apply (hi ind ui ui w v l). split; [reflexivity|]. intros i.
    rw -subst_instance_universe_val'. f_equal.
    destruct (nth_in_or_default i ui Universe.zero) as [hui| ->]; [|apply closedu_subst_instance_universe; reflexivity].
    apply closedu_subst_instance_universe. move/forallb_forall: cu. now apply. }
  assert (e3 : forall ind l, g_ind gt ind [] w l ≡ g_ind gt ind [] v l).
  { intros ind l. destruct hok as [_ [hi _]].
    exact (sym (hi ind [] [] v w l (inst_agree_subst_instance [] [] v))). }
  assert (eA : map (interp gt w γ) (map (nested_map_names (mvp_rename kn tg)) P) ≡ As).
  { rw /As /k2 !map_map. apply map_eqS. intros a ha.
    have hnoa : noccur_between 0 q (nested_map_names (mvp_rename kn tg) a).
    { rw noccur_between_nested_map_names. move: hno => /= /forallb_forall h. exact (h _ ha). }
    refine (trans (interp_lower gt w γ q _ hnoa) _). rw mvp_lower_rename.
    have hx : In (nested_map_names (mvp_rename kn tg) (mvp_lower q a)) k2 by (apply in_map_iff; eexists; split; [reflexivity|exact ha]).
    destruct (Forall2_in_left _ _ _ _ hargs hx) as [p [(j & body' & hxe & _ & _)|hcl]].
    - rw hxe. apply (interp_closed _ _ np _ _ _ xpredT).
      + cbn. exact (wfm_container_args xpredT np).
      + intros n _. exact (hγ n).
    - destruct hcl as [hcl|[hlam|hid]]; last first.
      { (* G7b-1: a direct argument at closed index arguments reads only the
           parameters. *)
        set x := nested_map_names (mvp_rename kn tg) (mvp_lower q a) in hid |- *.
        destruct (mvp_idirect_arg_mb_inv _ _ _ _ _ _ _ _ hid) as (j & bd & idx & hxe & _ & _ & _ & hix & hck).
        rw hxe. cbn [interp].
        have hwf : Forall (fun t => mvp_univ_free t -> wfm xpredT 0 t) idx.
        { refine (mvp_inst_check_forall _ _ _ _ _ _ _ hck). intros t T hc hfree.
          have ht : (Σt, φ) ;;; [] |- t : T.
          { exact (mvp_check_sound _ _ (Σt, φ) (fun _ => eq_refl) (mvp_mono_inst_sound _) [] t _
              (mvp_check_mono _ _ _ hD _ _ _ hc) localenv_nil (mvp_univ_free_wf _ t hfree)). }
          exact (wfm_impl _ xpredT 0 t (fun _ _ => eq_refl) ((realized_sound_in Σt gt φ Σt modeled wft eq_refl).1 [] t _ ht).1). }
        match goal with |- g_ind _ ?i ?u0 ?w0 ?l1 ≡ g_ind _ _ _ _ ?l2 =>
          refine (transpS (fun l => g_ind gt i u0 w0 l1 ≡ g_ind gt i u0 w0 l) (_ : l1 ≡ l2) (eqS_refl _)) end.
        apply map_eqS. intros t ht. apply in_app_or in ht as [ht|ht].
        - apply (interp_closed _ _ np _ _ _ xpredT); [|intros n _; exact (hγ n)].
          exact (proj1 (forallb_forall _ _) (wfm_container_args xpredT np) t ht).
        - apply (interp_closed _ _ 0 _ _ _ xpredT); [|intros n hn; lia].
          apply (proj1 (Forall_forall _ _) hwf t ht).
          destruct (andb_prop _ _ (proj1 (forallb_forall _ _) hix t ht)) as [h1 _].
          exact (proj2 (andb_prop _ _ h1)). }
      1:{ (* G6 (A): a lambda key argument reads only the parameters. *)
        set x := nested_map_names (mvp_rename kn tg) (mvp_lower q a) in hlam |- *.
        destruct (mvp_lam_arg_okb_inv _ _ _ _ _ _ _ hlam) as (na & na' & sA & sb & j & bd & A & hxe & _ & _ & _ & hfree & _ & hck & _).
        rw hxe. cbn [interp]. destruct (Sort.is_propositional (Sort.super sb)); [reflexivity|].
        have ht : (Σt, φ) ;;; [] |- A : tSort sA.
        { exact (mvp_check_sound _ _ (Σt, φ) (fun _ => eq_refl) (mvp_mono_inst_sound _) [] A _
            (mvp_check_mono _ _ _ hD _ _ _ hck) localenv_nil (mvp_univ_free_wf _ A hfree)). }
        pose proof ((realized_sound_in Σt gt φ Σt modeled wft eq_refl).1 [] A _ ht).1 as hw.
        apply lam_ext.
        - apply (interp_closed _ _ 0 _ _ _ _ hw). intros n hn. lia.
        - intros y _. apply (interp_closed _ _ (S np) (tInd (mkInd tg j) (mvp_instance md) (mvp_params_at np 1)) _ _ xpredT).
          + cbn. apply forallb_forall. intros t' ht'. rw /mvp_params_at in ht'.
            apply in_map_iff in ht' as [i [<- hi]]. apply in_seq in hi. cbn. apply Nat.ltb_lt. lia.
          + intros [|n] hn; [reflexivity|]. exact (hγ n). }
      (* G6 (B1): a closed key argument does not read the environment. *)
      set x := nested_map_names (mvp_rename kn tg) (mvp_lower q a) in hcl |- *.
      destruct (andb_prop _ _ hcl) as [hok1 hck]. destruct (andb_prop _ _ hok1) as [hok2' _].
      destruct (andb_prop _ _ hok2') as [hok3 _]. destruct (andb_prop _ _ hok3) as [_ hfree].
      have ht : (Σt, φ) ;;; [] |- x : subst_instance ui p.(decl_type).
      { exact (mvp_check_sound _ _ (Σt, φ) (fun _ => eq_refl) (mvp_mono_inst_sound _) [] x _
          (mvp_check_mono _ _ _ hD _ _ _ hck) localenv_nil (mvp_univ_free_wf _ x hfree)). }
      pose proof ((realized_sound_in Σt gt φ Σt modeled wft eq_refl).1 [] x _ ht).1 as hw.
      apply (interp_closed _ _ 0 _ _ _ _ hw). intros n hn. lia. }
  assert (e6 : map (interp gt w γ) (mvp_params_at np q) ≡ Bs).
  { have := GR.block_args_interp gt tg mt _ shs0 [] v γ Bs q (eq_trans hl (eq_sym target_npars)) hγ.
    rw target_npars. exact. }
  refine (trans (GR.nested_step_interp_renamed g0 kn tg mt #|md.(ind_bodies)| w γ _ htg) _).
  have hrn : mvp_rename kn tg C = C.
  { rw /mvp_rename. move: hneq. by case: eqb_spec. }
  have hinst : mvp_instance md = [] by rw /mvp_instance source_mono.
  cbn [nested_map_names nested_field_target nested_map_inductive interp].
  have hmi : nested_map_inductive (mvp_rename kn tg) (mkInd C b) = mkInd C b by rw /nested_map_inductive /= hrn.
  rw hmi hinst mvp_originals_length.
  have eS : map (interp gt w γ) (map (nested_map_names (mvp_rename kn tg)) args) =
    map (interp gt w γ) (map (nested_map_names (mvp_rename kn tg)) P) ++ Is by rw /Is {1}hsplit !map_app.
  rw eS map_app -/Is.
  refine (trans (fequal (fun l => g_ind gt (mkInd C b) ui w (l ++ Is)) eA) _).
  refine (trans (e3u _ _) _). refine (trans (sym e4) _). refine (trans (sym (e3 _ _)) _).
  exact (fequal (fun l => g_ind gt _ [] w (l ++ Is)) (sym e6)).
Qed.

(** Every source field denotes its compiled target field. *)
Theorem field_transfer g q t Bs γ :
  (forall ind k, mvp_occurrence rest kn tg md g q t = Some (ind, k) -> mvp_key_free rest q t) -> src_occb kn tg #|md.(ind_bodies)| t ->
  (forall ind k, mvp_occurrence rest kn tg md g q t = Some (ind, k) -> In k (mvp_keys rest kn tg md)) ->
  #|Bs| = np -> pars_fit gt mt w Bs -> (forall i, γ (q + i) ≡ penv gt w mt Bs i) ->
  interp gs w γ t ≡
  interp gt w γ (nested_field_target tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_original_field rest kn tg md g q t)).
Proof.
  intros hno htg hkeys hl fit hγ.
  destruct (mvp_occurrence rest kn tg md g q t) as [[ind k]|] eqn:hocc.
  - exact (container_field_transfer g q t ind k Bs γ hocc (hkeys _ _ eq_refl) (hno _ _ eq_refl) htg hl fit hγ).
  - rw /mvp_original_field hocc mvp_view_of_term_target.
    exact (GR.nested_step_interp_renamed g0 kn tg mt #|md.(ind_bodies)| w γ t htg).
Qed.

(** The constructor telescopes agree field by field. *)
Theorem tset_fields_transfer g q L res Bs γ :
  (forall i d, nth_error L i = Some d ->
     decl_body d = None /\ (forall ind k, mvp_occurrence rest kn tg md g (q + i) (decl_type d) = Some (ind, k) -> mvp_key_free rest (q + i) (decl_type d)) /\ src_occb kn tg #|md.(ind_bodies)| (decl_type d) /\
     (forall ind k, mvp_occurrence rest kn tg md g (q + i) (decl_type d) = Some (ind, k) ->
        In k (mvp_keys rest kn tg md))) ->
  #|Bs| = np -> pars_fit gt mt w Bs -> (forall i, γ (q + i) ≡ penv gt w mt Bs i) ->
  tset gs w L γ ≡
  tset gt w (nested_constructor_fields tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_fields (mvp_original_field rest kn tg md g) q L res)) γ.
Proof.
  induction L as [|d L IH] in q, γ |- *; intros hf hl fit hγ; [reflexivity|].
  assert (hd : decl_body d = None /\ (forall ind k, mvp_occurrence rest kn tg md g q (decl_type d) = Some (ind, k) -> mvp_key_free rest q (decl_type d)) /\ src_occb kn tg #|md.(ind_bodies)| (decl_type d) /\
     (forall ind k, mvp_occurrence rest kn tg md g q (decl_type d) = Some (ind, k) -> In k (mvp_keys rest kn tg md))).
  { have h := hf 0 d eq_refl. now rw Nat.add_0_r in h. }
  destruct hd as (hb & hno & htg & hkeys).
  cbn [tset mvp_fields nested_constructor_fields vass decl_body]. rw hb.
  refine (fequal ZFunion _). apply repl_ext.
  - exact (field_transfer g q _ Bs γ hno htg hkeys hl fit hγ).
  - intros a _. apply repl_ext; [|intros e _; reflexivity].
    apply IH; [|exact hl|exact fit|intros i; exact (hγ i)].
    intros i d' hi. have h := hf (S i) d' hi. now rw -plus_n_Sm in h.
Qed.

Theorem tsat_fields_transfer g q L res Bs γ bs :
  (forall i d, nth_error L i = Some d ->
     decl_body d = None /\ (forall ind k, mvp_occurrence rest kn tg md g (q + i) (decl_type d) = Some (ind, k) -> mvp_key_free rest (q + i) (decl_type d)) /\ src_occb kn tg #|md.(ind_bodies)| (decl_type d) /\
     (forall ind k, mvp_occurrence rest kn tg md g (q + i) (decl_type d) = Some (ind, k) ->
        In k (mvp_keys rest kn tg md))) ->
  #|Bs| = np -> pars_fit gt mt w Bs -> (forall i, γ (q + i) ≡ penv gt w mt Bs i) ->
  tsat gs w L γ bs ↔
  tsat gt w (nested_constructor_fields tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_fields (mvp_original_field rest kn tg md g) q L res)) γ bs.
Proof.
  induction L as [|d L IH] in q, γ, bs |- *; intros hf hl fit hγ; [split; intros h; exact h|].
  assert (hd : decl_body d = None /\ (forall ind k, mvp_occurrence rest kn tg md g q (decl_type d) = Some (ind, k) -> mvp_key_free rest q (decl_type d)) /\ src_occb kn tg #|md.(ind_bodies)| (decl_type d) /\
     (forall ind k, mvp_occurrence rest kn tg md g q (decl_type d) = Some (ind, k) -> In k (mvp_keys rest kn tg md))).
  { have h := hf 0 d eq_refl. now rw Nat.add_0_r in h. }
  destruct hd as (hb & hno & htg & hkeys).
  assert (hf' : forall i d', nth_error L i = Some d' ->
     decl_body d' = None /\ (forall ind k, mvp_occurrence rest kn tg md g (S q + i) (decl_type d') = Some (ind, k) -> mvp_key_free rest (S q + i) (decl_type d')) /\ src_occb kn tg #|md.(ind_bodies)| (decl_type d') /\
     (forall ind k, mvp_occurrence rest kn tg md g (S q + i) (decl_type d') = Some (ind, k) ->
        In k (mvp_keys rest kn tg md))).
  { intros i d' hi. have h := hf (S i) d' hi. now rw -plus_n_Sm in h. }
  cbn [tsat mvp_fields nested_constructor_fields vass decl_body]. rw hb.
  pose proof (field_transfer g q _ Bs γ hno htg hkeys hl fit hγ) as hft.
  split; intros [h1 h2]; split.
  - exact (transpS (fun X => _ ∈ X) hft h1).
  - apply (IH (S q) _ _ hf' hl fit (fun i => hγ i)). exact h2.
  - exact (transpS (fun X => _ ∈ X) (sym hft) h1).
  - apply (IH (S q) _ _ hf' hl fit (fun i => hγ i)). exact h2.
Qed.

Theorem tsmall_fields_transfer g n q L res Bs γ :
  (forall i d, nth_error L i = Some d ->
     decl_body d = None /\ (forall ind k, mvp_occurrence rest kn tg md g (q + i) (decl_type d) = Some (ind, k) -> mvp_key_free rest (q + i) (decl_type d)) /\ src_occb kn tg #|md.(ind_bodies)| (decl_type d) /\
     (forall ind k, mvp_occurrence rest kn tg md g (q + i) (decl_type d) = Some (ind, k) ->
        In k (mvp_keys rest kn tg md))) ->
  #|Bs| = np -> pars_fit gt mt w Bs -> (forall i, γ (q + i) ≡ penv gt w mt Bs i) ->
  tsmall gs w n L γ ↔
  tsmall gt w n (nested_constructor_fields tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_fields (mvp_original_field rest kn tg md g) q L res)) γ.
Proof.
  induction L as [|d L IH] in q, γ |- *; intros hf hl fit hγ; [split; intros h; exact h|].
  assert (hd : decl_body d = None /\ (forall ind k, mvp_occurrence rest kn tg md g q (decl_type d) = Some (ind, k) -> mvp_key_free rest q (decl_type d)) /\ src_occb kn tg #|md.(ind_bodies)| (decl_type d) /\
     (forall ind k, mvp_occurrence rest kn tg md g q (decl_type d) = Some (ind, k) -> In k (mvp_keys rest kn tg md))).
  { have h := hf 0 d eq_refl. now rw Nat.add_0_r in h. }
  destruct hd as (hb & hno & htg & hkeys).
  assert (hf' : forall i d', nth_error L i = Some d' ->
     decl_body d' = None /\ (forall ind k, mvp_occurrence rest kn tg md g (S q + i) (decl_type d') = Some (ind, k) -> mvp_key_free rest (S q + i) (decl_type d')) /\ src_occb kn tg #|md.(ind_bodies)| (decl_type d') /\
     (forall ind k, mvp_occurrence rest kn tg md g (S q + i) (decl_type d') = Some (ind, k) ->
        In k (mvp_keys rest kn tg md))).
  { intros i d' hi. have h := hf (S i) d' hi. now rw -plus_n_Sm in h. }
  cbn [tsmall mvp_fields nested_constructor_fields vass decl_body]. rw hb.
  pose proof (field_transfer g q _ Bs γ hno htg hkeys hl fit hγ) as hft.
  split; intros [h1 h2]; split.
  - exact (transpS (fun X => X ∈ _) hft h1).
  - intros a ha. apply (IH (S q) _ hf' hl fit (fun i => hγ i)).
    exact (h2 a (transpS (fun X => a ∈ X) (sym hft) ha)).
  - exact (transpS (fun X => X ∈ _) (sym hft) h1).
  - intros a ha. apply (IH (S q) _ hf' hl fit (fun i => hγ i)).
    exact (h2 a (transpS (fun X => a ∈ X) hft ha)).
Qed.

Lemma source_field_facts b c : mvp_fields_okb rest kn tg md -> mvp_bounded_okb kn md ->
  In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  forall i d, nth_error (List.rev c.(cstr_args)) i = Some d ->
    decl_body d = None /\ (forall ind k, mvp_occurrence rest kn tg md (mvp_first_occ rest kn (List.rev c.(cstr_args))) (0 + i) (decl_type d) = Some (ind, k) -> mvp_key_free rest (0 + i) (decl_type d)) /\ src_occb kn tg #|md.(ind_bodies)| (decl_type d) /\
    (forall ind k, mvp_occurrence rest kn tg md (mvp_first_occ rest kn (List.rev c.(cstr_args))) (0 + i) (decl_type d) =
       Some (ind, k) -> In k (mvp_keys rest kn tg md)).
Proof.
  intros fok bnd hb hc i d hi.
  move: (deps) => /forallb_forall /(_ _ hb) /forallb_forall /(_ _ hc) hdeps.
  have hbody : decl_body d = None.
  { move: (proj1 (forallb_forall _ _) (mvp_depsb_assumptions _ _ _ _ _ _ _ hdeps) d (nth_error_In _ _ hi)).
    rw /is_assumption. by case: decl_body. }
  have hno : forall ind k, mvp_occurrence rest kn tg md (mvp_first_occ rest kn (List.rev c.(cstr_args))) (0 + i) (decl_type d) =
      Some (ind, k) -> mvp_key_free rest (0 + i) (decl_type d).
  { intros ind k ho.
    have hk := mvp_keys_complete rest kn tg md b c i d ind k hb hc hi ho.
    have hsimp := mvp_fields_simpleb_nth _ _ _ _ _ 0 _ i d (ind, k) (mvp_depsb_simple _ _ _ _ _ _ _ hdeps) hi ho.
    have [hcf _] := mvp_copy_okb_capfree rest kn tg md _ _ _ _ _ hcx copy deps hk ho hsimp.
    destruct (mvp_depsb_occurrence_capfree _ _ _ _ _ _ _ hdeps i d (ind, k) hi ho hcf) as (ind' & u' & args' & e & h).
    by rw e. }
  move: fok => /forallb_forall /(_ _ hb) /forallb_forall /(_ _ hc) /forallb_forall hf.
  have hd : In d c.(cstr_args) by apply (proj2 (in_rev _ _)), (nth_error_In _ _ hi).
  move: (hf _ hd) => /andP [htg _].
  have hbd := mvp_bounded_okb_spec kn md bnd b c d hb hc hd.
  split; [exact hbody|split; [exact hno|split; [by apply/andP|]]].
  intros ind k ho. exact (mvp_keys_complete rest kn tg md b c i d ind k hb hc hi ho).
Qed.

Section Ctor.
Context (src : mvp_source_okb md) (fok : mvp_fields_okb rest kn tg md) (bnd : mvp_bounded_okb kn md)
  (b : one_inductive_body) (hb : In b md.(ind_bodies)) (c : constructor_body) (hc : In c b.(ind_ctors))
  (pv : list ZFSet) (hl : #|pv| = np) (fit : pars_fit gt mt w pv)
  (hpenv : forall j, penv gs w md pv j ≡ penv gt w mt pv j)
  (r : nat) (srt : Sort.t).
Let c' := nested_declaration_constructor tg (mvp_instance md) #|mvp_originals rest kn tg md| (mvp_params md) r srt
  (mvp_original_constructor rest kn tg md c).

(* G7e (E4): in the capture-free (closed) path no copy has captures, so
   the compiled original keeps the source field sorts. *)
Lemma ctor_orig_sorts :
  mvp_orig_sorts rest kn tg md (mvp_first_occ rest kn (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args)) =
  List.rev c.(cstr_args).
Proof.
  apply mvp_orig_sorts_id. intros i d ind k cmd hi ho hcm.
  have hk := mvp_keys_complete rest kn tg md b c i d ind k hb hc hi ho.
  rw (mvp_copy_okb_key_caps_nil rest kn tg md k cmd hcx copy deps hk hcm). apply mvp_cap_sorts_okb_nil.
Qed.

Lemma ctor_fields : ctel c' = nested_constructor_fields tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_fields (mvp_original_field rest kn tg md (mvp_first_occ rest kn (List.rev c.(cstr_args)))) 0
      (mvp_orig_sorts rest kn tg md (mvp_first_occ rest kn (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args)))
      (fun q => mvp_params_at (mvp_npars md) q ++ map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices))).
Proof. by rw /ctel /c' /= List.rev_involutive. Qed.

Lemma ctor_fields_src : ctel c' = nested_constructor_fields tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_fields (mvp_original_field rest kn tg md (mvp_first_occ rest kn (List.rev c.(cstr_args)))) 0 (List.rev c.(cstr_args))
      (fun q => mvp_params_at (mvp_npars md) q ++ map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices))).
Proof. by rw ctor_fields ctor_orig_sorts. Qed.

Lemma ctor_assumptions : context_assumptions c'.(cstr_args) = context_assumptions c.(cstr_args).
Proof.
  have hall : forallb is_assumption c.(cstr_args).
  { move: src => /forallb_forall /(_ _ hb) /andP [_ /forallb_forall /(_ _ hc) /andP [h _]].
    rw -forallb_rev. exact h. }
  rw (context_assumptions_forallb _ hall).
  have e := ctor_fields. rw /ctel in e. rw -(List.rev_involutive (cstr_args c')) e.
  rw context_assumptions_rev context_assumptions_forallb; [apply nested_fields_assumptions|].
  by rw nested_fields_length mvp_orig_sorts_length List.length_rev.
Qed.

Lemma ctor_indices : c'.(cstr_indices) = map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices).
Proof.
  rw /c' /= nested_fields_result skipn_app skipn_all2; [by rw mvp_params_at_length /mvp_params List.length_rev length_map|].
  by rw mvp_params_at_length /mvp_params List.length_rev length_map Nat.sub_diag skipn_0.
Qed.

(** The result indices are read identically (G4): the compiled indices are
    the renamed source indices, read in agreeing field environments. *)
Lemma ctor_cindices_transfer (idx : mvp_indices_okb kn tg md) bs :
  cindices gs w md c pv bs ≡ cindices gt w mt c' pv bs.
Proof.
  unfold cindices. rw ctor_indices map_map. apply map_eqS. intros t ht.
  refine (trans (GR.nested_step_interp_renamed g0 kn tg mt #|md.(ind_bodies)| w _ t
    (mvp_indices_okb_spec kn tg md idx b c t hb hc ht)) _).
  apply interp_ext. apply tenv_assumptions_env.
  - rw /ctel forallb_rev. move: src => /forallb_forall /(_ _ hb) /andP [_ /forallb_forall /(_ _ hc) /andP [h _]].
    rw -forallb_rev. exact h.
  - have e := ctor_fields. rw e. apply nested_fields_assumptions.
  - rw ctor_fields nested_fields_length mvp_orig_sorts_length /ctel. reflexivity.
  - exact hpenv.
Qed.

Theorem ctor_tsat_transfer bs :
  tsat gs w (ctel c) (penv gs w md pv) bs ↔ tsat gt w (ctel c') (penv gt w mt pv) bs.
Proof.
  rw ctor_fields_src.
  pose proof (tsat_fields_transfer (mvp_first_occ rest kn (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args))
    (fun q => mvp_params_at (mvp_npars md) q ++ map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices))
    pv (penv gs w md pv) bs (source_field_facts b c fok bnd hb hc) hl fit hpenv) as h.
  pose proof (tagree_vagree gt w w (nested_constructor_fields tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_fields (mvp_original_field rest kn tg md (mvp_first_occ rest kn (List.rev c.(cstr_args)))) 0 (List.rev c.(cstr_args))
      (fun q => mvp_params_at (mvp_npars md) q ++ map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices))))
    (rm_ok _ _ modeled) (conj (fun _ => eq_refl) (fun _ => eq_refl))) as ha.
  split; intros hx.
  - exact (tsat_agree _ _ _ _ _ _ _ _ ha hpenv (fstS h hx)).
  - apply h. exact (tsat_agree _ _ _ _ _ _ _ _ ha (fun j => sym (hpenv j)) hx).
Qed.

Theorem ctor_tset_transfer :
  tset gs w (ctel c) (penv gs w md pv) ≡ tset gt w (ctel c') (penv gt w mt pv).
Proof.
  rw ctor_fields_src.
  refine (trans (tset_fields_transfer (mvp_first_occ rest kn (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args)) _ pv (penv gs w md pv)
    (source_field_facts b c fok bnd hb hc) hl fit hpenv) _).
  apply tset_agree; [|exact hpenv].
  exact (tagree_vagree _ _ _ _ (rm_ok _ _ modeled) (conj (fun _ => eq_refl) (fun _ => eq_refl))).
Qed.
Theorem ctor_tsmall_transfer n :
  tsmall gs w n (ctel c) (penv gs w md pv) ↔ tsmall gt w n (ctel c') (penv gt w mt pv).
Proof.
  rw ctor_fields_src.
  pose proof (tsmall_fields_transfer (mvp_first_occ rest kn (List.rev c.(cstr_args))) n 0 (List.rev c.(cstr_args))
    (fun q => mvp_params_at (mvp_npars md) q ++ map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices))
    pv (penv gs w md pv) (source_field_facts b c fok bnd hb hc) hl fit hpenv) as h.
  pose proof (tagree_vagree gt w w (nested_constructor_fields tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_fields (mvp_original_field rest kn tg md (mvp_first_occ rest kn (List.rev c.(cstr_args)))) 0 (List.rev c.(cstr_args))
      (fun q => mvp_params_at (mvp_npars md) q ++ map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices))))
    (rm_ok _ _ modeled) (conj (fun _ => eq_refl) (fun _ => eq_refl))) as ha.
  split; intros hx.
  - exact (tsmall_agree _ _ _ _ _ _ _ _ ha hpenv (fstS h hx)).
  - apply h. exact (tsmall_agree _ _ _ _ _ _ _ _ ha (fun j => sym (hpenv j)) hx).
Qed.
End Ctor.

(** ** Parameters and inductive semantics *)

Lemma gs_g0_agree : genv_agree (fun c => negb (kn == c)) gs g0.
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  rw /gs /nested_step. (split; [|split; [|split]]); cbn; try (intros; reflexivity);
    intros; now rw (fr _ H).
Qed.

Lemma g0_gt_agree : genv_agree (fun c => negb (tg == c)) g0 gt.
Proof.
  have fr : forall c, negb (tg == c) -> (c == tg) = false.
  { intros c h. destruct (eqb_spec c tg) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  rw /gt /block_step. (split; [|split; [|split]]); cbn; try (intros; reflexivity).
  - intros ind u v' args hc. unfold ind_of. now rw (fr _ hc).
  - intros ind k u v' args hc. unfold ctor_of. now rw (fr _ hc).
  - intros ind k u v' pv cv hc. unfold branch_of. now rw (fr _ hc).
Qed.

Context (pnoc : mvp_params_noocb kn tg md) (hpa : forallb is_assumption md.(ind_params))
  (hnp : md.(ind_npars) = np).

Lemma params_tagree : tagree gs w gt w (ptel md).
Proof.
  have hF : forall x, Forall (fun d => no_ind_occ x d.(decl_type) /\ option_default (no_ind_occ x) d.(decl_body) true) (ptel md)
    <-> Forall (fun d => no_ind_occ x d.(decl_type)) (ptel md).
  { intros x. rw !Forall_forall. split; intros h d hd; [exact (proj1 (h d hd))|split; [exact (h d hd)|]].
    move: hpa => /forallb_forall /(_ d (proj2 (in_rev _ _) hd)). by destruct d as [na [bd|] ty]. }
  have hk : Forall (fun d => no_ind_occ kn d.(decl_type)) (ptel md).
  { apply Forall_rev, Forall_forall. intros d hd. move: pnoc => /forallb_forall /(_ d hd) /andP [h _]. exact h. }
  have ht : Forall (fun d => no_ind_occ tg d.(decl_type)) (ptel md).
  { apply Forall_rev, Forall_forall. intros d hd. move: pnoc => /forallb_forall /(_ d hd) /andP [_ h]. exact h. }
  refine (tagree_trans _ _ _ _ _ _ _ (tagree_noocc gs g0 w kn _ (fun _ _ _ => eqS_refl _) gs_g0_agree (proj2 (hF kn) hk))
    (tagree_noocc g0 gt w tg _ (fun _ _ _ => eqS_refl _) g0_gt_agree (proj2 (hF tg) ht))).
Qed.

Lemma pars_fit_transfer pv : pars_fit gs md w pv -> pars_fit gt mt w pv.
Proof.
  intros [h1 h2]. apply (mvp_compile_pars_fit (hxf:=hxf) gt rest kn tg md w pv hpa hnp). split; [exact h1|].
  exact (tsat_agree _ _ _ _ _ _ _ _ params_tagree (fun _ => eqS_refl _) h2).
Qed.

Lemma ptel_target : ptel mt = ptel md.
Proof. rw /ptel /mt. cbn [mvp_compile nested_declaration_block ind_params]. now rw (mvp_params_context md hpa). Qed.

Lemma penv_transfer pv j : penv gs w md pv j ≡ penv gt w mt pv j.
Proof.
  unfold penv. rw ptel_target. apply tenv_assumptions; [| |reflexivity]; rw /ptel forallb_rev; exact hpa.
Qed.

Section Body.
Context (src : mvp_source_okb md) (fok : mvp_fields_okb rest kn tg md) (bnd : mvp_bounded_okb kn md)
  (idx : mvp_indices_okb kn tg md)
  (i : nat) (b : one_inductive_body) (hb : nth_error md.(ind_bodies) i = Some b).
Let b' := nested_declaration_body tg (mvp_instance md) #|mvp_originals rest kn tg md| (mvp_params md) i
  (mvp_original_body rest kn tg md b).

Lemma body_target : nth_error mt.(ind_bodies) i = Some b'.
Proof. exact (mvp_compile_original_body rest kn tg md i b hb). Qed.

Lemma carrier_transfer pv : #|pv| = np -> pars_fit gt mt w pv ->
  ind_carrier gs w md b pv ≡ ind_carrier gt w mt b' pv.
Proof.
  intros hl fit. unfold ind_carrier. rw /b' /=. destruct Sort.is_propositional; [reflexivity|].
  apply fequal. rw !map_map mapi_map. unfold mapi. apply mapi_rec_eqS_nth. intros k c hk.
  exact (fequal (fun X => repl X _) (ctor_tset_transfer fok bnd b (nth_error_In _ _ hb) c (nth_error_In _ _ hk)
    pv hl fit (penv_transfer pv) i (ind_sort b))).
Qed.

Lemma ctor_fits_transfer pv iv k bs : #|pv| = np -> pars_fit gt mt w pv ->
  ctor_fits gs w md b pv iv k bs ↔ ctor_fits gt w mt b' pv iv k bs.
Proof.
  intros hl fit. have hbi := nth_error_In _ _ hb. unfold ctor_fits.
  rw /b' /= !nth_error_map.
  destruct (nth_error (ind_ctors b) k) as [c|] eqn:hk; cbn; [|split; intros h; exact h].
  have hci := nth_error_In _ _ hk. have hpenv' := penv_transfer pv.
  split; intros [h1 [h2 h3]].
  - split; [rw (ctor_assumptions src b hbi c hci i (ind_sort b)); exact h1|split].
    + exact (fstS (ctor_tsat_transfer fok bnd b hbi c hci pv hl fit (penv_transfer pv) i (ind_sort b) bs) h2).
    + exact (trans (sym (ctor_cindices_transfer src b hbi c hci pv hpenv' i (ind_sort b) idx bs)) h3).
  - split; [rw -(ctor_assumptions src b hbi c hci i (ind_sort b)); exact h1|split].
    + exact (sndS (ctor_tsat_transfer fok bnd b hbi c hci pv hl fit (penv_transfer pv) i (ind_sort b) bs) h2).
    + exact (trans (ctor_cindices_transfer src b hbi c hci pv hpenv' i (ind_sort b) idx bs) h3).
Qed.

Lemma is_ctor_val_transfer pv iv x : #|pv| = np -> pars_fit gt mt w pv ->
  is_ctor_val gs w md b pv iv x ↔ is_ctor_val gt w mt b' pv iv x.
Proof.
  intros hl fit. have hbi := nth_error_In _ _ hb.
  split; intros [k [bs [hx hf]]]; exists k; exists bs; (split; [exact hx|]); unfold ctor_fits in *;
    rw /b' /= !nth_error_map in hf |- *; (destruct (nth_error (ind_ctors b) k) as [c|] eqn:hk; [|cbn in hf |- *; exact hf]);
    cbn in hf |- *; have hci := nth_error_In _ _ hk; destruct hf as [h1 [h2 h3]];
    have hpenv' := penv_transfer pv.
  - split; [rw (ctor_assumptions src b hbi c hci i (ind_sort b)); exact h1|split].
    + exact (fstS (ctor_tsat_transfer fok bnd b hbi c hci pv hl fit (penv_transfer pv) i (ind_sort b) bs) h2).
    + exact (trans (sym (ctor_cindices_transfer src b hbi c hci pv hpenv' i (ind_sort b) idx bs)) h3).
  - split; [rw -(ctor_assumptions src b hbi c hci i (ind_sort b)); exact h1|split].
    + exact (sndS (ctor_tsat_transfer fok bnd b hbi c hci pv hl fit (penv_transfer pv) i (ind_sort b) bs) h2).
    + exact (trans (ctor_cindices_transfer src b hbi c hci pv hpenv' i (ind_sort b) idx bs) h3).
Qed.

Theorem ind_sem_transfer args : np <= #|args| -> pars_fit gs md w (firstn np args) ->
  ind_sem gs md b [] v args ≡ ind_sem gt mt b' [] v args.
Proof.
  intros hle fit0. unfold ind_sem. cbv zeta. fold w. rw target_npars hnp.
  have hl : #|firstn np args| = np by rw length_firstn; lia.
  have fit := pars_fit_transfer _ fit0.
  pose proof (carrier_transfer _ hl fit) as hc.
  apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp; destruct hx as [h1 h2]; split.
  - exact (transpS (fun X => x ∈ X) hc h1).
  - exact (fstS (is_ctor_val_transfer _ _ x hl fit) h2).
  - exact (transpS (fun X => x ∈ X) (sym hc) h1).
  - exact (sndS (is_ctor_val_transfer _ _ x hl fit) h2).
Qed.
End Body.
End Container.

End WithOrc1.
End ST.
End ModelNestedSourceTransfer.
