(** * Decision F stage 3, step 2 (run 62): typing of born-field references

    A born field of the copy of key [k] (table [T], captures [mvp_bcaps T k])
    is the reference [tInd (mkInd target (#|md| + (mvp_base_in (mvp_bkeys T) k' + ind')))
    uabs (params_at ++ map tRel (rev cs) ++ idx)] to a copy of the born key
    [k'].  This file types it in the generic block at [cps := mvp_copies_T ik
    keys T], from [copy_ref_typed_g] (run 62, [NestedMvpCtorTyping] Section
    Copy) at [k'], with the hypothesis [hcpb] supplied by [mvp_block_T_body]
    (the copies of [k'] sit at [mvp_base_in] with captures [mvp_bcaps T k']).
    The born index-instance check [mvp_born_ixb] gives [idx = []]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BornTyping.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let D := Σ0.(declarations).
Context (ik keys : list mvp_key) (T : mvp_btab).
Let cps := mvp_copies_T D target md ik keys T.
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let Σt := arities_env Σ target mt.
Let uabs := abstract_ind_instance mt.
Context {hup : mvp_up_sound (global_constraints Σ0)}.
(* Run 117 (T3 / D116-3): the conversion oracle of the index test is a
   parameter, with its soundness [mvp_cvx_sound] (NestedMvpCtorTyping.v);
   both implicit, the instance [mvp_copy_cv D] being found by a hint. *)
Context {cvx : context -> Sort.t -> term -> term -> bool} {hcvx : mvp_cvx_sound Σ0 cvx}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hpa : forallb is_assumption md.(ind_params)).

(** The copy of a key of the table without indices, applied to captures
    typed against [mvp_bcaps T k'], is typed at the copy sort. *)
Lemma born_copy_ref_typed ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) k' cmd' b0 bc'
  (hin : In k' (mvp_bkeys T)) (hc : mvp_container D k' = Some cmd')
  (hcons : consistent_instance_ext Σ cmd'.(ind_universes) k'.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (mvp_bcaps T k') k' cmd' = true)
  (hb : nth_error cmd'.(ind_bodies) b0 = Some bc') (hnil : bc'.(ind_indices) = [])
  (hix : mvp_copy_ix_wb mvp_wx cvx ue D k' bc')
  (hs : wf_sort Σ bc'.(ind_sort)@[k'.1.2]) (Ξ : context) args
  (hw : wf_local Σt (md.(ind_params) ,,, Ξ))
  (ha : All2 (fun a nb => Σt ;;; md.(ind_params) ,,, Ξ |- a : nb.(nb_type)) args (mvp_bcaps T k')) :
  Σt ;;; md.(ind_params) ,,, Ξ |- tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k' + b0))) uabs
    (mvp_params_at #|md.(ind_params)| #|Ξ| ++ args) : tSort (mvp_cap_sort (mvp_bcaps T k') k'.1.2 cmd' bc'.(ind_sort)@[k'.1.2]).
Proof.
  rewrite -(app_nil_r args).
  pose proof (fun b1 bc1 h => @mvp_block_T_body hxf D kn target md ft univs ik keys T k' cmd' b1 bc1 hin hc h) as hcpb.
  have hki : List.rev (mvp_key_indices k' bc') = [] by rewrite /mvp_key_indices hnil.
  exact (copy_ref_typed_g Σ0 kn target md cps wfΣ0 hud onI hpa ue hue k' cmd' hc hcons (mvp_bcaps T k') mt hargs
    (mvp_base_in D (mvp_bkeys T) k') hcpb Ξ b0 bc' args [] hb hix hs hw ha
    (eq_rect_r (fun Δ => ctx_inst (typing Σt) (md.(ind_params) ,,, Ξ) [] Δ) (ctx_inst_nil _ _) hki)).
Qed.

(** The born field of a field of a constructor of a key [k] of a closed
    table, accepted by the born index-instance check: by
    [mvp_born_closed_noix] its view is a copy reference to [k'] (in the
    table) whose index arguments are the captured variables
    [map tRel (rev cs)], whose capture telescope is [mvp_bcaps T k'] and
    whose container body has no indices.  Given the per-key copy hypotheses
    of [k'] and the typing of the captured variables against
    [mvp_bcaps T k'], its target is typed at the copy sort of [k']. *)
Theorem born_field_ref_typed ind' k' cs cmd' bc' ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (hk' : In k' (mvp_bkeys T)) (hc' : mvp_container D k' = Some cmd')
  (hb' : nth_error cmd'.(ind_bodies) ind'.(inductive_ind) = Some bc') (hnil : bc'.(ind_indices) = [])
  (hcons : consistent_instance_ext Σ cmd'.(ind_universes) k'.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (mvp_bcaps T k') k' cmd' = true)
  (hix : mvp_copy_ix_wb mvp_wx cvx ue D k' bc')
  (hs : wf_sort Σ bc'.(ind_sort)@[k'.1.2]) (Ξ : context)
  (hw : wf_local Σt (md.(ind_params) ,,, Ξ))
  (hca : All2 (fun a nb => Σt ;;; md.(ind_params) ,,, Ξ |- a : nb.(nb_type)) (map tRel (List.rev cs)) (mvp_bcaps T k')) :
  Σt ;;; md.(ind_params) ,,, Ξ |- nested_field_target target uabs #|mvp_originals D kn target md|
    (nfv_container ind' k'.1.2 k'.2 (mvp_params_at #|md.(ind_params)| #|Ξ|) (map tRel (List.rev cs))
       (mvp_base_in D (mvp_bkeys T) k' + ind'.(inductive_ind))) :
    tSort (mvp_cap_sort (mvp_bcaps T k') k'.1.2 cmd' bc'.(ind_sort)@[k'.1.2]).
Proof.
  cbn [nested_field_target]. rewrite /mvp_originals length_map.
  exact (born_copy_ref_typed ue hue k' cmd' _ bc' hk' hc' hcons hargs hb' hnil hix hs Ξ _ hw hca).
Qed.

(** Run 63: typing of one captured variable [tRel i] of a born occurrence
    at depth [q] of a constructor of the key [k], in the copy context
    [params ,,, (Ξc ++ Γc)] of [copy_fields_typed_gb]: an earlier field
    ([i < q]; by the capture check it does not mention the container and
    its born reduct is the generic copy field, which the copy-context
    invariant records), or a capture of [k] ([i >= q]).  The capture check
    makes the binder type closed. *)
Lemma born_capture_typed (fb : nat -> term -> option nested_field_view) (k : mvp_key) (cmd : mutual_inductive_body) (kc : list nested_binder)
  (Tc Ξ1 Ξc : context) (P : nat -> Prop) (q i : nat) (idx : list term) (b : nested_binder)
  (hl1 : #|Ξ1| = q) (hlc : #|Ξc| = q) (hpre : forall j, j < q -> nth_error Tc j = nth_error Ξ1 j)
  (hP : forall j, j < q -> P j)
  (hfb : forall j dj, nth_error Tc j = Some dj ->
     mvp_born_at D target md T k.1.1 cmd k kc Tc j dj.(decl_type) = None -> fb j dj.(decl_type) = None)
  (hw : wf_local Σt (md.(ind_params) ,,, (Ξc ++ nested_binders_context kc)))
  (hinv : copy_cinv4 target k fb P Ξ1 Ξc)
  (hcap : mvp_born_capb D target md T k.1.1 cmd k kc Tc q idx = true) (hin : In (tRel i) idx)
  (hb : mvp_born_capty D target k kc k.1.1 cmd Tc q i = Some b) :
  closedn 0 b.(nb_type) × (Σt ;;; md.(ind_params) ,,, (Ξc ++ nested_binders_context kc) |- tRel i : b.(nb_type)).
Proof.
  have hc := proj1 (forallb_forall _ _) hcap _ hin. cbn beta iota in hc.
  move: hc hb. rewrite /mvp_born_capty.
  destruct (i <? q) eqn:hiq.
  - have hlt : i < q by apply Nat.ltb_lt.
    destruct (nth_error Tc (q - 1 - i)) as [dc|] eqn:hdc; [|discriminate].
    move/andP => [/andP [/andP [hno hnb] hred0] hcl]. have hred := eqb_eq _ _ hred0. clear hred0.
    have hfbj : fb (q - 1 - i) dc.(decl_type) = None.
    { apply (hfb _ _ hdc). destruct (mvp_born_at _ _ _ _ _ _ _ _ _ _ _); [discriminate|reflexivity]. }
    destruct (mvp_classify _ _ _ _ _ _); try discriminate.
    destruct (_ && _); [|discriminate]. intros [= <-]. cbn [nb_type].
    rewrite /mvp_lower (subst_closedn _ _ _ hcl). split; [exact hcl|].
    have hdj : nth_error Ξ1 (q - 1 - i) = Some dc by rewrite -hpre; [lia|exact hdc].
    have h := hinv _ dc hdj (hP (q - 1 - i) ltac:(lia)) hno hfbj. rewrite hl1 in h.
    replace (q - S (q - 1 - i)) with i in h by lia.
    destruct (nth_error Ξc i) as [di|] eqn:hdi; cbn in h; [|discriminate]. injection h as hdt.
    have hn : nth_error (md.(ind_params) ,,, (Ξc ++ nested_binders_context kc)) i = Some di.
    { rewrite /app_context nth_error_app1; [rewrite length_app; lia|]. rewrite nth_error_app1; [lia|exact hdi]. }
    have ht := type_Rel Σt _ i di hw hn.
    rewrite hdt -hred (lift_closed _ _ _ hcl) in ht. exact ht.
  - have hge : q <= i by apply Nat.ltb_ge.
    move/andP => [/Nat.ltb_spec0 hr hc].
    destruct (nth_error kc (#|kc| - 1 - (i - q))) as [b0|] eqn:hb0; [|discriminate].
    destruct (noccur_between _ _ _); [|discriminate]. intros [= <-]. cbn [nb_type nb_name nb_sort].
    rewrite /mvp_lower (subst_closedn _ _ _ hc). split; [exact hc|].
    have hn : nth_error (md.(ind_params) ,,, (Ξc ++ nested_binders_context kc)) i = Some (nested_binder_decl b0).
    { rewrite /app_context nth_error_app1; [rewrite length_app /nested_binders_context List.length_rev length_map; lia|].
      rewrite nth_error_app2; [lia|]. rewrite hlc /nested_binders_context nth_error_rev_inv; [rewrite length_map; lia|].
      rewrite nth_error_map length_map. replace (#|kc| - S (i - q)) with (#|kc| - 1 - (i - q)) by lia.
      rewrite hb0. reflexivity. }
    have ht := type_Rel Σt _ i _ hw hn. cbn [decl_type nested_binder_decl] in ht.
    rewrite (lift_closed _ _ _ hc) in ht. exact ht.
Qed.

(** Run 63: the captured variables of a born occurrence are typed against
    the binders built by [mvp_born_binders] (closed binder types). *)
Lemma born_binders_typed (Γ : context) (cty : nat -> option nested_binder) (l : list nat) :
  forall p bs, mvp_born_binders cty p l = Some bs ->
  (forall i b, In i l -> cty i = Some b -> closedn 0 b.(nb_type) × (Σt ;;; Γ |- tRel i : b.(nb_type))) ->
  All2 (fun a nb => Σt ;;; Γ |- a : nb.(nb_type)) (map tRel l) bs.
Proof.
  induction l as [|i l IH]; intros p bs; cbn [mvp_born_binders map].
  - intros [= <-] _. constructor.
  - destruct (cty i) as [b|] eqn:hc; [|discriminate].
    destruct (mvp_born_binders cty (S p) l) as [bs'|] eqn:hr; [|discriminate].
    intros [= <-] h. destruct (h i b (or_introl eq_refl) hc) as [hcl ht].
    constructor.
    + cbn [nb_type]. rewrite (lift_closed _ _ _ hcl). exact ht.
    + exact (IH _ _ hr (fun i b hi => h i b (or_intror hi))).
Qed.

(** The captured variables of an index-free born reference, read back. *)
Definition mvp_born_cs (idx : list term) : list nat :=
  List.rev (map (fun t => match t with tRel i => i | _ => 0 end) idx).

(** Run 63: the facts of [mvp_born_closed_noix] without existentials (so
    that they can be used in a typing goal): the captured variables are
    [mvp_born_cs idx] and the body of the born reference is read by
    [mvp_bcontainer]. *)
Lemma born_noix_facts k cmd bc c q d T' ind' k' idx
  (hcl : mvp_born_closedb D target md T) (hk : In k (mvp_bkeys T)) (hc : mvp_container D k = Some cmd)
  (hbc : In bc cmd.(ind_bodies)) (hcc : In c bc.(ind_ctors))
  (hd : nth_error (List.rev c.(cstr_args)) q = Some d)
  (hat : mvp_born_at D target md T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args)) q d.(decl_type) = Some (T', ind', k', idx))
  (hix : mvp_born_ixb D (Some (T', ind', k', idx))) :
  In k' (mvp_bkeys T) /\
  mvp_bcontainer D ind' = match mvp_container D k' with
    | Some c' => match nth_error c'.(ind_bodies) ind'.(inductive_ind) with Some b => Some (c', b) | None => None end
    | None => None end /\
  idx = map tRel (List.rev (mvp_born_cs idx)) /\
  mvp_born_binders (mvp_born_capty D target k (mvp_bcaps T k) k.1.1 cmd (List.rev c.(cstr_args)) q) 0
    (List.rev (mvp_born_cs idx)) = Some (mvp_bcaps T k').
Proof.
  destruct (mvp_born_closed_noix D target md T k cmd bc c q d T' ind' k' idx hcl hk hc hbc hcc hd hat hix)
    as [_ [hk' [hm [cs [c' [b [_ [_ [_ [ei hbs]]]]]]]]]].
  have ecs : List.rev (mvp_born_cs idx) = List.rev cs.
  { rewrite /mvp_born_cs List.rev_involutive ei map_map /=. f_equal. apply map_id. }
  rewrite ecs. split; [exact hk'|]. split; [|split; [exact ei|exact hbs]].
  rewrite /mvp_bcontainer /mvp_container -hm. destruct lookup_global as [[]|]; reflexivity.
Qed.

(** Run 63 (run 65: each per-key hypothesis of [hkey] carries its own
    [ue'], as the gate chooses [ue] key by key): the born field of a field
    of a constructor of a key [k] of a
    closed table, accepted by the born field check, is typed at the copy
    sort of the field in the copy context of [k] (the [copy_born_ok] shape
    of [copy_fields_typed_gb]), given the per-key copy hypotheses of the
    keys of the table. *)
Theorem born_field_typed ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (hkey : forall k' cmd' b0 bc', In k' (mvp_bkeys T) -> mvp_container D k' = Some cmd' ->
     nth_error cmd'.(ind_bodies) b0 = Some bc' ->
     {ue' : option LevelSet.t & mvp_ue_ok ue' (global_ext_levels Σ) /\
     consistent_instance_ext Σ cmd'.(ind_universes) k'.1.2 /\
     mvp_args_capb_mt ue' D target md mt (mvp_bcaps T k') k' cmd' = true /\
     mvp_copy_ix_wb mvp_wx cvx ue' D k' bc' /\ wf_sort Σ bc'.(ind_sort)@[k'.1.2]})
  k cmd bc c q d T' ind' k' idx
  (hcl : mvp_born_closedb D target md T) (hk : In k (mvp_bkeys T)) (hc : mvp_container D k = Some cmd)
  (hbc : In bc cmd.(ind_bodies)) (hcc : In c bc.(ind_ctors))
  (hd : nth_error (List.rev c.(cstr_args)) q = Some d)
  (hat : mvp_born_at D target md T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args)) q d.(decl_type) = Some (T', ind', k', idx))
  (hfd : mvp_born_fieldb D target md T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args)) q d)
  (fb : nat -> term -> option nested_field_view) (P : nat -> Prop) (Ξ1 Ξc : context)
  (hl1 : #|Ξ1| = q) (hlc : #|Ξc| = q)
  (hpre : forall j, j < q -> nth_error (List.rev c.(cstr_args)) j = nth_error Ξ1 j)
  (hP : forall j, j < q -> P j)
  (hfb : forall j dj, nth_error (List.rev c.(cstr_args)) j = Some dj ->
     mvp_born_at D target md T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args)) j dj.(decl_type) = None ->
     fb j dj.(decl_type) = None)
  (hw : wf_local Σt (md.(ind_params) ,,, (Ξc ++ nested_binders_context (mvp_bcaps T k))))
  (hinv : copy_cinv4 target k fb P Ξ1 Ξc) :
  (Σt ;;; md.(ind_params) ,,, (Ξc ++ nested_binders_context (mvp_bcaps T k)) |-
     nested_field_target target uabs #|mvp_originals D kn target md|
       (nfv_container ind' k'.1.2 k'.2 (mvp_params_at (mvp_npars md) (#|mvp_bcaps T k| + q)) idx
          (mvp_base_in D (mvp_bkeys T) k' + ind'.(inductive_ind))) :
     tSort (mvp_copy_sort_sh target k.1.1 cmd k (mvp_bcaps T k) q (mvp_set_sort d.(decl_sort)@[k.1.2] d))) ×
  (relevance_of_sort (mvp_copy_sort_sh target k.1.1 cmd k (mvp_bcaps T k) q (mvp_set_sort d.(decl_sort)@[k.1.2] d)) =
   relevance_of_sort d.(decl_sort)).
Proof.
  move: hfd. rewrite /mvp_born_fieldb hat. move/andP => [/andP [hix hsort] hcap].
  have [hk' [ebc [ei hbs]]] := born_noix_facts k cmd bc c q d T' ind' k' idx hcl hk hc hbc hcc hd hat hix.
  move: hsort ebc. rewrite /mvp_born_sortb.
  destruct (mvp_bcontainer D ind') as [[c' b]|] eqn:hbc'; [|discriminate].
  move/andP => [hs1 hs2] ebc.
  destruct (mvp_container D k') as [c''|] eqn:hc'; [|discriminate].
  destruct (nth_error c''.(ind_bodies) ind'.(inductive_ind)) as [b''|] eqn:hb'; [|discriminate].
  injection ebc as <- <-.
  have hnil : b.(ind_indices) = [].
  { move: hix. rewrite /mvp_born_ixb hbc'. destruct (ind_indices b); [reflexivity|discriminate]. }
  destruct (hkey k' c' _ b hk' hc' hb') as [ue' [hue' [hcons [hargs [hixw hs]]]]].
  split; [|exact (eqb_eq _ _ hs2)]. rewrite (eqb_eq _ _ hs1).
  have el : #|Ξc ++ nested_binders_context (mvp_bcaps T k)| = #|mvp_bcaps T k| + q.
  { rewrite length_app /nested_binders_context List.length_rev length_map hlc. apply Nat.add_comm. }
  rewrite /mvp_npars -el. rewrite ei.
  refine (born_field_ref_typed ind' k' (mvp_born_cs idx) c' b ue' hue' hk' hc' hb' hnil hcons hargs hixw hs _ hw _).
  refine (born_binders_typed _ _ _ _ _ hbs _).
  intros i b0 hi hb0.
  have hin : In (tRel i) idx by rewrite ei; apply in_map, hi.
  exact (born_capture_typed fb k cmd (mvp_bcaps T k) (List.rev c.(cstr_args)) Ξ1 Ξc P q i idx b0
    hl1 hlc hpre hP hfb hw hinv hcap hin hb0).
Qed.

(** Run 63: the key-view of the born copies preserves the field target (so
    it is a legal [vc] of the generic copy field). *)
Lemma mvp_view_ccK_target K u v :
  nested_field_target target u #|mvp_originals D kn target md| (mvp_view_ccK D md K v) =
  nested_field_target target u #|mvp_originals D kn target md| v.
Proof.
  induction v as [t|i args|ind ui0 ps cs ix cp|na sA sB A body IH]; cbn [mvp_view_ccK]; try reflexivity.
  - destruct (Nat.leb_spec #|md.(ind_bodies)| i) as [h|h]; [|reflexivity].
    destruct (mvp_key_at D K (i - #|md.(ind_bodies)|)) as [[k' b]|]; [|reflexivity].
    cbn [nested_field_target]. rewrite /mvp_originals length_map.
    have -> : #|md.(ind_bodies)| + (i - #|md.(ind_bodies)|) = i by lia. reflexivity.
  - cbn [nested_field_target]. rewrite IH. reflexivity.
Qed.

(** Run 63: the copy field of a key over the table (not born, not an old
    key) is the generic copy field at the table base with the key-view,
    when the born reduct of a fixed field is the generic one (no
    certificate reduct; e.g. by [mvp_fix_red_b_noentry]). *)
Lemma mvp_copy_field_K_g C cmd k kc q tc
  (hred : mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc = mk_fixed ->
     mvp_born_red D target k q tc = mvp_beta_or_b target mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 tc))) :
  mvp_copy_field_K D target md T C cmd k kc #|kc| q tc =
  mvp_copy_field_g target md kc (mvp_base_in D (mvp_bkeys T) k) (mvp_view_ccK D md (mvp_bkeys T)) C cmd k q tc.
Proof.
  rewrite /mvp_copy_field_K /mvp_copy_field_g.
  destruct (mvp_classify _ _ _ _ _ _) eqn:hc; try reflexivity.
  rewrite (hred eq_refl). reflexivity.
Qed.

(** Run 63: the born part of the copy field over the table, as the override
    of [mvp_copy_field_gb]. *)
Definition mvp_born_fb C cmd k (kc : list nested_binder) (Tc : context) (q : nat) (tc : term) : option nested_field_view :=
  match mvp_born_at D target md T C cmd k kc Tc q tc with
  | Some (_, ind', k', idx) =>
    Some (nfv_container ind' k'.1.2 k'.2 (mvp_params_at (mvp_npars md) (#|kc| + q)) idx
      (mvp_base_in D (mvp_bkeys T) k' + ind'.(inductive_ind)))
  | None => None
  end.

(** Run 63: the copy field of a new key of the table is the generic copy
    field with the born override (same reduct condition as
    [mvp_copy_field_K_g]). *)
Lemma mvp_copy_field_b_gb C cmd k kc Tc q tc
  (hnew : existsb (fun k0 => k == k0) keys = false)
  (hred : mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc = mk_fixed ->
     mvp_born_red D target k q tc = mvp_beta_or_b target mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 tc))) :
  mvp_copy_field_b D target md ik keys T C cmd k kc Tc q tc =
  mvp_copy_field_gb target md kc (mvp_base_in D (mvp_bkeys T) k) (mvp_view_ccK D md (mvp_bkeys T))
    (mvp_born_fb C cmd k kc Tc) C cmd k q tc.
Proof.
  rewrite /mvp_copy_field_b /mvp_copy_field_gb /mvp_born_fb.
  destruct (mvp_born_at _ _ _ _ _ _ _ _ _ _ _) as [[[[T' ind'] k'] idx]|]; [reflexivity|].
  rewrite hnew. exact (mvp_copy_field_K_g C cmd k kc q tc hred).
Qed.

End BornTyping.
