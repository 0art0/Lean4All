(** * Run 136: the order and side checks of the G2 (ix) originals

    The checks behind [mvp_original_ncc_typed_cv], read over the occurrence
    of the ix share [mvp_occurrence_k_ix] and its first occurrence
    [mvp_first_occ_ix] in place of [mvp_occurrence] / [mvp_first_occ]: the
    late and lead order checks, the occurrence sorts, the closed captures,
    the capture telescopes, the dependency check and the result instance.
    Each comes with the spec read by the typing proof.  Nothing here is
    wired into the gate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst PCUICClosed PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpNorm NestedMvpCompile NestedMvpTarget NestedMvpInfer NestedMvpIContainerIx NestedMvpCompileIx NestedMvpShareIx NestedMvpILead NestedMvpConv.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section OrigIxChecks.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) (ik : list mvp_key).

Local Abbreviation OCC := (mvp_occurrence_k_ix Σ kn target md ik).
Local Abbreviation FO := (mvp_first_occ_ix Σ kn).

Lemma mvp_occurrence_k_ix_some g q t p : OCC g q t = Some p -> mvp_iocc_ix Σ kn t = true /\ g <= q.
Proof.
  rw /mvp_occurrence_k_ix. destruct (mvp_iocc_ix Σ kn t); [|discriminate].
  destruct (Nat.leb_spec g q); [|discriminate]. now split.
Qed.

Lemma mvp_occurrence_k_ix_inv g q t ind k : OCC g q t = Some (ind, k) ->
  exists args, t = tInd ind k.1.2 args /\ ind.(inductive_mind) = k.1.1 /\ k.1.1 <> kn.
Proof.
  unfold mvp_occurrence_k_ix. destruct (mvp_iocc_ix Σ kn t) eqn:ho; [|discriminate].
  destruct (g <=? q); [|discriminate].
  destruct t; try discriminate. intros [= <- <-]. exists args. cbn. split; [reflexivity|split; [reflexivity|]].
  cbn in ho. move/andP: ho => [hne _]. intros e. subst. by rw eqb_refl in hne.
Qed.

(** Run 196 (A1r): the container of an ix occurrence is its raw declaration
    (the ix recogniser tests the raw lookup for [mvp_icontainer], which
    refuses let-ins, so the guarded zeta image is never taken). *)
Lemma mvp_occurrence_k_ix_lookup g q t ind k cmd : OCC g q t = Some (ind, k) ->
  mvp_container Σ k = Some cmd -> lookup_global Σ k.1.1 = Some (InductiveDecl cmd).
Proof.
  intros ho hcm. have [args [et [em _]]] := mvp_occurrence_k_ix_inv _ _ _ _ _ ho.
  have [hio _] := mvp_occurrence_k_ix_some _ _ _ _ ho. rw et in hio. move: hio hcm.
  rw /mvp_iocc_ix em. move/andP=> [_]. destruct (lookup_global Σ k.1.1) as [[|cd]|] eqn:hl; try discriminate.
  destruct (nth_error (ind_bodies cd) (inductive_ind ind)); [|discriminate].
  move/andP=> [/andP [/andP [hic _] _] _].
  have hn : NestedMvpZeta.mvp_has_letb cd = false.
  { move: hic. destruct mvp_gsw => hic; exact (mvp_icontainer_noletb _ hic). }
  rw (mvp_container_lookup _ _ _ hl hn). intros [= <-]. reflexivity.
Qed.

(** ** Late order *)
Fixpoint mvp_late_fieldsb_ix (dx : bool) (cv : context -> Sort.t -> term -> term -> bool) (Γg : context) g q
  (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    if (if q <? g then true
        else if isSome (OCC g q d.(decl_type)) then true
        else mvp_late_fieldb_d dx cv Σ kn md Γg g q d)
    then mvp_late_fieldsb_ix dx cv Γg g (S q) T
    else false
  end.

Definition mvp_late_okb_ix (dx : bool) (cv : context -> Sort.t -> term -> term -> bool) : bool :=
  forallb (fun b => forallb (fun c => let T := List.rev c.(cstr_args) in let g := FO T in
    mvp_late_fieldsb_ix dx cv (md.(ind_params) ,,, List.rev (firstn g T)) g 0 T) b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_late_fieldsb_ix_spec dx cv Γg g T : forall q, mvp_late_fieldsb_ix dx cv Γg g q T ->
  forall i d, nth_error T i = Some d -> g <= q + i ->
  OCC g (q + i) d.(decl_type) = None -> mvp_late_fieldb_d dx cv Σ kn md Γg g (q + i) d.
Proof.
  induction T as [|d0 T IH]; intros q h i d hi hle hn; [destruct i; discriminate|].
  cbn [mvp_late_fieldsb_ix] in h. destruct i as [|i]; cbn in hi.
  - injection hi as <-. rw Nat.add_0_r in hle hn |- *. move: h. rw hn /=.
    case: (Nat.ltb_spec q g) => hq /=; [lia|]. by case: (mvp_late_fieldb_d dx cv Σ kn md Γg g q d0).
  - rw -Nat.add_succ_comm. apply (IH (S q)); [|exact hi|rw Nat.add_succ_comm; exact hle|
      rw Nat.add_succ_comm; exact hn].
    move: h. case: (q <? g); [exact id|]. case: (isSome (OCC g q (decl_type d0))); [exact id|].
    by case: (mvp_late_fieldb_d dx cv Σ kn md Γg g q d0).
Qed.

Lemma mvp_late_okb_ix_spec dx cv : mvp_late_okb_ix dx cv ->
  forall b c, In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  forall i d, nth_error (List.rev c.(cstr_args)) i = Some d -> FO (List.rev c.(cstr_args)) <= i ->
  OCC (FO (List.rev c.(cstr_args))) i d.(decl_type) = None ->
  mvp_late_fieldb_d dx cv Σ kn md
    (md.(ind_params) ,,, List.rev (firstn (FO (List.rev c.(cstr_args))) (List.rev c.(cstr_args))))
    (FO (List.rev c.(cstr_args))) i d.
Proof.
  move=> h b c hb hc i d hi hle hn.
  move/forallb_forall: h => /(_ b hb) /forallb_forall /(_ c hc) h.
  exact (mvp_late_fieldsb_ix_spec dx cv _ _ _ 0 h i d hi hle hn).
Qed.

(** ** Lead order *)
Fixpoint mvp_orig_leads_ix (cv : context -> Sort.t -> term -> term -> bool) (Γ : context) g q (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match OCC g q d.(decl_type) with
    | Some p => mvp_orig_inst_cvb cv Σ kn md Γ (q - g) p.2 d.(decl_type)
    | None => true
    end && mvp_orig_leads_ix cv Γ g (S q) T
  end.

Definition mvp_orig_lead_ix (cv : context -> Sort.t -> term -> term -> bool) : bool :=
  forallb (fun b => forallb (fun c => let T := List.rev c.(cstr_args) in let g := FO T in
    mvp_orig_leads_ix cv (md.(ind_params) ,,, List.rev (firstn g T)) g 0 T) b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_orig_leads_ix_spec cv Γ g T : forall q, mvp_orig_leads_ix cv Γ g q T ->
  forall i d p, nth_error T i = Some d -> OCC g (q + i) d.(decl_type) = Some p ->
  mvp_orig_inst_cvb cv Σ kn md Γ (q + i - g) p.2 d.(decl_type).
Proof.
  induction T as [|d0 T IH]; intros q h i d p hi ho; [destruct i; discriminate|].
  cbn [mvp_orig_leads_ix] in h. move/andP: h => [h0 h1]. destruct i as [|i]; cbn in hi.
  - injection hi as <-. rw Nat.add_0_r in ho |- *. by rw ho in h0.
  - rw -Nat.add_succ_comm. apply (IH (S q) h1 i d p hi). by rw Nat.add_succ_comm.
Qed.

Lemma mvp_orig_lead_ix_spec cv : mvp_orig_lead_ix cv ->
  forall b c, In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  forall i d p, nth_error (List.rev c.(cstr_args)) i = Some d ->
  OCC (FO (List.rev c.(cstr_args))) i d.(decl_type) = Some p ->
  mvp_orig_inst_cvb cv Σ kn md (md.(ind_params) ,,, List.rev (firstn (FO (List.rev c.(cstr_args))) (List.rev c.(cstr_args))))
    (i - FO (List.rev c.(cstr_args))) p.2 d.(decl_type).
Proof.
  move=> h b c hb hc i d p hi ho.
  move/forallb_forall: h => /(_ b hb) /forallb_forall /(_ c hc) h.
  exact (mvp_orig_leads_ix_spec cv _ _ _ 0 h i d p hi ho).
Qed.

(** ** Occurrence sorts *)
Fixpoint mvp_occ_sorts_ix (g q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match OCC g q d.(decl_type) with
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
    end && mvp_occ_sorts_ix g (S q) T
  end.

Definition mvp_copy_sorts_ix : bool :=
  forallb (fun b => forallb (fun c => mvp_occ_sorts_ix (FO (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args)))
    b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_occ_sorts_ix_nth g q Ξ1 d Ξ2 ind k :
  mvp_occ_sorts_ix g q (Ξ1 ++ d :: Ξ2) -> OCC g (q + #|Ξ1|) d.(decl_type) = Some (ind, k) ->
  ∑ cmd bc, (mvp_container Σ k = Some cmd) × (nth_error cmd.(ind_bodies) ind.(inductive_ind) = Some bc) ×
    (subst_instance k.1.2 bc.(ind_sort) = d.(decl_sort)).
Proof.
  induction Ξ1 as [|x Ξ1 IH] in q |- *; cbn.
  - rw Nat.add_0_r => /andP [h _] ho. rw ho in h.
    destruct (mvp_container Σ k) as [cmd|] eqn:e1; [|discriminate].
    destruct (nth_error (ind_bodies cmd) (inductive_ind ind)) as [bc|] eqn:e2; [|discriminate].
    exists cmd, bc. split; [reflexivity|split; [exact e2|]]. now apply/eqb_spec.
  - move/andP => [_ h] ho. apply (IH (S q) h). now rw Nat.add_succ_comm.
Qed.

(** ** Closed captures *)
Fixpoint mvp_fields_caps_closed_ix (Tc : context) (g q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match OCC g q d.(decl_type) with
    | Some _ => forallb (fun i => match nth_error Tc (q - S i) with Some e => closedn 0 e.(decl_type) | None => false end)
        (mvp_occ_captures Σ q d.(decl_type))
    | None => true
    end && mvp_fields_caps_closed_ix Tc g (S q) T
  end.

Definition mvp_caps_closed_ix : bool :=
  forallb (fun b => forallb (fun c => let Tc := List.rev c.(cstr_args) in
    mvp_fields_caps_closed_ix Tc (FO Tc) 0 Tc) b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_fields_caps_closed_ix_nth Tc g q T i d p : mvp_fields_caps_closed_ix Tc g q T ->
  nth_error T i = Some d -> OCC g (q + i) d.(decl_type) = Some p ->
  forall j, In j (mvp_occ_captures Σ (q + i) d.(decl_type)) ->
  exists e, nth_error Tc (q + i - S j) = Some e /\ closedn 0 e.(decl_type).
Proof.
  induction T as [|d' T IH] in q, i |- *; intros h hi ho; destruct i; cbn in hi; try discriminate.
  - injection hi as <-. cbn in h. move/andP: h => [h _]. rw Nat.add_0_r in ho |- *. rw ho in h.
    intros j hj. move: (proj1 (forallb_forall _ _) h j hj).
    destruct (nth_error Tc (q - S j)) as [e|]; [|discriminate]. intros hc. now exists e.
  - cbn in h. move/andP: h => [_ h]. have e : q + S i = S q + i by lia. rw e in ho |- *. exact (IH (S q) i h hi ho).
Qed.

Lemma mvp_caps_closed_ix_spec b c i d p : mvp_caps_closed_ix ->
  In b md.(ind_bodies) -> In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) i = Some d ->
  OCC (FO (List.rev c.(cstr_args))) i d.(decl_type) = Some p ->
  forall j, In j (mvp_occ_captures Σ i d.(decl_type)) ->
  exists e, nth_error (List.rev c.(cstr_args)) (i - S j) = Some e /\ closedn 0 e.(decl_type).
Proof.
  move=> /forallb_forall h hb hc hi ho. move: (h b hb) => /forallb_forall /(_ c hc) hcc.
  exact (mvp_fields_caps_closed_ix_nth _ _ 0 _ i d p hcc hi ho).
Qed.

(** ** Capture telescopes: the captured fields have the telescope of the
    key in the ix table. *)
Fixpoint mvp_fields_caps_ok_ix (Tc : context) (g q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match OCC g q d.(decl_type) with
    | Some (_, k) => mvp_caps_eqb (mvp_cap_binders kn target Tc q (mvp_occ_captures Σ q d.(decl_type)))
        (mvp_key_caps_k_ix Σ kn target md ik k)
    | None => true
    end && mvp_fields_caps_ok_ix Tc g (S q) T
  end.

Definition mvp_caps_ok_ix : bool :=
  forallb (fun b => forallb (fun c => let Tc := List.rev c.(cstr_args) in mvp_fields_caps_ok_ix Tc (FO Tc) 0 Tc)
    b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_fields_caps_ok_ix_nth Tc g q T i d ind k : mvp_fields_caps_ok_ix Tc g q T -> nth_error T i = Some d ->
  OCC g (q + i) d.(decl_type) = Some (ind, k) ->
  mvp_binders_sim (mvp_cap_binders kn target Tc (q + i) (mvp_occ_captures Σ (q + i) d.(decl_type)))
    (mvp_key_caps_k_ix Σ kn target md ik k).
Proof.
  induction T as [|d' T IH] in q, i |- *; intros h hi ho; destruct i; cbn in hi; try discriminate.
  - injection hi as <-. cbn in h. move/andP: h => [h _]. rw Nat.add_0_r in ho |- *. rw ho in h.
    exact (mvp_caps_eqb_sim _ _ h).
  - cbn in h. move/andP: h => [_ h]. rw -Nat.add_succ_comm in ho |- *. exact (IH (S q) i h hi ho).
Qed.

Lemma mvp_caps_ok_ix_spec b c i d ind k : mvp_caps_ok_ix -> In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  nth_error (List.rev c.(cstr_args)) i = Some d ->
  OCC (FO (List.rev c.(cstr_args))) i d.(decl_type) = Some (ind, k) ->
  mvp_binders_sim (mvp_cap_binders kn target (List.rev c.(cstr_args)) i (mvp_occ_captures Σ i d.(decl_type)))
    (mvp_key_caps_k_ix Σ kn target md ik k).
Proof.
  move=> /forallb_forall h hb hc hi ho. move: (h b hb) => /forallb_forall /(_ c hc) hcc.
  exact (mvp_fields_caps_ok_ix_nth _ _ 0 _ i d ind k hcc hi ho).
Qed.

(** ** Dependencies *)
Definition mvp_fixedb_ix g q (t : term) : bool :=
  no_ind_occ kn t && negb (isSome (OCC g q t)).

Fixpoint mvp_depsgb_ix (w : bool) g (nf : list nat) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    is_assumption d &&
    (if mvp_fixedb_ix g q d.(decl_type)
     then forallb (fun i => noccur_between i 1 d.(decl_type)) nf
     else if q <? g then forallb (fun i => noccur_between i 1 d.(decl_type)) nf
     else if isSome (OCC g q d.(decl_type)) then mvp_occ_depsgb w Σ nf q d.(decl_type)
     else noccur_between 0 q d.(decl_type) || forallb (fun i => noccur_between i 1 d.(decl_type)) nf) &&
    mvp_depsgb_ix w g (if mvp_fixedb_ix g q d.(decl_type) then map S nf else 0 :: map S nf) (S q) T
  end.

Definition mvp_deps_gokb_ix (w : bool) : bool :=
  forallb (fun b => forallb (fun c => mvp_depsgb_ix w (FO (List.rev c.(cstr_args))) [] 0 (List.rev c.(cstr_args)))
    b.(ind_ctors)) md.(ind_bodies).

(** ** Result instance at the ix first occurrence *)
Definition mvp_res_inst_cvib_ix (cv : context -> Sort.t -> term -> term -> bool)
  (b : one_inductive_body) (c : constructor_body) : bool :=
  let T := List.rev c.(cstr_args) in
  let g := FO T in
  forallb (mvp_lower_okb (#|T| - g)) c.(cstr_indices) &&
  mvp_inst_check_cvi (mvp_ext_lookup Σ kn md) mvp_poly_inst cv
    (md.(ind_params) ,,, List.rev (firstn g T))
    (map (mvp_lower (#|T| - g)) c.(cstr_indices)) (List.rev (lift_context g 0 b.(ind_indices))).

Definition mvp_indexed_cvb_ix (cv : context -> Sort.t -> term -> term -> bool) : bool :=
  forallb (fun b => forallb is_assumption b.(ind_indices) &&
    forallb (mvp_cindices_retainedb kn target #|md.(ind_params)|) b.(ind_ctors) &&
    (is_nil b.(ind_indices) ||
     forallb (fun c => (#|c.(cstr_args)| <=? FO (List.rev c.(cstr_args))) || mvp_res_inst_cvib_ix cv b c)
       b.(ind_ctors)))
    md.(ind_bodies).

(** ** The fixed-field invariant at the ix occurrence *)
Definition mvp_fix_inv_ix (g : nat) (Ξ1 Ξc : context) : Prop :=
  forall p d, nth_error Ξ1 p = Some d -> OCC g p d.(decl_type) = None ->
    option_map decl_type (nth_error Ξc (#|Ξ1| - S p)) = Some (nested_map_names (mvp_rename kn target) d.(decl_type)).

Lemma mvp_fix_inv_ix_cons g Ξ1 Ξc d na s ty : mvp_fix_inv_ix g Ξ1 Ξc ->
  (OCC g #|Ξ1| d.(decl_type) = None -> ty = nested_map_names (mvp_rename kn target) d.(decl_type)) ->
  mvp_fix_inv_ix g (Ξ1 ++ [d]) (vass na s ty :: Ξc).
Proof.
  intros h hty p d' hp ho. rw length_app /=.
  destruct (Nat.lt_ge_cases p #|Ξ1|) as [hlt|hge].
  - rw nth_error_app1 // in hp. have -> : #|Ξ1| + 1 - S p = S (#|Ξ1| - S p) by lia. cbn. exact (h p d' hp ho).
  - rw nth_error_app2 // in hp. destruct (p - #|Ξ1|) as [|n] eqn:e; [|destruct n; cbn in hp; discriminate].
    cbn in hp. injection hp as <-.
    have ep : p = #|Ξ1| by lia. subst p. have -> : #|Ξ1| + 1 - S #|Ξ1| = 0 by lia. cbn. f_equal. exact (hty ho).
Qed.

End OrigIxChecks.
