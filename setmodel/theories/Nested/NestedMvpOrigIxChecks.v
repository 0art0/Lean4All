(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICReflect.
Require MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.Syntax.PCUICClosed.
Require MetaRocq.PCUIC.PCUICInductiveRenamingFacts MetaRocq.PCUIC.PCUICInductiveRenaming Stdlib.micromega.Lia.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer.
Require MetaRocq.SetModel.Nested.NestedMvpIContainerIx MetaRocq.SetModel.Nested.NestedMvpCompileIx.
Require MetaRocq.SetModel.Nested.NestedMvpShareIx MetaRocq.SetModel.Nested.NestedMvpILead.
Require MetaRocq.SetModel.Nested.NestedMvpConv MetaRocq.SetModel.Nested.NestedMvpShare Stdlib.ssr.ssreflect.
Require Stdlib.ssr.ssrbool.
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
  destruct (mvp_iocc_ix_inv _ _ _ _ _ ho) as (c0 & cdecl & idecl & _ & _ & _ & hne & _).
  intros e. subst. by rw eqb_refl in hne.
Qed.

(** Run 198: the container of an ix occurrence is the guarded zeta image
    of its raw declaration (the ix recogniser now reads the image). *)
Lemma mvp_occurrence_k_ix_lookup g q t ind k cmd : OCC g q t = Some (ind, k) ->
  mvp_container Σ k = Some cmd ->
  { c0 | lookup_global Σ k.1.1 = Some (InductiveDecl c0) /\ cmd = NestedMvpZeta.mvp_zeta_gd k.1.1 c0 }.
Proof.
  intros _ hcm. destruct (lookup_global Σ k.1.1) as [[|c0]|] eqn:hl.
  1,3: exfalso; destruct (mvp_container_inv _ _ _ hcm) as [c1 [h1 _]]; congruence.
  exists c0. split; [reflexivity|]. destruct (mvp_container_inv _ _ _ hcm) as [c1 [h1 e1]]. congruence.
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

(* ---- run 212: merged from NestedMvpOrigIxChecks2.v ---- *)
Module NestedMvpOrigIxChecks2.
(** * Run 136: further specs of the G2 (ix) original checks

    Key completeness over [mvp_keys_k_ix], the capture lemma of
    [mvp_depsgb_ix], the result-instance spec of [mvp_indexed_cvb_ix] and the
    caps table of the ix share.  Additive; nothing wired into the gate. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICReflect MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICInductiveRenamingFacts MetaRocq.PCUIC.PCUICInductiveRenaming.
Import Stdlib.micromega.Lia.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Import MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainerIx MetaRocq.SetModel.Nested.NestedMvpCompileIx MetaRocq.SetModel.Nested.NestedMvpShareIx MetaRocq.SetModel.Nested.NestedMvpILead MetaRocq.SetModel.Nested.NestedMvpConv MetaRocq.SetModel.Nested.NestedMvpShare.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".

Section OrigIxChecks2.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) (ik : list mvp_key).

Local Abbreviation OCC := (mvp_occurrence_k_ix Σ kn target md ik).
Local Abbreviation FO := (mvp_first_occ_ix Σ kn).

Lemma mvp_field_keys_k_ix_complete g q T i d ind k :
  nth_error T i = Some d -> OCC g (q + i) d.(decl_type) = Some (ind, k) ->
  In k (mvp_field_keys_k_ix Σ kn target md ik g q T).
Proof.
  induction T as [|d' T IH] in q, i |- *; [destruct i; discriminate|].
  destruct i as [|i]; cbn [nth_error mvp_field_keys_k_ix].
  - intros [= ->]. rw Nat.add_0_r => ->. now left.
  - intros hi ho. have hin := IH (S q) i hi ltac:(now rw -plus_n_Sm in ho).
    destruct (OCC g q (decl_type d')) as [[]|]; [now right|exact hin].
Qed.

Lemma mvp_keys_k_ix_complete b c i d ind k :
  In b md.(ind_bodies) -> In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) i = Some d ->
  OCC (FO (List.rev c.(cstr_args))) i d.(decl_type) = Some (ind, k) ->
  In k (mvp_keys_k_ix Σ kn target md ik).
Proof.
  intros hb hc hi ho. apply mvp_dedup_complete, in_or_app; right. apply in_concat.
  eexists; split; [apply in_map_iff; exists b; split; [reflexivity|exact hb]|].
  apply in_concat. eexists; split; [apply in_map_iff; exists c; split; [reflexivity|exact hc]|].
  exact (mvp_field_keys_k_ix_complete _ 0 _ i d ind k hi ho).
Qed.

Lemma mvp_depsb_capture_ix {w} g nf q T : mvp_depsgb_ix Σ kn target md ik w g nf q T ->
  forall i d p, nth_error T i = Some d -> OCC g (q + i) d.(decl_type) = Some p ->
  forall j, In j (mvp_occ_captures Σ (q + i) d.(decl_type)) ->
  j < q + i /\
  (j < i -> exists d', nth_error T (i - S j) = Some d' /\ mvp_fixedb_ix Σ kn target md ik g (q + i - S j) d'.(decl_type)) /\
  (i <= j -> ~ In (j - i) nf).
Proof.
  induction T as [|d T IH] in nf, q |- *; intros h [|i] d' ik' hi; cbn in hi; try discriminate; cbn in h;
    move/andP: h => [/andP [_ h1] h2].
  - injection hi as <-. rw Nat.add_0_r => ho j hj.
    have hf : mvp_fixedb_ix Σ kn target md ik g q d.(decl_type) = false by rw /mvp_fixedb_ix ho andb_false_r.
    have hg := proj2 (mvp_occurrence_k_ix_some _ _ _ _ _ _ _ _ _ ho).
    have e : (q <? g) = false by apply Nat.ltb_ge.
    rw hf e ho /= in h1. destruct (decl_type d) as [| | | | | | | | | | ind u args| | | | | | | | | ]; cbn in h1; try discriminate.
    destruct (proj1 (mvp_occ_captures_spec _ _ _ _ _ _) hj) as [hlt (a & hin & hocc)].
    split; [exact hlt|split; [lia|]]. intros _. rw Nat.sub_0_r. intros hin'.
    move: (proj1 (forallb_forall _ _) (proj1 (andb_prop _ _ h1)) _ hin).
    move/orP => [/orP [hn|hc]|/andP [_ hn]].
    + have := mvp_noccur_between_sub _ 0 q j 1 hn ltac:(lia) ltac:(lia). by rw hocc.
    + destruct a; try discriminate. cbn [mvp_cap_depb] in hc. cbn [noccur_between] in hocc.
      move/andP: hc => [_ /negP hne]. apply hne.
      apply existsb_exists. exists j. split; [exact hin'|]. apply Nat.eqb_eq.
      apply orb_false_elim in hocc as [h1' h2']. apply Nat.ltb_ge in h1'. apply Nat.leb_gt in h2'. lia.
    + have := proj1 (forallb_forall _ _) hn j hin'. by rw hocc.
  - rw -plus_n_Sm => ho j hj.
    destruct (IH _ _ h2 i d' ik' hi ho j hj) as (hlt & hfx & hnf). split; [exact hlt|split].
    + intros hji. destruct (Nat.eq_dec j i) as [->|hne].
      * rw Nat.sub_diag. exists d. split; [reflexivity|].
        have -> : S (q + i) - S i = q by lia.
        destruct (mvp_fixedb_ix Σ kn target md ik g q d.(decl_type)) eqn:ef; [reflexivity|].
        exfalso. apply (hnf (Nat.le_refl _)). rw Nat.sub_diag. now left.
      * destruct (hfx ltac:(lia)) as (d'' & hd'' & hf''). exists d''.
        have -> : S i - S j = S (i - S j) by lia. split; [exact hd''|].
        exact hf''.
    + intros hij hin. apply (hnf ltac:(lia)).
      have -> : j - i = S (j - S i) by lia.
      destruct (mvp_fixedb_ix _ _ _ _ _ _ _ _); [|right]; apply in_map_iff; now exists (j - S i).
Qed.

Lemma mvp_indexed_cvb_ix_spec cv : mvp_indexed_cvb_ix Σ kn target md cv -> forall b, In b md.(ind_bodies) ->
  b.(ind_indices) = [] \/
  forall c, In c b.(ind_ctors) -> #|c.(cstr_args)| <= FO (List.rev c.(cstr_args)) \/ mvp_res_inst_cvib_ix Σ kn md cv b c.
Proof.
  rw /mvp_indexed_cvb_ix. move=> /forallb_forall h b hb. move: (h b hb) => /andP [_ h3].
  move/orP: h3 => [h3|h3]; [left; destruct (ind_indices b); [reflexivity|discriminate]|right].
  intros c hc. move: (proj1 (forallb_forall _ _) h3 c hc) => /orP [h4|h4]; [left; apply Nat.leb_le, h4|right; exact h4].
Qed.

Lemma mvp_caps_of_tbl_k_ix keys k cmd : In k keys -> mvp_container Σ k = Some cmd ->
  mvp_caps_of Σ kn target md (mvp_caps_tbl_k_ix Σ kn target md ik keys) k = mvp_key_caps_k_ix Σ kn target md ik k.
Proof.
  intros hk hcm. rw /mvp_caps_of.
  enough (e : mvp_caps_find (mvp_caps_tbl_k_ix Σ kn target md ik keys) k = Some (mvp_key_caps_k_ix Σ kn target md ik k))
    by rw e //.
  induction keys as [|k0 keys IH]; [destruct hk|]. cbn [mvp_caps_tbl_k_ix].
  destruct (k == k0) eqn:e.
  - apply eqb_eq in e. subst k0. rw hcm /= eqb_refl. reflexivity.
  - destruct hk as [->|hk]; [by rw eqb_refl in e|].
    destruct (mvp_container Σ k0); cbn; [rw e|]; exact (IH hk).
Qed.

End OrigIxChecks2.
End NestedMvpOrigIxChecks2.
