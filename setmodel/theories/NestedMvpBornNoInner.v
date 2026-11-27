(* Distributed under the terms of the MIT license. *)
(** * Run 140 (L6, T1): no inner view in the key arguments
    [mvp_noinner_ix]: no parameter argument of a key occurrence of a field
    ([mvp_occurrence_k_ix] at the first occurrence [mvp_first_occ_ix]) has an
    inner view [mvp_inner_view_ix].  Under it, the [hinner] premise of the
    born field correspondence holds vacuously ([mvp_noinner_ix_spec]).
    A decidable check, not wired into a gate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst PCUICClosed PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpNorm NestedMvpCompile NestedMvpTarget NestedMvpInfer NestedMvpIContainerIx NestedMvpCompileIx NestedMvpShareIx NestedMvpILead NestedMvpConv.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section NoInner.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) (ik : list mvp_key).

Local Notation OCC := (mvp_occurrence_k_ix Σ kn target md ik).
Local Notation FO := (mvp_first_occ_ix Σ kn).

Definition mvp_noinner_t (q : nat) (t : term) : bool :=
  match t with
  | tInd ind _ args => forallb (fun a => negb (isSome (mvp_inner_view_ix Σ kn q a))) (firstn (mvp_ind_npars Σ ind args) args)
  | _ => true
  end.

Fixpoint mvp_fields_noinner_ix (g q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    (if isSome (OCC g q d.(decl_type)) then mvp_noinner_t q d.(decl_type) else true)
    && mvp_fields_noinner_ix g (S q) T
  end.

Definition mvp_noinner_ix : bool :=
  forallb (fun b => forallb (fun c => let Tc := List.rev c.(cstr_args) in mvp_fields_noinner_ix (FO Tc) 0 Tc)
    b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_fields_noinner_ix_nth g q T i d p : mvp_fields_noinner_ix g q T -> nth_error T i = Some d ->
  OCC g (q + i) d.(decl_type) = Some p -> mvp_noinner_t (q + i) d.(decl_type).
Proof.
  induction T as [|d' T IH] in q, i |- *; intros h hi ho; destruct i; cbn in hi; try discriminate.
  - injection hi as <-. cbn in h. move/andP: h => [h _]. rewrite Nat.add_0_r in ho |- *. by rewrite ho in h.
  - cbn in h. move/andP: h => [_ h]. rewrite -Nat.add_succ_comm in ho |- *. exact (IH (S q) i h hi ho).
Qed.

Lemma mvp_noinner_ix_spec b c i d p ind0 u args a : mvp_noinner_ix -> In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  nth_error (List.rev c.(cstr_args)) i = Some d ->
  OCC (FO (List.rev c.(cstr_args))) i d.(decl_type) = Some p ->
  d.(decl_type) = tInd ind0 u args -> In a (firstn (mvp_ind_npars Σ ind0 args) args) ->
  mvp_inner_view_ix Σ kn i a = None.
Proof.
  move=> /forallb_forall h hb hc hi ho ht ha. move: (h b hb) => /forallb_forall /(_ c hc) hcc.
  have := mvp_fields_noinner_ix_nth _ 0 _ i d p hcc hi ho. rewrite ht /mvp_noinner_t /=.
  move=> /forallb_forall /(_ a ha). by case: (mvp_inner_view_ix Σ kn i a).
Qed.

(** ** Depth-one direct inner views (run 140)
    [mvp_arg_d1]: a key argument [a] of a field occurrence (captures [oc],
    key captures [kc]) has either no inner view, or the direct view
    [(0, a)] of an inner occurrence [a = tInd ind1 u1 args1] whose own key
    [k'] (by [mvp_occ_k_ix]) has plain (abstracted) arguments, no indices
    unless [a] is indexed, captures of the right number and types (read off
    [kc]), and a base in [ik] equal to its base in [keys]. *)
Local Notation CAP := (mvp_occ_captures Σ).
Local Notation AO := (mvp_arg_old kn target).

Fixpoint mvp_d1r (keys : list mvp_key) (g q : nat) (oc : list nat) (kc : list nested_binder) (t : term) {struct t} : bool :=
  match t with
  | tInd ind u args =>
    let np := mvp_ind_npars Σ ind args in
    let fix go (i : nat) (l : list term) : bool :=
      match l with
      | [] => true
      | a :: l =>
        (if np <=? i then true else
        match mvp_inner_view_ix Σ kn q a with
        | None => true
        | Some (n, t') =>
          if n =? 0 then if (t' == a) || (t' == mvp_strip_up a) then
          match t' with
          | tInd ind1 u1 args1 =>
            match mvp_occ_k_ix Σ kn target md ik g q t' with
            | Some (ind', k') =>
              if ind' == ind1 then
              if k' == (ind1.(inductive_mind), u1, map (mvp_arg_k_ix Σ kn target md ik g q (CAP q t')) (firstn (mvp_ind_npars Σ ind1 args1) args1)) then
              if mvp_inner_occ_ixn Σ kn t' || (#|skipn (mvp_ind_npars Σ ind1 args1) args1| =? 0) then
              if map (fun i => nth_error (map nb_type kc) (#|oc| - 1 - mvp_cap_index oc i)) (List.rev (CAP q t'))
                 == map Some (map nb_type (mvp_key_caps_k_ix Σ kn target md ik k')) then
              if existsb (fun k => k == k') keys then
              if mvp_base_in Σ ik k' =? mvp_base_in Σ keys k' then
                mvp_d1r keys g q (CAP q t') (mvp_key_caps_k_ix Σ kn target md ik k') a
              else false else false else false else false else false else false
            | None => false
            end
          | _ => false
          end else false else
          if n =? 1 then
          match a with
          | tLambda _ _ _ A _ t0 =>
            if t' == t0 then if closedn 0 (nested_map_names (mvp_rename kn target) A) then
            match t0 with
            | tInd ind1 u1 args1 =>
              match mvp_occ_k_ix Σ kn target md ik g (S q) (tInd ind1 u1 args1) with
              | Some (ind', k') =>
                if ind' == ind1 then
                if k' == (ind1.(inductive_mind), u1, map (mvp_arg_k_ix Σ kn target md ik g (S q) (CAP (S q) (tInd ind1 u1 args1))) (firstn (mvp_ind_npars Σ ind1 args1) args1)) then
                if mvp_inner_occ_ixn Σ kn (tInd ind1 u1 args1) then false else
                if #|skipn (mvp_ind_npars Σ ind1 args1) args1| =? 0 then
                if map (fun i => if i =? 0 then Some (nested_map_names (mvp_rename kn target) A)
                                 else nth_error (map nb_type kc) (#|oc| - 1 - mvp_cap_index oc (i - 1))) (List.rev (CAP (S q) (tInd ind1 u1 args1)))
                   == map Some (map nb_type (mvp_key_caps_k_ix Σ kn target md ik k')) then
                if existsb (fun k => k == k') keys then
                if mvp_base_in Σ ik k' =? mvp_base_in Σ keys k' then
                  mvp_d1r keys g (S q) (CAP (S q) (tInd ind1 u1 args1)) (mvp_key_caps_k_ix Σ kn target md ik k') t0
                else false else false else false else false else false else false
              | None => false
              end
            | _ => false
            end else false else false
          | _ => false
          end else false
        end) && go (S i) l
      end in
    go 0 args
  | tUp _ _ t1 => mvp_d1r keys g q oc kc t1
  | _ => true
  end.

Definition mvp_arg_d1 (keys : list mvp_key) (g q : nat) (oc : list nat) (kc : list nested_binder) (a : term) : bool :=
        match mvp_inner_view_ix Σ kn q a with
        | None => true
        | Some (n, t') =>
          if n =? 0 then if (t' == a) || (t' == mvp_strip_up a) then
          match t' with
          | tInd ind1 u1 args1 =>
            match mvp_occ_k_ix Σ kn target md ik g q t' with
            | Some (ind', k') =>
              if ind' == ind1 then
              if k' == (ind1.(inductive_mind), u1, map (mvp_arg_k_ix Σ kn target md ik g q (CAP q t')) (firstn (mvp_ind_npars Σ ind1 args1) args1)) then
              if mvp_inner_occ_ixn Σ kn t' || (#|skipn (mvp_ind_npars Σ ind1 args1) args1| =? 0) then
              if map (fun i => nth_error (map nb_type kc) (#|oc| - 1 - mvp_cap_index oc i)) (List.rev (CAP q t'))
                 == map Some (map nb_type (mvp_key_caps_k_ix Σ kn target md ik k')) then
              if existsb (fun k => k == k') keys then
              if mvp_base_in Σ ik k' =? mvp_base_in Σ keys k' then
                mvp_d1r keys g q (CAP q t') (mvp_key_caps_k_ix Σ kn target md ik k') a
              else false else false else false else false else false else false
            | None => false
            end
          | _ => false
          end else false else
          if n =? 1 then
          match a with
          | tLambda _ _ _ A _ t0 =>
            if t' == t0 then if closedn 0 (nested_map_names (mvp_rename kn target) A) then
            match t0 with
            | tInd ind1 u1 args1 =>
              match mvp_occ_k_ix Σ kn target md ik g (S q) (tInd ind1 u1 args1) with
              | Some (ind', k') =>
                if ind' == ind1 then
                if k' == (ind1.(inductive_mind), u1, map (mvp_arg_k_ix Σ kn target md ik g (S q) (CAP (S q) (tInd ind1 u1 args1))) (firstn (mvp_ind_npars Σ ind1 args1) args1)) then
                if mvp_inner_occ_ixn Σ kn (tInd ind1 u1 args1) then false else
                if #|skipn (mvp_ind_npars Σ ind1 args1) args1| =? 0 then
                if map (fun i => if i =? 0 then Some (nested_map_names (mvp_rename kn target) A)
                                 else nth_error (map nb_type kc) (#|oc| - 1 - mvp_cap_index oc (i - 1))) (List.rev (CAP (S q) (tInd ind1 u1 args1)))
                   == map Some (map nb_type (mvp_key_caps_k_ix Σ kn target md ik k')) then
                if existsb (fun k => k == k') keys then
                if mvp_base_in Σ ik k' =? mvp_base_in Σ keys k' then
                  mvp_d1r keys g (S q) (CAP (S q) (tInd ind1 u1 args1)) (mvp_key_caps_k_ix Σ kn target md ik k') t0
                else false else false else false else false else false else false
              | None => false
              end
            | _ => false
            end else false else false
          | _ => false
          end else false
        end.

Lemma mvp_d1r_strip keys g q oc kc t : mvp_d1r keys g q oc kc t = mvp_d1r keys g q oc kc (mvp_strip_up t).
Proof. induction t; cbn [mvp_strip_up]; try reflexivity. cbn [mvp_d1r]. assumption. Qed.

Lemma mvp_d1r_tInd keys g q oc kc ind u args : mvp_d1r keys g q oc kc (tInd ind u args) =
  forallb (mvp_arg_d1 keys g q oc kc) (firstn (mvp_ind_npars Σ ind args) args).
Proof.
  cbn [mvp_d1r]. set (np := mvp_ind_npars Σ ind args).
  match goal with |- ?F 0 args = _ => set (go := F) end.
  transitivity (forallb (mvp_arg_d1 keys g q oc kc) (firstn (np - 0) args)); [|by rewrite Nat.sub_0_r].
  generalize 0. clearbody np. induction args as [|a l IH]; intros i; [by rewrite firstn_nil|].
  change (go i (a :: l)) with ((if np <=? i then true else mvp_arg_d1 keys g q oc kc a) && go (S i) l).
  destruct (Nat.leb_spec np i) as [h|h].
  - replace (np - i) with 0 by lia. cbn [andb forallb firstn]. rewrite IH.
    replace (np - S i) with 0 by lia. reflexivity.
  - replace (np - i) with (S (np - S i)) by lia. cbn [firstn forallb]. rewrite IH. reflexivity.
Qed.

Definition mvp_d1_t (keys : list mvp_key) (g q : nat) (t : term) : bool :=
  match OCC g q t, t with
  | Some (_, k), tInd ind _ args =>
    mvp_d1r keys g q (CAP q t) (mvp_key_caps_k_ix Σ kn target md ik k) t
  | _, _ => true
  end.

Fixpoint mvp_fields_d1_ix (keys : list mvp_key) (g q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T => mvp_d1_t keys g q d.(decl_type) && mvp_fields_d1_ix keys g (S q) T
  end.

Definition mvp_innerd1_ix : bool :=
  let keys := mvp_keys_k_ix Σ kn target md ik in
  forallb (fun b => forallb (fun c => let Tc := List.rev c.(cstr_args) in mvp_fields_d1_ix keys (FO Tc) 0 Tc)
    b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_fields_d1_ix_nth keys g q T i d : mvp_fields_d1_ix keys g q T -> nth_error T i = Some d ->
  mvp_d1_t keys g (q + i) d.(decl_type).
Proof.
  induction T as [|d' T IH] in q, i |- *; intros h hi; destruct i; cbn in hi; try discriminate.
  - injection hi as <-. cbn in h. move/andP: h => [h _]. by rewrite Nat.add_0_r.
  - cbn in h. move/andP: h => [_ h]. rewrite -Nat.add_succ_comm. exact (IH (S q) i h hi).
Qed.

Lemma mvp_innerd1_ix_spec b c i d ind k : mvp_innerd1_ix -> In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  nth_error (List.rev c.(cstr_args)) i = Some d ->
  OCC (FO (List.rev c.(cstr_args))) i d.(decl_type) = Some (ind, k) ->
  mvp_d1r (mvp_keys_k_ix Σ kn target md ik) (FO (List.rev c.(cstr_args))) i (CAP i d.(decl_type))
    (mvp_key_caps_k_ix Σ kn target md ik k) d.(decl_type).
Proof.
  move=> /forallb_forall h hb hc hi ho. move: (h b hb) => /forallb_forall /(_ c hc) hcc.
  have := mvp_fields_d1_ix_nth _ _ 0 _ i d hcc hi. rewrite /mvp_d1_t /= ho.
  destruct (decl_type d) eqn:et; try (intros; reflexivity); try exact.
Qed.

(** [mvp_noinner_ix] is the special case without any inner view. *)
Lemma mvp_noinner_innerd1 : mvp_noinner_ix -> mvp_innerd1_ix.
Proof.
  move=> /forallb_forall h. apply/forallb_forall => b hb. apply/forallb_forall => c hc.
  move: (h b hb) => /forallb_forall /(_ c hc). cbv zeta.
  generalize (FO (List.rev c.(cstr_args))) => g. generalize 0 => q.
  induction (List.rev c.(cstr_args)) as [|d T IH] in q |- *; [done|].
  cbn. move=> /andP [h1 h2]. apply/andP; split; [|exact (IH _ h2)].
  rewrite /mvp_d1_t. destruct (OCC g q d.(decl_type)) as [[? ?]|]; [|done].
  destruct (decl_type d); try done. cbn in h1. rewrite mvp_d1r_tInd. apply/forallb_forall => a ha.
  move: h1 => /forallb_forall /(_ a ha). rewrite /mvp_arg_d1. by case: (mvp_inner_view_ix Σ kn q a).
Qed.

End NoInner.
