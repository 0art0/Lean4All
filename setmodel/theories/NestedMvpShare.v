(* Distributed under the terms of the MIT license. *)
(** * Run 31 (D3, option (ii)): the compiler with its shared pieces computed once

    [vm_compute] is call-by-value.  On a block with many keys the compiler
    of [NestedMvpCompile.v] recomputes, at every textual call,

    - [mvp_key_caps k] (a scan of the whole source block): twice per copy
      body, twice per copy constructor, once per copy field, once more per
      recursive copy field, and once per occurrence field of an original
      (through [mvp_key_sort]);
    - [mvp_keys] (a scan of the whole source block): once per recursive copy
      field and once per occurrence field of an original (through
      [mvp_base]), once per copy reference of a fixed field ([mvp_view_cc]);
    - [mvp_inner_keys]: once per fixed copy field ([mvp_view_c]).

    On the 15-key real [typing] block this is 163 evaluations of
    [mvp_key_caps] where 15 suffice (run 30 measurement).

    This file does NOT change the compiler.  It gives, for every definition
    of the pipeline, a variant that takes the inner keys [ik], the keys
    [keys] and a table [tbl] of the captures of the keys as arguments, and
    proves it EQUAL to the definition of [NestedMvpCompile.v] (plain
    equations, no side condition beyond "the arguments are the shared
    pieces").  [mvp_share] computes the pieces once and assembles the
    compiled block; [mvp_share_mt] says that it is [mvp_compile].

    Call-by-value discipline: a variant evaluates a shared piece exactly
    where the original evaluates the corresponding call ([mvp_base_in keys k]
    stays inside the local function of [mvp_copy_field_m_sh], the captures of
    a key are looked up where [mvp_key_caps k] stood), and the table has an
    entry only for a key that has a container (the capture check
    [mvp_copy_capb] computes the captures of exactly those keys).  A key
    without entry falls back on [mvp_key_caps], so the equations need no
    hypothesis on the keys met. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst PCUICClosed PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpNorm NestedMvpCompile.
From Stdlib Require Import ssreflect ssrbool.

Section Share.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

(** ** The table of the captures of the keys *)

Definition mvp_ctab : Type := list (mvp_key * list nested_binder).

Fixpoint mvp_caps_find (tbl : mvp_ctab) (k : mvp_key) : option (list nested_binder) :=
  match tbl with
  | [] => None
  | e :: tbl => if k == e.1 then Some e.2 else mvp_caps_find tbl k
  end.

(** The captures of [k] read in the table; computed as before for a key
    that has no entry. *)
Definition mvp_caps_of (tbl : mvp_ctab) (k : mvp_key) : list nested_binder :=
  match mvp_caps_find tbl k with
  | Some caps => caps
  | None => mvp_key_caps Σ kn target md k
  end.

(** One entry per key that has a container. *)
Fixpoint mvp_caps_tbl (keys : list mvp_key) : mvp_ctab :=
  match keys with
  | [] => []
  | k :: keys =>
    match mvp_container Σ k with
    | Some _ => (k, mvp_key_caps Σ kn target md k) :: mvp_caps_tbl keys
    | None => mvp_caps_tbl keys
    end
  end.

Definition mvp_ctab_ok (tbl : mvp_ctab) : Prop :=
  forall k caps, mvp_caps_find tbl k = Some caps -> caps = mvp_key_caps Σ kn target md k.

Lemma mvp_caps_tbl_ok keys : mvp_ctab_ok (mvp_caps_tbl keys).
Proof.
  induction keys as [|k0 keys IH]; intros k caps; cbn [mvp_caps_tbl mvp_caps_find]; [discriminate|].
  destruct (mvp_container Σ k0); [|exact (IH k caps)].
  cbn [mvp_caps_find fst snd]. destruct (k == k0) eqn:e; [|exact (IH k caps)].
  intros [= <-]. rewrite (eqb_eq _ _ e). reflexivity.
Qed.

Lemma mvp_caps_of_eq tbl k : mvp_ctab_ok tbl -> mvp_caps_of tbl k = mvp_key_caps Σ kn target md k.
Proof.
  intros h. rewrite /mvp_caps_of. destruct (mvp_caps_find tbl k) as [caps|] eqn:e; [|reflexivity].
  exact (h k caps e).
Qed.

(** ** Run 49: the readers of the compiler with the inner keys as an argument

    [mvp_arg_c] reads [mvp_inner_keys] (a scan of the whole source block)
    twice ([mvp_arg_c_k]), so under the call-by-value [vm_compute] every
    [mvp_occurrence] of a field that has an inner view scans the block
    twice.  With one inner key the scan is cheap; on the real [typing]
    block with the lambda-over-lift key arguments of run 49 (11 inner keys)
    it costs 1.6 s, one [mvp_occurrence] 3.3 s, one [mvp_key_caps] about
    30 s, and the table of the captures of the 21 keys does not answer in
    900 s.  The variants below take the inner keys [K] as an argument (they
    are the definitions of [NestedMvpCompile.v] with [mvp_arg_k K] in place
    of [mvp_arg_c]) and are EQUAL to them at [K := mvp_inner_keys]; the
    compiler is not changed. *)
Section Keyed.
Context (K : list mvp_key).

Definition mvp_occurrence_k (g q : nat) (t : term) : option (inductive * mvp_key) :=
  if mvp_iocc Σ kn t && (g <=? q) then
    match t with
    | tInd ind u args =>
      Some (ind, (ind.(inductive_mind), u,
        map (fun a => mvp_arg_k Σ kn target md K g q (mvp_occ_captures Σ q (tInd ind u args)) a)
          (firstn (mvp_ind_npars Σ ind args) args)))
    | _ => None
    end
  else None.

Fixpoint mvp_field_keys_k (g q : nat) (T : context) : list mvp_key :=
  match T with
  | [] => []
  | d :: T =>
    match mvp_occurrence_k g q d.(decl_type) with
    | Some (_, k) => k :: mvp_field_keys_k g (S q) T
    | None => mvp_field_keys_k g (S q) T
    end
  end.

Definition mvp_ctor_keys_k (T : context) : list mvp_key := mvp_field_keys_k (mvp_first_occ Σ kn T) 0 T.

Definition mvp_keys_k : list mvp_key :=
  mvp_dedup (K ++ concat (map (fun b => concat (map (fun c => mvp_ctor_keys_k (List.rev c.(cstr_args)))
    b.(ind_ctors))) md.(ind_bodies))).

Fixpoint mvp_fields_caps_k (Tc : context) (g q : nat) (T : context) (k : mvp_key) : option (list nested_binder) :=
  match T with
  | [] => None
  | d :: T =>
    match mvp_occurrence_k g q d.(decl_type) with
    | Some (_, k') =>
      if k == k' then Some (mvp_cap_binders kn target Tc q (mvp_occ_captures Σ q d.(decl_type)))
      else mvp_fields_caps_k Tc g (S q) T k
    | None => mvp_fields_caps_k Tc g (S q) T k
    end
  end.

Definition mvp_ctor_caps_k (c : constructor_body) (k : mvp_key) : option (list nested_binder) :=
  let Tc := List.rev c.(cstr_args) in mvp_fields_caps_k Tc (mvp_first_occ Σ kn Tc) 0 Tc k.

Fixpoint mvp_inner_caps_k (Tc : context) (g q : nat) (t : term) (k : mvp_key) {struct t} : option (list nested_binder) :=
  match t with
  | tInd ind u args =>
    if mvp_iocc Σ kn (tInd ind u args) && (g <=? q) then
      mvp_first_some (firstn (mvp_ind_npars Σ ind args) (map (fun a =>
        if mvp_inner_occ_h Σ kn a then
          match mvp_occurrence_k g q a with
          | Some (_, k') => if k == k' then Some (mvp_cap_binders kn target Tc q (mvp_occ_captures Σ q a))
                           else mvp_inner_caps_k Tc g q a k
          | None => mvp_inner_caps_k Tc g q a k
          end
        else match a with
          | tLambda na sA _ A _ b =>
            if mvp_lam_inner_occ_h Σ kn a && mvp_lam_capb Σ (S q) b then
              match mvp_occurrence_k g (S q) b with
              | Some (_, k') =>
                if k == k' then Some (mvp_cap_binders_lam kn target na sA A Tc (S q) (mvp_occ_captures Σ (S q) b)) else None
              | None => None
              end
            else if mvp_gsw then
              if mvp_lam_up_inner_u Σ kn a && mvp_lam_capb Σ (S q) (mvp_strip_up b) then
                match mvp_occurrence_k g (S q) (mvp_strip_up b) with
                | Some (_, k') =>
                  if k == k' then
                    Some (mvp_cap_binders_lam kn target na sA A Tc (S q) (mvp_occ_captures Σ (S q) (mvp_strip_up b)))
                  else None
                | None => None
                end
              else None
            else None
          | tUp _ _ _ =>
            if mvp_lsw then
              if mvp_inner_occ_h Σ kn (mvp_strip_up a) then
                match mvp_occurrence_k g q (mvp_strip_up a) with
                | Some (_, k') => if k == k' then Some (mvp_cap_binders kn target Tc q (mvp_occ_captures Σ q (mvp_strip_up a)))
                                 else if mvp_li then mvp_inner_caps_k Tc g q (mvp_strip_up a) k else None
                | None => if mvp_li then mvp_inner_caps_k Tc g q (mvp_strip_up a) k else None
                end
              else None
            else None
          | _ => None
          end) args))
    else None
  | _ => None
  end.

Fixpoint mvp_fields_inner_caps_k (Tc : context) (g q : nat) (T : context) (k : mvp_key) : option (list nested_binder) :=
  match T with
  | [] => None
  | d :: T =>
    match mvp_inner_caps_k Tc g q d.(decl_type) k with
    | Some caps => Some caps
    | None => mvp_fields_inner_caps_k Tc g (S q) T k
    end
  end.

Definition mvp_ctor_inner_caps_k (c : constructor_body) (k : mvp_key) : option (list nested_binder) :=
  let Tc := List.rev c.(cstr_args) in mvp_fields_inner_caps_k Tc (mvp_first_occ Σ kn Tc) 0 Tc k.

Definition mvp_key_caps_k (k : mvp_key) : list nested_binder :=
  match mvp_first_some (concat (map (fun b => map (fun c => mvp_ctor_caps_k c k) b.(ind_ctors)) md.(ind_bodies))) with
  | Some caps => caps
  | None =>
    match mvp_first_some (concat (map (fun b => map (fun c => mvp_ctor_inner_caps_k c k) b.(ind_ctors)) md.(ind_bodies))) with
    | Some caps => caps
    | None => []
    end
  end.

Fixpoint mvp_caps_tbl_k (keys : list mvp_key) : mvp_ctab :=
  match keys with
  | [] => []
  | k :: keys =>
    match mvp_container Σ k with
    | Some _ => (k, mvp_key_caps_k k) :: mvp_caps_tbl_k keys
    | None => mvp_caps_tbl_k keys
    end
  end.

End Keyed.

Lemma mvp_occurrence_k_eq g q t :
  mvp_occurrence_k (mvp_inner_keys Σ kn target md) g q t = mvp_occurrence Σ kn target md g q t.
Proof. reflexivity. Qed.

Lemma mvp_field_keys_k_eq g q T :
  mvp_field_keys_k (mvp_inner_keys Σ kn target md) g q T = mvp_field_keys Σ kn target md g q T.
Proof.
  induction T as [|d T IH] in q |- *; cbn [mvp_field_keys_k mvp_field_keys]; [reflexivity|].
  rewrite mvp_occurrence_k_eq IH. reflexivity.
Qed.

Lemma mvp_keys_k_eq : mvp_keys_k (mvp_inner_keys Σ kn target md) = mvp_keys Σ kn target md.
Proof.
  unfold mvp_keys_k, mvp_keys. do 3 apply f_equal. apply map_ext => b. apply f_equal. apply map_ext => c.
  exact (mvp_field_keys_k_eq _ 0 _).
Qed.

Lemma mvp_fields_caps_k_eq Tc g q T k :
  mvp_fields_caps_k (mvp_inner_keys Σ kn target md) Tc g q T k = mvp_fields_caps Σ kn target md Tc g q T k.
Proof.
  induction T as [|d T IH] in q |- *; cbn [mvp_fields_caps_k mvp_fields_caps]; [reflexivity|].
  rewrite mvp_occurrence_k_eq IH. reflexivity.
Qed.

(** The two nested fixpoints have the same text up to the unfolding of
    [mvp_occurrence_k] and of [mvp_arg_c]. *)
Lemma mvp_inner_caps_k_eq Tc g q t k :
  mvp_inner_caps_k (mvp_inner_keys Σ kn target md) Tc g q t k = mvp_inner_caps Σ kn target md Tc g q t k.
Proof. reflexivity. Qed.

Lemma mvp_fields_inner_caps_k_eq Tc g q T k :
  mvp_fields_inner_caps_k (mvp_inner_keys Σ kn target md) Tc g q T k = mvp_fields_inner_caps Σ kn target md Tc g q T k.
Proof.
  induction T as [|d T IH] in q |- *; cbn [mvp_fields_inner_caps_k mvp_fields_inner_caps]; [reflexivity|].
  rewrite mvp_inner_caps_k_eq IH. reflexivity.
Qed.

Lemma mvp_key_caps_k_eq k : mvp_key_caps_k (mvp_inner_keys Σ kn target md) k = mvp_key_caps Σ kn target md k.
Proof.
  unfold mvp_key_caps_k, mvp_key_caps.
  have e1 : concat (map (fun b => map (fun c => mvp_ctor_caps_k (mvp_inner_keys Σ kn target md) c k) b.(ind_ctors))
              md.(ind_bodies)) =
            concat (map (fun b => map (fun c => mvp_ctor_caps Σ kn target md c k) b.(ind_ctors)) md.(ind_bodies)).
  { apply f_equal. apply map_ext => b. apply map_ext => c. exact (mvp_fields_caps_k_eq _ _ 0 _ k). }
  have e2 : concat (map (fun b => map (fun c => mvp_ctor_inner_caps_k (mvp_inner_keys Σ kn target md) c k) b.(ind_ctors))
              md.(ind_bodies)) =
            concat (map (fun b => map (fun c => mvp_ctor_inner_caps Σ kn target md c k) b.(ind_ctors)) md.(ind_bodies)).
  { apply f_equal. apply map_ext => b. apply map_ext => c. exact (mvp_fields_inner_caps_k_eq _ _ 0 _ k). }
  rewrite e1 e2. reflexivity.
Qed.

Lemma mvp_caps_tbl_k_eq keys : mvp_caps_tbl_k (mvp_inner_keys Σ kn target md) keys = mvp_caps_tbl keys.
Proof.
  induction keys as [|k keys IH]; cbn [mvp_caps_tbl_k mvp_caps_tbl]; [reflexivity|].
  rewrite mvp_key_caps_k_eq IH. reflexivity.
Qed.

(** ** The shared variants *)

Section Pieces.
Context (ik keys : list mvp_key) (tbl : mvp_ctab).

Fixpoint mvp_view_cc_sh (v : nested_field_view) : nested_field_view :=
  match v with
  | nfv_recursive i args =>
    if #|md.(ind_bodies)| <=? i then
      match mvp_key_at Σ keys (i - #|md.(ind_bodies)|) with
      | Some (k', b) => nfv_container (mkInd k'.1.1 b) k'.1.2 k'.2 [] args (i - #|md.(ind_bodies)|)
      | None => v
      end
    else v
  | nfv_product na sA sB A body => nfv_product na sA sB A (mvp_view_cc_sh body)
  | _ => v
  end.

Definition mvp_view_c_sh (v : nested_field_view) : nested_field_view :=
  match ik with [] => v | _ :: _ => mvp_view_cc_sh v end.

Definition mvp_original_field_sh (g q : nat) (t : term) : nested_field_view :=
  match mvp_occurrence_k ik g q t with
  | Some (ind, k) =>
    nfv_container ind (k.1.2) k.2 (mvp_params_at (mvp_npars md) q)
      (map tRel (List.rev (mvp_occ_captures Σ q t)) ++ mvp_occ_indices Σ kn target t)
      (mvp_base_in Σ keys k + ind.(inductive_ind))
  | None => mvp_view_of_term target (mvp_instance md) (nested_map_names (mvp_rename kn target) t)
  end.

Definition mvp_orig_sort_sh (g q : nat) (d : context_decl) : sort :=
  match mvp_occurrence_k ik g q d.(decl_type) with
  | Some (_, k) =>
    match mvp_container Σ k with
    | Some cmd => mvp_cap_sort (mvp_caps_of tbl k) k.1.2 cmd d.(decl_sort)
    | None => d.(decl_sort)
    end
  | None => d.(decl_sort)
  end.

Fixpoint mvp_orig_sorts_sh (g q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_orig_sort_sh g q d) d :: mvp_orig_sorts_sh g (S q) T
  end.

Definition mvp_original_constructor_sh (c : constructor_body) : ident * nested_constructor_view :=
  (c.(cstr_name), mvp_fields (mvp_original_field_sh (mvp_first_occ Σ kn (List.rev c.(cstr_args)))) 0
     (mvp_orig_sorts_sh (mvp_first_occ Σ kn (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args)))
     (fun q => mvp_params_at (mvp_npars md) q ++ map (nested_map_names (mvp_rename kn target)) c.(cstr_indices))).

Definition mvp_original_body_sh (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := []; nbv_indices := mvp_original_indices kn target b; nbv_sort := b.(ind_sort);
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map mvp_original_constructor_sh b.(ind_ctors) |}.

Definition mvp_originals_sh : list nested_body_view := map mvp_original_body_sh md.(ind_bodies).

(** The copies of a key [k]: its captures [kc] are a VALUE, looked up once
    per key by [mvp_copies_of_sh]. *)
Definition mvp_copy_field_m_sh (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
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
    mvp_view_c_sh (mvp_view_of_term target (mvp_instance md)
      (mvp_fix_red_b Σ target mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 tc))))
  end.

Definition mvp_copy_sort_sh (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (q : nat) (d : context_decl) : sort :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
  | mk_rec _ _ => mvp_cap_sort kc k.1.2 cmd d.(decl_sort)
  | mk_pi _ s1 s2 _ _ _ =>
    if mvp_cap_sorts_okb kc k.1.2 cmd then d.(decl_sort)
    else Sort.sort_of_product (subst_instance k.1.2 s1) (mvp_cap_sort kc k.1.2 cmd (subst_instance k.1.2 s2))
  | mk_fixed =>
    match mvp_beta_src_b target mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) with
    | Some b => b
    | None => d.(decl_sort)
    end
  end.

Fixpoint mvp_copy_sorts_sh (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_copy_sort_sh C cmd k kc q d) d :: mvp_copy_sorts_sh C cmd k kc (S q) T
  end.

Definition mvp_copy_constructor_sh C cmd k (kc : list nested_binder) (c : constructor_body)
  : ident * nested_constructor_view :=
  let m := #|kc| in
  (c.(cstr_name), nested_parameters_prepend kc
     (mvp_fields (mvp_copy_field_m_sh C cmd k kc m) 0
       (mvp_copy_sorts_sh C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).

Definition mvp_copy_body_sh C cmd k (kc : list nested_binder) (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := kc; nbv_indices := mvp_copy_indices k b;
     nbv_sort := mvp_cap_sort kc k.1.2 cmd (subst_instance k.1.2 b.(ind_sort));
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (mvp_copy_constructor_sh C cmd k kc) b.(ind_ctors) |}.

(** The captures are looked up only for a container that has a body (the
    original reads them in [mvp_copy_body], once per body and more). *)
Definition mvp_copies_of_sh (k : mvp_key) : list nested_body_view :=
  match mvp_container Σ k with
  | Some cmd =>
    match cmd.(ind_bodies) with
    | [] => []
    | _ :: _ => let kc := mvp_caps_of tbl k in map (mvp_copy_body_sh k.1.1 cmd k kc) cmd.(ind_bodies)
    end
  | None => []
  end.

Definition mvp_copies_sh : list nested_body_view := concat (map mvp_copies_of_sh keys).

(** The capture consistency check [mvp_caps_okb], reading the table. *)
Fixpoint mvp_fields_caps_okb_sh (Tc : context) (g q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match mvp_occurrence_k ik g q d.(decl_type) with
    | Some (_, k) =>
      mvp_caps_eqb (mvp_cap_binders kn target Tc q (mvp_occ_captures Σ q d.(decl_type))) (mvp_caps_of tbl k)
    | None => true
    end && mvp_fields_caps_okb_sh Tc g (S q) T
  end.

Definition mvp_ctor_caps_okb_sh (c : constructor_body) : bool :=
  let Tc := List.rev c.(cstr_args) in mvp_fields_caps_okb_sh Tc (mvp_first_occ Σ kn Tc) 0 Tc.

Definition mvp_caps_okb_sh : bool :=
  forallb (fun b => forallb mvp_ctor_caps_okb_sh b.(ind_ctors)) md.(ind_bodies).

(** ** The equations *)

Context (hik : ik = mvp_inner_keys Σ kn target md) (hkeys : keys = mvp_keys Σ kn target md).
Context (htbl : mvp_ctab_ok tbl).

Lemma mvp_view_cc_sh_eq v : mvp_view_cc_sh v = mvp_view_cc Σ kn target md v.
Proof.
  induction v as [t|i args|ind u ps cs idx cp|na sA sB A body IH]; cbn [mvp_view_cc_sh mvp_view_cc].
  - reflexivity.
  - rewrite hkeys. reflexivity.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma mvp_view_c_sh_eq v : mvp_view_c_sh v = mvp_view_c Σ kn target md v.
Proof.
  rewrite /mvp_view_c_sh /mvp_view_c -hik. destruct ik; [reflexivity|]. exact (mvp_view_cc_sh_eq v).
Qed.

Lemma mvp_original_field_sh_eq g q t : mvp_original_field_sh g q t = mvp_original_field Σ kn target md g q t.
Proof. rewrite /mvp_original_field_sh /mvp_original_field /mvp_base hkeys hik mvp_occurrence_k_eq. reflexivity. Qed.

Lemma mvp_orig_sort_sh_eq g q d : mvp_orig_sort_sh g q d = mvp_orig_sort Σ kn target md g q d.
Proof.
  rewrite /mvp_orig_sort_sh /mvp_orig_sort /mvp_key_sort hik mvp_occurrence_k_eq.
  destruct (mvp_occurrence Σ kn target md g q (decl_type d)) as [[ind k]|]; [|reflexivity].
  destruct (mvp_container Σ k) as [cmd|]; [|reflexivity].
  rewrite (mvp_caps_of_eq tbl k htbl). reflexivity.
Qed.

Lemma mvp_orig_sorts_sh_eq g q T : mvp_orig_sorts_sh g q T = mvp_orig_sorts Σ kn target md g q T.
Proof.
  induction T as [|d T IH] in q |- *; cbn [mvp_orig_sorts_sh mvp_orig_sorts]; [reflexivity|].
  rewrite mvp_orig_sort_sh_eq IH. reflexivity.
Qed.

Lemma mvp_original_constructor_sh_eq c : mvp_original_constructor_sh c = mvp_original_constructor Σ kn target md c.
Proof.
  rewrite /mvp_original_constructor_sh /mvp_original_constructor mvp_orig_sorts_sh_eq. f_equal.
  apply mvp_fields_ext => q t. exact (mvp_original_field_sh_eq _ q t).
Qed.

Lemma mvp_original_body_sh_eq b : mvp_original_body_sh b = mvp_original_body Σ kn target md b.
Proof.
  rewrite /mvp_original_body_sh /mvp_original_body. f_equal.
  apply map_ext => c. exact (mvp_original_constructor_sh_eq c).
Qed.

Lemma mvp_originals_sh_eq : mvp_originals_sh = mvp_originals Σ kn target md.
Proof. rewrite /mvp_originals_sh /mvp_originals. apply map_ext => b. exact (mvp_original_body_sh_eq b). Qed.

Lemma mvp_copy_field_m_sh_eq C cmd k m q tc :
  mvp_copy_field_m_sh C cmd k (mvp_key_caps Σ kn target md k) m q tc = mvp_copy_field_m Σ kn target md C cmd k m q tc.
Proof.
  rewrite /mvp_copy_field_m_sh /mvp_copy_field_m /mvp_base /mvp_key_sort hkeys.
  destruct (mvp_classify C _ _ _ q tc); [reflexivity|reflexivity|].
  exact (mvp_view_c_sh_eq _).
Qed.

Lemma mvp_copy_sort_sh_eq C cmd k q d :
  mvp_copy_sort_sh C cmd k (mvp_key_caps Σ kn target md k) q d = mvp_copy_sort Σ kn target md C cmd k q d.
Proof. reflexivity. Qed.

Lemma mvp_copy_sorts_sh_eq C cmd k q T :
  mvp_copy_sorts_sh C cmd k (mvp_key_caps Σ kn target md k) q T = mvp_copy_sorts Σ kn target md C cmd k q T.
Proof.
  induction T as [|d T IH] in q |- *; cbn [mvp_copy_sorts_sh mvp_copy_sorts]; [reflexivity|].
  rewrite mvp_copy_sort_sh_eq IH. reflexivity.
Qed.

Lemma mvp_copy_constructor_sh_eq C cmd k c :
  mvp_copy_constructor_sh C cmd k (mvp_key_caps Σ kn target md k) c = mvp_copy_constructor Σ kn target md C cmd k c.
Proof.
  rewrite /mvp_copy_constructor_sh /mvp_copy_constructor mvp_copy_sorts_sh_eq. cbv zeta. f_equal. f_equal.
  apply mvp_fields_ext => q t. exact (mvp_copy_field_m_sh_eq C cmd k _ q t).
Qed.

Lemma mvp_copy_body_sh_eq C cmd k b :
  mvp_copy_body_sh C cmd k (mvp_key_caps Σ kn target md k) b = mvp_copy_body Σ kn target md C cmd k b.
Proof.
  rewrite /mvp_copy_body_sh /mvp_copy_body /mvp_key_sort. f_equal.
  apply map_ext => c. exact (mvp_copy_constructor_sh_eq C cmd k c).
Qed.

Lemma mvp_copies_of_sh_eq k : mvp_copies_of_sh k = mvp_copies_of Σ kn target md k.
Proof.
  rewrite /mvp_copies_of_sh /mvp_copies_of. destruct (mvp_container Σ k) as [cmd|]; [|reflexivity].
  destruct (ind_bodies cmd) as [|b bs] eqn:eb; [reflexivity|]. cbv zeta.
  rewrite (mvp_caps_of_eq tbl k htbl). apply map_ext => b'. exact (mvp_copy_body_sh_eq _ cmd k b').
Qed.

Lemma mvp_copies_sh_eq : mvp_copies_sh = mvp_copies Σ kn target md.
Proof.
  rewrite /mvp_copies_sh /mvp_copies -hkeys. f_equal. apply map_ext => k. exact (mvp_copies_of_sh_eq k).
Qed.

Lemma mvp_fields_caps_okb_sh_eq Tc g q T :
  mvp_fields_caps_okb_sh Tc g q T = mvp_fields_caps_okb Σ kn target md Tc g q T.
Proof.
  induction T as [|d T IH] in q |- *; cbn [mvp_fields_caps_okb_sh mvp_fields_caps_okb]; [reflexivity|].
  rewrite IH hik mvp_occurrence_k_eq. destruct (mvp_occurrence Σ kn target md g q (decl_type d)) as [[ind k]|]; [|reflexivity].
  rewrite (mvp_caps_of_eq tbl k htbl). reflexivity.
Qed.

Lemma mvp_caps_okb_sh_eq : mvp_caps_okb_sh = mvp_caps_okb Σ kn target md.
Proof.
  rewrite /mvp_caps_okb_sh /mvp_caps_okb. apply forallb_ext => b. apply forallb_ext => c.
  exact (mvp_fields_caps_okb_sh_eq _ _ 0 _).
Qed.

End Pieces.

(** ** The pieces, computed once *)

Record mvp_shared : Type := {
  msh_ik : list mvp_key ;
  msh_keys : list mvp_key ;
  msh_tbl : mvp_ctab ;
  msh_origs : list nested_body_view ;
  msh_cps : list nested_body_view ;
  msh_mt : mutual_inductive_body }.

Definition mvp_share : mvp_shared :=
  let ik := mvp_inner_keys Σ kn target md in
  let keys := mvp_keys_k ik in
  let tbl := mvp_caps_tbl_k ik keys in
  let origs := mvp_originals_sh ik keys tbl in
  let cps := mvp_copies_sh ik keys tbl in
  {| msh_ik := ik ; msh_keys := keys ; msh_tbl := tbl ; msh_origs := origs ; msh_cps := cps ;
     msh_mt := nested_declaration_block target md.(ind_universes) (mvp_params md) origs cps |}.

Lemma mvp_share_ik : msh_ik mvp_share = mvp_inner_keys Σ kn target md.
Proof. reflexivity. Qed.

Lemma mvp_share_keys : msh_keys mvp_share = mvp_keys Σ kn target md.
Proof. exact mvp_keys_k_eq. Qed.

Lemma mvp_share_tbl : mvp_ctab_ok (msh_tbl mvp_share).
Proof.
  exact (eq_ind_r mvp_ctab_ok (mvp_caps_tbl_ok (msh_keys mvp_share)) (mvp_caps_tbl_k_eq (msh_keys mvp_share))).
Qed.

Lemma mvp_share_caps k : mvp_caps_of (msh_tbl mvp_share) k = mvp_key_caps Σ kn target md k.
Proof. exact (mvp_caps_of_eq _ k mvp_share_tbl). Qed.

Lemma mvp_share_origs : msh_origs mvp_share = mvp_originals Σ kn target md.
Proof. exact (mvp_originals_sh_eq _ _ _ eq_refl mvp_share_keys mvp_share_tbl). Qed.

Lemma mvp_share_cps : msh_cps mvp_share = mvp_copies Σ kn target md.
Proof. exact (mvp_copies_sh_eq _ _ _ eq_refl mvp_share_keys mvp_share_tbl). Qed.

Lemma mvp_share_mt : msh_mt mvp_share = mvp_compile Σ kn target md.
Proof.
  rewrite /mvp_compile -mvp_share_origs -mvp_share_cps. reflexivity.
Qed.

Lemma mvp_share_caps_okb : mvp_caps_okb_sh (msh_ik mvp_share) (msh_tbl mvp_share) = mvp_caps_okb Σ kn target md.
Proof. exact (mvp_caps_okb_sh_eq _ _ eq_refl mvp_share_tbl). Qed.

End Share.
