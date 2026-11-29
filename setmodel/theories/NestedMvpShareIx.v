(** * Run 133 (G2d, computational layer): the shared compile and the born
    table seed read with the indexed inner twins.

    Twins of [NestedMvpShare.v] (section [Keyed] and the original pieces)
    and of [mvp_btab_init] / [mvp_btab_bixk_n3] / [mvp_bshare_bixk_n3] in
    which the top-level occurrence test is [mvp_iocc_ix], the key arguments
    are compiled by the keyed twin of [mvp_arg_c_ix] and the inner keys are
    [mvp_inner_keys_ix].  An inner occurrence of a container with target-free
    indices ([mvp_inner_occ_ixn]) is read at lambda depth 0; its compiled
    reference carries the compiled indices.

    Additive and untrusted at this stage: nothing here is read by the gate
    or by an existing theorem.  With [mvp_gsw] off the twins of the
    compiler pieces are equal to the old ones ([NestedMvpCompileIx.v]). *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst PCUICClosed PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpNorm NestedMvpCompile NestedMvpShare NestedMvpBorn NestedMvpBornNu.
From MetaRocq.SetModel Require Import NestedMvpBornChecks NestedMvpInfer NestedMvpBornBeta2 NestedMvpIContainerIx NestedMvpCompileIx.
From Stdlib Require Import ssreflect ssrbool.


Section ShareIx.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Local Notation AO := (mvp_arg_old kn target).
Local Notation LCS := (mvp_lcs Σ kn target md mvp_gsw mvp_lc).
Local Notation CAP := (mvp_occ_captures Σ).
Local Notation IXN := (mvp_inner_occ_ixn Σ kn).

(** The keyed twin of [mvp_arg_c_ix]. *)
Definition mvp_arg_k_ix (K : list mvp_key) (g q : nat) (cs : list nat) (a : term) : term :=
  match mvp_inner_view_ix Σ kn q a with
  | Some (n, t) =>
    match mvp_occ_k_ix Σ kn target md K g (n + q) t with
    | Some (ind', k') =>
      LCS (n + q) t (mvp_rewrap n (AO cs q a)
        (tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in Σ K k' + inductive_ind ind')))
          (mvp_instance md) (mvp_params_at (mvp_npars md) (n + #|cs|) ++ mvp_ref_idx n cs (CAP (n + q) t) ++
             (if IXN t then mvp_ix_idx Σ kn target cs (n + q) t else []))))
    | None => AO cs q a
    end
  | None => AO cs q a
  end.

Lemma mvp_arg_k_ix_eq g q cs a :
  mvp_arg_k_ix (mvp_inner_keys_ix Σ kn target md) g q cs a = mvp_arg_c_ix Σ kn target md g q cs a.
Proof. reflexivity. Qed.

Section KeyedIx.
Context (K : list mvp_key).

Definition mvp_occurrence_k_ix (g q : nat) (t : term) : option (inductive * mvp_key) :=
  if mvp_iocc_ix Σ kn t && (g <=? q) then
    match t with
    | tInd ind u args =>
      Some (ind, (ind.(inductive_mind), u,
        map (fun a => mvp_arg_k_ix K g q (CAP q (tInd ind u args)) a)
          (firstn (mvp_ind_npars Σ ind args) args)))
    | _ => None
    end
  else None.

Fixpoint mvp_field_keys_k_ix (g q : nat) (T : context) : list mvp_key :=
  match T with
  | [] => []
  | d :: T =>
    match mvp_occurrence_k_ix g q d.(decl_type) with
    | Some (_, k) => k :: mvp_field_keys_k_ix g (S q) T
    | None => mvp_field_keys_k_ix g (S q) T
    end
  end.

Definition mvp_first_occ_ix (T : context) : nat := mvp_first_occ_ix_from Σ kn 0 T.

Definition mvp_ctor_keys_k_ix (T : context) : list mvp_key := mvp_field_keys_k_ix (mvp_first_occ_ix T) 0 T.

Definition mvp_keys_k_ix : list mvp_key :=
  mvp_dedup (K ++ concat (map (fun b => concat (map (fun c => mvp_ctor_keys_k_ix (List.rev c.(cstr_args)))
    b.(ind_ctors))) md.(ind_bodies))).

Fixpoint mvp_fields_caps_k_ix (Tc : context) (g q : nat) (T : context) (k : mvp_key) : option (list nested_binder) :=
  match T with
  | [] => None
  | d :: T =>
    match mvp_occurrence_k_ix g q d.(decl_type) with
    | Some (_, k') =>
      if k == k' then Some (mvp_cap_binders kn target Tc q (CAP q d.(decl_type)))
      else mvp_fields_caps_k_ix Tc g (S q) T k
    | None => mvp_fields_caps_k_ix Tc g (S q) T k
    end
  end.

Definition mvp_ctor_caps_k_ix (c : constructor_body) (k : mvp_key) : option (list nested_binder) :=
  let Tc := List.rev c.(cstr_args) in mvp_fields_caps_k_ix Tc (mvp_first_occ_ix Tc) 0 Tc k.

Fixpoint mvp_inner_caps_k_ix (Tc : context) (g q : nat) (t : term) (k : mvp_key) {struct t} : option (list nested_binder) :=
  match t with
  | tInd ind u args =>
    if mvp_iocc_ix Σ kn (tInd ind u args) && (g <=? q) then
      mvp_first_some (firstn (mvp_ind_npars Σ ind args) (map (fun a =>
        if mvp_inner_occ_h Σ kn a || IXN a then
          match mvp_occurrence_k_ix g q a with
          | Some (_, k') => if k == k' then Some (mvp_cap_binders kn target Tc q (CAP q a))
                           else mvp_inner_caps_k_ix Tc g q a k
          | None => mvp_inner_caps_k_ix Tc g q a k
          end
        else match a with
          | tLambda na sA _ A _ b =>
            if mvp_lam_inner_occ_h Σ kn a && mvp_lam_capb Σ (S q) b then
              match mvp_occurrence_k_ix g (S q) b with
              | Some (_, k') =>
                if k == k' then Some (mvp_cap_binders_lam kn target na sA A Tc (S q) (CAP (S q) b)) else None
              | None => None
              end
            else if mvp_gsw then
              if mvp_lam_up_inner_u Σ kn a && mvp_lam_capb Σ (S q) (mvp_strip_up b) then
                match mvp_occurrence_k_ix g (S q) (mvp_strip_up b) with
                | Some (_, k') =>
                  if k == k' then
                    Some (mvp_cap_binders_lam kn target na sA A Tc (S q) (CAP (S q) (mvp_strip_up b)))
                  else None
                | None => None
                end
              else None
            else None
          | tUp _ _ _ =>
            if mvp_lsw then
              if mvp_inner_occ_h Σ kn (mvp_strip_up a) || IXN (mvp_strip_up a) then
                match mvp_occurrence_k_ix g q (mvp_strip_up a) with
                | Some (_, k') => if k == k' then Some (mvp_cap_binders kn target Tc q (CAP q (mvp_strip_up a)))
                                 else if mvp_li then mvp_inner_caps_k_ix Tc g q (mvp_strip_up a) k else None
                | None => if mvp_li then mvp_inner_caps_k_ix Tc g q (mvp_strip_up a) k else None
                end
              else None
            else None
          | _ => None
          end) args))
    else None
  | _ => None
  end.

Fixpoint mvp_fields_inner_caps_k_ix (Tc : context) (g q : nat) (T : context) (k : mvp_key) : option (list nested_binder) :=
  match T with
  | [] => None
  | d :: T =>
    match mvp_inner_caps_k_ix Tc g q d.(decl_type) k with
    | Some caps => Some caps
    | None => mvp_fields_inner_caps_k_ix Tc g (S q) T k
    end
  end.

Definition mvp_ctor_inner_caps_k_ix (c : constructor_body) (k : mvp_key) : option (list nested_binder) :=
  let Tc := List.rev c.(cstr_args) in mvp_fields_inner_caps_k_ix Tc (mvp_first_occ_ix Tc) 0 Tc k.

Definition mvp_key_caps_k_ix (k : mvp_key) : list nested_binder :=
  match mvp_first_some (concat (map (fun b => map (fun c => mvp_ctor_caps_k_ix c k) b.(ind_ctors)) md.(ind_bodies))) with
  | Some caps => caps
  | None =>
    match mvp_first_some (concat (map (fun b => map (fun c => mvp_ctor_inner_caps_k_ix c k) b.(ind_ctors)) md.(ind_bodies))) with
    | Some caps => caps
    | None => []
    end
  end.

Fixpoint mvp_caps_tbl_k_ix (keys : list mvp_key) : mvp_ctab :=
  match keys with
  | [] => []
  | k :: keys =>
    match mvp_container Σ k with
    | Some _ => (k, mvp_key_caps_k_ix k) :: mvp_caps_tbl_k_ix keys
    | None => mvp_caps_tbl_k_ix keys
    end
  end.

End KeyedIx.

(** ** The originals *)
Section PiecesIx.
Context (ik keys : list mvp_key) (tbl : mvp_ctab).

Definition mvp_original_field_sh_ix (g q : nat) (t : term) : nested_field_view :=
  match mvp_occurrence_k_ix ik g q t with
  | Some (ind, k) =>
    nfv_container ind (k.1.2) k.2 (mvp_params_at (mvp_npars md) q)
      (map tRel (List.rev (CAP q t)) ++ mvp_occ_indices Σ kn target t)
      (mvp_base_in Σ keys k + ind.(inductive_ind))
  | None => mvp_view_of_term target (mvp_instance md) (nested_map_names (mvp_rename kn target) t)
  end.

Definition mvp_orig_sort_sh_ix (g q : nat) (d : context_decl) : sort :=
  match mvp_occurrence_k_ix ik g q d.(decl_type) with
  | Some (_, k) =>
    match mvp_container Σ k with
    | Some cmd => mvp_cap_sort (mvp_caps_of Σ kn target md tbl k) k.1.2 cmd d.(decl_sort)
    | None => d.(decl_sort)
    end
  | None => d.(decl_sort)
  end.

Fixpoint mvp_orig_sorts_sh_ix (g q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_orig_sort_sh_ix g q d) d :: mvp_orig_sorts_sh_ix g (S q) T
  end.

Definition mvp_original_constructor_sh_ix (c : constructor_body) : ident * nested_constructor_view :=
  (c.(cstr_name), mvp_fields (mvp_original_field_sh_ix (mvp_first_occ_ix (List.rev c.(cstr_args)))) 0
     (mvp_orig_sorts_sh_ix (mvp_first_occ_ix (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args)))
     (fun q => mvp_params_at (mvp_npars md) q ++ map (nested_map_names (mvp_rename kn target)) c.(cstr_indices))).

Definition mvp_original_body_sh_ix (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := []; nbv_indices := mvp_original_indices kn target b; nbv_sort := b.(ind_sort);
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map mvp_original_constructor_sh_ix b.(ind_ctors) |}.

Definition mvp_originals_sh_ix : list nested_body_view := map mvp_original_body_sh_ix md.(ind_bodies).

End PiecesIx.

Definition mvp_share_ix : mvp_shared :=
  let ik := mvp_inner_keys_ix Σ kn target md in
  let keys := mvp_keys_k_ix ik in
  let tbl := mvp_caps_tbl_k_ix ik keys in
  let origs := mvp_originals_sh_ix ik keys tbl in
  let cps := mvp_copies_sh Σ kn target md ik keys tbl in
  {| msh_ik := ik ; msh_keys := keys ; msh_tbl := tbl ; msh_origs := origs ; msh_cps := cps ;
     msh_mt := nested_declaration_block target md.(ind_universes) (mvp_params md) origs cps |}.

(** The born table seed. *)
Definition mvp_btab0_ix (ik keys : list mvp_key) : mvp_btab :=
  map (fun k => (k, mvp_key_caps_k_ix ik k)) keys.

Definition mvp_btab_init_ix : mvp_btab :=
  let ik := mvp_inner_keys_ix Σ kn target md in mvp_btab0_ix ik (mvp_keys_k_ix ik).

End ShareIx.

Section BornIx.
Context {hxf : mvp_hxf}.
Context (sb : bool).
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}.

Definition mvp_btab_bixk_n3_ix : mvp_btab :=
  let T0 := mvp_btab_init_ix Σ kn target md in
  let r := mvp_bixk_pass_n3 sb Σ target md Σ T0 (mvp_bkeys T0) in
  mvp_bixk_iter_n3 sb Σ target md Σ r.1 r.2.

End BornIx.

Definition mvp_bshare_bixk_n3_ix {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} (sb : bool) (Σ : global_declarations)
  (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  let sh := mvp_share_ix Σ kn target md in
  let T := mvp_btab_bixk_n3_ix sb Σ kn target md in
  let cps := mvp_copies_T_bixk_n2 sb Σ target md sh.(msh_ik) sh.(msh_keys) T in
  {| bsh_sh := sh ; bsh_T := T ; bsh_cps := cps ;
     bsh_mt := nested_declaration_block target md.(ind_universes) (mvp_params md) sh.(msh_origs) cps |}.

(** ** With [mvp_gsw] off the twins are the old pieces *)
Section ShareIxOff.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (hg : mvp_gsw = false).

Lemma mvp_arg_k_ix_off K g q cs a : mvp_arg_k_ix Σ kn target md K g q cs a = mvp_arg_k Σ kn target md K g q cs a.
Proof.
  rewrite /mvp_arg_k_ix /mvp_arg_k. erewrite mvp_inner_view_ix_off by exact hg.
  destruct (mvp_inner_view Σ kn q a) as [[n t]|]; [|reflexivity].
  erewrite mvp_occ_k_ix_off by exact hg. rewrite (mvp_inner_occ_ixn_off _ _ t hg) app_nil_r. reflexivity.
Qed.

Lemma mvp_occurrence_k_ix_off K g q t : mvp_occurrence_k_ix Σ kn target md K g q t = mvp_occurrence_k Σ kn target md K g q t.
Proof.
  rewrite /mvp_occurrence_k_ix /mvp_occurrence_k (mvp_iocc_ix_off _ _ _ hg).
  destruct (_ && _); [|reflexivity]. destruct t; try reflexivity.
  do 3 f_equal. apply map_ext => a. apply mvp_arg_k_ix_off.
Qed.

Lemma mvp_first_occ_ix_off T : mvp_first_occ_ix Σ kn T = mvp_first_occ Σ kn T.
Proof. rewrite /mvp_first_occ_ix. erewrite mvp_first_occ_ix_from_off by exact hg. reflexivity. Qed.

Lemma mvp_field_keys_k_ix_off K g T : forall q, mvp_field_keys_k_ix Σ kn target md K g q T = mvp_field_keys_k Σ kn target md K g q T.
Proof. induction T as [|d T IHT]; intros q; [reflexivity|]. cbn. by rewrite mvp_occurrence_k_ix_off IHT. Qed.

Lemma mvp_keys_k_ix_off K : mvp_keys_k_ix Σ kn target md K = mvp_keys_k Σ kn target md K.
Proof.
  rewrite /mvp_keys_k_ix /mvp_keys_k. do 3 f_equal. apply map_ext => b. f_equal. apply map_ext => c.
  by rewrite /mvp_ctor_keys_k_ix /mvp_ctor_keys_k mvp_first_occ_ix_off mvp_field_keys_k_ix_off.
Qed.

Lemma mvp_fields_caps_k_ix_off K Tc g k T : forall q,
  mvp_fields_caps_k_ix Σ kn target md K Tc g q T k = mvp_fields_caps_k Σ kn target md K Tc g q T k.
Proof. induction T as [|d T IHT]; intros q; [reflexivity|]. cbn. by rewrite mvp_occurrence_k_ix_off !IHT. Qed.

Lemma mvp_inner_caps_k_ix_off K Tc g k t : forall q,
  mvp_inner_caps_k_ix Σ kn target md K Tc g q t k = mvp_inner_caps_k Σ kn target md K Tc g q t k.
Proof.
  induction t as [t IH] using mvp_occ_ind_u. intros q.
  destruct t as [| | | | | | | | | | ind u args| | | | | | | |]; try reflexivity.
  cbn [mvp_inner_caps_k_ix mvp_inner_caps_k]. rewrite (mvp_iocc_ix_off _ _ _ hg). destruct (_ && _); [|reflexivity].
  f_equal. f_equal. apply map_ext_in => a ha.
  destruct (IH _ _ _ eq_refl a ha) as [Pa [Pb [Pu Pg]]].
  rewrite (mvp_inner_occ_ixn_off _ _ a hg) (mvp_inner_occ_ixn_off _ _ (mvp_strip_up a) hg) !orbF.
  destruct (mvp_inner_occ_h Σ kn a).
  - by rewrite mvp_occurrence_k_ix_off !Pa.
  - destruct a; try reflexivity; rewrite ?mvp_occurrence_k_ix_off ?Pu ?hg //.
Qed.

Lemma mvp_fields_inner_caps_k_ix_off K Tc g k T : forall q,
  mvp_fields_inner_caps_k_ix Σ kn target md K Tc g q T k = mvp_fields_inner_caps_k Σ kn target md K Tc g q T k.
Proof. induction T as [|d T IHT]; intros q; [reflexivity|]. cbn. by rewrite mvp_inner_caps_k_ix_off IHT. Qed.

Lemma mvp_key_caps_k_ix_off K k : mvp_key_caps_k_ix Σ kn target md K k = mvp_key_caps_k Σ kn target md K k.
Proof.
  rewrite /mvp_key_caps_k_ix /mvp_key_caps_k.
  have e1 : forall c, mvp_ctor_caps_k_ix Σ kn target md K c k = mvp_ctor_caps_k Σ kn target md K c k.
  { intros c. by rewrite /mvp_ctor_caps_k_ix /mvp_ctor_caps_k mvp_first_occ_ix_off mvp_fields_caps_k_ix_off. }
  have e2 : forall c, mvp_ctor_inner_caps_k_ix Σ kn target md K c k = mvp_ctor_inner_caps_k Σ kn target md K c k.
  { intros c. by rewrite /mvp_ctor_inner_caps_k_ix /mvp_ctor_inner_caps_k mvp_first_occ_ix_off mvp_fields_inner_caps_k_ix_off. }
  rewrite (map_ext (fun b => map (fun c => mvp_ctor_caps_k_ix Σ kn target md K c k) (ind_ctors b))
                   (fun b => map (fun c => mvp_ctor_caps_k Σ kn target md K c k) (ind_ctors b))); [intros b; apply map_ext => c; apply e1|].
  rewrite (map_ext (fun b => map (fun c => mvp_ctor_inner_caps_k_ix Σ kn target md K c k) (ind_ctors b))
                   (fun b => map (fun c => mvp_ctor_inner_caps_k Σ kn target md K c k) (ind_ctors b))); [intros b; apply map_ext => c; apply e2|].
  reflexivity.
Qed.

Lemma mvp_caps_tbl_k_ix_off K keys : mvp_caps_tbl_k_ix Σ kn target md K keys = mvp_caps_tbl_k Σ kn target md K keys.
Proof.
  induction keys as [|k keys IHk]; [reflexivity|]. cbn.
  destruct (mvp_container Σ k); by rewrite ?mvp_key_caps_k_ix_off IHk.
Qed.

Lemma mvp_originals_sh_ix_off ik keys tbl :
  mvp_originals_sh_ix Σ kn target md ik keys tbl = mvp_originals_sh Σ kn target md ik keys tbl.
Proof.
  rewrite /mvp_originals_sh_ix /mvp_originals_sh. apply map_ext => b.
  rewrite /mvp_original_body_sh_ix /mvp_original_body_sh. f_equal. apply map_ext => c.
  rewrite /mvp_original_constructor_sh_ix /mvp_original_constructor_sh mvp_first_occ_ix_off.
  f_equal. have ef : forall g q t, mvp_original_field_sh_ix Σ kn target md ik keys g q t = mvp_original_field_sh Σ kn target md ik keys g q t.
  { intros g q t. by rewrite /mvp_original_field_sh_ix /mvp_original_field_sh mvp_occurrence_k_ix_off. }
  have es : forall g T q, mvp_orig_sorts_sh_ix Σ kn target md ik tbl g q T = mvp_orig_sorts_sh Σ kn target md ik tbl g q T.
  { intros g T. induction T as [|d T IHT]; intros q; [reflexivity|]. cbn. rewrite IHT.
    by rewrite /mvp_orig_sort_sh_ix /mvp_orig_sort_sh mvp_occurrence_k_ix_off. }
  rewrite es. apply mvp_fields_ext => q t. apply ef.
Qed.

Lemma mvp_share_ix_off : mvp_share_ix Σ kn target md = mvp_share Σ kn target md.
Proof.
  rewrite /mvp_share_ix /mvp_share. erewrite mvp_inner_keys_ix_off by exact hg. rewrite mvp_keys_k_ix_off mvp_caps_tbl_k_ix_off mvp_originals_sh_ix_off.
  reflexivity.
Qed.

Lemma mvp_btab_init_ix_off : mvp_btab_init_ix Σ kn target md = mvp_btab_init Σ kn target md.
Proof.
  rewrite /mvp_btab_init_ix /mvp_btab_init /mvp_btab0_ix /mvp_btab0. erewrite mvp_inner_keys_ix_off by exact hg. rewrite mvp_keys_k_ix_off.
  apply map_ext => k. by rewrite mvp_key_caps_k_ix_off.
Qed.

End ShareIxOff.

Lemma mvp_bshare_bixk_n3_ix_off {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} sb Σ kn target md :
  mvp_gsw = false -> mvp_bshare_bixk_n3_ix sb Σ kn target md = mvp_bshare_bixk_n3 sb Σ kn target md.
Proof.
  intros hg. rewrite /mvp_bshare_bixk_n3_ix /mvp_bshare_bixk_n3 /mvp_btab_bixk_n3_ix /mvp_btab_bixk_n3.
  by rewrite (mvp_share_ix_off _ _ _ _ hg) (mvp_btab_init_ix_off _ _ _ _ hg).
Qed.
