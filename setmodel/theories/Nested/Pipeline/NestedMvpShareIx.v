(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICReflect.
Require MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpShare.
Require MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.NestedMvpInfer.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu.
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOrigCv.
Require MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpCapT.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpCompileIx.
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

Local Abbreviation AO := (mvp_arg_old kn target).
Local Abbreviation LCS := (mvp_lcs Σ kn target md mvp_gsw mvp_lc).
Local Abbreviation CAP := (mvp_occ_captures Σ).
Local Abbreviation IXN := (mvp_inner_occ_ixn Σ kn).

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
  rw /mvp_arg_k_ix /mvp_arg_k. erewrite mvp_inner_view_ix_off by exact hg.
  destruct (mvp_inner_view Σ kn q a) as [[n t]|]; [|reflexivity].
  erewrite mvp_occ_k_ix_off by exact hg. rw (mvp_inner_occ_ixn_off _ _ t hg) app_nil_r. reflexivity.
Qed.

Lemma mvp_occurrence_k_ix_off K g q t : mvp_occurrence_k_ix Σ kn target md K g q t = mvp_occurrence_k Σ kn target md K g q t.
Proof.
  rw /mvp_occurrence_k_ix /mvp_occurrence_k (mvp_iocc_ix_off _ _ _ hg).
  destruct (_ && _); [|reflexivity]. destruct t; try reflexivity.
  do 3 f_equal. apply map_ext => a. apply mvp_arg_k_ix_off.
Qed.

Lemma mvp_first_occ_ix_off T : mvp_first_occ_ix Σ kn T = mvp_first_occ Σ kn T.
Proof. rw /mvp_first_occ_ix. erewrite mvp_first_occ_ix_from_off by exact hg. reflexivity. Qed.

Lemma mvp_field_keys_k_ix_off K g T : forall q, mvp_field_keys_k_ix Σ kn target md K g q T = mvp_field_keys_k Σ kn target md K g q T.
Proof. induction T as [|d T IHT]; intros q; [reflexivity|]. cbn. by rw mvp_occurrence_k_ix_off IHT. Qed.

Lemma mvp_keys_k_ix_off K : mvp_keys_k_ix Σ kn target md K = mvp_keys_k Σ kn target md K.
Proof.
  rw /mvp_keys_k_ix /mvp_keys_k. do 3 f_equal. apply map_ext => b. f_equal. apply map_ext => c.
  by rw /mvp_ctor_keys_k_ix /mvp_ctor_keys_k mvp_first_occ_ix_off mvp_field_keys_k_ix_off.
Qed.

Lemma mvp_fields_caps_k_ix_off K Tc g k T : forall q,
  mvp_fields_caps_k_ix Σ kn target md K Tc g q T k = mvp_fields_caps_k Σ kn target md K Tc g q T k.
Proof. induction T as [|d T IHT]; intros q; [reflexivity|]. cbn. by rw mvp_occurrence_k_ix_off !IHT. Qed.

Lemma mvp_inner_caps_k_ix_off K Tc g k t : forall q,
  mvp_inner_caps_k_ix Σ kn target md K Tc g q t k = mvp_inner_caps_k Σ kn target md K Tc g q t k.
Proof.
  induction t as [t IH] using mvp_occ_ind_u. intros q.
  destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try reflexivity.
  cbn [mvp_inner_caps_k_ix mvp_inner_caps_k]. rw (mvp_iocc_ix_off _ _ _ hg). destruct (_ && _); [|reflexivity].
  f_equal. f_equal. apply map_ext_in => a ha.
  destruct (IH _ _ _ eq_refl a ha) as [Pa [Pb [Pu Pg]]].
  rw (mvp_inner_occ_ixn_off _ _ a hg) (mvp_inner_occ_ixn_off _ _ (mvp_strip_up a) hg) !orbF.
  destruct (mvp_inner_occ_h Σ kn a).
  - by rw mvp_occurrence_k_ix_off !Pa.
  - destruct a; try reflexivity; rw ?mvp_occurrence_k_ix_off ?Pu ?hg //.
Qed.

Lemma mvp_fields_inner_caps_k_ix_off K Tc g k T : forall q,
  mvp_fields_inner_caps_k_ix Σ kn target md K Tc g q T k = mvp_fields_inner_caps_k Σ kn target md K Tc g q T k.
Proof. induction T as [|d T IHT]; intros q; [reflexivity|]. cbn. by rw mvp_inner_caps_k_ix_off IHT. Qed.

Lemma mvp_key_caps_k_ix_off K k : mvp_key_caps_k_ix Σ kn target md K k = mvp_key_caps_k Σ kn target md K k.
Proof.
  rw /mvp_key_caps_k_ix /mvp_key_caps_k.
  have e1 : forall c, mvp_ctor_caps_k_ix Σ kn target md K c k = mvp_ctor_caps_k Σ kn target md K c k.
  { intros c. by rw /mvp_ctor_caps_k_ix /mvp_ctor_caps_k mvp_first_occ_ix_off mvp_fields_caps_k_ix_off. }
  have e2 : forall c, mvp_ctor_inner_caps_k_ix Σ kn target md K c k = mvp_ctor_inner_caps_k Σ kn target md K c k.
  { intros c. by rw /mvp_ctor_inner_caps_k_ix /mvp_ctor_inner_caps_k mvp_first_occ_ix_off mvp_fields_inner_caps_k_ix_off. }
  rw (map_ext (fun b => map (fun c => mvp_ctor_caps_k_ix Σ kn target md K c k) (ind_ctors b))
                   (fun b => map (fun c => mvp_ctor_caps_k Σ kn target md K c k) (ind_ctors b))); [intros b; apply map_ext => c; apply e1|].
  rw (map_ext (fun b => map (fun c => mvp_ctor_inner_caps_k_ix Σ kn target md K c k) (ind_ctors b))
                   (fun b => map (fun c => mvp_ctor_inner_caps_k Σ kn target md K c k) (ind_ctors b))); [intros b; apply map_ext => c; apply e2|].
  reflexivity.
Qed.

Lemma mvp_caps_tbl_k_ix_off K keys : mvp_caps_tbl_k_ix Σ kn target md K keys = mvp_caps_tbl_k Σ kn target md K keys.
Proof.
  induction keys as [|k keys IHk]; [reflexivity|]. cbn.
  destruct (mvp_container Σ k); by rw ?mvp_key_caps_k_ix_off IHk.
Qed.

Lemma mvp_originals_sh_ix_off ik keys tbl :
  mvp_originals_sh_ix Σ kn target md ik keys tbl = mvp_originals_sh Σ kn target md ik keys tbl.
Proof.
  rw /mvp_originals_sh_ix /mvp_originals_sh. apply map_ext => b.
  rw /mvp_original_body_sh_ix /mvp_original_body_sh. f_equal. apply map_ext => c.
  rw /mvp_original_constructor_sh_ix /mvp_original_constructor_sh mvp_first_occ_ix_off.
  f_equal. have ef : forall g q t, mvp_original_field_sh_ix Σ kn target md ik keys g q t = mvp_original_field_sh Σ kn target md ik keys g q t.
  { intros g q t. by rw /mvp_original_field_sh_ix /mvp_original_field_sh mvp_occurrence_k_ix_off. }
  have es : forall g T q, mvp_orig_sorts_sh_ix Σ kn target md ik tbl g q T = mvp_orig_sorts_sh Σ kn target md ik tbl g q T.
  { intros g T. induction T as [|d T IHT]; intros q; [reflexivity|]. cbn. rw IHT.
    by rw /mvp_orig_sort_sh_ix /mvp_orig_sort_sh mvp_occurrence_k_ix_off. }
  rw es. apply mvp_fields_ext => q t. apply ef.
Qed.

Lemma mvp_share_ix_off : mvp_share_ix Σ kn target md = mvp_share Σ kn target md.
Proof.
  rw /mvp_share_ix /mvp_share. erewrite mvp_inner_keys_ix_off by exact hg. rw mvp_keys_k_ix_off mvp_caps_tbl_k_ix_off mvp_originals_sh_ix_off.
  reflexivity.
Qed.

Lemma mvp_btab_init_ix_off : mvp_btab_init_ix Σ kn target md = mvp_btab_init Σ kn target md.
Proof.
  rw /mvp_btab_init_ix /mvp_btab_init /mvp_btab0_ix /mvp_btab0. erewrite mvp_inner_keys_ix_off by exact hg. rw mvp_keys_k_ix_off.
  apply map_ext => k. by rw mvp_key_caps_k_ix_off.
Qed.

End ShareIxOff.

Lemma mvp_bshare_bixk_n3_ix_off {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} sb Σ kn target md :
  mvp_gsw = false -> mvp_bshare_bixk_n3_ix sb Σ kn target md = mvp_bshare_bixk_n3 sb Σ kn target md.
Proof.
  intros hg. rw /mvp_bshare_bixk_n3_ix /mvp_bshare_bixk_n3 /mvp_btab_bixk_n3_ix /mvp_btab_bixk_n3.
  by rw (mvp_share_ix_off _ _ _ _ hg) (mvp_btab_init_ix_off _ _ _ _ hg).
Qed.

Module NestedMvpBornNuU.
(** * Run 147: the born table keyed on the source (unfolded) arguments

    [mvp_bixn_norm] (NestedMvpBornNu) normalises the arguments of a
    container instance innermost first and keys the instance on the
    NORMALISED arguments: an inner instance already replaced by a folded
    born reference [tInd target r ..] is part of the key.  The born link
    check [BornDen.born_lokt] recomputes the key of a reduced container
    field from its RAW arguments ([born_bky0]), so a key whose source
    argument is an unfolded inner instance (key 6 of convSpec0, see
    design/R146-key6.md and design/R147-key6-alt.md) does not find its
    table entry.

    [mvp_mvp_btabu] is the same table pass ([mvp_btab_bixk_n3_ix]: init
    [mvp_btab_init_ix], then the n3 pass/iteration) with one change: the
    key of an instance is computed from its RAW arguments, while the inner
    instances are still normalised (and added) first.  Nothing else
    changes; the emitted block is not touched (the born certificate only
    reads the table through its decidable checks, so any table passing them
    is sound).  New content only. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICReflect MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Import MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".

Import PCUICEnvironment.

Section BornNuU.
Context {hxf : mvp_hxf}.
Context (sb : bool).
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}.
Fixpoint mvp_bixu_norm (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (t : term) {struct t}
  : mvp_btab * term :=
  match t with
  | tInd ind u args =>
    let fix go (T : mvp_btab) (l : list term) : mvp_btab * list term :=
      match l with
      | [] => (T, [])
      | a :: l => let r := mvp_bixu_norm T d cty a in let r' := go r.1 l in (r'.1, r.2 :: r'.2)
      end in
    let r := go T args in
    match mvp_bixn_key Σ target d cty (tInd ind u args) with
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
Fixpoint mvp_bixu_norms (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (l : list term)
  : mvp_btab * list term :=
  match l with
  | [] => (T, [])
  | a :: l => let r := mvp_bixu_norm T d cty a in let r' := mvp_bixu_norms r.1 d cty l in (r'.1, r.2 :: r'.2)
  end.
Definition mvp_bixu_field (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (t : term)
  : option (mvp_btab * inductive * mvp_key * list term) :=
  if no_ind_occ target t then None else
  match t with
  | tInd ind u args =>
    if ind.(inductive_mind) == target then None else
    let r := mvp_bixu_norms T d cty args in
    match mvp_bixn_key Σ target d cty (tInd ind u args) with
    | Some (ind', k', cs, bs, mvs) =>
      match mvp_bcontainer Σ ind' with
      | Some (c, _) => Some (mvp_badd_key k' bs r.1, ind', k', mvp_bix_idx cs mvs c r.2)
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Definition mvp_bixu_at (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (tc : term)
  : option (mvp_btab * inductive * mvp_key * list term) :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc with
  | mk_fixed => mvp_bixu_field T (#|kc| + q) (mvp_born_capty Σ target k kc C cmd Tc q)
                  (mvp_born_red_b2 Σ target sb k q tc)
  | _ => None
  end.
Fixpoint mvp_bixu_fields (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (F : context) : mvp_btab :=
  match F with
  | [] => T
  | d :: F =>
    let T' := match mvp_bixu_at T C cmd k kc Tc q d.(decl_type) with Some r => r.1.1.1 | None => T end in
    mvp_bixu_fields T' C cmd k kc Tc (S q) F
  end.
Definition mvp_bixu_step (T : mvp_btab) (k : mvp_key) : mvp_btab :=
  match mvp_container Σ k with
  | Some cmd =>
    let kc := mvp_bcaps T k in
    fold_left (fun T b => fold_left (fun T c =>
      let Tc := List.rev c.(cstr_args) in mvp_bixu_fields T k.1.1 cmd k kc Tc 0 Tc)
      b.(ind_ctors) T) cmd.(ind_bodies) T
  | None => T
  end.
Fixpoint mvp_bixu_pass (Σr : global_declarations) (T : mvp_btab) (todo : list mvp_key) : mvp_btab * list mvp_key :=
  match Σr with
  | [] => (T, todo)
  | (c, _) :: Σr' =>
    let T' := fold_left mvp_bixu_step (filter (fun k => k.1.1 == c) todo) T in
    mvp_bixu_pass Σr' T' (filter (fun k => negb (k.1.1 == c)) todo ++ mvp_bkeys (skipn #|T| T'))
  end.
Fixpoint mvp_bixu_iter (Σc : global_declarations) (T : mvp_btab) (todo : list mvp_key) : mvp_btab :=
  match Σc, todo with
  | [], _ => T
  | _, [] => T
  | _ :: Σc', _ =>
    let r := mvp_bixu_pass Σ T todo in
    if #|r.1| =? #|T| then r.1 else mvp_bixu_iter Σc' r.1 r.2
  end.
Definition mvp_btabu : mvp_btab :=
  let T0 := mvp_btab_init_ix Σ kn target md in
  let r := mvp_bixu_pass Σ T0 (mvp_bkeys T0) in
  mvp_bixu_iter Σ r.1 r.2.
End BornNuU.
End NestedMvpBornNuU.

Module NestedMvpIndexed3.
(** * Run 135 (D134-1): the indexed check at the late oracle [mvp_late_cv3]

    [mvp_indexed_capb] reads the late oracle [mvp_late_cve] for the
    instance check of the result indices.  On convSpec0 under A' it refuses
    at the constructors [conv_Fix] and [conv_CoFix] (run 134 T3), where the
    delta arm [mvp_cv_d11] of [mvp_late_cv3] (run 129) is needed.  The twin
    [mvp_indexed_capb3] reads [mvp_late_cv3]; it is implied by the old check
    ([mvp_indexed_capb3_of_capb]) and gives the same facts, the instance
    part at [mvp_late_cv3] ([mvp_indexed_capb3_spec],
    [mvp_indexed_capb3_assumptions]).  Not read by the gate. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOrigCv MetaRocq.SetModel.Nested.NestedMvpCtorTyping.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".

Section Indexed3.
Context {orc : mvp_orc} {hxf : mvp_hxf}.

Definition mvp_indexed_capb3 (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : bool :=
  mvp_indexed_cvb (mvp_late_cv3 Σ kn md) Σ kn target md.

Lemma mvp_late_cv3_of_late Σ kn md Γ s T B : mvp_late_cve mvp_ex Σ kn md Γ s T B -> mvp_late_cv3 Σ kn md Γ s T B.
Proof. exact (mvp_cv_or_l _ _ Γ s T B). Qed.

Lemma mvp_indexed_capb3_of_capb Σ kn target md : mvp_indexed_capb Σ kn target md -> mvp_indexed_capb3 Σ kn target md.
Proof.
  intros h. exact (mvp_indexed_cvb_mono _ _ (mvp_late_cv3_of_late Σ kn md) _ _ _ _ (mvp_indexed_capb_late _ _ _ _ h)).
Qed.

Lemma mvp_indexed_capb3_spec Σ kn target md : mvp_indexed_capb3 Σ kn target md -> forall b, In b md.(ind_bodies) ->
  (forall d, In d b.(ind_indices) -> d.(decl_body) = None) /\
  (forall c t, In c b.(ind_ctors) -> In t c.(cstr_indices) ->
     closedn (#|md.(ind_params)| + #|c.(cstr_args)|) t /\ no_ind_occ kn t /\ no_ind_occ target t) /\
  (b.(ind_indices) = [] \/
   forall c, In c b.(ind_ctors) -> #|c.(cstr_args)| <= mvp_first_occ Σ kn (List.rev c.(cstr_args)) \/
     mvp_res_inst_cvib (mvp_late_cv3 Σ kn md) Σ kn md b c).
Proof. exact (mvp_indexed_cvb_spec _ Σ kn target md). Qed.

Lemma mvp_indexed_capb3_assumptions Σ kn target md : mvp_indexed_capb3 Σ kn target md -> forall b, In b md.(ind_bodies) ->
  forallb is_assumption b.(ind_indices).
Proof. rw /mvp_indexed_capb3. move=> /forallb_forall h b hb. by move: (h b hb) => /andP [/andP [-> _] _]. Qed.

Lemma mvp_indexed_capb3_asmb Σ kn target md : mvp_indexed_capb3 Σ kn target md -> mvp_indexed_asmb orc hxf md.
Proof. intros h. apply/forallb_forall => b hb. exact (mvp_indexed_capb3_assumptions _ _ _ _ h b hb). Qed.
End Indexed3.
End NestedMvpIndexed3.

Module NestedMvpBornTwinsIx.
(** * Run 135 (D134-2): the order check with the lead at [mvp_late_cv3], and
    the old-key check against the G2 key set

    - [mvp_orig_orderb4]: [mvp_orig_orderb3] whose lead part reads the late
      oracle [mvp_late_cv3] (the lead part of [mvp_orig_orderb3] reads
      [mvp_late_cve]/[mvp_gate_cv] and refuses on convSpec0 under A' at the
      first-occurrence rows of conv_Fix, conv_CoFix, conv_fix_up and
      conv_cofix_up: the delta gap [mvp_cv_d11] of run 129).  Implied by the
      old check ([mvp_orig_orderb4_of_3]); its lead part gives
      [mvp_orig_lead_cvb] at [mvp_late_cv3] ([mvp_orig_orderb4_lead]).
    - [mvp_born_oldkeyb_ix]: [mvp_born_oldkeyb] over the G2 keys
      [mvp_keys_k_ix] with the G2 captures [mvp_key_caps_k_ix], the base
      read in the G2 key list; [mvp_born_oldkeyb_ix_at] is the twin of
      [mvp_born_oldkeyb_at].  Not read by the gate. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOrigCv MetaRocq.SetModel.Nested.NestedMvpCapT MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpCompileIx NestedMvpShareIx.NestedMvpIndexed3.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".

Section TwinsIx.
Context {orc : mvp_orc} {hxf : mvp_hxf}.

Definition mvp_orig_orderb4 (Σ : global_declarations) kn target md : bool :=
  mvp_late_okb_d mvp_dx (mvp_late_cv3 Σ kn md) Σ kn target md &&
  mvp_orig_lead_cvb (mvp_late_cv3 Σ kn md) Σ kn target md.

Lemma mvp_orig_orderb4_of_3 Σ kn target md : mvp_orig_orderb3 Σ kn target md -> mvp_orig_orderb4 Σ kn target md.
Proof.
  rw /mvp_orig_orderb3 /mvp_orig_orderb4. move=> /andP [h1 h2]. rw h1 /=.
  apply (mvp_orig_lead_cvb_mono _ _ (mvp_late_cv3_of_late Σ kn md)).
  exact (mvp_orig_lead_dvb_late _ _ _ (mvp_gate_cv_late_e _ Σ kn md) _ _ _ _ h2).
Qed.

Lemma mvp_orig_orderb4_late Σ kn target md : mvp_orig_orderb4 Σ kn target md ->
  mvp_late_okb_d mvp_dx (mvp_late_cv3 Σ kn md) Σ kn target md.
Proof. by move=> /andP []. Qed.

Lemma mvp_orig_orderb4_lead Σ kn target md : mvp_orig_orderb4 Σ kn target md ->
  mvp_orig_lead_cvb (mvp_late_cv3 Σ kn md) Σ kn target md.
Proof. by move=> /andP []. Qed.

(** The G2 old-key check. *)
Definition mvp_born_oldkeyb_ix (D : global_declarations) kn target md (T : mvp_btab) : bool :=
  let ik := mvp_inner_keys_ix D kn target md in
  let keys := mvp_keys_k_ix D kn target md ik in
  forallb (fun k => match mvp_container D k with
    | Some cmd => existsb (fun k0 => k == k0) (mvp_bkeys T) &&
        (mvp_base_in D keys k =? mvp_base_in D (mvp_bkeys T) k) &&
        forallb2 mvp_binder_eqb (mvp_key_caps_k_ix D kn target md ik k) (mvp_bcaps T k) &&
        mvp_cap_sorts_okb_t mvp_cap_sort_okb_u (mvp_bcaps T k) k.1.2 cmd &&
        forallb (fun bc => negb (Sort.is_propositional bc.(ind_sort)@[k.1.2])) cmd.(ind_bodies)
    | None => true end) keys.

Lemma mvp_born_oldkeyb_ix_at D kn target md T k cmd : mvp_born_oldkeyb_ix D kn target md T ->
  In k (mvp_keys_k_ix D kn target md (mvp_inner_keys_ix D kn target md)) -> mvp_container D k = Some cmd ->
  [/\ In k (mvp_bkeys T),
      mvp_base_in D (mvp_keys_k_ix D kn target md (mvp_inner_keys_ix D kn target md)) k = mvp_base_in D (mvp_bkeys T) k,
      mvp_key_caps_k_ix D kn target md (mvp_inner_keys_ix D kn target md) k = mvp_bcaps T k,
      mvp_cap_sorts_okb_t mvp_cap_sort_okb_u (mvp_bcaps T k) k.1.2 cmd &
      forallb (fun bc => negb (Sort.is_propositional bc.(ind_sort)@[k.1.2])) cmd.(ind_bodies)].
Proof.
  move=> /forallb_forall h hk hc. move: (h k hk). rw hc.
  move=> /andP [/andP [/andP [/andP [he /Nat.eqb_eq hb] hcp] hs] hn]. split; [|exact hb| |exact hs|exact hn].
  - apply existsb_exists in he as [k0 [hin e]]. apply eqb_eq in e. by subst k0.
  - exact (mvp_binders_eqb_eq _ _ hcp).
Qed.

End TwinsIx.
End NestedMvpBornTwinsIx.
