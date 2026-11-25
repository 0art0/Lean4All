(** * Run 125 (L2d, first half): the emitted n2 copy fields and sorts are generic

    The emitted born block ([mvp_bshare_bixk_n3]) builds the copy
    constructors of a NEW key with [mvp_copy_constructor_bixk_n2]: the field
    [mvp_copy_field_bixk_n2] and the sorts [mvp_copy_sorts_sh_n2].  They are
    the generic, parametric forms of NestedMvpCtorTyping.v (Section CopyF):
    - the field is [mvp_copy_field_gbft cso fxt] at the reduct
      [fxt := mvp_red_sw_b2] with the born override [mvp_born_fb_n3]
      ([mvp_copy_field_bixk_n2_gbft]), when the product fields agree on the
      capture sort ([hpi], void when there is no product field);
    - each sort is [mvp_copy_sort_sh_ft] at the oracle capture test
      [cso := mvp_cap_sort_okb_u] and the source [fxs := mvp_src_sw_b2]
      ([mvp_copy_sort_sh_n2_ft], by conversion).
    No hypothesis on the fixed arm: the fixed arm of [copy_ncc_typed_genlx_f]
    is discharged by [copy_fix_ok_n2] (NestedMvpFixN2.v). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn NestedMvpInfer
  NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpCapT NestedMvpCapTSound NestedMvpFixT
  NestedMvpCtorTyping NestedMvpBornChecksN3.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Import PCUICEnvironment.

Section N2Bridge.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).
Context (ik keys : list mvp_key) (T : mvp_btab).

(** The sort of a copy field of the emitted block is the parametric one. *)
Lemma mvp_copy_sort_sh_n2_ft C cmd k kc q d :
  mvp_copy_sort_sh_n2 sb Σ target C cmd k kc q d =
  mvp_copy_sort_sh_ft mvp_cap_sort_okb_u (mvp_src_sw_b2 Σ target sb) C cmd k kc q d.
Proof. reflexivity. Qed.

Lemma mvp_copy_sorts_sh_n2_nil C cmd k kc q : mvp_copy_sorts_sh_n2 sb Σ target C cmd k kc q [] = [].
Proof. reflexivity. Qed.

Lemma mvp_copy_sorts_sh_n2_cons C cmd k kc q d L :
  mvp_copy_sorts_sh_n2 sb Σ target C cmd k kc q (d :: L) =
  mvp_set_sort (mvp_copy_sort_sh_ft mvp_cap_sort_okb_u (mvp_src_sw_b2 Σ target sb) C cmd k kc q d) d ::
  mvp_copy_sorts_sh_n2 sb Σ target C cmd k kc (S q) L.
Proof. reflexivity. Qed.

(** The product-field condition: the capture sort of a product field of
    the emitted field (syntactic, [mvp_cap_sort]) is the parametric one. *)
Definition mvp_pi_capb_n2 (cso : sort -> nested_binder -> bool) C cmd (k : mvp_key) (kc : list nested_binder)
    (q : nat) (tc : term) : bool :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc with
  | mk_pi _ _ s2 _ _ _ => mvp_cap_sort kc k.1.2 cmd (subst_instance k.1.2 s2) == mvp_cap_sort_t cso kc k.1.2 cmd (subst_instance k.1.2 s2)
  | _ => true
  end.

(** The field of a NEW key of the emitted block is the parametric generic
    field with the born override, at the switched reduct. *)
Lemma mvp_copy_field_bixk_n2_gbft cso C cmd k kc Tc q tc
  (hnew : existsb (fun k0 => k == k0) keys = false)
  (hpi : mvp_pi_capb_n2 cso C cmd k kc q tc) :
  mvp_copy_field_bixk_n2 sb Σ target md ik keys T C cmd k kc Tc q tc =
  mvp_copy_field_gbft target md cso (mvp_red_sw_b2 Σ target sb) kc (mvp_base_in Σ (mvp_bkeys T) k)
    (mvp_view_ccK Σ md (mvp_bkeys T)) (mvp_born_fb_n3 sb Σ target md T C cmd k kc Tc) C cmd k q tc.
Proof.
  rw /mvp_copy_field_bixk_n2 /mvp_copy_field_gbft /mvp_born_fb_n3.
  destruct (mvp_bixk_at_n2 _ _ _ _ _ _ _ _ _ _ _ _) as [[[[T' ind'] k'] idx]|]; [reflexivity|].
  rw hnew /mvp_copy_field_K_n2 /mvp_copy_field_gft.
  move: hpi. rw /mvp_pi_capb_n2.
  destruct (mvp_classify _ _ _ _ _ _); try reflexivity.
  intros h. have e := eqb_eq _ _ h. cbn. rw e. reflexivity.
Qed.

(** The fields of a copy constructor of a new key, in the form of the
    conclusion of [copy_ncc_typed_genlx_f]. *)
Lemma mvp_fields_bixk_n2_gbft cso C cmd k kc Tc q L F
  (hnew : existsb (fun k0 => k == k0) keys = false)
  (hpi : forall q' tc, mvp_pi_capb_n2 cso C cmd k kc q' tc) :
  mvp_fields (mvp_copy_field_bixk_n2 sb Σ target md ik keys T C cmd k kc Tc) q L F =
  mvp_fields (mvp_copy_field_gbft target md cso (mvp_red_sw_b2 Σ target sb) kc (mvp_base_in Σ (mvp_bkeys T) k)
    (mvp_view_ccK Σ md (mvp_bkeys T)) (mvp_born_fb_n3 sb Σ target md T C cmd k kc Tc) C cmd k) q L F.
Proof.
  induction L as [|d L IH] in q |- *; cbn; [reflexivity|].
  rw (mvp_copy_field_bixk_n2_gbft cso C cmd k kc Tc q d.(decl_type) hnew (hpi _ _)). f_equal. exact (IH (S q)).
Qed.
(** The field of an OLD key of the emitted block ([mvp_copy_field_m_sh_n2])
    is the parametric generic field with the shared view [mvp_view_c_sh], at
    the switched reduct, when the old base agrees with the table base
    ([hbase]; decidable). *)
Lemma mvp_copy_field_bixk_n2_gbft_old cso C cmd k kc Tc q tc
  (hold : existsb (fun k0 => k == k0) keys = true)
  (hbase : mvp_base_in Σ keys k = mvp_base_in Σ (mvp_bkeys T) k)
  (hpi : mvp_pi_capb_n2 cso C cmd k kc q tc) :
  mvp_copy_field_bixk_n2 sb Σ target md ik keys T C cmd k kc Tc q tc =
  mvp_copy_field_gbft target md cso (mvp_red_sw_b2 Σ target sb) kc (mvp_base_in Σ (mvp_bkeys T) k)
    (mvp_view_c_sh Σ md ik keys) (mvp_born_fb_n3 sb Σ target md T C cmd k kc Tc) C cmd k q tc.
Proof.
  rw /mvp_copy_field_bixk_n2 /mvp_copy_field_gbft /mvp_born_fb_n3.
  destruct (mvp_bixk_at_n2 _ _ _ _ _ _ _ _ _ _ _ _) as [[[[T' ind'] k'] idx]|]; [reflexivity|].
  rw hold /mvp_copy_field_m_sh_n2 /mvp_copy_field_gft hbase.
  move: hpi. rw /mvp_pi_capb_n2.
  destruct (mvp_classify _ _ _ _ _ _); try reflexivity.
  intros h. have e := eqb_eq _ _ h. cbn. rw e. reflexivity.
Qed.

Lemma mvp_fields_bixk_n2_gbft_old cso C cmd k kc Tc q L F
  (hold : existsb (fun k0 => k == k0) keys = true)
  (hbase : mvp_base_in Σ keys k = mvp_base_in Σ (mvp_bkeys T) k)
  (hpi : forall q' tc, mvp_pi_capb_n2 cso C cmd k kc q' tc) :
  mvp_fields (mvp_copy_field_bixk_n2 sb Σ target md ik keys T C cmd k kc Tc) q L F =
  mvp_fields (mvp_copy_field_gbft target md cso (mvp_red_sw_b2 Σ target sb) kc (mvp_base_in Σ (mvp_bkeys T) k)
    (mvp_view_c_sh Σ md ik keys) (mvp_born_fb_n3 sb Σ target md T C cmd k kc Tc) C cmd k) q L F.
Proof.
  induction L as [|d L IH] in q |- *; cbn; [reflexivity|].
  rw (mvp_copy_field_bixk_n2_gbft_old cso C cmd k kc Tc q d.(decl_type) hold hbase (hpi _ _)). f_equal. exact (IH (S q)).
Qed.
End N2Bridge.
