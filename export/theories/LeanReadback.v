(* Distributed under the terms of the MIT license. *)
(** * Reading the translation back

    The environment a run of the translation pushes ([LeanTranslateRun])
    reads back, in normal form, to the normal form of the input
    ([back_lean_core]): constants ([back_entry_const]), inductive blocks
    ([back_entry_ind]), recursors ([back_entry_rec]), the certificates
    of constructor parameters ([back_entry_cert]), the quotient
    primitives, the fixed terms ([back_entry_qprim], [qconst_ok]), and
    their certificates, the exported types ([back_entry_qcert]), whose
    terms are read by
    [LeanReadbackTerm], [LeanReadbackRec] and, for constructor types,
    [LeanReadbackCtor].  A constructor's parameters have the arity's
    names; their types are the arity's, or its certificate's, which read
    as the constructor's own ([cert_type_ok], [back_ctor_ok]). *)
From Stdlib Require Import List NArith Bool Lia Sorted Permutation SetoidList.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes UnivConstraintType.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJson ExportJsonTerm TemplateContract LeanAst LeanQuotient LeanTranslate
  LeanNorm LeanNormProps LeanBack LeanErase LeanBackInj LeanBackSpec LeanTranslateRun.
From MetaRocq.Export Require Export LeanReadbackTerm LeanReadbackRec LeanReadbackCtor.
Import ListNotations.
Local Open Scope bs_scope.

Set Default Goal Selector "!".

(** ** The keys of the certificates of constructor parameters *)

Fixpoint no_at (s : string) : bool :=
  match s with
  | String.EmptyString => true
  | String.String b s => negb (Byte.eqb b "@"%byte) && no_at s
  end.

Lemma no_at_print_uint u rest : no_at (print_uint u rest) = no_at rest.
Proof. induction u; cbn [print_uint no_at]; try exact IHu; reflexivity. Qed.

Lemma no_at_string_of_N m : no_at (string_of_N m) = true.
Proof. unfold string_of_N, print_N. now rewrite no_at_print_uint. Qed.

Lemma no_at_app a d : no_at (a ++ String.String "@"%byte d) = false.
Proof. induction a as [|b a ih]; cbn [String.append no_at]; [reflexivity|]. now rewrite ih, andb_false_r. Qed.

Lemma append_at_inj a a' d d' : no_at d = true -> no_at d' = true ->
  a ++ String.String "@"%byte d = a' ++ String.String "@"%byte d' -> a = a' /\ d = d'.
Proof.
  intros hd hd'. induction a as [|b a ih] in a' |- *; destruct a' as [|b' a']; cbn [String.append].
  - intros e. injection e as e. now split.
  - intros e. injection e as <- e. rewrite e, no_at_app in hd. discriminate hd.
  - intros e. injection e as -> e. rewrite <- e, no_at_app in hd'. discriminate hd'.
  - intros e. injection e as -> e. destruct (ih a' e) as [-> ->]. now split.
Qed.

Lemma cert_key_inj s m s' m' : cert_key s m = cert_key s' m' -> s = s' /\ m = m'.
Proof.
  unfold cert_key. intros e. injection e as e.
  destruct (append_at_inj s s' (string_of_N m) (string_of_N m') (no_at_string_of_N m) (no_at_string_of_N
    m') e)
    as [-> e']. split; [reflexivity|].
  pose proof (parse_number_print_N m String.EmptyString I) as h1.
  pose proof (parse_number_print_N m' String.EmptyString I) as h2. unfold string_of_N in e'. rewrite e' in h1.
  rewrite h1 in h2. now injection h2.
Qed.

Lemma decode_cert_name n m : decode_cert (ctor_params_name n m) = Some (n, m).
Proof. unfold decode_cert, ctor_params_name. cbn [snd].
  change (MPfile ["LeanDirect"], snd (kn n m)) with (kn n m).
  now rewrite decode_kn_kn. Qed.

Lemma is_ctor_params_cert_name n m : is_ctor_params_cert (ctor_params_name n m) = true.
Proof. reflexivity. Qed.

Lemma is_ctor_params_cert_kn_rec n m : is_ctor_params_cert (kn_rec n m) = false.
Proof. reflexivity. Qed.

(** The certificates of [G] at [key], in the order of the environment. *)
Definition cert_at (key : kername) (kd : kername * Env.global_decl) : bool :=
  is_ctor_params_cert (fst kd) &&
  match decode_cert (fst kd) with
  | Some (n, m) => Kername.eqb (cert_key (show_name n) m) key
  | None => false
  end.

Definition bucket {A} (o : option (list A)) : list A := match o with Some l => l | None => [] end.

Lemma certs_bucket (Σ : Env.global_env) key :
  bucket (KernameMap.find key (bv_certs (benv_of Σ))) = filter (cert_at key) (List.rev (Env.declarations Σ)).
Proof.
  unfold benv_of. generalize (List.rev (Env.declarations Σ)) as L.
  assert (h : forall L G0, bucket (KernameMap.find key (bv_certs (fold_left (fun G '(k, d) =>
    {| bv_decls := KernameMap.add k d (bv_decls G);
       bv_certs := match is_ctor_params_cert k, decode_cert k with
         | true, Some (n, m) =>
           let key := cert_key (show_name n) m in
           KernameMap.add key (List.app (match KernameMap.find key (bv_certs G) with
             | Some l => l | None => [] end) [(k, d)]) (bv_certs G)
         | _, _ => bv_certs G end |}) L G0))) =
      (bucket (KernameMap.find key (bv_certs G0)) ++ filter (cert_at key) L)%list).
  { induction L as [|[k d] L ih]; intros G0; cbn [fold_left filter]; [now rewrite app_nil_r|].
    rewrite ih. cbn [bv_certs]. unfold cert_at. cbn [fst].
    destruct (is_ctor_params_cert k); cbn [andb]; [|reflexivity].
    destruct (decode_cert k) as [[n m]|]; [|reflexivity].
    rewrite KernameMapFact.F.add_o.
    destruct (KernameMapFact.F.eq_dec (cert_key (show_name n) m) key) as [e|ne].
    - apply kn_compare_eq in e. subst key. rewrite kername_eqb_refl. cbn [bucket]. now rewrite <- app_assoc.
    - replace (Kername.eqb (cert_key (show_name n) m) key) with false; [reflexivity|].
      symmetry. destruct (Kername.eqb _ _) eqn:e; [|reflexivity]. exfalso. apply ne.
      apply kername_eqb_eq in e. subst key. apply KernameMap.E.eq_refl. }
  intros L. rewrite h. reflexivity.
Qed.

Lemma find_ctor_params_bucket G mask cname :
  find_ctor_params G mask cname =
  match bucket (KernameMap.find (cert_key cname mask) (bv_certs G)) with
  | [] => Some None
  | [(_, Env.ConstantDecl c)] => Some (Some c)
  | _ => None
  end.
Proof. unfold find_ctor_params. destruct KernameMap.find as [[|[k [c|m]] [|]]|]; reflexivity. Qed.

(** ** The fixed terms of the quotient primitives *)

Lemma same_norm_plain x z : plainb x = true -> plainb z = true -> er x = er z ->
  same_upto_relevance (norm_term x) z = true.
Proof.
  intros hx hz e. unfold same_upto_relevance. rewrite (norm_term_idem x (plain_exportable x hx)).
  rewrite (norm_erase_eq x z hx hz e). apply same_term_refl, exportable_erase, plain_exportable.
  unfold norm_term. rewrite erase_pinvert_plain, strip_casts_plain by exact hz.
  exact (proj1 (plainb_contract z hz)).
Qed.

Lemma univs_ok_cstrs ns m cs : N.shiftr m (N.of_nat (List.length ns)) = 0%N ->
  (forall c, UnivConstraintSet.In c cs <-> exists i, i < List.length (unmasked_at ns m) /\ c = type1_le i) ->
  UnivConstraintSet.equal (canon_cstrs cs) (expected_constraints (List.length (unmasked_at ns m))) = true.
Proof.
  intros hm hcs. pose proof (univs_ok_mask ns m cs hm hcs) as h. unfold univs_ok, univs_ok_at, canon_univdecl in h.
  rewrite !andb_true_iff in h. destruct h as [_ h]. now rewrite length_map in h.
Qed.

(** ** Universes without constraints

    [Eq] at mask 0 ([uplain]) and the quotient primitives at mask 0
    ([quot_univs]) have no constraints; the read-back recognises them by
    their kernel names ([is_eq0], [N.eqb m 0]). *)

Lemma concat_dot_ne a b : (a ++ String.String "."%byte b)%bs <> "Eq"%bs.
Proof. destruct a as [|x1 [|x2 [|x3 a]]]; cbn; intros e; inversion e. Qed.

(** Only [Eq] renders as [Eq]. *)
Lemma show_name_eq n : show_name n = "Eq" -> n = eq_name.
Proof.
  destruct n as [|c [|c' n]]; unfold show_name; cbn [map String.concat]; intros e.
  - discriminate e.
  - destruct c as [s|k]; [now subst|exfalso].
    pose proof (parse_number_print_N k String.EmptyString I) as hp. unfold string_of_N in e. rewrite e in hp.
    vm_compute in hp. discriminate hp.
  - exfalso. exact (concat_dot_ne _ _ e).
Qed.

Lemma canon_eq_name n : canon_name n = eq_name -> n = eq_name.
Proof.
  intros h. apply show_name_eq. rewrite <- (show_name_of_string (show_name n)). fold (canon_name n).
  now rewrite h.
Qed.

Lemma is_eq0_kn n m : is_eq0 (kn n m) = name_eqb n eq_name && N.eqb m 0.
Proof.
  unfold is_eq0. rewrite decode_kn_kn. rewrite andb_comm. f_equal.
  destruct (name_eqb n eq_name) eqn:e.
  - apply name_eqb_eq in e. subst n. reflexivity.
  - destruct (name_eqb (canon_name n) eq_name) eqn:e'; [|reflexivity].
    apply name_eqb_eq, canon_eq_name in e'. subst n. discriminate e.
Qed.

Lemma uplain_ne n m u : n <> eq_name -> uplain n m u = u.
Proof.
  intros h. unfold uplain. destruct (name_eqb n eq_name) eqn:e; [|reflexivity].
  apply name_eqb_eq in e. contradiction.
Qed.

Lemma own_instance_uplain n m u : own_instance_of (uplain n m u) = own_instance_of u.
Proof. unfold uplain. destruct (_ && _); [|reflexivity]. now destruct u as [|[]]. Qed.

Lemma univs_ok_plain ns m cs : N.shiftr m (N.of_nat (List.length ns)) = 0%N ->
  univs_ok_at true (bea ns m)
    (canon_univdecl (plain_universes (Polymorphic_ctx (map (fun n => nNamed (show_name n)) (unmasked_at ns m), cs)))) =
  true.
Proof.
  intros hm. unfold univs_ok_at, plain_universes, canon_univdecl. cbn [be_mask be_names bea].
  rewrite length_map, hm. cbn [N.eqb andb]. rewrite unmasked_bea, !length_map, Nat.eqb_refl. cbn [andb].
  rewrite andb_true_iff. split.
  - clear. induction (unmasked_at ns m) as [|n l ih]; [reflexivity|]. cbn [map forallb2]. rewrite ih, andb_true_r.
    unfold canon_name. rewrite show_name_of_string. cbn. apply string_eqb_refl.
  - apply UnivConstraintSet.equal_spec. intros c. rewrite <- canon_cstrs_equal. reflexivity.
Qed.

Lemma univs_ok_uplain n ns m cs : N.shiftr m (N.of_nat (List.length ns)) = 0%N ->
  (forall c, UnivConstraintSet.In c cs <-> exists i, i < List.length (unmasked_at ns m) /\ c = type1_le i) ->
  univs_ok_at (is_eq0 (kn n m)) (bea ns m)
    (canon_univdecl (uplain n m (Polymorphic_ctx (map (fun n => nNamed (show_name n)) (unmasked_at ns m), cs)))) =
  true.
Proof.
  intros hm hcs. rewrite is_eq0_kn. unfold uplain.
  destruct (name_eqb n eq_name && N.eqb m 0); [exact (univs_ok_plain ns m cs hm)|exact (univs_ok_mask ns m cs hm hcs)].
Qed.

Lemma univs_ok_quot ns m cs : N.shiftr m (N.of_nat (List.length ns)) = 0%N ->
  (forall c, UnivConstraintSet.In c cs <-> exists i, i < List.length (unmasked_at ns m) /\ c = type1_le i) ->
  univs_ok_at (N.eqb m 0) (bea ns m)
    (canon_univdecl (quot_univs m (Polymorphic_ctx (map (fun n => nNamed (show_name n)) (unmasked_at ns m), cs)))) =
  true.
Proof.
  intros hm hcs. unfold quot_univs.
  destruct (N.eqb m 0); [exact (univs_ok_plain ns m cs hm)|exact (univs_ok_mask ns m cs hm hcs)].
Qed.

(** ** The fixed terms of the quotient primitives *)

Lemma quot_arity_shape k : quot_arity_of k = snd (quot_shape k).
Proof. now destruct k. Qed.

(** The quotient primitives pushed are the fixed ones. *)
Lemma qconst_ok q m cb : quot_named q -> good_qprim q m (Env.ConstantDecl cb) ->
  quot_const_ok (kn (xq_name q) m) (ExportJsonEnv.canon_cst (map_cst_terms norm_term cb)) = true.
Proof.
  intros (hn & hlen & _) (hm & env & uctx & hu & hk).
  destruct (uctx_at _ _ _ _ hu) as (cs & -> & hcs & _).
  assert (hkind : quot_kind_of (xq_name q) = Some (xq_kind q)) by (rewrite hn; now destruct (xq_kind q)).
  unfold quot_const_ok. rewrite decode_kn_kn, hkind. rewrite hlen in hm.
  destruct (N.eqb m 0) eqn:hm0.
  - apply N.eqb_eq in hm0. subst m. injection hk as ->.
    cbn [ExportJsonEnv.canon_cst map_cst_terms quot_prim_decl Env.cst_universes Env.cst_body Env.cst_quot
      Env.cst_type plain_universes canon_univdecl option_map]. cbn [N.eqb].
    rewrite length_map, unmasked_at_0, hlen, <- quot_arity_shape, Nat.eqb_refl. cbn [andb].
    destruct (xq_kind q); vm_compute; reflexivity.
  - destruct hk as (boxed & T & B0 & cb' & B & hdef & [= <-] & hcu & hpt & het & hb & hpB & heB & hq0).
    cbn [ExportJsonEnv.canon_cst map_cst_terms Env.cst_body Env.cst_universes Env.cst_type Env.cst_quot].
    rewrite hb, hcu, hq0. cbn [option_map canon_univdecl]. apply orb_true_iff.
    destruct boxed; [right|left]; rewrite hdef; cbv beta iota zeta.
    all: destruct (plain_sprop_def _ _ _ _ _ hdef) as [hpT hpB0].
    all: rewrite List.length_map, (arity_mask (xq_univs q) m ltac:(now rewrite hlen)), hlen, <- quot_arity_shape,
      Nat.eqb_refl.
    all: rewrite (univs_ok_cstrs _ _ _ ltac:(now rewrite hlen) hcs).
    all: rewrite (same_norm_plain _ _ hpt hpT het), (same_norm_plain _ _ hpB hpB0 heB); reflexivity.
Qed.

(** ** Reading back a file of constants, inductive types and quotients *)

Section BackCore.
Variable ds : list xdecl.
Hypothesis Hds : forall d, In d ds -> decl_shape d.
Hypothesis HcoreI : forall i, In (XDInd i) ds -> core_e (xi_type i) /\ Forall (fun c => core_e (xk_type c)) (xi_ctors i).
Hypothesis Hquot : forall d, In d ds ->
  match d with XDQuot _ => True | _ => is_quot_primitive_name (xdecl_name d) = false end.
Hypothesis Hctor : forall i, In (XDInd i) ds -> Forall (fun c => xclosed 0 (xk_type c) = true) (xi_ctors i).
Hypothesis HcoreR : forall i r, rec_in ds i r -> core_e (xrec_type r) /\ Forall (fun q => core_e (xru_rhs q)) (xrec_rules r).
Hypothesis Hrec : forall i r, rec_in ds i r -> rec_shape i r.
Hypothesis Hrecn : forall i r, rec_in ds i r -> xrec_name r <> eq_name.
Variable xs : list xdecl.
Hypothesis Hcanon : canon_x ds = Some xs.
Variable N : Env.global_env.
Hypothesis HNnd : NoDup (map fst (Env.declarations N)).

(** The names declared by [N]. *)
Definition Pres (k : kername) : Prop := In k (map fst (Env.declarations N)).

Definition normed_const (c : xconst) (m : BinNums.N) (d : Env.global_decl) : Prop :=
  exists d0, good_const ds c m d0 /\ d = ExportJsonEnv.canon_decl (map_decl_terms norm_term d0) /\
    Forall Pres (decl_refs d0).

(** A block [i] at [m], viewed: its constructor types are, after the
    parameters [Q] (of any types, with their names), a term [w] with as
    many products as the rest [v], which has, with the block [K] at its
    own instance in place of its variable, the normal form of [v]; so
    have the parameters [Q'], when those of [Q] are closed ([named_ctx];
    [TemplateLeanRoundtrip.normed_view_ind]). *)
Definition normed_ind (i : xind) (m : BinNums.N) (d : Env.global_decl) : Prop :=
  exists mb b, good_ind ds (fun c => Pres (ctor_params_name (xk_name c) m)) i m (Env.InductiveDecl mb) /\
  Env.ind_bodies mb = [b] /\ Forall Pres (decl_refs (Env.InductiveDecl mb)) /\
  exists m' b', d = Env.InductiveDecl m' /\ Env.ind_finite m' = Env.ind_finite mb /\
    Env.ind_npars m' = Env.ind_npars mb /\ Env.ind_universes m' = canon_univdecl (Env.ind_universes mb) /\
    Env.ind_variance m' = Env.ind_variance mb /\ Env.ind_bodies m' = [b'] /\
    Env.ind_type b' = norm_term (Env.ind_type b) /\
    let S := tInd (ind (kn (xi_name i) m)) (own_instance_of (Env.ind_universes mb)) in
    Forall2 (fun cb cb' => Env.cstr_name cb' = Env.cstr_name cb /\
       (forall Q v, Env.cstr_type cb = prods Q v -> plainb v = true -> pclosed (List.length Q) v = true ->
        exists Q' w, Env.cstr_type cb' = prods Q' w /\ map decl_name Q' = map decl_name Q /\
          norm_term (subst [S] (List.length Q) w) = norm_term v /\
          List.length (fst (products w)) = List.length (fst (products v)) /\
          (Forall (fun q => plainb (decl_type q) = true) Q -> pclosed_ctx 0 Q = true ->
           named_ctx S 0 Q' = map (vass_map norm_term) Q)) /\
       Forall2 (fun a a' => forall j, j < List.length (Env.cstr_args cb) -> is_rel j a' = is_rel j a)
         (Env.cstr_indices cb) (Env.cstr_indices cb'))
      (Env.ind_ctors b) (Env.ind_ctors b').

Definition normed_rec (i : xind) (r : xrec) (m : BinNums.N) (d : Env.global_decl) : Prop :=
  exists d0, good_rec ds i r m d0 /\ d = ExportJsonEnv.canon_decl (map_decl_terms norm_term d0) /\
    Forall Pres (decl_refs d0).

(** A certificate of a constructor of [i] at [m]: its block is there. *)
Definition normed_cert (i : xind) (c : xctor) (m : BinNums.N) (d : Env.global_decl) : Prop :=
  exists d0, good_cert ds i c m d0 /\ d = ExportJsonEnv.canon_decl (map_decl_terms norm_term d0) /\
    Forall Pres (decl_refs d0) /\ Pres (kn (xi_name i) m).

(** A quotient primitive at [m]: the fixed constant ([quot_const_ok]),
    at the universes of [m], with its certificate. *)
Definition normed_qprim (q : xquot) (m : BinNums.N) (d : Env.global_decl) : Prop :=
  N.shiftr m (N.of_nat (List.length (xq_univs q))) = 0%N /\
  (exists env uctx, universe_context (xq_univs q) m = IOk (env, uctx) /\
    decl_universes d = canon_univdecl (quot_univs m uctx)) /\
  Pres (quot_cert_of (kn (xq_name q) m)) /\
  match d with
  | Env.ConstantDecl c => quot_const_ok (kn (xq_name q) m) c = true
  | _ => False
  end.

(** A certificate of a quotient primitive at [m]: the primitive is
    there. *)
Definition normed_qcert (q : xquot) (m : BinNums.N) (d : Env.global_decl) : Prop :=
  exists d0, good_qcert ds q m d0 /\ d = ExportJsonEnv.canon_decl (map_decl_terms norm_term d0) /\
    Forall Pres (decl_refs d0) /\ Pres (kn (xq_name q) m).

Definition normed (k : kername) (d : Env.global_decl) : Prop :=
  (exists c m, In (XDConst c) ds /\ k = kn (xc_name c) m /\ normed_const c m d) \/
  (exists i m, In (XDInd i) ds /\ k = kn (xi_name i) m /\ normed_ind i m d) \/
  (exists i r m, rec_in ds i r /\ k = kn_rec (xrec_name r) m /\ normed_rec i r m d) \/
  (exists i c m, In (XDInd i) ds /\ In c (xi_ctors i) /\ k = ctor_params_name (xk_name c) m /\
    normed_cert i c m d) \/
  (exists q m, In (XDQuot q) ds /\ k = kn (xq_name q) m /\ normed_qprim q m d) \/
  (exists q m, In (XDQuot q) ds /\ k = quot_cert_of (kn (xq_name q) m) /\ normed_qcert q m d).

Hypothesis HNd : forall k d, In (k, d) (Env.declarations N) -> normed k d.
Hypothesis HNc : forall d, In d ds -> exists d', In (src_key d, d') (Env.declarations N).
Hypothesis HNcr : forall i r, rec_in ds i r -> exists d', In (kn_rec (xrec_name r) 0, d') (Env.declarations N).

Abbreviation G := (benv_of N).
Abbreviation H := (heads_of ds).

Lemma Hcn : NoDup (map (fun n => name_key (canon_name n)) (all_names ds)).
Proof. exact (canon_x_cnames _ _ Hcanon). Qed.

Lemma same_decl d d' : In d ds -> In d' ds -> xdecl_name d = xdecl_name d' -> d = d'.
Proof. intros h h' e. apply (canon_x_inj ds xs); [exact Hcanon|exact h|exact h'|now rewrite e]. Qed.

Lemma pres0 d : In d ds -> Pres (src_key d).
Proof. intros hd. destruct (HNc d hd) as [d' hin]. apply in_map_iff. now exists (src_key d, d'). Qed.

Lemma lookup_const c m : In (XDConst c) ds -> Pres (kn (xc_name c) m) ->
  exists d, lookup G (kn (xc_name c) m) = Some d /\ normed_const c m d.
Proof.
  intros hc hp. apply in_map_iff in hp as ([k d] & e & hin). cbn in e. subst k.
  exists d. split; [exact (In_lookup _ _ _ HNnd hin)|].
  destruct (HNd _ _ hin) as [(c' & m' & hc' & e & hn)|[(i & m' & hi & e & _)|[(i & r & m' & _ & e & _)|
    [(i & c0 & m' & _ & _ & e & _)|[(q & m' & hq & e & _)|(q & m' & _ & e & _)]]]]];
    [apply kn_inj in e as [e <-]|apply kn_inj in e as [e <-]|exfalso; exact (kn_kn_rec _ _ _ _ e)|
     exfalso; exact (cert_kn _ _ _ _ (eq_sym e))|apply kn_inj in e as [e _]|
     exfalso; exact (qcert_kn _ _ _ (eq_sym e))].
  - assert (XDConst c = XDConst c') as [= <-]; [|exact hn]. now apply same_decl.
  - exfalso. pose proof (same_decl _ _ hc hi e). discriminate.
  - exfalso. pose proof (same_decl _ _ hc hq e). discriminate.
Qed.

Lemma lookup_ind i m : In (XDInd i) ds -> Pres (kn (xi_name i) m) ->
  exists d, lookup G (kn (xi_name i) m) = Some d /\ normed_ind i m d.
Proof.
  intros hi hp. apply in_map_iff in hp as ([k d] & e & hin). cbn in e. subst k.
  exists d. split; [exact (In_lookup _ _ _ HNnd hin)|].
  destruct (HNd _ _ hin) as [(c & m' & hc & e & _)|[(i' & m' & hi' & e & hn)|[(i' & r & m' & _ & e & _)|
    [(i' & c0 & m' & _ & _ & e & _)|[(q & m' & hq & e & _)|(q & m' & _ & e & _)]]]]];
    [apply kn_inj in e as [e <-]|apply kn_inj in e as [e <-]|exfalso; exact (kn_kn_rec _ _ _ _ e)|
     exfalso; exact (cert_kn _ _ _ _ (eq_sym e))|apply kn_inj in e as [e _]|
     exfalso; exact (qcert_kn _ _ _ (eq_sym e))].
  - exfalso. pose proof (same_decl _ _ hi hc e). discriminate.
  - assert (XDInd i = XDInd i') as [= <-]; [|exact hn]. now apply same_decl.
  - exfalso. pose proof (same_decl _ _ hi hq e). discriminate.
Qed.

Lemma Hnm : NoDup (map name_key (all_names ds)).
Proof. exact (names_of_canon _ _ Hcanon). Qed.

Lemma lookup_rec i r m : rec_in ds i r -> Pres (kn_rec (xrec_name r) m) ->
  exists d, lookup G (kn_rec (xrec_name r) m) = Some d /\ normed_rec i r m d.
Proof.
  intros hr hp. apply in_map_iff in hp as ([k d] & e & hin). cbn in e. subst k.
  exists d. split; [exact (In_lookup _ _ _ HNnd hin)|].
  destruct (HNd _ _ hin) as [(c & m' & _ & e & _)|[(i' & m' & _ & e & _)|[(i' & r' & m' & hr' & e & hn)|
    [(i' & c0 & m' & _ & _ & e & _)|[(q & m' & _ & e & _)|(q & m' & _ & e & _)]]]]];
    [exfalso; exact (kn_kn_rec _ _ _ _ (eq_sym e))|exfalso; exact (kn_kn_rec _ _ _ _ (eq_sym e))| |
     exfalso; exact (cert_kn_rec _ _ _ _ (eq_sym e))|exfalso; exact (kn_kn_rec _ _ _ _ (eq_sym e))|
     exfalso; exact (qcert_kn_rec _ _ _ (eq_sym e))].
  apply kn_rec_inj in e as [e <-]. destruct (rec_same ds Hnm i r i' r' hr hr' (f_equal name_key e)) as [-> ->].
  exact hn.
Qed.

Lemma HGr i r m : rec_in ds i r -> Pres (kn_rec (xrec_name r) m) ->
  N.shiftr m (N.of_nat (List.length (xrec_univs r))) = 0%N ->
  univ_arity G false (kn_rec (xrec_name r) m) m = Some (List.length (xrec_univs r)).
Proof.
  intros hr hp hm. destruct (lookup_rec i r m hr hp) as (d & hl & d0 & hg & -> & _).
  destruct hg as (_ & env & uctx & hu & cb & -> & hcu & _).
  destruct (uctx_at _ _ _ _ hu) as (cs & -> & _). unfold univ_arity. rewrite hl. cbn.
  rewrite hcu, (uplain_ne _ _ _ (Hrecn i r hr)). cbn. rewrite length_map. f_equal. now apply arity_mask.
Qed.

Lemma HGc c m : In (XDConst c) ds -> Pres (kn (xc_name c) m) ->
  N.shiftr m (N.of_nat (List.length (xc_univs c))) = 0%N ->
  univ_arity G false (kn (xc_name c) m) m = Some (List.length (xc_univs c)).
Proof.
  intros hc hp hm. destruct (lookup_const c m hc hp) as (d & hl & d0 & hg & -> & _).
  destruct hg as (_ & env & uctx & hu & cb & -> & hcu & _).
  destruct (uctx_at _ _ _ _ hu) as (cs & -> & _). unfold univ_arity. rewrite hl. cbn.
  rewrite hcu. unfold uplain. destruct (_ && _); cbn; rewrite length_map; f_equal; now apply arity_mask.
Qed.

Lemma HGi i m : In (XDInd i) ds -> Pres (kn (xi_name i) m) ->
  N.shiftr m (N.of_nat (List.length (xi_univs i))) = 0%N ->
  univ_arity G true (kn (xi_name i) m) m = Some (List.length (xi_univs i)).
Proof.
  intros hi hp hm. destruct (lookup_ind i m hi hp) as (d & hl & mb & b & hg & hb & _ & m' & b' & -> & _ & _ & hu' & _).
  destruct hg as (_ & env & uctx & hu & m0 & b0 & [= <-] & _ & _ & _ & _ & hmu & _).
  destruct (uctx_at _ _ _ _ hu) as (cs & -> & _). unfold univ_arity. rewrite hl. cbn [is_ind_decl Bool.eqb].
  cbn [decl_universes]. rewrite hu', hmu. unfold uplain.
  destruct (_ && _); cbn; rewrite length_map; f_equal; now apply arity_mask.
Qed.

Lemma HGk i m j c : In (XDInd i) ds -> Pres (kn (xi_name i) m) -> nth_error (xi_ctors i) j = Some c ->
  ctor_name G (kn (xi_name i) m) j = Some (canon_name (xk_name c)).
Proof.
  intros hi hp hc.
  destruct (lookup_ind i m hi hp) as (d & hl & mb & b & hg & hb & _ & m' & b' & -> & _ & _ & _ & _ & hb' & _ & hcs).
  destruct hg as (_ & env & uctx & hu & m0 & b0 & [= <-] & _ & _ & _ & hb0 & _ & _ & _ & _ & _ & _ & hcs0).
  rewrite hb in hb0. injection hb0 as <-.
  destruct (Forall2_nth_l _ _ _ _ _ hcs0 hc) as (cb & hcb & (hn & _)).
  destruct (Forall2_nth_l _ _ _ _ _ hcs hcb) as (cb' & hcb' & (hn' & _)).
  unfold ctor_name. rewrite hl, hb'. rewrite hcb'.
  cbn. rewrite hn', hn. reflexivity.
Qed.

(** The kind of a quotient primitive is the one its name says. *)
Lemma quot_kind_named q : In (XDQuot q) ds -> quot_kind_of (xq_name q) = Some (xq_kind q).
Proof. intros hq. pose proof (Hds _ hq) as (hn & _). rewrite hn. now destruct (xq_kind q). Qed.

Lemma lookup_qprim q m : In (XDQuot q) ds -> Pres (kn (xq_name q) m) ->
  exists d, lookup G (kn (xq_name q) m) = Some d /\ normed_qprim q m d.
Proof.
  intros hq hp. apply in_map_iff in hp as ([k d] & e & hin). cbn in e. subst k.
  exists d. split; [exact (In_lookup _ _ _ HNnd hin)|].
  destruct (HNd _ _ hin) as [(c & m' & hc & e & _)|[(i & m' & hi & e & _)|[(i & r & m' & _ & e & _)|
    [(i & c0 & m' & _ & _ & e & _)|[(q' & m' & hq' & e & hn)|(q' & m' & _ & e & _)]]]]];
    [apply kn_inj in e as [e _]|apply kn_inj in e as [e _]|exfalso; exact (kn_kn_rec _ _ _ _ e)|
     exfalso; exact (cert_kn _ _ _ _ (eq_sym e))|apply kn_inj in e as [e <-]|
     exfalso; exact (qcert_kn _ _ _ (eq_sym e))].
  - exfalso. pose proof (same_decl _ _ hq hc e). discriminate.
  - exfalso. pose proof (same_decl _ _ hq hi e). discriminate.
  - assert (XDQuot q = XDQuot q') as [= <-]; [|exact hn]. now apply same_decl.
Qed.

Lemma lookup_qcert q m : In (XDQuot q) ds -> Pres (quot_cert_of (kn (xq_name q) m)) ->
  exists d, lookup G (quot_cert_of (kn (xq_name q) m)) = Some d /\ normed_qcert q m d.
Proof.
  intros hq hp. apply in_map_iff in hp as ([k d] & e & hin). cbn in e. subst k.
  exists d. split; [exact (In_lookup _ _ _ HNnd hin)|].
  destruct (HNd _ _ hin) as [(c & m' & hc & e & _)|[(i & m' & hi & e & _)|[(i & r & m' & _ & e & _)|
    [(i & c0 & m' & _ & _ & e & _)|[(q' & m' & hq' & e & _)|(q' & m' & hq' & e & hn)]]]]];
    [exfalso; exact (qcert_kn _ _ _ e)|exfalso; exact (qcert_kn _ _ _ e)|exfalso;
      exact (qcert_kn_rec _ _ _ e)|
     exfalso; exact (qcert_cert _ _ _ e)|exfalso; exact (qcert_kn _ _ _ e)|apply qcert_inj in e as [e <-]].
  assert (XDQuot q = XDQuot q') as [= <-]; [|exact hn]. now apply same_decl.
Qed.

Lemma HGq q m : In (XDQuot q) ds -> Pres (kn (xq_name q) m) ->
  N.shiftr m (N.of_nat (List.length (xq_univs q))) = 0%N ->
  univ_arity G false (kn (xq_name q) m) m = Some (List.length (xq_univs q)).
Proof.
  intros hq hp hm. destruct (lookup_qprim q m hq hp) as (d & hl & _ & (env & uctx & hu & hdu) & _ & hd).
  destruct (uctx_at _ _ _ _ hu) as (cs & -> & _). unfold univ_arity. rewrite hl.
  destruct d as [c|mb]; [|contradiction]. cbn [is_ind_decl Bool.eqb].
  rewrite hdu. unfold quot_univs. destruct (N.eqb m 0); cbn; rewrite length_map; f_equal; now apply arity_mask.
Qed.

Lemma read_normed ns m env uctx ce e t T x :
  universe_context ns m = IOk (env, uctx) -> cenv_at ns m = Some ce ->
  core_e e -> canon_expr ce e = Some x -> tr (symbol_table ds) env e = IOk t ->
  plainb t = true -> plainb T = true -> erase_relevance T = erase_relevance t -> Forall Pres (term_refs T) ->
  lean_of_term G (bea ns m) (norm_term T) = Some (contract_x H x).
Proof.
  intros hu hce hcore hx ht hpt hpT he hpr.
  assert (hpr' : Forall Pres (term_refs t)) by (rewrite <- term_refs_erase, <- he, term_refs_erase; exact hpr).
  unfold norm_term. rewrite erase_pinvert_plain, strip_casts_plain by exact hpT.
  apply (read_contract ds Hcn G (bea ns m) Pres HGk T x (plain_qplain _ hpT)).
  - apply (refs_erase ds Pres T hpT). rewrite he.
    apply (refs_erase ds Pres t hpt). exact (tr_refs ds Pres env e t hcore ht hpr').
  - rewrite <- read_erase_plain, he, read_erase_plain by assumption.
    exact (read_tr ds G Pres HGc HGi HGk HGr HGq _ _ _ _ _ _ _ _ hu hce hcore ht hpr' hx).
Qed.

(** The same for an annotation of what [tr] writes, with projections. *)
Lemma read_normed_ann ns m env uctx ce e t T x :
  universe_context ns m = IOk (env, uctx) -> cenv_at ns m = Some ce ->
  canon_expr ce e = Some x -> tr (symbol_table ds) env e = IOk t -> ann t T -> Forall Pres (term_refs T) ->
  lean_of_term G (bea ns m) (norm_term T) = Some (contract_x H x).
Proof.
  intros hu hce hx ht ha hpr. pose proof (ann_qplain _ _ ha) as hq.
  destruct (sc_qplain _ hq) as (hq' & _ & hread). unfold norm_term.
  apply (read_contract ds Hcn G (bea ns m) Pres HGk _ x hq').
  - apply (sc_refs ds Pres _ hq). exact (ann_refs_ok ds Pres env e t T ht ha hpr).
  - rewrite hread.
    exact (read_ann ds G Pres HGc HGi HGk HGr HGq _ _ _ _ _ _ _ _ _ hu hce ht ha hpr hx).
Qed.

Lemma canon_term_eq ce e x : canon_expr ce e = Some x -> canon_term H ce e = Some (contract_x H x).
Proof. intros h. unfold canon_term. now rewrite h. Qed.

(** The normal form at a mask of the declaration's: exists. *)
Lemma canon_some ns m ce0 ce e : cenv_at ns 0 = Some ce0 -> cenv_at ns m = Some ce ->
  canon_expr ce0 e <> None -> exists x, canon_expr ce e = Some x.
Proof.
  intros h0 h h1. destruct (canon_expr ce e) as [x|] eqn:hx; [now exists x|].
  exfalso. exact (canon_expr_mask ns 0 m ce0 ce e h0 h h1 hx).
Qed.

(** A translated constructor type reads as the input, and is closed. *)
Lemma ctor_conds i m env uctx c t cty : In (XDInd i) ds -> In c (xi_ctors i) ->
  N.shiftr m (N.of_nat (List.length (xi_univs i))) = 0%N ->
  universe_context (xi_univs i) m = IOk (env, uctx) ->
  tr (symbol_table ds) env (xk_type c) = IOk t -> plainb t = true -> plainb cty = true ->
  erase_relevance cty = erase_relevance t -> Forall Pres (term_refs cty) ->
  exists ce tx, cenv_at (xi_univs i) m = Some ce /\ canon_expr ce (xk_type c) = Some tx /\
    lean_of_term G (bea (xi_univs i) m) cty = Some tx /\ refs_ok ds Pres cty /\ pclosed 0 cty = true.
Proof.
  intros hi hc hm hu ht hpt hpcb hecb hprc.
  pose proof (proj1 (Forall_forall _ _) (Hctor i hi) c hc) as hcl.
  pose proof (proj1 (Forall_forall _ _) (proj2 (HcoreI i hi)) c hc) as hcore.
  assert (hprt : Forall Pres (term_refs t)) by (rewrite <- term_refs_erase, <- hecb, term_refs_erase;
    exact hprc).
  destruct (canon_x_parts _ _ Hcanon) as (xs0 & ho & _ & _).
  apply omap_Forall2 in ho. destruct (Forall2_In_l _ _ _ _ ho hi) as (y0 & _ & hy0).
  cbn [canon_decl_at] in hy0. destruct (cenv_at (xi_univs i) 0) as [ce0|] eqn:hce0; [|discriminate].
  destruct (canon_term H ce0 (xi_type i)) as [ty0|]; [|discriminate].
  destruct (pi_names (xi_nparams i) ty0) as [ps|]; [|discriminate].
  destruct (omap (canon_ctor H ce0 ps) (xi_ctors i)) as [cs1|] eqn:hcs1; [|discriminate].
  apply omap_Forall2 in hcs1. destruct (Forall2_In_l _ _ _ _ hcs1 hc) as (xc & _ & e).
  unfold canon_ctor, canon_term in e. destruct (canon_expr ce0 (xk_type c)) as [x0|] eqn:hx0; [|discriminate].
  destruct (cenv_at_mask _ _ _ hce0 hm) as [ce hce].
  destruct (canon_some _ _ _ _ (xk_type c) hce0 hce ltac:(congruence)) as (tx & htx).
  assert (hread : lean_of_term G (bea (xi_univs i) m) cty = Some tx).
  { rewrite <- read_erase_plain, hecb, read_erase_plain by assumption.
    exact (read_tr ds G Pres HGc HGi HGk HGr HGq _ _ _ _ _ _ _ _ hu hce hcore ht hprt htx). }
  assert (hrefs : refs_ok ds Pres cty).
  { apply (refs_erase ds Pres _ hpcb). rewrite hecb. apply (refs_erase ds Pres t hpt).
    exact (tr_refs ds Pres env _ t hcore ht hprt). }
  exists ce, tx. split; [exact hce|]. split; [exact htx|]. split; [exact hread|]. split; [exact hrefs|].
  rewrite <- (shape_erase _ 0 hpcb), hecb, (shape_erase _ 0 hpt). exact (tr_shape _ _ _ _ 0 ht hcl).
Qed.

Lemma decl_keys_nodup : NoDup (map (fun d => name_key (canon_name (xdecl_name d))) ds).
Proof.
  pose proof (canon_x_names_nodup _ _ Hcanon) as h.
  replace (map (fun d => name_key (canon_name (xdecl_name d))) ds) with
    (map (fun s => (MPfile [], s) : kername) (map (fun d => render_name (canon_name (xdecl_name d))) ds))
    by (rewrite map_map; reflexivity).
  clear -h. induction h as [|x l hx _ ih]; cbn; constructor; [|exact ih].
  intros hin. apply in_map_iff in hin as (y & e & hy). injection e as ->. contradiction.
Qed.

Lemma ri_find d : In d ds -> KernameMap.find (name_key (canon_name (xdecl_name d))) (ri_decls (raw_input_of ds)) = Some d.
Proof.
  intros hd. destruct (KernameMap.find _ _) as [d'|] eqn:hf.
  - apply ri_decls_find in hf as [hd' e]. f_equal. symmetry. apply (canon_x_inj ds xs d d' Hcanon hd hd').
    now apply name_key_inj.
  - exfalso. revert hf. cbn [ri_decls raw_input_of]. generalize (KernameMap.empty xdecl) as m0.
    assert (hs : forall l m0 k, KernameMap.find k m0 <> None ->
      KernameMap.find k (fold_left (fun m d => KernameMap.add (name_key (canon_name (xdecl_name d))) d m) l m0) <> None).
    { induction l as [|a l ih]; intros m0 k h; [exact h|]. cbn [fold_left]. apply ih.
      rewrite KernameMapFact.F.add_o. destruct KernameMapFact.F.eq_dec; easy. }
    clear -hd hs. induction ds as [|a l ih]; [destruct hd|]. intros m0. cbn [fold_left]. destruct hd as [<-|hd].
    + apply hs. rewrite KernameMapFact.F.add_o. destruct KernameMapFact.F.eq_dec as [_|ne]; [discriminate|].
      exfalso. apply ne. apply KernameMap.E.eq_refl.
    + now apply ih.
Qed.

Lemma names_at_const c : In (XDConst c) ds -> names_at G (kn (xc_name c) 0) false = Some (map canon_name (xc_univs c)).
Proof.
  intros hc. destruct (lookup_const c 0 hc (pres0 _ hc)) as (d & hl & d0 & hg & -> & _).
  destruct hg as (_ & env & uctx & hu & cb & -> & hcu & _). destruct (uctx0 _ _ _ hu) as (cs & -> & _).
  unfold names_at. rewrite hl.
  cbn [ExportJsonEnv.canon_decl map_decl_terms is_ind_decl Bool.eqb decl_universes ExportJsonEnv.canon_cst
    map_cst_terms Env.cst_universes]. rewrite hcu. unfold uplain.
  destruct (_ && _); cbn [plain_universes canon_univdecl univ_names];
  clear; induction (xc_univs c) as [|n ns ih]; try reflexivity; cbn [map omap]; rewrite ih; reflexivity.
Qed.

Lemma names_at_ind i : In (XDInd i) ds -> names_at G (kn (xi_name i) 0) true = Some (map canon_name (xi_univs i)).
Proof.
  intros hi. destruct (lookup_ind i 0 hi (pres0 _ hi)) as (d & hl & mb & b & hg & hb & _ & m' & b' & -> & _ & _ & hu' & _).
  destruct hg as (_ & env & uctx & hu & m0 & b0 & [= <-] & _ & _ & _ & _ & hmu & _).
  destruct (uctx0 _ _ _ hu) as (cs & -> & _).
  unfold names_at. rewrite hl. cbn [is_ind_decl Bool.eqb decl_universes]. rewrite hu', hmu. unfold uplain.
  destruct (_ && _); cbn [plain_universes canon_univdecl univ_names];
  clear; induction (xi_univs i) as [|n ns ih]; try reflexivity; cbn [map omap]; rewrite ih; reflexivity.
Qed.

Lemma cenv_unique ns m ce : cenv_at ns m = Some ce -> names_unique (map canon_name ns) = true.
Proof.
  unfold cenv_at. destruct (_ || _) eqn:hb; [discriminate|]. intros _.
  apply orb_false_iff in hb as [_ hb]. now apply negb_false_iff in hb.
Qed.

Lemma unmasked_ce ns m ce : cenv_at ns m = Some ce -> unmasked (bea ns m) = ce_canon ce.
Proof. intros h. apply cenv_at_eq in h as ->. cbn. apply unmasked_bea. Qed.

(** The entry of a constant, at its mask: read back at mask 0, compared
    with the input at another mask. *)
Lemma back_entry_const k d :
  In (k, d) (Env.declarations N) -> (exists c m, In (XDConst c) ds /\ k = kn (xc_name c) m /\ normed_const c m d) ->
  exists c m y, In (XDConst c) ds /\ k = kn (xc_name c) m /\ canon_decl_at H m (XDConst c) = Some y /\
    forall st, back_entry (raw_input_of ds) G st (k, d) = inr (if N.eqb m 0 then add_decl st y else st).
Proof.
  intros hin (c & m & hc & -> & d0 & hg & -> & hpr).
  pose proof hg as (hm & env & uctx & hu & cb & -> & hcu & (ty & hty & _ & haT) & hbody).
  destruct (uctx_at _ _ _ _ hu) as (cs & -> & hcs & henv).
  cbn [decl_refs] in hpr. apply Forall_app_inv in hpr as [hprT hprB].
  destruct (canon_x_parts _ _ Hcanon) as (xs0 & ho & _ & _).
  apply omap_Forall2 in ho. destruct (Forall2_In_l _ _ _ _ ho hc) as (y0 & _ & hy0).
  cbn [canon_decl_at] in hy0. destruct (cenv_at (xc_univs c) 0) as [ce0|] eqn:hce0; [|discriminate].
  destruct (cenv_at_mask _ _ _ hce0 hm) as [ce hce].
  unfold canon_term in hy0. destruct (canon_expr ce0 (xc_type c)) as [ty0|] eqn:hty0; [|discriminate].
  destruct (canon_some _ _ _ _ (xc_type c) hce0 hce ltac:(congruence)) as (tyx & htyx).
  assert (hbx : exists bx, (match xc_body c with
      | Some b => match canon_term H ce b with Some b' => Some (Some b') | None => None end
      | None => Some None end) = Some bx /\
      match xc_body c, bx with Some b, Some b' => exists b0, canon_expr ce b = Some b0 /\ b' = contract_x H b0
        | None, None => True | _, _ => False end).
  { destruct (xc_body c) as [b|]; [|now exists None]. cbn [option_map] in hy0.
    destruct (canon_expr ce0 b) eqn:hb0; [|discriminate].
    destruct (canon_some _ _ _ _ b hce0 hce ltac:(congruence)) as (b0 & hb0').
    exists (Some (contract_x H b0)). unfold canon_term. rewrite hb0'. split; [reflexivity|]. now exists b0. }
  destruct hbx as (bx & hbx1 & hbx2).
  set (x0 := {| xc_name := canon_name (xc_name c); xc_univs := ce_canon ce; xc_type := contract_x H tyx; xc_body := bx;
                xc_theorem := false; xc_irreducible := false; xc_opaque := false; xc_hints := match bx with Some _ => HRegular 0 | None => HOpaque end  |}).
  assert (hy : canon_decl_at H m (XDConst c) = Some (XDConst x0)).
  { cbn [canon_decl_at]. rewrite hce. unfold canon_term at 1. rewrite htyx. cbn [option_map]. rewrite hbx1. reflexivity. }
  exists c, m, (XDConst x0). split; [exact hc|]. split; [reflexivity|]. split; [exact hy|].
  intros st. unfold back_entry. rewrite is_quot_cert_kn, is_ctor_params_cert_kn, decode_kn_kn. cbn [need check negb andb].
  rewrite (Hquot _ hc : is_quot_primitive_name (xc_name c) = false).
  cbn [ExportJsonEnv.canon_decl map_decl_terms is_ind_decl ri_heads raw_input_of].
  rewrite (names_at_const c hc). cbn [need check]. rewrite (cenv_unique _ _ _ hce). cbn [check].
  change {| be_names := map canon_name (xc_univs c); be_mask := m |} with (bea (xc_univs c) m).
  assert (hbc : back_const G (bea (xc_univs c) m) (kn (xc_name c) m)
      (ExportJsonEnv.canon_cst (map_cst_terms norm_term cb)) = Some x0).
  { unfold back_const. rewrite decode_kn_kn. cbn [be_mask bea]. rewrite N.eqb_refl. cbn [negb orb].
    cbn [ExportJsonEnv.canon_cst map_cst_terms Env.cst_universes Env.cst_type Env.cst_body]. rewrite hcu, univs_ok_uplain
      by assumption.
    cbn [negb]. rewrite (read_normed_ann _ _ env _ ce (xc_type c) ty _ tyx hu hce htyx hty haT hprT).
    assert (hb : match option_map norm_term (Env.cst_body cb) with
        | Some b => match lean_of_term G (bea (xc_univs c) m) b with Some b' => Some (Some b') | None => None end
        | None => Some None end = Some bx).
    { destruct (xc_body c) as [e|] eqn:hxb, (Env.cst_body cb) as [b'|], bx as [bx'|]; try contradiction; cbn.
      - destruct hbody as (b & hb & _ & hab). destruct hbx2 as (b0 & hb0 & ->).
        now rewrite (read_normed_ann _ _ env _ ce e b _ b0 hu hce hb0 hb hab hprB).
      - reflexivity. }
    rewrite hb. subst x0. f_equal. f_equal. exact (unmasked_ce _ _ _ hce). }
  rewrite hbc. cbn [need check].
  assert (hcan : canon_decl_at H 0 (XDConst x0) = Some (XDConst x0)).
  { apply (canon_decl_idem_at H H m (XDConst c) (XDConst x0)); [intros k; reflexivity| |exact hy].
    cbn; repeat constructor; intros []. }
  assert (his : is_canon (heads_of ds) (XDConst x0) = true).
  { unfold is_canon. rewrite hcan. apply xdecl_eqb_eq. reflexivity. }
  rewrite his. destruct (N.eqb m 0); [reflexivity|].
  pose proof (ri_find (XDConst c) hc) as hf. cbn [xdecl_name] in hf. cbn [check]. rewrite hf. cbn [need check].
  unfold same_at. rewrite hcan, hy.
  replace (xdecl_eqb (XDConst x0) (XDConst x0)) with true; [reflexivity|]. symmetry. now apply xdecl_eqb_eq.
Qed.

(** *** The certificates of [N] *)

Lemma N_cert k d : In (k, d) (Env.declarations N) -> is_ctor_params_cert k = true ->
  exists i c m, In (XDInd i) ds /\ In c (xi_ctors i) /\ k = ctor_params_name (xk_name c) m /\
  normed_cert i c m d.
Proof.
  intros hin hk.
  destruct (HNd _ _ hin) as [(c & m & _ & -> & _)|[(i & m & _ & -> & _)|[(i & r & m & _ & -> & _)|
    [h|[(q & m & _ & -> & _)|(q & m & _ & -> & _)]]]]];
    [rewrite is_ctor_params_cert_kn in hk; discriminate hk|rewrite is_ctor_params_cert_kn in hk;
      discriminate hk|
     discriminate hk|exact h|rewrite is_ctor_params_cert_kn in hk; discriminate hk|discriminate hk].
Qed.

Lemma ctor_in_names i c : In (XDInd i) ds -> In c (xi_ctors i) -> In (xk_name c) (all_names ds).
Proof.
  intros hi hc. rewrite LeanNormProps.all_names_flat. apply in_flat_map. exists (XDInd i). split; [exact hi|].
  exact (ctor_name_in i c hc).
Qed.

(** Constructors of one rendering are one. *)
Lemma ctor_show_inj i c i' c' : In (XDInd i) ds -> In c (xi_ctors i) -> In (XDInd i') ds ->
  In c' (xi_ctors i') ->
  show_name (xk_name c) = show_name (xk_name c') -> xk_name c = xk_name c'.
Proof.
  intros hi hc hi' hc' e.
  apply (NoDup_map_in_inj _ _ _ _ Hcn (ctor_in_names i c hi hc) (ctor_in_names i' c' hi' hc')).
  unfold canon_name. now rewrite e.
Qed.

Lemma cert_at_N i c m k d : In (XDInd i) ds -> In c (xi_ctors i) -> In (k, d) (Env.declarations N) ->
  cert_at (cert_key (show_name (xk_name c)) m) (k, d) = true -> k = ctor_params_name (xk_name c) m.
Proof.
  intros hi hc hin h. unfold cert_at in h. cbn [fst] in h. apply andb_prop in h as [hk h].
  destruct (N_cert k d hin hk) as (i' & c' & m' & hi' & hc' & -> & _).
  rewrite decode_cert_name in h. apply kername_eqb_eq, cert_key_inj in h as [e <-].
  now rewrite (ctor_show_inj i' c' i c hi' hc' hi hc e).
Qed.

Lemma filter_key {A} (f : kername * A -> bool) (L : list (kername * A)) k :
  NoDup (map fst L) -> (forall kd, In kd L -> f kd = true -> fst kd = k) ->
  (forall d, In (k, d) L -> f (k, d) = true) ->
  filter f L = match find (fun kd => Kername.eqb (fst kd) k) L with Some kd => [kd] | None => [] end.
Proof.
  induction L as [|[k' d'] L ih]; intros hnd h1 h2; [reflexivity|]. inversion hnd as [|? ? hn hnd']; subst.
  cbn [filter find fst].
  assert (ih' : filter f L = match find (fun kd => Kername.eqb (fst kd) k) L with Some kd => [kd] | None =>
    [] end)
    by (apply ih; [exact hnd'|intros kd hkd; apply h1; now right|intros d hd; apply h2; now right]).
  destruct (Kername.eqb k' k) eqn:e.
  - apply kername_eqb_eq in e. subst k'. rewrite (h2 d' (or_introl eq_refl)). f_equal. rewrite ih'.
    destruct (find (fun kd => Kername.eqb (fst kd) k) L) as [[k'' d'']|] eqn:hf; [|reflexivity].
    apply find_some in hf as [hin he]. cbn [fst] in he. apply kername_eqb_eq in he. subst k''. exfalso.
    apply hn. cbn. now apply (in_map fst _ (k, d'')).
  - destruct (f (k', d')) eqn:hf; [|exact ih']. exfalso. pose proof (h1 _ (or_introl eq_refl) hf) as e'.
    cbn in e'. subst k'. now rewrite kername_eqb_refl in e.
Qed.

(** The certificate of [c] at [m] is found when it is in [N], and none
    otherwise. *)
Lemma find_cert i c m : In (XDInd i) ds -> In c (xi_ctors i) ->
  find_ctor_params G m (show_name (xk_name c)) =
  match find (fun kd => Kername.eqb (fst kd) (ctor_params_name (xk_name c) m)) (List.rev (Env.declarations
    N)) with
  | Some (_, Env.ConstantDecl cb) => Some (Some cb)
  | Some (_, Env.InductiveDecl _) => None
  | None => Some None
  end.
Proof.
  intros hi hc. rewrite find_ctor_params_bucket, certs_bucket.
  rewrite (filter_key _ _ (ctor_params_name (xk_name c) m)).
  - destruct find as [[k [cb|mb]]|]; reflexivity.
  - rewrite map_rev. apply NoDup_rev. exact HNnd.
  - intros [k d] hkd h. apply in_rev in hkd. exact (cert_at_N i c m k d hi hc hkd h).
  - intros d _. unfold cert_at. cbn [fst]. rewrite is_ctor_params_cert_name, decode_cert_name. cbn.
    apply kername_eqb_refl.
Qed.

Lemma find_rev_key (L : list (kername * Env.global_decl)) k d : NoDup (map fst L) -> In (k, d) L ->
  find (fun kd => Kername.eqb (fst kd) k) (List.rev L) = Some (k, d).
Proof.
  intros hnd hin. destruct (find (fun kd => Kername.eqb (fst kd) k) (List.rev L)) as [[k' d']|] eqn:hf.
  - apply find_some in hf as [hin' he]. cbn in he. apply kername_eqb_eq in he. subst k'. apply in_rev in hin'.
    f_equal. exact (NoDup_map_in_inj fst L (k, d') (k, d) hnd hin' hin eq_refl).
  - exfalso. pose proof (find_none _ _ hf (k, d) (proj1 (in_rev _ _) hin)) as h. cbn in h.
    now rewrite kername_eqb_refl in h.
Qed.

Lemma find_rev_none (L : list (kername * Env.global_decl)) k : ~ In k (map fst L) ->
  find (fun kd => Kername.eqb (fst kd) k) (List.rev L) = None.
Proof.
  intros hn. destruct (find (fun kd => Kername.eqb (fst kd) k) (List.rev L)) as [[k' d']|] eqn:hf;
    [|reflexivity].
  apply find_some in hf as [hin he]. cbn in he. apply kername_eqb_eq in he. subst k'. apply in_rev in hin.
  exfalso. apply hn. now apply (in_map fst _ (k, d')).
Qed.

(** *** The constructors of a block, read *)

Lemma cert_of i c m : In (XDInd i) ds -> In c (xi_ctors i) -> Pres (ctor_params_name (xk_name c) m) ->
  exists dc d0, In (ctor_params_name (xk_name c) m, dc) (Env.declarations N) /\ good_cert ds i c m d0 /\
    dc = ExportJsonEnv.canon_decl (map_decl_terms norm_term d0) /\ Forall Pres (decl_refs d0).
Proof.
  intros hi hc hp. apply in_map_iff in hp as ([k dc] & e & hin). cbn in e. subst k.
  destruct (N_cert _ _ hin (is_ctor_params_cert_name _ _)) as (i' & c' & m' & hi' & hc' & e & d0 & hg & -> &
    hr & _).
  apply cert_inj in e as [e <-]. pose proof (ctor_same_owner ds Hnm i i' c c' hi hi' hc hc' e) as <-.
  assert (c' = c) as -> by exact (NoDup_map_in_inj _ _ _ _ (ctor_names_nodup ds Hnm i hi) hc' hc (eq_sym e)).
  exists (ExportJsonEnv.canon_decl (map_decl_terms norm_term d0)), d0. now repeat split.
Qed.

Lemma Forall2_firstn {A B} (R : A -> B -> Prop) n l l' : Forall2 R l l' ->
  Forall2 R (firstn n l) (firstn n l').
Proof. intros h. induction h as [|x y l l' hxy _ ih] in n |- *; destruct n; cbn; constructor; auto. Qed.

(** Terms equal up to relevance have parameters equal up to relevance. *)
Lemma params_erase n t t' : er t = er t' -> map er_decl (params_of n t) = map er_decl (params_of n t').
Proof.
  intros e. unfold params_of. rewrite <- !firstn_map. f_equal. pose proof (products_erase t) as h1.
  pose proof (products_erase t') as h2. rewrite e in h1. rewrite h1 in h2. now injection h2 as ->.
Qed.

Lemma erase_prods Q v : er (prods Q v) = prods (map er_decl Q) (er v).
Proof.
  induction Q as [|q Q ih]; [reflexivity|]. cbn [prods fold_right map erase_relevance]. fold (prods Q v).
  fold (prods (map er_decl Q) (er v)). now rewrite ih.
Qed.

Lemma erase_lambdas Q v : er (lambdas Q v) = lambdas (map er_decl Q) (er v).
Proof.
  induction Q as [|q Q ih]; [reflexivity|]. cbn [lambdas fold_right map erase_relevance]. fold (lambdas Q v).
  fold (lambdas (map er_decl Q) (er v)). now rewrite ih.
Qed.

Lemma refs_prods_dom (P : kername -> Prop) Q v : Forall P (term_refs (prods Q v)) ->
  Forall (fun q => Forall P (term_refs (decl_type q))) Q.
Proof.
  induction Q as [|q Q ih]; [constructor|]. cbn [prods fold_right term_refs]. fold (prods Q v).
  intros h. apply Forall_app in h as [h1 h2]. constructor; [exact h1|exact (ih h2)].
Qed.

Lemma refs_lambdas_dom (P : kername -> Prop) Q v : Forall P (term_refs (lambdas Q v)) ->
  Forall (fun q => Forall P (term_refs (decl_type q))) Q.
Proof.
  induction Q as [|q Q ih]; [constructor|]. cbn [lambdas fold_right term_refs]. fold (lambdas Q v).
  intros h. apply Forall_app in h as [h1 h2]. constructor; [exact h1|exact (ih h2)].
Qed.

Lemma Forall_er_refs (P : kername -> Prop) (Q Q' : Env.context) : map er_decl Q = map er_decl Q' ->
  Forall (fun q => Forall P (term_refs (decl_type q))) Q ->
  Forall (fun q => Forall P (term_refs (decl_type q))) Q'.
Proof.
  intros e h. induction Q as [|q Q ih] in Q', e, h |- *; destruct Q' as [|q' Q']; try discriminate;
    [constructor|].
  cbn [map] in e. assert (e2 : map er_decl Q = map er_decl Q') by exact (f_equal (@tl _) e).
  assert (e1 : er (decl_type q) = er (decl_type q'))
    by exact (f_equal (fun l => match l with d :: _ => decl_type d | [] => tRel 0 end) e).
  inversion h as [|? ? hq hQ]; subst. constructor; [|exact (ih Q' e2 hQ)].
  rewrite <- term_refs_erase, <- e1, term_refs_erase. exact hq.
Qed.

Lemma cert_binders_dom (P : term -> Prop) ps cps : List.length ps = List.length cps ->
  Forall (fun d => P (decl_type d)) (cert_binders ps cps) -> Forall (fun d => P (decl_type d)) cps.
Proof.
  unfold cert_binders. induction ps as [|p ps ih] in cps |- *; destruct cps as [|q cps]; try discriminate;
    [constructor|]. intros e h. inversion h; subst. constructor; [exact H1|].
    apply ih; [now injection e|exact H2].
Qed.

Lemma cert_binders_length ps cps : List.length ps = List.length cps ->
  List.length (cert_binders ps cps) = List.length ps.
Proof. intros e. unfold cert_binders. rewrite length_map, length_combine. lia. Qed.

Lemma nth_cert_binders ps cps j p q : nth_error ps j = Some p -> nth_error cps j = Some q ->
  nth_error (cert_binders ps cps) j = Some (vass (decl_name p) (decl_type q)).
Proof.
  unfold cert_binders. induction ps as [|p0 ps ih] in cps, j |- *; destruct cps as [|q0 cps]; destruct j;
    cbn; try discriminate; [now intros [= <-] [= <-]|apply ih].
Qed.

Lemma nth_pclosed_ctx d Q j q : pclosed_ctx d Q = true -> nth_error Q j = Some q ->
  pclosed (d + j) (decl_type q) = true.
Proof.
  induction Q as [|q0 Q ih] in d, j |- *; destruct j; cbn [pclosed_ctx nth_error]; try discriminate;
    intros h e; apply andb_prop in h as [h1 h2].
  - injection e as <-. now rewrite Nat.add_0_r.
  - replace (d + S j) with (S d + j) by lia. exact (ih (S d) j h2 e).
Qed.

Lemma same_reads_of G0 be (P Q : Env.context) : List.length P = List.length Q ->
  (forall j p q, nth_error P j = Some p -> nth_error Q j = Some q ->
     lean_of_term G0 be (decl_type p) = lean_of_term G0 be (decl_type q)) ->
  same_reads G0 be P Q.
Proof.
  induction P as [|p P ih] in Q |- *; destruct Q as [|q Q]; try discriminate; [easy|]. intros e h. split.
  - exact (h 0 p q eq_refl eq_refl).
  - apply ih; [now injection e|]. intros j p' q' hp hq. exact (h (S j) p' q' hp hq).
Qed.

Lemma read_prods_dom G0 be Q v x : lean_of_term G0 be (prods Q v) = Some x ->
  forall j q, nth_error Q j = Some q -> exists y, lean_of_term G0 be (decl_type q) = Some y.
Proof.
  induction Q as [|q0 Q ih] in x |- *; intros h j q hq; destruct j; try discriminate.
  - injection hq as <-. cbn [prods fold_right lean_of_term] in h.
    destruct (lean_of_term G0 be (decl_type q0)) as [a|]; [now exists a|discriminate].
  - cbn [prods fold_right lean_of_term option_map] in h. fold (prods Q v) in h.
    destruct (lean_of_term G0 be (decl_type q0)); [|discriminate].
    destruct (lean_of_term G0 be (prods Q v)) as [b0|] eqn:hb; [|discriminate].
    exact (ih b0 eq_refl j q hq).
Qed.

Lemma univs_eqb_refl u : univs_eqb u u = true.
Proof.
  destruct u as [|[ns cs]]; [reflexivity|]. cbn [univs_eqb]. rewrite Nat.eqb_refl. cbn [andb].
  rewrite andb_true_iff. split.
  - induction ns as [|n ns ih]; [reflexivity|]. cbn. rewrite ih, andb_true_r. destruct n; cbn; [reflexivity|].
    apply string_eqb_refl.
  - apply UnivConstraintSet.equal_spec. reflexivity.
Qed.

Section CtorRead.
Variables (i : xind) (m : BinNums.N) (env : uenv) (uctx : universes_decl).
Variable (m' : Env.mutual_inductive_body) (b b' : Env.one_inductive_body).
Hypothesis Hi : In (XDInd i) ds.
Hypothesis Hm : N.shiftr m (N.of_nat (List.length (xi_univs i))) = 0%N.
Hypothesis Hu : universe_context (xi_univs i) m = IOk (env, uctx).
Hypothesis HpA : plainb (Env.ind_type b) = true.
Variable ty : term.
Hypothesis Hty : tr (symbol_table ds) env (xi_type i) = IOk ty.
Hypothesis HeA : erase_relevance (Env.ind_type b) = erase_relevance ty.
Hypothesis Hlen : List.length (fst (products (Env.ind_type b))) = xi_nparams i + xi_nindices i.
Hypothesis Hnp' : Env.ind_npars m' = xi_nparams i.
Hypothesis Hu' : Env.ind_universes m' = canon_univdecl (uplain (xi_name i) m uctx).
Hypothesis Hty' : Env.ind_type b' = norm_term (Env.ind_type b).

Local Abbreviation np := (xi_nparams i).
Local Abbreviation K := (kn (xi_name i) m).
Local Abbreviation U := (own_instance_of uctx).
Local Abbreviation PA := (params_of (xi_nparams i) (Env.ind_type b)).
Local Abbreviation be := (bea (xi_univs i) m).
Local Abbreviation S := (tInd (ind (kn (xi_name i) m)) (own_instance_of uctx)).

Definition ctor_clause (cb cb' : Env.constructor_body) : Prop :=
  forall Q v, Env.cstr_type cb = prods Q v -> plainb v = true -> pclosed (List.length Q) v = true ->
    exists Q' w, Env.cstr_type cb' = prods Q' w /\ map decl_name Q' = map decl_name Q /\
      norm_term (subst [S] (List.length Q) w) = norm_term v /\
      List.length (fst (products w)) = List.length (fst (products v)) /\
      (Forall (fun q => plainb (decl_type q) = true) Q -> pclosed_ctx 0 Q = true ->
       named_ctx S 0 Q' = map (vass_map norm_term) Q).

Lemma PA_length : List.length PA = np.
Proof. unfold params_of. rewrite length_firstn. clear -Hlen. lia. Qed.

Lemma PA_plain : Forall (fun d => plainb (decl_type d) = true) PA.
Proof. unfold params_of. apply Forall_firstn. exact (proj1 (plain_products _ HpA)). Qed.

(** The block that [back_ctor] puts in place of its variable. *)
Lemma own_ind_eq : own_ind be K = S.
Proof.
  destruct (uctx_at _ _ _ _ Hu) as (cs & -> & _). unfold own_ind, own_instance. cbn [own_instance_of].
  now rewrite unmasked_bea, !length_map.
Qed.

(** A constructor, translated, split at its parameters. *)
Lemma ctor_split c cb : In c (xi_ctors i) ->
  good_ctor ds env PA (Pres (ctor_params_name (xk_name c) m)) c cb ->
  exists t cty u, tr (symbol_table ds) env (xk_type c) = IOk t /\ plainb t = true /\ plainb cty = true /\
    erase_relevance cty = erase_relevance t /\ cty = prods (params_of np cty) u /\
    List.length (params_of np cty) = np /\ Env.cstr_type cb = prods PA u /\
    List.length (fst (products u)) = xk_nfields c /\
    (Pres (ctor_params_name (xk_name c) m) \/ Forall2 (fun p q => decl_type p = decl_type q) PA (params_of
      np cty)).
Proof.
  clear Hm Hnp'.
  intros hc (_ & _ & _ & _ & hprods & _ & t & cty & ht & hpt & hpc & hec & hR & hcd).
  destruct (rename_spec _ _ _ hR) as (u & ecty & elen & eR). rewrite PA_length in ecty, elen, hcd.
  exists t, cty, u. do 7 (split; [assumption|]). split; [|exact hcd].
  rewrite eR, products_prods_length, PA_length in hprods. lia.
Qed.

Lemma cty_refs c cb t cty u : In c (xi_ctors i) -> Forall Pres (term_refs (Env.cstr_type cb)) ->
  tr (symbol_table ds) env (xk_type c) = IOk t -> erase_relevance cty = erase_relevance t ->
  cty = prods (params_of np cty) u -> Env.cstr_type cb = prods PA u ->
  (Pres (ctor_params_name (xk_name c) m) \/ Forall2 (fun p q => decl_type p = decl_type q) PA (params_of np
    cty)) ->
  Forall Pres (term_refs cty).
Proof.
  clear Hnp'.
  intros hc hr ht hec ecty eR hcd. rewrite eR in hr. rewrite ecty.
  apply refs_prods; [|exact (refs_prods_inv _ _ _ hr)].
  destruct hcd as [hp|hd].
  - destruct (cert_of i c m Hi hc hp) as (dc & d0 & _ & hg & _ & hrd).
    destruct hg as (env' & uctx' & hu' & cb0 & A & C & ty' & t' & L & B & -> & _ & _ & _ & _ & ht' & _ & heC &
      _ & hlA & hlC & _ & _ & _ & hB & _ & heB).
    rewrite Hu in hu'. injection hu' as <- <-. rewrite ht in ht'. injection ht' as <-.
    cbn [decl_refs] in hrd. rewrite hB in hrd. apply Forall_app in hrd as [_ hrB].
    rewrite <- term_refs_erase, heB, term_refs_erase in hrB. apply refs_lambdas_dom in hrB.
    apply (Forall_er_refs _ (params_of np C)).
    + apply params_erase. now rewrite heC.
    + apply (cert_binders_dom (fun x => Forall Pres (term_refs x)) (params_of np A)); [lia|exact hrB].
  - apply refs_prods_dom in hr. clear -hr hd. induction hd as [|p q P Q e _ ih]; constructor.
    + inversion hr; subst. now rewrite <- e.
    + inversion hr; subst. now apply ih.
Qed.

Lemma er_nth (X Y : Env.context) j x : map er_decl X = map er_decl Y -> nth_error X j = Some x ->
  exists y, nth_error Y j = Some y /\ er (decl_type x) = er (decl_type y) /\
    erase_aname (decl_name x) = erase_aname (decl_name y).
Proof.
  intros e hx. pose proof (f_equal (fun l => nth_error l j) e) as e'. cbn beta in e'.
  rewrite !nth_error_map, hx in e'.
  destruct (nth_error Y j) as [y|]; [|discriminate e'].
  assert (e2 : er_decl x = er_decl y) by exact (f_equal (fun o => match o with Some d => d | None =>
    er_decl x end) e').
  exists y. split; [reflexivity|]. split; [exact (f_equal decl_type e2)|exact (f_equal decl_name e2)].
Qed.

Lemma plainb_lambdas_inv Q v : plainb (lambdas Q v) = true ->
  Forall (fun q => plainb (decl_type q) = true) Q /\ plainb v = true.
Proof.
  induction Q as [|q Q ih]; [now split|]. cbn [lambdas fold_right plainb]. fold (lambdas Q v).
  intros h. apply andb_prop in h as [h1 h2]. destruct (ih h2). split; [now constructor|assumption].
Qed.

Lemma vass_map_cert_binders f X Y : map (vass_map f) (cert_binders X Y) = cert_binders X (map (vass_map f) Y).
Proof.
  unfold cert_binders. induction X as [|x X ih] in Y |- *; destruct Y as [|y Y]; [reflexivity..|]. cbn.
  now rewrite ih.
Qed.

Lemma cert_binders_names X Y : List.length X = List.length Y ->
  map decl_name (cert_binders X Y) = map decl_name X.
Proof.
  unfold cert_binders.
  induction X as [|x X ih] in Y |- *; destruct Y as [|y Y]; try discriminate; [reflexivity|].
  intros e. cbn. rewrite ih; [reflexivity|now injection e].
Qed.

Lemma nth_cert_binders_inv ps cps j p : nth_error (cert_binders ps cps) j = Some p ->
  exists q z, nth_error ps j = Some q /\ nth_error cps j = Some z /\ p = vass (decl_name q) (decl_type z).
Proof.
  unfold cert_binders. induction ps as [|p0 ps ih] in cps, j |- *; destruct cps as [|q0 cps]; destruct j;
    cbn; try discriminate; [intros [= <-]; now exists p0, q0|apply ih].
Qed.

Lemma cert_binders_ernames X Y : List.length X = List.length Y ->
  map (fun x => erase_aname (decl_name x)) (cert_binders X Y) = map (fun x => erase_aname (decl_name x)) X.
Proof.
  unfold cert_binders.
  induction X as [|x X ih] in Y |- *; destruct Y as [|y Y]; try discriminate; [reflexivity|].
  intros e. cbn. rewrite ih; [reflexivity|now injection e].
Qed.

Lemma er_cert_binders X Y : List.length X = List.length Y ->
  map erase_aname (map decl_name X) = map erase_aname (map decl_name Y) ->
  map er_decl (cert_binders X Y) = map er_decl (map (fun d => vass (decl_name d) (decl_type d)) Y).
Proof.
  unfold cert_binders.
  induction X as [|x X ih] in Y |- *; destruct Y as [|y Y]; try discriminate; [reflexivity|].
  intros e en. cbn [map combine] in en |- *. injection en as en1 en2.
  rewrite ih; [|now injection e|exact en2].
  unfold er_decl, erase_aname. cbn. now rewrite en1.
Qed.

Lemma map_vass_norm_idem (Z : Env.context) : Forall (fun d => plainb (decl_type d) = true) Z ->
  map (vass_map norm_term) (map (vass_map norm_term) Z) = map (vass_map norm_term) Z.
Proof.
  intros h. rewrite map_map. apply map_ext_in. intros z hz. unfold vass_map. cbn. f_equal.
  apply norm_term_idem, plain_exportable. exact (proj1 (Forall_forall _ _) h z hz).
Qed.

Lemma map_vass_vass_map f (Z : Env.context) :
  map (fun d => vass (decl_name d) (decl_type d)) (map (vass_map f) Z) = map (vass_map f) Z.
Proof. rewrite map_map. reflexivity. Qed.

Lemma er_decl_vass_norm (X Y : Env.context) : Forall (fun d => plainb (decl_type d) = true) X ->
  Forall (fun d => plainb (decl_type d) = true) Y -> map er_decl X = map er_decl Y ->
  map er_decl (map (vass_map norm_term) X) = map er_decl (map (vass_map norm_term) Y).
Proof.
  intros hx hy e.
  induction X as [|x X ih] in Y, hx, hy, e |- *; destruct Y as [|y Y]; try discriminate; [reflexivity|].
  inversion hx as [|? ? hx1 hx2]; inversion hy as [|? ? hy1 hy2]; subst. cbn [map] in e |- *.
  assert (e2 : map er_decl X = map er_decl Y) by exact (f_equal (@tl _) e).
  assert (e1 : er (decl_type x) = er (decl_type y))
    by exact (f_equal (fun l => match l with d :: _ => decl_type d | [] => tRel 0 end) e).
  assert (e0 : erase_aname (decl_name x) = erase_aname (decl_name y))
    by exact (f_equal (fun l => match l with d :: _ => decl_name d | [] => erase_aname (decl_name x) end) e).
  rewrite (ih Y hx2 hy2 e2). unfold er_decl, vass_map. cbn. rewrite e0, (norm_erase_eq _ _ hx1 hy1 e1).
  reflexivity.
Qed.

Lemma er_names (X Y : Env.context) : map er_decl X = map er_decl Y ->
  map erase_aname (map decl_name X) = map erase_aname (map decl_name Y).
Proof. intros e. pose proof (f_equal (map decl_name) e) as e'. rewrite !map_map in e' |- *. exact e'. Qed.

(** The certificate of [c], read against the block: the constructor type
    with the certificate's parameter types, which read as the
    constructor's own. *)
Lemma cert_type_ok c cb cb' t cty u d0 :
  In c (xi_ctors i) -> tr (symbol_table ds) env (xk_type c) = IOk t -> plainb cty = true ->
  erase_relevance cty = erase_relevance t -> cty = prods (params_of np cty) u ->
  List.length (params_of np cty) = np ->
  plainb u = true -> pclosed np u = true ->
  Env.cstr_type cb = prods PA u -> ctor_clause cb cb' -> good_cert ds i c m d0 ->
  exists cc0 P w, d0 = Env.ConstantDecl cc0 /\
    ctor_type_of_cert m' b' (ExportJsonEnv.canon_cst (map_cst_terms norm_term cc0)) (Env.cstr_type cb') =
      Some (prods P w) /\ map decl_name P = map decl_name PA /\
    norm_term (subst [S] np w) = norm_term u /\ List.length (fst (products w)) = List.length (fst (products u)) /\
    (pclosed_ctx 0 (params_of np cty) = true -> Forall (fun q => plainb (decl_type q) = true) (params_of np cty) ->
      same_reads G be (named_ctx S 0 P) (map (vass_map norm_term) (params_of np cty))).
Proof.
  intros hc ht hpc hec ecty hlc hpu hcu eR hcl hg.
  destruct (hcl PA u eR hpu ltac:(now rewrite PA_length)) as (Q' & w & hcb' & hQn & hwn & hwp & _).
  rewrite PA_length in hwn.
  destruct hg as (env' & uctx' & hu' & cc0 & A & C & ty' & t' & L & B & -> & huniv & hty0 & hpA0 & heA0 &
    ht0 & hpC & heC & hnp0 & hlA & hlC & hL & hpT & heT & hB & hpB & heB).
  rewrite Hu in hu'. injection hu' as <- <-. rewrite Hty in hty0. injection hty0 as <-.
  rewrite ht in ht0. injection ht0 as <-.
  set (PS := params_of np A) in *. set (CS := params_of np C) in *.
  assert (hPS : map er_decl PS = map er_decl PA) by (apply params_erase; now rewrite heA0, HeA).
  assert (hCS : map er_decl CS = map er_decl (params_of np cty)) by (apply params_erase;
    now rewrite heC, hec).
  assert (hpPS : Forall (fun d => plainb (decl_type d) = true) PS)
    by (apply Forall_firstn, (proj1 (plain_products _ hpA0))).
  pose proof PA_plain as hpPA.
  (* the body *)
  destruct (erase_lambdas_inv B (cert_binders PS CS) (tRel 0) hpB heB) as (Z' & w' & -> & hZ & hw & hZl).
  assert (w' = tRel 0) as -> by (destruct w'; cbn in hw; try discriminate hw; now injection hw as ->).
  assert (hlZ : List.length Z' = np) by (rewrite hZl, cert_binders_length; lia).
  destruct (plainb_lambdas_inv _ _ hpB) as [hpZ _].
  assert (hnZ : map erase_aname (map decl_name Z') = map erase_aname (map decl_name PA)).
  { rewrite (er_names _ _ hZ), map_map, (map_map _ erase_aname). cbn [decl_name].
    rewrite map_map. cbn [decl_name].
    etransitivity; [apply cert_binders_ernames; rewrite hlA, hlC; reflexivity|].
    pose proof (er_names _ _ hPS) as e. rewrite !map_map in e. exact e. }
  set (cps := map (vass_map norm_term) Z').
  assert (hlcps : List.length cps = np) by (unfold cps; now rewrite length_map).
  assert (hlQ' : List.length Q' = np).
  { pose proof (f_equal (@List.length _) hQn) as e. rewrite !length_map in e. exact (eq_trans e PA_length). }
  (* the last parameter *)
  destruct (nth_error PA (np - 1)) as [LA|] eqn:hLA; [|apply nth_error_None in hLA;
    rewrite PA_length in hLA; lia].
  destruct (er_nth PS PA (np - 1) L hPS hL) as (LA' & hLA' & heL & _). rewrite hLA in hLA'.
  injection hLA' as <-.
  assert (hpL : plainb (decl_type L) = true) by exact (proj1 (Forall_forall _ _) hpPS L (nth_error_In _ _
    hL)).
  assert (hpLA : plainb (decl_type LA) = true) by exact (proj1 (Forall_forall _ _) hpPA LA (nth_error_In _
    _ hLA)).
  exists cc0, (cert_binders Q' cps), w. split; [reflexivity|].
  split; [|split; [|split; [exact hwn|split; [exact hwp|]]]].
  - unfold ctor_type_of_cert, block_params. rewrite Hnp', Hty', products_norm by exact HpA. cbn [fst].
    rewrite firstn_map. fold PA. rewrite length_map, PA_length, Nat.eqb_refl. cbv beta iota.
    rewrite nth_error_map, hLA. cbn [option_map].
    cbn [ExportJsonEnv.canon_cst map_cst_terms Env.cst_body Env.cst_type Env.cst_universes option_map].
    rewrite hB.
    cbn [option_map]. rewrite norm_lambdas_rel0.
    replace np with (List.length (map (vass_map norm_term) Z')) at 1 by (rewrite length_map; exact hlZ).
    rewrite peel_lambdas_lambdas, map_vass_vass_map. cbn [fst]. fold cps.
    replace (Nat.ltb 0 np) with true by (symmetry; now apply Nat.ltb_lt).
    replace (same_upto_relevance (norm_term (Env.cst_type cc0))
      (prods (map (vass_map norm_term) PA) (lift0 1 (decl_type (vass_map norm_term LA))))) with true.
    2: { symmetry. unfold same_upto_relevance.
      rewrite (norm_term_idem _ (plain_exportable _ hpT)).
      assert (hp0 : plainb (prods PS (lift0 1 (decl_type L))) = true) by (apply plainb_prods; [exact hpPS|
        now apply plainb_lift]).
      rewrite (norm_erase_eq _ _ hpT hp0 heT).
      unfold vass_map at 2. cbn [decl_type].
      rewrite !norm_prods. unfold LeanQuotient.lift0.
      rewrite (norm_lift _ _ (decl_type L) hpL), (norm_lift _ _ (norm_term (decl_type LA)))
        by exact (proj1 (norm_plain _ hpLA)).
      rewrite (norm_term_idem _ (plain_exportable _ hpLA)), map_vass_norm_idem by exact hpPA.
      rewrite !erase_prods, !erase_lift by (apply norm_plain; assumption).
      rewrite (er_decl_vass_norm _ _ hpPS hpPA hPS), (norm_erase_eq _ _ hpL hpLA heL).
      apply same_term_refl, plain_exportable, plainb_prods.
      - apply Forall_forall. intros d hd. apply in_map_iff in hd as (d0 & <- & hd0).
        apply in_map_iff in hd0 as (d1 & <- & hd1). cbn. apply plainb_erase, norm_plain.
        exact (proj1 (Forall_forall _ _) hpPA d1 hd1).
      - apply plainb_lift, plainb_erase, norm_plain, hpLA. }
    replace (same_upto_relevance (lambdas cps (tRel 0))
      (lambdas (map (fun '(p, cp) => vass (decl_name p) (decl_type cp))
        (combine (map (vass_map norm_term) PA) cps)) (LeanQuotient.rel 0))) with true.
    2: { symmetry. unfold same_upto_relevance. fold (cert_binders (map (vass_map norm_term) PA) cps).
      unfold cps. rewrite !norm_lambdas_rel0, vass_map_cert_binders, !map_vass_norm_idem by exact hpZ.
      rewrite !erase_lambdas.
      rewrite (er_cert_binders (map (vass_map norm_term) PA) (map (vass_map norm_term) Z')).
      - rewrite map_vass_vass_map. apply same_term_refl, plain_exportable.
        apply plainb_lambdas; [|reflexivity]. apply Forall_forall. intros d hd.
        apply in_map_iff in hd as (d0 & <- & hd0). apply in_map_iff in hd0 as (d1 & <- & hd1). cbn.
        apply plainb_erase, norm_plain. exact (proj1 (Forall_forall _ _) hpZ d1 hd1).
      - rewrite !length_map, PA_length. lia.
      - rewrite !map_map. cbn [vass_map decl_name]. rewrite !map_map in hnZ. exact (eq_sym hnZ). }
    rewrite huniv, Hu', univs_eqb_refl. cbv beta iota. rewrite hcb'.
    apply replace_domains_prods. exact (eq_trans hlcps (eq_sym hlQ')).
  - etransitivity; [apply cert_binders_names; exact (eq_trans hlQ' (eq_sym hlcps))|exact hQn].
  - intros hpcl hpCC. apply same_reads_of.
    { rewrite named_ctx_length, cert_binders_length, length_map; [|exact (eq_trans hlQ' (eq_sym hlcps))].
      exact (eq_trans hlQ' (eq_sym hlc)). }
    intros j p q hp hq.
    destruct (nth_named_ctx_inv _ _ _ _ _ hp) as (p0 & hp0 & ->). cbn [Nat.add decl_type].
    destruct (nth_cert_binders_inv _ _ _ _ hp0) as (q' & z & hq' & hz & ->). cbn [decl_type].
    unfold cps in hz. rewrite nth_error_map in hz.
    destruct (nth_error Z' j) as [z'|] eqn:hz'; [|discriminate hz].
    injection hz as <-. rewrite nth_error_map in hq.
    destruct (nth_error (params_of np cty) j) as [cc|] eqn:hcc; [|discriminate hq]. injection hq as <-.
    cbn [vass_map decl_type].
    assert (hjn : j < np) by (rewrite <- hlc; apply nth_error_Some; congruence).
    destruct (nth_error PS j) as [ps|] eqn:hps; [|apply nth_error_None in hps; lia].
    destruct (nth_error CS j) as [cs|] eqn:hcs; [|apply nth_error_None in hcs; lia].
    destruct (er_nth _ _ j z' hZ hz') as (y & hy & hey & _).
    rewrite nth_error_map in hy.
    change (option_map (fun z : Env.context_decl => vass (decl_name z) (decl_type z))
      (@nth_error Env.context_decl (cert_binders PS CS) j) = Some y) in hy.
    rewrite (nth_cert_binders _ _ _ _ _ hps hcs) in hy. injection hy as <-. cbn [decl_type] in hey.
    destruct (er_nth _ _ j cs hCS hcs) as (cc' & hcc' & hec' & _). rewrite hcc in hcc'. injection hcc' as <-.
    assert (hpz : plainb (decl_type z') = true) by exact (proj1 (Forall_forall _ _) hpZ z' (nth_error_In _
      _ hz')).
    assert (hpcc : plainb (decl_type cc) = true)
      by exact (proj1 (Forall_forall _ _) hpCC cc (nth_error_In _ _ hcc)).
    assert (hclc : pclosed j (decl_type cc) = true) by exact (nth_pclosed_ctx 0 _ j cc hpcl hcc).
    assert (hez : er (decl_type z') = er (decl_type cc)) by exact (eq_trans hey hec').
    assert (hclz : pclosed j (decl_type z') = true)
      by (rewrite <- (shape_erase _ j hpz), hez, (shape_erase _ j hpcc); exact hclc).
    rewrite (subst_pclosed _ _ _ (proj1 (norm_plain _ hpz)) (norm_pclosed _ _ hpz hclz)).
    rewrite (norm_term_idem _ (plain_exportable _ hpz)).
    rewrite <- (read_erase_plain _ _ (norm_term (decl_type z'))) by exact (proj1 (norm_plain _ hpz)).
    rewrite <- (read_erase_plain _ _ (norm_term (decl_type cc))) by exact (proj1 (norm_plain _ hpcc)).
    now rewrite (norm_erase_eq _ _ hpz hpcc hez).
Qed.


Lemma same_reads_types G0 be0 (P Q : Env.context) : Forall2 (fun p q => decl_type p = decl_type q) P Q ->
  same_reads G0 be0 P Q.
Proof. intros h. induction h as [|p q P Q e _ ih]; [exact I|]. split; [now rewrite e|apply ih].
Qed.

Lemma vass_map_types f (X Y : Env.context) : Forall2 (fun p q => decl_type p = decl_type q) X Y ->
  Forall2 (fun p q => decl_type p = decl_type q) (map (vass_map f) X) (map (vass_map f) Y).
Proof. intros h. induction h as [|p q X Y e _ ih]; constructor; [cbn; now rewrite e|exact ih]. Qed.

Lemma pclosed_ctx_types d (X Y : Env.context) : Forall2 (fun p q => decl_type p = decl_type q) X Y ->
  pclosed_ctx d X = pclosed_ctx d Y.
Proof. intros h. induction h as [|p q X Y e _ ih] in d |- *; [reflexivity|]. cbn. now rewrite e, ih. Qed.

(** A constructor of the block reads back to its normal form; its
    certificate, if there is one, checks. *)
Lemma back_ctor_ok c cb cb' : In c (xi_ctors i) ->
  good_ctor ds env PA (Pres (ctor_params_name (xk_name c) m)) c cb ->
  Forall Pres (term_refs (Env.cstr_type cb)) ->
  ctor_clause cb cb' -> Env.cstr_name cb' = Env.cstr_name cb ->
  exists ce, cenv_at (xi_univs i) m = Some ce /\
    (exists xc, canon_ctor H ce (map (fun q => name_of_binder (decl_name q)) PA) c = Some xc /\
      back_ctor G be m' b' K cb' = Some xc) /\
    (forall cc, In (ctor_params_name (xk_name c) m, Env.ConstantDecl cc) (Env.declarations N) ->
      exists X, ctor_type_of_cert m' b' cc (Env.cstr_type cb') = Some X).
Proof.
  intros hc hgc hrc hcl hn'.
  pose proof hgc as (hn & _).
  destruct (ctor_split c cb hc hgc) as (t & cty & u & ht & hpt & hpc & hec & ecty & hlc &
    eR & hnf & hcd).
  pose proof (cty_refs c cb t cty u hc hrc ht hec ecty eR hcd) as hrefs.
  destruct (ctor_conds i m env uctx c t cty Hi hc Hm Hu ht hpt hpc hec hrefs)
    as (ce & tx & hce & htx & hread & hro & hclo).
  set (CC := params_of np cty) in *.
  pose proof hpc as hpc'. rewrite ecty in hpc'. apply plainb_prods_iff in hpc' as [hpCC hpu].
  pose proof hclo as hclo'. rewrite ecty, pclosed_prods in hclo'. apply andb_prop in hclo' as [hclCC hclu].
  rewrite hlc in hclu. cbn [Nat.add] in hclu.
  assert (hnorm : lean_of_term G be (norm_term cty) = Some (contract_x H tx)).
  { rewrite norm_plain_eq by exact hpc.
    exact (read_contract ds Hcn G be Pres HGk cty tx (plain_qplain _ hpc) hro hread). }
  assert (hX0 : lean_of_term G be (prods (map (vass_map norm_term) CC) (norm_term u)) =
      Some (contract_x H tx)).
  { rewrite <- hnorm. f_equal. now rewrite ecty, norm_prods. }
  (* the type read, after parameters [P] whose types read as the constructor's own *)
  assert (hrd : forall P w, norm_term (subst [S] np w) = norm_term u -> List.length P = np ->
      same_reads G be (named_ctx S 0 P) (map (vass_map norm_term) CC) ->
      exists x', rename_pis (map (fun p => name_of_binder (decl_name p)) P) (contract_x H tx) = Some x' /\
        lean_of_term G be (norm_term (subst [own_ind be K] 0 (prods P w))) = Some x').
  { intros P w hw hP hs. rewrite own_ind_eq, norm_subst_prods, Nat.add_0_l, hP, hw.
    destruct (read_rename G be _ _ _ _ hs hX0) as (x' & hren & hrd). exists x'. split; [|exact hrd].
    rewrite <- hren. f_equal. rewrite <- !(map_map decl_name name_of_binder). now rewrite named_ctx_names. }
  assert (hcanon : forall x',
    rename_pis (map (fun q => name_of_binder (decl_name q)) PA) (contract_x H tx) = Some x' ->
      canon_ctor H ce (map (fun q => name_of_binder (decl_name q)) PA) c =
      Some {| xk_name := canon_name (xk_name c); xk_type := x'; xk_nfields := xk_nfields c |}).
  { intros x' hx'. unfold canon_ctor, canon_term. rewrite htx. cbn [option_map]. now rewrite hx'. }
  assert (hcount : forall P w, List.length P = np ->
      List.length (fst (products w)) = List.length (fst (products u)) ->
      count_after (Env.ind_npars m') (prods P w) = xk_nfields c).
  { intros P w hP hw. unfold count_after. rewrite products_prods_length, Hnp', hP, hw. lia. }
  assert (hname : name_of_string (Env.cstr_name cb') = canon_name (xk_name c)) by (rewrite hn', hn;
    reflexivity).
  destruct (find (fun kd => Kername.eqb (fst kd) (ctor_params_name (xk_name c) m)) (List.rev
    (Env.declarations N)))
    as [[k0 dc]|] eqn:hf.
  - (* a certificate *)
    pose proof hf as hf'. apply find_some in hf' as [hin he]. cbn [fst] in he. apply kername_eqb_eq in he.
    subst k0.
    apply in_rev in hin.
    assert (hpc0 : Pres (ctor_params_name (xk_name c) m)) by (apply in_map_iff;
      now exists (ctor_params_name (xk_name c) m, dc)).
    destruct (cert_of i c m Hi hc hpc0) as (dc' & d0 & hin' & hg & edc & _).
    pose proof (NoDup_map_in_inj fst _ _ _ HNnd hin hin' eq_refl) as e. injection e as <-.
    destruct (cert_type_ok c cb cb' t cty u d0 hc ht hpc hec ecty hlc hpu ltac:(exact hclu) eR hcl hg)
      as (cc0 & P & w & -> & hcto & hPn & hw & hpw & hsr).
    assert (hlP : List.length P = np).
    { pose proof (f_equal (@List.length _) hPn) as hl. rewrite !length_map in hl. exact (eq_trans hl PA_length). }
    destruct (hrd P w hw hlP (hsr hclCC hpCC)) as (x' & hren & hrd').
    assert (hnm : map (fun p => name_of_binder (decl_name p)) P = map (fun q => name_of_binder (decl_name
      q)) PA).
    { rewrite <- !(map_map decl_name name_of_binder). now rewrite hPn. }
    rewrite hnm in hren. exists ce. split; [exact hce|]. split.
    + eexists. split; [exact (hcanon x' hren)|].
      unfold back_ctor. change (be_mask be) with m. rewrite hn', hn, (find_cert i c m Hi hc), hf, edc.
      cbn [ExportJsonEnv.canon_decl map_decl_terms].
      cbv beta iota. rewrite hcto. cbv beta iota. rewrite hrd'. cbv beta iota. rewrite <- hn, <- hn', hname.
      now rewrite (hcount P w hlP hpw).
    + intros cc hcc. pose proof (NoDup_map_in_inj fst _ _ _ HNnd hin hcc eq_refl) as e. rewrite edc in e.
      cbn [ExportJsonEnv.canon_decl map_decl_terms] in e. injection e as <-. now eexists.
  - (* none: the constructor's parameter types are the arity's *)
    assert (hnp : ~ Pres (ctor_params_name (xk_name c) m)).
    { intros hp. apply in_map_iff in hp as ([k0 dc] & e & hin). cbn in e. subst k0.
      pose proof (find_none _ _ hf (ctor_params_name (xk_name c) m, dc) (proj1 (in_rev _ _) hin)) as h.
      cbn in h.
      now rewrite kername_eqb_refl in h. }
    destruct hcd as [hcd|hcd]; [contradiction|].
    destruct (hcl PA u eR hpu ltac:(rewrite PA_length; exact hclu)) as (Q' & w & hcb' & hQn & hw & hpw & hQ').
    rewrite PA_length in hw.
    assert (hlQ : List.length Q' = np).
    { pose proof (f_equal (@List.length _) hQn) as hl. rewrite !length_map in hl. exact (eq_trans hl PA_length). }
    destruct (hrd Q' w hw hlQ) as (x' & hren & hrd').
    { rewrite hQ'; [|exact PA_plain|rewrite (pclosed_ctx_types 0 _ _ hcd); exact hclCC].
      apply same_reads_types, vass_map_types, hcd. }
    assert (hnm : map (fun p => name_of_binder (decl_name p)) Q' = map (fun q => name_of_binder (decl_name
      q)) PA).
    { rewrite <- !(map_map decl_name name_of_binder). now rewrite hQn. }
    rewrite hnm in hren. exists ce. split; [exact hce|]. split.
    + eexists. split; [exact (hcanon x' hren)|].
      unfold back_ctor. change (be_mask be) with m. rewrite hn', hn, (find_cert i c m Hi hc), hf. cbv beta iota.
      rewrite hcb', hrd'. cbv beta iota. rewrite <- hn, <- hn', hname. now rewrite (hcount Q' w hlQ hpw).
    + intros cc hcc. exfalso. apply hnp. apply in_map_iff.
      now exists (ctor_params_name (xk_name c) m, Env.ConstantDecl cc).
Qed.

(** The fields of a constructor, counted in the checked block. *)
Lemma ctor_count c cb cb' : In c (xi_ctors i) ->
  good_ctor ds env PA (Pres (ctor_params_name (xk_name c) m)) c cb ->
  Forall Pres (term_refs (Env.cstr_type cb)) ->
  ctor_clause cb cb' -> count_after np (Env.cstr_type cb') = xk_nfields c.
Proof.
  clear Hnp'.
  intros hc hgc hrc hcl.
  destruct (ctor_split c cb hc hgc) as (t & cty & u & ht & hpt & hpc & hec & ecty & hlc & eR & hnf & hcd).
  pose proof (cty_refs c cb t cty u hc hrc ht hec ecty eR hcd) as hrefs.
  destruct (ctor_conds i m env uctx c t cty Hi hc Hm Hu ht hpt hpc hec hrefs)
    as (ce & tx & _ & _ & _ & _ & hclo).
  pose proof hpc as hpc'. rewrite ecty in hpc'. apply plainb_prods_iff in hpc' as [_ hpu].
  pose proof hclo as hclo'. rewrite ecty, pclosed_prods in hclo'. apply andb_prop in hclo' as [_ hclu].
  rewrite hlc in hclu. cbn [Nat.add] in hclu.
  destruct (hcl PA u eR hpu ltac:(rewrite PA_length; exact hclu)) as (Q' & w & hcb' & hQn & _ & hpw & _).
  assert (hlQ : List.length Q' = np).
  { pose proof (f_equal (@List.length _) hQn) as e. rewrite !length_map in e. exact (eq_trans e PA_length). }
  rewrite hcb'. unfold count_after. rewrite products_prods_length, hlQ, hpw. lia.
Qed.

End CtorRead.

Lemma ctor_clause_uplain i m u cb cb' : ctor_clause i m (uplain (xi_name i) m u) cb cb' -> ctor_clause i m u cb cb'.
Proof. unfold ctor_clause. now rewrite own_instance_uplain. Qed.

Lemma NoDup_map_prefix {A B} (f : A -> B) x l1 l2 : NoDup (map f (x :: l1 ++ l2)%list) -> NoDup (map f (x :: l1)).
Proof.
  change (x :: l1 ++ l2)%list with ((x :: l1) ++ l2)%list. rewrite map_app. intros h.
  now apply LeanNormProps.NoDup_app_inv in h as [h _].
Qed.

Lemma prods_params_of n t : n <= List.length (fst (products t)) -> exists v, t = prods (params_of n t) v.
Proof.
  unfold params_of. induction n as [|n ih] in t |- *; intros h; [now exists t|].
  destruct t; cbn [products fst List.length] in h; try (cbn in h; lia).
  destruct (products t2) as [dd c] eqn:hp. cbn [fst List.length] in h.
  destruct (ih t2) as (v & e); [rewrite hp; cbn; lia|]. exists v. cbn [products]. rewrite hp.
  rewrite hp in e. cbn [fst] in e |- *. cbn [firstn prods fold_right]. fold (prods (firstn n dd) v).
  now rewrite <- e.
Qed.

Lemma back_entry_ind k d :
  In (k, d) (Env.declarations N) -> (exists i m, In (XDInd i) ds /\ k = kn (xi_name i) m /\ normed_ind i m d) ->
  exists i m y, In (XDInd i) ds /\ k = kn (xi_name i) m /\ canon_decl_at H m (XDInd (without_recs i)) = Some y /\
    forall st, back_entry (raw_input_of ds) G st (k, d) = inr (if N.eqb m 0 then add_decl st y else st).
Proof.
  intros hin (i & m & hi & -> & mb & b & hg & hb & hpr & m' & b' & -> & hfin & hnp & huniv & hvar & hb' & hty' & hcs').
  pose proof hg as (hm & env & uctx & hu & m0 & b0 & [= <-] & hfin0 & hnp1 & hpar & hb0 & hmu & hmv & (ty & hty & hpty &
    hpT & heT) & hlen & hilen & hivass & hcs).
  rewrite hb in hb0. injection hb0 as <-.
  destruct (HcoreI i hi) as [hct hcc].
  cbn [decl_refs] in hpr. rewrite hb in hpr. cbn [flat_map] in hpr. rewrite app_nil_r in hpr.
  apply Forall_app_inv in hpr as [hprT hprC].
  destruct (canon_x_parts _ _ Hcanon) as (xs0 & ho & hu0 & _).
  apply omap_Forall2 in ho as ho'. destruct (Forall2_In_l _ _ _ _ ho' hi) as (y0 & hyin & hy0).
  pose proof hy0 as hy0'. cbn [canon_decl_at] in hy0'.
  destruct (cenv_at (xi_univs i) 0) as [ce0|] eqn:hce0; [|discriminate].
  destruct (cenv_at_mask _ _ _ hce0 hm) as [ce hce].
  unfold canon_term in hy0' at 1. destruct (canon_expr ce0 (xi_type i)) as [ty0|] eqn:hty0; [|discriminate].
  destruct (canon_some _ _ _ _ (xi_type i) hce0 hce ltac:(congruence)) as (tyx & htyx).
  pose proof (read_normed _ _ env _ ce (xi_type i) ty _ tyx hu hce hct htyx hty hpty hpT heT hprT) as hrA.
  assert (hnp' : Env.ind_npars m' = xi_nparams i) by (rewrite hnp; exact hnp1).
  assert (hlP : List.length (params_of (xi_nparams i) (Env.ind_type b)) = xi_nparams i)
    by (unfold params_of; rewrite length_firstn; lia).
  set (ps := map (fun q => name_of_binder (decl_name q)) (params_of (xi_nparams i) (Env.ind_type b))).
  assert (hpi : pi_names (xi_nparams i) (contract_x H tyx) = Some ps).
  { destruct (prods_params_of (xi_nparams i) (norm_term (Env.ind_type b))) as (v & ev).
    { rewrite norm_products by exact hpT. lia. }
    rewrite ev in hrA. pose proof (read_pi_names _ _ _ _ _ hrA) as h.
    assert (e : params_of (xi_nparams i) (norm_term (Env.ind_type b)) =
      map (vass_map norm_term) (params_of (xi_nparams i) (Env.ind_type b))).
    { unfold params_of. rewrite products_norm by exact hpT. cbn [fst]. now rewrite firstn_map. }
    rewrite e, length_map, hlP in h. rewrite h. unfold ps. rewrite map_map. reflexivity. }
  (* the constructors, read *)
  assert (hcs1 : exists cs1, omap (canon_ctor H ce ps) (xi_ctors i) = Some cs1 /\
      omap (back_ctor G (bea (xi_univs i) m) m' b' (kn (xi_name i) m)) (Env.ind_ctors b') = Some cs1).
  { assert (hct' : forall c cb cb', In c (xi_ctors i) ->
        good_ctor ds env (params_of (xi_nparams i) (Env.ind_type b)) (Pres (ctor_params_name (xk_name c)
          m)) c cb ->
        Forall Pres (term_refs (Env.cstr_type cb)) -> ctor_clause i m uctx cb cb' ->
        Env.cstr_name cb' = Env.cstr_name cb ->
        exists xc, canon_ctor H ce ps c = Some xc /\
          back_ctor G (bea (xi_univs i) m) m' b' (kn (xi_name i) m) cb' = Some xc).
    { intros c cb cb' hc hgc hrc hcl hn.
      destruct (back_ctor_ok i m env uctx m' b b' hi hm hu hpT ty hty heT hlen hnp' (eq_trans huniv
        (f_equal canon_univdecl hmu)) hty' c cb cb' hc hgc hrc hcl hn) as (ce' & hce' & (xc & h1 & h2) & _).
      rewrite hce in hce'. injection hce' as <-. now exists xc. }
    revert hcs hcs' hprC. rewrite hmu, own_instance_uplain. clear -hct'.
    generalize (Env.ind_ctors b') as l3. generalize (Env.ind_ctors b) as l2. intros l2 l3 h2 h3 hpc.
    revert l3 h3. induction h2 as [|c cb l lb hg' _ ih]; intros l3 h3.
    - inversion h3; subst. now exists [].
    - inversion h3 as [|? cb' ? lb' (hn & ht & _) h3']; subst. cbn [flat_map] in hpc.
      apply Forall_app_inv in hpc as [hp1 hp2].
      destruct (hct' c cb cb' (or_introl eq_refl) hg' hp1 ht hn) as (xc & hxc & hbk).
      destruct (ih (fun c0 cb0 cb0' hc0 => hct' c0 cb0 cb0' (or_intror hc0)) hp2 lb' h3') as (cs1 & e1 & e2).
      exists (xc :: cs1). cbn [omap]. rewrite hxc, e1, hbk, e2. split; reflexivity. }
  destruct hcs1 as (cs1 & hcs1 & hctors).
  set (yy := {| xi_name := canon_name (xi_name i); xi_univs := ce_canon ce; xi_type := contract_x H tyx;
    xi_nparams := xi_nparams i; xi_nindices := xi_nindices i; xi_recursive := xi_recursive i; xi_ctors := cs1;
    xi_recs := [] |}).
  assert (hy : canon_decl_at H m (XDInd (without_recs i)) = Some (XDInd yy)).
  { cbn [canon_decl_at without_recs xi_univs xi_type xi_nparams xi_ctors xi_recs xi_name xi_nindices xi_recursive].
    rewrite hce. unfold canon_term at 1. rewrite htyx. cbn [option_map]. rewrite hpi, hcs1.
    cbn [omap sort_by sort_fuel List.length]. reflexivity. }
  destruct (uctx_at _ _ _ _ hu) as (cs & -> & hcs0 & henv).
  exists i, m, (XDInd yy). split; [exact hi|]. split; [reflexivity|]. split; [exact hy|].
  intros st. unfold back_entry. rewrite is_quot_cert_kn, is_ctor_params_cert_kn, decode_kn_kn.
  cbn [need check negb andb].
  rewrite (Hquot _ hi : is_quot_primitive_name (xi_name i) = false). cbn [is_ind_decl ri_heads raw_input_of].
  rewrite (names_at_ind i hi). cbn [need check]. rewrite (cenv_unique _ _ _ hce). cbn [check].
  change {| be_names := map canon_name (xi_univs i); be_mask := m |} with (bea (xi_univs i) m).
  assert (hbi : back_ind G (bea (xi_univs i) m) (kn (xi_name i) m) m' = Some yy).
  { unfold back_ind. rewrite quot_kn_false by exact (Hquot _ hi). rewrite decode_kn_kn. cbn [be_mask bea].
    rewrite N.eqb_refl. cbn [negb orb].
    rewrite huniv, hmu, univs_ok_uplain by assumption. rewrite hvar, hmv. cbn [negb orb].
    unfold block_body. rewrite hb'. rewrite hfin, hfin0.
    rewrite hty', hrA.
    rewrite hctors. subst yy.
    assert (hni : count_after (Env.ind_npars m') (norm_term (Env.ind_type b)) = xi_nindices i).
    { unfold count_after. rewrite hnp', norm_products by exact hpT. rewrite hlen. lia. }
    rewrite (unmasked_ce _ _ _ hce), hni, hnp'. destruct (xi_recursive i); reflexivity. }
  rewrite hbi. cbn [need check].
  assert (hcan : canon_decl_at H 0 (XDInd yy) = Some (XDInd yy)).
  { apply (canon_decl_idem_at H H m (XDInd (without_recs i)) _); [intros k; reflexivity| |exact hy].
    apply names_unique_spec in hu0. rewrite LeanNormProps.all_names_flat in hu0.
    pose proof (LeanNormProps.NoDup_flat_map_in name_key LeanNormProps.names_of xs0 _ hu0 hyin) as hnd.
    apply (Permutation_NoDup (Permutation_map _ (canon_names_perm _ _ _ _ hy0))) in hnd.
    eapply Permutation_NoDup; [apply Permutation_map; symmetry; exact (canon_names_perm _ _ _ _ hy)|].
    cbn [LeanNormProps.names_of without_recs xi_name xi_ctors xi_recs] in hnd |- *. rewrite map_map in hnd |- *.
    cbn [map] in |- *. rewrite app_nil_r. exact (NoDup_map_prefix _ _ _ _ hnd). }
  assert (his : is_canon (heads_of ds) (XDInd yy) = true).
  { unfold is_canon. rewrite hcan. apply xdecl_eqb_eq. reflexivity. }
  rewrite his. destruct (N.eqb m 0); [reflexivity|].
  pose proof (ri_find (XDInd i) hi) as hf. cbn [xdecl_name] in hf. cbn [check]. rewrite hf. cbn [need check].
  unfold same_at. rewrite hcan, hy.
  replace (xdecl_eqb (XDInd yy) (XDInd yy)) with true; [reflexivity|]. symmetry. now apply xdecl_eqb_eq.
Qed.


(** *** Recursors *)

Lemma canon_ctor_names H0 ce params cs cs' : omap (canon_ctor H0 ce params) cs = Some cs' ->
  map xk_name cs' = map (fun c => canon_name (xk_name c)) cs.
Proof.
  intros h. apply omap_Forall2 in h. induction h as [|c c' l l' e _ ih]; [reflexivity|]. cbn. rewrite ih. f_equal.
  unfold canon_ctor in e. destruct canon_term; [|discriminate]. destruct rename_pis; [|discriminate]. now injection e as <-.
Qed.

Lemma filter_ctor_length c l l' : map xru_ctor l = map xru_ctor l' ->
  List.length (filter (fun q => name_eqb (xru_ctor q) c) l) = List.length (filter (fun q => name_eqb (xru_ctor q) c) l').
Proof.
  induction l as [|q l ih] in l' |- *; destruct l' as [|q' l']; try discriminate; [reflexivity|].
  cbn. intros [= e es]. rewrite e. destruct (name_eqb (xru_ctor q') c); cbn; now rewrite (ih l' es).
Qed.

Lemma order_rules_ctor ctors l l' out : map xru_ctor l = map xru_ctor l' -> order_rules ctors l = Some out ->
  exists out', order_rules ctors l' = Some out'.
Proof.
  intros e. unfold order_rules. rewrite <- (length_map xru_ctor l'), <- e, length_map.
  destruct (negb _); [discriminate|]. intros h. apply omap_Forall2 in h.
  assert (h' : forall c, In c ctors -> exists o, match filter (fun r => name_eqb (xru_ctor r) c) l' with
      | [r] => Some r | _ => None end = Some o).
  { intros c hc. destruct (Forall2_In_l _ _ _ _ h hc) as (o & _ & ho). cbv beta in ho.
    pose proof (filter_ctor_length c l l' e) as hl.
    destruct (filter _ l) as [|x [|]]; try discriminate ho.
    destruct (filter _ l') as [|y [|]]; try discriminate hl. now exists y. }
  clear -h'. induction ctors as [|c cs ih]; [now exists []|]. cbn [omap].
  destruct (h' c (or_introl eq_refl)) as (o & ho). rewrite ho.
  destruct ih as (os & hos); [intros c' hc'; apply h'; now right|]. rewrite hos. now eexists.
Qed.

Lemma canon_rec_mask ctors m r r0 : canon_rec_at H ctors 0 r = Some r0 ->
  N.shiftr m (N.of_nat (List.length (xrec_univs r))) = 0%N -> exists y, canon_rec_at H ctors m r = Some y.
Proof.
  unfold canon_rec_at. destruct (cenv_at (xrec_univs r) 0) as [ce0|] eqn:hce0; [|discriminate].
  intros h hm. destruct (cenv_at_mask _ _ _ hce0 hm) as [ce hce]. rewrite hce.
  unfold canon_term in h |- *. destruct (canon_expr ce0 (xrec_type r)) as [ty0|] eqn:hty0; [|discriminate].
  destruct (canon_some _ _ _ _ (xrec_type r) hce0 hce ltac:(congruence)) as (ty & hty). rewrite hty.
  cbn [option_map] in h |- *.
  destruct (omap _ (xrec_rules r)) as [rs0|] eqn:hrs0; [|discriminate].
  destruct (order_rules ctors rs0) as [o0|] eqn:ho0; [|discriminate].
  assert (hrs : exists rs, omap (fun q => match option_map (contract_x H) (canon_expr ce (xru_rhs q)) with
      | Some rhs => Some {| xru_ctor := canon_name (xru_ctor q); xru_nfields := xru_nfields q; xru_rhs := rhs |}
      | None => None end) (xrec_rules r) = Some rs /\ map xru_ctor rs = map xru_ctor rs0).
  { apply omap_Forall2 in hrs0. clear -hrs0 hce0 hce. induction hrs0 as [|q q0 l l0 e _ ih]; [now exists []|].
    destruct ih as (rs & h1 & h2).
    destruct (canon_expr ce0 (xru_rhs q)) eqn:e0; cbn [option_map] in e; [|discriminate].
    destruct (canon_some _ _ _ _ (xru_rhs q) hce0 hce ltac:(congruence)) as (xq & hx).
    exists ({| xru_ctor := canon_name (xru_ctor q); xru_nfields := xru_nfields q; xru_rhs := contract_x H xq |} :: rs).
    cbn [omap]. rewrite hx. cbn [option_map]. rewrite h1. split; [reflexivity|]. cbn. injection e as <-. now rewrite h2. }
  destruct hrs as (rs & hrs & hn). rewrite hrs.
  destruct (order_rules_ctor ctors rs0 rs o0 (eq_sym hn) ho0) as (o & ho). rewrite ho. now eexists.
Qed.

(** The major premise of a recursor's type is its inductive. *)
Lemma major_head env T TY i r ius : rec_in ds i r -> tr (symbol_table ds) env (xrec_type r) = IOk T ->
  plainb TY = true -> er TY = er T -> Forall2 (fun n u => uassoc n env = Some u) (xi_univs i) ius ->
  List.length (fst (products TY)) = major_index r + 1 ->
  (exists dd u, nth_error (fst (products (norm_term TY))) (List.length (fst (products TY)) - 1) = Some dd /\
     fst (deapp (decl_type dd)) = tInd (ind (kn (xi_name i) (sort_mask ius))) u) /\
  (forall P, Forall P (term_refs TY) -> P (kn (xi_name i) (sort_mask ius))).
Proof.
  intros hr hT hpY heY hius hlen. pose proof hr as [hi _].
  destruct (Hrec i r hr) as (_ & _ & dl & hdl & hhead).
  replace (major_index r) with (List.length (fst (products TY)) - 1) in hdl by lia.
  destruct (tr_pi_dom _ _ _ _ _ _ hT hdl) as (dd & hdd & htd).
  destruct (deapp_tr _ _ _ [] _ htd) as (th & hth & hde). rewrite hhead in hth. cbn [tr] in hth.
  rewrite (imap_level_params env (xi_univs i) ius hius) in hth. cbn [ibind] in hth.
  unfold tref in hth. destruct (symbol_of (symbol_table ds) (xi_name i)) as [sy| |] eqn:hsy; cbn [ibind] in hth;
    try discriminate.
  rewrite (symbol_of_ind ds Hnm i sy hi hsy) in hth.
  destruct negb; [discriminate|].
  destruct (instance_of ius) as [u| |]; cbn [ibind] in hth; try discriminate. injection hth as <-.
  cbn [ref_term] in hde.
  (* the annotated type, product by product *)
  pose proof (f_equal (fun t => nth_error (fst (products t)) (List.length (fst (products TY)) - 1)) heY) as hn.
  cbv beta in hn. rewrite !products_erase in hn. cbn [fst] in hn. rewrite !nth_error_map, hdd in hn.
  destruct (nth_error (fst (products TY)) (List.length (fst (products TY)) - 1)) as [dY|] eqn:hdY; [|discriminate hn].
  injection hn as _ _ hn.
  assert (hhY : fst (deapp (decl_type dY)) = tInd (ind (kn (xi_name i) (sort_mask ius))) u).
  { apply er_ind_inv. rewrite <- deapp_erase, hn, deapp_erase, hde. reflexivity. }
  destruct (plain_products TY hpY) as [hpds _].
  assert (hpd : plainb (decl_type dY) = true) by (apply nth_error_In in hdY; exact (proj1 (Forall_forall _ _) hpds _ hdY)).
  split.
  - exists (vass_map norm_term dY), u. split.
    + rewrite products_norm by exact hpY. cbn [fst]. now rewrite nth_error_map, hdY.
    + cbn [vass_map decl_type vass]. unfold norm_term. rewrite erase_pinvert_plain, strip_casts_plain by exact hpd.
      rewrite deapp_contract by (try exact hpd; now rewrite hhY). exact hhY.
  - intros P hP. apply refs_products in hP. apply nth_error_In in hdY.
    apply (refs_head P _ _ u (proj1 (Forall_forall _ _) hP _ hdY) hhY).
Qed.

Definition rule_q (env : uenv) (r : xrec) (c : xctor) (q : xrule) (rhs : term) : Prop :=
  filter (fun q => name_eqb (xru_ctor q) (xk_name c)) (xrec_rules r) = [q] /\ xru_nfields q = xk_nfields c /\
  tr (symbol_table ds) env (xru_rhs q) = IOk rhs /\ plainb rhs = true.

Definition args_of (prefix total nf : nat) : list term := (map (lift0 nf) (vars prefix total) ++ vars nf nf)%list.

(** The body under the abstractions, read: the elimination with the rule
    heads in its branches, or the rule head applied to the fields. *)
Definition body_ok env r ii npars prefix total ni (cs : list xctor) (cds : list Env.constructor_body) (W : term) :
    Prop :=
  (exists ci' P brsY, W = tCase ci' P (tRel 0) brsY /\ ci_ind ci' = ii /\ ci_npar ci' = npars /\
     Forall2 (fun ccd bq => List.length (bcontext bq) = xk_nfields (fst ccd) /\
       exists q rhs y, rule_q env r (fst ccd) q rhs /\ bbody bq = mkApps y (args_of prefix total (xk_nfields (fst ccd))) /\
         plainb y = true /\ er y = er (norm_term rhs)) (combine cs cds) brsY) \/
  (exists c cd q rhs y fs, cs = [c] /\ cds = [cd] /\ rule_q env r c q rhs /\
     W = mkApps y (vars prefix total ++ fs)%list /\ plainb y = true /\ er y = er (norm_term rhs) /\
     (fs = eta_projs ii npars (List.length (Env.cstr_args cd)) \/
      LeanBack.indexed_fields cd (List.length (Env.cstr_args cd)) prefix total ni = Some fs) /\
     last_not_rel0 (vars prefix total ++ fs)%list = true /\ forallb tatom (vars prefix total ++ fs)%list = true).

Lemma rule_branches env r prefix total cs cds brs :
  Forall2 (fun cc br => rule_branch ds env r prefix total (fst cc) (snd cc) br) (combine cs cds) brs ->
  Forall2 (fun ccd br => exists q rhs, rule_q env r (fst ccd) q rhs /\
    br = {| bcontext := map decl_name (Env.cstr_args (snd ccd));
            bbody := mkApps rhs (args_of prefix total (xk_nfields (fst ccd))) |}) (combine cs cds) brs.
Proof.
  intros h. eapply Forall2_impl; [exact h|]. intros [c cd] br (q & rhs & h1 & h2 & h3 & h4 & ->).
  exists q, rhs. split; [repeat split; assumption|reflexivity].
Qed.

Lemma rule_rhs_closed env i r c q rhs : rec_in ds i r -> rule_q env r c q rhs -> pclosed 0 rhs = true.
Proof.
  intros hr (hq & _ & ht & _). destruct (Hrec i r hr) as (_ & hcl & _).
  assert (hin : In q (xrec_rules r)) by (apply (filter_In (fun q => name_eqb (xru_ctor q) (xk_name c))); rewrite hq;
    now left).
  apply (tr_shape _ _ _ _ 0 ht). exact (proj1 (Forall_forall _ _) hcl q hin).
Qed.

Lemma ctor_nfields P i m mb b : good_ind ds P i m (Env.InductiveDecl mb) -> Env.ind_bodies mb = [b] ->
  Forall2 (fun c cd => List.length (Env.cstr_args cd) = xk_nfields c) (xi_ctors i) (Env.ind_ctors b) /\
  List.length (Env.ind_indices b) = xi_nindices i /\ Env.ind_npars mb = xi_nparams i.
Proof.
  intros (_ & env' & uctx' & _ & mb' & b' & [= <-] & _ & hnp & _ & hb' & _ & _ & _ & _ & hil & _ & hcs) hb.
  rewrite hb in hb'. injection hb' as <-. split; [|split; [exact hil|exact hnp]].
  eapply Forall2_impl; [exact hcs|]. now intros c cd (_ & h & _).
Qed.

(** The four pieces of a recursor's body (its abstractions, the
    elimination or the field substitution, the rule heads): closed. *)
Inductive yform (r : xrec) (env : uenv) (ii : inductive) (npars prefix total ni : nat) (cs : list xctor)
    (cds : list Env.constructor_body) (p : predicate term) : term -> Prop :=
| yf_case brs : Forall2 (fun ccd br => exists q rhs, rule_q env r (fst ccd) q rhs /\
      br = {| bcontext := map decl_name (Env.cstr_args (snd ccd));
              bbody := mkApps rhs (args_of prefix total (xk_nfields (fst ccd))) |}) (combine cs cds) brs ->
    List.length cs = List.length cds ->
    yform r env ii npars prefix total ni cs cds p
      (tCase {| ci_ind := ii; ci_npar := npars; ci_relevance := Relevant |} p (tRel 0) brs)
| yf_single c cd q rhs fs : cs = [c] -> cds = [cd] -> rule_q env r c q rhs ->
    (fs = eta_projs ii npars (List.length (Env.cstr_args cd)) \/
     LeanBack.indexed_fields cd (List.length (Env.cstr_args cd)) prefix total ni = Some fs) ->
    List.length fs = xk_nfields c -> Forall (fun x => tatom x = true) fs ->
      last_not_rel0 (vars prefix total ++ fs)%list = true ->
    forallb (tatom_lt total) fs = true ->
    yform r env ii npars prefix total ni cs cds p (mkApps rhs (vars prefix total ++ fs)%list).

Lemma last_not_rel0_of l : l <> [] -> Forall (fun x => x <> tRel 0) l -> last_not_rel0 l = true.
Proof.
  intros hne h. destruct (exists_last hne) as (l' & x & ->). unfold last_not_rel0. rewrite last_last.
  apply Forall_app in h as [_ h]. inversion h as [|? ? hx _]; subst.
  destruct x as [[|]| | | | | | | | | | | | | | | | | | | | | ]; try reflexivity. now exfalso.
Qed.

Lemma vars_not_rel0 c t : c < t -> Forall (fun x => x <> tRel 0) (vars c t).
Proof.
  intros h. unfold vars, list_init. apply Forall_map, Forall_forall. intros j hj. apply in_seq in hj.
  unfold LeanQuotient.rel. intros [= e]. lia.
Qed.

Lemma nobad_mkApps_head o f l : nobad o (mkApps f l) = true -> nobad o f = true.
Proof.
  destruct o as [[k u]|]; cbn [nobad]; [|reflexivity]. intros h. apply negb_true_iff in h. apply negb_true_iff.
  exact (bad_mkApps_head k u f l h).
Qed.

Lemma case_zas o env r prefix n cs cds brs :
  Forall2 (fun ccd br => exists q rhs, rule_q env r (fst ccd) q rhs /\
    br = {| bcontext := map decl_name (Env.cstr_args (snd ccd));
            bbody := mkApps rhs (args_of prefix n (xk_nfields (fst ccd))) |}) (combine cs cds) brs ->
  Forall2 (fun c cd => List.length (Env.cstr_args cd) = xk_nfields c) cs cds -> 0 < prefix -> prefix <= n ->
  (forall c q rhs, rule_q env r c q rhs -> pclosed 0 rhs = true) ->
  Forall (fun b0 => nobad o (bbody b0) = true) brs ->
  exists zas, Forall2 (fun b0 za => bbody b0 = mkApps (fst za) (snd za) /\ snd za <> [] /\
    forallb (tatom_lt (n + List.length (bcontext b0))) (snd za) = true /\ plainb (fst za) = true /\
    pclosed (n + List.length (bcontext b0)) (fst za) = true /\ nobad o (fst za) = true) brs zas /\
  Forall2 (fun ccd za => exists q, rule_q env r (fst ccd) q (fst za) /\ snd za = args_of prefix n (xk_nfields (fst ccd)))
    (combine cs cds) zas.
Proof.
  intros h hnf hp hpn hcl hb. revert brs h hb. induction hnf as [|c cd cs cds hcd _ ih]; intros brs h hb.
  { inversion h; subst. exists []. split; constructor. }
  cbn [combine] in h. inversion h as [|? br ? brs' (q & rhs & hq & ->) h']; subst.
  inversion hb as [|? ? hb1 hb2]; subst. destruct (ih brs' h' hb2) as (zas & h1 & h2).
  exists ((rhs, args_of prefix n (xk_nfields c)) :: zas). split; [|constructor; [now exists q|exact h2]].
  constructor; [|exact h1]. cbn [fst snd bbody bcontext] in hb1 |- *.
  assert (el : List.length (map decl_name (Env.cstr_args cd)) = xk_nfields c) by (rewrite List.length_map; exact hcd).
  rewrite el.
  destruct (branch_args_ok prefix n (xk_nfields c) hp hpn) as [ha1 ha2].
  split; [reflexivity|]. split; [exact ha1|]. split; [exact ha2|]. pose proof hq as (_ & _ & _ & hpr).
  split; [exact hpr|]. split; [|exact (nobad_mkApps_head _ _ _ hb1)].
  apply (pclosed_mono rhs hpr 0); [lia|exact (hcl _ _ _ hq)].
Qed.

Lemma tatom_not_rel0 x : x <> tRel 0 -> True.
Proof. now intros. Qed.

(** The body [rec_body] builds, in one of its forms. *)
Lemma yform_of env i r mi mb b p brs Y n ii :
  rec_in ds i r -> good_ind ds (fun _ => True) i mi (Env.InductiveDecl mb) -> Env.ind_bodies mb = [b] ->
  List.length (xi_ctors i) = List.length (Env.ind_ctors b) ->
  n = (xrec_nparams r + 1 + xrec_nminors r) + xrec_nindices r + 1 -> xrec_nindices r = xi_nindices i ->
  Forall2 (fun cc br => rule_branch ds env r (xrec_nparams r + 1 + xrec_nminors r) n (fst cc) (snd cc) br)
    (combine (xi_ctors i) (Env.ind_ctors b)) brs ->
  ((exists cd br rest, Env.ind_ctors b = [cd] /\ Env.ind_indices b = [] /\ brs = br :: rest /\
     Y = subst0 (List.rev (eta_projs ii (Env.ind_npars mb) (List.length (Env.cstr_args cd)))) (bbody br)) \/
   (exists cd br fs, Env.ind_ctors b = [cd] /\ brs = [br] /\
     LeanBack.indexed_fields cd (List.length (Env.cstr_args cd)) (xrec_nparams r + 1 + xrec_nminors r) n
       (xrec_nindices r) = Some fs /\ Y = subst0 (List.rev fs) (bbody br)) \/
   Y = tCase {| ci_ind := ii; ci_npar := Env.ind_npars mb; ci_relevance := Relevant |} p (LeanQuotient.rel 0) brs) ->
  yform r env ii (Env.ind_npars mb) (xrec_nparams r + 1 + xrec_nminors r) n (xrec_nindices r) (xi_ctors i)
    (Env.ind_ctors b) p Y.
Proof.
  intros hr hgi hb hlen hn hni hbrs hform. set (prefix := xrec_nparams r + 1 + xrec_nminors r) in *.
  pose proof (rule_branches _ _ _ _ _ _ _ hbrs) as hrb.
  destruct (ctor_nfields _ i mi mb b hgi hb) as (hnf & hil & hnp).
  destruct hform as [(cd & br & rest & hcd & hidx & -> & ->)|[(cd & br & fs & hcd & -> & hfs & ->)| ->]].
  3: { apply yf_case; [exact hrb|exact hlen]. }
  all: rewrite hcd in hlen, hrb, hnf |- *; destruct (xi_ctors i) as [|c [|]]; try discriminate hlen;
    assert (hc : List.length (Env.cstr_args cd) = xk_nfields c) by (inversion hnf; assumption); cbn [combine] in hrb.
  - inversion hrb as [|? ? ? ? (q & rhs & hq & ->) hrest]. inversion hrest. subst rest. cbn [bbody].
    assert (hpr : plainb rhs = true) by now destruct hq as (_ & _ & _ & h).
    pose proof (rule_rhs_closed env i r c q rhs hr hq) as hcl.
    set (projs := eta_projs ii (Env.ind_npars mb) (List.length (Env.cstr_args cd))).
    assert (hpl : List.length projs = xk_nfields c) by (unfold projs, eta_projs, list_init;
      now rewrite List.length_map, length_seq).
    assert (hpa : Forall (fun x => tatom x = true) projs).
    { unfold projs, eta_projs, list_init. apply Forall_map, Forall_forall. now intros. }
    unfold args_of. rewrite <- hpl, (subst_fields rhs projs prefix n hpr hcl hpa).
    rewrite hidx in hil. cbn in hil.
    apply (yf_single r env ii _ prefix n _ [c] [cd] p c cd q rhs projs); try reflexivity; try assumption.
    + now left.
    + apply last_not_rel0_of; [unfold prefix, vars, list_init; destruct (xrec_nparams r + 1 + xrec_nminors r) eqn:e;
        [lia|]; discriminate|].
      apply Forall_app_intro; [apply vars_not_rel0; lia|]. unfold projs, eta_projs, list_init.
      apply Forall_map, Forall_forall. intros j _ e. discriminate e.
    + unfold projs, eta_projs, list_init. apply forallb_forall. intros y hy. apply in_map_iff in hy as (j & <- & _).
      cbn [tatom_lt LeanQuotient.rel]. apply Nat.ltb_lt. lia.
  - inversion hrb as [|? ? ? ? (q & rhs & hq & ->) hrest]. cbn [bbody].
    assert (hpr : plainb rhs = true) by now destruct hq as (_ & _ & _ & h).
    pose proof (rule_rhs_closed env i r c q rhs hr hq) as hcl.
    destruct (indexed_fields_bound _ _ _ _ _ _ hfs) as [hfl hfb].
    assert (hpa : Forall (fun x => tatom x = true) fs).
    { eapply Forall_impl; [exact hfb|]. now intros y (j & -> & _). }
    unfold args_of. rewrite <- hc, <- hfl, (subst_fields rhs fs prefix n hpr hcl hpa).
    apply (yf_single r env ii _ prefix n _ [c] [cd] p c cd q rhs fs); try reflexivity; try assumption.
    + now right.
    + now rewrite hfl.
    + apply last_not_rel0_of; [unfold prefix, vars, list_init; destruct (xrec_nparams r + 1 + xrec_nminors r) eqn:e;
        [lia|]; discriminate|].
      apply Forall_app_intro; [apply vars_not_rel0; lia|]. eapply Forall_impl; [exact hfb|].
      intros y (j & -> & hj) e. injection e. lia.
    + apply forallb_forall. intros y hy. destruct (proj1 (Forall_forall _ _) hfb y hy) as (j & -> & hj).
      cbn [tatom_lt]. apply Nat.ltb_lt. lia.
Qed.

Lemma nobad_bad o t : (forall k u, o = Some (k, u) -> bad_self_reference k u t = false) -> nobad o t = true.
Proof. destruct o as [[k u]|]; cbn; [intros h; now rewrite (h k u eq_refl)|reflexivity]. Qed.

Section Body.
Variables (env : uenv) (i : xind) (r : xrec) (ii : inductive) (npars ni : nat) (cs : list xctor)
  (cds : list Env.constructor_body) (dsT : Env.context).
Let n := List.length dsT.
Let prefix := xrec_nparams r + 1 + xrec_nminors r.
Hypothesis Hr : rec_in ds i r.
Hypothesis Hn : n = prefix + ni + 1.
Hypothesis Hnf : Forall2 (fun c cd => List.length (Env.cstr_args cd) = xk_nfields c) cs cds.

(** Lifting changes only the predicate. *)
Lemma body_lift p Y : yform r env ii npars prefix n ni cs cds p Y ->
  exists p', yform r env ii npars prefix n ni cs cds p' (lift 1 n Y).
Proof.
  destruct 1 as [brs hrb hlen|c cd q rhs fs -> -> hq hfs hfl hfa hlast hlt].
  - destruct (case_zas None env r prefix n cs cds brs hrb Hnf ltac:(lia) ltac:(lia)
      (fun c q rhs h => rule_rhs_closed env i r c q rhs Hr h) ltac:(apply Forall_forall; reflexivity)) as (zas & hz & _).
    destruct (lift_case_body 1 n {| ci_ind := ii; ci_npar := npars; ci_relevance := Relevant |} p brs zas
      ltac:(lia)) as (p' & ->).
    + eapply Forall2_impl; [exact hz|]. intros b0 za (h1 & _ & h3 & h4 & h5 & _). now repeat split.
    + exists p'. now apply yf_case.
  - exists p. rewrite lift_app_body; [eapply yf_single; first [reflexivity|eassumption]| | |].
    + now destruct hq as (_ & _ & _ & h).
    + apply (pclosed_mono rhs ltac:(now destruct hq as (_ & _ & _ & h)) 0);
        [lia|exact (rule_rhs_closed env i r c q rhs Hr hq)].
    + rewrite forallb_app, hlt, andb_true_r. apply vars_tatom_lt; lia.
Qed.

Lemma body_read o p Y X : yform r env ii npars prefix n ni cs cds p Y ->
  ctx_in o 0 dsT -> (forall k u, o = Some (k, u) -> bad_self_reference k u Y = false) ->
  rshb X = true -> erd X = erd (ab o 0 (lambdas dsT Y)) ->
  exists Q W, rd o 0 X = Some (lambdas Q W) /\ ctx_out Q dsT /\ body_ok env r ii npars prefix n ni cs cds W.
Proof.
  intros hy hc hb hr e. destruct hy as [brs hrb hlen|c cd q rhs fs -> -> hq hfs hfl hfa hlast hlt].
  - assert (hbb : Forall (fun b0 => nobad o (bbody b0) = true) brs).
    { apply Forall_forall. intros b0 hb0. apply nobad_bad. intros k u ho. specialize (hb k u ho).
      exact (proj1 (Forall_forall _ _) (bad_case_branches _ _ _ _ _ _ hb) b0 hb0). }
    destruct (case_zas o env r prefix n cs cds brs hrb Hnf ltac:(lia) ltac:(lia)
      (fun c q rhs h => rule_rhs_closed env i r c q rhs Hr h) hbb) as (zas & hz & hzr).
    destruct (rd_body_case o dsT X _ p brs zas ltac:(lia) hr e hc hz) as (Q & W & hW & hQ & hcr).
    exists Q, W. split; [exact hW|]. split; [exact hQ|]. left.
    destruct hcr as (ci' & P & brsY & -> & h1 & h2 & h4).
    exists ci', P, brsY. split; [reflexivity|]. split; [exact h1|]. split; [exact h2|].
    clear -h4 hzr hrb Hnf. revert brs zas brsY h4 hzr hrb. induction Hnf as [|c cd cs' cds' hcd hnf' ih];
      intros brs zas brsY h4 hzr hrb.
    { cbn [combine] in hzr, hrb |- *. inversion hrb. subst brs. inversion hzr. subst zas. cbn [combine] in h4.
      inversion h4. constructor. }
    cbn [combine] in hzr, hrb |- *. inversion hrb as [|? br ? brs' hbr hrb']; subst.
    inversion hzr as [|? za ? zas' (q & hq & hza) hzr']; subst. cbn [combine] in h4.
    inversion h4 as [|? bq ? brsY' (hl & y & hy1 & hy2 & hy3) h4']; subst. constructor.
    + cbn [fst snd] in hl, hy1, hy3, hza |- *. destruct hbr as (q' & rhs' & hq' & ->). cbn [bcontext] in hl.
      assert (el : List.length (map decl_name (Env.cstr_args cd)) = xk_nfields c) by (rewrite List.length_map; exact hcd).
      change (snd (c, cd)) with cd in hl. rewrite el in hl. change (fst (c, cd)) with c in hq |- *. split; [exact hl|].
      exists q, (fst za), y. split; [exact hq|].
      split; [now rewrite hy1, hza|]. split; [exact hy2|exact hy3].
    + eapply (ih hnf'); eassumption.
  - assert (hpr : plainb rhs = true) by now destruct hq as (_ & _ & _ & h).
    destruct (rd_body_single o dsT X rhs (vars prefix n ++ fs)%list hr e hc) as (Q & W & hW & hQ & hsr).
    + unfold vars, list_init. destruct prefix eqn:hp; [lia|]. discriminate.
    + rewrite forallb_app. apply andb_true_intro. split; [apply vars_tatom_lt; unfold n in *; lia|exact hlt].
    + exact hlast.
    + exact hpr.
    + apply (pclosed_mono rhs hpr 0); [lia|exact (rule_rhs_closed env i r c q rhs Hr hq)].
    + apply nobad_bad. intros k u ho. exact (bad_mkApps_head k u _ _ (hb k u ho)).
    + exists Q, W. split; [exact hW|]. split; [exact hQ|]. right. destruct hsr as (y & -> & hy1 & hy2).
      exists c, cd, q, rhs, y, fs. split; [reflexivity|]. split; [reflexivity|]. split; [exact hq|].
      split; [reflexivity|]. split; [exact hy1|]. split; [exact hy2|]. split; [exact hfs|]. split; [exact hlast|].
      rewrite forallb_app. apply andb_true_intro. split; [|now apply forallb_Forall_iff].
      unfold vars, list_init. rewrite forallb_map. apply forallb_forall. reflexivity.
Qed.

End Body.

Lemma args_of_exportable prefix total nf : forallb exportable (args_of prefix total nf) = true.
Proof.
  unfold args_of, vars, list_init. rewrite forallb_app, !forallb_map. apply andb_true_intro. split;
    apply forallb_forall; intros; reflexivity.
Qed.

Lemma length_args_of prefix total nf : List.length (args_of prefix total nf) = prefix + nf.
Proof. unfold args_of, vars, list_init. now rewrite List.length_app, !List.length_map, !length_seq. Qed.

Lemma firstn_skipn_app {A} (l1 l2 : list A) k : List.length l1 = k -> firstn k (l1 ++ l2)%list = l1 /\
  skipn k (l1 ++ l2)%list = l2.
Proof.
  intros <-. induction l1 as [|x l1 ih]; [split; reflexivity|]. cbn [List.length firstn skipn List.app].
  destruct ih as [h1 h2]. now rewrite h1, h2.
Qed.

(** The rule heads, read off the body ([case_heads], [single_head]). *)
Lemma heads_ok env r ii np prefix n ni cs cds W ctors' :
  body_ok env r ii np prefix n ni cs cds W -> 0 < prefix -> prefix <= n ->
  Forall2 (fun c cd' => count_after np (Env.cstr_type cd') = xk_nfields c) cs ctors' ->
  Forall2 (fun c cd => List.length (Env.cstr_args cd) = xk_nfields c) cs cds ->
  (forall cd cd', cds = [cd] -> ctors' = [cd'] -> Forall2 (fun a a' => forall j, j < List.length (Env.cstr_args cd) ->
     is_rel j a = is_rel j a') (Env.cstr_indices cd) (Env.cstr_indices cd')) ->
  exists heads, (match case_heads ii np prefix n ctors' W with Some hs => Some hs
    | None => single_head ii np prefix n ni ctors' W end) = Some heads /\
  Forall2 (fun c y => exists q rhs, rule_q env r c q rhs /\ plainb y = true /\ er y = er (norm_term rhs)) cs heads.
Proof.
  intros hb hp hpn hct hcds hidx.
  destruct hb as [(ci' & P & brsY & -> & h1 & h2 & h4)|
    (c & cd & q & rhs & y & fs & -> & -> & hq & -> & hy & hey & hfs & _)].
  - assert (hlb : List.length brsY = List.length ctors').
    { rewrite <- (Forall2_length h4), length_combine, <- (Forall2_length hcds), Nat.min_id. exact (Forall2_length hct). }
    cbn [case_heads]. rewrite h1, h2, eq_inductive_refl, Nat.eqb_refl, hlb, Nat.eqb_refl. cbn [andb].
    match goal with |- context [omap ?F (combine ctors' brsY)] => set (f := F) end.
    assert (gen : forall cs cds brsY ctors',
      Forall2 (fun ccd bq => List.length (bcontext bq) = xk_nfields (fst ccd) /\
        exists q rhs y, rule_q env r (fst ccd) q rhs /\ bbody bq = mkApps y (args_of prefix n (xk_nfields (fst ccd))) /\
          plainb y = true /\ er y = er (norm_term rhs)) (combine cs cds) brsY ->
      Forall2 (fun c cd' => count_after np (Env.cstr_type cd') = xk_nfields c) cs ctors' ->
      Forall2 (fun c cd => List.length (Env.cstr_args cd) = xk_nfields c) cs cds ->
      exists heads, omap f (combine ctors' brsY) = Some heads /\
        Forall2 (fun c y => exists q rhs, rule_q env r c q rhs /\ plainb y = true /\ er y = er (norm_term rhs)) cs heads).
    { clear -hp hpn. intros cs. induction cs as [|c cs ih]; intros cds brsY ctors' h4 hct hcds.
      { inversion hct; subst. cbn [combine] in h4 |- *. inversion h4; subst. now exists []. }
      inversion hct as [|? cd' ? ctors'' hc hct']; subst. inversion hcds as [|? cd ? cds' hcd hcds']; subst.
      cbn [combine] in h4. inversion h4 as [|? bq ? brsY' (hl & q & rhs & y & hq & hbq & hy & hey) h4']; subst.
      destruct (ih cds' brsY' ctors'' h4' hct' hcds') as (heads & hh & hhs).
      exists (y :: heads). split; [|constructor; [now exists q, rhs|exact hhs]].
      cbn [combine omap]. unfold f at 1. cbn [fst] in hl, hbq. rewrite hc, hl, Nat.eqb_refl. cbn [negb].
      rewrite hbq, split_args_mkApps; [|exact hy|apply length_args_of|unfold args_of, vars, list_init; destruct prefix;
        [lia|]; discriminate].
      cbn [fst snd]. replace (terms_eqb _ _) with true by (symmetry;
        apply terms_eqb_refl, (args_of_exportable prefix n (xk_nfields c))).
      rewrite hh. reflexivity. }
    destruct (gen cs cds brsY ctors' h4 hct hcds) as (heads & hh & hhs). exists heads. rewrite hh. now split.
  - inversion hct as [|? cd' ? ctors'' hc hct']; subst. inversion hct'; subst.
    inversion hcds as [|? ? ? ? hcd _]; subst.
    assert (hlfs : List.length fs = xk_nfields c).
    { destruct hfs as [->|hfs]; [unfold eta_projs, list_init; now rewrite List.length_map, length_seq, hcd|].
      rewrite <- hcd. exact (proj1 (indexed_fields_bound _ _ _ _ _ _ hfs)). }
    assert (hne : (vars prefix n ++ fs)%list <> []) by (unfold vars, list_init; destruct prefix; [lia|]; discriminate).
    assert (hca : case_heads ii np prefix n [cd'] (mkApps y (vars prefix n ++ fs)%list) = None).
    { destruct (isApp y) eqn:ha.
      - destruct y; try discriminate ha. destruct (vars prefix n ++ fs)%list; [congruence|reflexivity].
      - rewrite mkApps_tApp; [reflexivity|exact ha|now destruct (vars prefix n ++ fs)%list]. }
    rewrite hca. exists [y]. split; [|constructor; [now exists q, rhs|constructor]].
    cbn [single_head]. rewrite hc.
    assert (hlv : List.length (vars prefix n) = prefix) by (unfold vars, list_init; now rewrite List.length_map, length_seq).
    rewrite split_args_mkApps; [|exact hy|now rewrite List.length_app, hlv, hlfs|exact hne]. cbn [fst snd].
    destruct (firstn_skipn_app (vars prefix n) fs prefix hlv) as [-> ->].
    replace (terms_eqb (vars prefix n) (vars prefix n)) with true
      by (symmetry; apply terms_eqb_refl; unfold vars, list_init; rewrite forallb_map; apply forallb_forall; reflexivity).
    cbn [andb]. destruct hfs as [->|hfs].
    + rewrite <- hcd.
      replace (terms_eqb _ (eta_fields ii np (List.length (Env.cstr_args cd)))) with true; [reflexivity|].
      symmetry. apply terms_eqb_refl. unfold eta_fields, eta_projs, list_init. rewrite forallb_map.
      apply forallb_forall. reflexivity.
    + rewrite <- hcd, <- (indexed_fields_ext cd cd' _ _ _ _ (hidx cd cd' eq_refl eq_refl)), hfs.
      replace (terms_eqb fs fs) with true; [now rewrite orb_true_r|]. symmetry. apply terms_eqb_refl.
      destruct (indexed_fields_bound _ _ _ _ _ _ hfs) as [_ hb]. apply forallb_forall. intros x hx.
      destruct (proj1 (Forall_forall _ _) hb x hx) as (j & -> & _). reflexivity.
Qed.

Lemma rule_q_det env r c q rhs q' rhs' : rule_q env r c q rhs -> rule_q env r c q' rhs' -> q = q' /\ rhs = rhs'.
Proof.
  intros (h1 & _ & h3 & _) (h1' & _ & h3' & _). rewrite h1 in h1'. injection h1' as <-. split; [reflexivity|congruence].
Qed.

(** The references of the rules' right-hand sides are those of the body. *)
Lemma refs_yform (P : kername -> Prop) env r ii npars prefix n ni cs cds p Y :
  yform r env ii npars prefix n ni cs cds p Y -> Forall P (term_refs Y) ->
  forall c q rhs, In c cs -> rule_q env r c q rhs -> Forall P (term_refs rhs).
Proof.
  destruct 1 as [brs hrb hlen|c0 cd q0 rhs0 fs -> -> hq0 _ _ _ _ _]; intros hP c q rhs hc hq.
  - cbn [term_refs] in hP. apply Forall_app in hP as [_ hP].
    apply (proj1 (LeanTranslateRun.Forall_flat_map _ _ _)) in hP.
    assert (hin : exists cd, In (c, cd) (combine cs cds)).
    { clear -hc hlen. revert cds hlen. induction cs as [|c' cs ih]; intros cds hlen; [destruct hc|].
      destruct cds as [|cd cds]; [discriminate hlen|].
      destruct hc as [<-|hc]; [exists cd; now left|]. destruct (ih hc cds ltac:(cbn in hlen; lia)) as (cd' & h).
      exists cd'. now right. }
    destruct hin as (cd & hin). destruct (Forall2_In_l _ _ _ _ hrb hin) as (br & hbr & q' & rhs' & hq' & ->).
    destruct (rule_q_det _ _ _ _ _ _ _ hq hq') as [<- <-].
    pose proof (proj1 (Forall_forall _ _) hP _ hbr) as h. cbn [bbody] in h. rewrite term_refs_mkApps in h.
    now apply Forall_app in h as [h _].
  - destruct hc as [<-|[]]. destruct (rule_q_det _ _ _ _ _ _ _ hq hq0) as [<- <-].
    rewrite term_refs_mkApps in hP. now apply Forall_app in hP as [hP _].
Qed.

Lemma canon_rec_input i r : rec_in ds i r ->
  exists r0, canon_rec_at H (map (fun c => canon_name (xk_name c)) (xi_ctors i)) 0 r = Some r0.
Proof.
  intros [hi hrin]. destruct (canon_x_parts _ _ Hcanon) as (xs0 & ho & _ & _). apply omap_Forall2 in ho.
  destruct (Forall2_In_l _ _ _ _ ho hi) as (y0 & _ & hy0). cbn [canon_decl_at] in hy0.
  destruct (cenv_at (xi_univs i) 0) as [ce0|]; [|discriminate]. destruct canon_term; [|discriminate].
  destruct pi_names as [ps|]; [|discriminate]. destruct (omap (canon_ctor H ce0 ps) (xi_ctors i)) as [cs0|] eqn:hcs;
    [|discriminate].
  destruct (omap (canon_rec_at H (map xk_name cs0) 0) (xi_recs i)) as [rs0|] eqn:hrs; [|discriminate].
  apply omap_Forall2 in hrs. destruct (Forall2_In_l _ _ _ _ hrs hrin) as (r0 & _ & hr0).
  rewrite (canon_ctor_names _ _ _ _ _ hcs) in hr0. now exists r0.
Qed.

Definition canon_rule (ce : cenv) (q : xrule) : option xrule :=
  match option_map (contract_x H) (canon_expr ce (xru_rhs q)) with
  | Some rhs => Some {| xru_ctor := canon_name (xru_ctor q); xru_nfields := xru_nfields q; xru_rhs := rhs |}
  | None => None
  end.

Lemma canon_rec_unfold ctors m r y : canon_rec_at H ctors m r = Some y ->
  exists ce tyx rs out, cenv_at (xrec_univs r) m = Some ce /\ canon_expr ce (xrec_type r) = Some tyx /\
    omap (canon_rule ce) (xrec_rules r) = Some rs /\ order_rules ctors rs = Some out /\
    y = {| xrec_name := canon_name (xrec_name r); xrec_univs := ce_canon ce; xrec_type := contract_x H tyx;
           xrec_rules := out; xrec_nparams := xrec_nparams r; xrec_nindices := xrec_nindices r;
           xrec_nmotives := xrec_nmotives r; xrec_nminors := xrec_nminors r |}.
Proof.
  unfold canon_rec_at. destruct (cenv_at (xrec_univs r) m) as [ce|] eqn:hce; [|discriminate].
  unfold canon_term. destruct (canon_expr ce (xrec_type r)) as [tyx|] eqn:htyx; cbn [option_map]; [|discriminate].
  destruct (omap _ (xrec_rules r)) as [rs|] eqn:hrs; [|discriminate].
  destruct (order_rules ctors rs) as [out|] eqn:hout; [|discriminate]. intros [= <-].
  exists ce, tyx, rs, out. repeat split; first [reflexivity|assumption].
Qed.

Lemma Forall2_trans3 {A B C} (R1 : A -> B -> Prop) (R2 : B -> C -> Prop) (R : A -> C -> Prop) l1 l2 l3 :
  (forall a b c, R1 a b -> R2 b c -> R a c) -> Forall2 R1 l1 l2 -> Forall2 R2 l2 l3 -> Forall2 R l1 l3.
Proof.
  intros h h1. revert l3. induction h1 as [|a b l1 l2 hab _ ih]; intros l3 h2; inversion h2; subst; constructor; eauto.
Qed.

Lemma Forall2_skipn {A B} (R : A -> B -> Prop) n l l' : Forall2 R l l' -> Forall2 R (skipn n l) (skipn n l').
Proof.
  intros h. induction h as [|x y l l' hxy h ih] in n |- *; destruct n; cbn;
    [constructor|constructor|now constructor|].
  apply ih.
Qed.

Lemma params_length_erase n t t' : er t = er t' -> List.length (params_of n t) = List.length (params_of n t').
Proof. intros e. rewrite <- (length_map er_decl), (params_erase n t t' e). apply length_map. Qed.

(** The constructors of the checked block, from those of the translation. *)
Lemma blocks_ctors i mi mb b mb0 b0 m' b' : In (XDInd i) ds ->
  good_ind ds (fun _ => True) i mi (Env.InductiveDecl mb) -> Env.ind_bodies mb = [b] ->
  good_ind ds (fun c => Pres (ctor_params_name (xk_name c) mi)) i mi (Env.InductiveDecl mb0) ->
  Env.ind_bodies mb0 = [b0] -> Forall Pres (decl_refs (Env.InductiveDecl mb0)) ->
  Env.ind_npars m' = xi_nparams i ->
  Forall2 (fun cb cb' => Env.cstr_name cb' = Env.cstr_name cb /\
    ctor_clause i mi (Env.ind_universes mb0) cb cb' /\
    Forall2 (fun a a' => forall j, j < List.length (Env.cstr_args cb) -> is_rel j a' = is_rel j a)
      (Env.cstr_indices cb) (Env.cstr_indices cb')) (Env.ind_ctors b0) (Env.ind_ctors b') ->
  Forall2 (fun c cd' => count_after (xi_nparams i) (Env.cstr_type cd') = xk_nfields c /\
    name_of_string (Env.cstr_name cd') = canon_name (xk_name c)) (xi_ctors i) (Env.ind_ctors b') /\
  (forall cd cd', Env.ind_ctors b = [cd] -> Env.ind_ctors b' = [cd'] ->
    Forall2 (fun a a' => forall j, j < List.length (Env.cstr_args cd) -> is_rel j a = is_rel j a')
      (Env.cstr_indices cd) (Env.cstr_indices cd')).
Proof.
  intros hi (_ & env & uctx & hu & mb1 & b1 & [= <-] & _ & _ & _ & hb1 & _ & _ & (ty & hty & _ & _ & heA) &
    _ & _ & _ & hcs) hb
    (hm0 & env0 & uc0 & hu0 & mb2 & b2 & [= <-] & _ & _ & _ & hb2 & hmu0 & _ & (ty0 & hty0 & _ & _ & heA0) &
      hlen0 & _ & _ & hcs0) hb0 hpr0 hnp' hcs'.
  rewrite hb in hb1. injection hb1 as <-. rewrite hb0 in hb2. injection hb2 as <-.
  rewrite hu in hu0. injection hu0 as e1 e2. subst env0 uc0. rewrite hty in hty0. injection hty0 as <-.
  rewrite hmu0 in hcs'.
  eapply Forall2_impl in hcs';
    [|intros cb cb' (h1 & h2 & h3); exact (conj h1 (conj (ctor_clause_uplain _ _ _ _ _ h2) h3))].
  split.
  - cbn [decl_refs] in hpr0. rewrite hb0 in hpr0. cbn [flat_map] in hpr0. rewrite app_nil_r in hpr0.
    apply Forall_app_inv in hpr0 as [_ hprC]. clear hcs.
    assert (gen : forall l lb lb', incl l (xi_ctors i) ->
      Forall2 (fun c => good_ctor ds env (params_of (xi_nparams i) (Env.ind_type b0))
        (Pres (ctor_params_name (xk_name c) mi)) c) l lb ->
      Forall2 (fun cb cb' => Env.cstr_name cb' = Env.cstr_name cb /\ ctor_clause i mi uctx cb cb' /\
        Forall2 (fun a a' => forall j, j < List.length (Env.cstr_args cb) -> is_rel j a' = is_rel j a)
          (Env.cstr_indices cb) (Env.cstr_indices cb')) lb lb' ->
      Forall Pres (flat_map (fun cb => term_refs (Env.cstr_type cb)) lb) ->
      Forall2 (fun c cd' => count_after (xi_nparams i) (Env.cstr_type cd') = xk_nfields c /\
        name_of_string (Env.cstr_name cd') = canon_name (xk_name c)) l lb').
    { intros l lb lb' hl h2. revert lb'. induction h2 as [|c cb l lb hg _ ih]; intros l3 h3 hpc;
        inversion h3 as [|? cb' ? lb' (hn' & hcl & _) h3']; constructor.
      - cbn [flat_map] in hpc. apply Forall_app_inv in hpc as [hp1 _]. split.
        + exact (ctor_count i mi env uctx b0 hi hm0 hu hlen0 c cb cb' (hl c (or_introl eq_refl)) hg
            hp1 hcl).
        + pose proof hg as (hn & _). rewrite hn', hn. reflexivity.
      - cbn [flat_map] in hpc. apply Forall_app_inv in hpc as [_ hp2].
        apply ih; [intros z hz; apply hl; now right|exact h3'|exact hp2]. }
    exact (gen _ _ _ (incl_refl _) hcs0 hcs' hprC).
  - intros cd cd' e e'. rewrite e in hcs. rewrite e' in hcs'. destruct (xi_ctors i) as [|c [|]]; inversion hcs; subst.
    + inversion H4; subst. destruct (Env.ind_ctors b0) as [|cb0 [|]]; inversion hcs0; subst; [|inversion H6].
      inversion hcs'; subst. destruct H5 as (_ & _ & hidx).
      destruct H2 as (_ & hargs & hind & _ & _ & _ & t & cty & ht & _ & hpc & hec & hR & _).
      destruct H3 as (_ & hargs0 & hind0 & _ & _ & _ & t0 & cty0 & ht0 & _ & hpc0 & hec0 & hR0 & _).
      rewrite ht in ht0. injection ht0 as <-.
      assert (he : er (Env.cstr_type cd) = er (Env.cstr_type cb0)).
      { apply (erase_rename _ _ _ _ _ _ (params_erase _ _ _ ltac:(now rewrite heA,
          heA0)) ltac:(now rewrite hec, hec0)
          hR hR0). }
      pose proof (indices_erase (Env.cstr_type cd) (Env.cstr_type cb0) he) as hie.
      apply (Forall2_skipn _ (List.length (params_of (xi_nparams i) (Env.ind_type b)))) in hie.
      rewrite <- hind in hie.
      rewrite (params_length_erase _ _ _ ltac:(now rewrite heA, heA0)), <- hind0 in hie.
      eapply Forall2_trans3; [|exact hie|exact hidx]. intros a a0 a' h1 h2 j hj. rewrite h1, h2; [reflexivity|]. lia.
    + match goal with h : Forall2 _ (_ :: _) [] |- _ => inversion h end.
Qed.

(** The rules read from the rule heads are the input's in normal form,
    in the order of the constructors. *)
Lemma rules_ok env r m uctx ce rs out np cs ctors' heads :
  universe_context (xrec_univs r) m = IOk (env, uctx) -> cenv_at (xrec_univs r) m = Some ce ->
  Forall (fun q => core_e (xru_rhs q)) (xrec_rules r) ->
  omap (canon_rule ce) (xrec_rules r) = Some rs -> order_rules (map (fun c => canon_name (xk_name c)) cs) rs = Some out ->
  Forall2 (fun c cd' => count_after np (Env.cstr_type cd') = xk_nfields c /\
    name_of_string (Env.cstr_name cd') = canon_name (xk_name c)) cs ctors' ->
  Forall2 (fun c y => exists q rhs, rule_q env r c q rhs /\ plainb y = true /\ er y = er (norm_term rhs) /\
    Forall Pres (term_refs rhs)) cs heads ->
  omap (fun '(cd, h) => rule_of G (bea (xrec_univs r) m) np cd h) (combine ctors' heads) = Some out.
Proof.
  intros hu hce hcore hrs hout hct hhs. apply order_rules_nth in hout. apply omap_Forall2 in hrs.
  revert ctors' heads out hct hhs hout. induction cs as [|c cs ih]; intros ctors' heads out hct hhs hout.
  { inversion hct; subst. inversion hhs; subst. inversion hout; subst. reflexivity. }
  inversion hct as [|? cd' ? ctors'' [hc hn] hct']; subst.
  inversion hhs as [|? y ? heads' (q & rhs & hq & hy & hey & hpr) hhs']; subst.
  cbn [map] in hout. inversion hout as [|? o ? out' ho hout']; subst.
  cbn [combine omap]. rewrite (ih ctors'' heads' out' hct' hhs' hout').
  pose proof hq as (hfq & hnfq & htq & hpq).
  assert (hqin : In q (xrec_rules r)) by (apply (filter_In (fun q => name_eqb (xru_ctor q) (xk_name c))); rewrite hfq;
    now left).
  destruct (Forall2_In_l _ _ _ _ hrs hqin) as (o' & ho'in & ho').
  unfold canon_rule in ho'. destruct (canon_expr ce (xru_rhs q)) as [x|] eqn:hx; cbn [option_map] in ho'; [|discriminate].
  injection ho' as <-.
  assert (hname : canon_name (xru_ctor q) = canon_name (xk_name c)).
  { assert (hin : In q (filter (fun q => name_eqb (xru_ctor q) (xk_name c)) (xrec_rules r))) by (rewrite hfq; now left).
    apply filter_In in hin as [_ e]. apply name_eqb_eq in e. now rewrite e. }
  assert (e : {| xru_ctor := canon_name (xru_ctor q); xru_nfields := xru_nfields q; xru_rhs := contract_x H x |} = o).
  { apply (filter_singleton_in _ rs _ _ ho ho'in). cbn [xru_ctor]. rewrite hname. apply name_eqb_eq. reflexivity. }
  subst o. unfold rule_of.
  assert (hread : lean_of_term G (bea (xrec_univs r) m) y = Some (contract_x H x)).
  { rewrite <- read_erase_plain, hey, read_erase_plain by (try exact hy; unfold norm_term; rewrite erase_pinvert_plain,
      strip_casts_plain by exact hpq; exact (proj1 (plainb_contract _ hpq))).
    exact (read_normed _ _ env uctx ce (xru_rhs q) rhs rhs x hu hce (proj1 (Forall_forall _ _) hcore q hqin) hx htq hpq hpq
      eq_refl hpr). }
  rewrite hread. cbn. rewrite hn, hc, hname, hnfq. reflexivity.
Qed.

Lemma Forall2_impl_l {A B} (R R' : A -> B -> Prop) l1 l2 :
  (forall a b, In a l1 -> R a b -> R' a b) -> Forall2 R l1 l2 -> Forall2 R' l1 l2.
Proof. intros h h2. induction h2 as [|a b l1 l2 hab _ ih]; constructor; [apply h; [now left|exact hab]|].
  apply ih. intros a' b' ha. apply h. now right. Qed.

Lemma lambdas_cons q Q W : lambdas (q :: Q) W = tLambda (decl_name q) (decl_type q) (lambdas Q W).
Proof. reflexivity. Qed.

Lemma name_eqb_refl n : name_eqb n n = true.
Proof. now apply name_eqb_eq. Qed.

Lemma bname_eqb_refl na : bname_eqb na na = true.
Proof. destruct na; [reflexivity|apply string_eqb_refl]. Qed.

(** The binders of the body read are the products of the type. *)
Lemma same_context_out Q dsT : ctx_out Q dsT -> Forall (fun d => plainb (decl_type d) = true) dsT ->
  same_context (map (fun d => vass (decl_name d) (decl_type d)) Q) (map (vass_map norm_term) dsT) = true.
Proof.
  intros hQ hp. unfold same_context. rewrite !List.length_map, (Forall2_length hQ), Nat.eqb_refl. cbn [andb].
  induction hQ as [|q d l l' (hn & hpq & heq) _ ih]; [reflexivity|]. inversion hp as [|? ? hpd hp']; subst.
  cbn [map forallb2]. rewrite (ih hp'), andb_true_r. unfold LeanBack.same_decl.
  cbn [decl_name decl_type decl_body vass vass_map]. rewrite hn, bname_eqb_refl. cbn [andb].
  assert (hpn : plainb (norm_term (decl_type d)) = true).
  { unfold norm_term. rewrite erase_pinvert_plain, strip_casts_plain by exact hpd. now apply plainb_contract. }
  unfold same_upto_relevance. rewrite (norm_erase_eq _ _ hpq hpn heq). apply same_term_refl.
  apply exportable_erase, norm_term_exportable, norm_term_exportable, plain_exportable, hpd.
Qed.

Lemma back_rec_ok i r m cb : rec_in ds i r -> good_rec ds i r m (Env.ConstantDecl cb) ->
  Forall Pres (decl_refs (Env.ConstantDecl cb)) -> Pres (kn_rec (xrec_name r) m) ->
  exists mi y, canon_rec_at H (map (fun c => canon_name (xk_name c)) (xi_ctors i)) m r = Some y /\
    back_rec G (bea (xrec_univs r) m) (kn_rec (xrec_name r) m)
      (ExportJsonEnv.canon_cst (map_cst_terms norm_term cb)) = Some (kn (xi_name i) mi, y).
Proof.
  intros hr hg hpr hpk. pose proof hr as [hi hrin].
  destruct hg as (hm & env & uctx & hu & cb' & [= <-] & hcu & T & hT & hpT & hpY & heY &
    hmot & hnp & hni & hnmin & hnrules & hg).
  cbv zeta in hg.
  destruct hg as (htot & ius & mb & b & p & brs & B0 & B & hius & hgi & hbmb & hlen & hbrs & hB0 &
    hbody & hrB & heB).
  set (TY := Env.cst_type cb) in *. set (dsT := fst (products TY)) in *. set (n := List.length dsT) in *.
  set (mi := sort_mask ius) in *. set (ii := ind (kn (xi_name i) mi)) in *.
  cbn [decl_refs Env.cst_type Env.cst_body] in hpr. rewrite hbody in hpr. apply Forall_app in hpr as [hprT hprB].
  (* the normal form *)
  set (ctorsN := map (fun c => canon_name (xk_name c)) (xi_ctors i)).
  destruct (canon_rec_input i r hr) as (r0 & hr0). destruct (canon_rec_mask ctorsN m r r0 hr0 hm) as (y & hy).
  exists mi, y. split; [exact hy|].
  destruct (canon_rec_unfold _ _ _ _ hy) as (ce & tyx & rs & out & hce & htyx & hrs & hout & ->).
  (* the major premise and the block *)
  destruct (major_head env T TY i r ius hr hT hpY heY hius htot)
    as ((dd & u & hdd & hhead) & hpi).
  pose proof (hpi Pres hprT) as hpki.
  destruct (lookup_ind i mi hi hpki) as (dG & hlG & mb0 & b0 & hgi0 & hb0 & hprI & m' & b' & -> & hfin &
    hnpG & huniv & hvar & hb' & hty' & hcs').
  assert (hblock : block_of G (kn (xi_name i) mi) = Some (m', b')) by (unfold block_of, block_body; now rewrite hlG, hb').
  assert (hnpG' : Env.ind_npars m' = xi_nparams i).
  { rewrite hnpG. destruct hgi0 as (_ & _ & _ & _ & mb1 & b1 & [= <-] & _ & h & _). exact h. }
  destruct (blocks_ctors i mi mb b mb0 b0 m' b' hi hgi hbmb hgi0 hb0 hprI hnpG' hcs') as [hct hidx].
  destruct (ctor_nfields _ i mi mb b hgi hbmb) as (hnf & hil & hnpm).
  pose proof hgi0 as (_ & envI & uctxI & huI & mb1 & b1 & [= <-] & hfin0 & hnp0' & _ & hb1 & _ & _ &
    (tyI & htyI & hptyI & hpI & heI) & hlenI & _).
  rewrite hb0 in hb1. injection hb1 as <-.
  (* the body *)
  destruct (rec_body_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB0) as (Y & own & hown & hB0e & hbad & hform).
  pose proof (yform_of env i r mi mb b p brs Y n ii hr hgi hbmb hlen htot hni hbrs hform) as hyf.
  assert (hclY : pclosed 0 TY = true).
  { destruct (Hrec i r hr) as (hcl & _). rewrite <- (shape_erase TY 0 hpY), heY, (shape_erase T 0 hpT).
    exact (tr_shape _ _ _ _ 0 hT hcl). }
  pose proof (body_read env i r ii (Env.ind_npars mb) (xrec_nindices r) (xi_ctors i) (Env.ind_ctors b) dsT hr htot hnf)
    as BR.
  pose proof (refs_yform Pres env r ii (Env.ind_npars mb) (xrec_nparams r + 1 + xrec_nminors r) n (xrec_nindices r)
    (xi_ctors i) (Env.ind_ctors b)) as RY.
  assert (hcin : ctx_in None 0 dsT) by (apply ctx_in_types; [exact hpY|exact hclY|]; apply Forall_forall; reflexivity).
  set (k := kn_rec (xrec_name r) m) in *.
  assert (hbody_read : exists Q W, ctx_out Q dsT /\
      body_ok env r ii (Env.ind_npars mb) (xrec_nparams r + 1 + xrec_nminors r) n (xrec_nindices r) (xi_ctors i)
        (Env.ind_ctors b) W /\
      (forall c q rhs, In c (xi_ctors i) -> rule_q env r c q rhs -> Forall Pres (term_refs rhs)) /\
      if xi_recursive i then exists D', norm_term B = tFix [D'] 0 /\ rarg D' = n - 1 /\
        binder_name (dname D') = binder_name (binder (xrec_name r)) /\
        same_upto_relevance (dtype D') (norm_term TY) = true /\
        unabstract (tConst k own) 0 (dbody D') = Some (lambdas Q W)
      else norm_term B = lambdas Q W).
  { rewrite <- term_refs_erd, heB, term_refs_erd in hprB. rewrite hB0e in heB, hprB.
    destruct (xi_recursive i) eqn:hrec.
    - destruct (body_lift env i r ii (Env.ind_npars mb) (xrec_nindices r) (xi_ctors i) (Env.ind_ctors b) dsT hr htot hnf
        p Y hyf) as (p' & hyf').
      assert (hlam : lift0 1 (lambdas dsT Y) = lambdas dsT (lift 1 n Y)) by exact (lift_ctx_in None 1 0 dsT Y hcin).
      pose proof (hbad eq_refl) as hb. rewrite hlam in hb. destruct (bad_lambdas _ _ _ _ hb) as [hbt hbY].
      cbn [term_refs flat_map dtype dbody] in hprB. rewrite app_nil_r in hprB. apply Forall_app in hprB as [_ hprB].
      apply (refs_unabstract Pres k _ 0) in hprB; [|exact hpk]. rewrite hlam in hprB.
      apply refs_lambdas_inv in hprB.
      destruct (erd_tFix_inv B _ hrB heB) as (D' & -> & hn' & het & heb & ha & hrt & hrb).
      cbn [dtype dbody dname rarg] in hn', het, heb, ha. rewrite hlam in heb.
      destruct (BR (Some (k, own)) p' (lift 1 n Y) (dbody D') hyf') as (Q & W & hW & hQ & hok).
      + apply ctx_in_types; [exact hpY|exact hclY|]. eapply Forall_impl; [exact hbt|]. intros d hd. cbn. now rewrite hd.
      + intros k' u' [= <- <-]. exact hbY.
      + exact hrb.
      + exact heb.
      + exists Q, W. split; [exact hQ|]. split; [exact hok|]. split; [exact (RY _ _ hyf' hprB)|].
        exists (map_def norm_term norm_term D'). split; [reflexivity|]. cbn [map_def dname dtype dbody rarg].
        split; [exact ha|]. split; [exact hn'|]. split.
        * destruct (ann_plain _ _ hrt het hpY) as [hpt het'].
          unfold same_upto_relevance. rewrite (norm_erase_eq (norm_term (dtype D')) (norm_term TY)).
          -- apply same_term_refl. apply exportable_erase, norm_term_exportable, norm_term_exportable, plain_exportable, hpY.
          -- unfold norm_term at 1. rewrite erase_pinvert_plain, strip_casts_plain by exact hpt.
             exact (proj1 (plainb_contract _ hpt)).
          -- unfold norm_term at 1. rewrite erase_pinvert_plain, strip_casts_plain by exact hpY.
             exact (proj1 (plainb_contract _ hpY)).
          -- now apply norm_erase_eq.
        * exact hW.
    - apply refs_lambdas_inv in hprB.
      destruct (BR None p Y B hyf) as (Q & W & hW & hQ & hok).
      + exact hcin.
      + intros k' u' e. discriminate e.
      + exact hrB.
      + exact heB.
      + exists Q, W. split; [exact hQ|]. split; [exact hok|]. split; [exact (RY _ _ hyf hprB)|].
        cbn [rd] in hW. now injection hW as ->. }
  destruct hbody_read as (Q & W & hQ & hok & hrefs & hBshape).
  rewrite hnpm in hok.
  assert (hQlen : List.length Q = n) by exact (Forall2_length hQ).
  (* the heads *)
  destruct (heads_ok env r ii (xi_nparams i) _ n (xrec_nindices r) (xi_ctors i) (Env.ind_ctors b) W
    (Env.ind_ctors b') hok
    ltac:(lia) ltac:(lia) ltac:(eapply Forall2_impl; [exact hct|]; now intros ? ? [h _]) hnf hidx) as (heads & hheads & hhs).
  set (dsN := fst (products (norm_term TY))).
  assert (hdsN : dsN = map (vass_map norm_term) dsT) by (unfold dsN; now rewrite products_norm by exact hpY).
  assert (hsame : same_context (map (fun d => vass (decl_name d) (decl_type d)) Q) dsN = true).
  { rewrite hdsN. apply same_context_out; [exact hQ|exact (proj1 (plain_products TY hpY))]. }
  assert (hlenN : List.length dsN = n) by (rewrite hdsN; apply List.length_map).
  assert (hnct : List.length (Env.ind_ctors b') = xrec_nminors r).
  { rewrite <- (Forall2_length hct), hnmin. reflexivity. }
  assert (hcount : count_after (xi_nparams i) (Env.ind_type b') = xrec_nindices r).
  { unfold count_after. rewrite hty', norm_products by exact hpI. rewrite hlenI, hni. lia. }
  assert (hrh : rec_heads G k (ExportJsonEnv.canon_cst (map_cst_terms norm_term cb)) = Some (ii, dsN, heads)).
  { unfold rec_heads. unfold k at 1. rewrite decode_kn_rec.
    cbn [ExportJsonEnv.canon_cst map_cst_terms Env.cst_body Env.cst_type option_map]. rewrite hbody.
    fold TY. assert (hl' : List.length (fst (products (norm_term TY))) = List.length (fst (products TY)))
      by (rewrite products_norm by exact hpY; apply List.length_map).
    rewrite hl', hdd, hhead. unfold ii, LeanQuotient.ind. cbv beta iota. cbn [option_map]. fold mi. rewrite hblock.
    rewrite hnpG, hnp0'.
    rewrite hnct, hcount. replace (Nat.eqb _ _) with true by (symmetry; apply Nat.eqb_eq; fold dsT; fold n;
      rewrite htot, hnp; lia).
    cbv beta iota. rewrite hfin, hfin0.
    assert (hpeel : peel_lambdas n (lambdas Q W) =
      Some (map (fun d => vass (decl_name d) (decl_type d)) Q, W)) by (rewrite <- hQlen; apply peel_lambdas_lambdas).
    fold dsN. replace (xrec_nparams r + 1 + xrec_nminors r) with (xi_nparams i + 1 + xrec_nminors r) in hheads
      by now rewrite hnp.
    unfold ii, LeanQuotient.ind in hheads. fold dsT n.
    destruct (xi_recursive i).
    - destruct hBshape as (D' & -> & hra & hdn & hsu & hun).
      rewrite hra, Nat.eqb_refl, hsu.
      replace (name_of_binder (dname D')) with (name_of_binder (binder (xrec_name r))) by (unfold name_of_binder;
        now rewrite hdn).
      rewrite name_of_binder_binder, name_eqb_refl. cbn [andb].
      cbn [ExportJsonEnv.canon_cst map_cst_terms Env.cst_universes].
      rewrite hcu, (uplain_ne _ _ _ (Hrecn i r hr)), (own_instance_uctx _ _ _ _ _ hu hown), hun. cbv beta iota.
      cbn [negb]. rewrite hpeel. cbn [fst snd]. rewrite hsame. cbv beta iota. rewrite hheads. reflexivity.
    - rewrite hBshape. destruct Q as [|q Q']; [cbn in hQlen; lia|]. cbn [lambdas fold_right].
      fold (lambdas Q' W). cbv beta iota. rewrite <- (lambdas_cons q Q' W), hpeel. cbn [fst snd]. rewrite hsame.
      cbv beta iota. rewrite hheads. reflexivity. }
  (* the references of the rules *)
  assert (hhs' : Forall2 (fun c y => exists q rhs, rule_q env r c q rhs /\ plainb y = true /\ er y = er (norm_term rhs) /\
      Forall Pres (term_refs rhs)) (xi_ctors i) heads).
  { eapply Forall2_impl_l; [|exact hhs]. intros c y hc (q & rhs & hq & h1 & h2). exists q, rhs.
    split; [exact hq|]. split; [exact h1|]. split; [exact h2|]. exact (hrefs c q rhs hc hq). }
  destruct (uctx_at _ _ _ _ hu) as (cs & -> & hcs & henv).
  unfold back_rec. unfold k. rewrite decode_kn_rec. cbn [be_mask bea]. rewrite N.eqb_refl. cbn [negb orb].
  cbn [ExportJsonEnv.canon_cst map_cst_terms Env.cst_universes Env.cst_type].
  rewrite hcu, (uplain_ne _ _ _ (Hrecn i r hr)), univs_ok_mask by assumption.
  cbn [negb]. fold k. rewrite hrh. cbv beta iota. cbn [inductive_mind ii LeanQuotient.ind]. fold mi. rewrite hblock.
  cbv beta iota. rewrite hnpG, hnp0'.
  rewrite (rules_ok env r m _ ce rs out (xi_nparams i) (xi_ctors i) (Env.ind_ctors b') heads hu hce (proj2
    (HcoreR i r hr)) hrs hout
    hct hhs').
  fold TY.
  rewrite (read_normed _ _ env _ ce (xrec_type r) T TY tyx hu hce (proj1 (HcoreR i r hr)) htyx hT hpT hpY heY hprT).
  f_equal. f_equal. now rewrite (unmasked_ce _ _ _ hce), hcount, hnp, hmot, hnct.
Qed.

Lemma names_at_rec i r : rec_in ds i r ->
  names_at G (kn_rec (xrec_name r) 0) false = Some (map canon_name (xrec_univs r)).
Proof.
  intros hr. destruct (HNcr i r hr) as [d' hin].
  destruct (lookup_rec i r 0 hr (in_map fst _ _ hin)) as (d & hl & d0 & hg & -> & _).
  destruct hg as (_ & env & uctx & hu & cb & -> & hcu & _). destruct (uctx0 _ _ _ hu) as (cs & -> & _).
  unfold names_at. rewrite hl.
  cbn [ExportJsonEnv.canon_decl map_decl_terms is_ind_decl Bool.eqb decl_universes ExportJsonEnv.canon_cst
    map_cst_terms Env.cst_universes]. rewrite hcu, (uplain_ne _ _ _ (Hrecn i r hr)). cbn [canon_univdecl univ_names].
  clear. induction (xrec_univs r) as [|n ns ih]; [reflexivity|]. cbn [map omap]. rewrite ih. reflexivity.
Qed.

Lemma rec_same_canon i r i' r' : rec_in ds i r -> rec_in ds i' r' ->
  canon_name (xrec_name r) = canon_name (xrec_name r') -> i = i' /\ r = r'.
Proof.
  intros [hi hr] [hi' hr'] e. pose proof Hcn as hn. rewrite LeanNormProps.all_names_flat in hn.
  assert (hin1 : In (xrec_name r) (LeanNormProps.names_of (XDInd i))) by (right; apply in_app_iff; right; now apply in_map).
  assert (hin2 : In (xrec_name r') (LeanNormProps.names_of (XDInd i'))) by (right; apply in_app_iff; right;
    now apply in_map).
  pose proof (flat_map_nodup_same _ _ _ _ _ _ _ hn hi hi' hin1 hin2 (f_equal name_key e)) as [= <-].
  split; [reflexivity|]. pose proof (LeanNormProps.NoDup_flat_map_in _ _ _ _ hn hi) as hnd.
  cbn [LeanNormProps.names_of map] in hnd. inversion hnd as [|? ? _ hnd']; subst. rewrite map_app in hnd'.
  apply LeanNormProps.NoDup_app_inv in hnd' as (_ & hnd'' & _). rewrite map_map in hnd''.
  exact (NoDup_map_in_inj _ _ _ _ hnd'' hr hr' (f_equal name_key e)).
Qed.

Lemma ri_recs_some i r : rec_in ds i r ->
  KernameMap.find (name_key (canon_name (xrec_name r))) (ri_recs (raw_input_of ds)) = Some (i, r).
Proof.
  intros hr. destruct (KernameMap.find _ _) as [[i' r']|] eqn:hf.
  - apply ri_recs_name in hf as (h1 & h2 & e). destruct (rec_same_canon i r i' r' hr (conj h1 h2) (eq_sym e)) as [-> ->].
    reflexivity.
  - exfalso. destruct hr as [hi hrin]. revert hf. cbn [ri_recs raw_input_of].
    generalize (KernameMap.empty (prod xind xrec)) as m0.
    set (key := name_key (canon_name (xrec_name r))).
    assert (hadd : forall (m0 : KernameMap.t (prod xind xrec)) k' v, KernameMap.find key m0 <> None ->
      KernameMap.find key (KernameMap.add k' v m0) <> None).
    { intros m0 k' v h. rewrite KernameMapFact.F.add_o. destruct KernameMapFact.F.eq_dec; easy. }
    assert (hnew : forall (m0 : KernameMap.t (prod xind xrec)) v, KernameMap.find key (KernameMap.add key v m0) <> None).
    { intros m0 v. rewrite KernameMapFact.F.add_o. destruct KernameMapFact.F.eq_dec as [_|ne]; [discriminate|].
      exfalso. apply ne. apply KernameMap.E.eq_refl. }
    assert (hinner : forall (l : list xrec) (i0 : xind) m0, KernameMap.find key m0 <> None ->
      KernameMap.find key (fold_left (fun m r => KernameMap.add (name_key (canon_name (xrec_name r))) (i0, r) m) l m0)
        <> None).
    { induction l as [|r0 l ih]; intros i0 m0 h; [exact h|]. cbn [fold_left]. apply ih. now apply hadd. }
    assert (hinner' : forall (l : list xrec) (i0 : xind) m0, In r l ->
      KernameMap.find key (fold_left (fun m r => KernameMap.add (name_key (canon_name (xrec_name r))) (i0, r) m) l m0)
        <> None).
    { induction l as [|r0 l ih]; intros i0 m0 h; [destruct h|]. cbn [fold_left]. destruct h as [<-|h]; [|now apply ih].
      apply hinner. apply hnew. }
    assert (houter : forall (l : list xdecl) m0, KernameMap.find key m0 <> None ->
      KernameMap.find key (fold_left (fun m d => match d with
        | XDInd i => fold_left (fun m r => KernameMap.add (name_key (canon_name (xrec_name r))) (i, r) m) (xi_recs i) m
        | _ => m end) l m0) <> None).
    { induction l as [|d l ih]; intros m0 h; [exact h|]. cbn [fold_left]. apply ih. destruct d; try exact h.
      now apply hinner. }
    clear -hi hrin houter hinner'. induction ds as [|d l ih]; [destruct hi|]. intros m0. cbn [fold_left].
    destruct hi as [e|hi].
    + subst d. apply houter. cbn. now apply hinner'.
    + now apply ih.
Qed.

Lemma back_entry_rec k d :
  In (k, d) (Env.declarations N) -> (exists i r m, rec_in ds i r /\ k = kn_rec (xrec_name r) m /\ normed_rec i r m d) ->
  exists i r m y, rec_in ds i r /\ k = kn_rec (xrec_name r) m /\
    canon_rec_at H (map (fun c => canon_name (xk_name c)) (xi_ctors i)) m r = Some y /\
    forall st, back_entry (raw_input_of ds) G st (k, d) =
      inr (if N.eqb m 0 then {| bs_decls := bs_decls st; bs_recs := (canon_name (xi_name i), y) :: bs_recs st |} else st).
Proof.
  intros hin (i & r & m & hr & -> & d0 & hg & -> & hpr).
  assert (hpk : Pres (kn_rec (xrec_name r) m)) by exact (in_map fst _ _ hin).
  pose proof hg as (hm & env & uctx & hu & cb & -> & _).
  destruct (back_rec_ok i r m cb hr hg hpr hpk) as (mi & y & hy & hbr).
  exists i, r, m, y. split; [exact hr|]. split; [reflexivity|]. split; [exact hy|].
  destruct (canon_rec_unfold _ _ _ _ hy) as (ce & _ & _ & _ & hce & _).
  intros st. unfold back_entry. cbn [is_quot_cert is_ctor_params_cert fst kn_rec]. rewrite decode_kn_rec.
  cbn [need check negb andb is_ind_decl ExportJsonEnv.canon_decl map_decl_terms].
  rewrite (names_at_rec i r hr). cbn [need check]. rewrite (cenv_unique _ _ _ hce). cbn [check].
  change {| be_names := map canon_name (xrec_univs r); be_mask := m |} with (bea (xrec_univs r) m).
  rewrite hbr. cbn [need]. unfold decl_name_of. rewrite decode_kn_kn. cbn [need].
  destruct (N.eqb m 0); [reflexivity|].
  rewrite (ri_recs_some i r hr). cbn [need check ri_heads raw_input_of].
  assert (hnd : NoDup (map (fun c => canon_name (xk_name c)) (xi_ctors i))).
  { pose proof Hcn as hn. rewrite LeanNormProps.all_names_flat in hn. destruct hr as [hi _].
    pose proof (LeanNormProps.NoDup_flat_map_in _ _ _ _ hn hi) as hnd. cbn [LeanNormProps.names_of map] in hnd.
    inversion hnd as [|? ? _ hnd']; subst. rewrite map_app in hnd'.
    apply LeanNormProps.NoDup_app_inv in hnd' as (hnd'' & _ & _).
    rewrite map_map in hnd''. apply (NoDup_map_inv name_key). rewrite map_map. exact hnd''. }
  pose proof (canon_rec_idem H H _ m r y (fun _ => eq_refl) hnd hy) as hid.
  unfold is_canon_rec. rewrite hid. replace (xrec_eqb y y) with true by (symmetry; now apply xrec_eqb_eq). cbn [check].
  unfold same_rec_at. rewrite hid, hy. replace (xrec_eqb y y) with true by (symmetry; now apply xrec_eqb_eq). reflexivity.
Qed.

Lemma Forall2_In_l2 {A B C} (R1 : A -> B -> Prop) (R2 : B -> C -> Prop) l1 l2 l3 x :
  Forall2 R1 l1 l2 -> Forall2 R2 l2 l3 -> In x l1 -> exists y z, In y l2 /\ In z l3 /\ R1 x y /\ R2 y z.
Proof.
  intros h1. revert l3. induction h1 as [|x' y l l' hxy _ ih]; intros l3 h2 hx; [destruct hx|].
  inversion h2 as [|? z ? l3' hyz h2']; subst. destruct hx as [<-|hx].
  - exists y, z. split; [now left|]. split; [now left|now split].
  - destruct (ih l3' h2' hx) as (y' & z' & hy & hz & h3 & h4). exists y', z'.
    split; [now right|]. split; [now right|now split].
Qed.

Lemma lookup_elements k d : lookup G k = Some d -> In (k, d) (KernameMap.elements (bv_decls G)).
Proof.
  intros h. apply KernameMap.find_2, KernameMap.elements_1 in h.
  apply InA_alt in h as ([k' d'] & [e1 e2] & hin).
  cbn in e1, e2. subst d'. apply kn_compare_eq in e1. now subst k'.
Qed.

(** The entry of a certificate: it certifies its constructor. *)
Lemma back_entry_cert k d :
  In (k, d) (Env.declarations N) ->
  (exists i c m, In (XDInd i) ds /\ In c (xi_ctors i) /\ k = ctor_params_name (xk_name c) m /\
    normed_cert i c m d) ->
  forall st, back_entry (raw_input_of ds) G st (k, d) = inr st.
Proof.
  intros hin (i & c & m & hi & hc & -> & d0 & hg0 & -> & _ & hpk). pose proof hg0 as hg0'.
  destruct hg0' as (_ & _ & _ & cc0 & _ & _ & _ & _ & _ & _ & -> & _).
  cbn [ExportJsonEnv.canon_decl map_decl_terms] in hin |- *.
  intros st. unfold back_entry. change (is_quot_cert (ctor_params_name (xk_name c) m)) with false.
  rewrite is_ctor_params_cert_name. cbn [ExportJsonEnv.canon_decl map_decl_terms as_const need check].
  replace (ctor_params_cert_ok G _ _) with true; [reflexivity|]. symmetry.
  unfold ctor_params_cert_ok. rewrite decode_cert_name, is_ctor_params_cert_name. cbn [andb].
  destruct (lookup_ind i m hi hpk) as (dI & hl & mb & b & hg & hb & hpr & m' & b' & -> & hfin & hnp & huniv &
    hvar & hb' & hty' & hcs').
  apply existsb_exists. exists (kn (xi_name i) m, Env.InductiveDecl m').
  split; [exact (lookup_elements _ _ hl)|].
  rewrite decode_kn_kn, N.eqb_refl. cbn [andb]. unfold block_body. rewrite hb'.
  pose proof hg as (hm & env & uctx & hu & m0 & b0 & [= <-] & hfin0 & hnp1 & hpar & hb0 & hmu & hmv & (ty &
    hty & hpty &
    hpT & heT) & hlen & hilen & hivass & hcs).
  rewrite hb in hb0. injection hb0 as <-.
  cbn [decl_refs] in hpr. rewrite hb in hpr. cbn [flat_map] in hpr. rewrite app_nil_r in hpr.
  apply Forall_app_inv in hpr as [_ hprC].
  rewrite hmu, own_instance_uplain in hcs'.
  destruct (Forall2_In_l2 _ _ _ _ _ _ hcs hcs' hc) as (cb & cb' & hcb & hcb' & hgc & hn & hcl & _).
  assert (hrc : Forall Pres (term_refs (Env.cstr_type cb))).
  { apply (proj1 (Forall_flat_map _ _ _)) in hprC. exact (proj1 (Forall_forall _ _) hprC cb hcb). }
  destruct (back_ctor_ok i m env uctx m' b b' hi hm hu hpT ty hty heT hlen ltac:(rewrite hnp; exact hnp1)
    (eq_trans huniv (f_equal canon_univdecl hmu)) hty' c cb cb' hc hgc hrc hcl hn) as (_ & _ & _ & hcert).
  destruct (hcert _ hin) as (X & hX).
  apply existsb_exists. exists cb'. split; [exact hcb'|]. rewrite hn. pose proof hgc as (hnm & _).
  rewrite hnm.
  rewrite string_eqb_refl, hX. reflexivity.
Qed.

(** *** Quotients *)

Lemma decode_cert_quot n m : decode_cert (quot_cert_of (kn n m)) = Some (n, m).
Proof. unfold decode_cert, quot_cert_of. cbn [snd].
  change (MPfile ["LeanDirect"], snd (kn n m)) with (kn n m).
  now rewrite decode_kn_kn. Qed.

Lemma universe_context_det ns m e1 u1 e2 u2 : universe_context ns m = IOk (e1, u1) ->
  universe_context ns m = IOk (e2, u2) -> u1 = u2.
Proof. intros h1 h2. rewrite h1 in h2. now injection h2. Qed.

Lemma own_bea ns m env uctx own : universe_context ns m = IOk (env, uctx) ->
  instance_of (map snd env) = IOk own ->
  own = own_instance (bea ns m).
Proof.
  intros hu ho. rewrite <- (own_instance_uctx _ _ _ _ _ hu ho).
  destruct (uctx_at _ _ _ _ hu) as (cs & -> & _).
  unfold own_instance. rewrite unmasked_bea. cbn. now rewrite !length_map.
Qed.

Lemma names_at_qcert q : In (XDQuot q) ds ->
  names_at G (quot_cert_of (kn (xq_name q) 0)) false = Some (map canon_name (xq_univs q)).
Proof.
  intros hq. destruct (lookup_qcert q 0 hq (pres0 _ hq)) as (d & hl & d0 & hg & -> & _).
  destruct hg as (_ & env & uctx & hu & cb & ty & own & -> & hcu & _).
  destruct (uctx0 _ _ _ hu) as (cs & -> & _).
  unfold names_at. rewrite hl.
  cbn [ExportJsonEnv.canon_decl map_decl_terms is_ind_decl Bool.eqb decl_universes ExportJsonEnv.canon_cst
    map_cst_terms Env.cst_universes]. rewrite hcu. unfold quot_univs.
  cbn [N.eqb plain_universes canon_univdecl univ_names].
  clear. induction (xq_univs q) as [|n ns ih]; [reflexivity|]. cbn [map omap]. rewrite ih. reflexivity.
Qed.

Lemma quot_prim_name q : In (XDQuot q) ds -> is_quot_primitive_name (xq_name q) = true.
Proof. intros hq. pose proof (Hds _ hq) as (hn & _). rewrite hn. now destruct (xq_kind q). Qed.

(** The entry of a quotient primitive: compared with the fixed terms. *)
Lemma back_entry_qprim k d : In (k, d) (Env.declarations N) ->
  (exists q m, In (XDQuot q) ds /\ k = kn (xq_name q) m /\ normed_qprim q m d) ->
  forall st, back_entry (raw_input_of ds) G st (k, d) = inr st.
Proof.
  intros hin (q & m & hq & -> & hm & (env & uctx & hu & hdu) & hpc & hd) st.
  destruct (lookup_qcert q m hq hpc) as (dc & hlc & d0 & hg & -> & _).
  destruct hg as (_ & env' & uctx' & hu' & cb & ty & own & -> & hcu & _).
  rewrite <- (universe_context_det _ _ _ _ _ _ hu hu') in hcu.
  assert (hcert : forall u, u = canon_univdecl (quot_univs m uctx) ->
    LeanBack.certified G (kn (xq_name q) m) u = inr tt).
  { intros u ->. unfold LeanBack.certified. rewrite hlc.
    cbn [need check ExportJsonEnv.canon_decl map_decl_terms decl_universes ExportJsonEnv.canon_cst
      map_cst_terms
      Env.cst_universes]. now rewrite hcu, univs_eqb_refl. }
  unfold back_entry. rewrite is_quot_cert_kn, is_ctor_params_cert_kn, decode_kn_kn.
  cbn [need check negb andb].
  rewrite (quot_prim_name q hq). destruct d as [c|mb]; [|contradiction].
  cbn [check]. rewrite hd. cbn. now rewrite (hcert (Env.cst_universes c) hdu).
Qed.

(** The entry of a quotient certificate: read back at mask 0, compared
    with the input at another mask. *)
Lemma back_entry_qcert k d : In (k, d) (Env.declarations N) ->
  (exists q m, In (XDQuot q) ds /\ k = quot_cert_of (kn (xq_name q) m) /\ normed_qcert q m d) ->
  exists q m y, In (XDQuot q) ds /\ k = quot_cert_of (kn (xq_name q) m) /\
    canon_decl_at H m (XDQuot q) = Some y /\
    forall st, back_entry (raw_input_of ds) G st (k, d) = inr (if N.eqb m 0 then add_decl st y else st).
Proof.
  intros hin (q & m & hq & -> & d0 & hg & -> & hpr & hpp).
  pose proof hg as (hm & env & uctx & hu & cb & ty & own & -> & hcu & hty & hpty & hann & hown & hbody & _).
  destruct (uctx_at _ _ _ _ hu) as (cs & -> & hcs & henv).
  cbn [decl_refs] in hpr. apply Forall_app_inv in hpr as [hprT hprB].
  destruct (canon_x_parts _ _ Hcanon) as (xs0 & ho & _ & _).
  apply omap_Forall2 in ho. destruct (Forall2_In_l _ _ _ _ ho hq) as (y0 & _ & hy0).
  cbn [canon_decl_at] in hy0. destruct (cenv_at (xq_univs q) 0) as [ce0|] eqn:hce0; [|discriminate].
  destruct (cenv_at_mask _ _ _ hce0 hm) as [ce hce].
  unfold canon_term in hy0. destruct (canon_expr ce0 (xq_type q)) as [ty0|] eqn:hty0; [|discriminate].
  destruct (canon_some _ _ _ _ (xq_type q) hce0 hce ltac:(congruence)) as (tyx & htyx).
  set (x0 := {| xq_kind := xq_kind q; xq_name := canon_name (xq_name q); xq_univs := ce_canon ce;
                xq_type := contract_x H tyx |}).
  assert (hy : canon_decl_at H m (XDQuot q) = Some (XDQuot x0)).
  { cbn [canon_decl_at]. rewrite hce. unfold canon_term at 1. rewrite htyx. reflexivity. }
  exists q, m, (XDQuot x0). split; [exact hq|]. split; [reflexivity|]. split; [exact hy|].
  intros st. unfold back_entry. change (is_quot_cert (quot_cert_of (kn (xq_name q) m))) with true.
  rewrite decode_cert_quot. cbn [need check ExportJsonEnv.canon_decl map_decl_terms as_const].
  change (fst (quot_cert_of (kn (xq_name q) m)), snd (kn (xq_name q) 0)) with
    (quot_cert_of (kn (xq_name q) 0)).
  rewrite (names_at_qcert q hq). cbn [need check]. rewrite (cenv_unique _ _ _ hce). cbn [check].
  change {| be_names := map canon_name (xq_univs q); be_mask := m |} with (bea (xq_univs q) m).
  assert (hbq : back_quot_cert G (bea (xq_univs q) m) (quot_cert_of (kn (xq_name q) m))
      (ExportJsonEnv.canon_cst (map_cst_terms norm_term cb)) = Some x0).
  { unfold back_quot_cert. change (is_quot_cert (quot_cert_of (kn (xq_name q) m))) with true. cbn [negb].
    rewrite decode_cert_quot. cbv beta iota zeta. rewrite (quot_kind_named q hq). cbv beta iota zeta.
    cbn [ExportJsonEnv.canon_cst map_cst_terms Env.cst_universes Env.cst_type Env.cst_body]. rewrite hbody.
    cbn [option_map]. rewrite hcu, univs_ok_quot by assumption. cbn [be_mask be_names bea].
    rewrite N.eqb_refl, length_map.
    pose proof (Hds _ hq) as (_ & hlen & _).
    assert (hb : same_upto_relevance (norm_term (tConst (kn (xq_name q) m) own))
        (tConst (kn (xq_name q) m) (own_instance (bea (xq_univs q) m))) = true).
    { rewrite <- (own_bea _ _ _ _ _ hu hown). apply same_term_refl; reflexivity. }
    rewrite hb. replace (Nat.eqb (List.length (xq_univs q)) (quot_arity_of (xq_kind q)))
      with true
      by (rewrite hlen, quot_arity_shape; symmetry; apply Nat.eqb_refl).
    cbn [andb]. rewrite (read_normed_ann _ _ env _ ce (xq_type q) ty _ tyx hu hce htyx hty hann hprT).
    subst x0. do 2 f_equal. exact (unmasked_ce _ _ _ hce). }
  rewrite hbq. cbn [need check].
  assert (hcan : canon_decl_at H 0 (XDQuot x0) = Some (XDQuot x0)).
  { apply (canon_decl_idem_at H H m (XDQuot q) (XDQuot x0)); [intros k; reflexivity| |exact hy].
    cbn; repeat constructor; intros []. }
  assert (his : is_canon (heads_of ds) (XDQuot x0) = true).
  { unfold is_canon. rewrite hcan. apply xdecl_eqb_eq. reflexivity. }
  cbn [ri_heads raw_input_of]. rewrite his. cbn [check].
  assert (hpr' : exists p, lookup G (kn (xq_name q) m) = Some p /\
    univs_eqb (decl_universes p)
      (Env.cst_universes (ExportJsonEnv.canon_cst (map_cst_terms norm_term cb))) = true).
  { destruct (lookup_qprim q m hq hpp) as (p & hl & _ & (env' & uctx' & hu' & hdu) & _).
    exists p. split; [exact hl|]. cbn [ExportJsonEnv.canon_cst map_cst_terms Env.cst_universes].
    now rewrite hdu, hcu, (universe_context_det _ _ _ _ _ _ hu' hu), univs_eqb_refl. }
  change (xq_kind x0) with (xq_kind q). clearbody x0.
  pose proof (ri_find (XDQuot q) hq) as hf. cbn [xdecl_name] in hf.
  unfold need. destruct hpr' as (p & hl & hpe). rewrite hl. cbn [check]. rewrite hpe.
  destruct (N.eqb m 0); [reflexivity|]. rewrite hf; cbn [check]; unfold same_at; rewrite hcan, hy;
    (replace (xdecl_eqb (XDQuot x0) (XDQuot x0)) with true; [reflexivity|symmetry; now apply xdecl_eqb_eq]).
Qed.

(** *** The environment read back *)

Definition entry_step (o : option (xdecl + (lean_name * xrec))) (s : bstate) : bstate :=
  match o with
  | Some (inl y) => add_decl s y
  | Some (inr p) => {| bs_decls := bs_decls s; bs_recs := p :: bs_recs s |}
  | None => s
  end.

Definition decls_of (os : list (option (xdecl + (lean_name * xrec)))) : list xdecl :=
  flat_map (fun o => match o with Some (inl y) => [y] | _ => [] end) os.

Definition recs_of (os : list (option (xdecl + (lean_name * xrec)))) : list (lean_name * xrec) :=
  flat_map (fun o => match o with Some (inr p) => [p] | _ => [] end) os.

Lemma fold_entries (R : kername * Env.global_decl -> option (xdecl + (lean_name * xrec)) -> Prop) L st :
  (forall kd, In kd L -> exists o, R kd o /\ forall s, back_entry (raw_input_of ds) G s kd = inr (entry_step o s)) ->
  exists os, Forall2 R L os /\
    fold_left (step_entry (raw_input_of ds) G) L (inr st) =
    inr {| bs_decls := (List.rev (decls_of os) ++ bs_decls st)%list;
      bs_recs := (List.rev (recs_of os) ++ bs_recs st)%list |}.
Proof.
  induction L as [|kd L ih] in st |- *; intros h; cbn [fold_left].
  { exists []. split; [constructor|]. now destruct st. }
  destruct (h kd (or_introl eq_refl)) as (o & hR & he).
  change (step_entry (raw_input_of ds) G (inr st) kd) with (back_entry (raw_input_of ds) G st kd). rewrite he.
  destruct (ih (entry_step o st)) as (os & hos & hf); [intros kd' hin; apply h; now right|].
  exists (o :: os). split; [now constructor|]. rewrite hf.
  destruct o as [[y|p]|]; cbn [entry_step decls_of recs_of flat_map]; cbn; now rewrite <- ?app_assoc.
Qed.

Definition ctorsN (i : xind) : list lean_name := map (fun c => canon_name (xk_name c)) (xi_ctors i).

Lemma ctorsN_nodup i : In (XDInd i) ds -> NoDup (ctorsN i).
Proof.
  intros hi. pose proof Hcn as hn. rewrite LeanNormProps.all_names_flat in hn.
  pose proof (LeanNormProps.NoDup_flat_map_in _ _ _ _ hn hi) as hnd. cbn [LeanNormProps.names_of map] in hnd.
  inversion hnd as [|? ? _ hnd']; subst. rewrite map_app in hnd'.
  apply LeanNormProps.NoDup_app_inv in hnd' as (hnd'' & _ & _).
  rewrite map_map in hnd''. apply (NoDup_map_inv name_key). unfold ctorsN. rewrite map_map. exact hnd''.
Qed.

Lemma canon_ind_ctors m i y : canon_decl_at H m (XDInd i) = Some (XDInd y) ->
  map xk_name (xi_ctors y) = ctorsN i /\ xi_name y = canon_name (xi_name i).
Proof.
  cbn [canon_decl_at]. destruct cenv_at; [|discriminate]. destruct canon_term; [|discriminate].
  destruct pi_names; [|discriminate]. destruct (omap (canon_ctor _ _ _) _) as [cs|] eqn:hcs; [|discriminate].
  destruct (omap (canon_rec_at _ _ _) _) as [recs|]; [|discriminate]. intros e. injection e as e. subst y. cbn.
  split; [|reflexivity]. exact (canon_ctor_names _ _ _ _ _ hcs).
Qed.

(** The entries of [N], by kind and mask. *)
Definition entry_rel (kd : kername * Env.global_decl) (o : option (xdecl + (lean_name * xrec))) : Prop :=
  match o with
  | Some (inl y) => exists d, In d ds /\ fst kd = src_key d /\ canon_decl_at H 0 (strip d) = Some y
  | Some (inr p) => exists i r, rec_in ds i r /\ fst kd = kn_rec (xrec_name r) 0 /\ fst p = canon_name (xi_name i) /\
      canon_rec_at H (ctorsN i) 0 r = Some (snd p)
  | None => (exists d m, In d ds /\ fst kd = decl_key d m /\ m <> 0%N) \/
      (exists i r m, rec_in ds i r /\ fst kd = kn_rec (xrec_name r) m /\ m <> 0%N) \/
      (exists n m, fst kd = ctor_params_name n m) \/
      (exists q m, In (XDQuot q) ds /\ fst kd = kn (xq_name q) m) \/
      (exists q m, In (XDQuot q) ds /\ fst kd = quot_cert_of (kn (xq_name q) m) /\ m <> 0%N)
  end.

Lemma entries_ok kd : In kd (Env.declarations N) ->
  exists o, entry_rel kd o /\ forall s, back_entry (raw_input_of ds) G s kd = inr (entry_step o s).
Proof.
  destruct kd as [k d]. intros hin. destruct (HNd _ _ hin) as [hc|[hi|[hr|[hcert|[hqp|hqc]]]]].
  - destruct (back_entry_const k d hin hc) as (c & m & y & hc' & -> & hy & he).
    destruct (N.eqb_spec m 0) as [->|hm].
    + exists (Some (inl y)). split; [exists (XDConst c); split; [exact hc'|split; [reflexivity|exact hy]]|exact he].
    + exists None. split; [left; now exists (XDConst c), m|exact he].
  - destruct (back_entry_ind k d hin hi) as (i & m & y & hi' & -> & hy & he).
    destruct (N.eqb_spec m 0) as [->|hm].
    + exists (Some (inl y)). split; [exists (XDInd i); split; [exact hi'|split; [reflexivity|exact hy]]|exact he].
    + exists None. split; [left; now exists (XDInd i), m|exact he].
  - destruct (back_entry_rec k d hin hr) as (i & r & m & y & hr' & -> & hy & he).
    destruct (N.eqb_spec m 0) as [->|hm].
    + exists (Some (inr (canon_name (xi_name i), y))).
      split; [exists i, r; split; [exact hr'|split; [reflexivity|split; [reflexivity|exact hy]]]|exact he].
    + exists None. split; [right; left; now exists i, r, m|exact he].
  - exists None. split; [|exact (back_entry_cert k d hin hcert)].
    destruct hcert as (i & c & m & _ & _ & -> & _). right; right; left. now exists (xk_name c), m.
  - exists None. split; [|exact (back_entry_qprim k d hin hqp)].
    destruct hqp as (q & m & hq & -> & _). right; right; right; left. now exists q, m.
  - destruct (back_entry_qcert k d hin hqc) as (q & m & y & hq & -> & hy & he).
    destruct (N.eqb_spec m 0) as [->|hm].
    + exists (Some (inl y)).
      split; [exists (XDQuot q); split; [exact hq|split; [reflexivity|exact hy]]|exact he].
    + exists None. split; [do 4 right; now exists q, m|exact he].
Qed.

Lemma recs_nodup i : In (XDInd i) ds -> NoDup (xi_recs i).
Proof.
  intros hi. pose proof Hcn as hn. rewrite LeanNormProps.all_names_flat in hn.
  pose proof (LeanNormProps.NoDup_flat_map_in _ _ _ _ hn hi) as hnd. cbn [LeanNormProps.names_of map] in hnd.
  inversion hnd as [|? ? _ hnd']; subst. rewrite map_app in hnd'. apply LeanNormProps.NoDup_app_inv in hnd' as (_ & h & _).
  rewrite map_map in h. exact (NoDup_map_inv _ _ h).
Qed.

(** The recursors read for an inductive are its recursors in normal form. *)
Lemma recs_for_perm i E rs Rs : In (XDInd i) ds ->
  Forall2 (fun p q => fst q = canon_name (xi_name (fst p)) /\
    canon_rec_at H (ctorsN (fst p)) 0 (snd p) = Some (snd q)) E rs ->
  NoDup E -> (forall p, In p E -> rec_in ds (fst p) (snd p)) -> (forall r, In r (xi_recs i) -> In (i, r) E) ->
  omap (canon_rec_at H (ctorsN i) 0) (xi_recs i) = Some Rs ->
  Permutation (recs_for (canon_name (xi_name i)) rs) Rs.
Proof.
  intros hi hE hnd hin hcov hRs.
  set (P := fun p : xind * xrec => name_eqb (canon_name (xi_name i)) (canon_name (xi_name (fst p)))).
  set (g := fun p : xind * xrec => match canon_rec_at H (ctorsN (fst p)) 0 (snd p) with Some x => x | None => snd p end).
  assert (hrf : recs_for (canon_name (xi_name i)) rs = map g (filter P E)).
  { unfold recs_for. clear -hE. induction hE as [|p q l l' [e1 e2] _ ih]; [reflexivity|].
    cbn [filter]. rewrite e1. unfold P at 1. destruct (name_eqb _ _); cbn [map]; [|exact ih].
    rewrite ih. f_equal. unfold g. now rewrite e2. }
  assert (hpf : Permutation (filter P E) (map (pair i) (xi_recs i))).
  { apply NoDup_Permutation.
    - now apply NoDup_filter.
    - apply (NoDup_map_inv snd). rewrite map_map. cbn. rewrite map_id. exact (recs_nodup i hi).
    - intros [i' r']. rewrite filter_In. split.
      + intros [h1 h2]. unfold P in h2. cbn in h2. apply name_eqb_eq in h2. destruct (hin _ h1) as [hi' hr'].
        cbn in hi', hr'. assert (XDInd i = XDInd i') as [= <-] by (apply (canon_x_inj ds xs);
          [exact Hcanon|exact hi|exact hi'|exact h2]).
        now apply in_map.
      + intros h. apply in_map_iff in h as (r & [= <- <-] & hr). split; [exact (hcov r hr)|]. unfold P. cbn.
        apply name_eqb_eq.
        reflexivity. }
  rewrite hrf. rewrite (Permutation_map g hpf), map_map.
  replace (map (fun r => g (i, r)) (xi_recs i)) with Rs; [reflexivity|].
  apply omap_Forall2 in hRs. clear -hRs. induction hRs as [|r x l l' e _ ih]; [reflexivity|]. cbn. unfold g. cbn.
  now rewrite e, ih.
Qed.

Lemma canon_without_idem i y : In (XDInd i) ds -> canon_decl_at H 0 (XDInd (without_recs i)) = Some y ->
  canon_decl_at H 0 y = Some y.
Proof.
  intros hi hy. destruct (canon_x_parts _ _ Hcanon) as (xs0 & ho & hu0 & _). apply omap_Forall2 in ho.
  destruct (Forall2_In_l _ _ _ _ ho hi) as (y0 & hyin & hy0).
  apply (canon_decl_idem_at H H 0 (XDInd (without_recs i)) _); [intros k; reflexivity| |exact hy].
  apply names_unique_spec in hu0. rewrite LeanNormProps.all_names_flat in hu0.
  pose proof (LeanNormProps.NoDup_flat_map_in name_key LeanNormProps.names_of xs0 _ hu0 hyin) as hnd.
  apply (Permutation_NoDup (Permutation_map _ (canon_names_perm _ _ _ _ hy0))) in hnd.
  eapply Permutation_NoDup; [apply Permutation_map; symmetry; exact (canon_names_perm _ _ _ _ hy)|].
  cbn [LeanNormProps.names_of without_recs xi_name xi_ctors xi_recs] in hnd |- *. rewrite map_map in hnd |- *.
  cbn [map] in |- *. rewrite app_nil_r. exact (NoDup_map_prefix _ _ _ _ hnd).
Qed.

Lemma Forall2_map_r' {A B C} (R : A -> C -> Prop) (f : B -> C) l l' :
  Forall2 (fun a b => R a (f b)) l l' -> Forall2 R l (map f l').
Proof. induction 1; constructor; assumption. Qed.

Lemma omap_all {A B} (f : A -> option B) l : (forall x, In x l -> exists y, f x = Some y) -> exists l', omap f l = Some l'.
Proof.
  induction l as [|x l ih]; intros h; [now exists []|]. destruct (h x (or_introl eq_refl)) as (y & hy).
  destruct ih as (l' & hl'); [intros z hz; apply h; now right|]. exists (y :: l'). cbn. now rewrite hy, hl'.
Qed.

(** The keys read at mask 0, one per declaration of the input. *)
Lemma src_key_inj d d' : In d ds -> In d' ds -> src_key d = src_key d' -> d = d'.
Proof.
  intros hd hd' e. apply same_decl; [exact hd|exact hd'|].
  destruct d, d'; cbn [src_key decl_key] in e;
    try (exfalso; exact (qcert_kn _ _ _ e)); try (exfalso; exact (qcert_kn _ _ _ (eq_sym e)));
    [apply kn_inj in e|apply kn_inj in e|apply kn_inj in e|apply kn_inj in e|apply qcert_inj in e];
    now destruct e.
Qed.

Lemma src_key_rec d n m : src_key d <> kn_rec n m.
Proof. destruct d; [exact (kn_kn_rec _ _ _ _)|exact (kn_kn_rec _ _ _ _)|exact (qcert_kn_rec _ _ _)]. Qed.

Lemma src_key_cert d n m : src_key d <> ctor_params_name n m.
Proof. destruct d; intros e; [exact (cert_kn _ _ _ _ (eq_sym e))|exact (cert_kn _ _ _ _ (eq_sym e))|
  exact (qcert_cert _ _ _ e)]. Qed.

(** A key of another mask, or of a primitive, is no key read at mask 0. *)
Lemma src_key_mask d d0 m : In d ds -> In d0 ds -> src_key d = decl_key d0 m -> m = 0%N.
Proof.
  intros hd hd0 e. destruct d; cbn [src_key] in e; [unfold decl_key in e; now apply kn_inj in e as [_ <-]|
    unfold decl_key in e; now apply kn_inj in e as [_ <-]|exfalso; exact (qcert_kn _ _ _ e)].
Qed.

Lemma src_key_qprim d q m : In d ds -> In (XDQuot q) ds -> src_key d <> kn (xq_name q) m.
Proof.
  intros hd hq e.
  destruct d as [c|i|q']; cbn [src_key decl_key xdecl_name] in e; [| |exact (qcert_kn _ _ _ e)].
  - apply kn_inj in e as [e _]. pose proof (same_decl _ _ hd hq e). discriminate.
  - apply kn_inj in e as [e _]. pose proof (same_decl _ _ hd hq e). discriminate.
Qed.

Lemma src_key_qcert d q m : In d ds -> src_key d = quot_cert_of (kn (xq_name q) m) -> m = 0%N.
Proof.
  intros hd e. destruct d as [c|i|q']; cbn [src_key decl_key] in e;
    [exfalso; exact (qcert_kn _ _ _ (eq_sym e))|exfalso; exact (qcert_kn _ _ _ (eq_sym e))|].
  now apply qcert_inj in e as [_ <-].
Qed.

Theorem back_x_core : back_x ds N = Some xs.
Proof.
  unfold back_x, back_x_explain.
  rewrite first_dup_none; [|exact HNnd|intros k _ h; now apply KernameSet.empty_spec in h].
  change (fun acc kd => _) with (step_entry (raw_input_of ds) G).
  destruct (fold_entries entry_rel (List.rev (Env.declarations N)) {| bs_decls := []; bs_recs := [] |}) as (os & hR & hf).
  { intros kd hin. apply in_rev in hin. exact (entries_ok kd hin). }
  rewrite hf. cbn [bs_recs bs_decls]. rewrite !app_nil_r, !rev_involutive.
  set (L := List.rev (Env.declarations N)) in *.
  assert (hndL : NoDup (map fst L)) by (unfold L; rewrite map_rev; apply NoDup_rev; exact HNnd).
  (* the declarations at mask 0 *)
  assert (hsrc : exists L0 cs, NoDup (map fst L0) /\ (forall kd, In kd L0 -> In kd L) /\
      (forall kd d, In kd L -> fst kd = src_key d -> In d ds -> In kd L0) /\
      Forall2 (fun kd d => In d ds /\ fst kd = src_key d) L0 cs /\
      Forall2 (fun d y => canon_decl_at H 0 (strip d) = Some y) cs (decls_of os)).
  { clear hf. induction hR as [|kd o L' os' ho _ ih]; [exists [], []; now repeat split|].
    inversion hndL as [|? ? hn hnd']; subst. destruct (ih hnd') as (L0 & cs & h1 & h2 & h3 & h4 & h5).
    destruct o as [[y|p]|].
    - destruct ho as (d & hd & hk & hy). exists (kd :: L0), (d :: cs). split; [|split; [|split; [|split]]].
      + cbn. constructor; [|exact h1]. intros hin. apply hn. apply in_map_iff in hin as (kd' & e & hin).
        rewrite <- e. apply in_map. exact (h2 _ hin).
      + intros kd' [<-|hin]; [now left|right; exact (h2 _ hin)].
      + intros kd' d' [<-|hin] e hd'; [now left|right; exact (h3 _ _ hin e hd')].
      + now constructor.
      + cbn [decls_of flat_map]. now constructor.
    - exists L0, cs. split; [exact h1|]. split; [intros kd' hin; right; exact (h2 _ hin)|].
      split; [|split; [exact h4|exact h5]].
      intros kd' d' [<-|hin] e hd'; [|exact (h3 _ _ hin e hd')].
      exfalso. destruct ho as (i & r & _ & hk & _). rewrite hk in e. exact (src_key_rec _ _ _ (eq_sym e)).
    - exists L0, cs. split; [exact h1|]. split; [intros kd' hin; right; exact (h2 _ hin)|].
      split; [|split; [exact h4|exact h5]].
      intros kd' d' [<-|hin] e hd'; [|exact (h3 _ _ hin e hd')].
      exfalso. destruct ho as [(d0 & m & hd0 & hk & hm)|[(i & r & m & _ & hk & _)|[(n0 & m & hk)|
        [(q & m & hq & hk)|(q & m & hq & hk & hm)]]]]; rewrite hk in e.
      + exact (hm (src_key_mask d' d0 m hd' hd0 (eq_sym e))).
      + exact (src_key_rec _ _ _ (eq_sym e)).
      + exact (src_key_cert _ _ _ (eq_sym e)).
      + exact (src_key_qprim d' q m hd' hq (eq_sym e)).
      + exact (hm (src_key_qcert d' q m hd' (eq_sym e))). }
  (* the recursors at mask 0 *)
  assert (hrecs : exists E, Forall2 (fun p q => fst q = canon_name (xi_name (fst p)) /\
      canon_rec_at H (ctorsN (fst p)) 0 (snd p) = Some (snd q)) E (recs_of os) /\
    NoDup (map (fun p => kn_rec (xrec_name (snd p)) 0) E) /\
    (forall p, In p E -> rec_in ds (fst p) (snd p) /\ In (kn_rec (xrec_name (snd p)) 0) (map fst L)) /\
    (forall kd i r, In kd L -> fst kd = kn_rec (xrec_name r) 0 -> rec_in ds i r -> In (i, r) E)).
  { clear hf hsrc. induction hR as [|kd o L' os' ho _ ih]; [exists []; split; [constructor|]; split; [constructor|];
      split; intros; easy|].
    inversion hndL as [|? ? hn hnd']; subst. destruct (ih hnd') as (E & h1 & h2 & h3 & h4).
    destruct o as [[y|[iname x]]|].
    - exists E. split; [exact h1|]. split; [exact h2|].
      split; [intros p hp; destruct (h3 p hp) as [? ?]; split; [assumption|now right]|].
      intros kd' i r [<-|hin] e hr; [|exact (h4 _ _ _ hin e hr)].
      exfalso. destruct ho as (d & _ & hk & _). rewrite hk in e. exact (src_key_rec _ _ _ e).
    - destruct ho as (i & r & hr & hk & e1 & e2). exists ((i, r) :: E). split; [constructor; [now split|exact h1]|].
      split; [|split].
      + cbn [map snd]. constructor; [|exact h2]. intros hin. apply in_map_iff in hin as (p & e & hp).
        destruct (h3 p hp) as [_ hp']. apply hn. rewrite hk, <- e. exact hp'.
      + intros p [<-|hp]; [split; [exact hr|now left]|]. destruct (h3 p hp) as [? ?]. split; [assumption|now right].
      + intros kd' i' r' [<-|hin] e hr'; [|right; exact (h4 _ _ _ hin e hr')].
        left. rewrite hk in e. apply kn_rec_inj in e as [e _].
        destruct (rec_same ds Hnm i r i' r' hr hr' (f_equal name_key e)) as [<- <-].
        reflexivity.
    - exists E. split; [exact h1|]. split; [exact h2|].
      split; [intros p hp; destruct (h3 p hp) as [? ?]; split; [assumption|now right]|].
      intros kd' i r [<-|hin] e hr; [|exact (h4 _ _ _ hin e hr)].
      exfalso. destruct ho as [(d0 & m & _ & hk & _)|[(i0 & r0 & m & _ & hk & hm)|[(n0 & m & hk)|
        [(q & m & _ & hk)|(q & m & _ & hk & _)]]]]; rewrite hk in e.
      + exact (kn_kn_rec _ _ _ _ e).
      + apply kn_rec_inj in e as [_ e]. exact (hm e).
      + exact (cert_kn_rec _ _ _ _ e).
      + exact (kn_kn_rec _ _ _ _ e).
      + exact (qcert_kn_rec _ _ _ e). }
  destruct hsrc as (L0 & cs & hnd0 & hin0 & hcov0 & hcs1 & hcs2).
  destruct hrecs as (E & hE & hndE & hinE & hcovE).
  assert (hcovE' : forall i r, rec_in ds i r -> In (i, r) E).
  { intros i r hr. destruct (HNcr i r hr) as [d' hin].
    apply (hcovE (kn_rec (xrec_name r) 0, d') i r); [|reflexivity|exact hr].
    unfold L. now apply -> in_rev. }
  destruct (canon_x_parts _ _ Hcanon) as (xs0 & ho & hu & hxs).
  assert (hperm : Permutation cs ds).
  { apply NoDup_Permutation.
    - apply (NoDup_map_inv src_key).
      replace (map src_key cs) with (map fst L0); [exact hnd0|].
      clear -hcs1. induction hcs1 as [|kd d L cs [_ e] _ ih]; [reflexivity|]. cbn. now rewrite e, ih.
    - exact (canon_x_nodup _ _ Hcanon).
    - intros x. split.
      + intros hx. destruct (Forall2_In_r _ _ _ _ hcs1 hx) as (kd & _ & hin & _). exact hin.
      + intros hx. destruct (HNc x hx) as [d hd].
        assert (hd' : In (src_key x, d) L) by (unfold L; now apply -> in_rev).
        destruct (Forall2_In_l _ _ _ _ hcs1 (hcov0 _ _ hd' eq_refl hx)) as (x' & hx' & hin' & e).
        cbn in e. replace x with x'; [exact hx'|]. exact (src_key_inj _ _ hin' hx (eq_sym e)). }
  assert (hnames0 : forall y, In y xs0 -> NoDup (map name_key (LeanNormProps.names_of y))).
  { intros y hy. apply names_unique_spec in hu. rewrite LeanNormProps.all_names_flat in hu.
    exact (LeanNormProps.NoDup_flat_map_in name_key LeanNormProps.names_of xs0 _ hu hy). }
  apply omap_Forall2 in ho as ho'.
  (* the recursors are attached *)
  set (ys := decls_of os) in *. set (rs := recs_of os) in *.
  assert (hys_ind : forall j, In (XDInd j) ys -> exists i, In (XDInd i) ds /\
      canon_decl_at H 0 (XDInd (without_recs i)) = Some (XDInd j)).
  { intros j hj. destruct (Forall2_In_r _ _ _ _ hcs2 hj) as (d & hd & e). apply (Permutation_in d hperm) in hd.
    destruct d as [c|i|q]; cbn [strip] in e.
    - apply canon_const_inv in e as (c' & e & _). discriminate e.
    - now exists i.
    - cbn [canon_decl_at] in e. destruct cenv_at; [|discriminate]. destruct canon_term; discriminate. }
  cbn [ri_heads raw_input_of].
  rewrite (attach_all_ok H rs ys).
  2: { intros iname x hp. destruct (Forall2_In_r _ _ _ _ hE hp) as ([i r] & hpE & e1 & e2). cbn [fst snd] in e1, e2.
       destruct (hinE _ hpE) as [[hi hrin] _]. cbn [fst snd] in hi, hrin. split.
       - destruct (Forall2_In_l _ _ _ _ hcs2 (Permutation_in _ (Permutation_sym hperm) hi)) as (y & hy & ey).
         cbn [strip] in ey. destruct (canon_ind_inv _ _ _ _ ey) as (j & _ & -> & _).
         apply existsb_exists. exists (XDInd j). split; [exact hy|]. rewrite e1.
         destruct (canon_ind_ctors _ _ _ ey) as [_ en]. cbn in en. rewrite en. apply name_eqb_eq. reflexivity.
       - apply forallb_forall. intros [c'|j|q'] hj; try reflexivity.
         destruct (name_eqb (xi_name j) iname) eqn:hn; [|reflexivity]. cbn [negb orb].
         destruct (hys_ind j hj) as (i' & hi' & ej). destruct (canon_ind_ctors _ _ _ ej) as [ec en].
         apply name_eqb_eq in hn. rewrite en, e1 in hn. cbn in hn.
         assert (XDInd i' = XDInd i) as [= ->] by (apply (canon_x_inj ds xs); [exact Hcanon|exact hi'|exact hi|exact hn]).
         rewrite ec. unfold is_canon_rec. cbn [ctorsN without_recs xi_ctors] in *.
         change (ctorsN (without_recs i)) with (ctorsN i).
         rewrite (canon_rec_idem H H _ 0 r x (fun _ => eq_refl) (ctorsN_nodup i hi) e2).
         now apply xrec_eqb_eq. }
  (* each declaration read, with its recursors, is the input's in normal form *)
  assert (hpair : Forall2 (fun d y' => canon_decl_at H 0 y' = canon_decl_at H 0 d) cs (map (attach_list rs) ys)).
  { apply Forall2_map_r'. eapply Forall2_impl_l; [|exact hcs2]. intros d y hd ey. apply (Permutation_in d hperm) in hd.
    destruct d as [c|i|q]; cbn [strip] in ey.
    - destruct (canon_const_inv _ _ _ _ ey) as (c' & -> & _). cbn [attach_list]. rewrite ey.
      apply (canon_decl_idem H H (XDConst c)); [intros k; reflexivity| |exact ey]. cbn. repeat constructor. intros [].
    - destruct (canon_ind_inv _ _ _ _ ey) as (j & _ & -> & _).
      assert (hj0 : with_recs j [] = j).
      { pose proof (canon_ind_recs H 0 i j [] ey) as e0. cbn [omap option_map sort_by sort_fuel List.length] in e0.
        change (XDInd (with_recs i [])) with (XDInd (without_recs i)) in e0. rewrite ey in e0. injection e0 as e0.
        now rewrite <- e0. }
      assert (hwj : without_recs j = j) by (rewrite <- hj0 at 2; reflexivity).
      pose proof (canon_without_idem i _ hd ey) as hidj.
      rewrite <- hwj in hidj at 1. cbn [attach_list]. rewrite <- hj0 at 2. cbn [with_recs xi_recs List.app].
      replace (with_recs (with_recs j []) (recs_for (xi_name (with_recs j [])) rs)) with (with_recs j (recs_for
        (xi_name j) rs))
        by reflexivity.
      rewrite (canon_ind_recs H 0 j j _ hidj), <- (with_recs_self i), (canon_ind_recs H 0 i j _ ey).
      destruct (canon_ind_ctors _ _ _ ey) as [ec en]. change (ctorsN (without_recs i)) with (ctorsN i) in ec.
      cbn [xi_name without_recs] in en. rewrite ec, en.
      destruct (Forall2_In_l _ _ _ _ ho' hd) as (y0 & hy0in & hy0).
      rewrite <- (with_recs_self i), (canon_ind_recs H 0 i j _ ey), ec in hy0.
      destruct (omap (canon_rec_at H (ctorsN i) 0) (xi_recs i)) as [Rs|] eqn:hRs; [|discriminate hy0].
      cbn [option_map] in hy0. injection hy0 as <-.
      set (Lr := recs_for (canon_name (xi_name i)) rs).
      assert (hfixL : omap (canon_rec_at H (ctorsN i) 0) Lr = Some Lr).
      { apply omap_fix, Forall_forall. intros x hx. unfold Lr, recs_for in hx. apply in_map_iff in hx as (q & <- & hq).
        apply filter_In in hq as [hq hqn]. destruct (Forall2_In_r _ _ _ _ hE hq) as ([i' r'] & hp & e1 & e2).
        cbn [fst snd] in e1, e2. destruct (hinE _ hp) as [[hi' _] _]. cbn in hi'.
        apply name_eqb_eq in hqn. rewrite e1 in hqn.
        assert (XDInd i = XDInd i') as [= <-] by (apply (canon_x_inj ds xs); [exact Hcanon|exact hd|exact hi'|exact hqn]).
        exact (canon_rec_idem H H _ 0 r' _ (fun _ => eq_refl) (ctorsN_nodup i hd) e2). }
      rewrite hfixL. cbn [option_map]. do 3 f_equal.
      apply (sorted_perm_eq (fun r => render_name (xrec_name r))); [apply sort_by_sorted|apply sort_by_sorted| |].
      + rewrite !sort_by_perm. apply (recs_for_perm i E rs Rs hd hE).
        * exact (NoDup_map_inv _ _ hndE).
        * intros p hp. exact (proj1 (hinE p hp)).
        * intros r hr. exact (hcovE' i r (conj hd hr)).
        * exact hRs.
      + pose proof (hnames0 _ hy0in) as hnd. cbn [LeanNormProps.names_of with_recs xi_name xi_ctors xi_recs map] in hnd.
        apply NoDup_cons_iff in hnd as [_ hnd']. rewrite map_app in hnd'.
        apply LeanNormProps.NoDup_app_inv in hnd' as (_ & hnd'' & _).
        rewrite map_map in hnd''. apply (NoDup_map_inv (fun s => (MPfile [], s) : kername)). rewrite map_map.
        eapply Permutation_NoDup; [|exact hnd'']. apply Permutation_map. rewrite !sort_by_perm.
        symmetry. apply (recs_for_perm i E rs Rs hd hE).
        * exact (NoDup_map_inv _ _ hndE).
        * intros p hp. exact (proj1 (hinE p hp)).
        * intros r hr. exact (hcovE' i r (conj hd hr)).
        * exact hRs.
    - assert (hy : exists q', y = XDQuot q') by (cbn [canon_decl_at] in ey; destruct cenv_at; [|discriminate];
        destruct canon_term; [|discriminate]; injection ey as <-; now eexists).
      destruct hy as (q' & ->). cbn [attach_list]. rewrite ey.
      apply (canon_decl_idem H H (XDQuot q)); [intros k; reflexivity| |exact ey]. cbn. repeat constructor.
      intros []. }
  destruct (omap_all (canon_decl_at H 0) cs) as (zs & hzs).
  { intros d hd. apply (Permutation_in d hperm) in hd. destruct (Forall2_In_l _ _ _ _ ho' hd) as (y & _ & hy).
    now exists y. }
  pose proof (omap_perm _ _ _ _ _ hzs ho hperm) as hpzs.
  assert (hzs' : omap (canon_decl_at H 0) (map (attach_list rs) ys) = Some zs).
  { rewrite <- hzs. clear -hpair. induction hpair as [|d y' l l' e _ ih]; [reflexivity|]. cbn. now rewrite e, ih. }
  unfold canon_x_with. rewrite hzs'.
  assert (hpn : Permutation (all_names zs) (all_names xs0)).
  { rewrite !LeanNormProps.all_names_flat. now apply Permutation_flat_map. }
  replace (names_unique (all_names zs)) with true.
  2:{ symmetry. apply names_unique_spec. apply names_unique_spec in hu.
      eapply Permutation_NoDup; [|exact hu]. apply Permutation_map. now symmetry. }
  rewrite hxs. f_equal. apply (sorted_perm_eq xdecl_key); [apply sort_by_sorted|apply sort_by_sorted| |].
  - rewrite !sort_by_perm. exact hpzs.
  - apply NoDup_decl_keys. apply names_unique_spec in hu. apply names_unique_spec.
    apply names_unique_spec. eapply Permutation_NoDup; [|exact hu]. apply Permutation_map.
    rewrite !LeanNormProps.all_names_flat. apply Permutation_flat_map. rewrite sort_by_perm. now symmetry.
Qed.

End BackCore.

Theorem back_lean_core f ds xs Σ :
  resolve f = IOk ds -> canon_x ds = Some xs ->
  (forall d, In d ds -> decl_shape d) ->
  (forall i, In (XDInd i) ds -> core_e (xi_type i) /\ Forall (fun c => core_e (xk_type c)) (xi_ctors i)) ->
  (forall d, In d ds ->
    match d with XDQuot _ => True | _ => is_quot_primitive_name (xdecl_name d) = false end) ->
  (forall i, In (XDInd i) ds -> Forall (fun c => xclosed 0 (xk_type c) = true) (xi_ctors i)) ->
  (forall i r, rec_in ds i r -> core_e (xrec_type r) /\ Forall (fun q => core_e (xru_rhs q)) (xrec_rules r)) ->
  (forall i r, rec_in ds i r -> rec_shape i r) ->
  (forall i r, rec_in ds i r -> xrec_name r <> eq_name) ->
  NoDup (map fst (Env.declarations (norm_template Σ))) ->
  (forall k d, In (k, d) (Env.declarations (norm_template Σ)) -> normed ds (norm_template Σ) k d) ->
  (forall d, In d ds -> exists d', In (src_key d, d') (Env.declarations (norm_template Σ))) ->
  (forall i r, rec_in ds i r -> exists d', In (kn_rec (xrec_name r) 0, d') (Env.declarations (norm_template Σ))) ->
  back_lean f Σ = Some (norm_lean f).
Proof.
  intros hr hc hds hci hq hct hcr hrs hrn hnd hd hcov hcovr. unfold back_lean, norm_lean. rewrite hr, hc.
  rewrite (back_x_core ds hds hci hq hct hcr hrs hrn xs hc (norm_template Σ) hnd hd hcov hcovr).
  replace (list_eqb xdecl_eqb xs xs) with true; [reflexivity|].
  symmetry. apply list_eqb_eq; [intros a b; apply xdecl_eqb_eq|reflexivity].
Qed.
