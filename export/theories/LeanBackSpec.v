(* Distributed under the terms of the MIT license. *)
(** * What a passed Lean round trip says, declaration by declaration

    [LeanBack.back_lean f Σt = Some (norm_lean f)] ((R2),
    [TemplateLeanRoundtrip.lean_roundtrip_proved]) is restated here as a relation between
    the declarations of the normal form of the input and those of the
    checked environment [Σ := norm_template Σt]
    ([TemplateContract.norm_template]; the read-back works on it), in Lean
    terms ([back_lean_spec]):

    - [lean_items xs]: the Lean declarations of the normal form [xs]
      ([canon_x] of what [resolve] reads), as Lean lists them: the
      constants, the inductive types (with their constructors), the
      recursors (with the name of their inductive) and the quotient
      primitives;
    - [reads_item Σ k d it]: the declaration [(k, d)] of [Σ] is the Lean
      declaration [it] at sort mask 0, by clauses on the kind of [it]:
      [k] is the kernel name of its name ([kn n 0], [kn_rec n 0], or the
      quotient certificate [quot_cert_of (kn n 0)]), its universe context
      names the universe parameters of [it] with the constraints
      [type1 <= u] ([univs_ok]; none for a declaration named [Eq] or a
      quotient primitive at mask 0, [univs_ok_at]), and its type, body, arity, recursor
      rules read back, with [LeanBack.lean_of_term], to exactly the
      corresponding expressions of [it], and its constructor types with
      [back_ctor] (the block named, in normal form);
    - every Lean declaration of the normal form is in [Σ]
      ([lean_decl_in]), and every declaration of [Σ] is one of
      ([lean_entry]): a declaration of the normal form at mask 0
      ([le_item]); the specialisation at a mask [m <> 0] of an input
      declaration of the same name ([spec_read]: its reading at [m] is
      the input declaration specialised at [m] in normal form,
      [canon_decl_at] / [canon_rec_at] at [m]); one of the fixed quotient
      primitives [Quot], [Quot.mk], [Quot.lift], [Quot.ind], with its
      certificate ([le_quot]); or a constructor-parameter certificate ([le_ctor_params]).

    The reading functions ([LeanBack]): [lean_of_term] (an expression),
    [univs_ok] (the universe context), [back_ctor] (a constructor: its
    type, with the parameter types of its certificate if it has one, read
    with the block in place of its variable, in normal form), [rec_heads]
    and [rule_of] (the
    structure of a recursor's body and the reading of its rules),
    [back_quot_cert] (a quotient certificate) and [quot_const_ok]
    (comparison with the fixed constants of [LeanQuotient]).
    Kernel names are read by [decode_kn], which is correct and complete
    ([LeanBack.decode_kn_spec], [decode_kn_kn], [decode_kn_rec]).

    What the reading does not fix (relevances, the predicate and branch
    names of eliminations, derived inductive data) is stated by
    [LeanBackInj.lean_back_inj]; what the normal form forgets of the
    input by [LeanEquiv]. *)
From Stdlib Require Import List NArith Bool Lia.
From MetaRocq.Utils Require Import utils bytestring ByteCompare.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJson ExportJsonCodec TemplateContract LeanAst LeanFormat LeanQuotient
  LeanTranslate LeanNorm LeanBack LeanErase LeanBackInj LeanEquiv.
Import ListNotations.
Local Open Scope bs_scope.

Set Default Goal Selector "!".

(** ** Lean declarations *)

(** A Lean declaration of a normal form: a constant (definitions,
    theorems and opaques are definitions in normal form), an inductive
    type with its constructors, a recursor with the name of its
    inductive, a quotient primitive. *)
Inductive lean_item :=
| LConst (x : xconst)
| LInd (x : xind)
| LRec (iname : lean_name) (r : xrec)
| LQuot (q : xquot).

Definition items_of_decl (d : xdecl) : list lean_item :=
  match d with
  | XDConst c => [LConst c]
  | XDInd i => LInd (without_recs i) :: map (LRec (xi_name i)) (xi_recs i)
  | XDQuot q => [LQuot q]
  end.

Definition lean_items (xs : list xdecl) : list lean_item := flat_map items_of_decl xs.

(** The universe parameters [ns] of a declaration read at mask 0. *)
Definition at0 (ns : list lean_name) : back_env := {| be_names := ns; be_mask := 0%N |}.

(** A body read back: both absent (an axiom), or the term reads back as
    the Lean body. *)
Definition reads_body (G : benv) (be : back_env) (o : option term) (o' : option xexpr) : Prop :=
  match o, o' with
  | Some b, Some x => lean_of_term G be b = Some x
  | None, None => True
  | _, _ => False
  end.

(** A quotient primitive is the fixed constant of [LeanQuotient] at the
    mask of its kernel name. *)
Definition quot_fixed_ok (k : kername) (d : Env.global_decl) : bool :=
  match d with
  | Env.InductiveDecl _ => false
  | Env.ConstantDecl c => quot_const_ok k c
  end.

Section Reads.
  Context (Σ : Env.global_env).
  Local Abbreviation G := (benv_of Σ).

  (** [(k, d)] of [Σ] is the Lean declaration [it] at mask 0. *)
  Inductive reads_item : kername -> Env.global_decl -> lean_item -> Prop :=
  | rd_const n c x :
      xc_name x = canon_name n -> xc_theorem x = false ->
      univs_ok_at (is_eq0 (kn n 0)) (at0 (xc_univs x)) (Env.cst_universes c) = true ->
      lean_of_term G (at0 (xc_univs x)) (Env.cst_type c) = Some (xc_type x) ->
      reads_body G (at0 (xc_univs x)) (Env.cst_body c) (xc_body x) ->
      reads_item (kn n 0) (Env.ConstantDecl c) (LConst x)
  (** One inductive body, not [Quot], no variance, finite exactly when
      recursive; the arity reads as the Lean type, the parameters and
      indices are counted in it; the constructors read back in order,
      with the block in place of its variable, in normal form. *)
  | rd_ind n mb b x :
      xi_name x = canon_name n -> xi_recs x = [] -> is_quot_kn (kn n 0) = false ->
      univs_ok_at (is_eq0 (kn n 0)) (at0 (xi_univs x)) (Env.ind_universes mb) = true -> Env.ind_variance mb = None ->
      Env.ind_bodies mb = [b] ->
      Env.ind_finite mb = (if xi_recursive x then Finite else BiFinite) ->
      lean_of_term G (at0 (xi_univs x)) (Env.ind_type b) = Some (xi_type x) ->
      Env.ind_npars mb = xi_nparams x -> xi_nindices x = count_after (Env.ind_npars mb) (Env.ind_type b) ->
      omap (back_ctor G (at0 (xi_univs x)) mb b (kn n 0)) (Env.ind_ctors b) = Some (xi_ctors x) ->
      reads_item (kn n 0) (Env.InductiveDecl mb) (LInd x)
  (** The recursor eliminates the inductive [ii] (of name [iname]); its
      type reads as the Lean type; its body has the structure of
      [rec_heads], whose rule heads read back as the rules, in the order
      of the constructors. *)
  | rd_rec n c ii Γ hs mb b iname r :
      xrec_name r = canon_name n ->
      univs_ok (at0 (xrec_univs r)) (Env.cst_universes c) = true ->
      lean_of_term G (at0 (xrec_univs r)) (Env.cst_type c) = Some (xrec_type r) ->
      rec_heads G (kn_rec n 0) c = Some (ii, Γ, hs) ->
      block_of G (inductive_mind ii) = Some (mb, b) ->
      omap (fun '(cd, h) => rule_of G (at0 (xrec_univs r)) (Env.ind_npars mb) cd h) (combine (Env.ind_ctors b) hs) =
        Some (xrec_rules r) ->
      xrec_nparams r = Env.ind_npars mb -> xrec_nindices r = count_after (Env.ind_npars mb) (Env.ind_type b) ->
      xrec_nmotives r = 1 -> xrec_nminors r = List.length (Env.ind_ctors b) ->
      decl_name_of (inductive_mind ii) = Some iname ->
      reads_item (kn_rec n 0) (Env.ConstantDecl c) (LRec iname r)
  (** A quotient primitive is its certificate, whose type reads as the
      Lean type; the primitive is moreover present as the fixed constant. *)
  | rd_quot n c q :
      xq_name q = canon_name n ->
      back_quot_cert G (at0 (xq_univs q)) (quot_cert_of (kn n 0)) c = Some q ->
      lean_of_term G (at0 (xq_univs q)) (Env.cst_type c) = Some (xq_type q) ->
      (exists d, In (kn n 0, d) (Env.declarations Σ) /\ quot_fixed_ok (kn n 0) d = true) ->
      reads_item (quot_cert_of (kn n 0)) (Env.ConstantDecl c) (LQuot q).

  (** [Σ] contains the Lean declaration [x] of a normal form: each of its
      Lean declarations is read from a declaration of [Σ] at mask 0. *)
  Definition decl_in (x : xdecl) : Prop :=
    forall it, In it (items_of_decl x) -> exists k d, In (k, d) (Env.declarations Σ) /\ reads_item k d it.

  (** The specialisation of an input declaration at a mask [m <> 0]: read
      at [m] (with the universe parameters [ns] of the declaration of its
      name at mask 0), it is the input's declaration of the same name
      ([canon_name]) in normal form at [m]. *)
  Inductive spec_read (ds : list xdecl) (m : N) : kername -> Env.global_decl -> Prop :=
  | sp_const n ns c raw x :
      In raw ds -> canon_name (xdecl_name raw) = canon_name n ->
      back_const G {| be_names := ns; be_mask := m |} (kn n m) c = Some x ->
      canon_decl_at (heads_of ds) m raw = Some (XDConst x) ->
      spec_read ds m (kn n m) (Env.ConstantDecl c)
  | sp_ind n ns mb i x :
      In (XDInd i) ds -> canon_name (xi_name i) = canon_name n ->
      back_ind G {| be_names := ns; be_mask := m |} (kn n m) mb = Some x ->
      canon_decl_at (heads_of ds) m (XDInd (without_recs i)) = Some (XDInd x) ->
      spec_read ds m (kn n m) (Env.InductiveDecl mb)
  | sp_rec n ns c i rr ki x :
      In (XDInd i) ds -> In rr (xi_recs i) -> canon_name (xrec_name rr) = canon_name n ->
      back_rec G {| be_names := ns; be_mask := m |} (kn_rec n m) c = Some (ki, x) ->
      canon_rec_at (heads_of ds) (map (fun c => canon_name (xk_name c)) (xi_ctors i)) m rr = Some x ->
      spec_read ds m (kn_rec n m) (Env.ConstantDecl c)
  | sp_quot n ns c raw q :
      In raw ds -> canon_name (xdecl_name raw) = canon_name n ->
      back_quot_cert G {| be_names := ns; be_mask := m |} (quot_cert_of (kn n m)) c = Some q ->
      canon_decl_at (heads_of ds) m raw = Some (XDQuot q) ->
      spec_read ds m (quot_cert_of (kn n m)) (Env.ConstantDecl c).

  (** What a declaration of [Σ] is, for the input [ds] and its normal
      form [xs]. *)
  Inductive env_entry (ds xs : list xdecl) (k : kername) (d : Env.global_decl) : Prop :=
  | le_item it : In it (lean_items xs) -> reads_item k d it -> env_entry ds xs k d
  | le_spec m : m <> 0%N -> spec_read ds m k d -> env_entry ds xs k d
  | le_quot : quot_fixed k = true -> quot_fixed_ok k d = true ->
      (exists cd, In (quot_cert_of k, cd) (Env.declarations Σ)) -> env_entry ds xs k d
  | le_ctor_params c : is_ctor_params_cert k = true -> d = Env.ConstantDecl c ->
      ctor_params_cert_ok G k c = true -> env_entry ds xs k d.
End Reads.

(** ** The readings, unfolded *)

Lemma unmasked_at0 ns : unmasked (at0 ns) = ns.
Proof. apply unmasked_at_0. Qed.

Lemma back_const_reads G be k c x :
  back_const G be k c = Some x ->
  exists n, k = kn n (be_mask be) /\ xc_name x = canon_name n /\ xc_univs x = unmasked be /\
    xc_theorem x = false /\ univs_ok_at (is_eq0 k) be (Env.cst_universes c) = true /\
    lean_of_term G be (Env.cst_type c) = Some (xc_type x) /\ reads_body G be (Env.cst_body c) (xc_body x).
Proof.
  unfold back_const. destruct (decode_kn k) as [[[n m] []]|] eqn:hd; try discriminate.
  destruct (negb (m =? be_mask be)%N || _) eqn:hc; [discriminate|].
  apply orb_false_iff in hc as [hm hu]. apply negb_false_iff, N.eqb_eq in hm. apply negb_false_iff in hu. subst m.
  destruct (lean_of_term _ _ (Env.cst_type c)) as [ty|] eqn:hty; [|discriminate].
  destruct (Env.cst_body c) as [b|] eqn:hb.
  - destruct (lean_of_term _ _ b) as [b'|] eqn:hb'; [|discriminate]. intros [= <-].
    exists n. apply decode_kn_spec in hd. repeat split; auto.
  - intros [= <-]. exists n. apply decode_kn_spec in hd. repeat split; auto.
Qed.

Lemma back_ind_reads G be k mb x :
  back_ind G be k mb = Some x ->
  exists n b, k = kn n (be_mask be) /\ is_quot_kn k = false /\ xi_name x = canon_name n /\
    xi_univs x = unmasked be /\ xi_recs x = [] /\ univs_ok_at (is_eq0 k) be (Env.ind_universes mb) = true /\
    Env.ind_variance mb = None /\ Env.ind_bodies mb = [b] /\
    Env.ind_finite mb = (if xi_recursive x then Finite else BiFinite) /\
    lean_of_term G be (Env.ind_type b) = Some (xi_type x) /\
    Env.ind_npars mb = xi_nparams x /\ xi_nindices x = count_after (Env.ind_npars mb) (Env.ind_type b) /\
    omap (back_ctor G be mb b k) (Env.ind_ctors b) = Some (xi_ctors x).
Proof.
  unfold back_ind. destruct (is_quot_kn k) eqn:hq; [discriminate|].
  destruct (decode_kn k) as [[[n m] []]|] eqn:hd; try discriminate.
  match goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:hc; [discriminate|] end.
  apply orb_false_iff in hc as [hc hv]. apply orb_false_iff in hc as [hm hu].
  apply negb_false_iff, N.eqb_eq in hm. apply negb_false_iff in hu. subst m.
  unfold block_body. destruct (Env.ind_bodies mb) as [|b [|]] eqn:hb; try discriminate.
  destruct (Env.ind_finite mb) eqn:hf; try discriminate.
  all: destruct (lean_of_term _ _ (Env.ind_type b)) as [ty|] eqn:hty; [|discriminate]; cbv zeta.
  all: destruct (omap _ (Env.ind_ctors b)) as [cs|] eqn:hcs; [|discriminate].
  all: intros [= <-]; exists n, b; apply decode_kn_spec in hd; cbn.
  all: repeat split; auto.
  all: now destruct (Env.ind_variance mb).
Qed.

Lemma back_rec_reads G be k c ki x :
  back_rec G be k c = Some (ki, x) ->
  exists n ii Γ hs mb b, k = kn_rec n (be_mask be) /\ ki = inductive_mind ii /\
    xrec_name x = canon_name n /\ xrec_univs x = unmasked be /\
    univs_ok be (Env.cst_universes c) = true /\
    lean_of_term G be (Env.cst_type c) = Some (xrec_type x) /\
    rec_heads G k c = Some (ii, Γ, hs) /\ block_of G (inductive_mind ii) = Some (mb, b) /\
    omap (fun '(cd, h) => rule_of G be (Env.ind_npars mb) cd h) (combine (Env.ind_ctors b) hs) = Some (xrec_rules x) /\
    xrec_nparams x = Env.ind_npars mb /\ xrec_nindices x = count_after (Env.ind_npars mb) (Env.ind_type b) /\
    xrec_nmotives x = 1 /\ xrec_nminors x = List.length (Env.ind_ctors b).
Proof.
  unfold back_rec. destruct (decode_kn k) as [[[n m] []]|] eqn:hd; try discriminate.
  destruct (negb (m =? be_mask be)%N || _) eqn:hc; [discriminate|].
  apply orb_false_iff in hc as [hm hu]. apply negb_false_iff, N.eqb_eq in hm. apply negb_false_iff in hu. subst m.
  destruct (rec_heads G k c) as [[[ii Γ] hs]|] eqn:hr; [|discriminate].
  destruct (block_of G (inductive_mind ii)) as [[mb b]|] eqn:hbl; [|discriminate].
  destruct (omap _ _) as [rules|] eqn:hrules; [|discriminate].
  destruct (lean_of_term _ _ _) as [ty|] eqn:hty; [|discriminate].
  intros [= <- <-]. exists n, ii, Γ, hs, mb, b. apply decode_kn_spec in hd. cbn. repeat split; auto.
Qed.

Lemma back_quot_cert_type G be k c q :
  back_quot_cert G be k c = Some q -> lean_of_term G be (Env.cst_type c) = Some (xq_type q).
Proof.
  unfold back_quot_cert. destruct (is_quot_cert k); [|discriminate]. cbn [negb].
  destruct (decode_cert k) as [[n m]|]; [|discriminate].
  destruct (quot_kind_of n); [|discriminate]. destruct (Env.cst_body c); [|discriminate].
  destruct (_ && _); [|discriminate].
  destruct (lean_of_term _ _ _); [|discriminate]. now intros [= <-].
Qed.

(** ** Kernel names *)

Lemma cert_kn k n m : is_quot_cert k = true -> decode_cert k = Some (n, m) -> k = quot_cert_of (kn n m).
Proof.
  intros hq hd. apply decode_cert_spec in hd. unfold quot_cert_of. rewrite <- hd.
  destruct k as [mp l]. cbn [fst snd]. f_equal. unfold is_quot_cert in hq. cbn [fst] in hq.
  destruct mp as [[|s [|]]| |]; try discriminate. apply string_eqb_spec in hq. now subst s.
Qed.

Lemma quot_kind_primitive n kd : quot_kind_of n = Some kd -> is_quot_primitive_name n = true.
Proof.
  unfold quot_kind_of. intros h.
  destruct (name_eqb n quot_name) eqn:e1; [apply name_eqb_eq in e1; subst; reflexivity|].
  destruct (name_eqb n quot_mk_name) eqn:e2; [apply name_eqb_eq in e2; subst; reflexivity|].
  destruct (name_eqb n quot_lift_name) eqn:e3; [apply name_eqb_eq in e3; subst; reflexivity|].
  destruct (name_eqb n quot_ind_name) eqn:e4; [apply name_eqb_eq in e4; subst; reflexivity|discriminate].
Qed.

(** ** The input by name *)

Lemma ri_recs_find ds k i r :
  KernameMap.find k (ri_recs (raw_input_of ds)) = Some (i, r) ->
  In (XDInd i) ds /\ In r (xi_recs i) /\ k = name_key (canon_name (xrec_name r)).
Proof.
  cbn [ri_recs raw_input_of]. revert k i r.
  match goal with |- forall k i r, KernameMap.find k (fold_left ?f ds ?m0) = _ -> _ =>
    apply (fold_inv f (fun mp => forall k i r, KernameMap.find k mp = Some (i, r) ->
      In (XDInd i) ds /\ In r (xi_recs i) /\ k = name_key (canon_name (xrec_name r))) ds m0) end.
  - intros k i r h. now apply find_empty in h.
  - intros mp d hd hm. destruct d as [c|i0|q]; [exact hm| |exact hm].
    match goal with |- forall k i r, KernameMap.find k (fold_left ?g ?l ?m1) = _ -> _ =>
      apply (fold_inv g (fun mp => forall k i r, KernameMap.find k mp = Some (i, r) ->
        In (XDInd i) ds /\ In r (xi_recs i) /\ k = name_key (canon_name (xrec_name r))) l m1) end;
      [exact hm|]. intros mp' r0 hr0 hm' k i r h.
    apply find_add in h as [[-> e]|h]; [|exact (hm' _ _ _ h)].
    injection e as -> ->. now split.
Qed.

Lemma ri_decls_name ds n d :
  KernameMap.find (name_key (canon_name n)) (ri_decls (raw_input_of ds)) = Some d ->
  In d ds /\ canon_name (xdecl_name d) = canon_name n.
Proof. intros h. apply ri_decls_find in h as [h e]. split; [exact h|]. symmetry. now apply name_key_inj. Qed.

Lemma ri_recs_name ds n i r :
  KernameMap.find (name_key (canon_name n)) (ri_recs (raw_input_of ds)) = Some (i, r) ->
  In (XDInd i) ds /\ In r (xi_recs i) /\ canon_name (xrec_name r) = canon_name n.
Proof.
  intros h. apply ri_recs_find in h as (h1 & h2 & e). split; [exact h1|]. split; [exact h2|].
  symmetry. now apply name_key_inj.
Qed.

(** ** Entries *)

Local Notation "x <-- m ;; k" := (match m with inr x => k | inl e => inl e end)
  (at level 100, m at next level, right associativity, only parsing).

Local Ltac destruct_matches_eqn h :=
  repeat match type of h with
  | context [match ?m with _ => _ end] => let e := fresh "e" in destruct m eqn:e; try discriminate h
  end.

(** A quotient certificate entry, with the presence of the primitive it
    certifies. *)
Lemma entry_cert_full ri G s k d s' :
  back_entry ri G s (k, d) = inr s' -> is_quot_cert k = true ->
  exists n m c ns q, decode_cert k = Some (n, m) /\ d = Env.ConstantDecl c /\
    names_at G (fst k, snd (kn n 0)) false = Some ns /\
    back_quot_cert G {| be_names := ns; be_mask := m |} k c = Some q /\ is_canon (ri_heads ri) (XDQuot q) = true /\
    (exists p, lookup G (kn n m) = Some p) /\
    (m = 0%N -> s' = add_decl s (XDQuot q)) /\
    (m <> 0%N -> s' = s /\ exists raw, KernameMap.find (name_key (canon_name n)) (ri_decls ri) = Some raw /\
       same_at (ri_heads ri) m (XDQuot q) raw = true).
Proof.
  intros h hq. unfold back_entry, need, check, bfail in h. rewrite hq in h. cbv beta iota zeta in h.
  destruct (decode_cert k) as [[n m]|] eqn:h0; [|discriminate h].
  destruct d as [c|mb]; cbn [as_const] in h; [|discriminate h].
  destruct (names_at G _ false) as [ns|] eqn:h5; [|discriminate h].
  destruct (names_unique ns) eqn:hu; [|discriminate h].
  destruct (back_quot_cert G _ k c) as [q|] eqn:hb; [|discriminate h].
  destruct (is_canon _ (XDQuot q)) eqn:h3; [|discriminate h].
  exists n, m, c, ns, q. do 5 (split; [first [reflexivity|eassumption]|]).
  destruct (lookup G (kn n m)) as [p|] eqn:hl; [|discriminate h].
  destruct (univs_eqb _ _); [|discriminate h].
  split; [now exists p|].
  all: destruct (m =? 0)%N eqn:hm;
        [injection h as <-; apply N.eqb_eq in hm; split; [now intros _|intros e; contradiction]|].
  all: apply N.eqb_neq in hm; split; [intros e; contradiction|intros _].
  all: destruct (KernameMap.find _ (ri_decls ri)) as [raw|]; [|discriminate h].
  all: destruct (same_at _ _ _ raw) eqn:h4; [|discriminate h]; injection h as <-; split; [reflexivity|]; now exists raw.
Qed.

(** Only certificate entries add quotient declarations. *)
Lemma entry_noquot ri G s k d s' :
  back_entry ri G s (k, d) = inr s' -> is_quot_cert k = false ->
  forall q, In (XDQuot q) (bs_decls s') -> In (XDQuot q) (bs_decls s).
Proof.
  intros h hq. unfold back_entry, need, check, bfail, certified in h. rewrite hq in h.
  destruct_matches_eqn h; injection h as <-; cbn [add_decl bs_decls];
    intros q hin; cbn in hin; first [exact hin|destruct hin as [hqe|hin2]; [discriminate hqe|exact hin2]].
Qed.

Lemma entry_ctor_params ri G s k d s' :
  back_entry ri G s (k, d) = inr s' -> is_quot_cert k = false -> is_ctor_params_cert k = true ->
  exists c, d = Env.ConstantDecl c /\ ctor_params_cert_ok G k c = true.
Proof.
  intros h hq hc. unfold back_entry, need, check, bfail in h. rewrite hq, hc in h. cbv beta iota zeta in h.
  destruct d as [c|mb]; cbn [as_const] in h; [|discriminate h].
  destruct (ctor_params_cert_ok G k c) eqn:ho; [|discriminate h]. now exists c.
Qed.

(** ** One environment that reads back *)

Section Spec.
  Context (ds xs : list xdecl) (Σ : Env.global_env).
  Context (stF : bstate) (A : list xdecl) (hnd : NoDup (map fst (Env.declarations Σ)))
    (hfold : fold_left (step_entry (raw_input_of ds) (benv_of Σ)) (List.rev (Env.declarations Σ))
               (inr {| bs_decls := []; bs_recs := [] |}) = inr stF)
    (hatt : attach_all (heads_of ds) (List.rev (bs_recs stF)) (List.rev (bs_decls stF)) = inr A)
    (hcw : canon_x_with (heads_of ds) 0 A = Some xs).

  Local Abbreviation G := (benv_of Σ).
  Local Abbreviation ri := (raw_input_of ds).
  Local Abbreviation h := (heads_of ds).

  Lemma entry_in k d : In (k, d) (Env.declarations Σ) ->
    exists s s', back_entry ri G s (k, d) = inr s' /\ st_incl s' stF.
  Proof. intros hin. apply (proj2 (fold_entries _ _ _ _ _ hfold)). now apply -> in_rev. Qed.

  Lemma xs_unique : exists LA, NoDup (all_names LA) /\ (forall x, In x xs <-> In x LA).
  Proof. destruct (canon_x_with_spec _ _ _ _ hcw) as (LA & _ & hnd' & hA). now exists LA. Qed.

  Lemma xs_named d d' : In d xs -> In d' xs -> xdecl_name d = xdecl_name d' -> d = d'.
  Proof. destruct xs_unique as (LA & h1 & h2). exact (same_named xs LA h1 h2 d d'). Qed.

  Lemma xs_rec j j' x x' :
    In (XDInd j) xs -> In (XDInd j') xs -> In x (xi_recs j) -> In x' (xi_recs j') -> xrec_name x = xrec_name x' ->
    j = j' /\ x = x'.
  Proof. destruct xs_unique as (LA & h1 & h2). exact (same_rec xs LA h1 h2 j j' x x'). Qed.

  (** A declaration of [bs_decls] other than an inductive, in normal form, is in [xs]. *)
  Lemma plain_in_xs d : In d (bs_decls stF) -> match d with XDInd _ => False | _ => True end ->
    is_canon h d = true -> In d xs.
  Proof.
    intros hin hk hc. destruct (attach_all_spec _ _ _ _ hatt) as [h1 _].
    assert (hA : In d A).
    { specialize (h1 d (proj1 (in_rev _ _) hin)). destruct d; [exact h1|contradiction|exact h1]. }
    destruct (canon_x_with_spec _ _ _ _ hcw) as (LA & hoA & _ & hA').
    destruct (omap_In _ _ _ _ hoA hA) as (y & hy & hyin). rewrite (is_canon_eq _ _ hc) in hy.
    injection hy as <-. now apply hA'.
  Qed.

  (** A recursor at mask 0 is attached to the inductive it eliminates. *)
  Lemma rec0_attached k c n :
    In (k, Env.ConstantDecl c) (Env.declarations Σ) -> decode_kn k = Some (n, 0%N, true) ->
    exists ns ki x j, back_rec G (at0 ns) k c = Some (ki, x) /\ In (XDInd j) xs /\ In x (xi_recs j) /\
      decl_name_of ki = Some (xi_name j).
  Proof.
    intros hin hd. destruct (entry_in _ _ hin) as (s & s' & he & [_ hi2]).
    destruct (decode_not_cert _ _ _ _ hd) as [hq hc].
    destruct (entry_gen _ _ _ _ _ _ _ _ _ he hq hc hd eq_refl) as (ns & _ & _ & hg).
    cbn [gen_read] in hg. destruct hg as (ki & x & hb & h0 & _).
    destruct (h0 eq_refl) as (iname & hki & ->).
    assert (hr : In (iname, x) (bs_recs stF)) by (apply hi2; now left).
    destruct (attach_all_spec _ _ _ _ hatt) as [_ h2].
    destruct (h2 _ _ (proj1 (in_rev _ _) hr)) as (i & hA & hin_name & hrx & hcr).
    destruct (canon_x_with_spec _ _ _ _ hcw) as (LA & hoA & _ & hA').
    destruct (omap_In _ _ _ _ hoA hA) as (y & hy & hyin).
    destruct (canon_ind_inv _ _ _ _ hy) as (j & rs & -> & _ & hrs & hsort & hjn & hnames).
    apply is_canon_rec_eq in hcr. pose proof (canon_rec_ctors _ _ _ _ _ hcr) as hcn.
    rewrite <- map_map with (f := xk_name) (g := canon_name) in hnames. rewrite hcn in hnames.
    rewrite hnames in hrs. destruct (omap_In _ _ _ _ hrs hrx) as (r' & hr' & hin').
    rewrite hcr in hr'. injection hr' as <-.
    exists ns, ki, x, j. split; [exact hb|]. split; [now apply hA'|]. split; [rewrite hsort; now apply sort_by_In|].
    rewrite hki, hjn, hin_name. f_equal. unfold decl_name_of in hki.
    destruct (decode_kn ki) as [[[n' m'] []]|]; try discriminate. injection hki as <-. now rewrite canon_name_idem.
  Qed.

  (** The quotient declarations of the read-back come from certificates at mask 0. *)
  Definition quot_from (q : xquot) : Prop :=
    exists k n c ns, In (k, Env.ConstantDecl c) (Env.declarations Σ) /\ is_quot_cert k = true /\
      decode_cert k = Some (n, 0%N) /\ names_at G (fst k, snd (kn n 0)) false = Some ns /\
      back_quot_cert G {| be_names := ns; be_mask := 0 |} k c = Some q /\ is_canon h (XDQuot q) = true /\
      (exists p, lookup G (kn n 0) = Some p).

  Lemma fold_quot L st stF' :
    fold_left (step_entry ri G) L (inr st) = inr stF' ->
    (forall kd, In kd L -> In kd (Env.declarations Σ)) ->
    (forall q, In (XDQuot q) (bs_decls st) -> quot_from q) ->
    forall q, In (XDQuot q) (bs_decls stF') -> quot_from q.
  Proof.
    induction L as [|[k d] L ih] in st |- *; cbn [fold_left]; [intros [= <-]; auto|].
    change (step_entry ri G (inr st) (k, d)) with (back_entry ri G st (k, d)).
    destruct (back_entry ri G st (k, d)) as [e|s'] eqn:he; [now rewrite fold_entry_inl|].
    intros hf hL hst. apply (ih s' hf); [intros kd hin; apply hL; now right|].
    assert (hin : In (k, d) (Env.declarations Σ)) by (apply hL; now left).
    intros q hq. destruct (is_quot_cert k) eqn:hc.
    - destruct (entry_cert_full _ _ _ _ _ _ he hc) as (n & m & c & ns & q' & hdc & -> & hns & hb & hcn & hp & h0 & hm).
      destruct (N.eq_dec m 0) as [->|hne].
      + rewrite (h0 eq_refl) in hq. cbn in hq. destruct hq as [e|hq]; [|exact (hst _ hq)].
        injection e as <-. exists k, n, c, ns. repeat split; auto.
      + destruct (hm hne) as [-> _]. exact (hst _ hq).
    - exact (hst _ (entry_noquot _ _ _ _ _ _ he hc _ hq)).
  Qed.

  Lemma quot_in_xs q : In (XDQuot q) xs -> quot_from q.
  Proof.
    intros hq. destruct (canon_x_with_spec _ _ _ _ hcw) as (LA & hoA & _ & hA').
    apply hA' in hq. destruct (omap_In_inv _ _ _ _ hoA hq) as (a & ha & hca).
    pose proof (attach_all_from _ _ _ _ hatt a ha) as hfrom.
    destruct a as [c|i|q0].
    - destruct (canon_const_inv _ _ _ _ hca) as (? & e & _). discriminate e.
    - destruct (canon_ind_inv _ _ _ _ hca) as (? & ? & e & _). discriminate e.
    - apply in_rev in hfrom.
      assert (hqf : quot_from q0).
      { apply (fold_quot _ _ _ hfold); [intros kd hin; now apply in_rev|cbn; intros _ []|exact hfrom]. }
      destruct hqf as (k & n & c & ns & hin & hc & hdc & hns & hb & hcn & hp).
      rewrite (is_canon_eq _ _ hcn) in hca. injection hca as <-.
      exists k, n, c, ns. repeat split; auto.
  Qed.

  (** The quotient certificate [(k, d)] at mask 0, read as the item [LQuot q]. *)
  Lemma cert_item k c n ns q :
    In (k, Env.ConstantDecl c) (Env.declarations Σ) -> is_quot_cert k = true -> decode_cert k = Some (n, 0%N) ->
    back_quot_cert G {| be_names := ns; be_mask := 0 |} k c = Some q ->
    (exists p, lookup G (kn n 0) = Some p) ->
    reads_item Σ k (Env.ConstantDecl c) (LQuot q).
  Proof.
    intros hin hc hdc hb hp. rewrite (cert_kn _ _ _ hc hdc).
    destruct (back_quot_cert_name _ _ _ _ _ hb) as (n' & hd' & hn & hu & hk). rewrite hdc in hd'.
    injection hd' as <-. change (xq_univs q = unmasked (at0 ns)) in hu. rewrite unmasked_at0 in hu. subst ns.
    rewrite (cert_kn _ _ _ hc hdc) in hb.
    constructor; [exact hn|exact hb|exact (back_quot_cert_type _ _ _ _ _ hb)|].
    destruct hp as (p & hl). exists p. split; [exact (lookup_In _ _ _ hl)|].
    apply lookup_In in hl. destruct (entry_in _ _ hl) as (s & s' & he & _).
    destruct (entry_quot _ _ _ _ _ _ _ _ he (proj1 (decode_not_cert _ _ _ _ (decode_kn_kn n 0)))
      (proj2 (decode_not_cert _ _ _ _ (decode_kn_kn n 0))) (decode_kn_kn n 0) (quot_kind_primitive _ _ hk))
      as [(c' & -> & ho) _]; exact ho.
  Qed.

  Lemma const_item k c ns x :
    back_const G (at0 ns) k c = Some x -> reads_item Σ k (Env.ConstantDecl c) (LConst x).
  Proof.
    intros hb. destruct (back_const_reads _ _ _ _ _ hb) as (n & -> & hn & hu & ht & hok & hty & hbody).
    rewrite unmasked_at0 in hu. subst ns. now constructor.
  Qed.

  Lemma ind_item k mb ns x :
    back_ind G (at0 ns) k mb = Some x -> reads_item Σ k (Env.InductiveDecl mb) (LInd x).
  Proof.
    intros hb. destruct (back_ind_reads _ _ _ _ _ hb) as (n & b & -> & hq & hn & hu & hr & hok & hv & hbs & hf & hty & hp & hi & hcs).
    rewrite unmasked_at0 in hu. subst ns. econstructor; eassumption.
  Qed.

  Lemma rec_item k c ns ki x iname :
    back_rec G (at0 ns) k c = Some (ki, x) -> decl_name_of ki = Some iname ->
    reads_item Σ k (Env.ConstantDecl c) (LRec iname x).
  Proof.
    intros hb hn. destruct (back_rec_reads _ _ _ _ _ _ hb)
      as (n & ii & Γ & hs & mb & b & -> & -> & hxn & hu & hok & hty & hrh & hbl & hrules & h1 & h2 & h3 & h4).
    rewrite unmasked_at0 in hu. subst ns. econstructor; eassumption.
  Qed.

  (** Every Lean declaration of [xs] is in [Σ]. *)
  Lemma items_in it : In it (lean_items xs) -> exists k d, In (k, d) (Env.declarations Σ) /\ reads_item Σ k d it.
  Proof.
    intros hit. unfold lean_items in hit. apply in_flat_map in hit as (x & hx & hit).
    destruct x as [c|j|q]; cbn [items_of_decl In] in hit.
    - destruct hit as [<-|[]].
      destruct (from_xs _ _ _ _ _ (xc_name c) hfold hatt hcw (XDConst c) RConst hx (conj eq_refl eq_refl) I
        ltac:(discriminate)) as (k & d0 & n0 & hin & hd & hn).
      destruct (quot_fixed k) eqn:hqf.
      + exfalso. destruct (entry_in _ _ hin) as (s & s' & he & _). destruct (decode_not_cert _ _ _ _ hd) as [hq hc].
        unfold quot_fixed in hqf. rewrite hd in hqf.
        destruct (entry_quot _ _ _ _ _ _ _ _ he hq hc hd hqf) as [_ (cd & hl)].
        destruct (cert_chain ds xs Σ stF A hfold hatt hcw (quot_cert_of k) cd n0 0 (lookup_In _ _ _ hl) eq_refl
          (decode_cert_of _ _ _ hd)) as (q0 & hq0 & hn0 & _).
        pose proof (xs_named _ _ hx hq0 ltac:(cbn; congruence)). discriminate.
      + destruct (gen_reading ds xs Σ stF A hnd hfold hatt hcw _ _ _ _ _ hin hd (gen_flags_of _ _ _ _ hd hqf))
          as (ns & _ & _ & hr).
        destruct d0 as [c0|mb]; cbn [reads_as] in hr.
        * destruct hr as (x & hb & (x0 & hx0 & hn0 & _ & e0) & _). specialize (e0 eq_refl). subst x0.
          pose proof (xs_named _ _ hx hx0 ltac:(cbn; congruence)) as e. injection e as <-.
          exists k, (Env.ConstantDecl c0). split; [exact hin|]. now apply (const_item _ _ ns).
        * destruct hr as (_ & x & _ & (j & hj & hjn & _) & _).
          pose proof (xs_named _ _ hx hj ltac:(cbn; congruence)). discriminate.
    - destruct hit as [<-|hit].
      + destruct (from_xs _ _ _ _ _ (xi_name j) hfold hatt hcw (XDInd j) RInd hx (or_introl (conj eq_refl eq_refl)) I
          ltac:(discriminate)) as (k & d0 & n0 & hin & hd & hn).
        destruct (quot_fixed k) eqn:hqf.
        * exfalso. destruct (entry_in _ _ hin) as (s & s' & he & _). destruct (decode_not_cert _ _ _ _ hd) as [hq hc].
          unfold quot_fixed in hqf. rewrite hd in hqf.
          destruct (entry_quot _ _ _ _ _ _ _ _ he hq hc hd hqf) as [_ (cd & hl)].
          destruct (cert_chain ds xs Σ stF A hfold hatt hcw (quot_cert_of k) cd n0 0 (lookup_In _ _ _ hl) eq_refl
            (decode_cert_of _ _ _ hd)) as (q0 & hq0 & hn0 & _).
          pose proof (xs_named _ _ hx hq0 ltac:(cbn; congruence)). discriminate.
        * destruct (gen_reading ds xs Σ stF A hnd hfold hatt hcw _ _ _ _ _ hin hd (gen_flags_of _ _ _ _ hd hqf))
            as (ns & _ & _ & hr).
          destruct d0 as [c0|mb]; cbn [reads_as] in hr.
          -- destruct hr as (x & _ & (x0 & hx0 & hn0 & _) & _).
             pose proof (xs_named _ _ hx hx0 ltac:(cbn; congruence)). discriminate.
          -- destruct hr as (_ & x & hb & (j' & hj' & hjn & _ & e0) & _). specialize (e0 eq_refl).
             pose proof (xs_named _ _ hx hj' ltac:(cbn; congruence)) as e. injection e as <-. subst x.
             exists k, (Env.InductiveDecl mb). split; [exact hin|]. now apply (ind_item _ _ ns).
      + apply in_map_iff in hit as (r & <- & hr).
        destruct (from_xs _ _ _ _ _ (xrec_name r) hfold hatt hcw (XDInd j) RRec hx
          (or_intror (or_intror (conj (in_map _ _ _ hr) eq_refl))) I ltac:(discriminate)) as (k & d0 & n0 & hin & hd & hn).
        destruct d0 as [c0|mb].
        * destruct (rec0_attached _ _ _ hin hd) as (ns & ki & x & j' & hb & hj' & hx' & hki).
          destruct (back_rec_name _ _ _ _ _ _ hb) as (n1 & hd1 & hn1 & _). rewrite hd in hd1. injection hd1 as <-.
          destruct (xs_rec _ _ _ _ hx hj' hr hx' ltac:(congruence)) as [<- <-].
          exists k, (Env.ConstantDecl c0). split; [exact hin|]. exact (rec_item _ _ ns _ _ _ hb hki).
        * exfalso. destruct (gen_reading ds xs Σ stF A hnd hfold hatt hcw _ _ _ _ _ hin hd eq_refl) as (ns & _ & _ & hrd).
          cbn [reads_as] in hrd. destruct hrd as [e _]. discriminate e.
    - destruct hit as [<-|[]].
      destruct (quot_in_xs _ hx) as (k & n & c & ns & hin & hc & hdc & hns & hb & hcn & hp).
      exists k, (Env.ConstantDecl c). split; [exact hin|]. exact (cert_item _ _ _ _ _ hin hc hdc hb hp).
  Qed.

  (** Every declaration of [Σ] is one of [lean_entry]. *)
  Lemma entries_of k d : In (k, d) (Env.declarations Σ) -> env_entry Σ ds xs k d.
  Proof.
    intros hin. destruct (entry_in _ _ hin) as (s & s' & he & [hi1 hi2]).
    destruct (is_quot_cert k) eqn:hc.
    - destruct (entry_cert_full _ _ _ _ _ _ he hc) as (n & m & c & ns & q & hdc & -> & hns & hb & hcn & hp & h0 & hm).
      destruct (N.eq_dec m 0) as [->|hne].
      + apply (le_item _ _ _ _ _ (LQuot q)).
        * assert (hq : In (XDQuot q) xs).
          { apply plain_in_xs; [apply hi1; rewrite (h0 eq_refl); now left|exact I|exact hcn]. }
          apply in_flat_map. exists (XDQuot q). split; [exact hq|now left].
        * exact (cert_item _ _ _ _ _ hin hc hdc hb hp).
      + apply (le_spec _ _ _ _ _ m hne). destruct (hm hne) as [_ (raw & hfi & hsa)].
        apply ri_decls_name in hfi as [hraw hrn]. rewrite (cert_kn _ _ _ hc hdc) in hb |- *.
        econstructor; [exact hraw|exact hrn|exact hb|exact (same_at_eq _ _ _ _ hcn hsa)].
    - destruct (is_ctor_params_cert k) eqn:hcp.
      + destruct (entry_ctor_params _ _ _ _ _ _ he hc hcp) as (c & -> & ho). eapply le_ctor_params; eauto.
      + destruct (entry_decodes _ _ _ _ _ _ he hc hcp) as (n & m & r & hd).
        destruct (quot_fixed k) eqn:hqf.
        * unfold quot_fixed in hqf. rewrite hd in hqf. destruct r; [discriminate|].
          destruct (entry_quot _ _ _ _ _ _ _ _ he hc hcp hd hqf) as [hok (cd & hl)].
          apply le_quot; [unfold quot_fixed; now rewrite hd| |exists cd; exact (lookup_In _ _ _ hl)].
          destruct hok as (c & -> & ho); exact ho.
        * destruct (gen_reading ds xs Σ stF A hnd hfold hatt hcw _ _ _ _ _ hin hd (gen_flags_of _ _ _ _ hd hqf))
            as (ns & _ & _ & hr).
          pose proof (decode_kn_spec _ _ _ _ hd) as ek.
          destruct (N.eq_dec m 0) as [->|hne].
          -- destruct d as [c|mb]; cbn [reads_as] in hr.
             ++ destruct r.
                ** destruct (rec0_attached _ _ _ hin hd) as (ns' & ki & x & j & hb & hj & hx & hki).
                   apply (le_item _ _ _ _ _ (LRec (xi_name j) x)).
                   --- apply in_flat_map. exists (XDInd j). split; [exact hj|]. right. now apply in_map.
                   --- exact (rec_item _ _ ns' _ _ _ hb hki).
                ** destruct hr as (x & hb & (x0 & hx0 & _ & _ & e0) & _). rewrite (e0 eq_refl) in hx0.
                   apply (le_item _ _ _ _ _ (LConst x)).
                   --- apply in_flat_map. exists (XDConst x). split; [exact hx0|now left].
                   --- exact (const_item _ _ ns _ hb).
             ++ destruct hr as (_ & x & hb & (j & hj & _ & _ & e0) & _).
                apply (le_item _ _ _ _ _ (LInd x)).
                ** apply in_flat_map. exists (XDInd j). split; [exact hj|]. left. now rewrite (e0 eq_refl).
                ** exact (ind_item _ _ ns _ hb).
          -- apply (le_spec _ _ _ _ _ m hne).
             destruct d as [c|mb]; cbn [reads_as] in hr.
             ++ destruct r.
                ** destruct hr as (ki & x & hb & _ & hm). destruct (hm hne) as (i & rr & hfi & hcr).
                   apply ri_recs_name in hfi as (hi & hrr & hrn). rewrite ek in hb |- *.
                   econstructor; [exact hi|exact hrr|exact hrn|exact hb|exact hcr].
                ** destruct hr as (x & hb & _ & hm). destruct (hm hne) as (raw & hfi & hcd).
                   apply ri_decls_name in hfi as [hraw hrn]. rewrite ek in hb |- *.
                   econstructor; [exact hraw|exact hrn|exact hb|exact hcd].
             ++ destruct hr as (hr0 & x & hb & _ & hm). subst r. destruct (hm hne) as (i & hfi & hcd).
                apply ri_decls_name in hfi as [hraw hrn]. rewrite ek in hb |- *.
                econstructor; [exact hraw|exact hrn|exact hb|exact hcd].
  Qed.
End Spec.

(** ** The theorems *)

(** The declarations of the normal form of a Lean file ([nf_of]: [canon_x]
    of what [resolve] reads; none if it has no normal form). *)
Definition lean_norm_decls (f : lfile) : list xdecl :=
  match nf_of f with Some xs => xs | None => [] end.

(** The checked environment [Σt] contains the Lean declaration [x] at
    mask 0 (read in [norm_template Σt], [reads_item]). *)
Definition lean_decl_in (Σt : Env.global_env) (x : xdecl) : Prop := decl_in (norm_template Σt) x.

(** What the declaration [(k, d)] of [norm_template Σt] is, for the input
    [f] ([env_entry]): a Lean declaration of the normal form of [f] at
    mask 0, a specialisation of a declaration of [f] at another mask, a
    fixed quotient primitive, or a constructor-parameter certificate. *)
Definition lean_entry (Σt : Env.global_env) (f : lfile) (k : kername) (d : Env.global_decl) : Prop :=
  exists ds, resolve f = IOk ds /\ env_entry (norm_template Σt) ds (lean_norm_decls f) k d.

(** A passed Lean check, declaration by declaration: the input [f] reads
    as the declarations [ds] ([resolve]), whose normal form is [xs]
    ([canon_x]; [norm_lean f] is the file of [xs]); every Lean
    declaration of [xs] is in [norm_template Σt] at mask 0, and every
    declaration of [norm_template Σt] is a declaration of [xs] at mask 0,
    the specialisation of an input declaration at another mask, a fixed
    quotient primitive with its certificate, or a constructor-parameter
    certificate.  The kernel names of [norm_template Σt] are distinct. *)
Theorem back_lean_spec f Σt :
  back_lean f Σt = Some (norm_lean f) ->
  exists ds xs, resolve f = IOk ds /\ canon_x ds = Some xs /\ norm_lean f = lfile_of xs /\
    lean_norm_decls f = xs /\ NoDup (map fst (Env.declarations (norm_template Σt))) /\
    (forall x, In x xs -> decl_in (norm_template Σt) x) /\
    (forall k d, In (k, d) (Env.declarations (norm_template Σt)) -> env_entry (norm_template Σt) ds xs k d).
Proof.
  intros hb0. pose proof hb0 as hb1. unfold back_lean in hb1.
  destruct (resolve f) as [ds| |] eqn:hr; try discriminate.
  destruct (canon_x ds) as [xs|] eqn:hc; [|discriminate].
  destruct (back_x ds (norm_template Σt)) as [ys|] eqn:hb; [|discriminate].
  destruct (list_eqb xdecl_eqb ys xs) eqn:he; [|discriminate].
  apply (list_eqb_eq _ _ _ xdecl_eqb_eq) in he. subst ys.
  assert (hn : norm_lean f = lfile_of xs) by (unfold norm_lean; now rewrite hr, hc).
  destruct (back_x_inv _ _ _ hb) as (hnd & stF & A & hf & ha & hcw).
  exists ds, xs. split; [reflexivity|]. split; [exact hc|]. split; [exact hn|].
  split; [unfold lean_norm_decls, nf_of; now rewrite hr, hc|]. split; [exact hnd|]. split.
  - intros x hx it hit. apply (items_in ds xs _ stF A hnd hf ha hcw).
    apply in_flat_map. now exists x.
  - intros k d hin. exact (entries_of ds xs _ stF A hnd hf ha hcw k d hin).
Qed.

(** Every declaration of the normal form of the input is in the checked
    environment. *)
Theorem lean_decls_in f Σt :
  lean_wf f = true -> back_lean f Σt = Some (norm_lean f) ->
  forall x, In x (lean_norm_decls f) -> lean_decl_in Σt x.
Proof.
  intros _ hb x. destruct (back_lean_spec f Σt hb) as (ds & xs & _ & _ & _ & e & _ & hin & _). rewrite e. exact (hin x).
Qed.

(** The checked environment has nothing else: at mask 0 only the
    declarations of the normal form of the input, at other masks their
    specialisations, and the fixed quotient primitives and the
    certificates. *)
Theorem lean_decls_cover f Σt :
  lean_wf f = true -> back_lean f Σt = Some (norm_lean f) ->
  forall k d, In (k, d) (Env.declarations (norm_template Σt)) -> lean_entry Σt f k d.
Proof.
  intros _ hb k d hin. destruct (back_lean_spec f Σt hb) as (ds & xs & hr & _ & _ & e & _ & _ & hcov).
  exists ds. split; [exact hr|]. unfold lean_norm_decls in *. rewrite e. exact (hcov k d hin).
Qed.

(** The input is [lean_equiv] ([LeanEquiv]) to the Lean file read back
    from the checked environment. *)
Theorem lean_back_equiv_input f Σt :
  back_lean f Σt = Some (norm_lean f) -> lean_equiv f (norm_lean f).
Proof.
  intros hb. apply lean_equiv_norm. destruct (back_lean_spec f Σt hb) as (ds & xs & _ & _ & hn & _).
  rewrite hn. intros e. apply (print_no_normal_form xs). now rewrite e.
Qed.
