(* Distributed under the terms of the MIT license. *)
(** * Lean back-translation: what it determines

    The injectivity of the Lean back-translation: two terms that [LeanBack.lean_of_term] reads as the same Lean
    expression are equal up to what the reading does not look at, the
    erasure [erase_term]:

    - relevances, and the binder name [nNamed ""], which reads as the
      anonymous name like [nAnon];
    - the nesting of applications ([tApp f []] is [f], [tApp (tApp f a)
      b] is [tApp f (a ++ b)]: the reading flattens spines);
    - the kernel names of references, in normal form ([canon_kn]: the
      Lean name through [canon_name], so [[a.b]] and [[a, b]] read
      alike);
    - projections: their number of parameters and the mask of their
      inductive, which [XProj] does not keep, and the form: the
      one-branch elimination of [step_project] is the projection it
      computes ([case_projection]).

    References are the one case that the term alone does not determine:
    a constant, a recursor, an inductive type and a constructor read as a
    Lean name, which the environment resolves.  [lean_of_term_inj] takes
    this as a hypothesis ([heads_agree]: a reference that reads as the
    same name at the same mask in both environments is the same up to
    [canon_kn]); the mask and the universe instance of a reference are
    determined by the levels it reads as ([lean_of_instance_inj]: a
    universe never reads as level zero, which marks the masked
    positions).

    Declarations (the readers of [LeanBack] at a [back_env]): two
    declarations read as the same Lean declaration have kernel names
    equal after [canon_kn] and are equal up to the erasure of
    declarations, in the sense of [ExportJsonEnv.constant_equiv] and
    [mib_equiv] (universe constraint sets compared as sets):
    - constants ([back_const_inj], [erase_const]): types and bodies by
      [erase_term]; the universe context is determined by the [back_env]
      ([univs_ok_equiv]); [cst_relevance] is derived;
    - quotient certificates ([back_quot_cert_inj], [erase_cert]): the
      certificate's kernel name itself (its name is one of four); the
      type by [erase_term], the body, compared with the canonical
      reference, in normal form up to relevance ([upto_relevance]);
    - inductive blocks ([back_ind_inj], [erase_ind]): [ind_finite],
      [ind_npars], the universe context, the variance (checked to be
      [None]), the arity, the constructors' names and types; a
      constructor type is the one [back_ctor] reads (with its
      certificate's parameter types, [ctor_type_read]), with the block in
      place of the block's variable ([read_blk]); the name of the body
      (not read: the kernel name carries it), its sort, indices,
      eliminations, projections, relevance, the parameters and the
      constructors' arguments, indices and arities are derived;
    - recursors ([back_rec_inj], [erase_rec]): the type, and the body as
      its rule heads ([rec_heads]): the shape around the heads is checked
      at run time by [rec_heads], not characterised by a theorem.

    The environment level, which discharges [heads_agree] and the
    hypotheses on the [back_env], is [LeanBackInj.lean_back_inj].  Not
    proved: the [Quot] blocks and
    constants (fixed terms, compared up to relevance and [norm_term]),
    and the constructor-parameter certificates themselves, a residual:
    they are compared by [same_upto_relevance], which [erase_term] does
    not refine ([canon_kn], the projection forms, [nNamed ""]), so "the
    same erased block has the same certificate up to relevance" is false
    as stated; what holds is that their information (the parameter
    types) is inlined into the constructor types that [erase_ind] keeps
    ([ctor_type_read]), and that they are inert otherwise ([decode_kn]
    refuses their module, so no term reads them; [ctor_params_cert_ok]
    ties each to a constructor of a block at its mask).

    Main results: [name_of_string_inj], [lean_of_universe_inj],
    [lean_of_sort_inj], [lean_of_instance_inj], [lean_of_term_inj],
    [read_blk], [back_const_inj], [back_quot_cert_inj], [back_ind_inj],
    [back_rec_inj]. *)
From Stdlib Require Import List NArith Bool Lia.
From MetaRocq.Utils Require Import utils bytestring ByteCompare ByteCompareSpec.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJson ExportJsonCodec ExportJsonEnv TemplateContract LeanAst LeanQuotient LeanTranslate
  LeanNorm LeanBack.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope list_scope.

Set Default Goal Selector "!".

Local Notation "x <- m ;; k" := (match m with Some x => k | None => None end)
  (at level 100, m at next level, right associativity, only parsing).

(** ** Names *)

Lemma byte_eqb_eq (a b : Byte.byte) : ByteCompare.eqb a b = true -> a = b.
Proof.
  rewrite ByteCompareSpec.eqb_compare. destruct (ByteCompare.compare a b) eqn:e; try discriminate.
  intros _. now apply ByteCompareSpec.compare_eq.
Qed.

Lemma split_dots_nonempty s : split_dots s <> [].
Proof.
  destruct s as [|b s]; cbn; [discriminate|].
  destruct (ByteCompare.eqb b "."%byte); [discriminate|].
  destruct (split_dots s); discriminate.
Qed.

Lemma concat_split_dots s : String.concat "." (split_dots s) = s.
Proof.
  induction s as [|b s ih]; [reflexivity|]. cbn [split_dots].
  pose proof (split_dots_nonempty s) as hne.
  destruct (ByteCompare.eqb b "."%byte) eqn:e.
  - apply byte_eqb_eq in e. subst b.
    destruct (split_dots s) as [|c cs]; [contradiction|].
    change (String.concat "." (String.EmptyString :: c :: cs)) with (String.String "."%byte (String.concat "." (c :: cs))).
    now rewrite ih.
  - destruct (split_dots s) as [|c cs]; [contradiction|].
    destruct cs as [|c' cs]; [now cbn in *; subst c|].
    change (String.concat "." (String.String b c :: c' :: cs))
      with (String.String b (String.concat "." (c :: c' :: cs))).
    now rewrite ih.
Qed.

Definition show_comp (c : lean_comp) : string := match c with NStr s => s | NNum n => string_of_N n end.

Lemma show_comp_of_string c : show_comp (comp_of_string c) = c.
Proof.
  unfold comp_of_string. destruct c as [|b s]; [reflexivity|].
  destruct (digit_of_byte b); [|reflexivity].
  destruct (parse_number (String.String b s)) as [[] []]; try reflexivity.
  destruct (String.eqb (string_of_N n) (String.String b s)) eqn:e; [|reflexivity].
  cbn. now apply string_eqb_spec.
Qed.

Lemma show_name_of_string s : show_name (name_of_string s) = s.
Proof.
  unfold show_name, name_of_string. destruct s as [|b s]; [reflexivity|].
  rewrite map_map. change (fun c => match comp_of_string c with NStr s => s | NNum n => string_of_N n end)
    with (fun c => show_comp (comp_of_string c)).
  assert (hm : forall l, map (fun c => show_comp (comp_of_string c)) l = l)
    by (induction l as [|c l ih]; cbn; [reflexivity|]; now rewrite show_comp_of_string, ih).
  rewrite hm. apply concat_split_dots.
Qed.

Theorem name_of_string_inj s s' : name_of_string s = name_of_string s' -> s = s'.
Proof. intros e. now rewrite <- (show_name_of_string s), <- (show_name_of_string s'), e. Qed.

(** Binder names: [nNamed ""] is anonymous. *)
Definition erase_bname (n : name) : name :=
  match n with
  | nNamed s => if String.eqb s "" then nAnon else nNamed s
  | nAnon => nAnon
  end.

Lemma name_of_string_nil s : name_of_string s = [] -> s = String.EmptyString.
Proof.
  destruct s as [|b s]; [reflexivity|]. unfold name_of_string. intros e.
  apply map_eq_nil in e. exfalso. exact (split_dots_nonempty _ e).
Qed.

Lemma name_of_binder_inj na na' :
  name_of_binder na = name_of_binder na' -> erase_bname (binder_name na) = erase_bname (binder_name na').
Proof.
  unfold name_of_binder. destruct na as [[|s] r], na' as [[|s'] r']; cbn; intros e.
  - reflexivity.
  - symmetry in e. apply name_of_string_nil in e. now subst.
  - apply name_of_string_nil in e. now subst.
  - apply name_of_string_inj in e. now subst.
Qed.

(** ** Levels, sorts and instances *)

Definition is_base (l : xlev) : Prop := match l with LvZero | LvParam _ => True | _ => False end.

Lemma lean_of_expr_not_max be e a b : lean_of_expr be e <> Some (LvMax a b).
Proof.
  destruct e as [[| |i] [|k]]; cbn; try discriminate.
  - destruct (nth_error (unmasked be) i); discriminate.
  - destruct (nth_error (unmasked be) i); discriminate.
Qed.

Lemma lean_of_expr_not_zero be e : lean_of_expr be e <> Some LvZero.
Proof.
  destruct e as [[| |i] [|k]]; cbn; try discriminate.
  - destruct (nth_error (unmasked be) i); discriminate.
  - destruct (nth_error (unmasked be) i); discriminate.
Qed.

Fixpoint unsuccs (l : xlev) : nat * xlev :=
  match l with
  | LvSucc a => let '(k, b) := unsuccs a in (S k, b)
  | l => (0, l)
  end.

Lemma unsuccs_succs k b : is_base b -> unsuccs (succs k b) = (k, b).
Proof.
  intros hb. induction k as [|k ih]; cbn; [destruct b; cbn in hb; easy|]. now rewrite ih.
Qed.

Fixpoint index_of (n : lean_name) (l : list lean_name) : option nat :=
  match l with
  | [] => None
  | x :: l => if name_eqb n x then Some 0 else option_map S (index_of n l)
  end.

Lemma index_of_nth l i n : NoDup l -> nth_error l i = Some n -> index_of n l = Some i.
Proof.
  induction l as [|x l ih] in i |- *; intros hnd; [destruct i; discriminate|].
  inversion hnd as [|? ? hx hnd']; subst. destruct i as [|i]; cbn.
  - intros [= ->]. now rewrite (proj2 (name_eqb_eq n n) eq_refl).
  - intros hi. destruct (name_eqb n x) eqn:e.
    + apply name_eqb_eq in e. subst x. exfalso. apply hx. eapply nth_error_In. exact hi.
    + now rewrite (ih i hnd' hi).
Qed.

(** The inverse of [lean_of_expr]. *)
Definition expr_of_lean (be : back_env) (l : xlev) : option LevelExpr.t :=
  let '(k, b) := unsuccs l in
  match b with
  | LvZero => Some (Level.lzero, k)
  | LvParam n => option_map (fun i => (Level.lvar i, k)) (index_of n (unmasked be))
  | _ => None
  end.

Lemma expr_of_lean_spec be e l :
  NoDup (unmasked be) -> lean_of_expr be e = Some l -> expr_of_lean be l = Some e.
Proof.
  intros hnd. destruct e as [[| s |i] k]; cbn [lean_of_expr]; try (destruct k; discriminate); try discriminate.
  - destruct k as [|k]; [discriminate|]. intros [= <-]. unfold expr_of_lean.
    change (LvSucc (succs k LvZero)) with (succs (S k) LvZero). rewrite unsuccs_succs by exact I. reflexivity.
  - destruct (nth_error (unmasked be) i) as [n|] eqn:hi; [|discriminate]. intros [= <-].
    unfold expr_of_lean. rewrite unsuccs_succs by exact I. cbn. now rewrite (index_of_nth _ _ _ hnd hi).
Qed.

Lemma lean_of_expr_inj be e e' l :
  NoDup (unmasked be) -> lean_of_expr be e = Some l -> lean_of_expr be e' = Some l -> e = e'.
Proof.
  intros hnd h h'. apply (expr_of_lean_spec _ _ _ hnd) in h, h'. congruence.
Qed.

Lemma lean_of_exprs_inj be e es e' es' l :
  NoDup (unmasked be) -> lean_of_exprs be e es = Some l -> lean_of_exprs be e' es' = Some l -> e :: es = e' :: es'.
Proof.
  intros hnd. induction es as [|f es ih] in e, e', es', l |- *; destruct es' as [|f' es']; cbn.
  - intros h h'. now rewrite (lean_of_expr_inj be e e' l hnd h h').
  - intros h h'. destruct (lean_of_expr be e') as [a|]; [|discriminate].
    destruct (lean_of_exprs be f' es') as [b|]; [|discriminate]. injection h' as <-.
    exfalso. exact (lean_of_expr_not_max _ _ _ _ h).
  - intros h h'. destruct (lean_of_expr be e) as [a|]; [|discriminate].
    destruct (lean_of_exprs be f es) as [b|]; [|discriminate]. injection h as <-.
    exfalso. exact (lean_of_expr_not_max _ _ _ _ h').
  - destruct (lean_of_expr be e) as [a|] eqn:ha; [|discriminate].
    destruct (lean_of_exprs be f es) as [b|] eqn:hb; [|discriminate].
    destruct (lean_of_expr be e') as [a'|] eqn:ha'; [|discriminate].
    destruct (lean_of_exprs be f' es') as [b'|] eqn:hb'; [|discriminate].
    intros [= <-] [= -> ->]. rewrite (lean_of_expr_inj be e e' a hnd ha ha').
    now rewrite (ih _ _ _ _ hb hb').
Qed.

Lemma lean_of_exprs_not_zero be e es : lean_of_exprs be e es <> Some LvZero.
Proof.
  destruct es as [|f es]; cbn; [apply lean_of_expr_not_zero|].
  destruct (lean_of_expr be e); [|discriminate]. destruct (lean_of_exprs be f es); discriminate.
Qed.

Theorem lean_of_universe_inj be u u' l :
  NoDup (unmasked be) -> lean_of_universe be u = Some l -> lean_of_universe be u' = Some l -> u = u'.
Proof.
  intros hnd. unfold lean_of_universe.
  destruct (LevelExprSet.elements (Universe.t_set u)) as [|e es] eqn:he; [discriminate|].
  destruct (LevelExprSet.elements (Universe.t_set u')) as [|e' es'] eqn:he'; [discriminate|].
  intros h h'. pose proof (lean_of_exprs_inj be e es e' es' l hnd h h') as ee.
  injection ee as <- <-.
  apply Universe.equal_exprsets. intros x. rewrite !Universe.In_elements, he, he'. reflexivity.
Qed.

Lemma lean_of_universe_not_zero be u : lean_of_universe be u <> Some LvZero.
Proof.
  unfold lean_of_universe. destruct (LevelExprSet.elements (Universe.t_set u)); [discriminate|].
  apply lean_of_exprs_not_zero.
Qed.

Theorem lean_of_sort_inj be s s' l :
  NoDup (unmasked be) -> lean_of_sort be s = Some l -> lean_of_sort be s' = Some l -> s = s'.
Proof.
  intros hnd. destruct s as [| |u], s' as [| |u']; cbn; try discriminate; trivial.
  - intros [= <-] h. exfalso. exact (lean_of_universe_not_zero _ _ h).
  - intros h [= <-]. exfalso. exact (lean_of_universe_not_zero _ _ h).
  - intros h h'. f_equal. exact (lean_of_universe_inj be u u' l hnd h h').
Qed.

(** The masked positions are those of level zero, the instance is read
    from the others. *)
Lemma lean_of_instance_from_inj be m m' i n u u' ls :
  NoDup (unmasked be) ->
  lean_of_instance_from be m i n u = Some ls -> lean_of_instance_from be m' i n u' = Some ls ->
  u = u' /\ forall j, i <= j < i + n -> N.testbit m (N.of_nat j) = N.testbit m' (N.of_nat j).
Proof.
  intros hnd. induction n as [|n ih] in i, u, u', ls |- *; cbn.
  - destruct u, u'; try discriminate. intros _ _. split; [reflexivity|]. intros j hj. lia.
  - destruct (N.testbit m (N.of_nat i)) eqn:hb, (N.testbit m' (N.of_nat i)) eqn:hb'.
    + destruct (lean_of_instance_from be m (S i) n u) as [l1|] eqn:h1; [|discriminate].
      destruct (lean_of_instance_from be m' (S i) n u') as [l2|] eqn:h2; [|discriminate].
      intros [= <-] [= e]. subst l2. destruct (ih _ _ _ _ h1 h2) as [eu hj].
      split; [exact eu|]. intros j hj'. destruct (Nat.eq_dec j i) as [->|]; [congruence|]. apply hj. lia.
    + destruct (lean_of_instance_from be m (S i) n u) as [l1|]; [|discriminate].
      destruct u' as [|x u']; [discriminate|].
      destruct (lean_of_universe be x) as [l|] eqn:hl; [|discriminate].
      destruct (lean_of_instance_from be m' (S i) n u'); [|discriminate].
      intros e1 e2. rewrite <- e2 in e1. injection e1; intros; subst.
      exfalso. exact (lean_of_universe_not_zero _ _ hl).
    + destruct u as [|x u]; [discriminate|].
      destruct (lean_of_universe be x) as [l|] eqn:hl; [|discriminate].
      destruct (lean_of_instance_from be m (S i) n u); [|discriminate].
      destruct (lean_of_instance_from be m' (S i) n u'); [|discriminate].
      intros e1 e2. rewrite <- e2 in e1. injection e1; intros; subst.
      exfalso. exact (lean_of_universe_not_zero _ _ hl).
    + destruct u as [|x u]; [discriminate|]. destruct u' as [|x' u']; [discriminate|].
      destruct (lean_of_universe be x) as [l|] eqn:hl; [|discriminate].
      destruct (lean_of_instance_from be m (S i) n u) as [l1|] eqn:h1; [|discriminate].
      destruct (lean_of_universe be x') as [l'|] eqn:hl'; [|discriminate].
      destruct (lean_of_instance_from be m' (S i) n u') as [l2|] eqn:h2; [|discriminate].
      intros e1 e2. rewrite <- e2 in e1. injection e1 as el el1. subst l' l2.
      destruct (ih _ _ _ _ h1 h2) as [eu hj]. split.
      * f_equal; [exact (lean_of_universe_inj be x x' l hnd hl hl')|exact eu].
      * intros j hj'. destruct (Nat.eq_dec j i) as [->|]; [congruence|]. apply hj. lia.
Qed.

Lemma lean_of_instance_from_length be m i n u ls : lean_of_instance_from be m i n u = Some ls -> List.length ls = n.
Proof.
  induction n as [|n ih] in i, u, ls |- *; cbn.
  - destruct u; [now intros [= <-]|discriminate].
  - destruct (N.testbit m (N.of_nat i)).
    + destruct (lean_of_instance_from be m (S i) n u) eqn:h; [|discriminate]. intros [= <-]. cbn. f_equal. eauto.
    + destruct u as [|x u]; [discriminate|]. destruct (lean_of_universe be x); [|discriminate].
      destruct (lean_of_instance_from be m (S i) n u) eqn:h; [|discriminate]. intros [= <-]. cbn. f_equal. eauto.
Qed.

(** A mask without bits from [n] on is determined by its first [n] bits. *)
Lemma mask_eq m m' n :
  N.shiftr m (N.of_nat n) = 0%N -> N.shiftr m' (N.of_nat n) = 0%N ->
  (forall j, j < n -> N.testbit m (N.of_nat j) = N.testbit m' (N.of_nat j)) -> m = m'.
Proof.
  intros h h' hb. apply N.bits_inj. intros p.
  destruct (N.lt_ge_cases p (N.of_nat n)) as [hp|hp].
  - replace p with (N.of_nat (N.to_nat p)) by lia. apply hb. lia.
  - replace p with (p - N.of_nat n + N.of_nat n)%N by lia.
    rewrite <- !N.shiftr_spec' , h, h'. reflexivity.
Qed.

Theorem lean_of_instance_inj be m m' a a' u u' ls :
  NoDup (unmasked be) ->
  N.shiftr m (N.of_nat a) = 0%N -> N.shiftr m' (N.of_nat a') = 0%N ->
  lean_of_instance be m a u = Some ls -> lean_of_instance be m' a' u' = Some ls ->
  m = m' /\ u = u'.
Proof.
  intros hnd hm hm' h h'. unfold lean_of_instance in *.
  pose proof (lean_of_instance_from_length _ _ _ _ _ _ h) as la.
  pose proof (lean_of_instance_from_length _ _ _ _ _ _ h') as la'.
  assert (a' = a) as -> by congruence.
  destruct (lean_of_instance_from_inj be m m' 0 a u u' ls hnd h h') as [eu hb].
  split; [|exact eu]. apply (mask_eq m m' a hm hm'). intros j hj. apply hb. lia.
Qed.

(** ** The erasure *)

Definition canon_kn (k : kername) : kername :=
  match decode_kn k with
  | Some (n, m, r) => if r then kn_rec (canon_name n) m else kn (canon_name n) m
  | None => k
  end.

Definition canon_ind (i : inductive) : inductive :=
  {| inductive_mind := canon_kn (inductive_mind i); inductive_ind := inductive_ind i |}.

(** The inductive of a projection: in normal form, at mask 0. *)
Definition proj_kn (k : kername) : kername :=
  match decode_kn k with
  | Some (n, _, false) => kn (canon_name n) 0
  | _ => k
  end.

Definition erase_binder (na : aname) : aname :=
  {| binder_name := erase_bname (binder_name na); binder_relevance := Relevant |}.

(** The projection that [step_project]'s elimination computes, as
    [lean_of_term] reads it. *)
Definition case_projection (ci : case_info) (p : predicate term) (brs : list (branch term)) : option projection :=
  match ci, brs with
  | {| ci_ind := {| inductive_mind := k; inductive_ind := 0 |} |}, [{| bcontext := bctx; bbody := tRel r |}] =>
    match p.(pcontext) with
    | [_] =>
      if negb (is_quot_kn k) && Nat.ltb r (List.length bctx) then
        Some {| proj_ind := {| inductive_mind := proj_kn k; inductive_ind := 0 |}; proj_npars := 0;
                proj_arg := List.length bctx - 1 - r |}
      else None
    | _ => None
    end
  | _, _ => None
  end.

Fixpoint erase_term (t : term) : term :=
  match t with
  | tConst k u => tConst (canon_kn k) u
  | tInd i u => tInd (canon_ind i) u
  | tConstruct i j u => tConstruct (canon_ind i) j u
  | tApp f args => mkApps (erase_term f) (map erase_term args)
  | tProd na A B => tProd (erase_binder na) (erase_term A) (erase_term B)
  | tLambda na A b => tLambda (erase_binder na) (erase_term A) (erase_term b)
  | tLetIn na v A b => tLetIn (erase_binder na) (erase_term v) (erase_term A) (erase_term b)
  | tProj p c =>
    tProj {| proj_ind := {| inductive_mind := proj_kn (inductive_mind (proj_ind p));
                            inductive_ind := inductive_ind (proj_ind p) |};
             proj_npars := 0; proj_arg := proj_arg p |} (erase_term c)
  | tCase ci p c brs =>
    (* only the one-branch projection form reads ([lean_of_term]); any
       other elimination has no reading and is left as it is *)
    match case_projection ci p brs with
    | Some pr => tProj pr (erase_term c)
    | None => t
    end
  | t => t
  end.

(** ** References

    A reference reads as a name ([ref_name]) that the environment
    resolves, at the mask of its kernel name, to a declaration of the kind
    of the reference; its instance reads as the levels. *)

Definition ref_name (G : benv) (t : term) : option lean_name :=
  match t with
  | tConst k _ =>
    match lookup G k, decode_kn k with
    | Some (ConstantDecl _), Some (n, _, _) => Some (canon_name n)
    | _, _ => None
    end
  | tInd {| inductive_mind := k; inductive_ind := 0 |} _ =>
    match lookup G k with Some (InductiveDecl _) => decl_name_of k | _ => None end
  | tConstruct {| inductive_mind := k; inductive_ind := 0 |} j _ => ctor_name G k j
  | _ => None
  end.

Definition ref_kn (t : term) : option kername :=
  match t with
  | tConst k _ | tInd {| inductive_mind := k |} _ | tConstruct {| inductive_mind := k |} _ _ => Some k
  | _ => None
  end.

Definition ref_mask (t : term) : option N :=
  k <- ref_kn t ;; match decode_kn k with Some (_, m, _) => Some m | None => None end.

(** The reference without its instance. *)
Definition ref_head (t : term) : term :=
  match t with
  | tConst k _ => tConst k []
  | tInd i _ => tInd i []
  | tConstruct i j _ => tConstruct i j []
  | t => t
  end.

(** The environments [G] and [G'] resolve names alike: two references
    that read as the same name at the same mask are the same up to
    [canon_kn]. *)
Definition heads_agree (G G' : benv) : Prop :=
  forall t t' n m,
    ref_name G t = Some n -> ref_name G' t' = Some n -> ref_mask t = Some m -> ref_mask t' = Some m ->
    erase_term (ref_head t) = erase_term (ref_head t').

Definition ref_instance (t : term) : Instance.t :=
  match t with
  | tConst _ u | tInd _ u | tConstruct _ _ u => u
  | _ => []
  end.

Lemma erase_ref t : ref_kn t <> None -> erase_term t = match erase_term (ref_head t) with
  | tConst k _ => tConst k (ref_instance t)
  | tInd i _ => tInd i (ref_instance t)
  | tConstruct i j _ => tConstruct i j (ref_instance t)
  | t => t
  end.
Proof. intros h. destruct t; cbn [ref_kn] in h; try (now contradiction h); reflexivity. Qed.

(** What a reference reads as: its name, and the levels of its instance
    at its mask. *)
Lemma lean_of_term_ref G be t x :
  ref_kn t <> None -> lean_of_term G be None t = Some x ->
  exists n m a us, ref_name G t = Some n /\ ref_mask t = Some m /\ x = XConst n us /\
    N.shiftr m (N.of_nat a) = 0%N /\ lean_of_instance be m a (ref_instance t) = Some us.
Proof.
  intros hk. destruct t; cbn [ref_kn] in hk; try (now contradiction hk).
  - unfold ref_mask. cbn [ref_kn ref_name ref_instance lean_of_term]. unfold reference_of, univ_arity.
    destruct (decode_kn c) as [[[n m] r]|] eqn:hd; [|discriminate].
    destruct (lookup G c) as [[cb|mb]|]; cbn [is_ind_decl Bool.eqb]; [|discriminate..].
    match goal with |- context [N.eqb (N.shiftr m (N.of_nat ?a0)) 0] => set (a := a0) end.
    destruct (N.shiftr m (N.of_nat a) =? 0)%N eqn:hs; [|discriminate].
    destruct (lean_of_instance be m a u) as [us|] eqn:hu; [|discriminate].
    intros [= <-]. exists (canon_name n), m, a, us. repeat split; auto. now apply N.eqb_eq.
  - destruct ind as [k [|i]]; cbn [ref_kn ref_name ref_instance lean_of_term inductive_mind inductive_ind];
      [|discriminate]. unfold ref_mask, reference_of, univ_arity. cbn [ref_kn].
    destruct (decl_name_of k) as [n|] eqn:hn; [|discriminate].
    destruct (decode_kn k) as [[[n' m] r]|] eqn:hd; [|discriminate].
    destruct (lookup G k) as [[cb|mb]|]; cbn [is_ind_decl Bool.eqb]; [discriminate| |discriminate].
    match goal with |- context [N.eqb (N.shiftr m (N.of_nat ?a0)) 0] => set (a := a0) end.
    destruct (N.shiftr m (N.of_nat a) =? 0)%N eqn:hs; [|discriminate].
    destruct (lean_of_instance be m a u) as [us|] eqn:hu; [|discriminate].
    intros [= <-]. exists n, m, a, us. repeat split; auto. now apply N.eqb_eq.
  - destruct ind as [k [|i]]; cbn [ref_kn ref_name ref_instance lean_of_term inductive_mind inductive_ind];
      [|discriminate]. unfold ref_mask, reference_of. cbn [ref_kn].
    destruct (ctor_name G k idx) as [n|] eqn:hn; [|discriminate].
    destruct (decode_kn k) as [[[n' m] r]|] eqn:hd; [|discriminate].
    destruct (univ_arity G true k m) as [a|]; [|discriminate].
    destruct (N.shiftr m (N.of_nat a) =? 0)%N eqn:hs; [|discriminate].
    destruct (lean_of_instance be m a u) as [us|] eqn:hu; [|discriminate].
    intros [= <-]. exists n, m, a, us. repeat split; auto. now apply N.eqb_eq.
Qed.

(** ** Terms *)

(** The head and the arguments of a spine. *)
Fixpoint flat (t : term) : term * list term :=
  match t with
  | tApp f args => let '(h, l) := flat f in (h, l ++ args)
  | t => (t, [])
  end.

Definition not_app (t : term) : bool := match t with tApp _ _ => false | _ => true end.

Lemma flat_head t : not_app (fst (flat t)) = true.
Proof. induction t; cbn; try reflexivity. now destruct (flat t). Qed.

Lemma erase_flat t : erase_term t = mkApps (erase_term (fst (flat t))) (map erase_term (snd (flat t))).
Proof.
  induction t; cbn [flat fst snd]; try reflexivity.
  destruct (flat t) as [h l]. cbn [fst snd erase_term] in *.
  rewrite IHt, TemplateContract.mkApps_app, map_app. reflexivity.
Qed.

Lemma omap_app {A B} (f : A -> option B) l l' ys ys' :
  omap f l = Some ys -> omap f l' = Some ys' -> omap f (l ++ l') = Some (ys ++ ys').
Proof.
  induction l as [|a l ih] in ys |- *; cbn; [now intros [= <-]|].
  destruct (f a) as [y|]; [|discriminate]. destruct (omap f l) as [zs|] eqn:hz; [|discriminate].
  intros [= <-] h'. now rewrite (ih zs eq_refl h').
Qed.

Definition xnot_app (x : xexpr) : bool := match x with XApp _ _ => false | _ => true end.

Local Ltac destruct_matches h :=
  repeat match type of h with
  | context [match ?m with _ => _ end] => destruct m; try discriminate h
  end.

(** What a term reads as: the reading of the head of its spine applied
    to the readings of its arguments. *)
Lemma read_flat G be t x :
  lean_of_term G be None t = Some x ->
  exists xh xs, lean_of_term G be None (fst (flat t)) = Some xh /\
    omap (lean_of_term G be None) (snd (flat t)) = Some xs /\ x = fold_left XApp xs xh.
Proof.
  induction t in x |- *; cbn [flat fst snd]; try (intros h; exists x, []; split; [exact h|now split]).
  cbn [lean_of_term]. destruct (lean_of_term G be None t) as [f'|] eqn:hf; [|discriminate].
  destruct (omap (lean_of_term G be None) args) as [args'|] eqn:ha; [|discriminate]. intros [= <-].
  destruct (IHt f' eq_refl) as (xh & xs & h1 & h2 & ->).
  destruct (flat t) as [h l]. cbn [fst snd] in *. exists xh, (xs ++ args'). split; [exact h1|split].
  - now apply omap_app.
  - now rewrite fold_left_app.
Qed.

Lemma deapp_x_fold xs xh acc : xnot_app xh = true -> deapp_x (fold_left XApp xs xh) acc = (xh, xs ++ acc).
Proof.
  intros hx. revert acc. induction xs as [|a xs ih] using rev_ind; intros acc.
  - destruct xh; try discriminate; reflexivity.
  - rewrite fold_left_app. cbn [fold_left deapp_x]. rewrite ih, <- app_assoc. reflexivity.
Qed.

Fixpoint xsize (x : xexpr) : nat :=
  match x with
  | XApp f a | XLam _ f a | XPi _ f a => S (xsize f + xsize a)
  | XLet _ a v b => S (xsize a + xsize v + xsize b)
  | XProj _ _ s => S (xsize s)
  | _ => 1
  end.

Lemma xsize_fold_head xs xh : xsize xh <= xsize (fold_left XApp xs xh).
Proof.
  induction xs as [|a xs ih] using rev_ind; [cbn; lia|]. rewrite fold_left_app. cbn. lia.
Qed.

Lemma xsize_fold_arg xs xh a : In a xs -> xsize a < xsize (fold_left XApp xs xh).
Proof.
  induction xs as [|b xs ih] using rev_ind; [intros []|]. rewrite fold_left_app, in_app_iff. cbn.
  intros [h|[<-|[]]]; [specialize (ih h); lia|lia].
Qed.

Lemma omap_Forall2 {A B} (f : A -> option B) l ys : omap f l = Some ys -> Forall2 (fun a y => f a = Some y) l ys.
Proof.
  induction l as [|a l ih] in ys |- *; cbn; [intros [= <-]; constructor|].
  destruct (f a) eqn:e; [|discriminate]. destruct (omap f l) eqn:e'; [|discriminate]. intros [= <-].
  constructor; [exact e|now apply ih].
Qed.

(** A projection, in either form, reads as [XProj n j c] with [n] the
    inductive's name in normal form: its erasure is the projection [j] of
    [kn n 0]. *)
Lemma read_proj G be t n j c :
  not_app t = true -> lean_of_term G be None t = Some (XProj n j c) ->
  exists c0 arg, erase_term t =
    tProj {| proj_ind := {| inductive_mind := kn n 0; inductive_ind := 0 |}; proj_npars := 0; proj_arg := arg |}
      (erase_term c0) /\ N.of_nat arg = j /\ lean_of_term G be None c0 = Some c.
Proof.
  intros hna h. destruct t; try discriminate hna;
    try (exfalso; cbn [lean_of_term] in h; unfold option_map in h; destruct_matches h; discriminate h).
  - (* tCase *)
    cbn [lean_of_term] in h.
    destruct ci as [[k ii] npar rel]. destruct ii as [|ii]; [|discriminate h].
    destruct branches as [|[bctx body] brs]; [discriminate h|].
    destruct body; try discriminate h. destruct brs; [|discriminate h].
    destruct (pcontext type_info) as [|na [|]] eqn:hp; try discriminate h.
    destruct (negb (is_quot_kn k) && Nat.ltb n0 (List.length bctx)) eqn:hc; [|discriminate h].
    destruct (decl_name_of k) as [n'|] eqn:hn; [|discriminate h].
    destruct (lean_of_term G be None t) as [c'|] eqn:hcd; [|discriminate h].
    injection h as <- <- <-. exists t, (List.length bctx - 1 - n0). split; [|split; [reflexivity|exact hcd]].
    cbn [erase_term case_projection]. rewrite hp, hc. unfold proj_kn. unfold decl_name_of in hn.
    destruct (decode_kn k) as [[[n0' m] []]|]; try discriminate. now injection hn as <-.
  - (* tProj *)
    cbn [lean_of_term] in h.
    destruct proj as [[k ii] npars arg]. destruct ii as [|ii]; [|discriminate h].
    destruct (is_quot_kn k); [discriminate h|].
    destruct (decl_name_of k) as [n'|] eqn:hn; [|discriminate h].
    destruct (lean_of_term G be None t) as [c'|] eqn:hcd; [|discriminate h].
    injection h as <- <- <-. exists t, arg. split; [|split; [reflexivity|exact hcd]].
    cbn [erase_term]. unfold proj_kn. unfold decl_name_of in hn. cbn [inductive_mind inductive_ind proj_ind proj_arg].
    destruct (decode_kn k) as [[[n0' m] []]|]; try discriminate. now injection hn as <-.
Qed.

(** *** Inversion: the constructor of a head is that of its reading *)

Local Ltac destruct_matches_eqn h :=
  repeat match type of h with
  | context [match ?m with _ => _ end] => let e := fresh "e" in destruct m eqn:e; try discriminate h
  end.

Lemma read_bvar G be t i :
  not_app t = true -> lean_of_term G be None t = Some (XBVar i) -> exists i0, t = tRel i0 /\ N.of_nat i0 = i.
Proof.
  intros hna h. destruct t; try discriminate hna; cbn [lean_of_term] in h; unfold option_map in h;
    destruct_matches_eqn h; try discriminate h.
  injection h as <-. now exists n.
Qed.

Lemma read_sort G be t l :
  not_app t = true -> lean_of_term G be None t = Some (XSort l) -> exists s, t = tSort s /\ lean_of_sort be s = Some l.
Proof.
  intros hna h. destruct t; try discriminate hna; cbn [lean_of_term] in h; unfold option_map in h;
    destruct_matches_eqn h; try discriminate h.
  injection h as <-. now exists s.
Qed.

Lemma read_const G be t n us :
  not_app t = true -> lean_of_term G be None t = Some (XConst n us) -> ref_kn t <> None.
Proof.
  intros hna h. destruct t; try discriminate hna; try (cbn; discriminate);
    cbn [lean_of_term] in h; unfold option_map in h; destruct_matches_eqn h; try discriminate h;
    cbn; discriminate.
Qed.

Lemma read_pi G be t n A B :
  not_app t = true -> lean_of_term G be None t = Some (XPi n A B) ->
  exists na A0 B0, t = tProd na A0 B0 /\ name_of_binder na = n /\
    lean_of_term G be None A0 = Some A /\ lean_of_term G be None B0 = Some B.
Proof.
  intros hna h. destruct t; try discriminate hna; cbn [lean_of_term] in h; unfold option_map in h;
    destruct_matches_eqn h; try discriminate h.
  injection h as <- <- <-. eexists _, _, _. split; [reflexivity|]. split; [reflexivity|]. split; eassumption.
Qed.

Lemma read_lam G be t n A B :
  not_app t = true -> lean_of_term G be None t = Some (XLam n A B) ->
  exists na A0 B0, t = tLambda na A0 B0 /\ name_of_binder na = n /\
    lean_of_term G be None A0 = Some A /\ lean_of_term G be None B0 = Some B.
Proof.
  intros hna h. destruct t; try discriminate hna; cbn [lean_of_term] in h; unfold option_map in h;
    destruct_matches_eqn h; try discriminate h.
  injection h as <- <- <-. eexists _, _, _. split; [reflexivity|]. split; [reflexivity|]. split; eassumption.
Qed.

Lemma read_let G be t n A v B :
  not_app t = true -> lean_of_term G be None t = Some (XLet n A v B) ->
  exists na v0 A0 B0, t = tLetIn na v0 A0 B0 /\ name_of_binder na = n /\
    lean_of_term G be None A0 = Some A /\ lean_of_term G be None v0 = Some v /\ lean_of_term G be None B0 = Some B.
Proof.
  intros hna h. destruct t; try discriminate hna; cbn [lean_of_term] in h; unfold option_map in h;
    destruct_matches_eqn h; try discriminate h.
  injection h as <- <- <- <-. eexists _, _, _, _. split; [reflexivity|]. split; [reflexivity|].
  split; [eassumption|]. split; eassumption.
Qed.

Lemma read_not_lit G be t x :
  not_app t = true -> lean_of_term G be None t = Some x -> match x with XNat _ | XStr _ | XApp _ _ => False | _ => True end.
Proof.
  intros hna h. destruct x; trivial; destruct t; try discriminate hna; cbn [lean_of_term] in h; unfold option_map in h;
    destruct_matches_eqn h; discriminate h.
Qed.

Section Inj.
  Context (G G' : benv) (be : back_env) (hnd : NoDup (unmasked be)) (hagree : heads_agree G G').

  Definition inj_below (n : nat) : Prop :=
    forall y, xsize y < n -> forall t t', lean_of_term G be None t = Some y ->
      lean_of_term G' be None t' = Some y -> erase_term t = erase_term t'.

  Lemma heads_inj h h' x :
    not_app h = true -> not_app h' = true -> inj_below (xsize x) ->
    lean_of_term G be None h = Some x -> lean_of_term G' be None h' = Some x -> erase_term h = erase_term h'.
  Proof.
    intros hna hna' ih hx hx'.
    pose proof (read_not_lit _ _ _ _ hna hx) as hlit.
    destruct x as [i|l|n us|f a|n A B|n A B|n A v B|n j c|s|s]; try contradiction.
    - destruct (read_bvar _ _ _ _ hna hx) as (i0 & -> & e0).
      destruct (read_bvar _ _ _ _ hna' hx') as (i1 & -> & e1).
      cbn. f_equal. lia.
    - destruct (read_sort _ _ _ _ hna hx) as (s0 & -> & e0).
      destruct (read_sort _ _ _ _ hna' hx') as (s1 & -> & e1).
      cbn. f_equal. exact (lean_of_sort_inj be s0 s1 l hnd e0 e1).
    - pose proof (read_const _ _ _ _ _ hna hx) as hk. pose proof (read_const _ _ _ _ _ hna' hx') as hk'.
      destruct (lean_of_term_ref _ _ _ _ hk hx) as (n0 & m & a & us0 & hn & hm & ex & hs & hu).
      destruct (lean_of_term_ref _ _ _ _ hk' hx') as (n1 & m' & a' & us1 & hn' & hm' & ex' & hs' & hu').
      injection ex as -> ->. injection ex' as -> ->.
      destruct (lean_of_instance_inj be m m' a a' _ _ _ hnd hs hs' hu hu') as [<- eu].
      pose proof (hagree h h' n1 m hn hn' hm hm') as eh.
      rewrite (erase_ref h hk), (erase_ref h' hk'), eh, eu. reflexivity.
    - destruct (read_lam _ _ _ _ _ _ hna hx) as (na & A0 & B0 & -> & en & hA & hB).
      destruct (read_lam _ _ _ _ _ _ hna' hx') as (na' & A1 & B1 & -> & en' & hA' & hB').
      cbn [erase_term]. unfold erase_binder.
      rewrite (name_of_binder_inj na na') by congruence.
      rewrite (ih A ltac:(cbn; lia) A0 A1 hA hA'), (ih B ltac:(cbn; lia) B0 B1 hB hB'). reflexivity.
    - destruct (read_pi _ _ _ _ _ _ hna hx) as (na & A0 & B0 & -> & en & hA & hB).
      destruct (read_pi _ _ _ _ _ _ hna' hx') as (na' & A1 & B1 & -> & en' & hA' & hB').
      cbn [erase_term]. unfold erase_binder.
      rewrite (name_of_binder_inj na na') by congruence.
      rewrite (ih A ltac:(cbn; lia) A0 A1 hA hA'), (ih B ltac:(cbn; lia) B0 B1 hB hB'). reflexivity.
    - destruct (read_let _ _ _ _ _ _ _ hna hx) as (na & v0 & A0 & B0 & -> & en & hA & hv & hB).
      destruct (read_let _ _ _ _ _ _ _ hna' hx') as (na' & v1 & A1 & B1 & -> & en' & hA' & hv' & hB').
      cbn [erase_term]. unfold erase_binder.
      rewrite (name_of_binder_inj na na') by congruence.
      rewrite (ih A ltac:(cbn; lia) A0 A1 hA hA'), (ih v ltac:(cbn; lia) v0 v1 hv hv'),
        (ih B ltac:(cbn; lia) B0 B1 hB hB'). reflexivity.
    - destruct (read_proj _ _ _ _ _ _ hna hx) as (c0 & arg & -> & ea & hc).
      destruct (read_proj _ _ _ _ _ _ hna' hx') as (c1 & arg' & -> & ea' & hc').
      rewrite (ih c ltac:(cbn; lia) c0 c1 hc hc'). do 3 f_equal. lia.
  Qed.

  Lemma args_inj l l' xs n :
    (forall a, In a xs -> xsize a < n) -> inj_below n ->
    omap (lean_of_term G be None) l = Some xs -> omap (lean_of_term G' be None) l' = Some xs ->
    map erase_term l = map erase_term l'.
  Proof.
    intros hs ih h h'. apply omap_Forall2 in h, h'.
    revert hs. induction h as [|a y l ys ha hl iha] in l', h' |- *; intros hs;
      inversion h' as [|a' y' l'' ys' ha' hl']; subst; [reflexivity|].
    cbn [map]. f_equal.
    - exact (ih y (hs y (or_introl eq_refl)) a a' ha ha').
    - apply iha; [exact hl'|]. intros b hb. apply hs. now right.
  Qed.

  (** Two terms read as the same Lean expression are equal up to the
      erasure. *)
  Theorem lean_of_term_inj t t' x :
    lean_of_term G be None t = Some x -> lean_of_term G' be None t' = Some x -> erase_term t = erase_term t'.
  Proof.
    assert (H : forall n, inj_below n).
    { induction n as [|n ih]; intros y hy t0 t0' r r'; [lia|].
      destruct (read_flat _ _ _ _ r) as (xh & xs & rh & ra & ->).
      destruct (read_flat _ _ _ _ r') as (xh' & xs' & rh' & ra' & e).
      pose proof (read_not_lit _ _ _ _ (flat_head t0) rh) as nh.
      pose proof (read_not_lit _ _ _ _ (flat_head t0') rh') as nh'.
      assert (hx : xnot_app xh = true) by (destruct xh; easy).
      assert (hx' : xnot_app xh' = true) by (destruct xh'; easy).
      pose proof (deapp_x_fold xs xh [] hx) as d. pose proof (deapp_x_fold xs' xh' [] hx') as d'.
      rewrite <- e, d in d'. rewrite !app_nil_r in d'. injection d' as <- <-.
      rewrite (erase_flat t0), (erase_flat t0'). f_equal.
      - eapply heads_inj; [apply flat_head|apply flat_head| |exact rh|exact rh'].
        intros z hz. apply ih. pose proof (xsize_fold_head xs xh). lia.
      - eapply args_inj; [|exact ih|exact ra|exact ra'].
        intros a ha. pose proof (xsize_fold_arg xs xh a ha). lia. }
    intros h h'. exact (H (S (xsize x)) x ltac:(lia) t t' h h').
  Qed.
End Inj.

(** ** Declarations *)

Lemma bname_eqb_eq a b : bname_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; [reflexivity|]. intros e. f_equal. now apply string_eqb_spec. Qed.

Lemma forallb2_bname_map names l :
  forallb2 (fun na n => bname_eqb na (nNamed (show_name n))) names l = true ->
  names = map (fun n => nNamed (show_name n)) l.
Proof.
  induction names as [|na names ih] in l |- *; destruct l as [|n l]; cbn; try discriminate; [reflexivity|].
  intros h. apply andb_prop in h as [h1 h2]. f_equal; [now apply bname_eqb_eq|now apply ih].
Qed.

(** The universe context of a declaration read at [be] is determined by
    [be], up to the equality of constraint sets. *)
Lemma univs_ok_equiv p be u u' : univs_ok_at p be u = true -> univs_ok_at p be u' = true -> univdecl_equiv u u'.
Proof.
  destruct u as [|[names cs]], u' as [|[names' cs']]; unfold univs_ok_at; try discriminate.
  intros h h'.
  apply andb_prop in h as [h hc]. apply andb_prop in h as [h hn]. apply andb_prop in h as [_ hl].
  apply andb_prop in h' as [h' hc']. apply andb_prop in h' as [h' hn']. apply andb_prop in h' as [_ hl'].
  apply forallb2_bname_map in hn, hn'. subst names names'. split; [reflexivity|].
  apply UnivConstraintSet.equal_spec in hc, hc'. rewrite !length_map in *.
  intros x. rewrite hc, hc'. reflexivity.
Qed.

Definition erase_const (c : constant_body) : constant_body :=
  {| cst_type := erase_term (cst_type c); cst_body := option_map erase_term (cst_body c);
     cst_universes := cst_universes c; cst_relevance := Relevant; cst_quot := None |}.

Lemma decode_canon_kn k n m r : decode_kn k = Some (n, m, r) -> canon_kn k = if r then kn_rec (canon_name n) m else kn (canon_name n) m.
Proof. unfold canon_kn. now intros ->. Qed.

(** Two constants read as the same Lean constant at [be] have the same
    name in normal form, and are equal up to the erasure. *)
Theorem back_const_inj G G' be k k' c c' x :
  NoDup (unmasked be) -> heads_agree G G' ->
  back_const G be k c = Some x -> back_const G' be k' c' = Some x ->
  canon_kn k = canon_kn k' /\ constant_equiv (erase_const c) (erase_const c').
Proof.
  intros hnd hag. unfold back_const.
  destruct (decode_kn k) as [[[n m] []]|] eqn:hk; try discriminate.
  destruct (decode_kn k') as [[[n' m'] []]|] eqn:hk'; try discriminate.
  destruct (negb (m =? be_mask be)%N || negb (univs_ok be (cst_universes c))) eqn:hc; [discriminate|].
  destruct (negb (m' =? be_mask be)%N || negb (univs_ok be (cst_universes c'))) eqn:hc'; [discriminate|].
  apply orb_false_iff in hc as [hm hu]. apply orb_false_iff in hc' as [hm' hu'].
  apply negb_false_iff in hm, hu, hm', hu'. apply N.eqb_eq in hm, hm'. subst m m'.
  destruct (lean_of_term G be None (cst_type c)) as [ty|] eqn:ht; [|discriminate].
  destruct (lean_of_term G' be None (cst_type c')) as [ty'|] eqn:ht'; [|discriminate].
  match goal with |- (match ?o with _ => _ end) = _ -> (match ?o' with _ => _ end) = _ -> _ =>
    destruct o as [bo|] eqn:hbo; [|discriminate]; destruct o' as [bo'|] eqn:hbo'; [|discriminate] end.
  intros [= <-] e. injection e as en et eb. subst ty' bo'.
  rewrite (decode_canon_kn _ _ _ _ hk), (decode_canon_kn _ _ _ _ hk'), en. split; [reflexivity|].
  unfold erase_const, constant_equiv; cbn [cst_type cst_body cst_universes cst_relevance cst_quot].
  split; [exact (lean_of_term_inj G G' be hnd hag _ _ _ ht ht')|].
  split; [|split; [exact (univs_ok_equiv _ _ _ _ hu hu')|split; reflexivity]].
  destruct (cst_body c) as [b|], (cst_body c') as [b'|]; cbn [option_map].
  - destruct (lean_of_term G be None b) as [bx|] eqn:hbx; [|discriminate].
    destruct (lean_of_term G' be None b') as [bx'|] eqn:hbx'; [|discriminate].
    injection hbo as <-. injection hbo' as ->. f_equal. exact (lean_of_term_inj G G' be hnd hag _ _ _ hbx hbx').
  - destruct (lean_of_term G be None b); [|discriminate]. injection hbo as <-. discriminate.
  - destruct (lean_of_term G' be None b'); [|discriminate]. injection hbo' as <-. discriminate.
  - reflexivity.
Qed.

(** [same_term] is equality: the printer is injective on the terms it
    prints. *)
Lemma same_term_eq a b : same_term a b = true -> a = b.
Proof.
  unfold same_term.
  destruct (print_term_file_checked a) as [s|] eqn:ha; [|discriminate].
  destruct (print_term_file_checked b) as [s'|] eqn:hb; [|discriminate].
  intros e. apply string_eqb_spec in e. subst s'.
  apply parse_print_term_file_checked in ha, hb. congruence.
Qed.

(** Terms compared with fixed ones ([same_upto_relevance]) are known in
    normal form up to relevance. *)
Definition upto_relevance (t : term) : term := erase_relevance (norm_term t).

Lemma same_upto_relevance_eq a b : same_upto_relevance a b = true -> upto_relevance a = upto_relevance b.
Proof. apply same_term_eq. Qed.

(** A quotient certificate: its type is read, its body is the canonical
    reference (compared up to relevance). *)
Definition erase_cert (c : constant_body) : constant_body :=
  {| cst_type := erase_term (cst_type c); cst_body := option_map upto_relevance (cst_body c);
     cst_universes := cst_universes c; cst_relevance := Relevant; cst_quot := None |}.

Lemma is_quot_cert_spec k : is_quot_cert k = true -> fst k = MPfile ["LeanDirectQuotSignatures"].
Proof.
  unfold is_quot_cert. destruct k as [[[|m []]| |] l]; cbn; try discriminate.
  intros e. apply string_eqb_spec in e. now subst.
Qed.

Lemma decode_cert_spec k n m : decode_cert k = Some (n, m) -> snd k = snd (kn n m).
Proof.
  unfold decode_cert. destruct (decode_kn (MPfile ["LeanDirect"], snd k)) as [[[n' m'] []]|] eqn:h; try discriminate.
  intros [= <- <-]. apply decode_kn_spec in h. cbn in h. now rewrite <- h.
Qed.

Lemma quot_kind_of_inj n n' q : quot_kind_of n = Some q -> quot_kind_of n' = Some q -> n = n'.
Proof.
  unfold quot_kind_of.
  destruct (name_eqb n quot_name) eqn:h1; [apply name_eqb_eq in h1|];
  destruct (name_eqb n quot_mk_name) eqn:h2; try apply name_eqb_eq in h2;
  destruct (name_eqb n quot_lift_name) eqn:h3; try apply name_eqb_eq in h3;
  destruct (name_eqb n quot_ind_name) eqn:h4; try apply name_eqb_eq in h4;
  destruct (name_eqb n' quot_name) eqn:h1'; try apply name_eqb_eq in h1';
  destruct (name_eqb n' quot_mk_name) eqn:h2'; try apply name_eqb_eq in h2';
  destruct (name_eqb n' quot_lift_name) eqn:h3'; try apply name_eqb_eq in h3';
  destruct (name_eqb n' quot_ind_name) eqn:h4'; try apply name_eqb_eq in h4';
  intros e e'; subst; congruence.
Qed.

(** Two quotient certificates read as the same quotient primitive are the
    certificate of the same primitive (its name is one of four), and are
    equal up to the erasure. *)
Theorem back_quot_cert_inj G G' be k k' c c' x :
  NoDup (unmasked be) -> heads_agree G G' ->
  back_quot_cert G be k c = Some x -> back_quot_cert G' be k' c' = Some x ->
  k = k' /\ constant_equiv (erase_cert c) (erase_cert c').
Proof.
  intros hnd hag. unfold back_quot_cert.
  destruct (is_quot_cert k) eqn:hq; [|discriminate]. destruct (is_quot_cert k') eqn:hq'; [|discriminate].
  cbn [negb].
  destruct (decode_cert k) as [[n m]|] eqn:hd; [|discriminate].
  destruct (decode_cert k') as [[n' m']|] eqn:hd'; [|discriminate].
  destruct (quot_kind_of n) as [q|] eqn:hk; [|discriminate].
  destruct (quot_kind_of n') as [q'|] eqn:hk'; [|discriminate].
  destruct (cst_body c) as [b|] eqn:hb; [|discriminate].
  destruct (cst_body c') as [b'|] eqn:hb'; [|discriminate].
  match goal with |- (if ?a then _ else _) = _ -> (if ?a' then _ else _) = _ -> _ =>
    destruct a eqn:ha; [|discriminate]; destruct a' eqn:ha'; [|discriminate] end.
  destruct (lean_of_term G be None (cst_type c)) as [ty|] eqn:ht; [|discriminate].
  destruct (lean_of_term G' be None (cst_type c')) as [ty'|] eqn:ht'; [|discriminate].
  intros [= <-] e. injection e as eq en et. subst q' ty'.
  pose proof (quot_kind_of_inj _ _ _ hk hk') as <-.
  apply andb_prop in ha as [ha hs]. apply andb_prop in ha as [ha hu]. apply andb_prop in ha as [hm _].
  apply andb_prop in ha' as [ha' hs']. apply andb_prop in ha' as [ha' hu']. apply andb_prop in ha' as [hm' _].
  apply N.eqb_eq in hm, hm'. subst m m'.
  split.
  - destruct k as [mp l], k' as [mp' l']. apply is_quot_cert_spec in hq, hq'.
    apply decode_cert_spec in hd, hd'. cbn in *. congruence.
  - unfold erase_cert, constant_equiv. cbn [cst_type cst_body cst_universes cst_relevance cst_quot].
    rewrite hb, hb'. split; [exact (lean_of_term_inj G G' be hnd hag _ _ _ ht ht')|].
    split; [cbn; f_equal; apply same_upto_relevance_eq in hs, hs'; congruence|].
    split; [exact (univs_ok_equiv _ _ _ _ hu hu')|split; reflexivity].
Qed.

(** *** Inductive blocks

    Inside a constructor type, [lean_of_term] reads the block's variable
    as the inductive at its own instance ([block_ctx]): that is the reading
    of the type in which the variable is the inductive ([read_blk]), so a
    literal reference to the block at its own instance and the variable
    are identified. *)

Fixpoint tsize (t : term) : nat :=
  match t with
  | tApp f args => S (tsize f + fold_right (fun a n => tsize a + n) 0 args)
  | tProd _ a b | tLambda _ a b => S (tsize a + tsize b)
  | tLetIn _ a b c => S (tsize a + tsize b + tsize c)
  | tProj _ c => S (tsize c)
  | tCase _ _ c _ => S (tsize c)
  | _ => 1
  end.

Lemma tsize_arg f args a : In a args -> tsize a < tsize (tApp f args).
Proof.
  cbn. induction args as [|b args ih]; [intros []|]. intros [<-|h]; cbn; [lia|]. specialize (ih h). lia.
Qed.

Lemma omap_app_eq {A B} (f : A -> option B) l l' :
  omap f (l ++ l') = (ys <- omap f l ;; ys' <- omap f l' ;; Some (ys ++ ys')).
Proof.
  induction l as [|a l ih]; cbn.
  - destruct (omap f l'); reflexivity.
  - destruct (f a); [|reflexivity]. rewrite ih.
    destruct (omap f l); [|reflexivity]. destruct (omap f l'); reflexivity.
Qed.

Lemma read_mkApps G be f args :
  lean_of_term G be None (mkApps f args) =
  (f' <- lean_of_term G be None f ;; args' <- omap (lean_of_term G be None) args ;; Some (fold_left XApp args' f')).
Proof.
  destruct args as [|a args].
  - cbn. destruct (lean_of_term G be None f); reflexivity.
  - destruct f; try reflexivity. cbn [mkApps lean_of_term]. rewrite omap_app_eq.
    destruct (lean_of_term G be None f); [|reflexivity].
    destruct (omap (lean_of_term G be None) args0); [|reflexivity]. cbn.
    destruct (lean_of_term G be None a); [|reflexivity].
    destruct (omap (lean_of_term G be None) args); [|reflexivity]. cbn. now rewrite fold_left_app.
Qed.

Section Block.
  Context (G : benv) (be : back_env) (k : kername).
  Context (href : reference_of G be true k (own_instance be) = Some (be_mask be, own_levels be)).

  Definition blk_at (d : nat) : block_ctx := {| bc_kn := k; bc_depth := d; bc_us := own_levels be |}.

  Definition self : term := tInd {| inductive_mind := k; inductive_ind := 0 |} (own_instance be).

  Lemma read_blk_n n : forall t d x, tsize t < n ->
    lean_of_term G be (Some (blk_at d)) t = Some x -> lean_of_term G be None (subst [self] d t) = Some x.
  Proof.
    induction n as [|n ih]; intros t d x hs; [lia|].
    destruct t; cbn [lean_of_term subst]; change (under None) with (@None block_ctx);
      try discriminate; try (intros h; exact h).
    - (* tRel *)
      unfold blk_at; cbn [bc_depth bc_kn bc_us].
      destruct (Nat.ltb n0 d) eqn:hl.
      + apply Nat.ltb_lt in hl. replace (Nat.leb d n0) with false by (symmetry; apply Nat.leb_gt; lia).
        intros h. exact h.
      + destruct (Nat.eqb n0 d) eqn:he; [|discriminate]. apply Nat.eqb_eq in he. subst n0.
        rewrite Nat.leb_refl, Nat.sub_diag. cbn [nth_error]. unfold self. cbn [lift lean_of_term].
        destruct (decl_name_of k); [|discriminate]. rewrite href. exact (fun h => h).
    - (* tProd *)
      destruct (lean_of_term G be (Some (blk_at d)) t1) as [A|] eqn:h1; [|discriminate].
      destruct (lean_of_term G be (under (Some (blk_at d))) t2) as [B|] eqn:h2; [|discriminate].
      intros [= <-]. cbn in hs.
      rewrite (ih t1 d A ltac:(lia) h1). rewrite (ih t2 (S d) B ltac:(lia) h2). reflexivity.
    - (* tLambda *)
      destruct (lean_of_term G be (Some (blk_at d)) t1) as [A|] eqn:h1; [|discriminate].
      destruct (lean_of_term G be (under (Some (blk_at d))) t2) as [B|] eqn:h2; [|discriminate].
      intros [= <-]. cbn in hs.
      rewrite (ih t1 d A ltac:(lia) h1). rewrite (ih t2 (S d) B ltac:(lia) h2). reflexivity.
    - (* tLetIn *)
      destruct (lean_of_term G be (Some (blk_at d)) t1) as [v|] eqn:h1; [|discriminate].
      destruct (lean_of_term G be (Some (blk_at d)) t2) as [A|] eqn:h2; [|discriminate].
      destruct (lean_of_term G be (under (Some (blk_at d))) t3) as [B|] eqn:h3; [|discriminate].
      intros [= <-]. cbn in hs.
      rewrite (ih t1 d v ltac:(lia) h1), (ih t2 d A ltac:(lia) h2), (ih t3 (S d) B ltac:(lia) h3). reflexivity.
    - (* tApp *)
      destruct (lean_of_term G be (Some (blk_at d)) t) as [f'|] eqn:hf; [|discriminate].
      destruct (omap (lean_of_term G be (Some (blk_at d))) args) as [args'|] eqn:ha; [|discriminate].
      intros [= <-]. rewrite read_mkApps. cbn in hs.
      rewrite (ih t d f' ltac:(lia) hf).
      assert (omap (lean_of_term G be None) (map (subst [self] d) args) = Some args') as ->; [|reflexivity].
      assert (hsz : forall a, In a args -> tsize a < n).
      { intros a hin. pose proof (tsize_arg t args a hin). cbn in H. lia. }
      clear hf hs. induction args as [|a args iha] in args', ha, hsz |- *; cbn in ha |- *; [now injection ha as <-|].
      destruct (lean_of_term G be (Some (blk_at d)) a) as [a'|] eqn:hx; [|discriminate].
      destruct (omap (lean_of_term G be (Some (blk_at d))) args) as [r|] eqn:hr; [|discriminate].
      injection ha as <-. rewrite (ih a d a' (hsz a (or_introl eq_refl)) hx).
      rewrite (iha r eq_refl (fun b hb => hsz b (or_intror hb))). reflexivity.
    - (* tCase *)
      destruct ci as [[k0 [|ii]] npar rel]; [|discriminate].
      destruct branches as [|[bctx body] brs]; [discriminate|].
      destruct body; try discriminate. destruct brs; [|discriminate].
      cbn [map_predicate pcontext map_branches_k map map_branch bcontext bbody subst].
      destruct (Nat.leb (List.length bctx + d) n0) eqn:hle.
      { apply Nat.leb_le in hle. destruct (pcontext type_info) as [|? [|]]; try discriminate.
        replace (Nat.ltb n0 (List.length bctx)) with false by (symmetry; apply Nat.ltb_ge; lia).
        rewrite andb_false_r. discriminate. }
      cbv beta iota.
      destruct (pcontext type_info) as [|na [|]]; try discriminate.
      destruct (negb (is_quot_kn k0) && Nat.ltb n0 (List.length bctx)); [|discriminate].
      destruct (decl_name_of k0); [|discriminate].
      destruct (lean_of_term G be (Some (blk_at d)) t) as [c'|] eqn:hcd; [|discriminate].
      intros [= <-]. cbn in hs. rewrite (ih t d c' ltac:(lia) hcd). reflexivity.
    - (* tProj *)
      destruct proj as [[k0 [|ii]] npars arg]; [|discriminate].
      destruct (is_quot_kn k0); [discriminate|].
      destruct (decl_name_of k0); [|discriminate].
      destruct (lean_of_term G be (Some (blk_at d)) t) as [c'|] eqn:hcd; [|discriminate].
      intros [= <-]. cbn in hs. rewrite (ih t d c' ltac:(lia) hcd). reflexivity.
  Qed.

  Lemma read_blk t x :
    lean_of_term G be (Some (blk_at 0)) t = Some x -> lean_of_term G be None (subst [self] 0 t) = Some x.
  Proof. apply (read_blk_n (S (tsize t))). lia. Qed.
End Block.

(** The constructor type that [back_ctor] reads: with the parameter types
    of the constructor's certificate, if it has one. *)
Definition ctor_type_read (G : benv) (mask : N) (m : mutual_inductive_body) (b : one_inductive_body)
    (c : constructor_body) : option term :=
  cert <- find_ctor_params G mask (cstr_name c) ;;
  match cert with
  | None => Some (cstr_type c)
  | Some cb => ctor_type_of_cert m b cb (cstr_type c)
  end.

(** A constructor: its name and its type as read (with the block itself
    in place of its variable); its arguments, indices and arity are
    derived. *)
Definition erase_ctor (G : benv) (be : back_env) (k : kername) (m : mutual_inductive_body)
    (b : one_inductive_body) (c : constructor_body) : constructor_body :=
  match ctor_type_read G (be_mask be) m b c with
  | Some cty =>
    {| cstr_name := cstr_name c; cstr_args := []; cstr_indices := [];
       cstr_type := erase_term (subst [self be k] 0 cty); cstr_arity := 0 |}
  | None => c
  end.

(** A block: [ind_finite], [ind_npars], the universe context, the
    variance, the arity and the constructors; the name of the body is not
    read (the kernel name carries it), its indices, sorts, eliminations,
    projections and relevance and the parameters are derived. *)
Definition erase_body (G : benv) (be : back_env) (k : kername) (m : mutual_inductive_body)
    (b : one_inductive_body) : one_inductive_body :=
  {| ind_name := ""; ind_indices := []; ind_sort := Sort.sSProp; ind_type := erase_term (ind_type b);
     ind_kelim := IntoAny; ind_ctors := map (erase_ctor G be k m b) (ind_ctors b);
     ind_projs := []; ind_relevance := Relevant |}.

Definition erase_ind (G : benv) (be : back_env) (k : kername) (m : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := ind_finite m; ind_npars := ind_npars m; ind_params := [];
     ind_bodies := map (erase_body G be k m) (ind_bodies m); ind_universes := ind_universes m;
     ind_variance := ind_variance m |}.

Lemma back_ctor_spec G be m b k c xc :
  back_ctor G be m b (blk_at be k 0) c = Some xc ->
  exists cty, ctor_type_read G (be_mask be) m b c = Some cty /\
    lean_of_term G be (Some (blk_at be k 0)) cty = Some (xk_type xc) /\ xk_name xc = name_of_string (cstr_name c).
Proof.
  unfold back_ctor, ctor_type_read.
  destruct (find_ctor_params G (be_mask be) (cstr_name c)) as [cert|]; [|discriminate].
  match goal with |- (match ?o with _ => _ end) = _ -> _ => destruct o as [cty|]; [|discriminate] end.
  destruct (lean_of_term G be (Some (blk_at be k 0)) cty) as [ty|] eqn:h; [|discriminate].
  intros [= <-]. exists cty. now split.
Qed.

Lemma omap_pair {A A' B} (f : A -> option B) (f' : A' -> option B) l l' ys :
  omap f l = Some ys -> omap f' l' = Some ys -> Forall2 (fun a a' => exists y, f a = Some y /\ f' a' = Some y) l l'.
Proof.
  intros h h'. apply omap_Forall2 in h, h'. induction h in l', h' |- *; inversion h'; subst; constructor; eauto.
Qed.

Lemma Forall2_map_eq {A A' B} (g : A -> B) (g' : A' -> B) l l' :
  Forall2 (fun a a' => g a = g' a') l l' -> map g l = map g' l'.
Proof. induction 1; cbn; congruence. Qed.

(** Two blocks read as the same Lean inductive at [be] have the same
    name in normal form and are equal up to the erasure.  [href]: each
    block, referred to at its own instance, reads as itself at its own
    levels (its environment holds it at the mask of [be]). *)
Theorem back_ind_inj G G' be k k' m m' x :
  NoDup (unmasked be) -> heads_agree G G' ->
  reference_of G be true k (own_instance be) = Some (be_mask be, own_levels be) ->
  reference_of G' be true k' (own_instance be) = Some (be_mask be, own_levels be) ->
  back_ind G be k m = Some x -> back_ind G' be k' m' = Some x ->
  canon_kn k = canon_kn k' /\ mib_equiv (erase_ind G be k m) (erase_ind G' be k' m').
Proof.
  intros hnd hag href href'. unfold back_ind.
  destruct (is_quot_kn k); [discriminate|]. destruct (is_quot_kn k'); [discriminate|].
  destruct (decode_kn k) as [[[n mk] []]|] eqn:hk; try discriminate.
  destruct (decode_kn k') as [[[n' mk'] []]|] eqn:hk'; try discriminate.
  match goal with |- (if ?c then _ else _) = _ -> (if ?c' then _ else _) = _ -> _ =>
    destruct c eqn:hc; [discriminate|]; destruct c' eqn:hc'; [discriminate|] end.
  apply orb_false_iff in hc as [hc hv]. apply orb_false_iff in hc' as [hc' hv'].
  assert (ev : ind_variance m = ind_variance m') by
    (destruct (ind_variance m), (ind_variance m'); [discriminate..|reflexivity]).
  apply orb_false_iff in hc as [hm hu]. apply orb_false_iff in hc' as [hm' hu'].
  apply negb_false_iff in hm, hu, hm', hu'. apply N.eqb_eq in hm, hm'. subst mk mk'.
  unfold block_body, erase_ind.
  destruct (ind_bodies m) as [|b [|]] eqn:hb; try discriminate.
  destruct (ind_bodies m') as [|b' [|]] eqn:hb'; try discriminate.
  destruct (ind_finite m) eqn:hf; try discriminate; destruct (ind_finite m') eqn:hf'; try discriminate.
  all: destruct (lean_of_term G be None (ind_type b)) as [ty|] eqn:ht; [|discriminate].
  all: destruct (lean_of_term G' be None (ind_type b')) as [ty'|] eqn:ht'; [|discriminate].
  all: cbv zeta.
  all: destruct (omap (back_ctor G be m b {| bc_kn := k; bc_depth := 0; bc_us := own_levels be |}) (ind_ctors b))
    as [cs|] eqn:hcs; [|discriminate].
  all: destruct (omap (back_ctor G' be m' b' {| bc_kn := k'; bc_depth := 0; bc_us := own_levels be |}) (ind_ctors b'))
    as [cs'|] eqn:hcs'; [|discriminate].
  all: intros [= <-] e; injection e; intros; subst; try discriminate.
  all: rewrite (decode_canon_kn _ _ _ _ hk), (decode_canon_kn _ _ _ _ hk'); split; [congruence|].
  all: unfold mib_equiv; cbn [ind_finite ind_npars ind_params ind_bodies ind_universes ind_variance map].
  all: rewrite ?hf, ?hf'; split; [reflexivity|]; split; [congruence|]; split; [reflexivity|].
  all: split; [|split; [|exact ev]].
  all: cycle 1.
  all: try (assert (e0 : is_eq0 k = is_eq0 k') by (unfold is_eq0; rewrite hk, hk'; cbn [andb]; congruence);
            rewrite e0 in hu; exact (univs_ok_equiv _ _ _ _ hu hu')).
  all: unfold erase_body; do 2 f_equal; [exact (lean_of_term_inj G G' be hnd hag _ _ _ ht ht')|].
  all: apply Forall2_map_eq; pose proof (omap_pair _ _ _ _ _ hcs hcs') as hp.
  all: eapply Forall2_impl; [exact hp|]; intros c c' (xc & hx & hx').
  all: destruct (back_ctor_spec _ _ _ _ _ _ _ hx) as (cty & hr & hty & hn).
  all: destruct (back_ctor_spec _ _ _ _ _ _ _ hx') as (cty' & hr' & hty' & hn').
  all: unfold erase_ctor; rewrite hr, hr'; f_equal;
    [apply name_of_string_inj; congruence|
     exact (lean_of_term_inj G G' be hnd hag _ _ _ (read_blk G be k href cty _ hty) (read_blk G' be k' href' cty' _ hty'))].
Qed.

(** *** Recursors

    A recursor's body is erased to its rule heads ([rec_heads]): the
    shape around them (the abstractions over the type, the fixpoint, the
    elimination or the eta-record and indexed-singleton forms, the applied
    variables, projections and fields) is checked by [rec_heads] at run
    time; the predicate, the branch-context names and the relevances are
    not read. *)

Definition erase_rec (G : benv) (k : kername) (c : constant_body) : constant_body :=
  {| cst_type := erase_term (cst_type c);
     cst_body := match rec_heads G k c with
       | Some (_, _, hs) => Some (mkApps (tRel 0) (map erase_term hs))
       | None => option_map erase_term (cst_body c)
       end;
     cst_universes := cst_universes c; cst_relevance := Relevant; cst_quot := None |}.

Lemma omap_length {A B} (f : A -> option B) l ys : omap f l = Some ys -> List.length ys = List.length l.
Proof.
  induction l as [|a l ih] in ys |- *; cbn; [now intros [= <-]|].
  destruct (f a); [|discriminate]. destruct (omap f l) eqn:e; [|discriminate]. intros [= <-]. cbn. f_equal. now apply ih.
Qed.

Lemma case_heads_length ki npars prefix total ctors t hs :
  case_heads ki npars prefix total ctors t = Some hs -> List.length hs = List.length ctors.
Proof.
  unfold case_heads. destruct t; try discriminate. destruct t as [[|]| | | | | | | | | | | | | | | | | | |]; try discriminate.
  match goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:hc; [|discriminate] end.
  intros h. apply omap_length in h. rewrite h, length_combine.
  apply andb_prop in hc as [_ hl]. apply Nat.eqb_eq in hl. lia.
Qed.

Lemma single_head_length ki npars prefix total ni ctors t hs :
  single_head ki npars prefix total ni ctors t = Some hs -> List.length hs = List.length ctors.
Proof.
  unfold single_head. destruct ctors as [|cd [|]]; try discriminate.
  destruct (split_args _ t); [|discriminate].
  match goal with |- (if ?c then _ else _) = _ -> _ => destruct c; [|discriminate] end.
  now intros [= <-].
Qed.

Lemma rec_heads_length G k c ii ds hs :
  rec_heads G k c = Some (ii, ds, hs) ->
  exists m b, block_of G (inductive_mind ii) = Some (m, b) /\ List.length hs = List.length (ind_ctors b).
Proof.
  unfold rec_heads.
  destruct (decode_kn k) as [[[n mk] []]|]; try discriminate.
  destruct (cst_body c) as [body|]; [|discriminate].
  destruct (nth_error _ _) as [major|]; [|discriminate].
  destruct (fst (deapp (decl_type major))); try discriminate.
  destruct ind as [ki [|]]; try discriminate.
  destruct (block_of G ki) as [[m b]|] eqn:hb; [|discriminate]. cbv zeta.
  destruct (negb _); [discriminate|].
  match goal with |- (match ?l with _ => _ end) = _ -> _ => destruct l as [lam|]; [|discriminate] end.
  destruct (peel_lambdas _ lam) as [r|]; [|discriminate].
  destruct (negb _); [discriminate|].
  match goal with |- (match ?h with _ => _ end) = _ -> _ => destruct h as [heads|] eqn:hh; [|discriminate] end.
  intros [= <- <- <-]. exists m, b. split; [exact hb|].
  destruct (case_heads _ _ _ _ _ _) eqn:hc.
  - injection hh as <-. eapply case_heads_length; eassumption.
  - eapply single_head_length; eassumption.
Qed.

Lemma omap_rules G be npars ctors hs rules :
  List.length hs = List.length ctors ->
  omap (fun '(cd, h) => rule_of G be npars cd h) (combine ctors hs) = Some rules ->
  omap (lean_of_term G be None) hs = Some (map xru_rhs rules).
Proof.
  induction ctors as [|cd ctors ih] in hs, rules |- *; destruct hs as [|h hs]; cbn; try discriminate.
  - now intros _ [= <-].
  - intros hl. unfold rule_of at 1. destruct (lean_of_term G be None h) as [x|]; [|discriminate].
    destruct (omap _ (combine ctors hs)) as [rs|] eqn:hr; [|discriminate]. intros [= <-].
    rewrite (ih hs rs ltac:(lia) hr). reflexivity.
Qed.

Lemma omap_inj G G' be l l' xs :
  NoDup (unmasked be) -> heads_agree G G' ->
  omap (lean_of_term G be None) l = Some xs -> omap (lean_of_term G' be None) l' = Some xs ->
  map erase_term l = map erase_term l'.
Proof.
  intros hnd hag h h'. apply Forall2_map_eq. pose proof (omap_pair _ _ _ _ _ h h') as hp.
  eapply Forall2_impl; [exact hp|]. intros a a' (y & ha & ha'). exact (lean_of_term_inj G G' be hnd hag _ _ _ ha ha').
Qed.

(** Two recursors read as the same Lean recursor at [be] have the same
    name in normal form and are equal up to the erasure: their types, and
    their rule heads. *)
Theorem back_rec_inj G G' be k k' c c' ki ki' x :
  NoDup (unmasked be) -> heads_agree G G' ->
  back_rec G be k c = Some (ki, x) -> back_rec G' be k' c' = Some (ki', x) ->
  canon_kn k = canon_kn k' /\ constant_equiv (erase_rec G k c) (erase_rec G' k' c').
Proof.
  intros hnd hag. unfold back_rec.
  destruct (decode_kn k) as [[[n mk] []]|] eqn:hk; try discriminate.
  destruct (decode_kn k') as [[[n' mk'] []]|] eqn:hk'; try discriminate.
  destruct (negb (mk =? be_mask be)%N || negb (univs_ok be (cst_universes c))) eqn:hc; [discriminate|].
  destruct (negb (mk' =? be_mask be)%N || negb (univs_ok be (cst_universes c'))) eqn:hc'; [discriminate|].
  apply orb_false_iff in hc as [hm hu]. apply orb_false_iff in hc' as [hm' hu'].
  apply negb_false_iff in hm, hu, hm', hu'. apply N.eqb_eq in hm, hm'. subst mk mk'.
  destruct (rec_heads G k c) as [[[ii ds] hs]|] eqn:hr; [|discriminate].
  destruct (rec_heads G' k' c') as [[[ii' ds'] hs']|] eqn:hr'; [|discriminate].
  destruct (rec_heads_length _ _ _ _ _ _ hr) as (m & b & hb & hl).
  destruct (rec_heads_length _ _ _ _ _ _ hr') as (m' & b' & hb' & hl').
  rewrite hb, hb'.
  destruct (omap _ (combine (ind_ctors b) hs)) as [rules|] eqn:hrs; [|discriminate].
  destruct (omap _ (combine (ind_ctors b') hs')) as [rules'|] eqn:hrs'; [|discriminate].
  destruct (lean_of_term G be None (cst_type c)) as [ty|] eqn:ht; [|discriminate].
  destruct (lean_of_term G' be None (cst_type c')) as [ty'|] eqn:ht'; [|discriminate].
  intros [= <- <-] e. injection e; intros; subst.
  rewrite (decode_canon_kn _ _ _ _ hk), (decode_canon_kn _ _ _ _ hk'). split; [congruence|].
  unfold erase_rec, constant_equiv. cbn [cst_type cst_body cst_universes cst_relevance cst_quot]. rewrite hr, hr'.
  split; [exact (lean_of_term_inj G G' be hnd hag _ _ _ ht ht')|].
  split; [|split; [exact (univs_ok_equiv _ _ _ _ hu hu')|split; reflexivity]].
  do 2 f_equal. apply omap_rules in hrs; [|exact hl]. apply omap_rules in hrs'; [|exact hl'].
  eapply omap_inj; eassumption.
Qed.
