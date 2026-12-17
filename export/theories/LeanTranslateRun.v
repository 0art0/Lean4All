(* Distributed under the terms of the MIT license. *)
(** * Runs of the Lean translation

    What a successful run of [LeanTranslate.import_lean] produces, for
    the inputs of [LeanAdmissible]: reasoning about the partial fixed
    point by functional induction ([PFix.funind_graph]) with a weakest
    precondition [owp] on the call trees of the steps.  The weak-head
    evaluation and the type inference are not characterised: their results
    are only known to be in their graph ([owp_graph]), so that a projection
    computed by [project] is of the type [annotate] inferred before
    ([ann], [step_project_ok]). *)
From Stdlib Require Import List NArith Bool Lia.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJson ExportJsonTerm LeanAst LeanQuotient LeanTranslate LeanNorm
  LeanBack LeanBackInj.
From MetaRocq.Export Require LeanNormProps LeanErase.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope ires_scope.

Set Default Goal Selector "!".

(** ** The fixed point and its graph *)

Lemma translator_pfix_graph {A B} (f : forall x : A, orec A B (B x)) a v :
  translator_pfix f a ↦ v -> graph f a v.
Proof. intros [h e]. rewrite <- (e h). exact (proj2_sig (translator_image f a h)). Qed.

Lemma import_lean_ok f raw :
  (forall ds, resolve f = IOk ds -> ordinary_recursors ds = true) ->
  import_lean f ↦ ImportOk raw ->
  exists ds st R, resolve f = IOk ds /\ graph (step (symbol_table ds) (KernameMap.empty _)) (CImport st_init ds) (IOk st) /\
    raw = {| Env.universes := ContextSet.empty; Env.declarations := st_decls st; Env.retroknowledge := R |}.
Proof.
  intros hord. unfold import_lean. destruct (resolve f) as [ds|m|m] eqn:hr.
  2,3: intros [_ e]; specialize (e I); discriminate.
  unfold import_step. rewrite (hord ds eq_refl).
  intros h. destruct (translator_pfix (step (symbol_table ds) (KernameMap.empty _)) (CImport st_init ds)) as [d v] eqn:hp.
  destruct h as [[dp hdp] e]. cbn in dp, hdp, e.
  specialize (e (proof_pair dp hdp)). cbn in e.
  assert (hg : translator_pfix (step (symbol_table ds) (KernameMap.empty _)) (CImport st_init ds) ↦ v dp).
  { rewrite hp. split; [exact dp|]. intros q. cbn. f_equal. apply proof_irrelevance. }
  apply translator_pfix_graph in hg.
  destruct (v dp) as [st|m|m]; cbn in e; try discriminate.
  injection e as <-. exists ds, st. eexists. split; [reflexivity|]. split; [exact hg|reflexivity].
Qed.

(** A Lean import registers no primitive type ([import_of_ires]): the
    fields of [PCUICPrimitiveFree.no_primitive_types_retro], spelled out
    since this library does not depend on PCUIC. *)
Lemma import_lean_ok_retro f raw :
  import_lean f ↦ ImportOk raw ->
  raw.(Env.retroknowledge).(Environment.Retroknowledge.retro_int63) = None /\
  raw.(Env.retroknowledge).(Environment.Retroknowledge.retro_float64) = None /\
  raw.(Env.retroknowledge).(Environment.Retroknowledge.retro_string) = None /\
  raw.(Env.retroknowledge).(Environment.Retroknowledge.retro_array) = None.
Proof.
  unfold import_lean. destruct (resolve f) as [ds|m|m].
  2,3: intros [_ e]; specialize (e I); discriminate.
  intros h. destruct (translator_pfix (import_step ds) (CImport st_init ds)) as [d v].
  destruct h as [[dp hdp] e]. cbn in dp, hdp, e.
  specialize (e (proof_pair dp hdp)). cbn in e.
  destruct (v dp) as [st|m|m]; cbn in e; try discriminate.
  injection e as <-. cbn. now repeat split.
Qed.

(** ** Weakest preconditions on call trees *)

Section Owp.
Context (pre : call -> Prop) (post : forall c, cret c -> Prop).

Fixpoint owp {C} (o : orec call cret C) (Q : C -> Prop) : Prop :=
  match o with
  | o_ret v => Q v
  | o_grd P k => forall h, owp (k h) Q
  | o_rec x k => pre x /\ forall v, post x v -> owp (k v) Q
  end.

Lemma owp_ind_step a (o : orec call cret (cret a)) : owp o (post a) -> orec_ind_step a pre post o.
Proof.
  induction o as [v|P k ih|x k ih]; cbn; [easy| |].
  - intros h p. apply ih, h.
  - intros [hp h]. split; [exact hp|]. intros v hv. apply ih, h, hv.
Qed.

Lemma owp_mono {C} (o : orec call cret C) (Q Q' : C -> Prop) :
  (forall c, Q c -> Q' c) -> owp o Q -> owp o Q'.
Proof.
  induction o as [v|P k ih|x k ih]; cbn; intros hq; [auto| |].
  - intros h p. exact (ih p hq (h p)).
  - intros [hp h]. split; [exact hp|]. intros v hv. exact (ih v hq (h v hv)).
Qed.

Lemma owp_bind {C D} (o : orec call cret C) (k : C -> orec call cret D) Q :
  owp o (fun c => owp (k c) Q) -> owp (orec_bind o k) Q.
Proof.
  induction o as [v|P k' ih|x k' ih]; cbn; [easy| |].
  - intros h p. apply ih, h.
  - intros [hp h]. split; [exact hp|]. intros v hv. apply ih, h, hv.
Qed.

(** The postcondition of a successful result. *)
Definition okQ {A} (P : A -> Prop) (r : ires A) : Prop :=
  match r with IOk a => P a | _ => True end.

Lemma owp_mbind {A B} (m : M A) (k : A -> M B) (P : B -> Prop) :
  owp m (okQ (fun a => owp (k a) (okQ P))) -> owp (mbind m k) (okQ P).
Proof.
  intros h. unfold mbind. apply owp_bind. eapply owp_mono; [|exact h].
  intros [a| |]; cbn; easy.
Qed.

Lemma owp_mbind_gen {A B} (m : M A) (k : A -> M B) (Q : ires B -> Prop) :
  owp m (fun r => match r with IOk a => owp (k a) Q | IReject e => Q (IReject e) | IDecline e => Q
    (IDecline e) end) ->
  owp (mbind m k) Q.
Proof.
  intros h. unfold mbind. apply owp_bind. eapply owp_mono; [|exact h].
  intros [a| |]; cbn; easy.
Qed.

Lemma owp_mret {A} (a : A) (P : A -> Prop) : P a -> owp (mret a) (okQ P).
Proof. easy. Qed.

Lemma owp_mlift {A} (r : ires A) (P : A -> Prop) : okQ P r -> owp (mlift r) (okQ P).
Proof. easy. Qed.

Lemma owp_mmap {A B} (f : A -> M B) (R : A -> B -> Prop) l :
  Forall (fun x => owp (f x) (okQ (R x))) l -> owp (mmap f l) (okQ (Forall2 R l)).
Proof.
  induction 1 as [|x l hx _ ih]; cbn [mmap]; [now apply owp_mret|].
  apply owp_mbind. eapply owp_mono; [|exact hx]. intros [y| |] hy; cbn; [|easy|easy].
  apply owp_mbind. eapply owp_mono; [|exact ih]. intros [ys| |] hys; cbn; [|easy|easy].
  now constructor.
Qed.

End Owp.

Arguments owp {pre post C}.
Arguments okQ {A}.

Section OwpLists.
Context {pre : call -> Prop} {post : forall c, cret c -> Prop}.

Lemma owp_mmap_any {A B} (f : A -> M B) l (P : list B -> Prop) :
  (forall x, @owp pre post _ (f x) (okQ (fun _ => True))) -> (forall ys, P ys) ->
  @owp pre post _ (mmap f l) (okQ P).
Proof.
  intros hf hP. induction l as [|x l ih]; cbn [mmap]; [now apply owp_mret|].
  apply owp_mbind. eapply owp_mono; [|exact (hf x)]. intros [y| |] _; cbn; [|easy|easy].
  apply owp_mbind. eapply owp_mono; [|exact ih]. intros [ys| |] _; cbn; easy.
Qed.

Lemma owp_mmap2_any {A B C} (f : A -> B -> M C) l1 l2 (P : list C -> Prop) :
  (forall x y, @owp pre post _ (f x y) (okQ (fun _ => True))) -> (forall ys, P ys) ->
  @owp pre post _ (mmap2 f l1 l2) (okQ P).
Proof.
  intros hf hP. induction l1 as [|x l1 ih] in l2 |- *; destruct l2 as [|y l2]; cbn [mmap2];
    try now apply owp_mret; try exact I.
  apply owp_mbind. eapply owp_mono; [|exact (hf x y)]. intros [c| |] _; cbn; [|easy|easy].
  apply owp_mbind. eapply owp_mono; [|exact (ih l2)]. intros [cs| |] _; cbn; easy.
Qed.

Lemma owp_mlist_init_any {A} (f : nat -> M A) j n (P : list A -> Prop) :
  (forall i, @owp pre post _ (f i) (okQ (fun _ => True))) -> (forall ys, P ys) ->
  @owp pre post _ (mlist_init_aux f j n) (okQ P).
Proof.
  intros hf hP. induction n as [|n ih] in j |- *; cbn [mlist_init_aux]; [now apply owp_mret|].
  apply owp_mbind. eapply owp_mono; [|exact (hf j)]. intros [y| |] _; cbn; [|easy|easy].
  apply owp_mbind. eapply owp_mono; [|exact (ih (S j))]. intros [ys| |] _; cbn; easy.
Qed.

Lemma owp_apply_type_any g ty args (Q : ires term -> Prop) :
  (forall g t, pre (CWhnf g t)) -> (forall r, Q r) -> @owp pre post _ (apply_type g ty args) Q.
Proof.
  intros hpre hQ. induction args as [|a args ih] in ty |- *; cbn [apply_type]; [apply hQ|].
  apply owp_mbind_gen. cbn [owp whnf]. split; [apply hpre|]. intros [v| |] _; cbn [owp]; [|apply hQ|apply hQ].
  destruct v; try apply hQ. apply ih.
Qed.

End OwpLists.

(** A call tree whose calls of [R] have results in the graph of [f]: its
    results are in the graph. *)
Lemma owp_graph (f : forall c, orec call cret (cret c)) (pre R : call -> Prop)
    (post : forall c, cret c -> Prop)
    a (o : orec call cret (cret a)) (Q : cret a -> Prop) :
  (forall y w, R y -> post y w -> graph f y w) -> @owp (fun y => pre y /\ R y) post _ o Q ->
  @owp pre post _ o (fun v => orec_graph f o v /\ Q v).
Proof.
  intros hR. induction o as [v|P k ih|x k ih]; cbn [owp]; intros h.
  - split; [constructor|exact h].
  - intros p. eapply owp_mono; [|exact (ih p (h p))]. intros v [h1 h2]. split; [|exact h2].
    eapply grd_graph; exact h1.
  - destruct h as [[hp hr] h]. split; [exact hp|]. intros v hv. eapply owp_mono; [|exact (ih v (h v hv))].
    intros w [h1 h2]. split; [|exact h2]. eapply rec_graph; [exact (hR x v hr hv)|exact h1].
Qed.

(** Unfolds call trees whose calls have no precondition, down to their
    results. *)
Ltac owp_triv :=
  repeat first
    [ progress (unfold whnf, infer, annotate, project, mlift, mret, mreject, mdecline, annotate_name, sort_of,
        idecl, lookup, mlist_init in * )
    | match goal with
      | |- owp (mbind _ _) _ => apply owp_mbind_gen
      | |- owp (apply_type _ _ _) _ => apply owp_apply_type_any; [intros; cbn; exact I|intros]
      | |- owp (mmap _ _) _ => apply owp_mmap_any; [intros ?|intros ?]
      | |- owp (mmap2 _ _ _) _ => apply owp_mmap2_any; [intros ? ?|intros ?]
      | |- owp (mlist_init_aux _ _ _) _ => apply owp_mlist_init_any; [intros ?|intros ?]
      | |- owp (o_ret _) _ => cbn [owp]
      | |- owp (o_rec _ _) _ => cbn [owp]; split; [try (cbn; exact I)|intros ? ?]
      | |- owp (match ?x with _ => _ end) _ => destruct x
      | |- owp (if ?x then _ else _) _ => destruct x
      | |- owp (let '(_, _) := ?x in _) _ => destruct x
      | |- okQ _ ?r => destruct r; cbn [okQ]
      | |- match ?r with IOk _ => _ | IReject _ => _ | IDecline _ => _ end => destruct r
      | |- okQ _ _ => cbn [okQ]
      | |- True => exact I
      | |- _ /\ _ => split
      | |- _ => solve [cbn; exact I]
      | |- forall _, _ => intros
      end ].

(** ** Terms up to what [annotate] computes

    The relevances and the predicates of eliminations erased: the
    predicate is derived data, which [LeanTranslate.annotate] recomputes
    (its parameters from the type of the scrutinee). *)
Fixpoint erd (t : term) : term :=
  match t with
  | tEvar n l => tEvar n (map erd l)
  | tCast a k b => tCast (erd a) k (erd b)
  | tProd na a b => tProd (erase_aname na) (erd a) (erd b)
  | tLambda na a b => tLambda (erase_aname na) (erd a) (erd b)
  | tLetIn na a b c => tLetIn (erase_aname na) (erd a) (erd b) (erd c)
  | tApp f args => tApp (erd f) (map erd args)
  | tCase ci p c brs =>
    tCase {| ci_ind := ci.(ci_ind); ci_npar := ci.(ci_npar); ci_relevance := Relevant |}
      {| puinst := []; pparams := []; pcontext := []; preturn := tRel 0; pinvert := None |}
      (erd c)
      (map (fun b => {| bcontext := map erase_aname b.(bcontext); bbody := erd b.(bbody) |}) brs)
  | tProj p c => tProj p (erd c)
  | tFix mfix k =>
    tFix (map (fun d => {| dname := erase_aname d.(dname); dtype := erd d.(dtype);
                           dbody := erd d.(dbody); rarg := d.(rarg) |}) mfix) k
  | tCoFix mfix k =>
    tCoFix (map (fun d => {| dname := erase_aname d.(dname); dtype := erd d.(dtype);
                             dbody := erd d.(dbody); rarg := d.(rarg) |}) mfix) k
  | tArray u l d ty => tArray u (map erd l) (erd d) (erd ty)
  | tRel _ | tVar _ | tSort _ | tConst _ _ | tInd _ _ | tConstruct _ _ _
  | tInt _ | tFloat _ | tString _ | tNat _ _ | tStr _ _ _ => t
  end.

(** Equality in normal form up to relevances and predicates. *)

(** ** Plain terms: what the translation of an expression without
    projections is made of *)

Fixpoint plainb (t : term) : bool :=
  match t with
  | tRel _ | tSort _ | tConst _ _ | tInd _ _ | tConstruct _ _ _ | tNat _ _ => true
  | tApp f xs => negb (isApp f) && negb (is_nil xs) && plainb f && forallb plainb xs
  | tProd _ a b | tLambda _ a b => plainb a && plainb b
  | tLetIn _ v a b => plainb v && plainb a && plainb b
  | _ => false
  end.

(** ** The translation of an expression, without the state *)

Section Tr.
Variable syms : symbols.

Definition ref_term (s : symbol) (n : lean_name) (mask : N) (u : Instance.t) : term :=
  match s with
  | SymC _ => tConst (kn n mask) u
  | SymR _ _ => tConst (kn_rec n mask) u
  | SymI _ => tInd (ind (kn n mask)) u
  | SymK i k => tConstruct (ind (kn (xi_name i) mask)) k u
  | SymQ _ => tConst (kn n mask) u
  end.

Definition tref (n : lean_name) (us : list Sort.t) : ires term :=
  ilet s := symbol_of syms n in
  if negb (Nat.eqb (List.length us) (List.length (symbol_univs s))) then IReject "" else
  ilet u := instance_of us in
  IOk (ref_term s n (sort_mask us) u).

Fixpoint tr (env : uenv) (e : xexpr) : ires term :=
  match e with
  | XBVar n => IOk (rel (N.to_nat n))
  | XSort l => ilet s := level env l in IOk (tSort s)
  | XConst n us => ilet us := imap (level env) us in tref n us
  | XApp f x => ilet x := tr env x in ilet f := tr env f in IOk (app f [x])
  | XLam n a b => ilet b := tr env b in ilet a := tr env a in IOk (tLambda (binder n) a b)
  | XPi n a b => ilet b := tr env b in ilet a := tr env a in IOk (tProd (binder n) a b)
  | XLet n a v b =>
    ilet b := tr env b in ilet a := tr env a in ilet v := tr env v in IOk (tLetIn (binder n) v a b)
  | XProj n k c =>
    ilet c := tr env c in IOk (tApp (tVar (projection_prefix ^ render_name n ^ ":" ^ string_of_N k)) [c])
  | XNat s =>
    match parse_decimal s with
    | Some k =>
      ilet ty := tref nat_name [] in native_nat_value ty k
    | None => IDecline ""
    end
  | XStr _ => IDecline ""
  end.

End Tr.

Local Open Scope list_scope.

(** Expressions without projections. *)
Fixpoint core_e (e : xexpr) : Prop :=
  match e with
  | XApp f a => core_e f /\ core_e a
  | XLam _ a b | XPi _ a b => core_e a /\ core_e b
  | XLet _ a v b => core_e a /\ core_e v /\ core_e b
  | XProj _ _ _ => False
  | _ => True
  end.

(** The global references of a term: its constants, and the blocks of
    its inductive types and constructors (not in the predicate of an
    elimination, which [annotate] recomputes and the read-back ignores). *)
Fixpoint term_refs (t : term) : list kername :=
  match t with
  | tConst k _ => [k]
  | tInd i _ | tNat i _ => [inductive_mind i]
  | tConstruct i _ _ => [inductive_mind i]
  | tApp f xs => term_refs f ++ flat_map term_refs xs
  | tProd _ a b | tLambda _ a b | tCast a _ b => term_refs a ++ term_refs b
  | tLetIn _ v a b => term_refs v ++ term_refs a ++ term_refs b
  | tCase _ _ c brs => term_refs c ++ flat_map (fun b => term_refs (bbody b)) brs
  | tProj _ c => term_refs c
  | tFix mfix _ | tCoFix mfix _ => flat_map (fun d => term_refs (dtype d) ++ term_refs (dbody d)) mfix
  | tStr _ _ x => term_refs x
  | _ => []
  end.

Lemma flat_map_map_eq {A B C} (f : B -> list C) (g : A -> B) (h : A -> list C) l :
  Forall (fun x => f (g x) = h x) l -> flat_map f (map g l) = flat_map h l.
Proof. induction 1 as [|x l hx _ ih]; [reflexivity|]. cbn. now rewrite hx, ih. Qed.

Lemma term_refs_erase t : term_refs (erase_relevance t) = term_refs t.
Proof.
  assert (hl : forall l, Forall (fun t => term_refs (erase_relevance t) = term_refs t) l ->
    flat_map term_refs (map erase_relevance l) = flat_map term_refs l).
  { intros l h. apply flat_map_map_eq. exact h. }
  induction t using term_export_ind; cbn [erase_relevance term_refs pparams preturn bbody dtype dbody];
    try reflexivity;
    repeat match goal with h : term_refs (erase_relevance _) = _ |- _ => rewrite h; clear h end;
      try reflexivity.
  - now rewrite hl.
  - f_equal.
    apply (flat_map_map_eq (fun b => term_refs (bbody b)) _ (fun b => term_refs (bbody b))).
    exact H1.
  - apply (flat_map_map_eq (fun d => term_refs (dtype d) ++ term_refs (dbody d)) _
      (fun d => term_refs (dtype d) ++ term_refs (dbody d))).
    apply Forall_forall. intros x hx. destruct (proj1 (Forall_forall _ _) H x hx) as [h1 h2]. cbn.
    now rewrite h1, h2.
  - apply (flat_map_map_eq (fun d => term_refs (dtype d) ++ term_refs (dbody d)) _
      (fun d => term_refs (dtype d) ++ term_refs (dbody d))).
    apply Forall_forall. intros x hx. destruct (proj1 (Forall_forall _ _) H x hx) as [h1 h2]. cbn.
    now rewrite h1, h2.
Qed.

Lemma Forall_app_intro {A} (P : A -> Prop) l l' : Forall P l -> Forall P l' -> Forall P (l ++ l').
Proof. intros h1 h2. induction h1; cbn; [exact h2|now constructor]. Qed.

Lemma Forall_flat_map {A B} (P : B -> Prop) (f : A -> list B) l :
  Forall P (flat_map f l) <-> Forall (fun x => Forall P (f x)) l.
Proof.
  induction l as [|x l ih]; cbn; [split; constructor|]. split.
  - intros h. apply Forall_app in h as [h1 h2]. constructor; [exact h1|now apply ih].
  - intros h. inversion h; subst. apply Forall_app_intro; [assumption|now apply ih].
Qed.

Lemma term_refs_app1 (P : kername -> Prop) f x :
  Forall P (term_refs f) -> Forall P (term_refs x) -> Forall P (term_refs (app f [x])).
Proof.
  intros hf hx. unfold app. destruct f; cbn [mkApps term_refs flat_map] in hf |- *; rewrite ?app_nil_r;
    try (apply Forall_app_intro; assumption).
  apply Forall_app in hf as [h1 h2]. apply Forall_app_intro; [exact h1|]. rewrite flat_map_app.
  apply Forall_app_intro; [exact h2|]. cbn. now rewrite app_nil_r.
Qed.

Lemma term_refs_nat_iter (P : kername -> Prop) k succ zero :
  Forall P (term_refs succ) -> Forall P (term_refs zero) ->
  Forall P (term_refs (Nat.iter k (fun acc => app succ [acc]) zero)).
Proof. intros hs hz. induction k as [|k ih]; cbn [Nat.iter]; [exact hz|]. now apply term_refs_app1. Qed.

(** ** Generic facts *)

Lemma app_not_app f xs : isApp f = false -> xs <> [] -> app f xs = tApp f xs.
Proof. intros h hx. destruct xs as [|x xs]; [congruence|]. destruct f; try discriminate; reflexivity. Qed.

Lemma plainb_tApp f xs : isApp f = false -> xs <> [] -> plainb (tApp f xs) = plainb f && forallb plainb xs.
Proof. intros h hx. cbn [plainb]. rewrite h. destruct xs; [congruence|]. reflexivity. Qed.

Lemma plainb_app f x : plainb f = true -> plainb x = true -> plainb (app f [x]) = true.
Proof.
  intros hf hx. destruct (isApp f) eqn:ha.
  - destruct f; try discriminate. cbn [app mkApps]. cbn [plainb] in hf |- *.
    rewrite !andb_true_iff in hf |- *. destruct hf as [[[h1 h2] h3] h4].
    rewrite forallb_app. cbn [forallb]. rewrite hx, h4. repeat split; try assumption.
    now destruct args.
  - rewrite app_not_app, plainb_tApp; [|assumption|congruence|assumption|congruence].
    cbn. now rewrite hf, hx.
Qed.

Lemma erase_aname_with na r : erase_aname (with_relevance na r) = erase_aname na.
Proof. reflexivity. Qed.

Lemma isApp_erase t : isApp (erase_relevance t) = isApp t.
Proof. now destruct t. Qed.

(** ** Terms up to what [annotate] computes

    [annotate] recomputes the relevances of binders and eliminations,
    and the predicate of an elimination (its parameters from the type of
    its scrutinee); [erd] ([LeanBack]) erases them.  [rshb]: the terms that the translation
    annotates (plain terms, eliminations, projections and fixpoints, every
    application headed by a non-application). *)
Fixpoint rshb (t : term) : bool :=
  match t with
  | tRel _ | tSort _ | tConst _ _ | tInd _ _ | tConstruct _ _ _ | tNat _ _ => true
  | tApp f xs => negb (isApp f) && negb (is_nil xs) && rshb f && forallb rshb xs
  | tProd _ a b | tLambda _ a b => rshb a && rshb b
  | tLetIn _ v a b => rshb v && rshb a && rshb b
  | tCase _ _ c brs => rshb c && forallb (fun b => rshb (bbody b)) brs
  | tProj _ c => rshb c
  | tFix mfix _ => forallb (fun d => rshb (dtype d) && rshb (dbody d)) mfix
  | _ => false
  end.

Lemma plain_rshb t : plainb t = true -> rshb t = true.
Proof.
  induction t using term_export_ind; cbn [plainb rshb]; intros h; rewrite ?andb_true_iff in h |- *;
    repeat match goal with h : _ /\ _ |- _ => destruct h end; try easy; repeat split; auto.
  apply forallb_forall. intros x hx. eapply Forall_forall in H; [|exact hx]. apply H.
  eapply forallb_forall; eassumption.
Qed.

Lemma erd_plain t : plainb t = true -> erd t = erase_relevance t.
Proof.
  induction t using term_export_ind; cbn [plainb erd erase_relevance]; intros h; rewrite ?andb_true_iff in h;
    repeat match goal with h : _ /\ _ |- _ => destruct h end; try easy; f_equal; auto.
  apply map_ext_in. intros x hx. eapply Forall_forall in H; [|exact hx]. apply H.
  eapply forallb_forall; eassumption.
Qed.

Lemma isApp_erd t : isApp (erd t) = isApp t.
Proof. now destruct t. Qed.

Lemma plainb_erd t : rshb t = true -> plainb (erd t) = plainb t.
Proof.
  induction t using term_export_ind; cbn [rshb erd plainb]; intros h; rewrite ?andb_true_iff in h;
    repeat match goal with h : _ /\ _ |- _ => destruct h end; try easy;
    repeat match goal with ih : rshb ?x = true -> plainb (erd ?x) = plainb ?x, hx : rshb ?x = true |- _ =>
      rewrite (ih hx); clear ih end; try reflexivity.
  rewrite isApp_erd.
  assert (hf : forallb plainb (map erd args) = forallb plainb args).
  { match goal with hr : forallb rshb args = true |- _ => clear -H hr; rename hr into h2 end.
    induction H as [|x l hx _ ih]; [reflexivity|]. cbn in h2 |- *. apply andb_prop in h2 as [h3 h4].
    rewrite (hx h3). f_equal. now apply ih. }
  destruct args as [|a0 args']; [reflexivity|]. cbn [is_nil negb]. f_equal. exact hf.
Qed.

(** What an annotation that keeps [erd] gives on plain terms. *)
Lemma ann_plain t t' : rshb t' = true -> erd t' = erd t -> plainb t = true ->
  plainb t' = true /\ erase_relevance t' = erase_relevance t.
Proof.
  intros hr he hp.
  assert (hp' : plainb t' = true) by (rewrite <- (plainb_erd _ hr), he, (plainb_erd _ (plain_rshb _ hp));
    exact hp).
  split; [exact hp'|]. now rewrite <- (erd_plain _ hp), <- (erd_plain _ hp').
Qed.


(** *** Operations on annotated terms *)

Lemma term_refs_erd t : term_refs (erd t) = term_refs t.
Proof.
  assert (hl : forall l, Forall (fun t => term_refs (erd t) = term_refs t) l ->
    flat_map term_refs (map erd l) = flat_map term_refs l).
  { intros l h. apply flat_map_map_eq. exact h. }
  induction t using term_export_ind; cbn [erd term_refs pparams preturn bbody dtype dbody]; try reflexivity;
    repeat match goal with h : term_refs (erd _) = _ |- _ => rewrite h; clear h end; try reflexivity.
  - now rewrite hl.
  - f_equal.
    apply (flat_map_map_eq (fun b => term_refs (bbody b)) _ (fun b => term_refs (bbody b))). exact H1.
  - apply (flat_map_map_eq (fun d => term_refs (dtype d) ++ term_refs (dbody d)) _
      (fun d => term_refs (dtype d) ++ term_refs (dbody d))).
    apply Forall_forall. intros x hx. destruct (proj1 (Forall_forall _ _) H x hx) as [h1 h2]. cbn.
    now rewrite h1, h2.
  - apply (flat_map_map_eq (fun d => term_refs (dtype d) ++ term_refs (dbody d)) _
      (fun d => term_refs (dtype d) ++ term_refs (dbody d))).
    apply Forall_forall. intros x hx. destruct (proj1 (Forall_forall _ _) H x hx) as [h1 h2]. cbn.
    now rewrite h1, h2.
Qed.

Lemma forallb_Forall_iff {A} (p : A -> bool) l : forallb p l = true <-> Forall (fun x => p x = true) l.
Proof. rewrite forallb_forall. symmetry. apply Forall_forall. Qed.

Lemma rshb_mkApps f xs : rshb f = true -> forallb rshb xs = true -> rshb (mkApps f xs) = true.
Proof.
  intros hf hxs. destruct xs as [|x xs]; [exact hf|]. destruct f; cbn [mkApps rshb] in hf |- *;
    rewrite ?hf, ?hxs; try reflexivity.
  rewrite !andb_true_iff in hf |- *. destruct hf as [[[h1 h2] h3] h4]. repeat split; try assumption.
  - now destruct args.
  - rewrite forallb_app. now rewrite h4, hxs.
Qed.

Lemma isApp_lift n k t : isApp (lift n k t) = isApp t.
Proof. now destruct t. Qed.

Lemma rshb_lift t : forall n0 k0, rshb t = true -> rshb (lift n0 k0 t) = true.
Proof.
  induction t using term_export_ind; intros n0 k0 h;
    cbn [rshb lift map_predicate preturn map_branch bbody map_def dtype dbody] in h |- *; try easy;
    rewrite ?andb_true_iff in h |- *;
    repeat match goal with h : _ /\ _ |- _ => destruct h end; repeat split; auto.
  all: try (rewrite isApp_lift; assumption). all: try (now destruct args).
  all: rewrite ?forallb_map; apply forallb_Forall_iff;
    match goal with hl : forallb _ ?l = true, ih : Forall _ ?l |- Forall _ ?l =>
      apply forallb_Forall_iff in hl; eapply Forall_impl; [exact (Forall_and ih hl)|] end;
    cbn; intros ? [hx hx']; rewrite ?andb_true_iff in *;
    repeat match goal with h : _ /\ _ |- _ => destruct h end; repeat split; auto.
Qed.

Lemma rshb_subst t : forall s0 k0, forallb rshb s0 = true -> rshb t = true -> rshb (subst s0 k0 t) = true.
Proof.
  induction t using term_export_ind; intros s0 k0 hs h;
    cbn [rshb subst map_predicate preturn map_branch bbody map_def dtype dbody] in h |- *; try easy;
    rewrite ?andb_true_iff in h |- *;
    repeat match goal with h : _ /\ _ |- _ => destruct h end; repeat split; auto.
  - destruct (Nat.leb k0 n); [|reflexivity]. destruct (nth_error s0 (n - k0)) eqn:e; [|reflexivity].
    apply rshb_lift. apply forallb_Forall_iff in hs. apply nth_error_In in e.
    exact (proj1 (Forall_forall _ _) hs _ e).
  - rewrite !andb_true_iff in h. destruct h as [[[h1 h2] h3] h4]. apply rshb_mkApps; [now apply IHt|].
    rewrite ?forallb_map; apply forallb_Forall_iff;
    match goal with hl : forallb _ ?l = true, ih : Forall _ ?l |- Forall _ ?l =>
      apply forallb_Forall_iff in hl; eapply Forall_impl; [exact (Forall_and ih hl)|] end;
    cbn; intros ? [hx hx']; rewrite ?andb_true_iff in *;
    repeat match goal with h : _ /\ _ |- _ => destruct h end; repeat split; auto.
  - rewrite ?forallb_map; apply forallb_Forall_iff;
    match goal with hl : forallb _ ?l = true, ih : Forall _ ?l |- Forall _ ?l =>
      apply forallb_Forall_iff in hl; eapply Forall_impl; [exact (Forall_and ih hl)|] end;
    cbn; intros ? [hx hx']; rewrite ?andb_true_iff in *;
    repeat match goal with h : _ /\ _ |- _ => destruct h end; repeat split; auto.

  - rewrite ?forallb_map; apply forallb_Forall_iff;
    match goal with hl : forallb _ ?l = true, ih : Forall _ ?l |- Forall _ ?l =>
      apply forallb_Forall_iff in hl; eapply Forall_impl; [exact (Forall_and ih hl)|] end;
    cbn; intros ? [hx hx']; rewrite ?andb_true_iff in *;
    repeat match goal with h : _ /\ _ |- _ => destruct h end; repeat split; auto.
Qed.

Lemma refs_mkApps (P : kername -> Prop) f xs :
  Forall P (term_refs f) -> Forall P (flat_map term_refs xs) -> Forall P (term_refs (mkApps f xs)).
Proof.
  intros hf hxs. destruct xs as [|x xs]; [exact hf|]. destruct f; cbn [mkApps term_refs] in hf |- *;
    try (apply Forall_app_intro; assumption).
  apply Forall_app in hf as [h1 h2]. apply Forall_app_intro; [exact h1|]. rewrite flat_map_app.
  now apply Forall_app_intro.
Qed.

Lemma refs_flat_map_map (P : kername -> Prop) (g : term -> term) l :
  Forall (fun x => Forall P (term_refs x) -> Forall P (term_refs (g x))) l ->
  Forall P (flat_map term_refs l) -> Forall P (flat_map term_refs (map g l)).
Proof.
  intros h hl. apply (proj2 (Forall_flat_map _ _ _)). apply (proj1 (Forall_flat_map _ _ _)) in hl.
  apply Forall_map. eapply Forall_impl; [exact (Forall_and h hl)|]. intros x [hx hx']. now apply hx.
Qed.

Ltac refs_list :=
  apply (proj2 (Forall_flat_map _ _ _)); apply Forall_map;
  match goal with hl : Forall _ (flat_map _ ?l), ih : Forall _ ?l |- Forall _ ?l =>
    apply (proj1 (Forall_flat_map _ _ _)) in hl; eapply Forall_impl; [exact (Forall_and ih hl)|] end;
  cbn; intros ? [hx hx']; repeat match goal with h : _ /\ _ |- _ => destruct h end;
  repeat match goal with h : Forall _ (_ ++ _) |- _ => apply Forall_app in h as [? ?] end;
  repeat apply Forall_app_intro; auto.

Lemma refs_lift (P : kername -> Prop) t : forall n0 k0, Forall P (term_refs t) ->
  Forall P (term_refs (lift n0 k0 t)).
Proof.
  induction t using term_export_ind; intros n0 k0 h;
    cbn [term_refs lift map_predicate preturn map_branch bbody map_def dtype dbody] in h |- *; try easy;
    repeat match goal with h : Forall _ (_ ++ _) |- _ => apply Forall_app in h as [? ?] end;
    repeat (apply Forall_app_intro); auto; refs_list.
Qed.

Lemma refs_subst (P : kername -> Prop) t : forall s0 k0, Forall P (flat_map term_refs s0) ->
  Forall P (term_refs t) -> Forall P (term_refs (subst s0 k0 t)).
Proof.
  induction t using term_export_ind; intros s0 k0 hs h;
    cbn [term_refs subst map_predicate preturn map_branch bbody map_def dtype dbody] in h |- *; try easy;
    repeat match goal with h : Forall _ (_ ++ _) |- _ => apply Forall_app in h as [? ?] end;
    repeat (apply Forall_app_intro); auto.
  - destruct (Nat.leb k0 n); [|constructor]. destruct (nth_error s0 (n - k0)) eqn:e; [|constructor].
    apply refs_lift. apply (proj1 (Forall_flat_map _ _ _)) in hs. apply nth_error_In in e.
    exact (proj1 (Forall_forall _ _) hs _ e).
  - apply refs_mkApps; [now apply IHt|]. refs_list.
  - refs_list.
  - refs_list.
  - refs_list.
Qed.


Lemma rshb_abstract k t : forall d, rshb t = true -> rshb (abstract_self k d t) = true.
Proof.
  induction t using term_export_ind; intros d0 h; cbn [rshb abstract_self preturn bbody] in h |- *; try easy;
    rewrite ?andb_true_iff in h |- *;
    repeat match goal with h : _ /\ _ |- _ => destruct h end; repeat split; auto.
  - rewrite !andb_true_iff in h. destruct h as [[[h1 h2] h3] h4]. apply rshb_mkApps; [now apply IHt|].
    rewrite forallb_map; apply forallb_Forall_iff;
    match goal with hl : forallb _ ?l = true, ih : Forall _ ?l |- Forall _ ?l =>
      apply forallb_Forall_iff in hl; eapply Forall_impl; [exact (Forall_and ih hl)|] end;
    cbn; intros ? [hx hx']; auto.
  - destruct Kername.eqb; reflexivity.
  - rewrite forallb_map; apply forallb_Forall_iff;
    match goal with hl : forallb _ ?l = true, ih : Forall _ ?l |- Forall _ ?l =>
      apply forallb_Forall_iff in hl; eapply Forall_impl; [exact (Forall_and ih hl)|] end;
    cbn; intros ? [hx hx']; auto.
Qed.

Lemma refs_abstract (P : kername -> Prop) k t : forall d, Forall P (term_refs t) ->
  Forall P (term_refs (abstract_self k d t)).
Proof.
  induction t using term_export_ind; intros d0 h;
    cbn [term_refs abstract_self preturn bbody] in h |- *; try easy;
    repeat match goal with h : Forall _ (_ ++ _) |- _ => apply Forall_app in h as [? ?] end;
    repeat (apply Forall_app_intro); auto.
  - apply refs_mkApps; [now apply IHt|]. refs_list.
  - destruct Kername.eqb; [constructor|exact h].
  - refs_list.
Qed.

(** ** Projections

    [tr] writes the projection [XProj n k c] as a variable, which
    [projection_var] decodes as [step_annotate] does, applied to [c];
    [annotate] replaces it by the projection that [step_project] computes
    ([proj_form]): a primitive projection, or the elimination of a
    structure with one branch returning the field. *)

Definition projection_var (s : string) : option (string * N) :=
  if negb (String.prefix projection_prefix s) then None else
  match last_colon s 0 None with
  | None => None
  | Some split =>
    if Nat.ltb split 11 then None else
    match parse_decimal (String.substring (S split) (String.length s - split - 1) s) with
    | Some k => Some (String.substring 11 (split - 11) s, k)
    | None => None
    end
  end.

Lemma prefix_append a b : String.prefix a (a ++ b)%bs = true.
Proof. induction a as [|x a ih]; cbn; [reflexivity|]. now rewrite (Byte.byte_dec_lb eq_refl). Qed.

Lemma prefix_inv a b : String.prefix a b = true -> exists r, b = (a ++ r)%bs.
Proof.
  induction a as [|x a ih] in b |- *; cbn; [now exists b|]. destruct b as [|y b]; [discriminate|].
  destruct (Byte.eqb x y) eqn:e; [|discriminate]. apply Byte.byte_dec_bl in e as <-.
  intros h. destruct (ih b h) as [r ->]. now exists r.
Qed.

Lemma last_colon_append a b i best :
  last_colon (a ++ b)%bs i best = last_colon b (i + String.length a) (last_colon a i best).
Proof.
  induction a as [|x a ih] in i, best |- *; cbn [String.append last_colon String.length];
    [now rewrite Nat.add_0_r|].
  rewrite ih. now rewrite Nat.add_succ_r.
Qed.

Fixpoint no_colon (s : string) : bool :=
  match s with
  | String.EmptyString => true
  | String.String b s => negb (Byte.eqb b ":"%byte) && no_colon s
  end.

Lemma last_colon_none s i best : no_colon s = true -> last_colon s i best = best.
Proof.
  induction s as [|b s ih] in i, best |- *; cbn; [reflexivity|]. intros h. apply andb_prop in h as [h1 h2].
  apply negb_true_iff in h1. rewrite h1. exact (ih _ _ h2).
Qed.

Lemma no_colon_print_uint u : no_colon (print_uint u "") = true.
Proof. induction u; cbn [print_uint no_colon]; try exact IHu; reflexivity. Qed.

Lemma substring_append a b m : String.substring (String.length a) m (a ++ b)%bs = String.substring 0 m b.
Proof. induction a as [|x a ih]; cbn; [reflexivity|]. destruct m; exact ih. Qed.

Lemma substring_whole a b : String.substring 0 (String.length a) (a ++ b)%bs = a.
Proof. induction a as [|x a ih]; cbn; [now destruct b|]. now rewrite ih. Qed.

Lemma substring_self a : String.substring 0 (String.length a) a = a.
Proof. rewrite <- (append_nil a) at 2. apply substring_whole. Qed.

Lemma parse_decimal_value s : parse_decimal s = decimal_value s.
Proof.
  destruct s as [|b s]; [reflexivity|]. unfold parse_decimal, decimal_value. generalize 0%N.
  revert b. induction s as [|b' s ih]; intros b acc; cbn [parse_digits decimal_digits];
    unfold digit_value, is_digit; destruct (_ && _); try reflexivity; apply ih.
Qed.

(** Compatibility names for the binary decimal facts shared with canonicalization. *)
Ltac byte_lia := LeanNormProps.byte_lia.
Lemma decimal_digits_pos u p :
 decimal_digits (print_uint u "") (N.pos p) = Some (N.pos (Pos.of_uint_acc u p)).
Proof. apply LeanNormProps.decimal_digits_pos. Qed.
Lemma decimal_value_of_N k : decimal_value (string_of_N k) = Some k.
Proof. apply LeanNormProps.decimal_value_of_N. Qed.

Lemma projection_var_spec n k :
  projection_var (projection_prefix ^ render_name n ^ ":" ^ string_of_N k) = Some (render_name n, k).
Proof.
  unfold projection_var. rewrite prefix_append. cbn [negb].
  set (a := (projection_prefix ^ render_name n)%bs).
  assert (ha : String.length a = 11 + String.length (render_name n)) by (subst a;
    now rewrite ExportJson.length_app).
  replace (projection_prefix ^ render_name n ^ ":" ^ string_of_N k)%bs with ((a ++ ":") ++ string_of_N k)%bs
    by (subst a; now rewrite !append_assoc).
  rewrite last_colon_append, last_colon_append, last_colon_none by apply no_colon_print_uint.
  cbn [last_colon]. change (Byte.eqb ":"%byte ":"%byte) with true. cbv iota. rewrite Nat.add_0_l, ha.
  replace (Nat.ltb (11 + String.length (render_name n)) 11) with false by (symmetry; apply Nat.ltb_ge; lia).
  replace (S (11 + String.length (render_name n))) with (String.length (a ++ ":"))%bs
    by (rewrite ExportJson.length_app, ha; cbn; lia).
  replace (String.length ((a ++ ":") ++ string_of_N k)%bs - (11 + String.length (render_name n)) - 1)
    with (String.length (string_of_N k)) by (rewrite !ExportJson.length_app, ha; cbn [String.length]; lia).
  rewrite substring_append, substring_self.
  rewrite parse_decimal_value, decimal_value_of_N. f_equal. f_equal.
  replace (11 + String.length (render_name n) - 11) with (String.length (render_name n)) by lia.
  subst a. rewrite !append_assoc.
  change 11 with (String.length projection_prefix). rewrite substring_append. apply substring_whole.
Qed.

Fixpoint all_prop {A} (P : A -> Prop) (l : list A) : Prop :=
  match l with [] => True | x :: l => P x /\ all_prop P l end.

Lemma all_prop_Forall {A} (P : A -> Prop) l : all_prop P l <-> Forall P l.
Proof.
  induction l as [|x l ih]; cbn; [split; [constructor|easy]|].
  split; [intros [h1 h2]; constructor; [exact h1|now apply ih]|intros h; inversion h; subst; split;
    [easy|now apply ih]].
Qed.

(** What [tr] writes: plain terms, and projection variables applied to
    a structure and further arguments. *)
Fixpoint pplain (t : term) : Prop :=
  match t with
  | tRel _ | tSort _ | tConst _ _ | tInd _ _ | tConstruct _ _ _ | tNat _ _ => True
  | tApp f xs =>
    match f, xs with
    | tVar s, c :: rest => (exists n k, projection_var s = Some (render_name n, k)) /\ pplain c /\
        all_prop pplain rest
    | _, _ => isApp f = false /\ xs <> [] /\ pplain f /\ all_prop pplain xs
    end
  | tProd _ a b | tLambda _ a b => pplain a /\ pplain b
  | tLetIn _ v a b => pplain v /\ pplain a /\ pplain b
  | _ => False
  end.

Lemma pplain_tApp f xs : (forall s, f <> tVar s) ->
  pplain (tApp f xs) <-> isApp f = false /\ xs <> [] /\ pplain f /\ Forall pplain xs.
Proof.
  intros hf. rewrite <- all_prop_Forall.
  destruct f as [ | id |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | | ]; try reflexivity.
  now destruct (hf id).
Qed.

Lemma pplain_var s c rest : pplain (tApp (tVar s) (c :: rest)) <->
  (exists n k, projection_var s = Some (render_name n, k)) /\ pplain c /\ Forall pplain rest.
Proof. cbn [pplain]. now rewrite all_prop_Forall. Qed.

Lemma plain_pplain t : plainb t = true -> pplain t.
Proof.
  induction t using term_export_ind; cbn [plainb]; intros h; rewrite ?andb_true_iff in h; try discriminate;
    repeat match goal with h : _ /\ _ |- _ => destruct h end; try (cbn [pplain]; easy).
  rewrite pplain_tApp; [|intros s ->; discriminate].
  apply negb_true_iff in H0. split; [exact H0|]. split; [now destruct args; [discriminate|]|].
  split; [now apply IHt|]. apply Forall_forall. intros x hx. eapply Forall_forall in H; [|exact hx].
  apply H. eapply forallb_forall; eassumption.
Qed.

Lemma var_or_not g : (exists s, g = tVar s) \/ forall s, g <> tVar s.
Proof. destruct g; try (left; eexists; reflexivity); right; intros ? e; discriminate. Qed.

Lemma pplain_app f x : pplain f -> pplain x -> pplain (app f [x]).
Proof.
  intros hf hx. destruct (isApp f) eqn:ha.
  - destruct f as [| | | | | | | | g ys | | | | | | | | | | | | | ]; try discriminate. cbn [app mkApps].
    destruct (var_or_not g) as [[s ->]|hg].
    + destruct ys as [|c rest]; [destruct hf as (_ & h & _); congruence|].
      rewrite <- app_comm_cons, pplain_var. rewrite pplain_var in hf. destruct hf as (h1 & h2 & h3).
      split; [exact h1|]. split; [exact h2|]. apply Forall_app_intro; [exact h3|now constructor].
    + rewrite pplain_tApp in hf |- * by exact hg. destruct hf as (h1 & h2 & h3 & h4).
      split; [exact h1|]. split; [now destruct ys|]. split; [exact h3|].
      apply Forall_app_intro; [exact h4|now constructor].
  - assert (hg : forall s, f <> tVar s) by (intros s ->; destruct hf).
    rewrite app_not_app by (congruence || discriminate). rewrite pplain_tApp by exact hg.
    split; [exact ha|]. split; [congruence|]. split; [exact hf|now constructor].
Qed.

(** The forms of a projection [k] of [c], of the inductive [n]: the
    primitive projection, and the elimination with one branch.
    [pf_proj] does not record [proj_npars] (the read-back ignores it);
    [step_project_ok] could add [np = Env.ind_npars m]. *)
Inductive proj_form (n : lean_name) (k : nat) : term -> term -> Prop :=
| pf_proj m np c : is_quot_kn (kn n m) = false ->
    proj_form n k c (tProj {| proj_ind := ind (kn n m); proj_npars := np; proj_arg := k |} c)
| pf_case m ci p bctx c : ci_ind ci = ind (kn n m) -> is_quot_kn (kn n m) = false -> k < List.length bctx ->
    proj_form n k c (tCase ci p c [{| bcontext := bctx; bbody := tRel (List.length bctx - 1 - k) |}]).

Definition is_atom (t : term) : Prop :=
  match t with tRel _ | tSort _ | tConst _ _ | tInd _ _ | tConstruct _ _ _ | tNat _ _ => True | _ => False end.

(** [ann t T]: [T] is an annotation of what [tr] writes [t]: the same up
    to relevances, the projections replaced by their forms. *)
Inductive ann : term -> term -> Prop :=
| ann_atom t : is_atom t -> ann t t
| ann_app f xs f' xs' : ann f f' -> Forall2 ann xs xs' -> isApp f' = false -> xs' <> [] ->
    ann (tApp f xs) (tApp f' xs')
| ann_prod na a b na' a' b' : erase_aname na' = erase_aname na -> ann a a' -> ann b b' ->
    ann (tProd na a b) (tProd na' a' b')
| ann_lam na a b na' a' b' : erase_aname na' = erase_aname na -> ann a a' -> ann b b' ->
    ann (tLambda na a b) (tLambda na' a' b')
| ann_let na v a b na' v' a' b' : erase_aname na' = erase_aname na -> ann v v' -> ann a a' -> ann b b' ->
    ann (tLetIn na v a b) (tLetIn na' v' a' b')
| ann_proj s n k c rest c' P rest' : projection_var s = Some (render_name n, k) -> ann c c' ->
    proj_form n (N.to_nat k) c' P -> Forall2 ann rest rest' ->
    ann (tApp (tVar s) (c :: rest)) (mkApps P rest').

Section AnnInd.
Variable Q : term -> term -> Prop.
Hypothesis Hatom : forall t, is_atom t -> Q t t.
Hypothesis Happ : forall f xs f' xs', ann f f' -> Q f f' -> Forall2 ann xs xs' -> Forall2 Q xs xs' ->
  isApp f' = false -> xs' <> [] -> Q (tApp f xs) (tApp f' xs').
Hypothesis Hprod : forall na a b na' a' b', erase_aname na' = erase_aname na -> ann a a' -> Q a a' ->
  ann b b' -> Q b b' -> Q (tProd na a b) (tProd na' a' b').
Hypothesis Hlam : forall na a b na' a' b', erase_aname na' = erase_aname na -> ann a a' -> Q a a' ->
  ann b b' -> Q b b' -> Q (tLambda na a b) (tLambda na' a' b').
Hypothesis Hlet : forall na v a b na' v' a' b', erase_aname na' = erase_aname na -> ann v v' -> Q v v' ->
  ann a a' -> Q a a' -> ann b b' -> Q b b' -> Q (tLetIn na v a b) (tLetIn na' v' a' b').
Hypothesis Hproj : forall s n k c rest c' P rest', projection_var s = Some (render_name n, k) ->
  ann c c' -> Q c c' -> proj_form n (N.to_nat k) c' P -> Forall2 ann rest rest' -> Forall2 Q rest rest' ->
  Q (tApp (tVar s) (c :: rest)) (mkApps P rest').

Fixpoint ann_ind' t T (h : ann t T) {struct h} : Q t T :=
  let fix go l l' (hl : Forall2 ann l l') {struct hl} : Forall2 Q l l' :=
    match hl in Forall2 _ l l' return Forall2 Q l l' with
    | Forall2_nil => Forall2_nil _
    | @Forall2_cons _ _ _ x y l l' hxy hl => Forall2_cons x y (ann_ind' x y hxy) (go l l' hl)
    end in
  match h in ann t T return Q t T with
  | ann_atom t ha => Hatom t ha
  | ann_app f xs f' xs' hf hxs ha hne => Happ f xs f' xs' hf (ann_ind' f f' hf) hxs (go xs xs' hxs) ha hne
  | ann_prod na a b na' a' b' e ha hb => Hprod na a b na' a' b' e ha (ann_ind' a a' ha) hb (ann_ind' b b' hb)
  | ann_lam na a b na' a' b' e ha hb => Hlam na a b na' a' b' e ha (ann_ind' a a' ha) hb (ann_ind' b b' hb)
  | ann_let na v a b na' v' a' b' e hv ha hb =>
    Hlet na v a b na' v' a' b' e hv (ann_ind' v v' hv) ha (ann_ind' a a' ha) hb (ann_ind' b b' hb)
  | ann_proj s n k c rest c' P rest' hs hc hP hr =>
    Hproj s n k c rest c' P rest' hs hc (ann_ind' c c' hc) hP hr (go rest rest' hr)
  end.

End AnnInd.

Lemma proj_form_not_app n k c P : proj_form n k c P -> isApp P = false.
Proof. now destruct 1. Qed.

Lemma ann_isApp t T : ann t T -> isApp t = false -> isApp T = false.
Proof. destruct 1; cbn [isApp]; easy. Qed.

Lemma rshb_proj_form n k c P : proj_form n k c P -> rshb c = true -> rshb P = true.
Proof. destruct 1; cbn; intros h; now rewrite h. Qed.

Lemma f2_rshb (xs ys : list term) : Forall2 (fun _ y => rshb y = true) xs ys -> forallb rshb ys = true.
Proof. induction 1 as [|x y l l' h _ ih]; [reflexivity|]. cbn. now rewrite h, ih. Qed.

Lemma ann_rshb t T : ann t T -> rshb T = true.
Proof.
  revert t T. apply (ann_ind' (fun t T => rshb T = true)).
  - intros t ht. destruct t; destruct ht; reflexivity.
  - intros f xs f' xs' _ hf hxs ihxs ha hne. cbn [rshb]. rewrite ha, hf.
    destruct xs' as [|y ys]; [congruence|].
    cbn [negb is_nil andb]. exact (f2_rshb _ _ ihxs).
  - intros. cbn. now rewrite H1, H3.
  - intros. cbn. now rewrite H1, H3.
  - intros. cbn. now rewrite H1, H3, H5.
  - intros s n k c rest c' P rest' _ _ hc hP _ ihr. pose proof (rshb_proj_form _ _ _ _ hP hc) as hp.
    destruct rest' as [|r rest']; [exact hp|]. pose proof (proj_form_not_app _ _ _ _ hP) as hna.
    rewrite app_not_app by (congruence || discriminate). cbn [rshb]. rewrite hna, hp. cbn [negb is_nil andb].
    exact (f2_rshb _ _ ihr).
Qed.

Lemma term_refs_mkApps_not f l : isApp f = false ->
  term_refs (mkApps f l) = term_refs f ++ flat_map term_refs l.
Proof. intros h. destruct l; [now rewrite app_nil_r|]. now destruct f. Qed.

Lemma f2_refs xs ys : Forall2 (fun x y => term_refs y = term_refs x) xs ys ->
  flat_map term_refs ys = flat_map term_refs xs.
Proof. induction 1 as [|x y l l' h _ ih]; [reflexivity|]. cbn. now rewrite h, ih. Qed.

(** An annotation has the references of the translation. *)
Lemma ann_refs t T : ann t T -> term_refs T = term_refs t.
Proof.
  revert t T. apply (ann_ind' (fun t T => term_refs T = term_refs t)); intros; cbn [term_refs];
    try reflexivity; try congruence.
  - now rewrite H0, (f2_refs _ _ H2).
  - rewrite term_refs_mkApps_not by exact (proj_form_not_app _ _ _ _ H2). rewrite (f2_refs _ _ H4).
    cbn [flat_map]. rewrite app_assoc. f_equal.
    destruct H2; cbn [term_refs flat_map bbody]; rewrite ?app_nil_r; exact H1.
Qed.

Lemma erd_atom_inv t T : is_atom t -> erd T = t -> T = t.
Proof. intros ha. destruct t; try contradiction; destruct T; cbn; intros e; try discriminate e; exact e. Qed.

Lemma erd_app_inv T f xs : rshb T = true -> erd T = tApp f xs ->
  exists f' xs', T = tApp f' xs' /\ erd f' = f /\ map erd xs' = xs /\ isApp f' = false /\ xs' <> [] /\
    rshb f' = true /\ forallb rshb xs' = true.
Proof.
  destruct T; cbn [erd rshb]; intros hr e; try discriminate e. injection e as <- <-.
  rewrite !andb_true_iff in hr. destruct hr as [[[h1 h2] h3] h4]. exists T, args.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [now apply negb_true_iff|].
  split; [now destruct args|]. now split.
Qed.

Lemma f2_erd (Q : term -> term -> Prop) xs xs' ys :
  Forall2 (fun x y => forall y', rshb y' = true -> erd y' = erd y -> Q x y') xs xs' ->
  map erd ys = map erd xs' -> forallb rshb ys = true -> Forall2 Q xs ys.
Proof.
  intros h. revert ys.
  induction h as [|x y l l' hxy _ ih]; intros ys e hr; destruct ys as [|y' ys]; try discriminate e;
    [constructor|]. cbn in e, hr. injection e as e1 e2. apply andb_prop in hr as [hr1 hr2].
  constructor; [exact (hxy y' hr1 e1)|exact (ih ys e2 hr2)].
Qed.

Lemma proj_form_erd n k c P P' : proj_form n k c P -> rshb P' = true -> erd P' = erd P ->
  exists c', proj_form n k c' P' /\ rshb c' = true /\ erd c' = erd c.
Proof.
  destruct 1 as [m np c hq|m ci p bctx c hci hq hk]; destruct P'; cbn [erd rshb]; intros hr e;
    try discriminate e.
  - injection e as e1 e2. subst proj. exists P'. split; [now constructor|]. now split.
  - injection e as e1 e2 e3 e6. apply andb_prop in hr as [hr1 hr2].
    destruct branches as [|[bctx' body] [|]]; try discriminate e6. injection e6 as e4 e5.
    destruct body; try discriminate e5. injection e5 as e5.
    assert (hl : List.length bctx' = List.length bctx) by (rewrite <- (length_map erase_aname bctx'), e4;
      apply length_map).
    exists P'. split; [|now split]. rewrite e5, <- hl. apply (pf_case n k m); [congruence|exact hq|lia].
Qed.

(** [ann] is up to what [annotate] computes. *)
Lemma ann_erd t T : ann t T -> forall T', rshb T' = true -> erd T' = erd T -> ann t T'.
Proof.
  revert t T. apply (ann_ind' (fun t T => forall T', rshb T' = true -> erd T' = erd T -> ann t T')).
  - intros t ht T' _ e. replace (erd t) with t in e by (destruct t; destruct ht; reflexivity).
    rewrite (erd_atom_inv _ _ ht e). now constructor.
  - intros f xs f' xs' _ ihf _ ihxs _ _ T' hr e. cbn [erd] in e.
    destruct (erd_app_inv _ _ _ hr e) as (f'' & xs'' & -> & e1 & e2 & h1 & h2 & h3 & h4).
    constructor; [exact (ihf f'' h3 e1)| |exact h1|exact h2]. exact (f2_erd _ _ _ _ ihxs e2 h4).
  - intros na a b na' a' b' e0 _ iha _ ihb T' hr e. destruct T'; cbn [erd rshb] in e, hr; try discriminate e.
    injection e as e1 e2 e3. apply andb_prop in hr as [hr1 hr2].
    apply ann_prod; [unfold erase_aname in *; congruence|now apply iha|now apply ihb].
  - intros na a b na' a' b' e0 _ iha _ ihb T' hr e. destruct T'; cbn [erd rshb] in e, hr; try discriminate e.
    injection e as e1 e2 e3. apply andb_prop in hr as [hr1 hr2].
    apply ann_lam; [unfold erase_aname in *; congruence|now apply iha|now apply ihb].
  - intros na v a b na' v' a' b' e0 _ ihv _ iha _ ihb T' hr e. destruct T'; cbn [erd rshb] in e, hr;
      try discriminate e.
    injection e as e1 e2 e3 e4. rewrite !andb_true_iff in hr. destruct hr as [[hr1 hr2] hr3].
    apply ann_let; [unfold erase_aname in *; congruence|now apply ihv|now apply iha|now apply ihb].
  - intros s n k c rest c' P rest' hs _ ihc hP _ ihr T' hr e.
    pose proof (proj_form_not_app _ _ _ _ hP) as hna.
    destruct rest' as [|r0 rest'].
    + destruct (proj_form_erd _ _ _ _ _ hP hr e) as (c'' & hP' & hr' & he').
      inversion ihr; subst. change T' with (mkApps T' []).
      apply (ann_proj s n k c [] c'' T' []); [exact hs|exact (ihc c'' hr' he')|exact hP'|constructor].
    + rewrite app_not_app in e by (congruence || discriminate). cbn [erd] in e.
      destruct (erd_app_inv _ _ _ hr e) as (P'' & xs'' & -> & e1 & e2 & h1 & h2 & h3 & h4).
      destruct (proj_form_erd _ _ _ _ _ hP h3 e1) as (c'' & hP' & hr' & he').
      rewrite <- (app_not_app P'' xs'' h1 h2).
      apply (ann_proj s n k c rest c'' P'' xs''); [exact hs|exact (ihc c'' hr' he')|exact hP'|].
      exact (f2_erd _ _ _ _ ihr e2 h4).
Qed.

Lemma ann_refl t : plainb t = true -> ann t t.
Proof.
  induction t using term_export_ind; cbn [plainb]; intros h; rewrite ?andb_true_iff in h; try discriminate;
    repeat match goal with h : _ /\ _ |- _ => destruct h end; try (apply ann_atom; exact I).
  1-3: first [apply ann_prod; auto|apply ann_lam; auto|apply ann_let; auto].
  apply ann_app; [auto| |now apply negb_true_iff|now destruct args].
  clear -H H1. induction H as [|x l hx _ ih]; [constructor|]. cbn in H1. apply andb_prop in H1 as [h1 h2].
  constructor; [exact (hx h1)|exact (ih h2)].
Qed.

Lemma annotation_fixed_plain t : annotation_fixed t = true -> plainb t = true.
Proof.
  induction t using term_export_ind; cbn [annotation_fixed plainb]; intros h; try discriminate; try reflexivity.
  destruct args as [|x args]; [destruct t; discriminate|].
  assert (h' : isApp t = false /\ annotation_fixed t && forallb annotation_fixed (x :: args) = true)
    by (destruct t; try discriminate; (split; [reflexivity|exact h])).
  destruct h' as [h1 h2]. apply andb_prop in h2 as [h2 h3]. rewrite h1, (IHt h2). cbn [negb is_nil andb].
  clear -H h3. induction H as [|y l hy _ ih]; [reflexivity|]. cbn [forallb] in h3 |- *.
  apply andb_prop in h3 as [h3 h4]. now rewrite (hy h3), (ih h4).
Qed.

Lemma ann_fixed t : annotation_fixed t = true -> ann t t.
Proof. intros h. apply ann_refl, annotation_fixed_plain, h. Qed.

(** On plain terms, [ann] is equality up to what [annotate] computes. *)
Lemma ann_of_erd t T : plainb t = true -> rshb T = true -> erd T = erd t -> ann t T.
Proof. intros hp hr e. exact (ann_erd t t (ann_refl t hp) T hr e). Qed.

Lemma ann_erd_plain t T : ann t T -> plainb t = true -> erd T = erd t.
Proof.
  revert t T. apply (ann_ind' (fun t T => plainb t = true -> erd T = erd t)); cbn [plainb erd].
  - reflexivity.
  - intros f xs f' xs' _ ihf _ ihxs _ _ h. rewrite !andb_true_iff in h. destruct h as [[[_ _] h1] h2].
    rewrite (ihf h1). f_equal. clear -ihxs h2. induction ihxs as [|x y l l' hxy _ ih]; [reflexivity|].
    cbn in h2 |- *. apply andb_prop in h2 as [h3 h4]. now rewrite (hxy h3), (ih h4).
  - intros na a b na' a' b' e _ iha _ ihb h. apply andb_prop in h as [h1 h2].
    now rewrite e, (iha h1), (ihb h2).
  - intros na a b na' a' b' e _ iha _ ihb h. apply andb_prop in h as [h1 h2].
    now rewrite e, (iha h1), (ihb h2).
  - intros na v a b na' v' a' b' e _ ihv _ iha _ ihb h. rewrite !andb_true_iff in h.
    destruct h as [[h1 h2] h3].
    now rewrite e, (ihv h1), (iha h2), (ihb h3).
  - intros. rewrite !andb_false_r in H5. discriminate.
Qed.

Lemma ann_plain_inv t T : plainb t = true -> ann t T -> plainb T = true /\
  erase_relevance T = erase_relevance t.
Proof. intros hp ha. exact (ann_plain t T (ann_rshb _ _ ha) (ann_erd_plain _ _ ha hp) hp). Qed.

Lemma Forall2_app_inv_l' {A B} (R : A -> B -> Prop) l1 l2 l' : Forall2 R (l1 ++ l2) l' ->
  exists l1' l2', l' = l1' ++ l2' /\ Forall2 R l1 l1' /\ Forall2 R l2 l2'.
Proof.
  induction l1 as [|x l1 ih] in l' |- *; cbn; intros h; [now exists [], l'|].
  inversion h as [|? y ? l'' hxy hl]; subst.
  destruct (ih _ hl) as (l1' & l2' & -> & h1 & h2). exists (y :: l1'), l2'. split; [reflexivity|]. now split.
Qed.

Lemma ann_var_inv s T : ~ ann (tVar s) T.
Proof. intros h. inversion h as [t ht| | | | |]; subst. destruct ht. Qed.

Lemma ann_tApp_inv f xs T : ann (tApp f xs) T ->
  (exists f' xs', T = tApp f' xs' /\ ann f f' /\ Forall2 ann xs xs' /\ isApp f' = false /\ xs' <> []) \/
  (exists s n k c rest c' P rest', f = tVar s /\ xs = c :: rest /\
    projection_var s = Some (render_name n, k) /\
     ann c c' /\ proj_form n (N.to_nat k) c' P /\ Forall2 ann rest rest' /\ T = mkApps P rest').
Proof.
  intros h. inversion h; subst; [destruct H| |].
  - left. now exists f', xs'.
  - right. now exists s, n, k, c, rest, c', P, rest'.
Qed.

Ltac ann_inv h := inversion h; subst; try match goal with a : is_atom _ |- _ => destruct a end.

Lemma ann_prod_inv na a b T : ann (tProd na a b) T ->
  exists na' a' b', T = tProd na' a' b' /\ erase_aname na' = erase_aname na /\ ann a a' /\ ann b b'.
Proof. intros h. ann_inv h. now exists na', a', b'. Qed.

Lemma ann_lam_inv na a b T : ann (tLambda na a b) T ->
  exists na' a' b', T = tLambda na' a' b' /\ erase_aname na' = erase_aname na /\ ann a a' /\ ann b b'.
Proof. intros h. ann_inv h. now exists na', a', b'. Qed.

Lemma ann_let_inv na v a b T : ann (tLetIn na v a b) T ->
  exists na' v' a' b', T = tLetIn na' v' a' b' /\ erase_aname na' = erase_aname na /\ ann v v' /\ ann a a' /\
    ann b b'.
Proof. intros h. ann_inv h. now exists na', v', a', b'. Qed.

(** An annotation of a projection, not applied further. *)
Lemma ann_proj_inv s c T : ann (tApp (tVar s) [c]) T ->
  exists n k c', projection_var s = Some (render_name n, k) /\ ann c c' /\ proj_form n (N.to_nat k) c' T.
Proof.
  intros h. apply ann_tApp_inv in h as
    [(f' & _ & _ & hf & _)|(s' & n & k & c0 & rest & c' & P & rest' & e1 & e2 &
    hs & hc & hP & hr & ->)]; [exfalso; exact (ann_var_inv _ _ hf)|].
  injection e1 as <-. injection e2 as <- <-. inversion hr; subst. now exists n, k, c'.
Qed.

(** An annotation of an application to one more argument. *)
Lemma ann_app1_inv tf ta T : pplain tf -> ann (app tf [ta]) T ->
  exists Tf Ta, ann tf Tf /\ ann ta Ta /\ T = mkApps Tf [Ta].
Proof.
  intros hq h. destruct (isApp tf) eqn:ha.
  - destruct tf as [| | | | | | | | g ys | | | | | | | | | | | | | ]; try discriminate. cbn [app mkApps] in h.
    apply ann_tApp_inv in h as [(f' & xs' & -> & hf & hxs & hnf & hne)|
      (s & n & k & c & rest & c' & P & rest' & -> & e & hs & hc & hP & hr & ->)].
    + destruct (var_or_not g) as [[s ->]|hg]; [exfalso; exact (ann_var_inv _ _ hf)|].
      destruct (Forall2_app_inv_l' _ _ _ _ hxs) as (l1 & l2 & -> & h1 & h2).
      inversion h2 as [|? ta' ? ? hta hnil]; subst. inversion hnil; subst.
      rewrite pplain_tApp in hq by exact hg. destruct hq as (_ & hne' & _).
      assert (hl1 : l1 <> []) by (intros ->; inversion h1; congruence).
      exists (tApp f' l1), ta'. split; [now apply ann_app|]. split; [exact hta|].
      destruct l1; [congruence|]. reflexivity.
    + destruct ys as [|c0 ys]; [destruct hq as (_ & hne & _); congruence|]. injection e as <- <-.
      destruct (Forall2_app_inv_l' _ _ _ _ hr) as (l1 & l2 & -> & h1 & h2).
      inversion h2 as [|? ta' ? ? hta hnil]; subst. inversion hnil; subst.
      exists (mkApps P l1), ta'. split; [now apply (ann_proj s n k c0 ys c' P l1)|]. split; [exact hta|].
      pose proof (proj_form_not_app _ _ _ _ hP) as hna. destruct l1; [reflexivity|].
      destruct P; try discriminate hna; reflexivity.
  - assert (hg : forall s, tf <> tVar s) by (intros s ->; destruct hq).
    rewrite app_not_app in h by (congruence || discriminate).
    apply ann_tApp_inv in h as
      [(f' & xs' & -> & hf & hxs & hnf & hne)|(s & _ & _ & _ & _ & _ & _ & _ & e & _)];
      [|exact (False_ind _ (hg s e))].
    inversion hxs as [|? ta' ? ? hta hnil]; subst. inversion hnil; subst.
    exists f', ta'. split; [exact hf|]. split; [exact hta|]. now rewrite app_not_app.
Qed.

(** The declarations of inductive types of a global environment are of
    the input's kernel names. *)
Definition genv_ok (g : genv) : Prop :=
  forall k mb, KernameMap.find k g = Some (Env.InductiveDecl mb) -> exists n m, k = kn n m /\ is_quot_kn k = false.

Lemma render_prefix_inj n n' s : String.prefix (render_name n ^ "@") (render_name n' ^ "@" ^ s) = true ->
  n = n'.
Proof.
  intros h. apply prefix_inv in h as [r e]. rewrite append_assoc in e. cbn [String.append] in e.
  assert (hl : forall n, S (S (List.length n)) <= String.length (render_name n)).
  { intros n0. rewrite render_name_eq, !ExportJson.length_app. cbn [String.length].
    pose proof (length_concat_render n0). lia. }
  assert (hX : forall X n0 r0, (render_name n0 ++ r0)%bs = X -> parse_value X X = Some (name_json n0, r0)).
  { intros X n0 r0 e0. subst X. apply parse_render_name. specialize (hl n0). rewrite ExportJson.length_app.
    lia. }
  pose proof (hX _ n' (String.String "@" s) eq_refl) as h1. rewrite e in h1.
  rewrite (hX _ n (String.String "@" r) eq_refl) in h1.
  assert (hj : name_json n = name_json n') by congruence. apply (f_equal lean_name_of_json) in hj.
  rewrite !lean_name_of_name_json in hj. congruence.
Qed.

(** The calls without a precondition. *)
Definition pure_call (c : call) : Prop :=
  match c with CWhnf _ _ | CInfer _ _ _ | CAnnotate _ _ _ | CProject _ _ _ _ => True | _ => False end.

(** [owp_triv], the calls discharged by [hpure]. *)
Ltac owp_triv_pure hpure :=
  repeat first
    [ progress (unfold whnf, infer, annotate, project, mlift, mret, mreject, mdecline, annotate_name, sort_of,
        whnf_equality_case, idecl, lookup, mlist_init in * )
    | match goal with
      | |- owp (mbind _ _) _ => apply owp_mbind_gen
      | |- owp (orec_bind _ _) _ => apply owp_bind
      | |- owp (is_sprop_of ?g ?ctx ?a) _ => unfold is_sprop_of; destruct (infer_sprop g ctx 0 a)
      | |- owp (apply_type _ _ _) _ => apply owp_apply_type_any; [intros; apply hpure; exact I|intros]
      | |- owp (mmap _ _) _ => apply owp_mmap_any; [intros ?|intros ?]
      | |- owp (mmap2 _ _ _) _ => apply owp_mmap2_any; [intros ? ?|intros ?]
      | |- owp (mlist_init_aux _ _ _) _ => apply owp_mlist_init_any; [intros ?|intros ?]
      | |- owp (o_ret _) _ => cbn [owp]
      | |- owp (o_rec _ _) _ => cbn [owp]; split; [apply hpure; exact I|intros ? ?]
      | |- owp (match ?x with _ => _ end) _ => destruct x
      | |- owp (if ?x then _ else _) _ => destruct x
      | |- owp (let '(_, _) := ?x in _) _ => destruct x
      | |- okQ _ ?r => destruct r; cbn [okQ]
      | |- match ?r with IOk _ => _ | IReject _ => _ | IDecline _ => _ end => destruct r
      | |- True => exact I
      | |- _ /\ _ => split
      | |- _ => solve [apply hpure; exact I]
      | |- forall _, _ => intros
      end ].

Section Pure.
Context {pre : call -> Prop} {post : forall c, cret c -> Prop}.
Hypothesis hpure : forall c, pure_call c -> pre c.

Lemma owp_whnf_any g t : @owp pre post _ (step_whnf g t) (fun _ => True).
Proof. unfold step_whnf; destruct t; owp_triv_pure hpure. Qed.

Lemma owp_infer_any g ctx t : @owp pre post _ (step_infer g ctx t) (fun _ => True).
Proof. unfold step_infer; destruct t; owp_triv_pure hpure. Qed.

Lemma owp_project_any g ctx k t : @owp pre post _ (step_project g ctx k t) (fun _ => True).
Proof. unfold step_project; owp_triv_pure hpure. Qed.

Lemma owp_annotate_any g ctx t : @owp pre post _ (step_annotate g ctx t) (fun _ => True).
Proof. unfold step_annotate; destruct (annotation_fixed t); [owp_triv_pure hpure|]; destruct t; owp_triv_pure hpure. Qed.

End Pure.

(** The calls of the weak-head evaluation and of the type inference. *)
Definition iw_call (c : call) : Prop := match c with CWhnf _ _ | CInfer _ _ _ => True | _ => False end.

Section PureIW.
Context {pre : call -> Prop} {post : forall c, cret c -> Prop}.
Hypothesis hpure : forall c, iw_call c -> pre c.

Lemma owp_whnf_iw g t : @owp pre post _ (step_whnf g t) (fun _ => True).
Proof. unfold step_whnf; destruct t; owp_triv_pure hpure. Qed.

Lemma owp_infer_iw g ctx t : @owp pre post _ (step_infer g ctx t) (fun _ => True).
Proof. unfold step_infer; destruct t; owp_triv_pure hpure. Qed.

End PureIW.

(** ** The symbol table *)

Lemma in_combine_seq {A} (l : list A) n j c :
  In (j, c) (combine (seq n (List.length l)) l) -> n <= j /\ nth_error l (j - n) = Some c.
Proof.
  induction l as [|x l ih] in n |- *; cbn; [easy|]. intros [[= -> ->]|h].
  - now rewrite Nat.sub_diag.
  - destruct (ih (S n) h) as [h1 h2]. split; [lia|]. replace (j - n) with (S (j - S n)) by lia. exact h2.
Qed.

Lemma symbol_table_find ds k s :
  KernameMap.find k (symbol_table ds) = Some s ->
  match s with
  | SymC c => In (XDConst c) ds /\ k = name_key (xc_name c)
  | SymQ q => In (XDQuot q) ds /\ k = name_key (xq_name q)
  | SymI i => In (XDInd i) ds /\ k = name_key (xi_name i)
  | SymK i j => In (XDInd i) ds /\ exists c, nth_error (xi_ctors i) j = Some c /\ k = name_key (xk_name c)
  | SymR i r => In (XDInd i) ds /\ In r (xi_recs i) /\ k = name_key (xrec_name r)
  end.
Proof.
  unfold symbol_table. revert k s.
  apply (fold_inv _ (fun m => forall k s, KernameMap.find k m = Some s -> match s with
    | SymC c => In (XDConst c) ds /\ k = name_key (xc_name c)
    | SymQ q => In (XDQuot q) ds /\ k = name_key (xq_name q)
    | SymI i => In (XDInd i) ds /\ k = name_key (xi_name i)
    | SymK i j => In (XDInd i) ds /\ exists c, nth_error (xi_ctors i) j = Some c /\ k = name_key (xk_name c)
    | SymR i r => In (XDInd i) ds /\ In r (xi_recs i) /\ k = name_key (xrec_name r)
    end)).
  - intros k s h. now apply find_empty in h.
  - intros m d hd ih k s h. destruct d as [c|i|q].
    + apply find_add in h as [[-> ->]|h]; [now split|exact (ih k s h)].
    + revert k s h. apply (fold_inv (fun m r => KernameMap.add (name_key (xrec_name r)) (SymR i r) m)
        (fun m => forall k s, KernameMap.find k m = Some s -> _)).
      * apply (fold_inv _ (fun m => forall k s, KernameMap.find k m = Some s -> _)).
        -- intros k s h. apply find_add in h as [[-> ->]|h]; [now split|exact (ih k s h)].
        -- intros m' [j c] hjc ih' k s h. apply find_add in h as [[-> ->]|h]; [|exact (ih' k s h)].
           split; [exact hd|]. exists c. split; [|reflexivity].
           apply in_combine_seq in hjc as [_ hj]. now rewrite Nat.sub_0_r in hj.
      * intros m' r hr ih' k s h. apply find_add in h as [[-> ->]|h]; [now repeat split|exact (ih' k s h)].
    + apply find_add in h as [[-> ->]|h]; [now split|exact (ih k s h)].
Qed.

(** ** Names of a file *)

Lemma kn_inj n n' m m' : kn n m = kn n' m' -> n = n' /\ m = m'.
Proof.
  intros e. pose proof (decode_kn_kn n m) as h. rewrite e, decode_kn_kn in h. now injection h as -> ->.
Qed.

Lemma flat_map_nodup_same {A B C} (f : A -> list B) (g : B -> C) l a b x y :
  NoDup (map g (flat_map f l)) -> In a l -> In b l -> In x (f a) -> In y (f b) -> g x = g y -> a = b.
Proof.
  induction l as [|c l ih]; [intros _ []|]. cbn [flat_map]. rewrite map_app. intros hnd ha hb hx hy e.
  apply LeanNormProps.NoDup_app_inv in hnd as (hnd1 & hnd2 & hdis).
  destruct ha as [<-|ha], hb as [<-|hb]; [reflexivity| | |exact (ih hnd2 ha hb hx hy e)].
  - exfalso. apply (hdis (g x)); [now apply in_map|]. rewrite e. apply in_map, in_flat_map. now exists b.
  - exfalso. apply (hdis (g y)); [now apply in_map|]. rewrite <- e. apply in_map, in_flat_map. now exists a.
Qed.

(** A constructor is not named like a declaration. *)
Lemma ctor_not_decl ds d i c :
  NoDup (map name_key (all_names ds)) -> In d ds -> In (XDInd i) ds -> In c (xi_ctors i) ->
  name_key (xk_name c) <> name_key (xdecl_name d).
Proof.
  rewrite LeanNormProps.all_names_flat. intros hnd hd hi hc e.
  assert (hx : In (xdecl_name d) (LeanNormProps.names_of d)) by (destruct d; now left).
  assert (hy : In (xk_name c) (LeanNormProps.names_of (XDInd i))) by (right; apply in_app_iff; left;
    now apply in_map).
  pose proof (flat_map_nodup_same _ _ _ _ _ _ _ hnd hi hd hy hx e) as <-.
  pose proof (LeanNormProps.NoDup_flat_map_in name_key LeanNormProps.names_of ds (XDInd i) hnd hi) as hnd'.
  cbn [LeanNormProps.names_of xdecl_name map] in hnd'. inversion hnd' as [|? ? hn _]; subst. apply hn.
  cbn [xdecl_name] in e. rewrite <- e, map_app. apply in_app_iff. left. rewrite map_map.
  now apply (in_map (fun x => name_key (xk_name x))).
Qed.


(** *** The body of a recursor *)

(** The eta-record fields: the projections of the major premise. *)
Definition eta_projs (ii : inductive) (npars nf : nat) : list term :=
  list_init nf (fun j => tProj {| proj_ind := ii; proj_npars := npars; proj_arg := j |} (rel 0)).

(** The three forms of [rec_body]. *)
Lemma rec_body_spec env i r k ii mb b ty ds total prefix ni p brs B0 :
  rec_body env i r k ii mb b ty ds total prefix ni p brs = IOk B0 ->
  exists Y own, instance_of (map snd env) = IOk own /\
    B0 = (if xi_recursive i then tFix [{| dname := binder (xrec_name r); dtype := ty;
             dbody := abstract_self k 0 (lift0 1 (lambdas ds Y));
               rarg := total - 1 |}] 0 else lambdas ds Y) /\
    (xi_recursive i = true -> bad_self_reference k own (lift0 1 (lambdas ds Y)) = false) /\
    ((exists cd br rest, Env.ind_ctors b = [cd] /\ Env.ind_indices b = [] /\ brs = br :: rest /\
       Y = subst0 (List.rev (eta_projs ii (Env.ind_npars mb) (List.length (Env.cstr_args cd)))) (bbody br)) \/
     (exists cd br fs, Env.ind_ctors b = [cd] /\ brs = [br] /\
       LeanBack.indexed_fields cd (List.length (Env.cstr_args cd)) prefix total ni = Some fs /\
       Y = subst0 (List.rev fs) (bbody br)) \/
     Y = tCase {| ci_ind := ii; ci_npar := Env.ind_npars mb; ci_relevance := Relevant |} p (rel 0) brs).
Proof.
  unfold rec_body, recursor_eta_record.
  set (eta := match Env.ind_ctors b, Env.ind_indices b with
    | [cd], [] => Nat.eqb (List.length (Env.ind_projs b)) (List.length (Env.cstr_args cd)) | _,
      _ => false end).
  match goal with |- ibind ?e _ = _ -> _ => destruct e as [ofs| |] eqn:hofs; cbn [ibind];
    [|discriminate|discriminate] end.
  match goal with |- ibind ?e _ = _ -> _ => destruct e as [body| |] eqn:hbody; cbn [ibind];
    [|discriminate|discriminate] end.
  destruct (instance_of (map snd env)) as [own| |] eqn:hown; cbn [ibind]; [|discriminate|discriminate].
  assert (hY : exists Y, body = lambdas ds Y /\
    ((exists cd br rest, Env.ind_ctors b = [cd] /\ Env.ind_indices b = [] /\ brs = br :: rest /\
       Y = subst0 (List.rev (eta_projs ii (Env.ind_npars mb) (List.length (Env.cstr_args cd)))) (bbody br)) \/
     (exists cd br fs, Env.ind_ctors b = [cd] /\ brs = [br] /\
       LeanBack.indexed_fields cd (List.length (Env.cstr_args cd)) prefix total ni = Some fs /\
       Y = subst0 (List.rev fs) (bbody br)) \/
     Y = tCase {| ci_ind := ii; ci_npar := Env.ind_npars mb; ci_relevance := Relevant |} p (rel 0) brs)).
  { destruct eta eqn:heta.
    - unfold eta in heta. destruct (Env.ind_ctors b) as [|cd [|cd' l]] eqn:hc; try discriminate.
      destruct (Env.ind_indices b) eqn:hix; try discriminate. cbn [hd_i ibind] in hbody.
      destruct brs as [|br rest]; cbn [hd_i ibind] in hbody; [discriminate|]. injection hbody as <-.
      eexists. split; [reflexivity|]. left. now exists cd, br, rest.
    - destruct ofs as [fs|].
      + destruct (Env.ind_ctors b) as [|cd [|cd' l]] eqn:hc; try discriminate.
        destruct brs as [|br [|br' l']]; try discriminate.
        destruct (Sort.is_sprop _ && _ && _) eqn:hcond; [|discriminate].
        destruct (imap _ _) as [fields| |] eqn:hf; cbn [ibind] in hofs; try discriminate.
        injection hofs as hofs.
        cbn [hd_i ibind] in hbody. injection hbody as <-. eexists. split; [reflexivity|]. right; left.
        exists cd, br, fs. split; [reflexivity|]. split; [reflexivity|]. split; [|reflexivity].
        unfold LeanBack.indexed_fields. rewrite hf. exact hofs.
      + injection hbody as <-. eexists. split; [reflexivity|]. right; right. reflexivity. }
  destruct hY as (Y & -> & hform). intros h. exists Y, own. split; [reflexivity|].
  destruct (xi_recursive i).
  - destruct bad_self_reference eqn:hbad; [discriminate|]. injection h as <-. split; [reflexivity|].
    split; [easy|exact hform].
  - injection h as <-. split; [reflexivity|]. split; [discriminate|exact hform].
Qed.

Lemma rshb_products t : rshb t = true -> Forall (fun d => rshb (decl_type d) = true) (fst (products t)).
Proof.
  induction t; cbn [products rshb fst]; try constructor. intros h. apply andb_prop in h as [h1 h2].
  specialize (IHt2 h2). destruct (products t2) as [dd c]. cbn in IHt2 |- *. now constructor.
Qed.

Lemma refs_products (P : kername -> Prop) t : Forall P (term_refs t) ->
  Forall (fun d => Forall P (term_refs (decl_type d))) (fst (products t)).
Proof.
  induction t; cbn [products term_refs fst]; try constructor. intros h. apply Forall_app in h as [h1 h2].
  specialize (IHt2 h2). destruct (products t2) as [dd c]. cbn in IHt2 |- *. now constructor.
Qed.

Lemma rshb_lambdas ds t : Forall (fun d => rshb (decl_type d) = true) ds -> rshb t = true ->
  rshb (lambdas ds t) = true.
Proof. intros hd ht. induction hd as [|d l hd _ ih]; [exact ht|]. cbn [lambdas fold_right rshb]. rewrite hd.
  cbn [andb]. exact ih. Qed.

Lemma refs_lambdas (P : kername -> Prop) ds t : Forall (fun d => Forall P (term_refs (decl_type d))) ds ->
  Forall P (term_refs t) -> Forall P (term_refs (lambdas ds t)).
Proof. intros hd ht. induction hd as [|d l hd _ ih]; [exact ht|]. cbn [lambdas fold_right term_refs].
  now apply Forall_app_intro. Qed.

Lemma nth_i_in {A} (xs : list A) n x : nth_i xs n = IOk x -> In x xs.
Proof.
  induction xs as [|y xs ih] in n |- *; cbn [nth_i]; [discriminate|].
  destruct n as [|n]; [intros [= <-]; now left|].
  intros h. right. exact (ih n h).
Qed.

Lemma find_rel_in target indices ts k x : find_rel target indices ts k = IOk (Some x) -> In x indices.
Proof.
  induction ts as [|t ts ih] in k |- *; cbn [find_rel]; [discriminate|].
  destruct (is_rel target t); [|apply ih].
  destruct (nth_i indices k) as [y| |] eqn:e; cbn [ibind]; try discriminate.
  intros [= <-]. exact (nth_i_in _ _ _ e).
Qed.

Lemma indexed_fields_rels cd nf prefix total ni fs : LeanBack.indexed_fields cd nf prefix total ni = Some
  fs ->
  Forall (fun x => exists j, x = tRel j) fs.
Proof.
  unfold LeanBack.indexed_fields. destruct imap as [l| |] eqn:hl; try discriminate. intros hfs.
  assert (hl' : Forall (fun o => forall x, o = Some x -> exists j, x = tRel j) l).
  { revert hl. generalize (seq 0 nf). intros js. induction js as [|j js ih] in l |- *; cbn [imap].
    - intros [= <-]. constructor.
    - destruct (find_rel _ _ _ _) as [o| |] eqn:ho; cbn [ibind]; try discriminate.
      destruct (imap _ js) as [l'| |]; cbn [ibind]; try discriminate. intros [= <-].
      constructor; [|now apply ih].
      intros x ->. apply find_rel_in in ho. unfold list_init in ho. apply in_map_iff in ho as (j' & <- & _).
      now exists (total - 1 - prefix - j'). }
  clear hl. revert fs hfs. induction l as [|o l ih]; intros fs; cbn [all_some]; [intros [= <-]; constructor|].
  inversion hl' as [|? ? ho hl'']; subst. destruct o as [x|]; [|discriminate].
  destruct (all_some l) as [fs'|] eqn:e; cbn; [|discriminate]. intros [= <-].
  constructor; [exact (ho x eq_refl)|].
  now apply ih.
Qed.

Lemma Forall_rev'' {A} (P : A -> Prop) l : Forall P l -> Forall P (List.rev l).
Proof. intros h. apply Forall_forall. intros x hx. apply in_rev in hx.
  exact (proj1 (Forall_forall _ _) h x hx). Qed.

Lemma rshb_vars n t : forallb rshb (vars n t) = true.
Proof. unfold vars, list_init. induction (seq 0 n); [reflexivity|]. cbn. exact IHl. Qed.

(** *** Parameters and [rename] *)

(** The first [n] products of [t], outermost first. *)
Definition params_of (n : nat) (t : term) : Env.context := firstn n (fst (products t)).

Lemma plainb_lift t : forall n0 k0, plainb t = true -> plainb (lift n0 k0 t) = true.
Proof.
  induction t using term_export_ind; intros n0 k0 h; cbn [plainb lift] in h |- *; try easy;
    rewrite ?andb_true_iff in h |- *;
    repeat match goal with h : _ /\ _ |- _ => destruct h end; repeat split; auto.
  all: try (rewrite isApp_lift; assumption). all: try (now destruct args).
  rewrite forallb_map. apply forallb_Forall_iff.
  match goal with hl : forallb _ ?l = true, ih : Forall _ ?l |- Forall _ ?l =>
    apply forallb_Forall_iff in hl; eapply Forall_impl; [exact (Forall_and ih hl)|] end.
  cbn. intros ? [hx hx']. auto.
Qed.

Lemma plainb_prods ps t : Forall (fun d => plainb (decl_type d) = true) ps -> plainb t = true ->
  plainb (prods ps t) = true.
Proof. intros hd ht. induction hd as [|d l hd _ ih]; [exact ht|]. cbn [prods fold_right plainb].
  now rewrite hd. Qed.

Lemma plainb_lambdas ps t : Forall (fun d => plainb (decl_type d) = true) ps -> plainb t = true ->
  plainb (lambdas ps t) = true.
Proof. intros hd ht. induction hd as [|d l hd _ ih]; [exact ht|]. cbn [lambdas fold_right plainb].
  now rewrite hd. Qed.

Lemma refs_prods (P : kername -> Prop) ps t : Forall (fun d => Forall P (term_refs (decl_type d))) ps ->
  Forall P (term_refs t) -> Forall P (term_refs (prods ps t)).
Proof. intros hd ht. induction hd as [|d l hd _ ih]; [exact ht|]. cbn [prods fold_right term_refs].
  now apply Forall_app_intro. Qed.

(** [rename ps] replaces the first [#|ps|] products. *)
Lemma rename_spec ps t t' : rename ps t = IOk t' ->
  exists u, t = prods (params_of (List.length ps) t) u /\
    List.length (params_of (List.length ps) t) = List.length ps /\ t' = prods ps u.
Proof.
  unfold params_of. induction ps as [|p ps ih] in t, t' |- *; cbn [rename].
  - intros [= <-]. exists t. now repeat split.
  - destruct t; try discriminate. destruct (rename ps t2) as [b'| |] eqn:hb; cbn [ibind]; try discriminate.
    intros [= <-]. destruct (ih t2 b' hb) as (u & e1 & e2 & e3). exists u. cbn [products List.length].
    destruct (products t2) as [dd c] eqn:hp. cbn [fst firstn List.length prods fold_right] in *.
    split; [|split; [now rewrite e2|now rewrite e3]]. f_equal. exact e1.
Qed.

Lemma take_ok {A} n (l l' : list A) : take n l = IOk l' -> l' = firstn n l /\ List.length l' = n.
Proof.
  induction n as [|n ih] in l, l' |- *; cbn [take]; [intros [= <-]; now split|].
  destruct l as [|x l]; [discriminate|]. destruct (take n l) as [ys| |] eqn:h; cbn [ibind]; try discriminate.
  intros [= <-]. destruct (ih l ys h) as [-> e]. cbn. now rewrite e.
Qed.

Lemma drop_ok {A} n (l l' : list A) : drop n l = IOk l' -> l' = skipn n l /\ n <= List.length l.
Proof.
  induction n as [|n ih] in l, l' |- *; cbn [drop]; [intros [= <-]; split; [reflexivity|lia]|].
  destruct l as [|x l]; [discriminate|]. intros h. destruct (ih l l' h) as [-> e]. cbn.
  split; [reflexivity|lia].
Qed.

Lemma nth_i_nth {A} (xs : list A) n x : nth_i xs n = IOk x -> nth_error xs n = Some x.
Proof.
  induction xs as [|y xs ih] in n |- *; cbn [nth_i]; [discriminate|].
  destruct n as [|n]; [now intros [= <-]|].
  apply ih.
Qed.

Lemma plain_products_types t : plainb t = true ->
  Forall (fun d => plainb (decl_type d) = true) (fst (products t)).
Proof.
  induction t; cbn [products plainb fst]; try constructor. intros h. apply andb_prop in h as [h1 h2].
  specialize (IHt2 h2). destruct (products t2) as [dd c]. cbn in IHt2 |- *. now constructor.
Qed.

Lemma Forall_firstn {A} (P : A -> Prop) n l : Forall P l -> Forall P (firstn n l).
Proof. intros h. rewrite <- (firstn_skipn n l) in h. now apply Forall_app in h as [h _]. Qed.

Lemma Forall_skipn {A} (P : A -> Prop) n l : Forall P l -> Forall P (skipn n l).
Proof. intros h. rewrite <- (firstn_skipn n l) in h. now apply Forall_app in h as [_ h]. Qed.

Lemma combine_Forall2 {A B} (R : A -> B -> Prop) l1 l2 : List.length l1 = List.length l2 ->
  (forall x y, In (x, y) (combine l1 l2) -> R x y) -> Forall2 R l1 l2.
Proof.
  induction l1 as [|x l1 ih] in l2 |- *; destruct l2 as [|y l2]; try discriminate; intros e h; constructor.
  - apply h. now left.
  - apply ih; [now injection e|]. intros a b hab. apply h. now right.
Qed.

(** The parameters of a constructor, with the arity's names. *)
Definition cert_binders (ps cps : Env.context) : Env.context :=
  map (fun '(p, q) => Env.vass (decl_name p) (decl_type q)) (combine ps cps).

Lemma cert_binders_types (P : term -> Prop) ps cps : Forall (fun d => P (decl_type d)) cps ->
  Forall (fun d => P (decl_type d)) (cert_binders ps cps).
Proof.
  intros h. unfold cert_binders. apply Forall_map, Forall_forall. intros [p q] hpq. cbn.
  apply in_combine_r in hpq. exact (proj1 (Forall_forall _ _) h q hpq).
Qed.

Lemma products_prods ps u : fst (products (prods ps u)) =
  (map (fun d => Env.vass (decl_name d) (decl_type d)) ps ++ fst (products u))%list.
Proof.
  induction ps as [|p ps ih]; [reflexivity|]. cbn [prods fold_right products map]. fold (prods ps u).
  destruct (products (prods ps u)) as [dd c] eqn:e. cbn in ih |- *. now rewrite ih.
Qed.

Lemma products_prods_snd ps u : snd (products (prods ps u)) = snd (products u).
Proof.
  induction ps as [|p ps ih]; [reflexivity|]. cbn [prods fold_right products]. fold (prods ps u).
  destruct (products (prods ps u)) as [dd c] eqn:e. exact ih.
Qed.

Lemma plainb_prods_inv ps u : plainb (prods ps u) = true -> plainb u = true.
Proof.
  induction ps as [|p ps ih]; [easy|]. cbn [prods fold_right plainb]. fold (prods ps u).
  intros h. apply andb_prop in h as [_ h]. exact (ih h).
Qed.

Lemma refs_prods_inv (P : kername -> Prop) ps u : Forall P (term_refs (prods ps u)) -> Forall P (term_refs u).
Proof.
  induction ps as [|p ps ih]; [easy|]. cbn [prods fold_right term_refs]. fold (prods ps u).
  intros h. apply Forall_app in h as [_ h]. exact (ih h).
Qed.

(** The body of a recursor is a term that [annotate] annotates, and refers
    to what its type and branches refer to. *)
Lemma rec_body_shape env i r k ii mb b ty ds total prefix ni p brs B0 :
  rec_body env i r k ii mb b ty ds total prefix ni p brs = IOk B0 -> ds = fst (products ty) ->
  rshb ty = true -> Forall (fun br => rshb (bbody br) = true) brs ->
  rshb B0 = true /\
  (forall P, Forall P (term_refs ty) -> Forall (fun br => Forall P (term_refs (bbody br))) brs ->
     Forall P (term_refs B0)).
Proof.
  intros h -> hty hbrs.
  destruct (rec_body_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h) as (Y & own & _ & -> & _ & hform).
  assert (hY : rshb Y = true /\ (forall P, Forall (fun br => Forall P (term_refs (bbody br))) brs ->
     Forall P (term_refs Y))).
  { destruct hform as [(cd & br & rest & _ & _ & -> & ->)|[(cd & br & fs & _ & -> & hfs & ->)| ->]].
    - inversion hbrs as [|? ? hb _]; subst. split.
      + apply rshb_subst; [|exact hb]. rewrite forallb_rev. unfold eta_projs, list_init. clear.
        induction (seq 0 _); [reflexivity|]. exact IHl.
      + intros P hrefs. inversion hrefs as [|? ? hr _]; subst. apply refs_subst; [|exact hr].
        apply (proj2 (Forall_flat_map _ _ _)). apply Forall_rev''. unfold eta_projs, list_init.
        apply Forall_map.
        apply Forall_forall. intros. constructor.
    - inversion hbrs as [|? ? hb _]; subst. pose proof (indexed_fields_rels _ _ _ _ _ _ hfs) as hrels. split.
      + apply rshb_subst; [|exact hb]. rewrite forallb_rev. apply forallb_forall. intros x hx.
        destruct (proj1 (Forall_forall _ _) hrels x hx) as [j ->]. reflexivity.
      + intros P hrefs. inversion hrefs as [|? ? hr _]; subst. apply refs_subst; [|exact hr].
        apply (proj2 (Forall_flat_map _ _ _)). apply Forall_rev''. apply Forall_forall. intros x hx.
        destruct (proj1 (Forall_forall _ _) hrels x hx) as [j ->]. constructor.
    - split.
      + cbn [rshb]. apply forallb_Forall_iff. exact hbrs.
      + intros P hrefs. cbn [term_refs]. apply (proj2 (Forall_flat_map _ _ _)). exact hrefs. }
  destruct hY as [hYr hYp].
  assert (hl : rshb (lambdas (fst (products ty)) Y) = true) by (apply rshb_lambdas; [apply rshb_products|];
    assumption).
  destruct (xi_recursive i); split.
  - cbn [rshb forallb dtype dbody]. rewrite hty. cbn. rewrite andb_true_r. apply rshb_abstract, rshb_lift, hl.
  - intros P h1 h3. cbn [term_refs flat_map dtype dbody]. rewrite app_nil_r.
    apply Forall_app_intro; [exact h1|].
    apply refs_abstract, refs_lift, refs_lambdas; [now apply refs_products|now apply hYp].
  - exact hl.
  - intros P h1 h3. apply refs_lambdas; [now apply refs_products|now apply hYp].
Qed.

(** ** Sort masks *)

Lemma fold_lor_testbit l a k : N.testbit (fold_left N.lor l a) k = N.testbit a k || existsb (fun x =>
  N.testbit x k) l.
Proof.
  induction l as [|x l ih] in a |- *; cbn [fold_left existsb]; [now rewrite orb_false_r|].
  rewrite ih, N.lor_spec. now rewrite orb_assoc.
Qed.

Lemma mapi_mask_bits (ss : list Sort.t) n k :
  existsb (fun x => N.testbit x (N.of_nat k))
    (mapi_rec (fun i u => if Sort.is_sprop u then N.shiftl 1 (N.of_nat i) else 0%N) ss n) =
  Nat.leb n k && match nth_error ss (k - n) with Some s => Sort.is_sprop s | None => false end.
Proof.
  induction ss as [|s ss ih] in n |- *; cbn [mapi_rec existsb].
  { destruct (k - n); now rewrite andb_false_r. }
  rewrite ih. destruct (Nat.compare_spec k n) as [->|hlt|hgt].
  - rewrite Nat.sub_diag, Nat.leb_refl. cbn [nth_error andb]. destruct (Sort.is_sprop s).
    + rewrite N.shiftl_1_l, N.pow2_bits_true. reflexivity.
    + rewrite N.bits_0. destruct (Nat.leb (S n) n) eqn:e; [apply Nat.leb_le in e; lia|reflexivity].
  - replace (Nat.leb n k) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (Nat.leb (S n) k) with false by (symmetry; apply Nat.leb_gt; lia). rewrite orb_false_r.
    destruct (Sort.is_sprop s); [|apply N.bits_0]. rewrite N.shiftl_1_l. apply N.pow2_bits_false. lia.
  - replace (Nat.leb n k) with true by (symmetry; apply Nat.leb_le; lia).
    replace (Nat.leb (S n) k) with true by (symmetry; apply Nat.leb_le; lia).
    replace (k - n) with (S (k - S n)) by lia. cbn [nth_error andb].
    replace (N.testbit (if Sort.is_sprop s then N.shiftl 1 (N.of_nat n) else 0%N) (N.of_nat k)) with false;
      [reflexivity|].
    destruct (Sort.is_sprop s); [|symmetry; apply N.bits_0]. rewrite N.shiftl_1_l. symmetry.
    apply N.pow2_bits_false. lia.
Qed.

Lemma sort_mask_bit ss k :
  N.testbit (sort_mask ss) (N.of_nat k) = match nth_error ss k with Some s => Sort.is_sprop s | None =>
    false end.
Proof.
  unfold sort_mask, mapi. rewrite fold_lor_testbit, N.bits_0, mapi_mask_bits. cbn. now rewrite Nat.sub_0_r.
Qed.

Lemma bits_beyond_zero x n : (forall k, n <= k -> N.testbit x (N.of_nat k) = false) ->
  N.shiftr x (N.of_nat n) = 0%N.
Proof.
  intros h. apply N.bits_inj_0. intros i. rewrite N.shiftr_spec'.
  replace (i + N.of_nat n)%N with (N.of_nat (N.to_nat i + n)) by lia. apply h. lia.
Qed.

Lemma sort_mask_shiftr ss : N.shiftr (sort_mask ss) (N.of_nat (List.length ss)) = 0%N.
Proof.
  apply bits_beyond_zero. intros k hk. rewrite sort_mask_bit. now rewrite (proj2 (nth_error_None ss k) hk).
Qed.

Lemma popcount_div2 m : popcount m = (if N.testbit m 0 then 1 else 0) + popcount (N.div2 m).
Proof. destruct m as [|[p|p|]]; reflexivity. Qed.

(** The set bits below [n] of a mask with no bit at [n] or beyond. *)
Lemma popcount_count m n : N.shiftr m (N.of_nat n) = 0%N ->
  popcount m = List.length (filter (fun k => N.testbit m (N.of_nat k)) (seq 0 n)).
Proof.
  induction n as [|n ih] in m |- *; intros h.
  - cbn in h. subst m. reflexivity.
  - assert (hd : N.shiftr (N.div2 m) (N.of_nat n) = 0%N).
    { rewrite N.div2_spec, N.shiftr_shiftr. replace (1 + N.of_nat n)%N with (N.of_nat (S n)) by lia.
      exact h. }
    rewrite popcount_div2, (ih _ hd). cbn [seq]. rewrite <- seq_shift. cbn [filter N.of_nat].
    rewrite filter_map_swap.
    replace (filter (fun k => N.testbit m (N.of_nat (S k))) (seq 0 n)) with
      (filter (fun k => N.testbit (N.div2 m) (N.of_nat k)) (seq 0 n)).
    2:{ apply filter_ext. intros k. rewrite N.div2_spec, N.shiftr_spec'. f_equal. lia. }
    destruct (N.testbit m 0); cbn [List.length]; now rewrite length_map.
Qed.

Lemma length_unmasked ns m :
  List.length (unmasked_at ns m) = List.length (filter (fun k => negb (N.testbit m (N.of_nat k))) (seq 0
    (List.length ns))).
Proof.
  unfold unmasked_at. rewrite length_map. generalize 0. induction ns as [|n ns ih]; intros j; [reflexivity|].
  cbn [List.length seq combine filter].
  destruct (N.testbit m (N.of_nat j)); cbn [negb List.length]; [apply ih|].
  f_equal. apply ih.
Qed.

Lemma filter_length_split {A} (p : A -> bool) l :
  List.length (filter p l) + List.length (filter (fun x => negb (p x)) l) = List.length l.
Proof. induction l as [|x l ih]; [reflexivity|]. cbn. destruct (p x); cbn; lia. Qed.

Lemma arity_mask ns m : N.shiftr m (N.of_nat (List.length ns)) = 0%N ->
  List.length (unmasked_at ns m) + popcount m = List.length ns.
Proof.
  intros h. rewrite length_unmasked, (popcount_count _ _ h), Nat.add_comm.
  rewrite (filter_length_split (fun k => N.testbit m (N.of_nat k))). apply length_seq.
Qed.

(** ** Runs on files of constants, inductive types and quotients *)

(** The name and the distinct universe parameters of a quotient
    primitive ([r_quot], [resolve]). *)
Definition quot_named (q : xquot) : Prop :=
  xq_name q = NStr "Quot" :: fst (quot_shape (xq_kind q)) /\
  List.length (xq_univs q) = snd (quot_shape (xq_kind q)) /\ NoDup (xq_univs q).

(** The declarations covered by the proof: no inductive type is named
    [Quot] (the read-back reads no projection of [Quot], [is_quot_kn]). *)
Definition decl_shape (d : xdecl) : Prop :=
  match d with XDConst _ => True | XDInd i => xi_name i <> quot_name | XDQuot q => quot_named q end.

Section Run.
Variable ds : list xdecl.
Hypothesis Hds : forall d, In d ds -> decl_shape d.
Hypothesis HcoreI : forall i, In (XDInd i) ds -> core_e (xi_type i) /\
  Forall (fun c => core_e (xk_type c)) (xi_ctors i).
Hypothesis Hnames : NoDup (map name_key (all_names ds)).

Abbreviation syms := (symbol_table ds).
(** The sharing skeletons of the constants ([Hsks] below). *)
Variable sks : sktable.

(** A recursor of the input. *)
Definition rec_in (i : xind) (r : xrec) : Prop := In (XDInd i) ds /\ In r (xi_recs i).

Hypothesis HcoreR : forall i r, rec_in i r -> core_e (xrec_type r) /\
  Forall (fun q => core_e (xru_rhs q)) (xrec_rules r).

(** *** Names *)

Lemma names_same d d' x y : In d ds -> In d' ds -> In x (LeanNormProps.names_of d) ->
  In y (LeanNormProps.names_of d') ->
  name_key x = name_key y -> d = d'.
Proof.
  pose proof Hnames as hn. rewrite LeanNormProps.all_names_flat in hn. intros hd hd' hx hy e.
  exact (flat_map_nodup_same _ _ _ _ _ _ _ hn hd hd' hx hy e).
Qed.

Lemma names_nodup_of d : In d ds -> NoDup (map name_key (LeanNormProps.names_of d)).
Proof.
  pose proof Hnames as hn. rewrite LeanNormProps.all_names_flat in hn. intros hd.
  exact (LeanNormProps.NoDup_flat_map_in name_key LeanNormProps.names_of ds d hn hd).
Qed.

Lemma rec_name_in i r : In r (xi_recs i) -> In (xrec_name r) (LeanNormProps.names_of (XDInd i)).
Proof. intros h. right. apply in_app_iff. right. now apply in_map. Qed.

Lemma ctor_name_in i c : In c (xi_ctors i) -> In (xk_name c) (LeanNormProps.names_of (XDInd i)).
Proof. intros h. right. apply in_app_iff. left. now apply in_map. Qed.

Lemma decl_name_in d : In (xdecl_name d) (LeanNormProps.names_of d).
Proof. destruct d; now left. Qed.

Lemma rec_not_decl i r d : rec_in i r -> In d ds -> name_key (xrec_name r) <> name_key (xdecl_name d).
Proof.
  intros [hi hr] hd e. pose proof (names_same _ _ _ _ hi hd (rec_name_in _ _ hr) (decl_name_in d) e) as <-.
  pose proof (names_nodup_of _ hi) as hnd. cbn [LeanNormProps.names_of xdecl_name map] in hnd, e.
  inversion hnd as [|? ? hn _]; subst. apply hn. rewrite <- e, map_app. apply in_app_iff. right.
  rewrite map_map. now apply (in_map (fun x => name_key (xrec_name x))).
Qed.

Lemma rec_not_ctor i r i' c : rec_in i r -> In (XDInd i') ds -> In c (xi_ctors i') ->
  name_key (xrec_name r) <> name_key (xk_name c).
Proof.
  intros [hi hr] hi' hc e.
  pose proof (names_same _ _ _ _ hi hi' (rec_name_in _ _ hr) (ctor_name_in _ _ hc) e) as [= <-].
  pose proof (names_nodup_of _ hi) as hnd. cbn [LeanNormProps.names_of map] in hnd.
  inversion hnd as [|? ? _ hnd']; subst. rewrite map_app in hnd'.
  apply LeanNormProps.NoDup_app_inv in hnd' as (_ & _ & hdis).
  apply (hdis (name_key (xk_name c))).
  - rewrite map_map. now apply (in_map (fun x => name_key (xk_name x))).
  - rewrite <- e, map_map. now apply (in_map (fun x => name_key (xrec_name x))).
Qed.

Lemma rec_same i r i' r' : rec_in i r -> rec_in i' r' -> name_key (xrec_name r) = name_key (xrec_name r') ->
  i = i' /\ r = r'.
Proof.
  intros [hi hr] [hi' hr'] e.
  pose proof (names_same _ _ _ _ hi hi' (rec_name_in _ _ hr) (rec_name_in _ _ hr') e) as [= <-].
  split; [reflexivity|]. pose proof (names_nodup_of _ hi) as hnd. cbn [LeanNormProps.names_of map] in hnd.
  inversion hnd as [|? ? _ hnd']; subst. rewrite map_app in hnd'.
  apply LeanNormProps.NoDup_app_inv in hnd' as (_ & hnd'' & _).
  rewrite map_map in hnd''. exact (NoDup_map_in_inj _ _ _ _ hnd'' hr hr' e).
Qed.

Lemma kn_kn_rec n m n' m' : kn n m <> kn_rec n' m'.
Proof. discriminate. Qed.

Lemma cert_kn n m n' m' : ctor_params_name n m <> kn n' m'.
Proof. discriminate. Qed.

Lemma cert_kn_rec n m n' m' : ctor_params_name n m <> kn_rec n' m'.
Proof. discriminate. Qed.

Lemma cert_inj n m n' m' : ctor_params_name n m = ctor_params_name n' m' -> n = n' /\ m = m'.
Proof.
  unfold ctor_params_name. intros e. apply kn_inj. apply (f_equal snd) in e. cbn [snd] in e.
  destruct (kn n m) eqn:h1, (kn n' m') eqn:h2. cbn [snd] in e. subst. unfold kn in h1, h2. congruence.
Qed.

Lemma qcert_kn k n m : quot_cert_of k <> kn n m.
Proof. discriminate. Qed.

Lemma qcert_kn_rec k n m : quot_cert_of k <> kn_rec n m.
Proof. discriminate. Qed.

Lemma qcert_cert k n m : quot_cert_of k <> ctor_params_name n m.
Proof. discriminate. Qed.

Lemma qcert_inj n m n' m' : quot_cert_of (kn n m) = quot_cert_of (kn n' m') -> n = n' /\ m = m'.
Proof.
  unfold quot_cert_of. intros e. apply kn_inj. apply (f_equal snd) in e. cbn [snd] in e.
  destruct (kn n m) eqn:h1, (kn n' m') eqn:h2. cbn [snd] in e. subst. unfold kn in h1, h2. congruence.
Qed.

(** A declaration with the name of a quotient primitive is the primitive. *)
Lemma quot_decl q d : In (XDQuot q) ds -> In d ds -> name_key (xq_name q) = name_key (xdecl_name d) ->
  d = XDQuot q.
Proof. intros hq hd e. symmetry.
  exact (names_same _ _ _ _ hq hd (decl_name_in (XDQuot q)) (decl_name_in d) e).
Qed.

Lemma quot_same q q' : In (XDQuot q) ds -> In (XDQuot q') ds -> xq_name q = xq_name q' -> q = q'.
Proof. intros hq hq' e.
  assert (h : XDQuot q' = XDQuot q) by (apply quot_decl; [exact hq|exact hq'|now rewrite e]).
  now injection h. Qed.

Lemma symbol_kinds n s : symbol_of syms n = IOk s ->
  match s with
  | SymC c => In (XDConst c) ds /\ xc_name c = n
  | SymI i => In (XDInd i) ds /\ xi_name i = n
  | SymK i j => In (XDInd i) ds /\ exists c, nth_error (xi_ctors i) j = Some c /\ xk_name c = n
  | SymR i r => rec_in i r /\ xrec_name r = n
  | SymQ q => In (XDQuot q) ds /\ xq_name q = n
  end.
Proof.
  unfold symbol_of, kername_find_shared. destruct KernameMap.find as [s'|] eqn:hf; [|discriminate]. intros [= <-].
  apply symbol_table_find in hf. destruct s' as [c|i|i j|i r|q].
  - destruct hf as [hin e]. split; [exact hin|]. symmetry. now apply name_key_inj.
  - destruct hf as [hin e]. split; [exact hin|]. symmetry. now apply name_key_inj.
  - destruct hf as (hin & c & hc & e). split; [exact hin|]. exists c. split; [exact hc|]. symmetry.
    now apply name_key_inj.
  - destruct hf as (hin & hr & e). split; [now split|]. symmetry. now apply name_key_inj.
  - destruct hf as [hin e]. split; [exact hin|]. symmetry. now apply name_key_inj.
Qed.

Lemma symbol_ind_not_ctor i i' j : In (XDInd i) ds -> symbol_of syms (xi_name i) <> IOk (SymK i' j).
Proof.
  intros hi h. apply symbol_kinds in h as (hi' & c & hc & e).
  apply (ctor_not_decl ds (XDInd i) i' c Hnames hi hi'); [now apply nth_error_In in hc|]. cbn. now rewrite e.
Qed.

(** Two constructors of one name belong to one inductive type. *)
Lemma ctor_same_owner i i' c c' : In (XDInd i) ds -> In (XDInd i') ds -> In c (xi_ctors i) ->
  In c' (xi_ctors i') ->
  xk_name c = xk_name c' -> i = i'.
Proof.
  intros hi hi' hc hc' e.
  pose proof (names_same _ _ _ _ hi hi' (ctor_name_in _ _ hc) (ctor_name_in _ _ hc') (f_equal name_key e))
    as h.
  now injection h.
Qed.

(** The universes of the declaration [n] at the mask [m]
    ([step_ensure]): [Eq] at mask 0 has no constraints. *)
Definition uplain (n : lean_name) (m : N) (u : universes_decl) : universes_decl :=
  if name_eqb n eq_name && N.eqb m 0 then plain_universes u else u.

(** A constant [c] translated as [d] at the mask [m]. *)
Definition good_const (c : xconst) (m : N) (d : Env.global_decl) : Prop :=
  N.shiftr m (N.of_nat (List.length (xc_univs c))) = 0%N /\
  exists env uctx, universe_context (xc_univs c) m = IOk (env, uctx) /\
  exists cb, d = Env.ConstantDecl cb /\ Env.cst_universes cb = uplain (xc_name c) m uctx /\
    (exists ty, tr syms env (xc_type c) = IOk ty /\ pplain ty /\ ann ty (Env.cst_type cb)) /\
    match xc_body c, Env.cst_body cb with
    | Some e, Some b' => exists b, tr syms env e = IOk b /\ pplain b /\ ann b b'
    | None, None => True
    | _, _ => False
    end.

(** A constructor [c] of a block with the parameters [ps] (the arity's)
    translated as [cb] in the universe environment [env]: its annotated
    type [cty] with the arity's parameters in place of its own
    ([rename]); its own parameter types are the arity's, or [cert] (its
    certificate is pushed). *)
Definition good_ctor (env : uenv) (ps : Env.context) (cert : Prop) (c : xctor) (cb : Env.constructor_body) :
    Prop :=
  Env.cstr_name cb = show_name (xk_name c) /\ List.length (Env.cstr_args cb) = xk_nfields c /\
  Env.cstr_indices cb = skipn (List.length ps) (snd (deapp (snd (products (Env.cstr_type cb))))) /\
  Forall (fun d => decl_body d = None) (Env.cstr_args cb) /\
  List.length (fst (products (Env.cstr_type cb))) = List.length ps + xk_nfields c /\
  plainb (Env.cstr_type cb) = true /\
  exists t cty, tr syms env (xk_type c) = IOk t /\ plainb t = true /\ plainb cty = true /\
    erase_relevance cty = erase_relevance t /\ rename ps cty = IOk (Env.cstr_type cb) /\
    (cert \/ Forall2 (fun p q => decl_type p = decl_type q) ps (params_of (List.length ps) cty)).

(** An inductive type [i] translated as [d] at the mask [m]; [cert c]:
    the certificate of the constructor [c] is pushed. *)
Definition good_ind (cert : xctor -> Prop) (i : xind) (m : N) (d : Env.global_decl) : Prop :=
  N.shiftr m (N.of_nat (List.length (xi_univs i))) = 0%N /\
  exists env uctx, universe_context (xi_univs i) m = IOk (env, uctx) /\
  exists mb b, d = Env.InductiveDecl mb /\
    Env.ind_finite mb = (if xi_recursive i then Finite else BiFinite) /\ Env.ind_npars mb = xi_nparams i /\
    Env.ind_params mb = List.rev (params_of (xi_nparams i) (Env.ind_type b)) /\ Env.ind_bodies mb = [b] /\
    Env.ind_universes mb = uplain (xi_name i) m uctx /\ Env.ind_variance mb = None /\
    (exists ty, tr syms env (xi_type i) = IOk ty /\ plainb ty = true /\ plainb (Env.ind_type b) = true /\
       erase_relevance (Env.ind_type b) = erase_relevance ty) /\
    List.length (fst (products (Env.ind_type b))) = xi_nparams i + xi_nindices i /\
    List.length (Env.ind_indices b) = xi_nindices i /\
    Forall (fun d => decl_body d = None) (Env.ind_indices b) /\
    Forall2 (fun c => good_ctor env (params_of (xi_nparams i) (Env.ind_type b)) (cert c) c) (xi_ctors i)
      (Env.ind_ctors b).

Lemma good_ind_mono (P Q : xctor -> Prop) i m d : (forall c, P c -> Q c) -> good_ind P i m d ->
  good_ind Q i m d.
Proof.
  intros hpq (hm & env & uctx & hu & mb & b & e & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & hcs).
  split; [exact hm|]. exists env, uctx. split; [exact hu|]. exists mb, b. do 11 (split; [assumption|]).
  eapply Forall2_impl; [exact hcs|].
  intros c cb (a1 & a2 & a3 & a4 & a5 & a6 & t & cty & b1 & b2 & b3 & b4 & b5 & b6).
  do 6 (split; [assumption|]). exists t, cty. do 5 (split; [assumption|]).
  destruct b6 as [b6|b6]; [left; now apply hpq|now right].
Qed.

(** The certificate of the constructor [c] of [i] at the mask [m]
    ([build_ctor]): [fun (ps : cps) => p_n] at [forall (ps : params),
    P_n], for the parameters of an annotated arity [A] and those of an
    annotated type [C] of [c]. *)
Definition good_cert (i : xind) (c : xctor) (m : N) (d : Env.global_decl) : Prop :=
  exists env uctx, universe_context (xi_univs i) m = IOk (env, uctx) /\
  exists cb A C ty t L B, d = Env.ConstantDecl cb /\ Env.cst_universes cb = uplain (xi_name i) m uctx /\
    tr syms env (xi_type i) = IOk ty /\ plainb A = true /\ erase_relevance A = erase_relevance ty /\
    tr syms env (xk_type c) = IOk t /\ plainb C = true /\ erase_relevance C = erase_relevance t /\
    0 < xi_nparams i /\ List.length (params_of (xi_nparams i) A) = xi_nparams i /\
    List.length (params_of (xi_nparams i) C) = xi_nparams i /\
    nth_error (params_of (xi_nparams i) A) (xi_nparams i - 1) = Some L /\
    plainb (Env.cst_type cb) = true /\
    erase_relevance (Env.cst_type cb) = erase_relevance (prods (params_of (xi_nparams i) A) (lift0 1
      (decl_type L))) /\
    Env.cst_body cb = Some B /\ plainb B = true /\
    erase_relevance B = erase_relevance (lambdas (map (fun '(p, q) => Env.vass (decl_name p) (decl_type q))
      (combine (params_of (xi_nparams i) A) (params_of (xi_nparams i) C))) (rel 0)).

(** The branch of the recursor [r] for the constructor [c], declared as
    [cd]: the translation of the right-hand side of its rule, applied to
    the parameters, motives and minor premises and to the fields. *)
Definition rule_branch (env : uenv) (r : xrec) (prefix total : nat) (c : xctor) (cd : Env.constructor_body)
    (br : branch term) : Prop :=
  exists q rhs, filter (fun q => name_eqb (xru_ctor q) (xk_name c)) (xrec_rules r) = [q] /\
    xru_nfields q = xk_nfields c /\ tr syms env (xru_rhs q) = IOk rhs /\ plainb rhs = true /\
    br = {| bcontext := map decl_name (Env.cstr_args cd);
            bbody := app rhs (map (lift0 (xk_nfields c)) (vars prefix total) ++ vars (xk_nfields c)
              (xk_nfields c)) |}.

(** A recursor [r] of [i] translated as [d] at the mask [m]: its type, and
    its body up to what [annotate] computes ([erd]), [rec_body] of the
    branches of its rules, for the block of [i] at the mask of [i]'s
    universe parameters in [r]'s. *)
Definition good_rec (i : xind) (r : xrec) (m : N) (d : Env.global_decl) : Prop :=
  N.shiftr m (N.of_nat (List.length (xrec_univs r))) = 0%N /\
  exists env uctx, universe_context (xrec_univs r) m = IOk (env, uctx) /\
  exists cb, d = Env.ConstantDecl cb /\ Env.cst_universes cb = uplain (xrec_name r) m uctx /\
  exists T, tr syms env (xrec_type r) = IOk T /\ plainb T = true /\ plainb (Env.cst_type cb) = true /\
    erase_relevance (Env.cst_type cb) = erase_relevance T /\
  xrec_nmotives r = 1 /\ xrec_nparams r = xi_nparams i /\ xrec_nindices r = xi_nindices i /\
  xrec_nminors r = List.length (xi_ctors i) /\ List.length (xrec_rules r) = List.length (xi_ctors i) /\
  let ds := fst (products (Env.cst_type cb)) in
  let total := List.length ds in
  let prefix := xrec_nparams r + 1 + xrec_nminors r in
  total = prefix + xrec_nindices r + 1 /\
  exists ius mb b p branches B0 B,
    Forall2 (fun n u => uassoc n env = Some u) (xi_univs i) ius /\
    good_ind (fun _ => True) i (sort_mask ius) (Env.InductiveDecl mb) /\ Env.ind_bodies mb = [b] /\
    List.length (xi_ctors i) = List.length (Env.ind_ctors b) /\
    Forall2 (fun cc br => rule_branch env r prefix total (fst cc) (snd cc) br)
      (combine (xi_ctors i) (Env.ind_ctors b)) branches /\
    rec_body env i r (kn_rec (xrec_name r) m) (ind (kn (xi_name i) (sort_mask ius))) mb b (Env.cst_type cb) ds
      total prefix (xrec_nindices r) p branches = IOk B0 /\
    Env.cst_body cb = Some B /\ rshb B = true /\ erd B = erd B0.

Definition ctor_keys (i : xind) (m : N) : list kername := map (fun c => kn (xk_name c) m) (xi_ctors i).

Definition decl_key (d : xdecl) (m : N) : kername := kn (xdecl_name d) m.

(** The references of a translated declaration. *)
Definition decl_refs (d : Env.global_decl) : list kername :=
  match d with
  | Env.ConstantDecl cb =>
    term_refs (Env.cst_type cb) ++ match Env.cst_body cb with Some b => term_refs b | None => [] end
  | Env.InductiveDecl mb =>
    flat_map (fun b => term_refs (Env.ind_type b) ++ flat_map (fun c => term_refs (Env.cstr_type c))
      (Env.ind_ctors b))
      (Env.ind_bodies mb)
  end.

Definition in_db (k : kername) (st : istate) : Prop := KernameSet.In k (st_done st) \/ KernameSet.In k
  (st_busy st).

(** A reference: to a declaration of the input, at some mask, which is
    built or being built, or to a recursor, whose key is. *)
Definition ref_ok (st : istate) (k : kername) : Prop :=
  (in_db k st /\ exists d m, In d ds /\ k = decl_key d m) \/
  (exists i r m, rec_in i r /\ k = kn_rec (xrec_name r) m /\ in_db (kn (xrec_name r) m) st).

(** The certificate of the constructor [c] at the mask [m] is pushed. *)
Definition certified (st : istate) (m : N) (c : xctor) : Prop :=
  In (ctor_params_name (xk_name c) m) (map fst (st_decls st)).

(** The universes of the quotient primitive [q] at the mask [m]
    ([build_quotient]): without constraints at mask 0. *)
Definition quot_univs (m : N) (uctx : universes_decl) : universes_decl :=
  if N.eqb m 0 then plain_universes uctx else uctx.

(** The kernel's quotient primitive of kind [kind] ([build_quotient], at
    mask 0). *)
Definition quot_prim_decl (kind : quot_kind) (uctx : universes_decl) : Env.constant_body :=
  {| Env.cst_type := quot_prim_type kind; Env.cst_body := None; Env.cst_universes := plain_universes uctx;
     Env.cst_relevance := quot_prim_relevance kind; Env.cst_quot := Some (env_quot_kind kind) ; Env.cst_height := 0; Env.cst_abbrev := false; Env.cst_opaque := false  |}.

(** The quotient primitive [q] at the mask [m] ([build_quotient]): the
    kernel's primitive at mask 0, the definition [quot_sprop_def] up to
    what [annotate] computes at the other masks. *)
Definition good_qprim (q : xquot) (m : N) (d : Env.global_decl) : Prop :=
  N.shiftr m (N.of_nat (List.length (xq_univs q))) = 0%N /\
  exists env uctx, universe_context (xq_univs q) m = IOk (env, uctx) /\
  if N.eqb m 0 then d = Env.ConstantDecl (quot_prim_decl (xq_kind q) uctx)
  else exists boxed T B0 cb B, quot_masked_def boxed (xq_kind q) m = Some (T, B0) /\ d = Env.ConstantDecl cb /\
    Env.cst_universes cb = uctx /\ plainb (Env.cst_type cb) = true /\
    erase_relevance (Env.cst_type cb) = erase_relevance T /\ Env.cst_body cb = Some B /\
    plainb B = true /\ erase_relevance B = erase_relevance B0 /\ Env.cst_quot cb = None.

(** The certificate of the quotient primitive [q] at the mask [m]: the
    translation of its type in the file, and the primitive. *)
Definition good_qcert (q : xquot) (m : N) (d : Env.global_decl) : Prop :=
  N.shiftr m (N.of_nat (List.length (xq_univs q))) = 0%N /\
  exists env uctx, universe_context (xq_univs q) m = IOk (env, uctx) /\
  exists cb ty own, d = Env.ConstantDecl cb /\ Env.cst_universes cb = quot_univs m uctx /\
    tr syms env (xq_type q) = IOk ty /\ pplain ty /\ ann ty (Env.cst_type cb) /\
    instance_of (map snd env) = IOk own /\ Env.cst_body cb = Some (tConst (kn (xq_name q) m) own) /\
    Env.cst_quot cb = None.

(** The declarations of the quotient primitives: their terms are fixed,
    compared rather than read. *)
Definition prim_key (k : kername) : Prop :=
  exists q m, In (XDQuot q) ds /\ k = kn (xq_name q) m.

(** The keys that the build of the quotient primitive [q] at [m] pushes. *)
Definition qkey (q : xquot) (m : N) (k : kername) : Prop :=
  k = quot_cert_of (kn (xq_name q) m) \/ k = kn (xq_name q) m.

Definition Inv (st : istate) : Prop :=
  NoDup (map fst (st_decls st)) /\
  (forall k d, In (k, d) (st_decls st) ->
     (exists c m, In (XDConst c) ds /\ k = kn (xc_name c) m /\ good_const c m d /\
       KernameSet.In k (st_done st)) \/
     (exists i m, In (XDInd i) ds /\ k = kn (xi_name i) m /\ good_ind (certified st m) i m d /\
        KernameSet.In k (st_done st)) \/
     (exists i r m, rec_in i r /\ k = kn_rec (xrec_name r) m /\ good_rec i r m d /\
        KernameSet.In (kn (xrec_name r) m) (st_done st)) \/
     (exists i c m, In (XDInd i) ds /\ In c (xi_ctors i) /\ k = ctor_params_name (xk_name c) m /\
        good_cert i c m d /\ in_db (kn (xi_name i) m) st) \/
     (exists q m, In (XDQuot q) ds /\ k = kn (xq_name q) m /\ good_qprim q m d /\ in_db k st /\
        (KernameSet.In k (st_done st) -> In (quot_cert_of k) (map fst (st_decls st)))) \/
     (exists q m, In (XDQuot q) ds /\ k = quot_cert_of (kn (xq_name q) m) /\ good_qcert q m d /\
        in_db (kn (xq_name q) m) st)) /\
  (forall k, KernameSet.In k (st_done st) -> In k (map fst (st_decls st)) \/
     (exists i m, In (XDInd i) ds /\ In (kn (xi_name i) m) (map fst (st_decls st)) /\ In k (ctor_keys i m)) \/
     (exists i r m, rec_in i r /\ k = kn (xrec_name r) m /\
       In (kn_rec (xrec_name r) m) (map fst (st_decls st)))) /\
  (forall k, KernameSet.In k (st_busy st) ->
     (exists d m, In d ds /\ k = decl_key d m) \/ (exists i r m, rec_in i r /\ k = kn (xrec_name r) m)) /\
  (forall k d, In (k, d) (st_decls st) -> ~ prim_key k -> Forall (ref_ok st) (decl_refs d)) /\
  (* a block is a global without its constructors while they are
     translated: the length premise excludes that state *)
  (forall i m mb b, In (XDInd i) ds ->
    KernameMap.find (kn (xi_name i) m) (st_globals st) = Some (Env.InductiveDecl mb) ->
     hd_i (Env.ind_bodies mb) = IOk b -> List.length (xi_ctors i) = List.length (Env.ind_ctors b) ->
     good_ind (fun _ => True) i m (Env.InductiveDecl mb)) /\
  genv_ok (st_globals st).

Definition ext (st st' : istate) : Prop :=
  (forall k, KernameSet.In k (st_busy st') <-> KernameSet.In k (st_busy st)) /\
  (forall k, KernameSet.In k (st_done st) -> KernameSet.In k (st_done st')) /\
  (forall k, KernameSet.In k (st_done st') -> KernameSet.In k (st_done st) \/
    ~ KernameSet.In k (st_busy st)) /\
  (forall k, In k (map fst (st_decls st)) -> In k (map fst (st_decls st'))).

Lemma ext_refl st : ext st st.
Proof. split; [easy|]. split; [easy|]. split; [now left|easy]. Qed.

Lemma ext_trans st1 st2 st3 : ext st1 st2 -> ext st2 st3 -> ext st1 st3.
Proof.
  intros (b12 & d12 & n12 & k12) (b23 & d23 & n23 & k23). split; [intros k; now rewrite b23, b12|].
  split; [auto|]. split; [|auto].
  intros k h. destruct (n23 k h) as [h'|h']; [exact (n12 k h')|]. right. now rewrite <- b12.
Qed.

Lemma certified_ext st st' m c : ext st st' -> certified st m c -> certified st' m c.
Proof. intros (_ & _ & _ & h). apply h. Qed.

Lemma in_db_ext st st' k : ext st st' -> in_db k st -> in_db k st'.
Proof. intros (xb & xd & _) [h|h]; [left; now apply xd|right; now apply xb]. Qed.

Lemma ref_ok_ext st st' k : ext st st' -> ref_ok st k -> ref_ok st' k.
Proof.
  intros hx [[h hk]|(i & r & m & hr & e & h)];
    [left; split; [exact (in_db_ext _ _ _ hx h)|exact hk]|].
  right. exists i, r, m. split; [exact hr|]. split; [exact e|exact (in_db_ext _ _ _ hx h)].
Qed.

Lemma refs_ext st st' l : ext st st' -> Forall (ref_ok st) l -> Forall (ref_ok st') l.
Proof. intros hx h. eapply Forall_impl; [exact h|]. intros k. now apply ref_ok_ext. Qed.

(** The certificates pushed from [st] to [st'] are of blocks neither
    built nor being built in [st], and the quotient primitives and their
    certificates of primitives neither built nor being built. *)
Definition cfresh (st st' : istate) : Prop :=
  forall k, In k (map fst (st_decls st')) -> In k (map fst (st_decls st)) \/
    (forall i c m, In (XDInd i) ds -> In c (xi_ctors i) -> k = ctor_params_name (xk_name c) m ->
      ~ in_db (kn (xi_name i) m) st) /\
    (forall q m, In (XDQuot q) ds -> qkey q m k -> ~ in_db (kn (xq_name q) m) st).

Lemma cfresh_refl st : cfresh st st.
Proof. intros k h. now left. Qed.

Lemma cfresh_trans st1 st2 st3 : ext st1 st2 -> cfresh st1 st2 -> cfresh st2 st3 -> cfresh st1 st3.
Proof.
  intros hx h12 h23 k hk. destruct (h23 k hk) as [h|[h h']]; [exact (h12 k h)|]. right. split.
  - intros i c m hi hc e hdb. exact (h i c m hi hc e (in_db_ext _ _ _ hx hdb)).
  - intros q m hq e hdb. exact (h' q m hq e (in_db_ext _ _ _ hx hdb)).
Qed.

(** The declaration that [ensure n] builds: [n]'s own, or its inductive's
    for a constructor. *)
Definition owner_in (st : istate) (n : lean_name) (mask : N) : Prop :=
  in_db (kn n mask) st \/ exists i j, symbol_of syms n = IOk (SymK i j) /\ in_db (kn (xi_name i) mask) st.

(** The masks at which a declaration is built: no bit beyond its universe
    parameters. *)
Definition mask_ok (n : lean_name) (mask : N) : Prop :=
  forall s, symbol_of syms n = IOk s -> N.shiftr mask (N.of_nat (List.length (symbol_univs s))) = 0%N.

Definition run_pre (c : call) : Prop :=
  match c with
  | CTranslate st _ _ => Inv st
  | CEnsure st n mask => Inv st /\ mask_ok n mask
  | CImport st ds' => Inv st /\ incl ds' ds
  | _ => True
  end.

Definition run_post (c : call) : cret c -> Prop :=
  match c as c return cret c -> Prop with
  | CWhnf g t => graph (step syms sks) (CWhnf g t)
  | CInfer g ctx t => graph (step syms sks) (CInfer g ctx t)
  | CAnnotate g _ t => okQ (fun t' => (rshb t = true -> rshb t' = true /\ erd t' = erd t) /\
      (genv_ok g -> pplain t -> ann t t'))
  (* the projection of the type of [c] that [annotate] inferred before *)
  | CProject g ctx k c => okQ (fun P => genv_ok g -> rshb c = true ->
      exists ty ty' i u args n m c', graph (step syms sks) (CInfer g ctx c) (IOk ty) /\
        graph (step syms sks) (CWhnf g (unfold_local_definitions ctx 0 ty)) (IOk ty') /\
        deapp ty' = (tInd i u, args) /\ i = ind (kn n m) /\
        rshb c' = true /\ erd c' = erd c /\ proj_form n k c' P)
  | CTranslate st env e => okQ (fun p => let '(t, st') := p in
      Inv st' /\ ext st st' /\ cfresh st st' /\ tr syms env e = IOk t /\ pplain t /\
      (core_e e -> plainb t = true) /\ Forall (ref_ok st') (term_refs t))
  | CEnsure st n mask => okQ (fun st' => Inv st' /\ ext st st' /\ cfresh st st' /\ owner_in st' n mask)
  | CImport st ds' => okQ (fun st' => Inv st' /\ ext st st' /\
    (forall d, In d ds' -> in_db (decl_key d 0) st') /\
      forall i r, In (XDInd i) ds' -> In r (xi_recs i) -> in_db (kn (xrec_name r) 0) st')
  end.

Local Abbreviation rwp := (@owp run_pre run_post).

Lemma rpure c : pure_call c -> run_pre c.
Proof. now destruct c. Qed.

Lemma rwp_annotate_ann {B} g ctx t (k : term -> M B) P :
  (forall t', (rshb t = true -> rshb t' = true /\ erd t' = erd t) -> (genv_ok g -> pplain t -> ann t t') ->
     rwp (k t') (okQ P)) ->
  rwp (mbind (annotate g ctx t) k) (okQ P).
Proof.
  intros h. apply owp_mbind. cbn [annotate owp]. split; [exact I|]. intros [t'| |] ht; cbn; [|easy|easy].
  exact (h t' (proj1 ht) (proj2 ht)).
Qed.

Lemma rwp_annotate {B} g ctx t (k : term -> M B) P :
  (forall t', (rshb t = true -> rshb t' = true /\ erd t' = erd t) -> rwp (k t') (okQ P)) ->
  rwp (mbind (annotate g ctx t) k) (okQ P).
Proof. intros h. apply rwp_annotate_ann. intros t' h1 _. exact (h t' h1). Qed.

Lemma rwp_translate_p {B} st env e (k : term * istate -> M B) P :
  Inv st ->
  (forall t st', Inv st' -> ext st st' -> cfresh st st' -> tr syms env e = IOk t -> pplain t ->
     (core_e e -> plainb t = true) -> Forall (ref_ok st') (term_refs t) -> rwp (k (t, st')) (okQ P)) ->
  rwp (mbind (translate st env e) k) (okQ P).
Proof.
  intros hi h. apply owp_mbind. cbn [translate owp]. split; [exact hi|].
  intros [[t st']| |] ht; cbn; [|easy|easy]. destruct ht as (h1 & h2 & h0 & h3 & h4 & h5 & h6).
  exact (h t st' h1 h2 h0 h3 h4 h5 h6).
Qed.

Lemma rwp_translate {B} st env e (k : term * istate -> M B) P :
  Inv st -> core_e e ->
  (forall t st', Inv st' -> ext st st' -> cfresh st st' -> tr syms env e = IOk t -> plainb t = true ->
     Forall (ref_ok st') (term_refs t) -> rwp (k (t, st')) (okQ P)) ->
  rwp (mbind (translate st env e) k) (okQ P).
Proof.
  intros hi hc h. apply rwp_translate_p; [exact hi|]. intros t st' h1 h2 h0 h3 _ h5 h6.
  exact (h t st' h1 h2 h0 h3 (h5 hc) h6).
Qed.

Lemma rwp_ensure {B} st n mask (k : istate -> M B) P :
  Inv st -> mask_ok n mask ->
  (forall st', Inv st' -> ext st st' -> cfresh st st' -> owner_in st' n mask -> rwp (k st') (okQ P)) ->
  rwp (mbind (ensure st n mask) k) (okQ P).
Proof.
  intros hi hm h. apply owp_mbind. cbn [ensure owp]. split; [now split|].
  intros [st'| |] ht; cbn; [|easy|easy]. destruct ht as (h1 & h2 & h0 & h3). exact (h st' h1 h2 h0 h3).
Qed.

Lemma rwp_sort_of {B} g ctx a (k : Sort.t -> M B) P :
  (forall s, rwp (k s) (okQ P)) -> rwp (mbind (sort_of g ctx a) k) (okQ P).
Proof.
  intros h. unfold sort_of. apply owp_mbind_gen.
  apply owp_mbind_gen. cbn [infer owp]. split; [exact I|]. intros [ty| |] _; cbn [owp]; [|easy|easy].
  apply owp_mbind_gen. cbn [whnf owp]. split; [exact I|]. intros [ty'| |] _; cbn [owp]; [|easy|easy].
  destruct ty'; cbn; try easy.
Qed.

Lemma rwp_is_sprop_of {B} g ctx a (k : bool -> M B) P :
  (forall b, rwp (k b) (okQ P)) -> rwp (mbind (is_sprop_of g ctx a) k) (okQ P).
Proof.
  intros h. apply owp_mbind. unfold is_sprop_of.
  destruct (infer_sprop g ctx 0 a); [now apply owp_mret|].
  apply rwp_sort_of. intros s. now apply owp_mret.
Qed.

(** A pushed key of a declaration is done, or of a quotient primitive. *)
Lemma pushed_kn_done st n m : Inv st -> In (kn n m) (map fst (st_decls st)) ->
  KernameSet.In (kn n m) (st_done st) \/ exists q, In (XDQuot q) ds /\ xq_name q = n.
Proof.
  intros (_ & good & _) hp. apply in_map_iff in hp as ([k d] & e & hp). cbn in e. subst k.
  destruct (good _ _ hp) as [(c & m' & _ & e & _ & h)|[(i & m' & _ & e & _ & h)|[(i & r & m' & _ & e & _)|
    [(i & c & m' & _ & _ & e & _)|[(q & m' & hq & e & _)|(q & m' & _ & e & _)]]]]];
    [now left|now left|exfalso; exact (kn_kn_rec _ _ _ _ e)|exfalso; exact (cert_kn _ _ _ _ (eq_sym e))| |
     exfalso; exact (qcert_kn _ _ _ (eq_sym e))].
  apply kn_inj in e as [-> _]. right. now exists q.
Qed.

(** The same for a declaration that is not a quotient primitive. *)
Lemma pushed_kn_done' st d m : Inv st -> In d ds -> (forall q, d <> XDQuot q) ->
  In (kn (xdecl_name d) m) (map fst (st_decls st)) -> KernameSet.In (kn (xdecl_name d) m) (st_done st).
Proof.
  intros hi hd hq hp. destruct (pushed_kn_done st _ m hi hp) as [h|(q & hq' & e)]; [exact h|].
  exfalso. apply (hq q). apply quot_decl; [exact hq'|exact hd|now rewrite e].
Qed.

Lemma quot_kn_ne n m : n <> quot_name -> is_quot_kn (kn n m) = false.
Proof.
  intros h. unfold is_quot_kn. destruct (Kername.eqb (kn n m) (kn quot_name 0)) eqn:e1.
  - apply kername_eqb_eq, kn_inj in e1 as [-> _]. contradiction.
  - destruct (Kername.eqb (kn n m) (kn quot_name 1)) eqn:e2; [|reflexivity].
    apply kername_eqb_eq, kn_inj in e2 as [-> _]. contradiction.
Qed.

(** The reference to [n], built by [ensure]. *)
Lemma owner_ref st s n mask u : Inv st -> symbol_of syms n = IOk s -> owner_in st n mask ->
  Forall (ref_ok st) (term_refs (ref_term s n mask u)).
Proof.
  intros hi hs ho. pose proof (symbol_kinds n s hs) as hk.
  destruct s as [c|i|i j|i r|q]; cbn [ref_term term_refs ind inductive_mind].
  - apply Forall_cons; [|apply Forall_nil].
    destruct hk as [hin <-]. left. split; [|exists (XDConst c), mask; split; [exact hin|reflexivity]].
    destruct ho as [ho|(i & j & e & _)]; [exact ho|congruence].
  - apply Forall_cons; [|apply Forall_nil].
    destruct hk as [hin <-]. left. split; [|exists (XDInd i), mask; split; [exact hin|reflexivity]].
    destruct ho as [ho|(i' & j & e & _)]; [exact ho|congruence].
  - destruct hk as (hin & c & hc & <-).
    apply Forall_cons; [|apply Forall_nil]. left.
    split; [|exists (XDInd i), mask; split; [exact hin|reflexivity]].
    destruct ho as [ho|(i' & j' & e & ho)]; [|rewrite hs in e; injection e as <- <-; exact ho].
    assert (hown : forall I m, In (XDInd I) ds -> In (kn (xk_name c) mask) (ctor_keys I m) ->
      I = i /\ m = mask).
    { intros I m hI hk. unfold ctor_keys in hk. apply in_map_iff in hk as (c' & e & hc').
      apply kn_inj in e as [e1 e2].
      split; [|exact e2]. symmetry.
      apply (ctor_same_owner i I c c' hin hI); [now apply nth_error_In in hc|exact hc'|now rewrite e1]. }
    assert (hnot : forall d m, In d ds -> kn (xk_name c) mask <> kn (xdecl_name d) m).
    { intros d m hd e. apply kn_inj in e as [e _].
      exact (ctor_not_decl ds d i c Hnames hd hin (nth_error_In _ _ hc) (f_equal name_key e)). }
    assert (hnotr : forall i' r m, rec_in i' r -> kn (xk_name c) mask <> kn (xrec_name r) m).
    { intros i' r m hr e. apply kn_inj in e as [e _].
      exact (rec_not_ctor i' r i c hr hin (nth_error_In _ _ hc) (f_equal name_key (eq_sym e))). }
    pose proof hi as (_ & good & dn & bk & _). destruct ho as [ho|ho].
    + destruct (dn _ ho) as [hp|[(I & m & hI & hp & hk)|(i' & r & m & hr & e & _)]].
      * apply in_map_iff in hp as ([k d] & e & hp). cbn in e. subst k.
        destruct (good _ _ hp) as [(c' & m & hc' & e & _)|[(I & m & hI & e & _)|[(i' & r & m & _ & e & _)|
          [(I & c' & m & _ & _ & e & _)|[(q & m & hq & e & _)|(q & m & _ & e & _)]]]]]; exfalso;
          [exact (hnot _ _ hc' e)|exact (hnot _ _ hI e)|exact (kn_kn_rec _ _ _ _ e)|exact (cert_kn _ _ _ _
            (eq_sym e))|exact (hnot _ _ hq e)|exact (qcert_kn _ _ _ (eq_sym e))].
      * destruct (hown I m hI hk) as [-> ->]. left.
        exact (pushed_kn_done' st (XDInd i) mask hi hin (fun q e => ltac:(discriminate e)) hp).
      * exfalso. exact (hnotr i' r m hr e).
    + destruct (bk _ ho) as [(d & m & hd & e)|(i' & r & m & hr & e)]; exfalso;
        [exact (hnot d m hd e)|exact (hnotr i' r m hr e)].
  - apply Forall_cons; [|apply Forall_nil].
    destruct hk as [hr <-]. right. exists i, r, mask. split; [exact hr|]. split; [reflexivity|].
    destruct ho as [ho|(i' & j & e & _)]; [exact ho|congruence].
  - destruct hk as [hin <-]. apply Forall_cons; [|apply Forall_nil].
    destruct ho as [ho|(i' & j & e & _)]; [|congruence].
    left. split; [exact ho|]. exists (XDQuot q), mask. split; [exact hin|reflexivity].
Qed.

Lemma rwp_reference st n us (P : term * istate -> Prop) :
  Inv st ->
  (forall s t st', symbol_of syms n = IOk s -> tref syms n us = IOk t -> Inv st' -> ext st st' ->
     cfresh st st' -> Forall (ref_ok st') (term_refs t) -> P (t, st')) ->
  rwp (reference syms st n us) (okQ P).
Proof.
  intros hi h. unfold reference, reference_with, specialize_all. change kn_shared with kn; change kn_rec_shared with kn_rec. apply owp_mbind. unfold mlift. cbn [owp].
  destruct (symbol_of syms n) as [s| |] eqn:hs; cbn [okQ]; [|easy|easy].
  destruct negb eqn:har; [exact I|].
  apply owp_mbind. destruct (instance_of us) as [u| |] eqn:hu; cbn [okQ owp]; [|easy|easy].
  apply rwp_ensure; [exact hi| |].
  { intros s' hs'. rewrite hs in hs'. injection hs' as <-. apply negb_false_iff, Nat.eqb_eq in har.
    rewrite <- har. apply sort_mask_shiftr. }
  intros st' hi' hx hf ho. apply owp_mret.
  assert (ht : tref syms n us = IOk (ref_term s n (sort_mask us) u)).
  { unfold tref. rewrite hs. cbn [ibind]. rewrite har, hu. reflexivity. }
  eapply h; [reflexivity|exact ht|exact hi'|exact hx|exact hf|].
  exact (owner_ref st' s n (sort_mask us) u hi' hs ho).
Qed.

Lemma plainb_ref_term s n mask u : plainb (ref_term s n mask u) = true.
Proof. destruct s; reflexivity. Qed.

Lemma plainb_nat_iter k succ zero : plainb succ = true -> plainb zero = true ->
  plainb (Nat.iter k (fun acc => app succ [acc]) zero) = true.
Proof. intros hs hz. induction k as [|k ih]; cbn [Nat.iter]; [exact hz|]. now apply plainb_app. Qed.

Lemma tref_plain n us t : tref syms n us = IOk t -> plainb t = true.
Proof.
  unfold tref. destruct (symbol_of syms n) as [s| |]; cbn [ibind]; try discriminate.
  destruct negb; [discriminate|].
  destruct (instance_of us); cbn [ibind]; try discriminate. intros [= <-]. apply plainb_ref_term.
Qed.

Ltac pair_red := cbv beta iota zeta.

Lemma native_nat_value_shape ty n t :
 native_nat_value ty n = IOk t ->
 exists i, ty = tInd i [] /\ t = tNat i (NatLit.of_N n).
Proof.
 unfold native_nat_value;destruct ty;try discriminate.
 match goal with i : inductive |- _ => destruct i as [key [|member]] end;
 destruct u;try discriminate;intros [= <-];eexists;split;reflexivity.
Qed.

Lemma native_nat_tref value ty t :
 tref syms nat_name [] = IOk ty -> native_nat_value ty value = IOk t ->
 t = tNat (ind (kn nat_name 0)) (NatLit.of_N value).
Proof.
 unfold tref;destruct (symbol_of syms nat_name) as [symbol|err|err];cbn [ibind];try discriminate.
 destruct negb;[discriminate|].
 change (IOk (ref_term symbol nat_name 0 []) = IOk ty ->
   native_nat_value ty value = IOk t ->
   t = tNat (ind (kn nat_name 0)) (NatLit.of_N value)).
 intros [= <-];destruct symbol;cbn [ref_term native_nat_value ind];try discriminate.
 now intros [= <-].
Qed.

Lemma step_translate_ok st env e : Inv st ->
  rwp (step_translate syms st env e) (run_post (CTranslate st env e)).
Proof.
  intros hi. destruct e as [i|l|n us|f x|n a b|n a b|n a v b|tn k c|s|s]; cbn [step_translate run_post].
  - apply owp_mret. split; [exact hi|]. split; [apply ext_refl|]. split; [apply cfresh_refl|].
    split; [reflexivity|]. split; [exact I|]. split; [reflexivity|constructor].
  - apply owp_mbind. unfold mlift. cbn [owp].
    destruct (level env l) as [srt| |] eqn:hl; cbn [okQ]; [|easy|easy].
    apply owp_mret. split; [exact hi|]. split; [apply ext_refl|]. split; [apply cfresh_refl|].
    split; [cbn; now rewrite hl|]. split; [exact I|]. split; [reflexivity|constructor].
  - apply owp_mbind. unfold mlift. cbn [owp].
    destruct (imap (level env) us) as [ss| |] eqn:hus; cbn [okQ]; [|easy|easy].
    apply rwp_reference; [exact hi|]. intros s t st' _ ht hi' hx hf hr.
    split; [exact hi'|]. split; [exact hx|]. split; [exact hf|]. split; [cbn; now rewrite hus|].
    split; [exact (plain_pplain _ (tref_plain _ _ _ ht))|].
    split; [exact (fun _ => tref_plain _ _ _ ht)|exact hr].
  - apply rwp_translate_p; [exact hi|]. intros tx st1 hi1 hx1 hf1 htx hqx hpx hrx. pair_red.
    apply rwp_translate_p; [exact hi1|]. intros tf st2 hi2 hx2 hf2 htf hqf hpf hrf. pair_red.
    apply owp_mret. split; [exact hi2|]. split; [exact (ext_trans _ _ _ hx1 hx2)|].
    split; [exact (cfresh_trans _ _ _ hx1 hf1 hf2)|]. split; [cbn; now rewrite htx, htf|].
    split; [now apply pplain_app|]. split; [intros [hcf hcx]; apply plainb_app; auto|].
    apply term_refs_app1; [exact hrf|exact (refs_ext _ _ _ hx2 hrx)].
  - apply rwp_translate_p; [exact hi|]. intros tb st1 hi1 hx1 hf1 htb hqb hpb hrb. pair_red.
    apply rwp_translate_p; [exact hi1|]. intros ta st2 hi2 hx2 hf2 hta hqa hpa hra. pair_red.
    apply owp_mret. split; [exact hi2|]. split; [exact (ext_trans _ _ _ hx1 hx2)|].
    split; [exact (cfresh_trans _ _ _ hx1 hf1 hf2)|]. split; [cbn; now rewrite htb, hta|].
    split; [now split|]. split; [intros [hca hcb]; cbn; now rewrite hpa, hpb|].
    cbn [term_refs]. apply Forall_app_intro; [exact hra|exact (refs_ext _ _ _ hx2 hrb)].
  - apply rwp_translate_p; [exact hi|]. intros tb st1 hi1 hx1 hf1 htb hqb hpb hrb. pair_red.
    apply rwp_translate_p; [exact hi1|]. intros ta st2 hi2 hx2 hf2 hta hqa hpa hra. pair_red.
    apply owp_mret. split; [exact hi2|]. split; [exact (ext_trans _ _ _ hx1 hx2)|].
    split; [exact (cfresh_trans _ _ _ hx1 hf1 hf2)|]. split; [cbn; now rewrite htb, hta|].
    split; [now split|]. split; [intros [hca hcb]; cbn; now rewrite hpa, hpb|].
    cbn [term_refs]. apply Forall_app_intro; [exact hra|exact (refs_ext _ _ _ hx2 hrb)].
  - apply rwp_translate_p; [exact hi|]. intros tb st1 hi1 hx1 hf1 htb hqb hpb hrb. pair_red.
    apply rwp_translate_p; [exact hi1|]. intros ta st2 hi2 hx2 hf2 hta hqa hpa hra. pair_red.
    apply rwp_translate_p; [exact hi2|]. intros tv st3 hi3 hx3 hf3 htv hqv hpv hrv. pair_red.
    apply owp_mret. split; [exact hi3|]. split; [exact (ext_trans _ _ _ (ext_trans _ _ _ hx1 hx2) hx3)|].
    split; [exact (cfresh_trans _ _ _ (ext_trans _ _ _ hx1 hx2) (cfresh_trans _ _ _ hx1 hf1 hf2) hf3)|].
    split; [cbn; now rewrite htb, hta, htv|]. split; [now repeat split|].
    split; [intros (hca & hcv & hcb); cbn; now rewrite hpa, hpb, hpv|].
    cbn [term_refs]. apply Forall_app_intro; [exact hrv|].
    apply Forall_app_intro;
      [exact (refs_ext _ _ _ hx3 hra)|exact (refs_ext _ _ _ (ext_trans _ _ _ hx2 hx3) hrb)].
  - apply rwp_translate_p; [exact hi|]. intros tc st1 hi1 hx1 hf1 htc hqc _ hrc. pair_red.
    apply owp_mret. split; [exact hi1|]. split; [exact hx1|]. split; [exact hf1|].
    split; [cbn; now rewrite htc|]. split; [|split; [intros []|]].
    + apply pplain_var. split; [exists tn, k; apply projection_var_spec|]. now split.
    + cbn [term_refs flat_map]. now rewrite app_nil_r.
  - destruct (parse_decimal s) as [k|] eqn:hk;[|exact I].
    apply owp_mbind. apply rwp_reference;[exact hi|].
    intros symbol ty st1 hs ht hi1 hx1 hf1 hr. pair_red.
    apply owp_mbind. unfold mlift;cbn [owp].
    destruct (native_nat_value ty k) as [t|err|err] eqn:native;cbn [okQ];try exact I.
    destruct (native_nat_value_shape _ _ _ native) as [i [-> ->]].
    apply owp_mret. split;[exact hi1| ]. split;[exact hx1| ]. split;[exact hf1|].
    split;[cbn [tr];rewrite hk,ht;exact native|].
    split;[exact I| ]. split;[intros _;reflexivity|exact hr].
  - exact I.
Qed.

(** What [tr] writes. *)
Lemma tr_pplain env e t : tr syms env e = IOk t -> pplain t.
Proof.
  induction e as [i|l|n us|f ihf a iha|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|tn j c ihc|s|s]
    in t |- *; cbn [tr].
  - now intros [= <-].
  - destruct level; cbn; try discriminate. now intros [= <-].
  - destruct imap; cbn [ibind]; try discriminate. intros h. exact (plain_pplain _ (tref_plain _ _ _ h)).
  - destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ f) as [tf| |]; cbn [ibind]; try discriminate. intros [= <-]. now apply pplain_app.
  - destruct (tr _ _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate. intros [= <-]. now split.
  - destruct (tr _ _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate. intros [= <-]. now split.
  - destruct (tr _ _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ a) as [ta| |]; cbn [ibind]; try discriminate.
    destruct (tr _ _ v) as [tv| |]; cbn [ibind]; try discriminate. intros [= <-]. now repeat split.
  - destruct (tr _ _ c) as [tc| |]; cbn [ibind]; try discriminate. intros [= <-].
    apply pplain_var. split; [exists tn, j; apply projection_var_spec|]. split; [now apply ihc|constructor].
  - destruct parse_decimal as [n|];[|discriminate].
    destruct (tref _ _ []) as [ty| |];cbn [ibind];try discriminate.
    intros h;destruct (native_nat_value_shape _ _ _ h) as [i [_ ->]];exact I.
  - discriminate.
Qed.

Lemma ks_add k x s : KernameSet.In k (KernameSet.add x s) <-> k = x \/ KernameSet.In k s.
Proof. rewrite KernameSet.add_spec. reflexivity. Qed.

Lemma ks_remove k x s : KernameSet.In k (KernameSet.remove x s) <-> KernameSet.In k s /\ k <> x.
Proof. rewrite KernameSet.remove_spec. reflexivity. Qed.

Lemma ks_mem_false k s : KernameSet.mem k s = false -> ~ KernameSet.In k s.
Proof. intros h hin. apply KernameSet.mem_spec in hin. congruence. Qed.

Lemma kn_rec_inj n n' m m' : kn_rec n m = kn_rec n' m' -> n = n' /\ m = m'.
Proof.
  intros e. pose proof (decode_kn_rec n m) as h. rewrite e, decode_kn_rec in h. now injection h as -> ->.
Qed.

Lemma const_ind_names c i : In (XDConst c) ds -> In (XDInd i) ds ->
  name_key (xc_name c) <> name_key (xi_name i).
Proof. intros hc hi e. pose proof (names_same _ _ _ _ hc hi (or_introl eq_refl) (or_introl eq_refl) e).
  discriminate. Qed.

Lemma ind_names i i' : In (XDInd i) ds -> In (XDInd i') ds -> name_key (xi_name i) = name_key (xi_name i') ->
  i = i'.
Proof. intros hi hi' e.
  pose proof (names_same _ _ _ _ hi hi' (or_introl eq_refl) (or_introl eq_refl) e) as h. now injection h. Qed.

(** The constructor keys marked done after an inductive is pushed. *)
Definition add_dones (ks : list kername) (st : istate) : istate :=
  fold_left (fun st k => set_done st (KernameSet.add k (st_done st))) ks st.

Lemma add_dones_spec ks st :
  st_decls (add_dones ks st) = st_decls st /\ st_busy (add_dones ks st) = st_busy st /\
  st_globals (add_dones ks st) = st_globals st /\
  forall k, KernameSet.In k (st_done (add_dones ks st)) <-> In k ks \/ KernameSet.In k (st_done st).
Proof.
  induction ks as [|k0 ks ih] in st |- *; cbn [add_dones fold_left].
  { split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros k.
    split; [now right|intros [[]|h]; exact h]. }
  destruct (ih (set_done st (KernameSet.add k0 (st_done st)))) as (h1 & h2 & h3 & h4).
  unfold add_dones in h1, h2, h3, h4. rewrite h1, h2, h3. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|].
  intros k. rewrite h4. cbn. rewrite ks_add. split; intros h; intuition (subst; auto).
Qed.

(** The end of [step_ensure] for a declaration [d] built in [st_b] from
    [st], pushed as [kp] ([key] for a constant or an inductive type, the
    recursor's name for a recursor, the certificate of a quotient
    primitive, pushed after the primitive); the certificates and
    quotient primitives pushed in between are of [key] or of
    declarations neither built nor being built in [st]. *)
Lemma ensure_final st st_b key kp d ks :
  let st_p := add_dones ks (push st_b kp d) in
  let st_f := set_done (set_busy st_p (KernameSet.remove key (st_busy st_p))) (KernameSet.add key (st_done
    st_p)) in
  Inv st -> KernameSet.mem key (st_done st) = false -> KernameSet.mem key (st_busy st) = false ->
  ((exists c m, In (XDConst c) ds /\ key = kn (xc_name c) m /\ kp = key /\ good_const c m d /\ ks = []) \/
   (exists i m, In (XDInd i) ds /\ key = kn (xi_name i) m /\ kp = key /\ good_ind (certified st_b m) i m d /\
      ks = ctor_keys i m) \/
   (exists i r m, rec_in i r /\ key = kn (xrec_name r) m /\ kp = kn_rec (xrec_name r) m /\ good_rec i r m d /\
      ks = []) \/
   (exists q m, In (XDQuot q) ds /\ key = kn (xq_name q) m /\ kp = quot_cert_of key /\ good_qcert q m d /\
      ks = [] /\ ~ In kp (map fst (st_decls st_b)) /\ In key (map fst (st_decls st_b)))) ->
  Inv st_b -> ext (set_busy st (KernameSet.add key (st_busy st))) st_b ->
  Forall (ref_ok st_b) (decl_refs d) ->
  (forall k, In k (map fst (st_decls st_b)) -> In k (map fst (st_decls st)) \/
     (forall i c m, In (XDInd i) ds -> In c (xi_ctors i) -> k = ctor_params_name (xk_name c) m ->
       ~ in_db (kn (xi_name i) m) st \/ kn (xi_name i) m = key) /\
     (forall q m, In (XDQuot q) ds -> qkey q m k ->
       ~ in_db (kn (xq_name q) m) st \/ kn (xq_name q) m = key)) ->
  Inv st_f /\ ext st st_f /\ cfresh st st_f /\ KernameSet.In key (st_done st_f).
Proof.
  intros st_p st_f hi hd hb hkd hib hx hrd hcf.
  destruct (add_dones_spec ks (push st_b kp d)) as (hpd & hpb & hpg & hpk).
  apply ks_mem_false in hd, hb. pose proof hib as hib'. destruct hib as (nd & good & dn & bk & rf & gl & gg).
  destruct hx as (xb & xd & xn & xk). cbn [st_busy st_done set_busy st_decls] in xb, xd, xn, xk.
  assert (hkb : ~ KernameSet.In key (st_done st_b)).
  { intros h. destruct (xn key h) as [h'|h']; [exact (hd h')|apply h'; apply ks_add; now left]. }
  assert (hkp : ~ In kp (map fst (st_decls st_b))).
  { intros hp. apply hkb.
    destruct hkd as [(c' & m' & hc' & -> & -> & _)|[(i' & m' & hi' & -> & -> & _)|
      [(i' & r' & m' & _ & -> & -> & _)|(q & m' & _ & _ & _ & _ & _ & hn & _)]]];
      [exact (pushed_kn_done' _ (XDConst c') _ hib' hc' (fun q e => ltac:(discriminate e)) hp)|
       exact (pushed_kn_done' _ (XDInd i') _ hib' hi' (fun q e => ltac:(discriminate e)) hp)| |
       exfalso; exact (hn hp)].
    apply in_map_iff in hp as ([k d'] & e & hp). cbn in e. subst k.
    destruct (good _ _ hp) as [(c & m & _ & e & _)|[(i & m & _ & e & _)|[(i & r & m & _ & e & _ & h)|
      [(i & c & m & _ & _ & e & _)|[(q & m & _ & e & _)|(q & m & _ & e & _)]]]]];
      [exfalso; exact (kn_kn_rec _ _ _ _ (eq_sym e))|exfalso; exact (kn_kn_rec _ _ _ _ (eq_sym e))| |
       exfalso; exact (cert_kn_rec _ _ _ _ (eq_sym e))|exfalso; exact (kn_kn_rec _ _ _ _ (eq_sym e))|
       exfalso; exact (qcert_kn_rec _ _ _ (eq_sym e))].
    apply kn_rec_inj in e as [e1 e2]. now rewrite e1, e2. }
  assert (hkpc : forall n m, kp <> ctor_params_name n m).
  { intros n m e. destruct hkd as [(c' & m' & _ & -> & -> & _)|[(i' & m' & _ & -> & -> & _)|
      [(i' & r' & m' & _ & -> & -> & _)|(q & m' & _ & -> & -> & _)]]];
      [exact (cert_kn _ _ _ _ (eq_sym e))|exact (cert_kn _ _ _ _ (eq_sym e))|
       exact (cert_kn_rec _ _ _ _ (eq_sym e))|exact (qcert_cert _ _ _ e)]. }
  assert (hkpq : forall q m, In (XDQuot q) ds -> qkey q m kp -> kn (xq_name q) m = key).
  { intros q m hq hk. destruct hkd as [(c' & m' & hc' & -> & -> & _)|[(i' & m' & hi' & -> & -> & _)|
      [(i' & r' & m' & _ & -> & -> & _)|(q' & m' & hq' & -> & -> & _)]]];
      (destruct hk as [e|e]; [| ]).
    - exfalso. exact (qcert_kn _ _ _ (eq_sym e)).
    - apply kn_inj in e as [e _]. pose proof (quot_decl q _ hq hc' (f_equal name_key (eq_sym e))).
      discriminate.
    - exfalso. exact (qcert_kn _ _ _ (eq_sym e)).
    - apply kn_inj in e as [e _]. pose proof (quot_decl q _ hq hi' (f_equal name_key (eq_sym e))).
      discriminate.
    - exfalso. exact (qcert_kn_rec _ _ _ (eq_sym e)).
    - exfalso. exact (kn_kn_rec _ _ _ _ (eq_sym e)).
    - apply qcert_inj in e as [e1 e2]. now rewrite e1, e2.
    - exfalso. exact (qcert_kn _ _ _ e). }
  assert (hdecls : st_decls st_f = (kp, d) :: st_decls st_b)
    by (unfold st_f, st_p; cbn [st_decls set_done set_busy]; rewrite hpd; reflexivity).
  assert (hglob : st_globals st_f = KernameMap.add kp d (st_globals st_b))
    by (unfold st_f, st_p; cbn [st_globals set_done set_busy]; rewrite hpg; reflexivity).
  assert (hbusy : forall k, KernameSet.In k (st_busy st_f) <-> KernameSet.In k (st_busy st)).
  { intros k. unfold st_f, st_p. cbn [st_busy set_done set_busy]. rewrite ks_remove, hpb. cbn [st_busy push].
    rewrite xb, ks_add. split.
    - intros [[h|h] hn]; [contradiction|exact h].
    - intros h. split; [now right|]. intros ->. exact (hb h). }
  assert (hdone : forall k,
    KernameSet.In k (st_done st_f) <-> k = key \/ In k ks \/ KernameSet.In k (st_done st_b)).
  { intros k. unfold st_f, st_p. cbn [st_done set_done set_busy]. rewrite ks_add, hpk. cbn [st_done push].
    tauto. }
  assert (hks : forall k, In k ks -> exists i m, In (XDInd i) ds /\ key = kn (xi_name i) m /\ kp = key /\
      In k (ctor_keys i m)).
  { intros k hk. destruct hkd as [(c & m & _ & _ & _ & _ & ->)|[(i & m & hi' & e & ep & _ & ->)|
      [(i & r & m & _ & _ & _ & _ & ->)|(q & m & _ & _ & _ & _ & -> & _)]]];
      [destruct hk|now exists i, m|destruct hk|destruct hk]. }
  assert (hksb : forall k, In k ks -> ~ KernameSet.In k (st_busy st)).
  { intros k hk hbk. destruct (hks k hk) as (i & m & hi' & _ & _ & hk').
    unfold ctor_keys in hk'. apply in_map_iff in hk' as (c & <- & hc).
    destruct hi as (_ & _ & _ & bk0 & _).
    destruct (bk0 _ hbk) as [(d0 & m0 & hd0 & e)|(i0 & r0 & m0 & hr0 & e)];
      unfold decl_key in e; apply kn_inj in e as [e _].
    - exact (ctor_not_decl ds d0 i c Hnames hd0 hi' hc (f_equal name_key e)).
    - exact (rec_not_ctor i0 r0 i c hr0 hi' hc (f_equal name_key (eq_sym e))). }
  assert (hdb : forall k, in_db k st_b -> in_db k st_f).
  { intros k [h|h].
    - left. apply hdone. now right; right.
    - apply xb, ks_add in h as [->|h]; [left; apply hdone; now left|right; now apply hbusy]. }
  assert (hcert : forall m c, certified st_b m c -> certified st_f m c).
  { intros m c h. unfold certified. rewrite hdecls. now right. }
  assert (hrefs : forall l, Forall (ref_ok st_b) l -> Forall (ref_ok st_f) l).
  { intros l hl. eapply Forall_impl; [exact hl|].
    intros k' [[h1 h2]|(i & r & m & hr' & e & h)].
    - left. split; [exact (hdb _ h1)|exact h2].
    - right. exists i, r, m. split; [exact hr'|]. split; [exact e|exact (hdb _ h)]. }
  split; [|split; [|split]].
  - split; [|split; [|split; [|split; [|split; [|split]]]]].
    + rewrite hdecls. cbn [map fst]. constructor; [exact hkp|exact nd].
    + rewrite hdecls. intros k d' [[= <- <-]|h].
      * destruct hkd as [(c & m & hc & e & -> & hg & _)|[(i & m & hi' & e & -> & hg & _)|
          [(i & r & m & hr & e & -> & hg & _)|(q & m & hq & e & -> & hg & _)]]].
        -- left. exists c, m. split; [exact hc|]. split; [exact e|]. split; [exact hg|]. apply hdone.
        now left.
        -- right; left. exists i, m. split; [exact hi'|]. split; [exact e|].
           split; [exact (good_ind_mono _ _ _ _ _ (hcert m) hg)|]. apply hdone. now left.
        -- right; right; left. exists i, r, m. split; [exact hr|]. split; [reflexivity|]. split; [exact hg|].
           apply hdone. left. now symmetry.
        -- do 5 right. exists q, m. split; [exact hq|]. split; [now rewrite e|]. split; [exact hg|].
           left. apply hdone. left. now symmetry.
      * destruct (good _ _ h) as [(c & m & a1 & a2 & a3 & a4)|[(i & m & a1 & a2 & a3 & a4)|
          [(i & r & m & a1 & a2 & a3 & a4)|[(i & c & m & a1 & a2 & a3 & a4 & a5)|
          [(q & m & a1 & a2 & a3 & a4 & a5)|(q & m & a1 & a2 & a3 & a4)]]]]].
        -- left. exists c, m. split; [exact a1|]. split; [exact a2|]. split; [exact a3|]. apply hdone.
           now right; right.
        -- right; left. exists i, m. split; [exact a1|]. split; [exact a2|].
           split; [exact (good_ind_mono _ _ _ _ _ (hcert m) a3)|]. apply hdone. now right; right.
        -- right; right; left. exists i, r, m. split; [exact a1|]. split; [exact a2|]. split; [exact a3|].
           apply hdone. now right; right.
        -- right; right; right; left. exists i, c, m. split; [exact a1|]. split; [exact a2|].
           split; [exact a3|]. split; [exact a4|exact (hdb _ a5)].
        -- do 4 right; left. exists q, m. split; [exact a1|]. split; [exact a2|]. split; [exact a3|].
           split; [exact (hdb _ a4)|]. intros hdk. cbn [map fst].
           apply hdone in hdk as [ek|[hk|hk]]; [|exfalso|right; exact (a5 hk)].
           ++ assert (hkk : In kp (map fst (st_decls st_b)) -> False) by exact hkp.
              destruct hkd as [(c & m' & _ & e & e' & _)|[(i & m' & _ & e & e' & _)|
                [(i & r & m' & hr & e & e' & _)|(q' & m' & _ & e & e' & _)]]].
              ** exfalso. apply hkk. rewrite e', <- ek. apply in_map_iff. now exists (k, d').
              ** exfalso. apply hkk. rewrite e', <- ek. apply in_map_iff. now exists (k, d').
              ** exfalso. rewrite <- ek, a2 in e. apply kn_inj in e as [e _].
                 exact (rec_not_decl i r (XDQuot q) hr a1 (f_equal name_key (eq_sym e))).
              ** left. now rewrite e', ek.
           ++ destruct (hks k hk) as (i & m' & hi' & _ & _ & hk'). unfold ctor_keys in hk'.
              apply in_map_iff in hk' as (c & e & hc). rewrite a2 in e. apply kn_inj in e as [e _].
              exact (ctor_not_decl ds (XDQuot q) i c Hnames a1 hi' hc (f_equal name_key e)).
        -- do 5 right. exists q, m. split; [exact a1|]. split; [exact a2|]. split; [exact a3|].
           exact (hdb _ a4).
    + intros k hk. rewrite hdecls. cbn [map fst]. apply hdone in hk as [->|[hk|hk]].
      * destruct hkd as [(c & m & _ & _ & -> & _)|[(i & m & _ & _ & -> & _)|[(i & r & m & hr & e & -> & _)|
          (q & m & hq & e & -> & _ & _ & _ & hqp)]]]; [left; now left|left; now left| |].
        -- right; right. exists i, r, m. split; [exact hr|]. split; [exact e|now left].
        -- left. right. exact hqp.
      * right; left. destruct (hks k hk) as (i & m & hi' & e & ep & hk'). exists i, m. split; [exact hi'|].
        split; [|exact hk']. left. now rewrite ep, e.
      * destruct (dn k hk) as [h|[(i & m & hi' & h1 & h2)|(i & r & m & hr & e & h)]].
        -- left. now right.
        -- right; left. exists i, m. split; [exact hi'|]. split; [now right|exact h2].
        -- right; right. exists i, r, m. split; [exact hr|]. split; [exact e|now right].
    + intros k hk. apply hbusy in hk. destruct hi as (_ & _ & _ & bk0 & _). exact (bk0 k hk).
    + rewrite hdecls. intros k d' hin hnp.
      assert (hr : Forall (ref_ok st_b) (decl_refs d'))
        by (destruct hin as [[= <- <-]|hin]; [exact hrd|exact (rf _ _ hin hnp)]).
      exact (hrefs _ hr).
    + intros i m mb b hi' hf hb' hl. rewrite hglob in hf.
      apply find_add in hf as [[e e']|hf]; [|exact (gl _ _ _ _ hi' hf hb' hl)].
      subst d. destruct hkd as [(c & m' & hc & -> & -> & _)|[(i0 & m' & hi0 & -> & -> & hg & _)|
        [(i0 & r & m' & _ & -> & -> & _)|(q & m' & _ & -> & -> & _)]]].
      * apply kn_inj in e as [e _]. exfalso. exact (const_ind_names c i hc hi' (f_equal name_key (eq_sym e))).
      * apply kn_inj in e as [e <-]. rewrite (ind_names i i0 hi' hi0 (f_equal name_key e)).
        exact (good_ind_mono _ _ _ _ _ (fun _ _ => I) hg).
      * exfalso. exact (kn_kn_rec _ _ _ _ e).
      * exfalso. exact (qcert_kn _ _ _ (eq_sym e)).
    + intros k mb hf. rewrite hglob in hf. apply find_add in hf as [[e e']|hf]; [|exact (gg _ _ hf)].
      subst d. destruct hkd as [(c & m' & hc & -> & -> & hg & _)|[(i0 & m' & hi0 & -> & -> & hg & _)|
        [(i0 & r & m' & _ & -> & -> & hg & _)|(q & m' & _ & -> & -> & hg & _)]]].
      * destruct hg as (_ & _ & _ & _ & cb & e'' & _). discriminate e''.
      * subst k. exists (xi_name i0), m'. split; [reflexivity|]. exact (quot_kn_ne _ _ (Hds _ hi0)).
      * destruct hg as (_ & _ & _ & _ & cb & e'' & _). discriminate e''.
      * destruct hg as (_ & _ & _ & _ & cb & _ & _ & e'' & _). discriminate e''.
  - split; [exact hbusy|]. split; [|split].
    + intros k h. apply hdone. right; right. apply xd. exact h.
    + intros k h. apply hdone in h as [->|[hk|hk]]; [now right|right; exact (hksb k hk)|].
      destruct (xn k hk) as [h'|h']; [now left|]. right. intros hk'. apply h', ks_add. now right.
    + intros k h. rewrite hdecls. right. exact (xk k h).
  - intros k hk. rewrite hdecls in hk. destruct hk as [<-|hk].
    + right. split; [intros i c m _ _ e; exfalso; exact (hkpc _ _ e)|].
      intros q m hq hqk. rewrite (hkpq q m hq hqk). intros [h'|h']; [exact (hd h')|exact (hb h')].
    + destruct (hcf k hk) as [h|[h h']]; [now left|]. right. split.
      * intros i c m hi' hc e. destruct (h i c m hi' hc e) as [h''|e']; [exact h''|]. rewrite e'.
        intros [h''|h'']; [exact (hd h'')|exact (hb h'')].
      * intros q m hq hqk. destruct (h' q m hq hqk) as [h''|e']; [exact h''|]. rewrite e'.
        intros [h''|h'']; [exact (hd h'')|exact (hb h'')].
  - apply hdone. now left.
Qed.

Lemma rwp_translate_annotated {B} st env e (k : term * istate -> M B) P :
  Inv st -> core_e e ->
  (forall t t' st', Inv st' -> ext st st' -> cfresh st st' -> tr syms env e = IOk t -> plainb t = true ->
     plainb t' = true -> erase_relevance t' = erase_relevance t -> Forall (ref_ok st') (term_refs t') ->
     rwp (k (t', st')) (okQ P)) ->
  rwp (mbind (translate_annotated st env e) k) (okQ P).
Proof.
  intros hi hc h. apply owp_mbind. unfold translate_annotated.
  apply rwp_translate; [exact hi|exact hc|]. intros t st' hi' hx hf ht hp hr. pair_red.
  apply rwp_annotate. intros t' ha. destruct (ha (plain_rshb _ hp)) as (hr' & he').
  destruct (ann_plain _ _ hr' he' hp) as [hp' he]. apply owp_mret.
  apply (h t t' st' hi' hx hf ht hp hp' he). rewrite <- term_refs_erase, he, term_refs_erase. exact hr.
Qed.

Lemma inv_genv st : Inv st -> genv_ok (st_globals st).
Proof.
  intros (_ & _ & _ & _ & _ & _ & h) k mb hf. exact (h k mb hf).
Qed.

Lemma rwp_translate_annotated_p {B} st env e (k : term * istate -> M B) P :
  Inv st ->
  (forall t t' st', Inv st' -> ext st st' -> cfresh st st' -> tr syms env e = IOk t -> pplain t -> ann t t' ->
     Forall (ref_ok st') (term_refs t') -> rwp (k (t', st')) (okQ P)) ->
  rwp (mbind (translate_annotated st env e) k) (okQ P).
Proof.
  intros hi h. apply owp_mbind. unfold translate_annotated.
  apply rwp_translate_p; [exact hi|]. intros t st' hi' hx hf ht hq _ hr. pair_red.
  apply rwp_annotate_ann. intros t' _ ha. specialize (ha (inv_genv _ hi') hq). apply owp_mret.
  apply (h t t' st' hi' hx hf ht hq ha). now rewrite (ann_refs _ _ ha).
Qed.

(** *** Translation once per stamp ([tmemo])

    A skeleton is coherent with a ghost table [H] from its stamps to
    expressions.  Mismatched shapes are allowed: [tmemo] falls back there. *)
Fixpoint sk_wf (H : positive -> option xexpr) (e : xexpr) (k : xsk) {struct k} : Prop :=
  match k with
  | SkNone => True
  | SkLeaf s => H s = Some e
  | SkApp s kf kx => H s = Some e /\ match e with XApp f x => sk_wf H f kf /\ sk_wf H x kx | _ => True end
  | SkBind s ka kb => H s = Some e /\ match e with
      | XLam _ a b | XPi _ a b => sk_wf H a ka /\ sk_wf H b kb | _ => True end
  | SkLet s ka kv kb => H s = Some e /\ match e with
      | XLet _ a v b => sk_wf H a ka /\ sk_wf H v kv /\ sk_wf H b kb | _ => True end
  | SkProj s kc => H s = Some e /\ match e with XProj _ _ c => sk_wf H c kc | _ => True end
  end.

Lemma sk_wf_stamp H e k s : sk_wf H e k -> sk_stamp k = Some s -> H s = Some e.
Proof. destruct k; cbn; intros h [= <-]; first [exact h|exact (proj1 h)]. Qed.

Definition csk_wf (c : xconst) (k : csk) : Prop :=
  (exists H, sk_wf H (xc_type c) (csk_type k)) /\
  (forall e, xc_body c = Some e -> exists H, sk_wf H e (csk_body k)).

(** The skeletons of the input constants are coherent.  The import paths
    pass the empty table ([sks_empty_wf]). *)
Hypothesis Hsks : forall c k, In (XDConst c) ds ->
  KernameMap.find (name_key (xc_name c)) sks = Some k -> csk_wf c k.

Lemma csk_of_wf c : In (XDConst c) ds ->
  csk_wf c (match KernameMap.find (name_key (xc_name c)) sks with Some k => k | None => csk_none end).
Proof.
  intros hin. destruct KernameMap.find as [k|] eqn:hf; [exact (Hsks c k hin hf)|].
  split; [now exists (fun _ => None)|]. intros e _. now exists (fun _ => None).
Qed.

Fixpoint kids_ok (P : term -> tsk -> Prop) (ks : list tsk) (ts : list term) : Prop :=
  match ks, ts with
  | [], [] => True
  | k :: ks, t :: ts => P t k /\ kids_ok P ks ts
  | _, _ => False
  end.

(** A term skeleton: each stamped node is the stored translation of its stamp. *)
Fixpoint tk_wf (m : tmemo_table) (t : term) (k : tsk) {struct k} : Prop :=
  match k with
  | TkL => True
  | TkN s ks => StampMemo.find s m = Some (t, TkN s ks) /\ kids_ok (tk_wf m) ks (tsub t)
  end.

Definition tm_sub (m m' : tmemo_table) : Prop :=
  forall s p, StampMemo.find s m = Some p -> StampMemo.find s m' = Some p.

Lemma tm_sub_refl m : tm_sub m m.
Proof. now intros s p h. Qed.

Lemma tm_sub_trans m1 m2 m3 : tm_sub m1 m2 -> tm_sub m2 m3 -> tm_sub m1 m3.
Proof. intros h1 h2 s p h. exact (h2 _ _ (h1 _ _ h)). Qed.

Lemma kids_ok_mono (P Q : term -> tsk -> Prop) ks ts :
  (forall t k, P t k -> Q t k) -> kids_ok P ks ts -> kids_ok Q ks ts.
Proof.
  intros h. induction ks as [|k ks ih] in ts |- *; destruct ts as [|t ts]; cbn; try easy.
  all: intros [h1 h2]; split; [exact (h _ _ h1)|exact (ih _ h2)].
Qed.

Lemma kids_ok_app P k1 k2 t1 t2 : kids_ok P k1 t1 -> kids_ok P k2 t2 -> kids_ok P (k1 ++ k2) (t1 ++ t2).
Proof.
  induction k1 as [|k k1 ih] in t1 |- *; destruct t1 as [|t t1]; cbn; try easy.
  all: intros [h1 h2] h3; split; [exact h1|exact (ih _ h2 h3)].
Qed.

Lemma kids_ok_leaves m ts : kids_ok (tk_wf m) (map (fun _ => TkL) ts) ts.
Proof. induction ts as [|t ts ih]; cbn; [exact I|split; [exact I|exact ih]]. Qed.

Fixpoint tk_wf_mono m m' (h : tm_sub m m') t k {struct k} : tk_wf m t k -> tk_wf m' t k :=
  match k return tk_wf m t k -> tk_wf m' t k with
  | TkL => fun x => x
  | TkN s ks => fun hk => conj (h _ _ (proj1 hk))
      ((fix go (ks : list tsk) (ts : list term) {struct ks} :
          kids_ok (tk_wf m) ks ts -> kids_ok (tk_wf m') ks ts :=
         match ks, ts return kids_ok (tk_wf m) ks ts -> kids_ok (tk_wf m') ks ts with
         | [], [] => fun x => x
         | k :: ks, t :: ts => fun hk => conj (tk_wf_mono m m' h t k (proj1 hk)) (go ks ts (proj2 hk))
         | [], _ :: _ => fun x => x
         | _ :: _, [] => fun x => x
         end) ks (tsub t) (proj2 hk))
  end.

Lemma tk_app_kids_ok m f x kf kx : tk_wf m f kf -> tk_wf m x kx ->
  kids_ok (tk_wf m) (tk_app_kids f kf kx) (tsub (app f [x])).
Proof.
  intros hf hx. unfold app. destruct f; cbn [mkApps tk_app_kids tsub];
    try (split; [exact hf|split; [exact hx|exact I]]).
  destruct kf as [|s ks].
  - split; [exact I|]. apply kids_ok_app; [apply kids_ok_leaves|split; [exact hx|exact I]].
  - destruct hf as [_ hk]. cbn [tsub] in hk. destruct ks as [|kg kys]; [destruct hk|].
    destruct hk as [hg hk]. split; [exact hg|]. apply kids_ok_app; [exact hk|split; [exact hx|exact I]].
Qed.

(** What the memo stores: the [CTranslate] facts of an expression of [H]. *)
Definition TMinv (H : positive -> option xexpr) (env : uenv) (st : istate) (m : tmemo_table) : Prop :=
  forall s t k, StampMemo.find s m = Some (t, k) -> exists e, H s = Some e /\
    tr syms env e = IOk t /\ pplain t /\ (core_e e -> plainb t = true) /\
    Forall (ref_ok st) (term_refs t) /\ tk_wf m t k.

Lemma TMinv_ext H env st st' m : ext st st' -> TMinv H env st m -> TMinv H env st' m.
Proof.
  intros hx h s t k hf. destruct (h s t k hf) as (e & h1 & h2 & h3 & h4 & h5 & h6).
  exists e. split; [exact h1|]. split; [exact h2|]. split; [exact h3|]. split; [exact h4|].
  split; [exact (refs_ext _ _ _ hx h5)|exact h6].
Qed.

Lemma TMinv_empty H env st : TMinv H env st (StampMemo.empty _).
Proof. intros s t k hf. rewrite StampMemo.gempty in hf. discriminate hf. Qed.

(** The postcondition of [tmemo]: [run_post (CTranslate st env e)], and the memo. *)
Definition tm_post (H : positive -> option xexpr) (env : uenv) (e : xexpr) (st : istate) (m : tmemo_table)
    (r : term * tsk * istate * tmemo_table) : Prop :=
  let '(t, kt, st', m') := r in
  Inv st' /\ ext st st' /\ cfresh st st' /\ tr syms env e = IOk t /\ pplain t /\
  (core_e e -> plainb t = true) /\ Forall (ref_ok st') (term_refs t) /\
  TMinv H env st' m' /\ tm_sub m m' /\ tk_wf m' t kt.

Lemma rwp_tm_ret H env e st0 m0 s t kids st m :
  Inv st -> ext st0 st -> cfresh st0 st -> tr syms env e = IOk t -> pplain t ->
  (core_e e -> plainb t = true) -> Forall (ref_ok st) (term_refs t) ->
  TMinv H env st m -> tm_sub m0 m -> H s = Some e -> kids_ok (tk_wf m) kids (tsub t) ->
  rwp (tm_ret s t kids st m) (okQ (tm_post H env e st0 m0)).
Proof.
  intros hi hx hf ht hq hc hr hm hs he hk. unfold tm_ret, tm_store.
  destruct (StampMemo.find s m) as [[t0 k0]|] eqn:h0; pair_red.
  - destruct (hm _ _ _ h0) as (e0 & he0 & ht0 & _ & _ & _ & hk0).
    rewrite he in he0. injection he0 as <-. rewrite ht in ht0. injection ht0 as <-.
    apply owp_mret. unfold tm_post. pair_red.
    split; [exact hi|]. split; [exact hx|]. split; [exact hf|]. split; [exact ht|]. split; [exact hq|].
    split; [exact hc|]. split; [exact hr|]. split; [exact hm|]. split; [exact hs|exact hk0].
  - set (m' := StampMemo.add s (t, TkN s kids) m).
    assert (hsub : tm_sub m m').
    { intros s' p hp. unfold m'. rewrite StampMemo.gso; [exact hp|]. intros ->. congruence. }
    assert (hw : tk_wf m' t (TkN s kids)).
    { cbn [tk_wf]. split; [apply StampMemo.gss|]. exact (kids_ok_mono _ _ _ _ (tk_wf_mono _ _ hsub) hk). }
    apply owp_mret. unfold tm_post. pair_red.
    split; [exact hi|]. split; [exact hx|]. split; [exact hf|]. split; [exact ht|]. split; [exact hq|].
    split; [exact hc|]. split; [exact hr|]. split; [|split; [exact (tm_sub_trans _ _ _ hs hsub)|exact hw]].
    intros s' t' k' hf'. destruct (Pos.eq_dec s' s) as [->|hne].
    + unfold m' in hf'. rewrite StampMemo.gss in hf'. injection hf' as <- <-.
      exists e. split; [exact he|]. split; [exact ht|]. split; [exact hq|]. split; [exact hc|].
      split; [exact hr|exact hw].
    + unfold m' in hf'. rewrite StampMemo.gso in hf' by exact hne.
      destruct (hm _ _ _ hf') as (e' & h1 & h2 & h3 & h4 & h5 & h6).
      exists e'. split; [exact h1|]. split; [exact h2|]. split; [exact h3|]. split; [exact h4|].
      split; [exact h5|exact (tk_wf_mono _ _ hsub _ _ h6)].
Qed.

Lemma rwp_tm_bind {B} (o : M (term * tsk * istate * tmemo_table)) (Q : _ -> Prop) (k : _ -> M B) P :
  rwp o (okQ Q) -> (forall r, Q r -> rwp (k r) (okQ P)) -> rwp (mbind o k) (okQ P).
Proof.
  intros h hk. apply owp_mbind. eapply owp_mono; [|exact h].
  intros [r| |] hr; cbn [okQ] in hr |- *; [exact (hk r hr)|easy|easy].
Qed.

Ltac tm_fall hi hm hs :=
  apply rwp_translate_p; [exact hi|]; intros ?t ?st' ?hi' ?hx ?hf ?ht ?hq ?hc ?hr; pair_red;
  eapply rwp_tm_ret; [eassumption|eassumption|eassumption|eassumption|eassumption|eassumption|eassumption|
    eapply TMinv_ext; eassumption|apply tm_sub_refl|exact hs|apply kids_ok_leaves].

Lemma rwp_tmemo H env e : forall st m k, Inv st -> TMinv H env st m -> sk_wf H e k ->
  rwp (tmemo st env m e k) (okQ (tm_post H env e st m)).
Proof.
  induction e as [i|l|n us|f ihf x ihx|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|tn j c ihc|s0|s0];
    intros st m k hi hm hk; cbn [tmemo];
    (destruct (sk_stamp k) as [s|] eqn:hks;
     [|apply rwp_translate_p; [exact hi|]; intros t st' hi' hx hf ht hq hc hr; pair_red;
       apply owp_mret; unfold tm_post; pair_red;
       split; [exact hi'|]; split; [exact hx|]; split; [exact hf|]; split; [exact ht|]; split; [exact hq|];
       split; [exact hc|]; split; [exact hr|]; split; [exact (TMinv_ext _ _ _ _ _ hx hm)|];
       split; [apply tm_sub_refl|exact I]]);
    pose proof (sk_wf_stamp _ _ _ _ hk hks) as hs;
    (destruct (StampMemo.find s m) as [[t0 kt0]|] eqn:hfs;
     [destruct (hm _ _ _ hfs) as (e0 & he0 & ht0 & hq0 & hc0 & hr0 & hk0);
      rewrite hs in he0; injection he0 as <-;
      apply owp_mret; unfold tm_post; pair_red;
      split; [exact hi|]; split; [apply ext_refl|]; split; [apply cfresh_refl|]; split; [exact ht0|];
      split; [exact hq0|]; split; [exact hc0|]; split; [exact hr0|]; split; [exact hm|];
      split; [apply tm_sub_refl|exact hk0]|]);
    destruct k as [|s'|s' kf kx|s' ka kb|s' ka kv kb|s' kc]; try discriminate hks; pair_red;
    try (tm_fall hi hm hs; fail).
  - (* XApp *)
    cbn [sk_wf] in hk. destruct hk as (_ & hkf & hkx).
    eapply rwp_tm_bind; [exact (ihx st m kx hi hm hkx)|].
    intros [[[tx kx'] st1] m1] (hi1 & hx1 & hf1 & htx & hqx & hcx & hrx & hm1 & hs1 & hwx). pair_red.
    eapply rwp_tm_bind; [exact (ihf st1 m1 kf hi1 hm1 hkf)|].
    intros [[[tf kf'] st2] m2] (hi2 & hx2 & hf2 & htf & hqf & hcf & hrf & hm2 & hs2 & hwf). pair_red.
    eapply rwp_tm_ret; [exact hi2|exact (ext_trans _ _ _ hx1 hx2)|exact (cfresh_trans _ _ _ hx1 hf1 hf2)|
      |now apply pplain_app| |apply term_refs_app1; [exact hrf|exact (refs_ext _ _ _ hx2 hrx)]|
      exact hm2|exact (tm_sub_trans _ _ _ hs1 hs2)|exact hs|].
    + cbn [tr]. now rewrite htx, htf.
    + intros [hcf' hcx']. apply plainb_app; auto.
    + apply tk_app_kids_ok; [exact hwf|exact (tk_wf_mono _ _ hs2 _ _ hwx)].
  - (* XLam *)
    cbn [sk_wf] in hk. destruct hk as (_ & hka & hkb).
    eapply rwp_tm_bind; [exact (ihb st m kb hi hm hkb)|].
    intros [[[tb kb'] st1] m1] (hi1 & hx1 & hf1 & htb & hqb & hpb & hrb & hm1 & hs1 & hwb). pair_red.
    eapply rwp_tm_bind; [exact (iha st1 m1 ka hi1 hm1 hka)|].
    intros [[[ta ka'] st2] m2] (hi2 & hx2 & hf2 & hta & hqa & hpa & hra & hm2 & hs2 & hwa). pair_red.
    eapply rwp_tm_ret; [exact hi2|exact (ext_trans _ _ _ hx1 hx2)|exact (cfresh_trans _ _ _ hx1 hf1 hf2)|
      |now split| |cbn [term_refs]; apply Forall_app_intro; [exact hra|exact (refs_ext _ _ _ hx2 hrb)]|
      exact hm2|exact (tm_sub_trans _ _ _ hs1 hs2)|exact hs|].
    + cbn [tr]. now rewrite htb, hta.
    + intros [hca hcb]; cbn; now rewrite hpa, hpb.
    + split; [exact hwa|split; [exact (tk_wf_mono _ _ hs2 _ _ hwb)|exact I]].
  - (* XPi *)
    cbn [sk_wf] in hk. destruct hk as (_ & hka & hkb).
    eapply rwp_tm_bind; [exact (ihb st m kb hi hm hkb)|].
    intros [[[tb kb'] st1] m1] (hi1 & hx1 & hf1 & htb & hqb & hpb & hrb & hm1 & hs1 & hwb). pair_red.
    eapply rwp_tm_bind; [exact (iha st1 m1 ka hi1 hm1 hka)|].
    intros [[[ta ka'] st2] m2] (hi2 & hx2 & hf2 & hta & hqa & hpa & hra & hm2 & hs2 & hwa). pair_red.
    eapply rwp_tm_ret; [exact hi2|exact (ext_trans _ _ _ hx1 hx2)|exact (cfresh_trans _ _ _ hx1 hf1 hf2)|
      |now split| |cbn [term_refs]; apply Forall_app_intro; [exact hra|exact (refs_ext _ _ _ hx2 hrb)]|
      exact hm2|exact (tm_sub_trans _ _ _ hs1 hs2)|exact hs|].
    + cbn [tr]. now rewrite htb, hta.
    + intros [hca hcb]; cbn; now rewrite hpa, hpb.
    + split; [exact hwa|split; [exact (tk_wf_mono _ _ hs2 _ _ hwb)|exact I]].
  - (* XLet *)
    cbn [sk_wf] in hk. destruct hk as (_ & hka & hkv & hkb).
    eapply rwp_tm_bind; [exact (ihb st m kb hi hm hkb)|].
    intros [[[tb kb'] st1] m1] (hi1 & hx1 & hf1 & htb & hqb & hpb & hrb & hm1 & hs1 & hwb). pair_red.
    eapply rwp_tm_bind; [exact (iha st1 m1 ka hi1 hm1 hka)|].
    intros [[[ta ka'] st2] m2] (hi2 & hx2 & hf2 & hta & hqa & hpa & hra & hm2 & hs2 & hwa). pair_red.
    eapply rwp_tm_bind; [exact (ihv st2 m2 kv hi2 hm2 hkv)|].
    intros [[[tv kv'] st3] m3] (hi3 & hx3 & hf3 & htv & hqv & hpv & hrv & hm3 & hs3 & hwv). pair_red.
    eapply rwp_tm_ret; [exact hi3|exact (ext_trans _ _ _ (ext_trans _ _ _ hx1 hx2) hx3)|
      exact (cfresh_trans _ _ _ (ext_trans _ _ _ hx1 hx2) (cfresh_trans _ _ _ hx1 hf1 hf2) hf3)|
      |now repeat split| | |exact hm3|exact (tm_sub_trans _ _ _ (tm_sub_trans _ _ _ hs1 hs2) hs3)|exact hs|].
    + cbn [tr]. now rewrite htb, hta, htv.
    + intros (hca & hcv & hcb); cbn; now rewrite hpa, hpb, hpv.
    + cbn [term_refs]. apply Forall_app_intro; [exact hrv|].
      apply Forall_app_intro;
        [exact (refs_ext _ _ _ hx3 hra)|exact (refs_ext _ _ _ (ext_trans _ _ _ hx2 hx3) hrb)].
    + split; [exact hwv|]. split; [exact (tk_wf_mono _ _ hs3 _ _ hwa)|].
      split; [exact (tk_wf_mono _ _ (tm_sub_trans _ _ _ hs2 hs3) _ _ hwb)|exact I].
  - (* XProj *)
    cbn [sk_wf] in hk. destruct hk as (_ & hkc).
    eapply rwp_tm_bind; [exact (ihc st m kc hi hm hkc)|].
    intros [[[tc kc'] st1] m1] (hi1 & hx1 & hf1 & htc & hqc & _ & hrc & hm1 & hs1 & hwc). pair_red.
    eapply rwp_tm_ret; [exact hi1|exact hx1|exact hf1| | |intros []| |exact hm1|exact hs1|exact hs|].
    + cbn [tr]. now rewrite htc.
    + apply pplain_var. split; [exists tn, j; apply projection_var_spec|]. now split.
    + cbn [term_refs flat_map]. now rewrite app_nil_r.
    + split; [exact I|split; [exact hwc|exact I]].
Qed.

Lemma rwp_mmap_rel {A C} (f : A -> M C) (R : A -> C -> Prop) l :
  (forall x, In x l -> rwp (f x) (okQ (R x))) -> rwp (mmap f l) (okQ (Forall2 R l)).
Proof.
  intros hf. apply owp_mmap. apply Forall_forall. exact hf.
Qed.

Ltac rwp_pure := apply owp_mbind_gen; cbn [infer whnf owp]; split; [exact I|]; intros [?| |] _; cbn [owp];
  [|exact I|exact I].

(** The relation of an argument of [annotate] with its result. *)
Definition annR (g : genv) (x y : term) : Prop :=
  (rshb x = true -> rshb y = true /\ erd y = erd x) /\ (genv_ok g -> pplain x -> ann x y).

Lemma annR_fixed g t : annotation_fixed t = true -> annR g t t.
Proof. intros h. split; [intros hr; now split|intros _ _; exact (ann_fixed _ h)]. Qed.

Lemma rwp_mmap_ann g ctx l : rwp (mmap (annotate g ctx) l) (okQ (Forall2 (annR g) l)).
Proof.
  apply owp_mmap. apply Forall_forall. intros x _. cbn [annotate owp]. split; [exact I|].
  intros [y| |] hy; cbn [okQ owp] in hy |- *; [exact hy|exact I|exact I].
Qed.

Lemma f2_annR_erd g xs ys : Forall2 (annR g) xs ys -> forallb rshb xs = true ->
  forallb rshb ys = true /\ map erd ys = map erd xs.
Proof.
  induction 1 as [|x y xs ys [r _] _ ih]; [easy|]. cbn. intros h. apply andb_prop in h as [h1 h2].
  destruct (r h1) as (r1 & r2). destruct (ih h2) as (i1 & i2). rewrite r1, i1, r2, i2. split; reflexivity.
Qed.

Lemma f2_annR_ann g xs ys : Forall2 (annR g) xs ys -> genv_ok g -> Forall pplain xs -> Forall2 ann xs ys.
Proof.
  induction 1 as [|x y xs ys [_ r] _ ih]; intros hg hq; [constructor|]. inversion hq; subst.
  constructor; [exact (r hg H1)|exact (ih hg H2)].
Qed.

Lemma rshb_var s xs : rshb (tApp (tVar s) xs) = false.
Proof. cbn. now rewrite andb_false_r. Qed.

(** *** Annotation once per stamp and context stamp ([amemo]) *)

Lemma rwp_okbind {A B} (o : M A) (Q : A -> Prop) (k : A -> M B) P :
  rwp o (okQ Q) -> (forall r, Q r -> rwp (k r) (okQ P)) -> rwp (mbind o k) (okQ P).
Proof.
  intros h hk. apply owp_mbind. eapply owp_mono; [|exact h].
  intros [r| |] hr; cbn [okQ] in hr |- *; [exact (hk r hr)|easy|easy].
Qed.

Lemma pt_find2_add2_eq {A} i j (x : A) m : pt_find2 i j (pt_add2 i j x m) = Some x.
Proof. unfold pt_find2, pt_add2. now rewrite !ParseTable.gss. Qed.

Lemma pt_find2_add2_neq {A} i j i' j' (x : A) m : (i <> i' \/ j <> j') ->
  pt_find2 i j (pt_add2 i' j' x m) = pt_find2 i j m.
Proof.
  intros h. unfold pt_find2, pt_add2. destruct (Pos.eq_dec i i') as [<-|hi].
  - rewrite ParseTable.gss. destruct h as [h|h]; [congruence|].
    rewrite ParseTable.gso by exact h. destruct (ParseTable.find i m); [reflexivity|].
    now rewrite ParseTable.gempty.
  - now rewrite ParseTable.gso by exact hi.
Qed.

Lemma ps_find2_add2_eq {A} i j (x : A) m : ps_find2 i j (ps_add2 i j x m) = Some x.
Proof. unfold ps_find2, ps_add2. now rewrite ParseTable.gss, StampMemo.gss. Qed.

Lemma ps_find2_add2_neq {A} i j i' j' (x : A) m : (i <> i' \/ j <> j') ->
  ps_find2 i j (ps_add2 i' j' x m) = ps_find2 i j m.
Proof.
  intros h. unfold ps_find2, ps_add2. destruct (Pos.eq_dec i i') as [<-|hi].
  - rewrite ParseTable.gss. destruct h as [h|h]; [congruence|].
    rewrite StampMemo.gso by exact h. destruct (ParseTable.find i m); [reflexivity|].
    now rewrite StampMemo.gempty.
  - now rewrite ParseTable.gso by exact hi.
Qed.

Lemma am_lookup_in n l c : am_lookup n l = Some c -> In (n, c) l.
Proof.
  induction l as [|[n' c'] l ih]; cbn; [discriminate|].
  destruct (Classes.eq_dec n n') as [<-|_]; [intros [= <-]; now left|intros h; right; exact (ih h)].
Qed.

Definition am_sub (a a' : amstate) : Prop :=
  (forall cs s t, am_find cs s a = Some t -> am_find cs s a' = Some t) /\
  (forall c x, ParseTable.find c (am_ctxs a) = Some x -> ParseTable.find c (am_ctxs a') = Some x).

Lemma am_sub_refl a : am_sub a a.
Proof. now split. Qed.

Lemma am_sub_trans a1 a2 a3 : am_sub a1 a2 -> am_sub a2 a3 -> am_sub a1 a3.
Proof. intros [h1 h2] [h3 h4]. split; intros; [apply h3, h1|apply h4, h2]; assumption. Qed.

(** The memo stores annotations of the translations of [TM]; each interned
    binder names the context of its parent extended by the binder. *)
Definition AMinv (g : genv) (TM : tmemo_table) (a : amstate) : Prop :=
  (forall cs s t', am_find cs s a = Some t' -> exists t k, StampMemo.find s TM = Some (t, k) /\ annR g t t') /\
  (forall cs sa l n c, pt_find2 cs sa (am_intern a) = Some l -> In (n, c) l ->
     exists a0 ctx, am_find cs sa a = Some a0 /\ ParseTable.find cs (am_ctxs a) = Some ctx /\
       ParseTable.find c (am_ctxs a) = Some (Env.vass n a0 :: ctx)).

Lemma AMinv_init g TM ctx : AMinv g TM (am_init ctx).
Proof.
  split.
  - intros cs s t'. unfold am_find, ps_find2. cbn. try rewrite ParseTable.gempty; easy.
  - intros cs sa l n c. unfold pt_find2. cbn. try rewrite ParseTable.gempty; easy.
Qed.

Lemma am_fresh_ok g TM ctx' a c a1 : AMinv g TM a -> am_fresh ctx' a = Some (c, a1) ->
  AMinv g TM a1 /\ am_sub a a1 /\ ParseTable.find c (am_ctxs a1) = Some ctx'.
Proof.
  intros [hm hi]. unfold am_fresh. destruct (ParseTable.find (am_next a) (am_ctxs a)) eqn:hn; [discriminate|].
  intros [= <- <-].
  assert (hs : forall c' x, ParseTable.find c' (am_ctxs a) = Some x ->
    ParseTable.find c' (ParseTable.add (am_next a) ctx' (am_ctxs a)) = Some x).
  { intros c' x hx. rewrite ParseTable.gso; [exact hx|]. intros ->. congruence. }
  split; [split|split; [split; [easy|exact hs]|apply ParseTable.gss]].
  - exact hm.
  - intros cs sa l n c' hl hin. destruct (hi cs sa l n c' hl hin) as (a0 & ctx & h1 & h2 & h3).
    exists a0, ctx. cbn. split; [exact h1|]. split; [exact (hs _ _ h2)|exact (hs _ _ h3)].
Qed.

Lemma am_bind_ok g TM cs ka n a' ctx a c a1 : AMinv g TM a -> ParseTable.find cs (am_ctxs a) = Some ctx ->
  (forall sa ks, ka = TkN sa ks -> am_find cs sa a = Some a') -> am_bind cs ka n a' ctx a = Some (c, a1) ->
  AMinv g TM a1 /\ am_sub a a1 /\ ParseTable.find c (am_ctxs a1) = Some (Env.vass n a' :: ctx).
Proof.
  intros hinv hcs hka. unfold am_bind. destruct ka as [|sa ks]; [apply am_fresh_ok, hinv|].
  specialize (hka sa ks eq_refl).
  set (l := match pt_find2 cs sa (am_intern a) with Some l => l | None => [] end).
  assert (hl : forall n' c', In (n', c') l -> exists a0 ctx0, am_find cs sa a = Some a0 /\
    ParseTable.find cs (am_ctxs a) = Some ctx0 /\ ParseTable.find c' (am_ctxs a) = Some (Env.vass n' a0 :: ctx0)).
  { intros n' c' hin. unfold l in hin. destruct (pt_find2 cs sa (am_intern a)) eqn:he; [|destruct hin].
    exact (proj2 hinv _ _ _ _ _ he hin). }
  destruct (am_lookup n l) as [c'|] eqn:hlk.
  - intros [= <- <-]. split; [exact hinv|]. split; [apply am_sub_refl|].
    destruct (hl _ _ (am_lookup_in _ _ _ hlk)) as (a0 & ctx0 & h1 & h2 & h3).
    rewrite hka in h1. injection h1 as <-. rewrite hcs in h2. injection h2 as <-. exact h3.
  - destruct (am_fresh (Env.vass n a' :: ctx) a) as [[c1 a2]|] eqn:hf; [|discriminate].
    intros [= <- <-]. destruct (am_fresh_ok _ _ _ _ _ _ hinv hf) as ([hm2 hi2] & [hs1 hs2] & hc).
    split; [split|split; [split; [exact hs1|exact hs2]|exact hc]].
    + exact hm2.
    + intros cs' sa' l' n' c' hl' hin. cbn in hl'.
      destruct (Pos.eq_dec cs' cs) as [->|hne1]; [destruct (Pos.eq_dec sa' sa) as [->|hne2]|].
      * rewrite pt_find2_add2_eq in hl'. injection hl' as <-. destruct hin as [[= <- <-]|hin].
        -- exists a', ctx. cbn. split; [exact (hs1 _ _ _ hka)|]. split; [exact (hs2 _ _ hcs)|exact hc].
        -- destruct (hl _ _ hin) as (a0 & ctx0 & h1 & h2 & h3). exists a0, ctx0. cbn.
           split; [exact (hs1 _ _ _ h1)|]. split; [exact (hs2 _ _ h2)|exact (hs2 _ _ h3)].
      * rewrite pt_find2_add2_neq in hl' by (right; exact hne2). exact (hi2 _ _ _ _ _ hl' hin).
      * rewrite pt_find2_add2_neq in hl' by (left; exact hne1). exact (hi2 _ _ _ _ _ hl' hin).
Qed.

Definition am_post (g : genv) (TM : tmemo_table) (t : term) (k : tsk) (cs : positive) (a : amstate)
    (r : term * amstate) : Prop :=
  let '(t', a') := r in
  annR g t t' /\ AMinv g TM a' /\ am_sub a a' /\ (forall s ks, k = TkN s ks -> am_find cs s a' = Some t').

Definition am_spec (g : genv) (TM : tmemo_table) (f : tsk -> positive -> Env.context -> term -> amstate ->
    M (term * amstate)) (k : tsk) : Prop :=
  forall cs ctx t a, AMinv g TM a -> ParseTable.find cs (am_ctxs a) = Some ctx -> tk_wf TM t k ->
    rwp (f k cs ctx t a) (okQ (am_post g TM t k cs a)).

Lemma rwp_am_list g TM f cs ctx ks : Forall (am_spec g TM f) ks -> forall ts a,
  AMinv g TM a -> ParseTable.find cs (am_ctxs a) = Some ctx -> kids_ok (tk_wf TM) ks ts ->
  rwp (am_list g f cs ctx ks ts a)
    (okQ (fun '(ts', a') => Forall2 (annR g) ts ts' /\ AMinv g TM a' /\ am_sub a a')).
Proof.
  induction 1 as [|k ks hk _ ih]; intros ts a hinv hcs hok; destruct ts as [|t ts]; cbn [kids_ok] in hok;
    try (exfalso; exact hok); unfold am_list; fold (am_list g f cs ctx).
  { apply rwp_okbind with (Q := Forall2 (annR g) []); [apply rwp_mmap_ann|].
    intros ts' hts; apply owp_mret; split; [exact hts|split; [exact hinv|apply am_sub_refl]]. }
  destruct hok as [hkt hok].
  apply rwp_okbind with (1 := hk cs ctx t a hinv hcs hkt). intros [t' a1] (ht & hinv1 & hs1 & _). pair_red.
  apply rwp_okbind with (1 := ih ts a1 hinv1 (proj2 hs1 _ _ hcs) hok). intros [ts' a2] (hts & hinv2 & hs2).
  pair_red. apply owp_mret. split; [now constructor|]. split; [exact hinv2|exact (am_sub_trans _ _ _ hs1 hs2)].
Qed.

Lemma rwp_am_body g TM f o ctx' b kb a :
  (forall c a1, o = Some (c, a1) -> AMinv g TM a1 /\ am_sub a a1 /\ ParseTable.find c (am_ctxs a1) = Some ctx') ->
  am_spec g TM f kb -> AMinv g TM a -> tk_wf TM b kb ->
  rwp (am_body g (f kb) o ctx' b a) (okQ (fun '(b', a') => annR g b b' /\ AMinv g TM a' /\ am_sub a a')).
Proof.
  intros ho hf hinv hb. unfold am_body. destruct o as [[c a1]|].
  - destruct (ho c a1 eq_refl) as (hinv1 & hs1 & hc).
    eapply owp_mono; [|exact (hf c ctx' b a1 hinv1 hc hb)].
    intros [[b' a2]| |]; cbn [okQ]; [|easy|easy]. intros (h1 & h2 & h3 & _).
    split; [exact h1|]. split; [exact h2|exact (am_sub_trans _ _ _ hs1 h3)].
  - apply rwp_annotate_ann. intros b' h1 h2. apply owp_mret. split; [now split|].
    split; [exact hinv|apply am_sub_refl].
Qed.

Lemma rwp_am_ret g TM cs s t t' k a :
  StampMemo.find s TM = Some (t, k) -> annR g t t' -> AMinv g TM a ->
  rwp (am_ret cs s t' a) (okQ (fun '(t'', a') => annR g t t'' /\ AMinv g TM a' /\ am_sub a a' /\
    am_find cs s a' = Some t'')).
Proof.
  intros hs ht [hm hi]. unfold am_ret. destruct (am_find cs s a) as [t0|] eqn:h0.
  - apply owp_mret. destruct (hm _ _ _ h0) as (t1 & k1 & h1 & h2). rewrite hs in h1. injection h1 as <- _.
    split; [exact h2|]. split; [now split|]. split; [apply am_sub_refl|exact h0].
  - apply owp_mret.
    assert (hsub : forall cs' s' x, am_find cs' s' a = Some x ->
      ps_find2 cs' s' (ps_add2 cs s t' (am_memo a)) = Some x).
    { intros cs' s' x hx. unfold am_find in hx.
      destruct (Pos.eq_dec cs' cs) as [->|hne1]; [destruct (Pos.eq_dec s' s) as [->|hne2]|].
      - unfold am_find in h0. congruence.
      - rewrite ps_find2_add2_neq by (right; exact hne2). exact hx.
      - rewrite ps_find2_add2_neq by (left; exact hne1). exact hx. }
    split; [exact ht|]. split; [split|split; [split; [exact hsub|easy]|apply ps_find2_add2_eq]].
    + intros cs' s' x hx. unfold am_find in hx. cbn in hx.
      destruct (Pos.eq_dec cs' cs) as [->|hne1]; [destruct (Pos.eq_dec s' s) as [->|hne2]|].
      * rewrite ps_find2_add2_eq in hx. injection hx as <-. now exists t, k.
      * rewrite ps_find2_add2_neq in hx by (right; exact hne2). exact (hm _ _ _ hx).
      * rewrite ps_find2_add2_neq in hx by (left; exact hne1). exact (hm _ _ _ hx).
    + intros cs' sa l n c hl hin. destruct (hi _ _ _ _ _ hl hin) as (a0 & ctx & h1 & h2 & h3).
      exists a0, ctx. split; [exact (hsub _ _ _ h1)|]. split; [exact h2|exact h3].
Qed.

Lemma annR_prod g n r a a' b b' : annR g a a' -> annR g b b' ->
  annR g (tProd n a b) (tProd (with_relevance n r) a' b').
Proof.
  intros [ha1 ha2] [hb1 hb2]. split.
  + intros hp. cbn [rshb] in hp. apply andb_prop in hp as [ha hb].
    destruct (ha1 ha) as (hpa & hea). destruct (hb1 hb) as (hpb & heb).
    cbn [rshb erd]. rewrite hpa, hpb, hea, heb. split; reflexivity.
  + intros hg [hqa hqb]. apply ann_prod; [reflexivity|exact (ha2 hg hqa)|exact (hb2 hg hqb)].
Qed.

Lemma annR_lam g n r a a' b b' : annR g a a' -> annR g b b' ->
  annR g (tLambda n a b) (tLambda (with_relevance n r) a' b').
Proof.
  intros [ha1 ha2] [hb1 hb2]. split.
  + intros hp. cbn [rshb] in hp. apply andb_prop in hp as [ha hb].
    destruct (ha1 ha) as (hpa & hea). destruct (hb1 hb) as (hpb & heb).
    cbn [rshb erd]. rewrite hpa, hpb, hea, heb. split; reflexivity.
  + intros hg [hqa hqb]. apply ann_lam; [reflexivity|exact (ha2 hg hqa)|exact (hb2 hg hqb)].
Qed.

Lemma annR_let g n r v v' a a' b b' : annR g a a' -> annR g v v' -> annR g b b' ->
  annR g (tLetIn n v a b) (tLetIn (with_relevance n r) v' a' b').
Proof.
  intros [ha1 ha2] [hv1 hv2] [hb1 hb2]. split.
  + intros hp. cbn [rshb] in hp. apply andb_prop in hp as [hp hb]. apply andb_prop in hp as [hv ha].
    destruct (ha1 ha) as (hpa & hea). destruct (hv1 hv) as (hpv & hev). destruct (hb1 hb) as (hpb & heb).
    cbn [rshb erd]. rewrite hpa, hpb, hpv, hea, heb, hev. split; reflexivity.
  + intros hg (hqv & hqa & hqb).
    apply ann_let; [reflexivity|exact (hv2 hg hqv)|exact (ha2 hg hqa)|exact (hb2 hg hqb)].
Qed.

Lemma annR_app g f f' args ys : (forall s, f <> tVar s) -> Forall2 (annR g) args ys -> annR g f f' ->
  annR g (tApp f args) (app f' ys).
Proof.
  intros hf hys [hf1 hf2]. split.
  - intros hp. cbn [rshb] in hp. rewrite !andb_true_iff in hp. destruct hp as [[[hf3 hx1] hpf] hxs].
    destruct (hf1 hpf) as (hpf' & hef). destruct (f2_annR_erd _ _ _ hys hxs) as (hpys & heys).
    assert (hne : ys <> []) by (intros ->; destruct args; [discriminate|]; inversion hys).
    assert (hnf : isApp f' = false) by (rewrite <- isApp_erd, hef, isApp_erd; now apply negb_true_iff).
    rewrite app_not_app by assumption. cbn [rshb erd]. rewrite hnf, hpf', hpys.
    split; [now destruct ys|]. now rewrite hef, heys.
  - intros hg hq. apply pplain_tApp in hq as (hf3 & hne & hqf & hqs); [|exact hf].
    pose proof (f2_annR_ann _ _ _ hys hg hqs) as hys'.
    assert (hne' : ys <> []) by (intros ->; inversion hys'; congruence).
    pose proof (ann_isApp _ _ (hf2 hg hqf) hf3) as hnf.
    rewrite app_not_app by assumption. exact (ann_app _ _ _ _ (hf2 hg hqf) hys' hnf hne').
Qed.

Fixpoint tsk_ind' (P : tsk -> Prop) (hL : P TkL) (hN : forall s ks, Forall P ks -> P (TkN s ks)) (k : tsk) :
    P k :=
  match k with
  | TkL => hL
  | TkN s ks => hN s ks ((fix go (ks : list tsk) : Forall P ks :=
      match ks with [] => Forall_nil _ | k :: ks => Forall_cons _ (tsk_ind' P hL hN k) (go ks) end) ks)
  end.

Lemma rwp_amemo g TM k : am_spec g TM (amemo g) k.
Proof.
  induction k as [|s ks ih] using tsk_ind'; intros cs ctx t a hinv hcs hk.
  { cbn [amemo]. destruct (annotation_fixed t) eqn:hfx.
    { apply owp_mret. split; [exact (annR_fixed _ _ hfx)|]. split; [exact hinv|].
      split; [apply am_sub_refl|discriminate]. }
    apply rwp_annotate_ann. intros t' h1 h2. apply owp_mret.
    split; [now split|]. split; [exact hinv|]. split; [apply am_sub_refl|discriminate]. }
  destruct hk as [hs hok]. cbn [amemo]. destruct (am_find cs s a) as [t'|] eqn:hf.
  { destruct (proj1 hinv _ _ _ hf) as (t0 & k0 & h0 & ht). rewrite hs in h0. injection h0 as <- _.
    apply owp_mret. split; [exact ht|]. split; [exact hinv|]. split; [apply am_sub_refl|].
    intros s' ks' [= <- <-]. exact hf. }
  (* the node, then the memo *)
  apply rwp_okbind with (Q := fun '(t', a') => annR g t t' /\ AMinv g TM a' /\ am_sub a a').
  2: { intros [t' a1] (ht & hinv1 & hs1). pair_red. eapply owp_mono; [|exact (rwp_am_ret g TM cs s t t' _ a1 hs ht hinv1)].
       intros [[t'' a2]| |]; cbn [okQ]; [|easy|easy]. intros (h1 & h2 & h3 & h4).
       split; [exact h1|]. split; [exact h2|]. split; [exact (am_sub_trans _ _ _ hs1 h3)|].
       intros s' ks' [= <- <-]. exact h4. }
  destruct (annotation_fixed t) eqn:hfx.
  { apply owp_mret. split; [exact (annR_fixed _ _ hfx)|]. split; [exact hinv|apply am_sub_refl]. }
  assert (fb : rwp (mlet t' := annotate g ctx t in mret (t', a))
      (okQ (fun '(t', a') => annR g t t' /\ AMinv g TM a' /\ am_sub a a'))).
  { apply rwp_annotate_ann. intros t' h1 h2. apply owp_mret. split; [now split|].
    split; [exact hinv|apply am_sub_refl]. }
  destruct t as [| | | | | n ta tb | n ta tb | n v ta tb | f args | | | | | | | | | | | | | ];
    try exact fb; cbn [tsub] in hok.
  - (* tProd *)
    destruct ks as [|ka [|kb [|]]]; try exact fb. destruct hok as (hka & hkb & _).
    apply Forall_cons_iff in ih as [iha ih']. apply Forall_cons_iff in ih' as [ihb _].
    apply rwp_okbind with (1 := iha cs ctx ta a hinv hcs hka). intros [a' a1] (ha & hinv1 & hs1 & hm1). pair_red.
    apply owp_mbind. unfold annotate_name. apply rwp_is_sprop_of. intros is_prop. apply owp_mret.
    apply rwp_okbind with (1 := rwp_am_body g TM (amemo g) _ _ tb kb a1
      (fun c a2 ho => am_bind_ok _ _ _ _ _ _ _ _ _ _ hinv1 (proj2 hs1 _ _ hcs) hm1 ho) ihb hinv1 hkb).
    intros [b' a2] (hb & hinv2 & hs2). pair_red. apply owp_mret.
    split; [exact (annR_prod _ _ _ _ _ _ _ ha hb)|]. split; [exact hinv2|exact (am_sub_trans _ _ _ hs1 hs2)].
  - (* tLambda *)
    destruct ks as [|ka [|kb [|]]]; try exact fb. destruct hok as (hka & hkb & _).
    apply Forall_cons_iff in ih as [iha ih']. apply Forall_cons_iff in ih' as [ihb _].
    apply rwp_okbind with (1 := iha cs ctx ta a hinv hcs hka). intros [a' a1] (ha & hinv1 & hs1 & hm1). pair_red.
    apply owp_mbind. unfold annotate_name. apply rwp_is_sprop_of. intros is_prop. apply owp_mret.
    apply rwp_okbind with (1 := rwp_am_body g TM (amemo g) _ _ tb kb a1
      (fun c a2 ho => am_bind_ok _ _ _ _ _ _ _ _ _ _ hinv1 (proj2 hs1 _ _ hcs) hm1 ho) ihb hinv1 hkb).
    intros [b' a2] (hb & hinv2 & hs2). pair_red. apply owp_mret.
    split; [exact (annR_lam _ _ _ _ _ _ _ ha hb)|]. split; [exact hinv2|exact (am_sub_trans _ _ _ hs1 hs2)].
  - (* tLetIn *)
    destruct ks as [|kv [|ka [|kb [|]]]]; try exact fb. destruct hok as (hkv & hka & hkb & _).
    apply Forall_cons_iff in ih as [ihv ih']. apply Forall_cons_iff in ih' as [iha ih''].
    apply Forall_cons_iff in ih'' as [ihb _].
    apply rwp_okbind with (1 := iha cs ctx ta a hinv hcs hka). intros [a' a1] (ha & hinv1 & hs1 & _). pair_red.
    apply owp_mbind. unfold annotate_name. apply rwp_is_sprop_of. intros is_prop. apply owp_mret.
    apply rwp_okbind with (1 := ihv cs ctx v a1 hinv1 (proj2 hs1 _ _ hcs) hkv).
    intros [v' a2] (hv & hinv2 & hs2 & _). pair_red.
    apply rwp_okbind with (1 := rwp_am_body g TM (amemo g) _ _ tb kb a2
      (fun c a3 ho => am_fresh_ok _ _ _ _ _ _ hinv2 ho) ihb hinv2 hkb).
    intros [b' a3] (hb & hinv3 & hs3). pair_red. apply owp_mret.
    split; [exact (annR_let _ _ _ _ _ _ _ _ _ ha hv hb)|]. split; [exact hinv3|].
    exact (am_sub_trans _ _ _ (am_sub_trans _ _ _ hs1 hs2) hs3).
  - (* tApp *)
    destruct ks as [|kf kxs]; [destruct f; try destruct args; exact fb|]. destruct hok as (hkf & hkxs).
    apply Forall_cons_iff in ih as [ihf ihxs].
    assert (gen : (forall sv, f <> tVar sv) ->
      rwp (mlet (xs, a) := am_list g (amemo g) cs ctx kxs args a in
           mlet (f', a) := amemo g kf cs ctx f a in mret (app f' xs, a))
        (okQ (fun '(t', a') => annR g (tApp f args) t' /\ AMinv g TM a' /\ am_sub a a'))).
    { intros hfv. apply rwp_okbind with (1 := rwp_am_list g TM (amemo g) cs ctx kxs ihxs args a hinv hcs hkxs).
      intros [xs' a1] (hxs & hinv1 & hs1). pair_red.
      apply rwp_okbind with (1 := ihf cs ctx f a1 hinv1 (proj2 hs1 _ _ hcs) hkf).
      intros [f' a2] (hf' & hinv2 & hs2 & _). pair_red. apply owp_mret.
      split; [exact (annR_app _ _ _ _ _ hfv hxs hf')|]. split; [exact hinv2|exact (am_sub_trans _ _ _ hs1 hs2)]. }
    destruct f as [|sv| | | | | | | | | | | | | | | | | | | | ];
      try exact (gen ltac:(intros ? ?; discriminate)).
    exact fb.
Qed.

Lemma rwp_translate_annotated_sk_p {B} st env e k (kk : term * istate -> M B) P :
  Inv st -> (exists H, sk_wf H e k) ->
  (forall t t' st', Inv st' -> ext st st' -> cfresh st st' -> tr syms env e = IOk t -> pplain t -> ann t t' ->
     Forall (ref_ok st') (term_refs t') -> rwp (kk (t', st')) (okQ P)) ->
  rwp (mbind (translate_annotated_sk st env e k) kk) (okQ P).
Proof.
  intros hi [H hk] h. apply owp_mbind. unfold translate_annotated_sk.
  eapply rwp_tm_bind; [exact (rwp_tmemo H env e st _ k hi (TMinv_empty H env st) hk)|].
  intros [[[t kt] st'] m'] (hi' & hx & hf & ht & hq & _ & hr & _ & _ & hkt). pair_red.
  apply rwp_okbind with (1 := rwp_amemo (st_globals st') m' kt 1%positive [] t (am_init []) (AMinv_init _ _ _)
    (ParseTable.gss _ _ _) hkt).
  intros [t' a'] ([_ ha] & _). pair_red. specialize (ha (inv_genv _ hi') hq). apply owp_mret.
  apply (h t t' st' hi' hx hf ht hq ha). now rewrite (ann_refs _ _ ha).
Qed.

Lemma build_constant_ok st env uctx c m :
  Inv st -> In (XDConst c) ds -> N.shiftr m (N.of_nat (List.length (xc_univs c))) = 0%N ->
  universe_context (xc_univs c) m = IOk (env, uctx) ->
  rwp (build_constant sks st env (uplain (xc_name c) m uctx) m (xc_name c) c)
    (okQ (fun st' => exists st_b d, Inv st_b /\ ext st st_b /\ cfresh st st_b /\ good_const c m d /\
       Forall (ref_ok st_b) (decl_refs d) /\ st' = push st_b (kn (xc_name c) m) d)).
Proof.
  intros hi hin hm hu. unfold build_constant, kername_find_shared.
  generalize (csk_of_wf c hin). generalize (match KernameMap.find (name_key (xc_name c)) sks with
    | Some k => k | None => csk_none end). intros k [hkt hkb]. cbv zeta.
  apply rwp_translate_annotated_sk_p; [exact hi|exact hkt|].
  intros ty ty' st1 hi1 hx1 hf1 hty hpty hety hrty. pair_red.
  assert (hbody : rwp (match xc_body c with
      | Some e => mlet (b, st) := translate_annotated_sk st1 env e (csk_body k) in mret (Some b, st)
      | None => mret (None, st1)
      end) (okQ (fun p => let '(body, st2) := p in Inv st2 /\ ext st1 st2 /\ cfresh st1 st2 /\
        Forall (ref_ok st2) (match body with Some b => term_refs b | None => [] end) /\
        match xc_body c, body with
        | Some e, Some b' => exists b, tr syms env e = IOk b /\ pplain b /\ ann b b'
        | None, None => True
        | _, _ => False
        end))).
  { destruct (xc_body c) as [e|] eqn:hbe.
    - apply rwp_translate_annotated_sk_p; [exact hi1|exact (hkb e eq_refl)|].
      intros b b' st2 hi2 hx2 hf2 hb' hpb heb hrb.
      apply owp_mret. split; [exact hi2|]. split; [exact hx2|]. split; [exact hf2|]. split; [exact hrb|].
      exists b. now repeat split.
    - apply owp_mret. split; [exact hi1|]. split; [apply ext_refl|]. split; [apply cfresh_refl|].
      split; [constructor|exact I]. }
  assert (hthm : rwp (if xc_theorem c then
      mlet is_prop := is_sprop_of (st_globals st1) [] ty' in
      if is_prop then mret tt
      else mreject ("theorem " ^ show_name (xc_name c) ^ " does not prove a proposition")
      else mret tt) (okQ (fun _ => True))).
  { destruct (xc_theorem c); [|exact I]. apply rwp_is_sprop_of. intros []; exact I. }
  apply owp_mbind. eapply owp_mono; [|exact hthm]. intros [u| |] _; cbn [okQ]; [|easy|easy].
  apply owp_mbind. eapply owp_mono; [|exact hbody].
  intros [[body st2]| |] hb2; cbn [okQ] in hb2 |- *; [|easy|easy].
  destruct hb2 as (hi2 & hx2 & hf2 & hrb & hbd). pair_red.
  apply rwp_is_sprop_of. intros is_prop. apply owp_mret.
  match goal with |- context [push st2 ?k ?d] => set (dd := d) end.
  exists st2, dd. split; [exact hi2|]. split; [exact (ext_trans _ _ _ hx1 hx2)|].
  split; [exact (cfresh_trans _ _ _ hx1 hf1 hf2)|]. split; [|split; [|reflexivity]].
  - split; [exact hm|]. exists env, uctx. split; [exact hu|]. eexists. split; [reflexivity|].
    split; [reflexivity|].
    split; [now exists ty|]. exact hbd.
  - subst dd. cbn [decl_refs Env.cst_type Env.cst_body].
    apply Forall_app_intro; [exact (refs_ext _ _ _ hx2 hrty)|exact hrb].
Qed.

Lemma products_vass t : Forall (fun d => decl_body d = None) (fst (products t)).
Proof.
  induction t; cbn [products fst]; try constructor. destruct (products t2) as [dd c]. cbn in IHt2 |- *.
  now constructor.
Qed.

Lemma Forall_rev' {A} (P : A -> Prop) l : Forall P l -> Forall P (List.rev l).
Proof. intros h. apply Forall_forall. intros x hx. apply in_rev in hx.
  exact (proj1 (Forall_forall _ _) h x hx). Qed.

(** Pushing the certificate of the constructor [c] of [i] at [m], while
    [i] at [m] is built or being built. *)
Lemma inv_push_cert st i c m d : Inv st -> In (XDInd i) ds -> In c (xi_ctors i) -> ~ certified st m c ->
  good_cert i c m d -> in_db (kn (xi_name i) m) st -> Forall (ref_ok st) (decl_refs d) ->
  Inv (push st (ctor_params_name (xk_name c) m) d) /\ ext st (push st (ctor_params_name (xk_name c) m) d).
Proof.
  intros hi hin hc hnc hg hdb hr. set (k := ctor_params_name (xk_name c) m).
  destruct hi as (nd & good & dn & bk & rf & gl & gg).
  assert (hcert : forall m' c', certified st m' c' -> certified (push st k d) m' c').
  { intros m' c' h. unfold certified. cbn [push st_decls map fst]. now right. }
  split; [|split; [easy|split; [easy|split; [now left|intros k' h; now right]]]].
  split; [|split; [|split; [|split; [|split; [|split]]]]];
    cbn [push st_decls st_done st_busy st_globals map fst].
  - constructor; [exact hnc|exact nd].
  - intros k' d' [[= <- <-]|h].
    + right; right; right; left. exists i, c, m. split; [exact hin|]. split; [exact hc|].
      split; [reflexivity|].
      split; [exact hg|exact hdb].
    + destruct (good _ _ h) as [h1|[(i' & m' & a1 & a2 & a3 & a4)|[h3|[h4|[(q & m' & a1 & a2 & a3 & a4 & a5)|
        h6]]]]].
      * now left.
      * right; left. exists i', m'. split; [exact a1|]. split; [exact a2|].
        split; [exact (good_ind_mono _ _ _ _ _ (hcert m') a3)|exact a4].
      * now right; right; left.
      * now right; right; right; left.
      * do 4 right; left. exists q, m'. do 4 (split; [assumption|]). intros hd. right. exact (a5 hd).
      * now do 5 right.
  - intros k' hk. destruct (dn k' hk) as [h|[(i' & m' & a1 & a2 & a3)|(i' & r & m' & a1 & a2 & a3)]].
    + left. now right.
    + right; left. exists i', m'. split; [exact a1|]. split; [now right|exact a3].
    + right; right. exists i', r, m'. split; [exact a1|]. split; [exact a2|now right].
  - exact bk.
  - intros k' d' [[= <- <-]|h]; [intros _; exact hr|exact (rf _ _ h)].
  - intros i' m' mb b hi' hf hb hl. apply find_add in hf as [[e _]|hf]; [|exact (gl _ _ _ _ hi' hf hb hl)].
    exfalso. exact (cert_kn _ _ _ _ (eq_sym e)).
  - intros k' mb hf. apply find_add in hf as [[_ e]|hf]; [|exact (gg _ _ hf)]. subst d.
    destruct hg as (env & uctx & _ & cb & _ & _ & _ & _ & _ & _ & e & _). discriminate e.
Qed.

Lemma build_ctor_ok env uctx i m k A ty st c :
  Inv st -> In (XDInd i) ds -> In c (xi_ctors i) -> universe_context (xi_univs i) m = IOk (env, uctx) ->
  KernameSet.In (kn (xi_name i) m) (st_busy st) -> ~ certified st m c ->
  tr syms env (xi_type i) = IOk ty -> plainb A = true -> erase_relevance A = erase_relevance ty ->
  List.length (params_of (xi_nparams i) A) = xi_nparams i ->
  Forall (fun d => Forall (ref_ok st) (term_refs (decl_type d))) (params_of (xi_nparams i) A) ->
  rwp (build_ctor env (uplain (xi_name i) m uctx) m k (xi_nparams i) (params_of (xi_nparams i) A) st c)
    (okQ (fun p => let '(cb, st') := p in Inv st' /\ ext st st' /\
       (forall k', In k' (map fst (st_decls st')) -> In k' (map fst (st_decls st)) \/
          k' = ctor_params_name (xk_name c) m \/
          (forall i' c' m', In (XDInd i') ds -> In c' (xi_ctors i') ->
            k' = ctor_params_name (xk_name c') m' ->
            ~ in_db (kn (xi_name i') m') st) /\
          (forall q m', In (XDQuot q) ds -> qkey q m' k' -> ~ in_db (kn (xq_name q) m') st)) /\
       good_ctor env (params_of (xi_nparams i) A) (certified st' m c) c cb /\
       Forall (ref_ok st') (term_refs (Env.cstr_type cb)))).
Proof.
  set (ps := params_of (xi_nparams i) A). assert (eps : ps = params_of (xi_nparams i) A) by reflexivity.
  intros hi hin hc hu hbusy hnc hty hpA heA hlen hrp.
  destruct (HcoreI i hin) as [_ hcc]. pose proof (proj1 (Forall_forall _ _) hcc c hc) as hcore.
  assert (hpps : Forall (fun d => plainb (decl_type d) = true) ps)
    by (rewrite eps; apply Forall_firstn, plain_products_types, hpA).
  unfold build_ctor.
  apply rwp_translate_annotated; [exact hi|exact hcore|].
  intros t cty st1 hi1 hx1 hf1 ht hpt hpc hec hrc. pair_red.
  destruct (Nat.eqb (List.length (firstn (xi_nparams i) (fst (products cty)))) (xi_nparams i)) eqn:hcl;
    cbn [negb]; [|exact I].
  apply Nat.eqb_eq in hcl.
  set (cps := firstn (xi_nparams i) (fst (products cty))) in *.
  assert (hpcps : Forall (fun d => plainb (decl_type d) = true) cps)
    by (apply Forall_firstn, plain_products_types, hpc).
  assert (hrcps : Forall (fun d => Forall (ref_ok st1) (term_refs (decl_type d))) cps)
    by (apply Forall_firstn, refs_products, hrc).
  assert (hrp1 : Forall (fun d => Forall (ref_ok st1) (term_refs (decl_type d))) ps).
  { eapply Forall_impl; [exact hrp|]. intros d h. exact (refs_ext _ _ _ hx1 h). }
  assert (hnc1 : ~ certified st1 m c).
  { intros h. destruct (hf1 _ h) as [h'|[h' _]]; [exact (hnc h')|].
    exact (h' i c m hin hc eq_refl (or_intror hbusy)). }
  assert (hbusy1 : KernameSet.In (kn (xi_name i) m) (st_busy st1)) by exact (proj2 (proj1 hx1 _) hbusy).
  apply owp_mbind. eapply owp_mono with (Q := okQ (fun st2 => Inv st2 /\ ext st1 st2 /\
      (forall k', In k' (map fst (st_decls st2)) -> In k' (map fst (st_decls st1)) \/
         k' = ctor_params_name (xk_name c) m) /\
      (certified st2 m c \/ Forall2 (fun p q => decl_type p = decl_type q) ps cps))).
  2: { match goal with |- context [existsb ?f (combine ps cps)] => destruct (existsb f (combine ps cps))
    eqn:hex end.
    - apply owp_mbind. unfold mlift. cbn [owp].
      destruct (nth_i ps (xi_nparams i - 1)) as [L| |] eqn:hL; cbn [okQ]; [|exact I|exact I].
      assert (hLin : In L ps) by exact (nth_i_in _ _ _ hL). apply nth_i_nth in hL.
      assert (hnp : 0 < xi_nparams i).
      { destruct ps as [|p0 ps0]; [cbn in hex; discriminate hex|]. cbn in hlen. lia. }
      assert (hpL : plainb (decl_type L) = true) by exact (proj1 (Forall_forall _ _) hpps L hLin).
      set (claimed0 := prods ps (lift0 1 (decl_type L))).
      set (body0 := lambdas (cert_binders ps cps) (rel 0)).
      assert (hpc0 : plainb claimed0 = true) by (apply plainb_prods; [exact hpps|now apply plainb_lift]).
      assert (hpb0 : plainb body0 = true).
      { apply plainb_lambdas; [|reflexivity].
        exact (cert_binders_types (fun x => plainb x = true) ps cps hpcps). }
      apply rwp_annotate. intros claimed hclm. destruct (hclm (plain_rshb _ hpc0)) as [hr1 he1].
      destruct (ann_plain _ _ hr1 he1 hpc0) as [hpcl hecl].
      apply rwp_annotate. intros body hbody. destruct (hbody (plain_rshb _ hpb0)) as [hr2 he2].
      destruct (ann_plain _ _ hr2 he2 hpb0) as [hpbd hebd].
      apply rwp_sort_of. intros srt. apply owp_mret.
      match goal with |- context [push st1 ?kk ?dd] => set (d := dd) end.
      assert (hgc : good_cert i c m d).
      { exists env, uctx. split; [exact hu|]. eexists. exists A, cty, ty, t, L, body.
        split; [reflexivity|]. split; [reflexivity|]. split; [exact hty|]. split; [exact hpA|].
        split; [exact heA|]. split; [exact ht|]. split; [exact hpc|]. split; [exact hec|].
        split; [exact hnp|].
        rewrite <- eps. split; [exact hlen|]. split; [exact hcl|]. split; [exact hL|]. split; [exact hpcl|].
        split; [exact hecl|]. split; [reflexivity|]. split; [exact hpbd|]. exact hebd. }
      assert (hrd : Forall (ref_ok st1) (decl_refs d)).
      { cbn [decl_refs d Env.cst_type Env.cst_body]. apply Forall_app_intro.
        - rewrite <- term_refs_erd, he1, term_refs_erd. apply refs_prods; [exact hrp1|].
          apply refs_lift. exact (proj1 (Forall_forall _ _) hrp1 L hLin).
        - rewrite <- term_refs_erd, he2, term_refs_erd. apply refs_lambdas; [|constructor].
          now apply (cert_binders_types (fun x => Forall (ref_ok st1) (term_refs x))). }
      destruct (inv_push_cert st1 i c m d hi1 hin hc hnc1 hgc (or_intror hbusy1) hrd) as [hi2 hx2].
      split; [exact hi2|]. split; [exact hx2|]. split; [intros k' [<-|h]; [now right|now left]|].
      left. now left.
    - apply owp_mret. split; [exact hi1|]. split; [apply ext_refl|]. split; [intros k' h; now left|].
      right. apply combine_Forall2; [exact (eq_trans hlen (eq_sym hcl))|]. intros p q hpq.
      destruct (same_term (decl_type p) (decl_type q)) eqn:hs; [exact (LeanErase.same_term_eq _ _ hs)|].
      exfalso.
      assert (h : existsb (fun '(p, c) => negb (same_term (decl_type p) (decl_type c))) (combine ps cps) = true)
        by (apply existsb_exists; exists (p, q); split; [exact hpq|now rewrite hs]).
      congruence. }
  intros [st2| |] h2; cbn [okQ] in h2 |- *; [|easy|easy]. destruct h2 as (hi2 & hx2 & hk2 & hcd).
  apply owp_mbind. unfold mlift. cbn [owp].
  destruct (rename ps cty) as [R| |] eqn:hR; cbn [okQ]; [|exact I|exact I].
  destruct (products R) as [cds result] eqn:hprod. cbv beta iota zeta.
  apply owp_mbind. cbn [owp].
  destruct (drop (xi_nparams i) cds) as [fields| |] eqn:hdrop; cbn [okQ]; [|exact I|exact I].
  destruct (Nat.eqb (List.length fields) (xk_nfields c)) eqn:hn; cbn [negb]; [|exact I].
  apply Nat.eqb_eq in hn.
  destruct (deapp result) as [h args] eqn:hdeapp. cbv beta iota zeta.
  apply owp_mbind. eapply owp_mono with (Q := okQ (fun _ => True)).
  2: { destruct h; try exact I. destruct eq_inductive; exact I. }
  intros [u| |] _; cbn [okQ]; [|easy|easy].
  apply owp_mbind. cbn [owp].
  destruct (drop (xi_nparams i) args) as [indices| |] eqn:hdi; cbn [okQ]; [|exact I|exact I].
  apply owp_mret.
  destruct (rename_spec ps cty R hR) as (uu & ecty & elen & eR).
  apply drop_ok in hdrop as [-> hle]. apply drop_ok in hdi as [-> _].
  assert (hpu : plainb uu = true) by (apply (plainb_prods_inv (params_of (List.length ps) cty));
    now rewrite <- ecty).
  assert (hru : Forall (ref_ok st2) (term_refs uu)).
  { apply (refs_prods_inv _ (params_of (List.length ps) cty)). rewrite <- ecty.
    exact (refs_ext _ _ _ hx2 hrc). }
  assert (hpR : plainb R = true) by (rewrite eR; now apply plainb_prods).
  split; [exact hi2|]. split; [exact (ext_trans _ _ _ hx1 hx2)|]. split; [|split].
  - intros k' hk'. destruct (hk2 k' hk') as [h'|h']; [|now right; left].
    destruct (hf1 k' h') as [h''|h'']; [now left|now right; right].
  - unfold good_ctor. cbn [Env.cstr_name Env.cstr_args Env.cstr_type Env.cstr_indices].
    split; [reflexivity|]. split; [now rewrite List.length_rev|].
    split; [rewrite hprod; cbn; rewrite hdeapp; cbn; now rewrite hlen|].
    split; [apply Forall_rev', Forall_skipn; pose proof (products_vass R) as hv; rewrite hprod in hv;
      exact hv|].
    split; [rewrite hprod; cbn [fst]; rewrite length_skipn in hn; rewrite hlen; lia|].
    split; [exact hpR|].
    exists t, cty. split; [exact ht|]. split; [exact hpt|]. split; [exact hpc|]. split; [exact hec|].
    split; [exact hR|]. rewrite hlen. exact hcd.
  - cbn [Env.cstr_type]. rewrite eR. apply refs_prods; [|exact hru].
    eapply Forall_impl; [exact hrp1|]. intros d hd. exact (refs_ext _ _ _ hx2 hd).
Qed.

Lemma fold_set_done_ctors (cs : list xctor) m st :
  fold_left (fun st c => set_done st (KernameSet.add (kn (xk_name c) m) (st_done st))) cs st =
  add_dones (map (fun c => kn (xk_name c) m) cs) st.
Proof.
  revert st. induction cs as [|c cs ih]; intros st; [reflexivity|]. unfold add_dones in *.
  cbn [fold_left map].
  apply ih.
Qed.

Lemma good_ctor_mono env ps (P Q : Prop) c cb : (P -> Q) -> good_ctor env ps P c cb ->
  good_ctor env ps Q c cb.
Proof.
  intros hpq (a1 & a2 & a3 & a4 & a5 & a6 & t & cty & b1 & b2 & b3 & b4 & b5 & b6).
  do 6 (split; [assumption|]). exists t, cty. do 5 (split; [assumption|]).
  destruct b6 as [b6|b6]; [left; now apply hpq|now right].
Qed.

Lemma ctor_names_nodup i : In (XDInd i) ds -> NoDup (map xk_name (xi_ctors i)).
Proof.
  intros hi. pose proof (names_nodup_of _ hi) as h. cbn [LeanNormProps.names_of map] in h.
  apply NoDup_cons_iff in h as [_ h]. rewrite map_app in h. apply LeanNormProps.NoDup_app_inv in h as [h _].
  rewrite map_map in h. apply (NoDup_map_inv name_key). now rewrite map_map.
Qed.

(** The constructors of [i] at [m]: each pushes its certificate at most
    once. *)
Lemma rwp_ctors env uctx i m k A ty l st :
  In (XDInd i) ds -> universe_context (xi_univs i) m = IOk (env, uctx) ->
  tr syms env (xi_type i) = IOk ty -> plainb A = true -> erase_relevance A = erase_relevance ty ->
  List.length (params_of (xi_nparams i) A) = xi_nparams i ->
  Forall (fun d => Forall (ref_ok st) (term_refs (decl_type d))) (params_of (xi_nparams i) A) ->
  incl l (xi_ctors i) -> NoDup (map xk_name l) ->
  Inv st -> KernameSet.In (kn (xi_name i) m) (st_busy st) -> (forall c, In c l -> ~ certified st m c) ->
  rwp (smap (build_ctor env (uplain (xi_name i) m uctx) m k (xi_nparams i) (params_of (xi_nparams i) A)) st l)
    (okQ (fun p => let '(cbs, st') := p in Inv st' /\ ext st st' /\
       (forall k', In k' (map fst (st_decls st')) -> In k' (map fst (st_decls st)) \/
          (exists c, In c l /\ k' = ctor_params_name (xk_name c) m) \/
          (forall i' c' m', In (XDInd i') ds -> In c' (xi_ctors i') ->
            k' = ctor_params_name (xk_name c') m' ->
            ~ in_db (kn (xi_name i') m') st) /\
          (forall q m', In (XDQuot q) ds -> qkey q m' k' -> ~ in_db (kn (xq_name q) m') st)) /\
       Forall2 (fun c => good_ctor env (params_of (xi_nparams i) A) (certified st' m c) c) l cbs /\
       Forall (fun cb => Forall (ref_ok st') (term_refs (Env.cstr_type cb))) cbs)).
Proof.
  intros hin hu hty hpA heA hlen. revert st. induction l as [|c l ih]; intros st hrp hincl hnd hi hbusy hnc;
    cbn [smap].
  { apply owp_mret. split; [exact hi|]. split; [apply ext_refl|]. split; [intros k' h; now left|].
    split; constructor. }
  apply owp_mbind. eapply owp_mono.
  2: { apply (build_ctor_ok env uctx i m k A ty st c hi hin (hincl c (or_introl eq_refl)) hu hbusy
         (hnc c (or_introl eq_refl)) hty hpA heA hlen hrp). }
  intros [[cb st1]| |] h; cbn [okQ] in h |- *; [|easy|easy]. destruct h as (hi1 & hx1 & hk1 & hg1 & hr1).
  pair_red.
  pose proof hnd as hnd'. cbn [map] in hnd'. apply NoDup_cons_iff in hnd' as [hnin hnd'].
  assert (hbusy1 : KernameSet.In (kn (xi_name i) m) (st_busy st1)) by exact (proj2 (proj1 hx1 _) hbusy).
  assert (hnc1 : forall c', In c' l -> ~ certified st1 m c').
  { intros c' hc' h. destruct (hk1 _ h) as [h'|[h'|[h' _]]].
    - exact (hnc c' (or_intror hc') h').
    - apply cert_inj in h' as [e _]. apply hnin. rewrite <- e. now apply in_map.
    - exact (h' i c' m hin (hincl c' (or_intror hc')) eq_refl (or_intror hbusy)). }
  apply owp_mbind. eapply owp_mono.
  2: { apply (ih st1); [|intros x hx; apply hincl; now right|exact hnd'|exact hi1|exact hbusy1|exact hnc1].
       eapply Forall_impl; [exact hrp|]. intros d hd. exact (refs_ext _ _ _ hx1 hd). }
  intros [[cbs st2]| |] h; cbn [okQ] in h |- *; [|easy|easy]. destruct h as (hi2 & hx2 & hk2 & hg2 & hr2).
  pair_red.
  apply owp_mret. split; [exact hi2|]. split; [exact (ext_trans _ _ _ hx1 hx2)|]. split; [|split].
  - intros k' hk'. destruct (hk2 k' hk') as [h|[(c' & hc' & e)|h]].
    + destruct (hk1 k' h) as [h'|[h'|h']]; [now left|right; left; exists c; now split; [left|]|now right;
        right].
    + right; left. exists c'. split; [now right|exact e].
    + right; right. destruct h as [h h']. split.
      * intros i' c'' m' hi' hc'' e hdb. exact (h i' c'' m' hi' hc'' e (in_db_ext _ _ _ hx1 hdb)).
      * intros q m' hq e hdb. exact (h' q m' hq e (in_db_ext _ _ _ hx1 hdb)).
  - constructor; [|exact hg2]. eapply good_ctor_mono; [|exact hg1]. apply certified_ext, hx2.
  - constructor; [exact (refs_ext _ _ _ hx2 hr1)|exact hr2].
Qed.

Lemma build_inductive_ok st env uctx i m :
  Inv st -> In (XDInd i) ds -> N.shiftr m (N.of_nat (List.length (xi_univs i))) = 0%N ->
  universe_context (xi_univs i) m = IOk (env, uctx) -> KernameSet.In (kn (xi_name i) m) (st_busy st) ->
  (forall c, In c (xi_ctors i) -> ~ certified st m c) ->
  rwp (build_inductive st env (uplain (xi_name i) m uctx) m i)
    (okQ (fun st' => exists st_b d, Inv st_b /\ ext st st_b /\ good_ind (certified st_b m) i m d /\
       Forall (ref_ok st_b) (decl_refs d) /\
       (forall k', In k' (map fst (st_decls st_b)) -> In k' (map fst (st_decls st)) \/
          (exists c, In c (xi_ctors i) /\ k' = ctor_params_name (xk_name c) m) \/
          (forall i' c' m', In (XDInd i') ds -> In c' (xi_ctors i') ->
            k' = ctor_params_name (xk_name c') m' ->
            ~ in_db (kn (xi_name i') m') st) /\
          (forall q m', In (XDQuot q) ds -> qkey q m' k' -> ~ in_db (kn (xq_name q) m') st)) /\
       st' = add_dones (ctor_keys i m) (push st_b (kn (xi_name i) m) d))).
Proof.
  intros hi hin hm hu hbusy hnc. destruct (HcoreI i hin) as [hct hcc].
  unfold build_inductive, build_inductive_with.
  apply rwp_translate_annotated; [exact hi|exact hct|].
  intros ty ty' st1 hi1 hx1 hf1 hty hpty hpty' hety hrty. pair_red.
  apply owp_mbind. apply owp_mret.
  destruct (products ty') as [pds result] eqn:hprod. cbv beta iota zeta.
  destruct (Nat.eqb (List.length pds) (xi_nparams i + xi_nindices i)) eqn:hlen; cbn [negb]; [|exact I].
  apply Nat.eqb_eq in hlen.
  apply owp_mbind. destruct result as [n0|id0|ev0 args0|srt | | | | | | | | | | | | | | | | | | ]; try exact I.
  cbn [owp okQ mret].
  apply owp_mbind. apply owp_mret.
  apply owp_mbind. unfold mlift. cbn [owp].
  destruct (take (xi_nparams i) pds) as [params| |] eqn:htake; cbn [okQ]; [|exact I|exact I].
  apply owp_mbind. cbn [owp].
  destruct (drop (xi_nparams i) pds) as [indices| |] eqn:hdrop; cbn [okQ]; [|exact I|exact I].
  apply take_ok in htake as [eparams hplen]. apply drop_ok in hdrop as [eind _].
  assert (eps : params = params_of (xi_nparams i) ty') by (unfold params_of; now rewrite hprod).
  match goal with |- context [add_global st1 ?k ?d] => set (m0 := d) end.
  assert (hgood : forall (P : xctor -> Prop) kelim ctors projs,
    Forall2 (fun c => good_ctor env params (P c) c) (xi_ctors i) ctors ->
    good_ind P i m (Env.InductiveDecl {| Env.ind_finite := if xi_recursive i then Finite else BiFinite;
      Env.ind_npars := xi_nparams i; Env.ind_npars_rec := xi_nparams i;
      Env.ind_params := List.rev params; Env.ind_bodies := [{| Env.ind_name := show_name (xi_name i);
        Env.ind_indices := List.rev indices; Env.ind_sort := srt; Env.ind_type := ty'; Env.ind_kelim := kelim;
        Env.ind_ctors := ctors; Env.ind_projs := projs; Env.ind_relevance := relevance_of_sort srt |}];
      Env.ind_universes := uplain (xi_name i) m uctx; Env.ind_variance := None |})).
  { intros P kelim ctors projs hcs. split; [exact hm|]. exists env, uctx. split; [exact hu|].
    do 2 eexists. split; [reflexivity|].
    cbn [Env.ind_finite Env.ind_npars Env.ind_params Env.ind_bodies Env.ind_universes Env.ind_variance].
    split; [reflexivity|]. split; [reflexivity|]. split; [|split; [reflexivity|]].
    2: { split; [reflexivity|]. split; [reflexivity|].
      cbn [Env.ind_type Env.ind_indices Env.ind_ctors].
      split; [now exists ty|]. split; [now rewrite hprod|].
      split; [rewrite List.length_rev, eind, length_skipn; lia|].
      split; [apply Forall_rev'; rewrite eind; apply Forall_skipn; pose proof (products_vass ty') as hv;
        rewrite hprod in hv; exact hv|].
      rewrite <- eps. exact hcs. }
    exact (f_equal (@List.rev _) eps). }
  assert (hi1' : Inv (add_global st1 (kn (xi_name i) m) m0)).
  { destruct hi1 as (h1 & h2 & h3 & h4 & h5 & h6 & h7). split; [exact h1|]. split; [exact h2|].
    split; [exact h3|].
    split; [exact h4|]. split; [exact h5|]. split.
    - intros i' m' mb b hi' hf hb hl. cbn [st_globals add_global] in hf.
      apply find_add in hf as [[e e']|hf]; [|exact (h6 _ _ _ _ hi' hf hb hl)].
      apply kn_inj in e as [e <-]. rewrite (ind_names i' i hi' hin (f_equal name_key e)) in hl |- *.
      unfold m0 in e'. injection e' as ->. cbn in hb. injection hb as <-. cbn in hl.
      apply hgood. destruct (xi_ctors i); [constructor|discriminate hl].
    - intros k mb hf. cbn [st_globals add_global] in hf.
      apply find_add in hf as [[e e']|hf]; [|exact (h7 _ _ hf)].
      subst k. exists (xi_name i), m. split; [reflexivity|]. exact (quot_kn_ne _ _ (Hds _ hin)). }
  assert (hbusy1 : KernameSet.In (kn (xi_name i) m) (st_busy st1)) by exact (proj2 (proj1 hx1 _) hbusy).
  assert (hnc1 : forall c, In c (xi_ctors i) -> ~ certified st1 m c).
  { intros c hc h. destruct (hf1 _ h) as [h'|[h' _]]; [exact (hnc c hc h')|].
    exact (h' i c m hin hc eq_refl (or_intror hbusy)). }
  assert (hrp : Forall (fun d => Forall (ref_ok st1) (term_refs (decl_type d))) (params_of (xi_nparams i)
    ty'))
    by (apply Forall_firstn, refs_products, hrty).
  apply owp_mbind. eapply owp_mono.
  2: { rewrite eps. apply (rwp_ctors env uctx i m _ ty' ty (xi_ctors i) (add_global st1 (kn (xi_name i) m) m0)
         hin hu hty hpty' hety); [rewrite <- eps;
           exact hplen|exact hrp|apply incl_refl|exact (ctor_names_nodup i hin)|
         exact hi1'|exact hbusy1|exact hnc1]. }
  intros [[ctors st2]| |] h; cbn [okQ] in h |- *; [|easy|easy]. destruct h as (hi2 & hx2 & hk2 & hcs & hrc).
  pair_red.
  apply owp_mret. rewrite fold_set_done_ctors.
  match goal with |- context [push st2 ?k ?d] => set (dd := d) end.
  exists st2, dd. split; [exact hi2|]. split; [exact (ext_trans _ _ _ hx1 hx2)|].
  split; [|split; [|split; [|reflexivity]]].
  - apply hgood. rewrite eps. exact hcs.
  - subst dd. cbn [decl_refs Env.ind_bodies flat_map Env.ind_type Env.ind_ctors]. rewrite app_nil_r.
    apply Forall_app_intro; [exact (refs_ext _ _ _ hx2 hrty)|]. apply (proj2 (Forall_flat_map _ _ _)).
    exact hrc.
  - intros k' hk'. destruct (hk2 k' hk') as [h|[h|h]].
    + destruct (hf1 k' h) as [h'|h']; [now left|right; right; exact h'].
    + now right; left.
    + right; right. destruct h as [h h']. split.
      * intros i' c' m' hi' hc' e hdb. exact (h i' c' m' hi' hc' e (in_db_ext _ _ _ hx1 hdb)).
      * intros q m' hq e hdb. exact (h' q m' hq e (in_db_ext _ _ _ hx1 hdb)).
Qed.

Lemma symbol_of_ind i s : In (XDInd i) ds -> symbol_of syms (xi_name i) = IOk s -> s = SymI i.
Proof.
  intros hi hs. pose proof (symbol_kinds _ _ hs) as hk.
  destruct s as [c|i'|i' j|i' r|q]; try contradiction.
  - destruct hk as [hc e]. exfalso. exact (const_ind_names c i hc hi (f_equal name_key e)).
  - destruct hk as [hi' e]. now rewrite (ind_names i' i hi' hi (f_equal name_key e)).
  - exfalso. exact (symbol_ind_not_ctor i i' j hi hs).
  - destruct hk as [hr e]. exfalso. exact (rec_not_decl i' r (XDInd i) hr hi (f_equal name_key e)).
  - destruct hk as [hq e]. exfalso. pose proof (quot_decl q _ hq hi (f_equal name_key e)). discriminate.
Qed.


Lemma imap_inv {A B} (f : A -> ires B) l v : imap f l = IOk v -> Forall2 (fun x y => f x = IOk y) l v.
Proof.
  induction l as [|x l ih] in v |- *; cbn [imap]; [intros [= <-]; constructor|].
  destruct (f x) as [y| |] eqn:hy; cbn [ibind]; try discriminate.
  destruct (imap f l) as [ys| |] eqn:hys; cbn [ibind]; try discriminate. intros [= <-].
  constructor; [exact hy|now apply ih].
Qed.

Lemma rwp_smap2 {A B C} (f : istate -> A -> B -> M (C * istate)) (R : istate -> A -> B -> C -> Prop)
    st l1 l2 :
  (forall st st' x y z, ext st st' -> R st x y z -> R st' x y z) ->
  Inv st -> (forall st x y, In x l1 -> Inv st -> rwp (f st x y) (okQ (fun p => let '(z, st') := p in
     Inv st' /\ ext st st' /\ cfresh st st' /\ R st' x y z))) ->
  rwp (smap2 f st l1 l2) (okQ (fun p => let '(zs, st') := p in Inv st' /\ ext st st' /\ cfresh st st' /\
     List.length l1 = List.length l2 /\ Forall2 (fun xy z => R st' (fst xy) (snd xy) z) (combine l1 l2) zs)).
Proof.
  intros hmono hi hf. revert st l2 hi hf.
  induction l1 as [|x l1 ih]; intros st l2 hi hf; destruct l2 as [|y l2];
    cbn [smap2]; try exact I.
  { apply owp_mret. split; [exact hi|]. split; [apply ext_refl|]. split; [apply cfresh_refl|].
    split; [reflexivity|constructor]. }
  apply owp_mbind. eapply owp_mono; [|exact (hf st x y (or_introl eq_refl) hi)].
  intros [[z st1]| |] h; cbn [okQ] in h |- *; [|easy|easy]. destruct h as (hi1 & hx1 & hf1 & hr). pair_red.
  apply owp_mbind.
  eapply owp_mono; [|exact (ih st1 l2 hi1 (fun st' x' y' hx' => hf st' x' y' (or_intror hx')))].
  intros [[zs st2]| |] h; cbn [okQ] in h |- *; [|easy|easy]. destruct h as (hi2 & hx2 & hf2 & hl & hrs).
  pair_red.
  apply owp_mret. split; [exact hi2|]. split; [exact (ext_trans _ _ _ hx1 hx2)|].
  split; [exact (cfresh_trans _ _ _ hx1 hf1 hf2)|].
  split; [cbn; now rewrite hl|]. constructor; [|exact hrs]. exact (hmono _ _ _ _ _ hx2 hr).
Qed.

Lemma idecl_inv g ii mb b : idecl g ii = IOk (mb, b) ->
  KernameMap.find (inductive_mind ii) g = Some (Env.InductiveDecl mb) /\
  (match inductive_ind ii with 0 => hd_i (Env.ind_bodies mb) | j => nth_i (Env.ind_bodies mb) j end) = IOk b.
Proof.
  unfold idecl, LeanTranslate.lookup. destruct (KernameMap.find (inductive_mind ii) g) as [d|] eqn:hf;
    [|intros h; cbn in h; discriminate h].
  destruct d as [c|mb']; [intros h; cbn in h; discriminate h|]. cbn [ibind].
  destruct (match inductive_ind ii with 0 => hd_i (Env.ind_bodies mb') | j => nth_i (Env.ind_bodies mb') j end) as [b'| |] eqn:h; cbn [ibind]; try (intros h'; discriminate h').
  intros [= <- <-]. now split.
Qed.

(** Native mutual blocks must select the actual major-premise member. *)
Lemma idecl_member_inv g ii mb b : idecl g ii = IOk (mb, b) ->
 KernameMap.find (inductive_mind ii) g = Some (Env.InductiveDecl mb) /\
 nth_error (Env.ind_bodies mb) (inductive_ind ii) = Some b.
Proof.
 intro h. apply idecl_inv in h as [found selected]. split; [exact found|].
 destruct (inductive_ind ii) as [|j].
 - destruct (Env.ind_bodies mb) as [|first rest]; cbn [hd_i] in selected; [discriminate|].
   inversion selected; reflexivity.
 - now apply nth_i_nth.
Qed.

Lemma inv_add_global_rec st k cb : Inv st -> (forall n m, k <> kn n m) ->
  Inv (add_global st k (Env.ConstantDecl cb)).
Proof.
  intros (h1 & h2 & h3 & h4 & h5 & h6 & h7) hk. split; [exact h1|]. split; [exact h2|]. split; [exact h3|].
  split; [exact h4|].
  split; [exact h5|]. split.
  - intros i m mb b hi hf. cbn [st_globals add_global] in hf.
    apply find_add in hf as [[e _]|hf]; [exfalso; exact (hk _ _ (eq_sym e))|exact (h6 _ _ _ _ hi hf)].
  - intros k' mb hf. cbn [st_globals add_global] in hf.
    apply find_add in hf as [[_ e]|hf]; [discriminate e|exact (h7 _ _ hf)].
Qed.

Lemma refs_rels (P : kername -> Prop) l : Forall (fun t => exists j, t = tRel j) l ->
  Forall P (flat_map term_refs l).
Proof. intros h. apply (proj2 (Forall_flat_map _ _ _)). eapply Forall_impl; [exact h|]. intros t [j ->].
  constructor. Qed.

Lemma vars_rels n t : Forall (fun t => exists j, t = tRel j) (vars n t).
Proof. unfold vars, list_init. apply Forall_map. apply Forall_forall. intros j _. now eexists. Qed.

Lemma build_recursor_ok st env uctx i r m :
  Inv st -> rec_in i r -> N.shiftr m (N.of_nat (List.length (xrec_univs r))) = 0%N ->
  universe_context (xrec_univs r) m = IOk (env, uctx) ->
  rwp (build_recursor syms st env (uplain (xrec_name r) m uctx) m i r)
    (okQ (fun st' => exists st_b d, Inv st_b /\ ext st st_b /\ cfresh st st_b /\ good_rec i r m d /\
       Forall (ref_ok st_b) (decl_refs d) /\ st' = push st_b (kn_rec (xrec_name r) m) d)).
Proof.
  intros hi hr hm hu. pose proof hr as [hin hrin]. destruct (HcoreR i r hr) as [hct hcr].
  unfold build_recursor, build_recursor_with.
  destruct (_ || _ || _ || _ || _) eqn:hmeta; [exact I|].
  rewrite !orb_false_iff, !negb_false_iff, !Nat.eqb_eq in hmeta.
  destruct hmeta as [[[[hmot hnp] hni] hnmin] hnrules].
  apply owp_mbind. unfold mlift. cbn [owp].
  destruct (imap _ (xi_univs i)) as [ius| |] eqn:hius; cbn [okQ]; [|exact I|exact I].
  assert (hius' : Forall2 (fun n u => uassoc n env = Some u) (xi_univs i) ius).
  { apply imap_inv in hius. eapply Forall2_impl; [exact hius|]. intros n u h. cbv beta in h.
    destruct (uassoc n env); [now injection h as ->|discriminate h]. }
  apply owp_mbind. eapply owp_mono.
  2: { apply (rwp_reference st (xi_name i) ius (fun p => let '(t, st1) := p in Inv st1 /\ ext st st1 /\
         cfresh st st1 /\ exists u, t = tInd (ind (kn (xi_name i) (sort_mask ius))) u) hi).
       intros s t st1 hs ht hi1 hx1 hf1 _. rewrite (symbol_of_ind i s hin hs) in hs. split; [exact hi1|].
       split; [exact hx1|]. split; [exact hf1|].
       unfold tref in ht. rewrite hs in ht. cbn [ibind] in ht.
       destruct negb; [discriminate|].
       destruct instance_of as [u| |]; cbn [ibind] in ht; try discriminate. injection ht as <-.
       now exists u. }
  intros [[it st1]| |] h1; cbn [okQ] in h1 |- *; [|easy|easy]. destruct h1 as (hi1 & hx1 & hf1 & u & ->).
  pair_red.
  apply owp_mbind. cbn [owp mret okQ]. pair_red.
  apply owp_mbind. unfold mlift. cbn [owp].
  destruct (idecl (st_globals st1) (ind (kn (xi_name i) (sort_mask ius)))) as [[mb b]| |] eqn:hidecl;
    cbn [okQ]; [|exact I|exact I].
  pair_red. apply idecl_inv in hidecl as [hfind hhd].
  apply rwp_translate_annotated; [exact hi1|exact hct|]. intros T ty st2 hi2 hx2 hf2 hT hpT hpty heT hrty.
  pair_red.
  destruct (products ty) as [pds cty] eqn:hprod. cbv beta iota zeta.
  destruct (Nat.eqb _ _) eqn:htot; cbn [negb]; [|exact I]. apply Nat.eqb_eq in htot.
  apply rwp_sort_of. intros srt0.
  set (k := kn_rec (xrec_name r) m).
  set (st3 := add_global st2 k _).
  assert (hi3 : Inv st3) by (apply inv_add_global_rec; [exact hi2|intros n m' e; discriminate e]).
  match goal with |- context [smap2 _ st3 (xi_ctors i) (Env.ind_ctors b)] => idtac end.
  set (prefix := xrec_nparams r + 1 + xrec_nminors r).
  set (total := List.length pds).
  apply owp_mbind. eapply owp_mono.
  2: { apply (rwp_smap2 _ (fun st c cd br => rule_branch env r prefix total c cd br /\
         Forall (ref_ok st) (term_refs (bbody br))) _ _ _).
       - intros sa sb x y z hx [h1 h2]. split; [exact h1|exact (refs_ext _ _ _ hx h2)].
       - exact hi3.
       - intros st' c cd hc hist.
         destruct (filter (fun q => name_eqb (xru_ctor q) (xk_name c)) (xrec_rules r)) as [|q [|q' l]] eqn:hq;
           try exact I.
         apply owp_mbind. cbn [owp mret okQ]. pair_red.
         destruct (Nat.eqb (xru_nfields q) (xk_nfields c)) eqn:hnf; cbn [negb]; [|exact I].
         apply Nat.eqb_eq in hnf.
         assert (hqin : In q (xrec_rules r)) by (apply (filter_In (fun q => name_eqb (xru_ctor q) (xk_name
           c))); rewrite hq; now left).
         apply rwp_translate; [exact hist|exact (proj1 (Forall_forall _ _) hcr q hqin)|].
         intros rhs st4 hi4 hx4 hf4 hrhs hprhs hrr. pair_red. apply owp_mret.
         split; [exact hi4|]. split; [exact hx4|]. split; [exact hf4|]. split.
         + exists q, rhs. repeat split; assumption.
         + cbn [bbody]. apply refs_mkApps; [exact hrr|]. apply refs_rels. apply Forall_app_intro.
           * apply Forall_map. eapply Forall_impl; [exact (vars_rels _ _)|]. intros t [j ->]. now eexists.
           * apply vars_rels. }
  intros [[brs st5]| |] h5; cbn [okQ] in h5 |- *; [|easy|easy].
  destruct h5 as (hi5 & hx5 & hf5 & hlen & hbrs). pair_red.
  apply owp_mbind. unfold mlift. cbn [owp].
  match goal with |- okQ _ (rec_body ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?a11 ?a12 ?a13 ?a14) =>
    destruct (rec_body a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) as [B0| |] eqn:hB0 end; cbn [okQ];
      [|exact I|exact I].
  pose proof (proj1 (Forall_forall _ _) (rshb_products ty (plain_rshb _ hpty))) as _.
  assert (hbrs' : Forall (fun br => rshb (bbody br) = true /\
    Forall (ref_ok st5) (term_refs (bbody br))) brs).
  { clear -hbrs.
    induction hbrs as [|cc br l l' [(q & rhs & _ & _ & _ & hp & ->) hrf] _ ih]; constructor; [|exact ih].
    split; [|exact hrf]. cbn [bbody]. apply rshb_mkApps; [exact (plain_rshb _ hp)|]. rewrite forallb_app.
    rewrite forallb_map. apply andb_true_intro. split.
    - unfold vars, list_init. clear. induction (seq 0 _); [reflexivity|]. exact IHl.
    - apply rshb_vars. }
  destruct (rec_body_shape _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB0) as [hrB0 hrefB0].
  { rewrite hprod. reflexivity. }
  { exact (plain_rshb _ hpty). }
  { eapply Forall_impl; [exact hbrs'|]. now intros br [h _]. }
  apply rwp_annotate. intros B hB. destruct (hB hrB0) as (hrB & heB).
  apply rwp_sort_of. intros srt1. apply owp_mret.
  match goal with |- context [push st5 k ?d] => set (dd := d) end.
  exists st5, dd. split; [exact hi5|]. split; [exact (ext_trans _ _ _ hx1 (ext_trans _ _ _ hx2 hx5))|].
  split; [exact (cfresh_trans _ _ _ hx1 hf1 (cfresh_trans _ _ _ hx2 hf2 hf5))|].
  split; [|split; [|reflexivity]].
  - split; [exact hm|]. exists env, uctx. split; [exact hu|]. eexists. split; [reflexivity|].
    split; [reflexivity|].
    exists T. cbn [Env.cst_type Env.cst_body]. split; [exact hT|]. split; [exact hpT|]. split; [exact hpty|].
    split; [exact heT|]. split; [exact hmot|]. split; [exact hnp|]. split; [exact hni|].
    split; [exact hnmin|].
    split; [exact hnrules|]. rewrite hprod. cbn [fst]. split; [exact htot|].
    assert (hgi : good_ind (fun _ => True) i (sort_mask ius) (Env.InductiveDecl mb)).
    { destruct hi1 as (_ & _ & _ & _ & _ & gl & _). exact (gl _ _ _ _ hin hfind hhd hlen). }
    assert (hbody : Env.ind_bodies mb = [b]).
    { destruct hgi as (_ & env' & uctx' & _ & mb' & b' & [= <-] & _ & _ & _ & hb' & _). rewrite hb' in hhd.
      cbn in hhd. now injection hhd as ->. }
    exists ius, mb, b. eexists. exists brs, B0, B. split; [exact hius'|]. split; [exact hgi|].
    split; [exact hbody|].
    split; [exact hlen|]. split.
    + eapply Forall2_impl; [exact hbrs|]. now intros ? ? [].
    + split; [exact hB0|]. split; [reflexivity|]. split; [exact hrB|exact heB].
  - subst dd. cbn [decl_refs Env.cst_type Env.cst_body]. apply Forall_app_intro.
    + exact (refs_ext _ _ _ hx5 hrty).
    + rewrite <- term_refs_erd, heB, term_refs_erd. apply hrefB0.
      * exact (refs_ext _ _ _ hx5 hrty).
      * eapply Forall_impl; [exact hbrs'|]. now intros br [_ h].
Qed.

(** Marking a declaration of the input busy. *)
Lemma inv_busy st k : Inv st ->
  ((exists d m, In d ds /\ k = decl_key d m) \/ (exists i r m, rec_in i r /\ k = kn (xrec_name r) m)) ->
  Inv (set_busy st (KernameSet.add k (st_busy st))).
Proof.
  intros (h1 & h2 & h3 & h4 & h5 & h6 & h7) hk.
  assert (hdb : forall x, in_db x st -> in_db x (set_busy st (KernameSet.add k (st_busy st)))).
  { intros x [h|h]; [now left|right; cbn; apply ks_add; now right]. }
  split; [exact h1|]. split; [|split].
  { intros k' d hk'. destruct (h2 k' d hk') as [a|[a|[a|[(i & c & m & a1 & a2 & a3 & a4 & a5)|
      [(q & m & a1 & a2 & a3 & a4)|(q & m & a1 & a2 & a3 & a4)]]]]];
      [now left|now right; left|now right; right; left| | |].
    - right; right; right; left. exists i, c, m. split; [exact a1|]. split; [exact a2|]. split; [exact a3|].
      split; [exact a4|exact (hdb _ a5)].
    - do 4 right; left. exists q, m. do 3 (split; [assumption|]). destruct a4 as [a4 a5].
      split; [exact (hdb _ a4)|exact a5].
    - do 5 right. exists q, m. do 3 (split; [assumption|]). exact (hdb _ a4). }
  { intros k' hk'. destruct (h3 k' hk') as [a|[a|a]]; [now left|now right; left|now right; right]. }
  split; [|split; [|split; [exact h6|exact h7]]].
  - intros k' hk'. cbn in hk'. apply ks_add in hk' as [->|hk']; [exact hk|exact (h4 k' hk')].
  - intros k' d hk' hnp. eapply Forall_impl; [exact (h5 k' d hk' hnp)|]. intros k'' hr.
    destruct hr as [[h1' h2']|(i & r & m & a & b & c)]; [left; split; [now apply hdb|exact h2']|].
    right. exists i, r, m. split; [exact a|]. split; [exact b|now apply hdb].
Qed.

(** What the build of [key] from [st], marked busy, pushes. *)
Lemma cfresh_busy st key st_b : cfresh (set_busy st (KernameSet.add key (st_busy st))) st_b ->
  forall k, In k (map fst (st_decls st_b)) -> In k (map fst (st_decls st)) \/
    (forall i c m, In (XDInd i) ds -> In c (xi_ctors i) -> k = ctor_params_name (xk_name c) m ->
      ~ in_db (kn (xi_name i) m) st \/ kn (xi_name i) m = key) /\
    (forall q m, In (XDQuot q) ds -> qkey q m k -> ~ in_db (kn (xq_name q) m) st \/ kn (xq_name q) m = key).
Proof.
  intros h k hk. destruct (h k hk) as [h'|[h' h'']]; [now left|]. right. split.
  - intros i c m hi hc e. left. intros hdb.
    apply (h' i c m hi hc e). destruct hdb as [hdb|hdb]; [now left|right; cbn; apply ks_add; now right].
  - intros q m hq e. left. intros hdb.
    apply (h'' q m hq e). destruct hdb as [hdb|hdb]; [now left|right; cbn; apply ks_add; now right].
Qed.

(** No certificate of a block that is neither built nor being built. *)
Lemma uncertified st i m c : Inv st -> In (XDInd i) ds -> In c (xi_ctors i) ->
  ~ in_db (kn (xi_name i) m) st ->
  ~ certified st m c.
Proof.
  intros (_ & good & _) hi hc hn h. apply in_map_iff in h as ([k d] & e & h). cbn in e. subst k.
  destruct (good _ _ h) as [(c' & m' & _ & e & _)|[(i' & m' & _ & e & _)|[(i' & r & m' & _ & e & _)|
    [(i' & c' & m' & hi' & hc' & e & _ & hdb)|[(q & m' & _ & e & _)|(q & m' & _ & e & _)]]]]];
    [exact (cert_kn _ _ _ _ e)|exact (cert_kn _ _ _ _ e)|exact (cert_kn_rec _ _ _ _ e)| |
     exact (cert_kn _ _ _ _ e)|exact (qcert_cert _ _ _ (eq_sym e))].
  apply cert_inj in e as [e <-]. pose proof (ctor_same_owner i i' c c' hi hi' hc hc' e) as <-. exact (hn hdb).
Qed.

(** No declaration of a quotient primitive that is neither built nor being built. *)
Lemma unpushed_key st q m : Inv st -> In (XDQuot q) ds -> ~ in_db (kn (xq_name q) m) st ->
  ~ In (kn (xq_name q) m) (map fst (st_decls st)).
Proof.
  intros (_ & good & _) hq hn h. apply in_map_iff in h as ([k' d] & e & h). cbn in e. subst k'.
  destruct (good _ _ h) as [(c' & m' & hc' & e & _)|[(i' & m' & hi' & e & _)|[(i' & r & m' & _ & e & _)|
    [(i' & c' & m' & _ & _ & e & _)|[(q' & m' & hq' & e & _ & hdb & _)|(q' & m' & _ & e & _)]]]]];
    [| |exact (kn_kn_rec _ _ _ _ e)|exact (cert_kn _ _ _ _ (eq_sym e))| |exact (qcert_kn _ _ _ (eq_sym e))].
  - apply kn_inj in e as [e _]. pose proof (quot_decl q _ hq hc' (f_equal name_key e)). discriminate.
  - apply kn_inj in e as [e _]. pose proof (quot_decl q _ hq hi' (f_equal name_key e)). discriminate.
  - exact (hn hdb).
Qed.

(** No key of a quotient primitive that is neither built nor being built. *)
Lemma unpushed_quot st q m k : Inv st -> In (XDQuot q) ds -> qkey q m k -> ~ in_db (kn (xq_name q) m) st ->
  ~ In k (map fst (st_decls st)).
Proof.
  intros (_ & good & _) hq hk hn h. apply in_map_iff in h as ([k' d] & e & h). cbn in e. subst k'.
  destruct hk as [->| ->].
  - destruct (good _ _ h) as [(c' & m' & _ & e & _)|[(i' & m' & _ & e & _)|[(i' & r & m' & _ & e & _)|
      [(i' & c' & m' & _ & _ & e & _)|[(q' & m' & _ & e & _)|(q' & m' & hq' & e & _ & hdb)]]]]];
      [exact (qcert_kn _ _ _ e)|exact (qcert_kn _ _ _ e)|exact (qcert_kn_rec _ _ _ e)|
       exact (qcert_cert _ _ _ e)|exact (qcert_kn _ _ _ e)|].
    apply qcert_inj in e as [e <-]. rewrite e in hn. exact (hn hdb).
  - destruct (good _ _ h) as [(c' & m' & hc' & e & _)|[(i' & m' & hi' & e & _)|[(i' & r & m' & _ & e & _)|
      [(i' & c' & m' & _ & _ & e & _)|[(q' & m' & hq' & e & _ & hdb & _)|(q' & m' & _ & e & _)]]]]];
      [| |exact (kn_kn_rec _ _ _ _ e)|exact (cert_kn _ _ _ _ (eq_sym e))| |exact (qcert_kn _ _ _ (eq_sym e))].
    + apply kn_inj in e as [e _]. pose proof (quot_decl q _ hq hc' (f_equal name_key e)). discriminate.
    + apply kn_inj in e as [e _]. pose proof (quot_decl q _ hq hi' (f_equal name_key e)). discriminate.
    + exact (hn hdb).
Qed.

(** *** Quotients *)

(** The references a quotient makes before it is declared
    ([quot_references]): built in turn. *)
Lemma rwp_reference_all st rs (P : istate -> Prop) :
  Inv st -> (forall st', Inv st' -> ext st st' -> cfresh st st' -> P st') ->
  rwp (reference_all syms st rs) (okQ P).
Proof.
  induction rs as [|[n us] rs ih] in st |- *; intros hi h; cbn [reference_all].
  - apply owp_mret. apply h; [exact hi|apply ext_refl|apply cfresh_refl].
  - apply owp_mbind. eapply owp_mono with (Q := okQ (fun p : term * istate =>
      Inv (snd p) /\ ext st (snd p) /\ cfresh st (snd p))).
    2: { apply (rwp_reference st n us); [exact hi|]. intros s t st' _ _ hi' hx hf _. now split; [|split]. }
    intros [[t st1]| |] h1; cbn [okQ] in h1 |- *; [|easy|easy]. pair_red. destruct h1 as (hi1 & hx1 & hf1).
    apply ih; [exact hi1|]. intros st' hi' hx' hf'. apply h; [exact hi'|exact (ext_trans _ _ _ hx1 hx')|].
    exact (cfresh_trans _ _ _ hx1 hf1 hf').
Qed.

(** The fixed definitions are plain. *)
Lemma plain_sprop_def boxed kind m T B0 : quot_masked_def boxed kind m = Some (T, B0) -> plainb T = true /\ plainb B0 = true.
Proof.
  unfold quot_masked_def. destruct boxed, kind; destruct m as [|[[p|p|]|[p|p|]|]]; try discriminate;
    intros [= <- <-]; split; reflexivity.
Qed.

(** A quotient primitive is not named [Eq]. *)
Lemma uplain_quot q m u : quot_named q -> uplain (xq_name q) m u = u.
Proof. intros (hn & _). unfold uplain. rewrite hn. destruct (xq_kind q); reflexivity. Qed.

(** Pushing a quotient primitive while it is built. *)
Lemma inv_push_qprim st q m d : Inv st -> In (XDQuot q) ds ->
  ~ In (kn (xq_name q) m) (map fst (st_decls st)) -> ~ KernameSet.In (kn (xq_name q) m) (st_done st) ->
  KernameSet.In (kn (xq_name q) m) (st_busy st) -> good_qprim q m d ->
  Inv (push st (kn (xq_name q) m) d) /\ ext st (push st (kn (xq_name q) m) d).
Proof.
  intros hi hq hnk hnd hb hg. set (k := kn (xq_name q) m).
  destruct hi as (nd & good & dn & bk & rf & gl & gg).
  assert (hcert : forall m' c', certified st m' c' -> certified (push st k d) m' c').
  { intros m' c' h. unfold certified. cbn [push st_decls map fst]. now right. }
  split; [|split; [easy|split; [easy|split; [now left|intros k' h; now right]]]].
  split; [|split; [|split; [|split; [|split; [|split]]]]];
    cbn [push st_decls st_done st_busy st_globals map fst].
  - constructor; [exact hnk|exact nd].
  - intros k' d' [[= <- <-]|h].
    + do 4 right; left. exists q, m. split; [exact hq|]. split; [reflexivity|]. split; [exact hg|].
      split; [right; exact hb|intros h; contradiction].
    + destruct (good _ _ h) as [h1|[(i' & m' & a1 & a2 & a3 & a4)|[h3|[h4|[(q' & m' & a1 & a2 & a3 & a4 & a5)|
        h6]]]]].
      * now left.
      * right; left. exists i', m'. split; [exact a1|]. split; [exact a2|].
        split; [exact (good_ind_mono _ _ _ _ _ (hcert m') a3)|exact a4].
      * now right; right; left.
      * now right; right; right; left.
      * do 4 right; left. exists q', m'. do 4 (split; [assumption|]). intros hd. right. exact (a5 hd).
      * now do 5 right.
  - intros k' hk. destruct (dn k' hk) as [h|[(i' & m' & a1 & a2 & a3)|(i' & r & m' & a1 & a2 & a3)]].
    + left. now right.
    + right; left. exists i', m'. split; [exact a1|]. split; [now right|exact a3].
    + right; right. exists i', r, m'. split; [exact a1|]. split; [exact a2|now right].
  - exact bk.
  - intros k' d' [[= <- <-]|h] hnp; [|exact (rf _ _ h hnp)].
    exfalso. apply hnp. exists q, m. split; [exact hq|reflexivity].
  - intros i' m' mb b hi' hf hb' hl. apply find_add in hf as [[e _]|hf]; [|exact (gl _ _ _ _ hi' hf hb' hl)].
    exfalso. apply kn_inj in e as [e _]. pose proof (quot_decl q _ hq hi' (f_equal name_key (eq_sym e))).
    discriminate.
  - intros k' mb hf. apply find_add in hf as [[_ e]|hf]; [|exact (gg _ _ hf)]. subst d. exfalso.
    destruct hg as (_ & env & uctx & _ & hg). destruct (N.eqb m 0); [discriminate hg|].
    destruct hg as (boxed & T & B0 & cb & B & _ & e & _). discriminate e.
Qed.

(** The pushes of the build of the quotient primitive [q] at [m] from
    [st]: the primitive, and what [cfresh] allows. *)
Definition qfresh (q : xquot) (m : N) (st st' : istate) : Prop :=
  forall k, In k (map fst (st_decls st')) -> In k (map fst (st_decls st)) \/ k = kn (xq_name q) m \/
    (forall i c m', In (XDInd i) ds -> In c (xi_ctors i) -> k = ctor_params_name (xk_name c) m' ->
      ~ in_db (kn (xi_name i) m') st) /\
    (forall q' m', In (XDQuot q') ds -> qkey q' m' k -> ~ in_db (kn (xq_name q') m') st).

Lemma qfresh_cfresh q m st st1 st2 : ext st st1 -> qfresh q m st st1 -> cfresh st1 st2 -> qfresh q m st st2.
Proof.
  intros hx h1 h2 k hk. destruct (h2 k hk) as [h|[h h']]; [exact (h1 k h)|]. right; right. split.
  - intros i c m' hi hc e hdb. exact (h i c m' hi hc e (in_db_ext _ _ _ hx hdb)).
  - intros q' m' hq e hdb. exact (h' q' m' hq e (in_db_ext _ _ _ hx hdb)).
Qed.

Lemma busy_ext st st' k : ext st st' -> KernameSet.In k (st_busy st) -> KernameSet.In k (st_busy st').
Proof. intros hx h. exact (proj2 (proj1 hx k) h). Qed.

Lemma decls_ext st st' k : ext st st' -> In k (map fst (st_decls st)) -> In k (map fst (st_decls st')).
Proof. intros (_ & _ & _ & h). apply h. Qed.

(** What the build of the quotient primitive [q] at [m] from [st] has
    when it pushes the certificate: the universes of the certificate, and
    the primitive. *)
Definition qpost (q : xquot) (m : N) (uctx : universes_decl) (st : istate) (p : universes_decl * istate) :
    Prop :=
  let '(u, st1) := p in
  u = quot_univs m uctx /\ Inv st1 /\ ext st st1 /\ qfresh q m st st1 /\
  ~ In (quot_cert_of (kn (xq_name q) m)) (map fst (st_decls st1)) /\
  In (kn (xq_name q) m) (map fst (st_decls st1)).

(** The build of the quotient primitive [q] at [m]: the primitive, then
    its certificate. *)
Lemma build_quotient_ok st env uctx q m :
  Inv st -> In (XDQuot q) ds -> N.shiftr m (N.of_nat (List.length (xq_univs q))) = 0%N ->
  universe_context (xq_univs q) m = IOk (env, uctx) -> KernameSet.In (kn (xq_name q) m) (st_busy st) ->
  ~ KernameSet.In (kn (xq_name q) m) (st_done st) -> ~ In (kn (xq_name q) m) (map fst (st_decls st)) ->
  ~ In (quot_cert_of (kn (xq_name q) m)) (map fst (st_decls st)) ->
  rwp (build_quotient syms st env (uplain (xq_name q) m uctx) m q)
    (okQ (fun st' => exists st_b d, Inv st_b /\ ext st st_b /\ qfresh q m st st_b /\ good_qcert q m d /\
       Forall (ref_ok st_b) (decl_refs d) /\
       ~ In (quot_cert_of (kn (xq_name q) m)) (map fst (st_decls st_b)) /\
       In (kn (xq_name q) m) (map fst (st_decls st_b)) /\
       st' = push st_b (quot_cert_of (kn (xq_name q) m)) d)).
Proof.
  intros hi hq hm hu hbusy hnd hnk hnc.
  rewrite (uplain_quot q m uctx (Hds _ hq)).
  set (k := kn (xq_name q) m) in *.
  (* nothing the references push is [k] or its certificate *)
  assert (hfr : forall st1, ext st st1 -> cfresh st st1 ->
    ~ In k (map fst (st_decls st1)) /\ ~ In (quot_cert_of k) (map fst (st_decls st1)) /\
    ~ KernameSet.In k (st_done st1)).
  { intros st1 hx hf. split; [|split].
    - intros h. destruct (hf _ h) as [h'|[_ h']]; [exact (hnk h')|].
      exact (h' q m hq (or_intror eq_refl) (or_intror hbusy)).
    - intros h. destruct (hf _ h) as [h'|[_ h']]; [exact (hnc h')|].
      exact (h' q m hq (or_introl eq_refl) (or_intror hbusy)).
    - intros h. destruct hx as (_ & _ & xn & _). destruct (xn _ h) as [h'|h']; [exact (hnd h')|exact (h' hbusy)]. }
  unfold build_quotient. fold k.
  apply owp_mbind. eapply owp_mono with (Q := okQ (fun st1 => Inv st1 /\ ext st st1 /\ cfresh st st1)).
  2: { apply rwp_reference_all; [exact hi|]. intros st1 hi1 hx1 hf1. now split; [|split]. }
  intros [st1| |] h1; cbn [okQ] in h1 |- *; [|easy|easy]. destruct h1 as (hi1 & hx1 & hf1).
  destruct (hfr st1 hx1 hf1) as (hnk1 & hnc1 & hnd1).
  assert (hbusy1 : KernameSet.In k (st_busy st1)) by exact (busy_ext _ _ _ hx1 hbusy).
  apply owp_mbind. unfold mlift. cbn [owp].
  destruct (instance_of (map snd env)) as [own| |] eqn:hown; cbn [okQ]; [|exact I|exact I].
  apply owp_mbind. eapply owp_mono with (Q := okQ (qpost q m uctx st)).
  { (* the certificate *)
    intros [[u st2]| |] h2; cbn [okQ] in h2 |- *; [|easy|easy]. pair_red.
    destruct h2 as (-> & hi2 & hx2 & hf2 & hnc2 & hp2).
    apply rwp_translate_annotated_p; [exact hi2|].
    intros ty ty' st3 hi3 hx3 hf3 hty hpty hann hrty. pair_red.
    apply rwp_sort_of. intros srt. apply owp_mret.
    match goal with |- context [push st3 ?k ?d] => set (dd := d) end.
    exists st3, dd. split; [exact hi3|]. split; [exact (ext_trans _ _ _ hx2 hx3)|].
    split; [exact (qfresh_cfresh _ _ _ _ _ hx2 hf2 hf3)|].
    split; [|split; [|split; [|split; [|reflexivity]]]].
    - split; [exact hm|]. exists env, uctx. split; [exact hu|]. eexists. exists ty, own.
      split; [reflexivity|]. split; [reflexivity|]. split; [exact hty|].
      split; [exact hpty|]. split; [exact hann|]. split; [exact hown|]. split; reflexivity.
    - cbn [decl_refs dd Env.cst_type Env.cst_body term_refs].
      apply Forall_app_intro; [exact hrty|]. apply Forall_cons; [|apply Forall_nil].
      left. split; [right; exact (busy_ext _ _ _ (ext_trans _ _ _ hx2 hx3) hbusy)|].
      exists (XDQuot q), m. split; [exact hq|reflexivity].
    - intros h. destruct (hf3 _ h) as [h'|[_ h']]; [exact (hnc2 h')|].
      exact (h' q m hq (or_introl eq_refl) (or_intror (busy_ext _ _ _ hx2 hbusy))).
    - exact (decls_ext _ _ _ hx3 hp2). }
  (* the primitive *)
  assert (hpush : forall u d, u = quot_univs m uctx -> good_qprim q m d -> qpost q m uctx st (u, push st1 k d)).
  { intros u d -> hg. destruct (inv_push_qprim st1 q m d hi1 hq hnk1 hnd1 hbusy1 hg) as [hi2 hx2].
    split; [reflexivity|]. split; [exact hi2|]. split; [exact (ext_trans _ _ _ hx1 hx2)|].
    split; [|split].
    - intros k' [<-|hk']; [now right; left|]. destruct (hf1 _ hk') as [h|h]; [now left|now right; right].
    - intros [h|h]; [exact (qcert_kn _ _ _ (eq_sym h))|exact (hnc1 h)].
    - now left. }
  destruct (N.eqb m 0) eqn:hm0.
  - apply owp_mret. apply hpush; [unfold quot_univs; now rewrite hm0|]. split; [exact hm|]. exists env, uctx. split; [exact hu|].
    rewrite hm0. reflexivity.
  - apply owp_mbind. unfold mlift. cbn [owp].
    destruct (quot_masked_def (quotient_in_type syms) (xq_kind q) m) as [[T B0]|] eqn:hdef; cbn [okQ]; [|exact I]. pair_red.
    destruct (plain_sprop_def _ _ _ _ _ hdef) as [hpT hpB].
    apply rwp_annotate. intros ty hty. destruct (hty (plain_rshb _ hpT)) as [hrt het].
    destruct (ann_plain _ _ hrt het hpT) as [hpt het'].
    apply rwp_annotate. intros B hB. destruct (hB (plain_rshb _ hpB)) as [hrB heB].
    destruct (ann_plain _ _ hrB heB hpB) as [hpB' heB'].
    apply rwp_sort_of. intros srt. apply owp_mret.
    apply hpush; [unfold quot_univs; now rewrite hm0|]. split; [exact hm|]. exists env, uctx. split; [exact hu|]. rewrite hm0.
    exists (quotient_in_type syms), T, B0. eexists. exists B. split; [exact hdef|]. split; [reflexivity|].
    cbn [Env.cst_universes Env.cst_type Env.cst_body Env.cst_quot].
    split; [reflexivity|]. split; [exact hpt|]. split; [exact het'|]. split; [reflexivity|].
    split; [exact hpB'|]. split; [exact heB'|reflexivity].
Qed.

Lemma step_ensure_ok st n mask : Inv st -> mask_ok n mask ->
  rwp (step_ensure syms sks st n mask) (run_post (CEnsure st n mask)).
Proof.
  intros hi hmk. unfold step_ensure, step_ensure_with, step_ensure_using, specialize_all.
  change (universe_context_with None) with universe_context.
  change kn_shared with kn; change kn_rec_shared with kn_rec. cbn [run_post].
  unfold completed_name_mem.
  destruct (KernameSet.mem (kn n mask) (st_done st)) eqn:hd.
  { apply owp_mret. split; [exact hi|]. split; [apply ext_refl|]. split; [apply cfresh_refl|].
    left. left. now apply KernameSet.mem_spec. }
  apply owp_mbind. unfold mlift. cbn [owp].
  destruct (symbol_of syms n) as [s| |] eqn:hs; cbn [okQ]; [|easy|easy].
  pose proof (symbol_kinds n s hs) as hkind.
  destruct s as [c|i|i j|i r|q]; try contradiction.
  - (* a constant *)
    destruct hkind as [hin <-].
    destruct (KernameSet.mem (kn (xc_name c) mask) (st_busy st)) eqn:hb.
    { destruct KernameMap.mem; [|exact I]. apply owp_mret. split; [exact hi|]. split; [apply ext_refl|].
      split; [apply cfresh_refl|]. left. right. now apply KernameSet.mem_spec. }
    apply owp_mbind. destruct (universe_context (symbol_univs (SymC c)) mask) as [[env uctx]| |] eqn:hu;
      cbn [okQ owp]; [|easy|easy]. cbn [symbol_univs] in hu.
    set (st0 := set_busy st (KernameSet.add (kn (xc_name c) mask) (st_busy st))).
    assert (hi0 : Inv st0).
    { apply (inv_busy st); [exact hi|]. left. now exists (XDConst c), mask. }
    apply owp_mbind. eapply owp_mono; [|exact (build_constant_ok st0 env uctx c mask hi0 hin (hmk _ hs) hu)].
    intros [stc| |] h; cbn [okQ] in h |- *; [|easy|easy].
    destruct h as (st_b & d & hib & hxb & hfb & hg & hr & ->).
    apply owp_mret.
    change (push st_b (kn (xc_name c) mask) d) with (add_dones [] (push st_b (kn (xc_name c) mask) d)).
    destruct (ensure_final st st_b (kn (xc_name c) mask) (kn (xc_name c) mask) d [] hi hd hb)
      as (hf1 & hf2 & hf0 & hf3);
      [left; now exists c, mask|exact hib|exact hxb|exact hr|exact (cfresh_busy _ _ _ hfb)|].
    split; [exact hf1|]. split; [exact hf2|]. split; [exact hf0|]. left. now left.
  - (* an inductive type *)
    destruct hkind as [hin <-].
    destruct (KernameSet.mem (kn (xi_name i) mask) (st_busy st)) eqn:hb.
    { destruct KernameMap.mem; [|exact I]. apply owp_mret. split; [exact hi|]. split; [apply ext_refl|].
      split; [apply cfresh_refl|]. left. right. now apply KernameSet.mem_spec. }
    apply owp_mbind. destruct (universe_context (symbol_univs (SymI i)) mask) as [[env uctx]| |] eqn:hu;
      cbn [okQ owp]; [|easy|easy]. cbn [symbol_univs] in hu.
    set (st0 := set_busy st (KernameSet.add (kn (xi_name i) mask) (st_busy st))).
    assert (hi0 : Inv st0).
    { apply (inv_busy st); [exact hi|]. left. now exists (XDInd i), mask. }
    assert (hnc : forall c, In c (xi_ctors i) -> ~ certified st0 mask c).
    { intros c hc. apply (uncertified st i mask c hi hin hc).
      intros [h|h]; [exact (ks_mem_false _ _ hd h)|exact (ks_mem_false _ _ hb h)]. }
    apply owp_mbind. eapply owp_mono;
      [|exact (build_inductive_ok st0 env uctx i mask hi0 hin (hmk _ hs) hu (proj2 (ks_add _ _ _)
        (or_introl eq_refl))
          hnc)].
    intros [sti| |] h; cbn [okQ] in h |- *; [|easy|easy].
    destruct h as (st_b & d & hib & hxb & hg & hr & hkb & ->).
    apply owp_mret.
    destruct (ensure_final st st_b (kn (xi_name i) mask) (kn (xi_name i) mask) d (ctor_keys i mask) hi hd hb)
      as (hf1 & hf2 & hf0 & hf3); [right; left; now exists i, mask|exact hib|exact hxb|exact hr| |].
    { intros k hk. destruct (hkb k hk) as [h|[(c & hc & e)|[h h']]]; [now left| |].
      - right. split.
        + intros i' c' m' hi' hc' e'. right. rewrite e' in e. apply cert_inj in e as [e <-].
          now rewrite (ctor_same_owner i' i c' c hi' hin hc' hc e).
        + intros q m' _ [e'|e']; rewrite e' in e;
            [exfalso; exact (qcert_cert _ _ _ e)|exfalso; exact (cert_kn _ _ _ _ (eq_sym e))].
      - right. split.
        + intros i' c' m' hi' hc' e'. left. intros hdb. apply (h i' c' m' hi' hc' e').
          destruct hdb as [hdb|hdb]; [now left|right; cbn; apply ks_add; now right].
        + intros q m' hq e'. left. intros hdb. apply (h' q m' hq e').
          destruct hdb as [hdb|hdb]; [now left|right; cbn; apply ks_add; now right]. }
    split; [exact hf1|]. split; [exact hf2|]. split; [exact hf0|]. left. now left.
  - (* a constructor *)
    destruct hkind as (hin & c & hc & <-).
    cbn [ensure owp]. split; [split; [exact hi|]|].
    { intros s' hs'. rewrite (symbol_of_ind i s' hin hs'). exact (hmk _ hs).
      } intros [st'| |] h; cbn [okQ owp] in h |- *; [|easy|easy].
    destruct h as (hi' & hx' & hf' & ho). split; [exact hi'|]. split; [exact hx'|]. split; [exact hf'|].
    right. exists i, j.
    split; [exact hs|]. destruct ho as [ho|(i' & j' & hs' & _)]; [exact ho|].
    exfalso. exact (symbol_ind_not_ctor i i' j' hin hs').
  - (* a recursor *)
    destruct hkind as [hr <-].
    destruct (KernameSet.mem (kn (xrec_name r) mask) (st_busy st)) eqn:hb.
    { destruct KernameMap.mem; [|exact I]. apply owp_mret. split; [exact hi|]. split; [apply ext_refl|].
      split; [apply cfresh_refl|]. left. right. now apply KernameSet.mem_spec. }
    apply owp_mbind. destruct (universe_context (symbol_univs (SymR i r)) mask) as [[env uctx]| |] eqn:hu;
      cbn [okQ owp]; [|easy|easy]. cbn [symbol_univs] in hu.
    set (st0 := set_busy st (KernameSet.add (kn (xrec_name r) mask) (st_busy st))).
    assert (hi0 : Inv st0).
    { apply (inv_busy st); [exact hi|]. right. now exists i, r, mask. }
    apply owp_mbind. eapply owp_mono; [|exact (build_recursor_ok st0 env uctx i r mask hi0 hr (hmk _ hs) hu)].
    intros [str| |] h; cbn [okQ] in h |- *; [|easy|easy].
    destruct h as (st_b & d & hib & hxb & hfb & hg & hrf & ->).
    apply owp_mret.
    change (push st_b (kn_rec (xrec_name r) mask) d) with (add_dones [] (push st_b (kn_rec (xrec_name r)
      mask) d)).
    destruct (ensure_final st st_b (kn (xrec_name r) mask) (kn_rec (xrec_name r) mask) d [] hi hd hb)
      as (hf1 & hf2 & hf0 & hf3);
      [right; right; left;
        now exists i, r, mask|exact hib|exact hxb|exact hrf|exact (cfresh_busy _ _ _ hfb)|].
    split; [exact hf1|]. split; [exact hf2|]. split; [exact hf0|]. left. now left.
  - (* a quotient primitive *)
    destruct hkind as [hin <-].
    destruct (KernameSet.mem (kn (xq_name q) mask) (st_busy st)) eqn:hb.
    { destruct KernameMap.mem; [|exact I]. apply owp_mret. split; [exact hi|]. split; [apply ext_refl|].
      split; [apply cfresh_refl|]. left. right. now apply KernameSet.mem_spec. }
    apply owp_mbind. destruct (universe_context (symbol_univs (SymQ q)) mask) as [[env uctx]| |] eqn:hu;
      cbn [okQ owp]; [|easy|easy]. cbn [symbol_univs] in hu.
    set (st0 := set_busy st (KernameSet.add (kn (xq_name q) mask) (st_busy st))).
    assert (hi0 : Inv st0).
    { apply (inv_busy st); [exact hi|]. left. now exists (XDQuot q), mask. }
    assert (hndb : ~ in_db (kn (xq_name q) mask) st).
    { intros [h|h]; [exact (ks_mem_false _ _ hd h)|exact (ks_mem_false _ _ hb h)]. }
    apply owp_mbind. eapply owp_mono;
      [|exact (build_quotient_ok st0 env uctx q mask hi0 hin (hmk _ hs) hu
        (proj2 (ks_add _ _ _) (or_introl eq_refl))
         (ks_mem_false _ _ hd) (unpushed_key st q mask hi hin hndb)
         (unpushed_quot st q mask _ hi hin (or_introl eq_refl) hndb))].
    intros [stq| |] h; cbn [okQ] in h |- *; [|easy|easy].
    destruct h as (st_b & d & hib & hxb & hfb & hg & hr & hnc & hqp & ->).
    apply owp_mret.
    change (push st_b (quot_cert_of (kn (xq_name q) mask)) d)
      with (add_dones [] (push st_b (quot_cert_of (kn (xq_name q) mask)) d)).
    destruct (ensure_final st st_b (kn (xq_name q) mask) (quot_cert_of (kn (xq_name q) mask)) d [] hi hd hb)
      as (hf1 & hf2 & hf0 & hf3); [|exact hib|exact hxb|exact hr| |].
    + right; right; right. exists q, mask. split; [exact hin|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact hg|]. split; [reflexivity|]. split; [exact hnc|exact hqp].
    + intros k hk. destruct (hfb k hk) as [h|[->|[h h']]]; [now left| |].
      * right. split.
        -- intros i c m _ _ e. exfalso. exact (cert_kn _ _ _ _ (eq_sym e)).
        -- intros q' m' _ [e|e]; [exfalso; exact (qcert_kn _ _ _ (eq_sym e))|right; now rewrite e].
      * right. split.
        -- intros i c m hi' hc e. left. intros hdb. apply (h i c m hi' hc e).
           destruct hdb as [hdb|hdb]; [now left|right; cbn; apply ks_add; now right].
        -- intros q' m' hq' e. left. intros hdb. apply (h' q' m' hq' e).
           destruct hdb as [hdb|hdb]; [now left|right; cbn; apply ks_add; now right].
    + split; [exact hf1|]. split; [exact hf2|]. split; [exact hf0|]. left. now left.
Qed.

Lemma step_annotate_app g ctx f xs : (forall s, f <> tVar s) -> annotation_fixed (tApp f xs) = false ->
  step_annotate g ctx (tApp f xs) =
  mbind (mmap (annotate g ctx) xs) (fun xs => mbind (annotate g ctx f) (fun f => mret (app f xs))).
Proof. intros h hfx. unfold step_annotate. rewrite hfx. destruct f as [| | id | | | | | | | | | | | | | | | | |  | | ]; try reflexivity.
  now destruct (h id). Qed.

Lemma rwp_mmap2_rel {A C} (f : A -> branch term -> M C) (R : branch term -> C -> Prop) l1 l2 :
  (forall x y, rwp (f x y) (okQ (R y))) -> rwp (mmap2 f l1 l2) (okQ (Forall2 R l2)).
Proof.
  intros hf. induction l1 as [|x l1 ih] in l2 |- *; destruct l2 as [|y l2]; cbn [mmap2]; try exact I.
  - apply owp_mret. constructor.
  - apply owp_mbind. eapply owp_mono; [|exact (hf x y)]. intros [c| |] hc; cbn [okQ] in hc |- *; [|easy|easy].
    apply owp_mbind. eapply owp_mono; [|exact (ih l2)].
    intros [cs| |] hcs; cbn [okQ] in hcs |- *; [|easy|easy].
    apply owp_mret. now constructor.
Qed.

Lemma step_annotate_ok g ctx t : rwp (step_annotate g ctx t) (run_post (CAnnotate g ctx t)).
Proof.
  cbn [run_post].
  destruct (annotation_fixed t) eqn:hfx.
  { unfold step_annotate. rewrite hfx. apply owp_mret. split; [intros h; split; [exact h|reflexivity]|].
    intros _ _. exact (ann_fixed _ hfx). }
  destruct t as [| | | | | | | | f args | | | | ci p c brs | pr c | mfix idx | | | | | | | ];
    try discriminate hfx;
    try (unfold step_annotate; rewrite hfx; apply owp_mret; split; [intros h; split; [exact h|reflexivity]|];
         intros _ hq; cbn [pplain] in hq; first [apply ann_atom; exact I|destruct hq]).
  - (* tProd *)
    unfold step_annotate. rewrite hfx.
    apply rwp_annotate_ann. intros a' ha1 ha2.
    apply owp_mbind. unfold annotate_name. apply rwp_is_sprop_of. intros is_prop. apply owp_mret.
    apply rwp_annotate_ann. intros b' hb1 hb2.
    apply owp_mret. split.
    + intros hp. cbn [rshb] in hp. apply andb_prop in hp as [ha hb].
      destruct (ha1 ha) as (hpa & hea). destruct (hb1 hb) as (hpb & heb).
      cbn [rshb erd]. rewrite hpa, hpb, hea, heb. split; reflexivity.
    + intros hg [hqa hqb]. apply ann_prod; [reflexivity|exact (ha2 hg hqa)|exact (hb2 hg hqb)].
  - (* tLambda *)
    unfold step_annotate. rewrite hfx.
    apply rwp_annotate_ann. intros a' ha1 ha2.
    apply owp_mbind. unfold annotate_name. apply rwp_is_sprop_of. intros is_prop. apply owp_mret.
    apply rwp_annotate_ann. intros b' hb1 hb2.
    apply owp_mret. split.
    + intros hp. cbn [rshb] in hp. apply andb_prop in hp as [ha hb].
      destruct (ha1 ha) as (hpa & hea). destruct (hb1 hb) as (hpb & heb).
      cbn [rshb erd]. rewrite hpa, hpb, hea, heb. split; reflexivity.
    + intros hg [hqa hqb]. apply ann_lam; [reflexivity|exact (ha2 hg hqa)|exact (hb2 hg hqb)].
  - (* tLetIn *)
    unfold step_annotate. rewrite hfx.
    apply rwp_annotate_ann. intros a' ha1 ha2.
    apply owp_mbind. unfold annotate_name. apply rwp_is_sprop_of. intros is_prop. apply owp_mret.
    apply rwp_annotate_ann. intros v' hv1 hv2.
    apply rwp_annotate_ann. intros b' hb1 hb2.
    apply owp_mret. split.
    + intros hp. cbn [rshb] in hp. apply andb_prop in hp as [hp hb]. apply andb_prop in hp as [hv ha].
      destruct (ha1 ha) as (hpa & hea). destruct (hv1 hv) as (hpv & hev). destruct (hb1 hb) as (hpb & heb).
      cbn [rshb erd]. rewrite hpa, hpb, hpv, hea, heb, hev. split; reflexivity.
    + intros hg (hqv & hqa & hqb).
      apply ann_let; [reflexivity|exact (hv2 hg hqv)|exact (ha2 hg hqa)|exact (hb2 hg hqb)].
  - (* tApp *)
    destruct (var_or_not f) as [[s ->]|hf].
    2: { rewrite step_annotate_app by first [exact hf|exact hfx].
         apply owp_mbind. eapply owp_mono; [|apply rwp_mmap_ann].
         intros [ys| |] hys; cbn [okQ] in hys |- *; [|easy|easy].
         apply rwp_annotate_ann. intros f' hf1 hf2. apply owp_mret. split.
         - intros hp. cbn [rshb] in hp. rewrite !andb_true_iff in hp. destruct hp as [[[hf3 hx1] hpf] hxs].
           destruct (hf1 hpf) as (hpf' & hef). destruct (f2_annR_erd _ _ _ hys hxs) as (hpys & heys).
           assert (hne : ys <> []) by (intros ->; destruct args; [discriminate|]; inversion hys).
           assert (hnf : isApp f' = false) by (rewrite <- isApp_erd, hef, isApp_erd; now apply negb_true_iff).
           rewrite app_not_app by assumption. cbn [rshb erd]. rewrite hnf, hpf', hpys.
           split; [now destruct ys|]. now rewrite hef, heys.
         - intros hg hq. apply pplain_tApp in hq as (hf3 & hne & hqf & hqs); [|exact hf].
           pose proof (f2_annR_ann _ _ _ hys hg hqs) as hys'.
           assert (hne' : ys <> []) by (intros ->; inversion hys'; congruence).
           pose proof (ann_isApp _ _ (hf2 hg hqf) hf3) as hnf.
           rewrite app_not_app by assumption. exact (ann_app _ _ _ _ (hf2 hg hqf) hys' hnf hne'). }
    destruct args as [|c rest].
    { unfold step_annotate. rewrite hfx. cbn [mmap]. apply owp_mbind. apply owp_mret. apply rwp_annotate_ann. intros f' _ _.
      apply owp_mret. split; [now rewrite rshb_var|]. intros _ (_ & hne & _). congruence. }
    (* a projection *)
    unfold step_annotate. rewrite hfx.
    destruct (String.prefix projection_prefix s) eqn:hpre; cbn [negb]; [|exact I].
    destruct (last_colon s 0 None) as [split|] eqn:hlc; [|exact I].
    destruct (Nat.ltb split 11) eqn:hlt; [exact I|].
    destruct (parse_decimal _) as [k|] eqn:hk; [|exact I].
    assert (hpv : projection_var s = Some (String.substring 11 (split - 11) s, k))
      by (unfold projection_var; now rewrite hpre, hlc, hlt, hk).
    apply rwp_annotate_ann. intros c' _ hc2.
    apply owp_mbind. cbn [infer owp]. split; [exact I|].
    intros [ty| |] hty; cbn [okQ owp]; [|exact I|exact I].
    apply owp_mbind. cbn [whnf owp]. split; [exact I|].
    intros [ty'| |] hty'; cbn [okQ owp]; [|exact I|exact I].
    destruct (deapp ty') as [h args0] eqn:hd. cbn [fst]. destruct h; try exact I.
    destruct (negb (String.prefix _ _)) eqn:hpn; [exact I|].
    apply owp_mbind. eapply owp_mono; [|apply rwp_mmap_ann].
    intros [rest'| |] hrest; cbn [okQ] in hrest |- *; [|easy|easy].
    apply owp_mbind. cbn [project owp]. split; [exact I|].
    intros [P| |] hP; cbn [okQ owp]; [|exact I|exact I].
    apply owp_mret. split; [now rewrite rshb_var|].
    intros hg hq. apply pplain_var in hq as ((n & k0 & hn) & hqc & hqr).
    rewrite hpv in hn. injection hn as hname <-.
    pose proof (hc2 hg hqc) as hac. pose proof (ann_rshb _ _ hac) as hrc'.
    cbn [run_post] in hP, hty, hty'.
    destruct (hP hg hrc') as (ty2 & ty2' & i2 & u2 & args2 & n2 & m2 & c'' & hg1 & hg2 & hd2 & -> & hrc'' &
      hec'' & hpf).
    pose proof (graph_functional _ _ _ _ hty hg1) as e1. injection e1 as <-.
    pose proof (graph_functional _ _ _ _ hty' hg2) as e2. injection e2 as <-.
    rewrite hd in hd2. injection hd2 as -> _ _.
    apply negb_false_iff in hpn. cbn [inductive_mind ind kn snd] in hpn. rewrite hname in hpn.
    apply render_prefix_inj in hpn as <-.
    apply (ann_proj s n k c rest c'' P rest'); [now rewrite hpv, hname|exact (ann_erd _ _ hac _ hrc'' hec'')|
      exact hpf|exact (f2_annR_ann _ _ _ hrest hg hqr)].
  - (* tCase: the predicate is erased *)
    destruct (rshb _) eqn:hp; cbn [rshb] in hp;
      [|eapply owp_mono; [|apply owp_annotate_any; exact rpure];
        intros [t'| |] _; cbn; [split; [intros h; discriminate h|intros _ []]|easy|easy]].
    apply andb_prop in hp as [hpc hpb]. unfold step_annotate. rewrite hfx.
    apply rwp_annotate. intros c' hc'. destruct (hc' hpc) as (hpc' & hec).
    rwp_pure. rwp_pure.
    match goal with |- context [deapp ?x] => destruct (deapp x) as [h args] end. cbv beta iota zeta.
    destruct h; try exact I.
    destruct negb; [exact I|].
    apply owp_mbind. unfold mlift. cbn [owp].
    destruct (idecl g ind) as [[m d]| |]; cbn [okQ]; [|exact I|exact I].
    cbv beta iota zeta. apply owp_mbind. cbn [owp].
    destruct (take _ args) as [pars| |]; cbn [okQ]; [|exact I|exact I].
    match goal with |- context [telescope ?a ?b ?c] => destruct (telescope a b c) as [pctx ids] end.
    cbv beta iota zeta.
    apply rwp_annotate. intros r' _.
    apply owp_mbind. eapply owp_mono.
    2: { apply (rwp_mmap2_rel _ (fun b b' => (rshb (bbody b) = true -> rshb (bbody b') = true /\
           erd (bbody b') = erd (bbody b)) /\ bcontext b' = bcontext b)).
         intros cd b.
         match goal with |- context [telescope ?a ?b ?c] => destruct (telescope a b c) as [bctx _] end.
         cbv beta iota zeta. apply rwp_annotate. intros body hbody. apply owp_mret.
         split; [exact hbody|reflexivity]. }
    intros [bs'| |] hbs; cbn [okQ] in hbs |- *; [|easy|easy].
    rwp_pure. apply rwp_sort_of. intros srt. apply owp_mret. split; [intros _|intros _ []].
    assert (hb' : forallb (fun b => rshb (bbody b)) bs' = true /\
      map (fun b => {| bcontext := map erase_aname (bcontext b); bbody := erd (bbody b) |}) bs' =
      map (fun b => {| bcontext := map erase_aname (bcontext b); bbody := erd (bbody b) |}) brs).
    { clear -hbs hpb. induction hbs as [|b b' l l' [r e] _ ih]; [easy|]. cbn in hpb |- *.
      apply andb_prop in hpb as [h1 h2]. destruct (r h1) as (r1 & r2). destruct (ih h2) as (i1 & i2).
      rewrite r1, i1, r2, e, i2. split; reflexivity. }
    destruct hb' as (hb1 & hb2). cbn [rshb erd]. rewrite hpc', hb1, hec, hb2. split; reflexivity.
  - (* tProj *)
    destruct (rshb _) eqn:hp; cbn [rshb] in hp;
      [|eapply owp_mono; [|apply owp_annotate_any; exact rpure];
        intros [t'| |] _; cbn; [split; [intros h; discriminate h|intros _ []]|easy|easy]].
    unfold step_annotate. rewrite hfx. apply rwp_annotate. intros c' hc'. destruct (hc' hp) as (h1 & h2). apply owp_mret.
    split; [intros _|intros _ []].
    cbn [rshb erd]. now rewrite h1, h2.
  - (* tFix *)
    destruct (rshb _) eqn:hp; cbn [rshb] in hp;
      [|eapply owp_mono; [|apply owp_annotate_any; exact rpure];
        intros [t'| |] _; cbn; [split; [intros h; discriminate h|intros _ []]|easy|easy]].
    unfold step_annotate. rewrite hfx. apply owp_mbind. eapply owp_mono.
    2: { apply (rwp_mmap_rel _ (fun d d' => (rshb (dtype d) = true -> rshb (dtype d') = true /\
           erd (dtype d') = erd (dtype d)) /\
           erase_aname (dname d') = erase_aname (dname d) /\ dbody d' = dbody d /\ rarg d' = rarg d)).
         intros d _. apply rwp_annotate. intros ty hty. apply owp_mbind. unfold annotate_name.
         apply rwp_is_sprop_of. intros is_prop.
         apply owp_mret. apply owp_mret. split; [exact hty|repeat split]. }
    intros [ds1| |] h1; cbn [okQ] in h1 |- *; [|easy|easy]. cbv beta zeta.
    apply owp_mbind. eapply owp_mono.
    2: { match goal with |- context [mmap ?f ds1] =>
           apply (rwp_mmap_rel f (fun d d' => (rshb (dbody d) = true -> rshb (dbody d') = true /\
             erd (dbody d') = erd (dbody d)) /\
             dname d' = dname d /\ dtype d' = dtype d /\ rarg d' = rarg d)) end.
         intros d _. apply rwp_annotate. intros b hb. apply owp_mret. split; [exact hb|repeat split]. }
    intros [ds2| |] h2; cbn [okQ] in h2 |- *; [|easy|easy]. apply owp_mret. split; [intros _|intros _ []].
    assert (h : forallb (fun d => rshb (dtype d) && rshb (dbody d)) ds2 = true /\
      map (fun d => {| dname := erase_aname (dname d); dtype := erd (dtype d); dbody := erd (dbody d);
        rarg := rarg d |}) ds2 =
      map (fun d => {| dname := erase_aname (dname d); dtype := erd (dtype d); dbody := erd (dbody d);
        rarg := rarg d |}) mfix).
    { revert hp h1 h2. clear. generalize ds1 ds2. clear ds1 ds2.
      induction mfix as [|d l ih]; intros ds1 ds2 hp h1 h2.
      - inversion h1; subst. inversion h2; subst. easy.
      - inversion h1 as [|? d1 ? l1 [r1 [n1 [b1 a1]]] h1']; subst.
        inversion h2 as [|? d2 ? l2 [r2 [n2 [t2 a2]]] h2']; subst.
        cbn in hp. rewrite !andb_true_iff in hp. destruct hp as [[hpt hpd] hpl].
        destruct (r1 hpt) as (rt & et). rewrite b1 in r2. destruct (r2 hpd) as (rd & ed).
        destruct (ih _ _ hpl h1' h2') as (i1 & i2). cbn [forallb map]. rewrite t2, rt, rd, i1.
        split; [reflexivity|].
        f_equal; [|exact i2]; f_equal; congruence. }
    destruct h as (h3 & h4). cbn [rshb erd]. rewrite h3, h4. split; reflexivity.
Qed.

Lemma erd_case1_inv P ci p c bctx r : rshb P = true ->
  erd P = erd (tCase ci p c [{| bcontext := bctx; bbody := tRel r |}]) ->
  exists ci' p' c' bctx', P = tCase ci' p' c' [{| bcontext := bctx'; bbody := tRel r |}] /\
    ci_ind ci' = ci_ind ci /\
    List.length bctx' = List.length bctx /\ rshb c' = true /\ erd c' = erd c.
Proof.
  destruct P; cbn [erd rshb]; intros hr e; try discriminate e. injection e as e1 e2 e3 e4.
  apply andb_prop in hr as [hr1 _]. destruct branches as [|[bctx' body] [|]]; try discriminate e4.
  injection e4 as e5 e6. destruct body; try discriminate e6. injection e6 as ->.
  do 4 eexists. split; [reflexivity|]. split; [exact e1|]. split; [|now split].
  rewrite <- (length_map erase_aname bctx'), e5. apply length_map.
Qed.

Lemma step_project_ok g ctx k c : rwp (step_project g ctx k c) (run_post (CProject g ctx k c)).
Proof.
  cbn [run_post]. unfold step_project.
  apply owp_mbind. cbn [infer owp]. split; [exact I|]. intros [ty| |] hty; cbn [okQ owp]; [|exact I|exact I].
  apply owp_mbind. cbn [whnf owp]. split; [exact I|]. intros [ty'| |] hty'; cbn [okQ owp]; [|exact I|exact I].
  cbn [run_post] in hty, hty'.
  destruct (deapp ty') as [h args] eqn:hd. destruct h as [| | | | | | | | | k0 u0 | i u | | | | | | | | | | | ];
    try exact I; [now destruct (is_quot_kn k0)|].
  destruct (negb (Nat.eqb (inductive_ind i) 0)) eqn:h0; [exact I|].
  apply negb_false_iff, Nat.eqb_eq in h0.
  apply owp_mbind. unfold mlift. cbn [owp].
  destruct (idecl g i) as [[m d]| |] eqn:hid; cbn [okQ]; [|exact I|exact I]. cbv beta iota.
  assert (hshape : genv_ok g -> exists n m', i = ind (kn n m') /\ is_quot_kn (kn n m') = false).
  { intros hg. apply idecl_inv in hid as [hf _]. destruct (hg _ _ hf) as (n & m' & e & hq). exists n, m'.
    destruct i as [K ii]; cbn in e, h0 |- *. subst. now split. }
  destruct (Env.ind_indices d); [|exact I].
  destruct (Env.ind_ctors d) as [|cd [|]]; try exact I. cbv zeta.
  destruct (Nat.leb _ k) eqn:hk; [exact I|]. apply Nat.leb_gt in hk. rewrite ?List.length_rev in hk.
  apply owp_mbind. unfold mlift. cbn [owp]. destruct (nth_i _ k) as [field| |]; cbn [okQ]; [|exact I|exact I].
  match goal with |- owp (mbind ?m ?kk) ?Q => enough (hkk : rwp (kk tt) Q) end.
  { apply owp_mbind_gen. destruct Sort.is_sprop; [|exact hkk].
    destruct relevance_eqb; [exact I|]. destruct existsb; [exact I|exact hkk]. }
  cbv beta. destruct (Nat.ltb k _).
  - apply owp_mret. intros hg hrc. destruct (hshape hg) as (n & m' & -> & hq).
    exists ty, ty', (ind (kn n m')), u, args, n, m', c. do 6 (split; [easy|]). now apply pf_proj.
  - apply owp_mbind. unfold mlift. cbn [owp].
    destruct (take _ args) as [pars| |]; cbn [okQ]; [|exact I|exact I]. cbv zeta.
    apply owp_mbind. eapply owp_mono; [|apply owp_mlist_init_any; [|intros; exact I]].
    2: { intros j. destruct occurs; [|now apply owp_mret]. cbn [project owp]. split; [exact I|].
         intros [?| |] _; exact I. }
    intros [earlier| |] _; cbn [okQ]; [|exact I|exact I]. cbv zeta.
    cbn [annotate owp]. split; [exact I|]. intros [P| |] hP; cbn [okQ owp]; [|exact I|exact I].
    intros hg hrc. destruct hP as [hP _]. cbn [rshb] in hP. rewrite hrc in hP.
    destruct (hP eq_refl) as (hrP & heP).
    destruct (erd_case1_inv _ _ _ _ _ _ hrP heP) as (ci' & p' & c' & bctx' & -> & hci & hl & hrc' & hec').
    destruct (hshape hg) as (n & m' & -> & hq).
    exists ty, ty', (ind (kn n m')), u, args, n, m', c'. do 6 (split; [easy|]).
    assert (hnf : #|List.rev (Env.cstr_args cd)| = #|bctx'|) by (now rewrite List.length_rev, hl, length_map).
    rewrite hnf.
    apply (pf_case n k m'); [exact hci|exact hq|rewrite length_map in hl;
      pose proof (List.length_rev (Env.cstr_args cd)); lia].
Qed.

(** The recursors of [i], ensured in turn. *)
Lemma rwp_initial_recs i rs (m0 : M istate) st0 (Q : istate -> Prop) :
  (forall st st', Q st -> ext st st' -> Q st') -> (forall r, In r rs -> rec_in i r) ->
  rwp m0 (okQ (fun st => Inv st /\ ext st0 st /\ Q st)) ->
  rwp (fold_left (fun m r => mlet st := m in initial st (xrec_name r) (xrec_univs r)) rs m0)
    (okQ (fun st => Inv st /\ ext st0 st /\ Q st /\ forall r, In r rs -> in_db (kn (xrec_name r) 0) st)).
Proof.
  intros hQ hrs h. induction rs as [|r rs ih] in m0, Q, hQ, hrs, h |- *; cbn [fold_left].
  { eapply owp_mono; [|exact h]. intros [st| |] hs; cbn [okQ] in hs |- *; [|easy|easy].
    destruct hs as (h1 & h2 & h3). split; [exact h1|]. split; [exact h2|]. split; [exact h3|]. intros r []. }
  eapply owp_mono; [|apply (ih _ (fun st => Q st /\ in_db (kn (xrec_name r) 0) st))].
  - intros [st| |] hs; cbn [okQ] in hs |- *; [|easy|easy]. destruct hs as (h1 & h2 & [h3 h4] & h5).
    split; [exact h1|]. split; [exact h2|]. split; [exact h3|].
    intros r' [<-|hr']; [exact h4|exact (h5 r' hr')].
  - intros st st' [hq hd] hx. split; [exact (hQ _ _ hq hx)|exact (in_db_ext _ _ _ hx hd)].
  - intros r' hr'. apply hrs. now right.
  - apply owp_mbind. eapply owp_mono; [|exact h]. intros [st| |] hs; cbn [okQ] in hs |- *; [|easy|easy].
    destruct hs as (h1 & h2 & h3). unfold initial.
    cbn [ensure owp]. split; [split; [exact h1|intros s' _; apply N.shiftr_0_l]|].
    intros [st'| |] h'; cbn [okQ owp] in h' |- *; [|easy|easy]. destruct h' as (h1' & h2' & _ & ho).
    split; [exact h1'|]. split; [exact (ext_trans _ _ _ h2 h2')|]. split; [exact (hQ _ _ h3 h2')|].
    destruct ho as [ho|(i' & j & hs & _)]; [exact ho|].
    exfalso. apply symbol_kinds in hs as (hi' & c & hc & e).
    exact (rec_not_ctor i r i' c (hrs r (or_introl eq_refl)) hi' (nth_error_In _ _ hc) (f_equal name_key
      (eq_sym e))).
Qed.

Lemma step_import_ok st ds' : Inv st -> incl ds' ds -> rwp (step_import st ds') (run_post (CImport st ds')).
Proof.
  cbn [run_post]. induction ds' as [|d ds' ih] in st |- *; intros hi hincl; cbn [step_import].
  { apply owp_mret. split; [exact hi|]. split; [apply ext_refl|]. split; [intros d []|intros i r []]. }
  assert (hind : forall st1 st2 n, owner_in st1 n 0 -> ext st1 st2 ->
      (forall i j, symbol_of syms n <> IOk (SymK i j)) -> in_db (kn n 0) st2).
  { intros st1 st2 n ho hx hk. destruct ho as [h|(i & j & hs & _)]; [exact (in_db_ext _ _ _ hx h)|].
    exfalso. exact (hk i j hs). }
  destruct d as [c|i|q].
  - apply owp_mbind. unfold initial.
    cbn [ensure owp]. split; [split; [exact hi|intros s' _; apply N.shiftr_0_l]|].
    intros [st1| |] h1; cbn [okQ owp] in h1 |- *; [|easy|easy]. destruct h1 as (hi1 & hx1 & _ & hk).
    eapply owp_mono; [|exact (ih st1 hi1 (fun x h => hincl x (or_intror h)))].
    intros [st2| |] h; cbn [okQ] in h |- *; [|easy|easy]. destruct h as (hi2 & hx2 & hcov & hcovr).
    split; [exact hi2|]. split; [exact (ext_trans _ _ _ hx1 hx2)|]. split.
    + intros d' [<-|h]; [|exact (hcov d' h)].
      apply (hind st1 st2); [exact hk|exact hx2|]. intros i j hs.
      apply symbol_kinds in hs as (hi' & c' & hc' & e).
      apply (ctor_not_decl ds (XDConst c) i c' Hnames (hincl _ (or_introl eq_refl)) hi');
        [now apply nth_error_In in hc'|]. cbn. now rewrite e.
    + intros i r [e|hi'] hr; [discriminate|exact (hcovr i r hi' hr)].
  - apply owp_mbind. unfold initial.
    cbn [ensure owp]. split; [split; [exact hi|intros s' _; apply N.shiftr_0_l]|].
    intros [st1| |] h1; cbn [okQ owp] in h1 |- *; [|easy|easy]. destruct h1 as (hi1 & hx1 & _ & hk).
    assert (hin : In (XDInd i) ds) by (apply hincl; now left).
    apply owp_mbind. eapply owp_mono.
    2: { apply (rwp_initial_recs i (xi_recs i) (mret st1) st1 (fun st' => in_db (kn (xi_name i) 0) st')).
         - intros sa sb h hx. exact (in_db_ext _ _ _ hx h).
         - intros r hr. now split.
         - apply owp_mret. split; [exact hi1|]. split; [apply ext_refl|].
           apply (hind st1 st1); [exact hk|apply ext_refl|]. intros i' j hs.
           exact (symbol_ind_not_ctor i i' j hin hs). }
    intros [st1'| |] h1'; cbn [okQ] in h1' |- *; [|easy|easy]. destruct h1' as (hi1' & hx1' & hki & hkr).
    eapply owp_mono; [|exact (ih st1' hi1' (fun x h => hincl x (or_intror h)))].
    intros [st2| |] h; cbn [okQ] in h |- *; [|easy|easy]. destruct h as (hi2 & hx2 & hcov & hcovr).
    split; [exact hi2|]. split; [exact (ext_trans _ _ _ hx1 (ext_trans _ _ _ hx1' hx2))|]. split.
    + intros d' [<-|h]; [|exact (hcov d' h)]. exact (in_db_ext _ _ _ hx2 hki).
    + intros i' r [e|hi'] hr; [|exact (hcovr i' r hi' hr)]. injection e as <-.
      exact (in_db_ext _ _ _ hx2 (hkr r hr)).
  - apply owp_mbind. unfold initial.
    cbn [ensure owp]. split; [split; [exact hi|intros s' _; apply N.shiftr_0_l]|].
    intros [st1| |] h1; cbn [okQ owp] in h1 |- *; [|easy|easy]. destruct h1 as (hi1 & hx1 & _ & hk).
    eapply owp_mono; [|exact (ih st1 hi1 (fun x h => hincl x (or_intror h)))].
    intros [st2| |] h; cbn [okQ] in h |- *; [|easy|easy]. destruct h as (hi2 & hx2 & hcov & hcovr).
    split; [exact hi2|]. split; [exact (ext_trans _ _ _ hx1 hx2)|]. split.
    + intros d' [<-|h]; [|exact (hcov d' h)].
      apply (hind st1 st2); [exact hk|exact hx2|]. intros i j hs.
      apply symbol_kinds in hs as (hi' & c' & hc' & e).
      apply (ctor_not_decl ds (XDQuot q) i c' Hnames (hincl _ (or_introl eq_refl)) hi');
        [now apply nth_error_In in hc'|]. cbn. now rewrite e.
    + intros i r [e|hi'] hr; [discriminate|exact (hcovr i r hi' hr)].
Qed.

Theorem run_funind : funind (step syms sks) run_pre run_post.
Proof.
  intros c hpre. apply owp_ind_step. destruct c as [g t|g ctx t|g ctx t|g ctx k t|st env e|st n mask|st ds'];
    cbn [step].
  - eapply owp_mono; [|apply (owp_graph (step syms sks) run_pre iw_call run_post (CWhnf g t))].
    + intros v [h _]. exact h.
    + intros [] w hy hw; try contradiction; exact hw.
    + apply owp_whnf_iw. intros [] hc; try contradiction; split; easy.
  - eapply owp_mono; [|apply (owp_graph (step syms sks) run_pre iw_call run_post (CInfer g ctx t))].
    + intros v [h _]. exact h.
    + intros [] w hy hw; try contradiction; exact hw.
    + apply owp_infer_iw. intros [] hc; try contradiction; split; easy.
  - apply step_annotate_ok.
  - apply step_project_ok.
  - exact (step_translate_ok st env e hpre).
  - destruct hpre as [hi hm]. exact (step_ensure_ok st n mask hi hm).
  - destruct hpre as [hi hincl]. exact (step_import_ok st ds' hi hincl).
Qed.

(** A run of the translation of a file of constants, inductive types and quotients:
    every declaration and recursor is pushed at mask 0, and every
    declaration pushed (at any mask) is its translation; nothing is left
    busy. *)
Theorem run_import st : graph (step syms sks) (CImport st_init ds) (IOk st) ->
  Inv st /\ (forall d, In d ds -> KernameSet.In (decl_key d 0) (st_done st)) /\
  (forall i r, rec_in i r -> KernameSet.In (kn (xrec_name r) 0) (st_done st)) /\
  (forall k, ~ KernameSet.In k (st_busy st)).
Proof.
  intros hg. assert (hpre : run_pre (CImport st_init ds)).
  { split; [|apply incl_refl]. split; [constructor|]. split; [intros k d []|].
    split; [|split; [|split]].
    - intros k h. now apply KernameSet.empty_spec in h.
    - intros k h. now apply KernameSet.empty_spec in h.
    - intros k d [].
    - split; [intros i m mb b _ h|intros k mb h]; cbn in h; now apply find_empty in h. }
  pose proof (funind_graph _ _ _ _ _ run_funind hpre hg) as (hi & hx & hcov & hcovr). cbn in hx.
  destruct hx as (xb & _).
  assert (hnb : forall k, ~ KernameSet.In k (st_busy st)) by (intros k h; apply xb in h;
    now apply KernameSet.empty_spec in h).
  split; [exact hi|]. split; [|split; [|exact hnb]].
  - intros d hd. destruct (hcov d hd) as [h|h]; [exact h|]. now apply hnb in h.
  - intros i r [hi' hr]. destruct (hcovr i r hi' hr) as [h|h]; [exact h|]. now apply hnb in h.
Qed.

(** A done key of a declaration is pushed. *)
Lemma done_pushed st d m : Inv st -> In d ds ->
  KernameSet.In (decl_key d m) (st_done st) -> In (decl_key d m) (map fst (st_decls st)).
Proof.
  intros (_ & _ & hdn & _) hd hk.
  destruct (hdn _ hk) as [h|[(i & m' & hi & _ & hk')|(i & r & m' & hr & e & _)]]; [exact h| |].
  - exfalso. unfold ctor_keys in hk'. apply in_map_iff in hk' as (c & e & hc). unfold decl_key in e.
    apply kn_inj in e as [e _]. exact (ctor_not_decl ds d i c Hnames hd hi hc (f_equal name_key e)).
  - exfalso. unfold decl_key in e. apply kn_inj in e as [e _].
    exact (rec_not_decl i r d hr hd (f_equal name_key (eq_sym e))).
Qed.

(** A done key of a quotient primitive: the primitive and its
    certificate are pushed. *)
Lemma done_quot st q m : Inv st -> In (XDQuot q) ds -> KernameSet.In (kn (xq_name q) m) (st_done st) ->
  In (quot_cert_of (kn (xq_name q) m)) (map fst (st_decls st)) /\ In (kn (xq_name q) m) (map fst (st_decls st)).
Proof.
  intros hi hq hk. pose proof (done_pushed st (XDQuot q) m hi hq hk) as h. split; [|exact h].
  pose proof hi as (_ & good & _).
  pose proof h as h'. apply in_map_iff in h' as ([k d] & e & hin). cbn in e. subst k.
  destruct (good _ _ hin) as [(c & m' & hc & e & _)|[(i & m' & hi' & e & _)|[(i & r & m' & _ & e & _)|
    [(i & c & m' & _ & _ & e & _)|[(q' & m' & hq' & e & hg & _ & hc)|(q' & m' & _ & e & _)]]]]];
    [| |exfalso; exact (kn_kn_rec _ _ _ _ e)|exfalso; exact (cert_kn _ _ _ _ (eq_sym e))| |
     exfalso; exact (qcert_kn _ _ _ (eq_sym e))].
  - exfalso. apply kn_inj in e as [e _]. pose proof (quot_decl q _ hq hc (f_equal name_key e)).
    discriminate.
  - exfalso. apply kn_inj in e as [e _]. pose proof (quot_decl q _ hq hi' (f_equal name_key e)).
    discriminate.
  - apply kn_inj in e as [e em]. subst m'. pose proof (quot_same q q' hq hq' e) as eq. subst q'.
    exact (hc hk).
Qed.

(** A done key of a recursor: the recursor is pushed. *)
Lemma done_pushed_rec st i r m : Inv st -> rec_in i r -> KernameSet.In (kn (xrec_name r) m) (st_done st) ->
  In (kn_rec (xrec_name r) m) (map fst (st_decls st)).
Proof.
  intros hi hr hk. pose proof hi as (_ & good & hdn & _).
  destruct (hdn _ hk) as [h|[(i' & m' & hi' & _ & hk')|(i' & r' & m' & hr' & e & h)]].
  - exfalso. apply in_map_iff in h as ([k d] & e & h). cbn in e. subst k.
    destruct (good _ _ h) as [(c & m' & hc & e & _)|[(i' & m' & hi' & e & _)|[(i' & r' & m' & _ & e & _)|
      [(i' & c & m' & _ & _ & e & _)|[(q & m' & hq & e & _)|(q & m' & _ & e & _)]]]]].
    + apply kn_inj in e as [e _]. exact (rec_not_decl i r (XDConst c) hr hc (f_equal name_key e)).
    + apply kn_inj in e as [e _]. exact (rec_not_decl i r (XDInd i') hr hi' (f_equal name_key e)).
    + exact (kn_kn_rec _ _ _ _ e).
    + exact (cert_kn _ _ _ _ (eq_sym e)).
    + apply kn_inj in e as [e _]. exact (rec_not_decl i r (XDQuot q) hr hq (f_equal name_key e)).
    + exact (qcert_kn _ _ _ (eq_sym e)).
  - exfalso. unfold ctor_keys in hk'. apply in_map_iff in hk' as (c & e & hc). apply kn_inj in e as [e _].
    exact (rec_not_ctor i r i' c hr hi' hc (f_equal name_key (eq_sym e))).
  - apply kn_inj in e as [e <-]. destruct (rec_same i r i' r' hr hr' (f_equal name_key e)) as [-> ->].
    exact h.
Qed.

(** The declaration read at mask 0 for each declaration of the input:
    its own, or the certificate of a quotient primitive. *)
Definition src_key (d : xdecl) : kername :=
  match d with XDQuot q => quot_cert_of (kn (xq_name q) 0) | _ => decl_key d 0 end.

Lemma run_decl_key st d : Inv st -> In d ds -> KernameSet.In (decl_key d 0) (st_done st) ->
  In (src_key d) (map fst (st_decls st)).
Proof.
  intros hi hd hk.
  destruct d as [c|i|q]; [exact (done_pushed st _ 0 hi hd hk)|exact (done_pushed st _ 0 hi hd hk)|].
  exact (proj1 (done_quot st q 0 hi hd hk)).
Qed.

(** At the end of a run, the block of every certificate pushed is pushed. *)
Lemma run_cert_block st i c m : Inv st -> (forall k, ~ KernameSet.In k (st_busy st)) -> In (XDInd i) ds ->
  In c (xi_ctors i) -> certified st m c -> In (kn (xi_name i) m) (map fst (st_decls st)).
Proof.
  intros hi hnb hin hc h. pose proof hi as (_ & good & _). apply in_map_iff in h as ([k d] & e & h).
  cbn in e. subst k.
  destruct (good _ _ h) as [(c' & m' & _ & e & _)|[(i' & m' & _ & e & _)|[(i' & r & m' & _ & e & _)|
    [(i' & c' & m' & hi' & hc' & e & _ & hdb)|[(q & m' & _ & e & _)|(q & m' & _ & e & _)]]]]];
    [exfalso; exact (cert_kn _ _ _ _ e)|exfalso; exact (cert_kn _ _ _ _ e)|exfalso;
      exact (cert_kn_rec _ _ _ _ e)| |exfalso; exact (cert_kn _ _ _ _ e)|
     exfalso; exact (qcert_cert _ _ _ (eq_sym e))].
  apply cert_inj in e as [e <-]. pose proof (ctor_same_owner i i' c c' hin hi' hc hc' e) as <-.
  destruct hdb as [hdb|hdb]; [|now apply hnb in hdb].
  exact (done_pushed st (XDInd i) m hi hin hdb).
Qed.

(** At the end of a run, the primitive of every quotient certificate
    pushed is pushed. *)
Lemma run_qcert_prim st q m : Inv st -> (forall k, ~ KernameSet.In k (st_busy st)) -> In (XDQuot q) ds ->
  In (quot_cert_of (kn (xq_name q) m)) (map fst (st_decls st)) ->
  In (kn (xq_name q) m) (map fst (st_decls st)).
Proof.
  intros hi hnb hq h. pose proof hi as (_ & good & _). apply in_map_iff in h as ([k d] & e & h).
  cbn in e. subst k.
  destruct (good _ _ h) as [(c' & m' & _ & e & _)|[(i' & m' & _ & e & _)|[(i' & r & m' & _ & e & _)|
    [(i' & c' & m' & _ & _ & e & _)|[(q' & m' & _ & e & _)|(q' & m' & hq' & e & _ & hdb)]]]]];
    [exfalso; exact (qcert_kn _ _ _ e)|exfalso; exact (qcert_kn _ _ _ e)|exfalso;
      exact (qcert_kn_rec _ _ _ e)|
     exfalso; exact (qcert_cert _ _ _ e)|exfalso; exact (qcert_kn _ _ _ e)|].
  apply qcert_inj in e as [e <-]. pose proof (quot_same q q' hq hq' e) as <-.
  destruct hdb as [hdb|hdb]; [|now apply hnb in hdb]. exact (proj2 (done_quot st q m hi hq hdb)).
Qed.

(** At the end of a run, every reference of a declaration pushed, but a
    quotient primitive, is to a declaration pushed. *)
Lemma run_refs st : Inv st -> (forall k, ~ KernameSet.In k (st_busy st)) ->
  forall k d, In (k, d) (st_decls st) -> ~ prim_key k -> forall k', In k' (decl_refs d) ->
    In k' (map fst (st_decls st)).
Proof.
  intros hi hnb k d hin hnp k' hk'. pose proof hi as (_ & _ & _ & _ & rf & _).
  destruct (proj1 (Forall_forall _ _) (rf k d hin hnp) k' hk') as
    [[[h|h] (d0 & m & hd0 & ->)]|(i & r & m & hr & -> & [h|h])]; try (now apply hnb in h).
  - exact (done_pushed st d0 m hi hd0 h).
  - exact (done_pushed_rec st i r m hi hr h).
Qed.

End Run.

(** The import paths pass no skeletons: the memo of [build_constant] is off. *)
Lemma sks_empty_wf ds : forall c k, In (XDConst c) ds ->
  KernameMap.find (name_key (xc_name c)) (KernameMap.empty csk) = Some k -> csk_wf c k.
Proof. intros c k _ h. discriminate h. Qed.
