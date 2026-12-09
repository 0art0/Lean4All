(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
  PCUICSigmaCalculus PCUICContextSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import GuardInst.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelTelescope ModelInductive.

(** * Smallness of a fibre (D118-1, option A)

    [tsmall] asks every assumption type of a constructor's telescope to be
    an element of the universe, so the whole carrier at given parameters is
    in the universe.  That fails for an argument [X : Type@{l}] of an
    inductive type at level [l], even when [X] is one of the indices at the
    conclusion (a forced argument): the fibre over given indices is then
    still small, because that component takes one value.

    [tsmallF Φ] is the criterion on the tuples that satisfy [Φ]: each
    assumption ranges, on those tuples, over a set of the universe.  It
    follows from [tsmall] ([tsmall_tsmallF]) and holds at a component that
    [Φ] determines, provided its value is in the universe
    ([tsmallF_forced], [tsmallF_forced_prefix] for a prefix).  Under it
    the tuples satisfying [Φ] form a set of the universe
    ([tfib_in_univ]), and so does the denotation of an
    inductive type at given parameters and indices, with [Φ] the equation
    of the constructor's indices ([ind_sem_fibre_in_univ]), in particular
    when the first arguments of every constructor are determined by the
    indices and the others are small ([ind_sem_forced_in_univ]).

    This file is not used by the model yet: [bo_small], [rm_small] and
    [ind_sem_sorted] still go through [tsmall]. *)

Module ModelFibreSmall (Import Z : IZFU).
Include ModelInductive.ModelInductive Z.
Import L.

Set Default Goal Selector "!".

Section Fibre.
Context (g : genv) (v : valuation) (n : nat).

Lemma sub_in_univ_n X Y : X ⊂ Y -> Y ∈ 𝕍 n -> X ∈ 𝕍 n.
Proof.
  intros h hY. apply (ZFuniv_trans _ _ (𝒫 Y)); [apply ZFinpower; exact h|].
  exact (ZFuniv_power _ _ hY).
Qed.

Fixpoint tsmallF (T : list context_decl) (γ : nat -> ZFSet) (Φ : list ZFSet -> SProp) : SProp :=
  match T with
  | [] => TrueS
  | d :: T =>
    match d.(decl_body) with
    | Some b => tsmallF T (scons (interp g v γ b) γ) Φ
    | None =>
      exS ZFSet (fun D => D ∈ 𝕍 n ∧
        (∀ a ∈ interp g v γ d.(decl_type),
           exS (list ZFSet) (fun bs => tsat g v T (scons a γ) bs ∧ Φ (a :: bs)) -> a ∈ D) ∧
        (∀ a ∈ interp g v γ d.(decl_type), a ∈ D -> tsmallF T (scons a γ) (fun bs => Φ (a :: bs))))
    end
  end.

(** The tuples of a telescope that satisfy [Φ]. *)
Definition tfib (T : list context_decl) (γ : nat -> ZFSet) (Φ : list ZFSet -> SProp) : ZFSet :=
  { x ϵ tset g v T γ ∣
    exS (list ZFSet) (fun bs => x ≡ enc bs ∧ #|bs| ≡ context_assumptions T ∧ tsat g v T γ bs ∧ Φ bs) }.

Lemma tsmall_tsmallF T γ Φ : tsmall g v n T γ -> tsmallF T γ Φ.
Proof.
  induction T as [|d T IH] in γ, Φ |- *; cbn; [easy|].
  destruct decl_body; [apply IH|]. intros [hA hT].
  exists (interp g v γ (decl_type d)). split; [exact hA|]. split.
  - intros a ha _. exact ha.
  - intros a ha _. exact (IH _ _ (hT a ha)).
Qed.

(** A component that [Φ] determines: its value [r] is in the universe, its
    type need not be. *)
Lemma tsmallF_forced d T γ Φ r :
  d.(decl_body) = None -> r ∈ 𝕍 n ->
  (∀ a ∈ interp g v γ d.(decl_type), forall bs, tsat g v T (scons a γ) bs -> Φ (a :: bs) -> a ≡ r) ->
  (r ∈ interp g v γ d.(decl_type) -> tsmallF T (scons r γ) (fun bs => Φ (r :: bs))) ->
  tsmallF (d :: T) γ Φ.
Proof.
  intros hb hr hdet hT. cbn. rw hb.
  exists (setSingl r). split; [exact (setSingl_sorting hr)|]. split.
  - intros a ha [bs [hs hΦ]]. apply inSetSingl. exact (hdet a ha bs hs hΦ).
  - intros a ha haD. apply inSetSingl in haD.
    refine (transpS (fun a => tsmallF T (scons a γ) (fun bs => Φ (a :: bs))) (sym haD) _).
    apply hT. exact (transpS (fun a => a ∈ interp g v γ (decl_type d)) haD ha).
Qed.

(** A prefix of assumptions that [Φ] determines: the case of the captures
    of a copy, which are the first arguments of each of its constructors
    and the first indices at their conclusions.  The values [rs] are in the
    universe; nothing is asked of the types of the prefix. *)
Lemma tsmallF_forced_prefix ds T γ Φ rs :
  #|ds| = #|rs| ->
  (forall d, In d ds -> d.(decl_body) = None) ->
  (forall r, In r rs -> r ∈ 𝕍 n) ->
  (forall bs, tsat g v (ds ++ T) γ bs -> Φ bs -> exS (list ZFSet) (fun bs' => bs ≡ rs ++ bs')) ->
  (tsat g v ds γ rs ->
   tsmallF T (fold_left (fun γ r => scons r γ) rs γ) (fun bs => Φ (rs ++ bs))) ->
  tsmallF (ds ++ T) γ Φ.
Proof.
  induction ds as [|d ds IH] in γ, Φ, rs |- *; destruct rs as [|r rs]; cbn; try discriminate.
  - intros _ _ _ _ h. apply h. constructor.
  - intros [= hl] hb hr hdet hT.
    have hbd := hb d (or_introl eq_refl).
    apply (tsmallF_forced d (ds ++ T) γ Φ r hbd (hr r (or_introl eq_refl))).
    + intros a ha bs hs hΦ.
      assert (hs' : tsat g v (d :: ds ++ T) γ (a :: bs)) by (cbn; rw hbd; split; [exact ha|exact hs]).
      destruct (hdet (a :: bs) hs' hΦ) as [bs' e]. exact (fequal (hd ∅) e).
    + intros hrt. apply (IH (scons r γ) (fun bs => Φ (r :: bs)) rs hl).
      * intros d' hd'. exact (hb d' (or_intror hd')).
      * intros r' hr'. exact (hr r' (or_intror hr')).
      * intros bs hs hΦ.
        assert (hs' : tsat g v (d :: ds ++ T) γ (r :: bs)) by (cbn; rw hbd; split; [exact hrt|exact hs]).
        destruct (hdet (r :: bs) hs' hΦ) as [bs' e]. exists bs'. exact (fequal (@tl _) e).
      * intros hs. apply hT. rw hbd. split; [exact hrt|exact hs].
Qed.

Lemma tfib_in_univ T γ Φ : tsmallF T γ Φ -> tfib T γ Φ ∈ 𝕍 n.
Proof.
  induction T as [|d T IH] in γ, Φ |- *; rw /tfib; cbn.
  - intros _. apply setComp_sorting. apply setSingl_sorting, empty_in_univ.
  - destruct decl_body; [apply IH|]. intros [D [hD [hin hrec]]].
    set (A := interp g v γ (decl_type d)) in *.
    set (DA := ZFcomp D (fun a => a ∈ A)).
    set (G := ⋃ (repl DA
                   (fun a => repl (tfib T (scons a γ) (fun bs => Φ (a :: bs))) (fun e => ⟨ a ; e ⟩)))).
    assert (hrepl : ∀ a ∈ DA,
               repl (tfib T (scons a γ) (fun bs => Φ (a :: bs))) (fun e => ⟨ a ; e ⟩) ∈ 𝕍 n).
    { intros a ha. apply ZFincomp in ha. destruct ha as [haD haA].
      have hf := IH _ _ (hrec a haA haD).
      apply repl_in_univ; [exact hf|].
      intros e he. apply setMkPair_sorting.
      - exact (ZFuniv_trans _ _ _ haD hD).
      - exact (ZFuniv_trans _ _ _ he hf). }
    apply (sub_in_univ_n _ G).
    + intros x hx. apply ZFincomp in hx. destruct hx as [_ [bs [ex [hl [hs hΦ]]]]].
      destruct bs as [|a bs]; [destruct (eqS_S_0 _ (sym hl))|].
      cbn in hs. destruct hs as [ha hs].
      apply ZFinunion. exists (repl (tfib T (scons a γ) (fun bs => Φ (a :: bs))) (fun e => ⟨ a ; e ⟩)). split.
      * apply in_repl. exists a. split; [|reflexivity].
        apply ZFincomp. split; [|exact ha]. apply (hin a ha). exists bs. split; [exact hs|exact hΦ].
      * apply in_repl. exists (enc bs). split; [|exact ex].
        cbn in hl. have hl' := fequal Nat.pred hl. cbn in hl'.
        apply ZFincomp. split.
        -- apply in_tset. exists bs. split; [reflexivity|]. split; [exact hl'|exact hs].
        -- exists bs. split; [reflexivity|]. split; [exact hl'|]. split; [exact hs|exact hΦ].
    + apply union_in_univ.
      * apply repl_in_univ; [exact (setComp_sorting n hD)|exact hrepl].
      * intros y hy. apply in_repl in hy. destruct hy as [a [ha ey]].
        exact (transpS (fun Y => Y ∈ 𝕍 n) (sym ey) (hrepl a ha)).
Qed.

End Fibre.

(** The denotation of an inductive type that is not a proposition, at given
    parameters and indices, is in the universe [𝕍 n] as soon as each of its
    constructors' telescopes is small on the tuples whose indices are the
    given ones. *)
Lemma ind_sem_fibre_in_univ (g : genv) mdecl idecl u v pv iv n :
  #|pv| = mdecl.(ind_npars) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  (forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl ->
     tsmallF g (subst_instance_valuation u v) n (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv)
       (fun bs => cindices g (subst_instance_valuation u v) mdecl cdecl pv bs ≡ iv)) ->
  ind_sem g mdecl idecl u v (pv ++ iv) ∈ 𝕍 n.
Proof.
  intros hn hprop hF. unfold ind_sem.
  rw -hn firstn_app_left // skipn_all_app_eq //.
  set (v' := subst_instance_valuation u v) in *.
  apply (sub_in_univ_n n _ (union_list (mapi (fun k cdecl =>
           repl (tfib g v' (ctel cdecl) (penv g v' mdecl pv) (fun bs => cindices g v' mdecl cdecl pv bs ≡ iv))
                (fun e => ⟨ tag k ; e ⟩)) idecl.(ind_ctors)))).
  - intros x hx. apply ZFincomp in hx. destruct hx as [_ [k [bs [ex hf]]]].
    unfold ctor_fits in hf. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hf].
    destruct hf as [hl [hs hi]]. unfold ctor_val in ex. rw hprop in ex.
    assert (hl' : #|bs| ≡ context_assumptions (ctel cdecl)) by (rw /ctel context_assumptions_rev; exact hl).
    apply (in_union_list_mapi_rec _ _ k cdecl x 0 hk). cbn.
    apply in_repl. exists (enc bs). split; [|exact ex].
    apply ZFincomp. split.
    + apply in_tset. exists bs. split; [reflexivity|]. split; [exact hl'|exact hs].
    + exists bs. split; [reflexivity|]. split; [exact hl'|]. split; [exact hs|exact hi].
  - apply union_list_in_univ. apply all_in_mapi_rec. intros k cdecl hk. cbn.
    have hf := tfib_in_univ g v' n _ _ _ (hF k cdecl hk).
    apply repl_in_univ; [exact hf|].
    intros e he. apply setMkPair_sorting; [apply tag_in_univ|exact (ZFuniv_trans _ _ _ he hf)].
Qed.

(** The case of a copy.  Each constructor starts with the captures, as
    assumptions; the equation of the indices determines them, with values
    [rs] in the universe; the remaining arguments, those of the container's
    constructor, are small in the old sense.  Then the denotation at these
    indices is in the universe, whatever the types of the captures. *)
Lemma ind_sem_forced_in_univ (g : genv) mdecl idecl u v pv iv n rs :
  #|pv| = mdecl.(ind_npars) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  (forall r, In r rs -> r ∈ 𝕍 n) ->
  (forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl ->
     #|rs| <= #|ctel cdecl| /\ forall d, In d (firstn #|rs| (ctel cdecl)) -> d.(decl_body) = None) ->
  (forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl ->
     forall bs, tsat g (subst_instance_valuation u v) (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv) bs ->
     cindices g (subst_instance_valuation u v) mdecl cdecl pv bs ≡ iv ->
     exS (list ZFSet) (fun bs' => bs ≡ rs ++ bs')) ->
  (forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl ->
     tsat g (subst_instance_valuation u v) (firstn #|rs| (ctel cdecl)) (penv g (subst_instance_valuation u v) mdecl pv) rs ->
     tsmall g (subst_instance_valuation u v) n (skipn #|rs| (ctel cdecl))
       (fold_left (fun γ r => scons r γ) rs (penv g (subst_instance_valuation u v) mdecl pv))) ->
  ind_sem g mdecl idecl u v (pv ++ iv) ∈ 𝕍 n.
Proof.
  intros hn hprop hr hpre hdet hrest.
  apply (ind_sem_fibre_in_univ g mdecl idecl u v pv iv n hn hprop). intros k cdecl hk.
  destruct (hpre k cdecl hk) as [hle hb].
  have hd := hdet k cdecl hk. have hT := hrest k cdecl hk.
  assert (e : ctel cdecl = firstn #|rs| (ctel cdecl) ++ skipn #|rs| (ctel cdecl))
    by (symmetry; apply firstn_skipn).
  assert (hlen : #|firstn #|rs| (ctel cdecl)| = #|rs|) by (rw length_firstn; lia).
  set (ds := firstn #|rs| (ctel cdecl)) in *. set (T := skipn #|rs| (ctel cdecl)) in *.
  rw e in hd. rw e.
  apply (tsmallF_forced_prefix g _ n _ _ _ _ rs).
  - exact hlen.
  - exact hb.
  - exact hr.
  - exact hd.
  - intros hs. apply tsmall_tsmallF. exact (hT hs).
Qed.

End ModelFibreSmall.
