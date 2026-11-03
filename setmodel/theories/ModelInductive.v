(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
  PCUICSigmaCalculus PCUICContextSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelTelescope NestedUnaryObservations.

(** * Inductive types in the model

    An inductive type whose constructors do not mention it denotes, at given
    parameters and indices, the set of its constructors' values: a value in
    [Type] is [⟨ tag k ; enc bs ⟩], [k] the constructor and [bs] the values of
    its arguments, provided [bs] satisfies the constructor's telescope and
    the indices it determines are the given ones.  A proposition denotes the
    subset of [oneS = {∅}] that holds when such a constructor exists, and its
    constructors all denote [∅].  The declaration's terms are closed above the
    parameters, so they are interpreted in the empty environment. *)

Module ModelInductive (Import Z : IZFU).
Include ModelTelescope.ModelTelescope Z.
Import L.

Set Default Goal Selector "!".

Definition junk : nat -> ZFSet := fun _ => ∅.

Section Ind.
Context (g : genv).

(** ** The set of the assumption values a telescope admits *)

Fixpoint tset (v : valuation) (T : list context_decl) (γ : nat -> ZFSet) : ZFSet :=
  match T with
  | [] => setSingl ∅
  | d :: T =>
    match d.(decl_body) with
    | Some b => tset v T (scons (interp g v γ b) γ)
    | None =>
      ⋃ (repl (interp g v γ d.(decl_type))
           (fun a => repl (tset v T (scons a γ)) (fun e => ⟨ a ; e ⟩)))
    end
  end.

Lemma eqS_S_0 n : S n ≡ 0 -> FalseS.
Proof. intros e. exact (transpS (fun m => match m with 0 => FalseS | S _ => TrueS end) e ttS). Qed.

Lemma in_tset v T γ x :
  x ∈ tset v T γ ↔
  exS (list ZFSet) (fun bs => x ≡ enc bs ∧ #|bs| ≡ context_assumptions T ∧ tsat g v T γ bs).
Proof.
  induction T as [|d T IH] in γ, x |- *; cbn.
  - split.
    + intros h. apply inSetSingl in h. exists []. split; [exact h|split; [reflexivity|exact ttS]].
    + intros [bs [e [hl _]]]. apply inSetSingl. destruct bs; [exact e|].
      destruct (eqS_S_0 _ hl).
  - destruct decl_body as [b|]; [apply IH|]. split.
    + intros h. apply ZFinunion in h. destruct h as [y [hy hx]].
      apply in_repl in hy. destruct hy as [a [ha ey]].
      pose proof (transpS (fun Y => x ∈ Y) ey hx) as hx'.
      apply in_repl in hx'. destruct hx' as [e [he ex]].
      apply IH in he. destruct he as [bs [ee [hl hs]]].
      exists (a :: bs). split; [exact (trans ex (fequal (setMkPair a) ee))|].
      split; [exact (fequal S hl)|]. cbn. split; [exact ha|exact hs].
    + intros [[|a bs] [ex [hl hs]]]; [destruct (eqS_S_0 _ (sym hl))|].
      cbn in hs. destruct hs as [ha hs].
      apply ZFinunion. exists (repl (tset v T (scons a γ)) (fun e => ⟨ a ; e ⟩)). split.
      * apply in_repl. exists a. split; [exact ha|reflexivity].
      * apply in_repl. exists (enc bs). split; [|exact ex].
        apply IH. exists bs. split; [reflexivity|]. split; [|exact hs].
        cbn in hl. exact (fequal Nat.pred hl).
Qed.

(** ** Smallness of a telescope

    Every assumption's type is in the universe [𝕍 n], at every environment
    the telescope's earlier values reach. *)

Fixpoint tsmall (v : valuation) (n : nat) (T : list context_decl) (γ : nat -> ZFSet) : SProp :=
  match T with
  | [] => TrueS
  | d :: T =>
    match d.(decl_body) with
    | Some b => tsmall v n T (scons (interp g v γ b) γ)
    | None =>
      interp g v γ d.(decl_type) ∈ 𝕍 n ∧
      (∀ a ∈ interp g v γ d.(decl_type), tsmall v n T (scons a γ))
    end
  end.

Lemma tset_in_univ v n T γ : tsmall v n T γ -> tset v T γ ∈ 𝕍 n.
Proof.
  induction T as [|d T IH] in γ |- *; cbn.
  - intros _. apply setSingl_sorting, empty_in_univ.
  - destruct decl_body; [apply IH|]. intros [hA hT].
    assert (hrepl : ∀ a ∈ interp g v γ (decl_type d),
               repl (tset v T (scons a γ)) (fun e => ⟨ a ; e ⟩) ∈ 𝕍 n).
    { intros a ha. apply repl_in_univ; [exact (IH _ (hT a ha))|].
      intros e he. apply setMkPair_sorting.
      - exact (ZFuniv_trans _ _ _ ha hA).
      - exact (ZFuniv_trans _ _ _ he (IH _ (hT a ha))). }
    apply union_in_univ.
    + apply repl_in_univ; [exact hA|exact hrepl].
    + intros y hy. apply in_repl in hy. destruct hy as [a [ha ey]].
      exact (transpS (fun Y => Y ∈ 𝕍 n) (sym ey) (hrepl a ha)).
Qed.

(** ** Finite unions *)

Lemma in_union_list_mapi_rec {A} (f : nat -> A -> ZFSet) l k a x n :
  nth_error l k = Some a -> x ∈ f (n + k) a -> x ∈ union_list (mapi_rec f l n).
Proof.
  induction l as [|b l IH] in k, n |- *; intros hk hx; [destruct k; discriminate|].
  cbn. apply inSetUnion. destruct k as [|k]; cbn in hk.
  - injection hk as ->. left. now rw Nat.add_0_r in hx.
  - right. apply (IH k (S n) hk). now rw Nat.add_succ_r in hx.
Qed.

Lemma union_list_in_univ n l : all_in (fun x => x ∈ 𝕍 n) l -> union_list l ∈ 𝕍 n.
Proof.
  induction l as [|a l IH]; cbn; intros h; [apply empty_in_univ|].
  apply setUnion_typing; [exact (fstS h)|exact (IH (sndS h))].
Qed.

Lemma all_in_mapi_rec {A} (P : ZFSet -> SProp) (f : nat -> A -> ZFSet) l n :
  (forall k a, nth_error l k = Some a -> P (f (n + k) a)) -> all_in P (mapi_rec f l n).
Proof.
  induction l as [|b l IH] in n |- *; intros h; cbn; [exact ttS|].
  split.
  - specialize (h 0 b eq_refl). now rw Nat.add_0_r in h.
  - apply IH. intros k a hk. specialize (h (S k) a hk). now rw Nat.add_succ_r in h.
Qed.

(** ** The constructions *)

Definition ptel (mdecl : mutual_inductive_body) : list context_decl := List.rev mdecl.(ind_params).
Definition ctel (cdecl : constructor_body) : list context_decl := List.rev cdecl.(cstr_args).

Definition penv v mdecl (pv : list ZFSet) : nat -> ZFSet := tenv g v (ptel mdecl) junk pv.

Definition cindices v mdecl cdecl pv bs : list ZFSet :=
  map (interp g v (tenv g v (ctel cdecl) (penv v mdecl pv) bs)) cdecl.(cstr_indices).

Definition ctor_val (idecl : one_inductive_body) (k : nat) (bs : list ZFSet) : ZFSet :=
  if Sort.is_propositional idecl.(ind_sort) then ∅ else ⟨ tag k ; enc bs ⟩.

Definition ctor_fits v mdecl idecl pv iv (k : nat) (bs : list ZFSet) : SProp :=
  match nth_error idecl.(ind_ctors) k with
  | Some cdecl =>
    #|bs| ≡ context_assumptions cdecl.(cstr_args) ∧
    tsat g v (ctel cdecl) (penv v mdecl pv) bs ∧
    cindices v mdecl cdecl pv bs ≡ iv
  | None => FalseS
  end.

Definition is_ctor_val v mdecl idecl pv iv (x : ZFSet) : SProp :=
  exS nat (fun k => exS (list ZFSet) (fun bs =>
    x ≡ ctor_val idecl k bs ∧ ctor_fits v mdecl idecl pv iv k bs)).

Definition ind_carrier v mdecl idecl pv : ZFSet :=
  if Sort.is_propositional idecl.(ind_sort) then oneS
  else union_list (mapi (fun k cdecl =>
         repl (tset v (ctel cdecl) (penv v mdecl pv)) (fun e => ⟨ tag k ; e ⟩)) idecl.(ind_ctors)).

Definition ind_sem mdecl idecl (u : Instance.t) (v : valuation) (args : list ZFSet) : ZFSet :=
  let v' := subst_instance_valuation u v in
  let pv := firstn mdecl.(ind_npars) args in
  { x ϵ ind_carrier v' mdecl idecl pv ∣ is_ctor_val v' mdecl idecl pv (skipn mdecl.(ind_npars) args) x }.

Definition ctor_sem mdecl idecl (k : nat) (u : Instance.t) (v : valuation) (args : list ZFSet) : ZFSet :=
  ctor_val idecl k (skipn mdecl.(ind_npars) args).

Definition branch_bs (idecl : one_inductive_body) (m : nat) (cv : ZFSet) : list ZFSet :=
  if Sort.is_propositional idecl.(ind_sort) then repeat ∅ m else dec m (psnd cv).

Definition branch_sem mdecl idecl (k : nat) (u : Instance.t) (v : valuation)
    (pv : list ZFSet) (cv : ZFSet) : list ZFSet :=
  match nth_error idecl.(ind_ctors) k with
  | Some cdecl =>
    let v' := subst_instance_valuation u v in
    map (tenv g v' (ctel cdecl) (penv v' mdecl pv)
           (branch_bs idecl (context_assumptions cdecl.(cstr_args)) cv))
      (seq 0 #|cdecl.(cstr_args)|)
  | None => []
  end.

(** ** Introduction and elimination *)

Lemma ind_sem_intro mdecl idecl k u v pv iv bs :
  #|pv| = mdecl.(ind_npars) ->
  ctor_fits (subst_instance_valuation u v) mdecl idecl pv iv k bs ->
  ctor_sem mdecl idecl k u v (pv ++ bs) ∈ ind_sem mdecl idecl u v (pv ++ iv).
Proof.
  intros hpv hfit. unfold ctor_sem, ind_sem.
  rw !firstn_app_left // !skipn_all_app_eq //.
  apply ZFincomp. split.
  - unfold ind_carrier, ctor_val.
    destruct (Sort.is_propositional (ind_sort idecl)); [exact empty_in_oneS|].
    unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk;
      [|destruct hfit].
    destruct hfit as [hl [hs _]].
    apply (in_union_list_mapi_rec _ _ k cdecl _ 0 hk). cbn.
    apply in_repl. exists (enc bs). split; [|reflexivity].
    apply in_tset. exists bs. split; [reflexivity|]. split; [|exact hs].
    refine (trans hl _). unfold ctel. now rw context_assumptions_rev.
  - exists k. exists bs. split; [reflexivity|exact hfit].
Qed.

Lemma ind_sem_elim mdecl idecl u v pv iv x :
  #|pv| = mdecl.(ind_npars) ->
  x ∈ ind_sem mdecl idecl u v (pv ++ iv) ->
  is_ctor_val (subst_instance_valuation u v) mdecl idecl pv iv x.
Proof.
  intros hpv hx. unfold ind_sem in hx.
  rw !firstn_app_left // !skipn_all_app_eq // in hx.
  apply ZFincomp in hx. exact (sndS hx).
Qed.

Lemma dec_ctor_val idecl k bs :
  Sort.is_propositional idecl.(ind_sort) = false ->
  branch_bs idecl #|bs| (ctor_val idecl k bs) ≡ bs.
Proof.
  intros hrel. unfold branch_bs, ctor_val. rw hrel.
  refine (trans (fequal (dec #|bs|) (psnd_pair _ _)) _). apply dec_enc.
Qed.

(** An empty constructor list denotes the empty family, independently of
    parameters, indices and the interpretation of its surrounding context. *)
Lemma ind_sem_empty mdecl idecl u v args :
 idecl.(ind_ctors) = [] -> ind_sem mdecl idecl u v args ≡ ∅.
Proof.
 intro empty. apply ZFext.
 - intros x member. unfold ind_sem in member. apply ZFincomp in member.
   destruct member as [_ [k [bs [_ fits]]]]. unfold ctor_fits in fits.
   rewrite empty in fits. destruct k; contradiction.
 - intros x member. destruct (ZFinempty _ member).
Qed.

(** A metadata-derived observation; no field projection or payload erasure is
    supplied by the caller. This equation alone does not establish independence
    from the recursive candidate. *)
(** Full constructor observations retain dependent telescopes and result-index
    guards. The source is not required to have a unary or unindexed shape. *)
Definition constructor_observation mdecl idecl u v args k : ZFSet :=
 let w := subst_instance_valuation u v in
 let pv := firstn mdecl.(ind_npars) args in
 let iv := skipn mdecl.(ind_npars) args in
 match nth_error idecl.(ind_ctors) k with
 | Some cd => ZFcomp (tset w (ctel cd) (penv w mdecl pv))
     (fun encoded => exS (list ZFSet) (fun bs => encoded ≡ enc bs ∧
       ctor_fits w mdecl idecl pv iv k bs))
 | None => ∅
 end.
Lemma constructor_observation_values mdecl idecl u v args k encoded :
 encoded ∈ constructor_observation mdecl idecl u v args k ↔
 exS (list ZFSet) (fun bs => encoded ≡ enc bs ∧
   ctor_fits (subst_instance_valuation u v) mdecl idecl
     (firstn mdecl.(ind_npars) args) (skipn mdecl.(ind_npars) args) k bs).
Proof.
 unfold constructor_observation.
 destruct (nth_error idecl.(ind_ctors) k) as [cd|] eqn:found.
 - split.
   + intro member. apply ZFincomp in member. exact (sndS member).
   + intros [bs [encoded_eq fits]]. apply ZFincomp. split.
     * apply in_tset. exists bs. split; [exact encoded_eq|].
       pose proof fits as checked. unfold ctor_fits in checked. rw found in checked.
       destruct checked as [count [typed indices]]. split; [|exact typed].
       refine (trans count _). unfold ctel. now rw context_assumptions_rev.
     * exists bs. split; assumption.
 - split.
   + intro impossible. destruct (ZFinempty _ impossible).
   + intros [bs [_ fits]]. unfold ctor_fits in fits. rw found in fits. destruct fits.
Qed.
Definition constructor_observation_index mdecl idecl u v args :=
 enc (mapi (fun k _ => constructor_observation mdecl idecl u v args k) idecl.(ind_ctors)).
Lemma constructor_observation_lookup mdecl idecl u v args k : k < #|idecl.(ind_ctors)| ->
 dnth k (constructor_observation_index mdecl idecl u v args) ≡
 constructor_observation mdecl idecl u v args k.
Proof.
 intro bounded. unfold constructor_observation_index.
 refine (trans (dnth_enc k _ _) _); [now rw mapi_length|].
 assert (found : nth_error (mapi (fun k _ => constructor_observation mdecl idecl u v args k)
   idecl.(ind_ctors)) k = Some (constructor_observation mdecl idecl u v args k)).
 { rw nth_error_mapi. destruct (nth_error idecl.(ind_ctors) k) eqn:entry; [reflexivity|].
   apply nth_error_None in entry. lia. }
 replace (nth k (mapi (fun k _ => constructor_observation mdecl idecl u v args k)
   idecl.(ind_ctors)) ∅) with (constructor_observation mdecl idecl u v args k).
 - reflexivity.
 - symmetry. eapply nth_error_nth; exact found.
Qed.
Definition constructor_observation_index_valid k n : SProp := if k <? n then TrueS else FalseS.
Lemma constructor_observations_source_values mdecl idecl u v args x :
 Sort.is_propositional idecl.(ind_sort) = false -> mdecl.(ind_npars) <= #|args| ->
 x ∈ ind_sem mdecl idecl u v args ↔
 exS nat (fun k => constructor_observation_index_valid k #|idecl.(ind_ctors)| ∧
   (∃ encoded ∈ constructor_observation mdecl idecl u v args k,
     x ≡ ⟨tag k;encoded⟩)).
Proof.
 intros informative enough. split.
 - intro member. unfold ind_sem in member. apply ZFincomp in member.
   destruct member as [_ [k [bs [value fits]]]].
   assert (bounded : k < #|idecl.(ind_ctors)|).
   { pose proof fits as checked. unfold ctor_fits in checked.
     destruct (nth_error idecl.(ind_ctors) k) eqn:entry; [|destruct checked].
     apply nth_error_Some. rw entry. discriminate. }
   exists k. split.
   + unfold constructor_observation_index_valid. destruct (Nat.ltb_spec k #|idecl.(ind_ctors)|); [exact ttS|lia].
   + exists (enc bs). split.
     * apply (sndS (constructor_observation_values mdecl idecl u v args k _)).
       exists bs. split; [reflexivity|exact fits].
     * unfold ctor_val in value. now rw informative in value.
 - intros [k [bounded [encoded [present value]]]].
   apply (fstS (constructor_observation_values mdecl idecl u v args k _)) in present.
   destruct present as [bs [encoded_eq fits]].
   assert (count : #|firstn mdecl.(ind_npars) args| = mdecl.(ind_npars)).
   { now apply firstn_length_le. }
   pose proof (ind_sem_intro mdecl idecl k u v
     (firstn mdecl.(ind_npars) args) (skipn mdecl.(ind_npars) args) bs count fits) as intro.
   rw firstn_skipn in intro. unfold ctor_sem in intro. rw skipn_all_app_eq // in intro.
   unfold ctor_val in intro. rw informative in intro.
   exact (transpS (fun x => x ∈ ind_sem mdecl idecl u v args)
     (sym (trans value (fequal (setMkPair (tag k)) encoded_eq))) intro).
Qed.

Definition unary_observation mdecl idecl (view : unary_observation_view idecl) u v pv :=
 interp g (subst_instance_valuation u v)
   (penv (subst_instance_valuation u v) mdecl pv) (uov_type _ view).
(** A primitive projection observation only depends on the selected
    parameter value; cached projection parameters do not affect interpretation. *)
Lemma unary_projection_observation mdecl idecl (view : unary_observation_view idecl)
 u v pv p pu parameters sort i :
 uov_type _ view = tProj p pu parameters sort (tRel i) ->
 Sort.is_propositional sort = false ->
 unary_observation mdecl idecl view u v pv ≡
 dnth p.(proj_arg) (psnd (penv (subst_instance_valuation u v) mdecl pv i)).
Proof.
 intros shape informative. unfold unary_observation. rw shape. cbn.
 now rw informative.
Qed.
Lemma unary_observation_values mdecl idecl (view : unary_observation_view idecl) u v pv x :
 #|pv| = mdecl.(ind_npars) ->
 x ∈ ind_sem mdecl idecl u v pv ↔
 (∃ a ∈ unary_observation mdecl idecl view u v pv, x ≡ ⟨tag 0;enc [a]⟩).
Proof.
 intro count. split.
 - intro member.
   assert (values : is_ctor_val (subst_instance_valuation u v) mdecl idecl pv [] x).
   { apply (ind_sem_elim mdecl idecl u v pv [] x count). now rw app_nil_r. }
   destruct values as [k [bs [value fits]]].
   unfold ctor_fits in fits. rw (uov_constructors _ view) in fits.
   destruct k as [|k]; cbn in fits; [|destruct k; destruct fits].
   unfold ctel in fits. rw (uov_arguments _ view) in fits. cbn in fits.
   unfold ctor_val in value. rw (uov_informative _ view) in value.
   destruct bs as [|a [|b rest]].
   + destruct (eqS_S_0 _ (sym (fstS fits))).
   + exists a. split; [exact (fstS (fstS (sndS fits)))|exact value].
   + pose proof (fequal Nat.pred (fstS fits)) as impossible.
     destruct (eqS_S_0 _ impossible).
 - intros [a [present value]].
   assert (fit : ctor_fits (subst_instance_valuation u v) mdecl idecl pv [] 0 [a]).
   { unfold ctor_fits. rw (uov_constructors _ view). cbn.
     unfold ctel, cindices. rw (uov_arguments _ view) (uov_indices _ view).
     cbn. split; [reflexivity|]. split; [split; [exact present|exact ttS]|reflexivity]. }
   pose proof (ind_sem_intro mdecl idecl 0 u v pv [] [a] count fit) as member.
   rw app_nil_r in member. unfold ctor_sem, ctor_val in member.
   rw skipn_all_app_eq // (uov_informative _ view) in member.
   exact (transpS (fun value => value ∈ ind_sem mdecl idecl u v pv) (sym value) member).
Qed.

Lemma unary_observation_constructor mdecl idecl (view : unary_observation_view idecl) u v pv a :
 #|pv| = mdecl.(ind_npars) ->
 ctor_sem mdecl idecl 0 u v (pv ++ [a]) ≡ ⟨tag 0;enc [a]⟩.
Proof.
 intro count. unfold ctor_sem, ctor_val.
 rw skipn_all_app_eq // (uov_informative _ view). reflexivity.
Qed.
Lemma unary_observation_branch mdecl idecl (view : unary_observation_view idecl) u v pv value :
 branch_sem mdecl idecl 0 u v pv value ≡ [dnth 0 (psnd value)].
Proof.
 unfold branch_sem. rw (uov_constructors _ view). cbn.
 unfold ctel, branch_bs. rw (uov_arguments _ view) (uov_informative _ view).
 reflexivity.
Qed.

(** The bound of an observed type is derived from source membership and
    metadata. Recursive payload fields may remain in [fsov_tail]. *)
Theorem first_sort_projection_bound mdecl idecl (view : first_sort_observation_view idecl) u v pv x :
 #|pv| = mdecl.(ind_npars) ->
 x ∈ ind_sem mdecl idecl u v pv ->
 dnth 0 (psnd x) ∈ interp_sort (subst_instance_valuation u v) (fsov_sort _ view).
Proof.
 intros count member.
 assert (values : is_ctor_val (subst_instance_valuation u v) mdecl idecl pv [] x).
 { apply (ind_sem_elim mdecl idecl u v pv [] x count). now rw app_nil_r. }
 destruct values as [k [bs [value fits]]].
 unfold ctor_fits in fits. rw (fsov_constructors _ view) in fits.
 destruct k as [|k]; cbn in fits; [|destruct k; destruct fits].
 destruct bs as [|a rest].
 - pose proof (fsov_nonempty _ view) as positive.
   destruct (context_assumptions (cstr_args (fsov_constructor _ view))) as [|n] eqn:arity;
     [lia|destruct (eqS_S_0 _ (sym (fstS fits)))].
 - destruct fits as [length [satisfied indices]].
   unfold ctel in satisfied. rw (fsov_arguments _ view) in satisfied.
   cbn in satisfied. unfold ctor_val in value. rw (fsov_informative _ view) in value.
   assert (observation : dnth 0 (psnd x) ≡ a).
   { refine (trans (fequal (fun x => dnth 0 (psnd x)) value) _).
     refine (trans (fequal (dnth 0) (psnd_pair _ _)) _).
     exact (dnth_enc 0 (a::rest) ltac:(cbn; lia)). }
   exact (transpS (fun a => a ∈ interp_sort (subst_instance_valuation u v) (fsov_sort _ view))
     (sym observation) (fstS satisfied)).
Qed.

End Ind.

(** What a declaration's well-formedness says of the scope of its terms. *)
Record ind_closed (P : kername -> bool) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) : Prop := {
  ic_npars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params);
  ic_params : tclosed P 0 (List.rev mdecl.(ind_params));
  ic_ctors : Forall (fun cdecl =>
    tclosed P #|mdecl.(ind_params)| (List.rev cdecl.(cstr_args)) /\
    forallb (wfm P (#|cdecl.(cstr_args)| + #|mdecl.(ind_params)|)) cdecl.(cstr_indices) /\
    #|cdecl.(cstr_indices)| = context_assumptions idecl.(ind_indices))
    idecl.(ind_ctors)
}.

(** ** Changing the interpretation of a declaration's terms

    The constructions above read the declaration's terms only through
    [interp].  Two pairs of a global interpretation and a valuation that
    interpret those terms alike therefore give the same sets: at two
    valuations that agree on the universes, or at two global interpretations
    that agree on the names the terms mention. *)

Fixpoint tagree g1 v1 g2 v2 (T : list context_decl) : SProp :=
  match T with
  | [] => TrueS
  | d :: T =>
    (forall γ, interp g1 v1 γ d.(decl_type) ≡ interp g2 v2 γ d.(decl_type)) ∧
    match d.(decl_body) with
    | Some b => (forall γ, interp g1 v1 γ b ≡ interp g2 v2 γ b) ∧ tagree g1 v1 g2 v2 T
    | None => tagree g1 v1 g2 v2 T
    end
  end.

Lemma tagree_sym g1 v1 g2 v2 T : tagree g1 v1 g2 v2 T -> tagree g2 v2 g1 v1 T.
Proof.
  induction T as [|d T IH]; cbn; [intros h; exact h|].
  destruct (decl_body d).
  - intros [h1 [h2 h3]]. split; [intros γ; exact (sym (h1 γ))|].
    split; [intros γ; exact (sym (h2 γ))|exact (IH h3)].
  - intros [h1 h2]. split; [intros γ; exact (sym (h1 γ))|exact (IH h2)].
Qed.

Lemma tenv_agree g1 v1 g2 v2 T γ γ' bs :
  tagree g1 v1 g2 v2 T -> (forall i, γ i ≡ γ' i) ->
  forall i, tenv g1 v1 T γ bs i ≡ tenv g2 v2 T γ' bs i.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; cbn; [intros _ e; exact e|].
  destruct (decl_body d) as [b|].
  - intros [_ [hb ha]] e. apply IH; [exact ha|]. apply scons_ext; [|exact e].
    exact (trans (hb γ) (interp_ext _ _ _ _ _ e)).
  - intros [_ ha] e. apply IH; [exact ha|]. apply scons_ext; [reflexivity|exact e].
Qed.

Lemma tsat_agree g1 v1 g2 v2 T γ γ' bs :
  tagree g1 v1 g2 v2 T -> (forall i, γ i ≡ γ' i) ->
  tsat g1 v1 T γ bs -> tsat g2 v2 T γ' bs.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; cbn; [intros _ _ h; exact h|].
  destruct (decl_body d) as [b|].
  - intros [_ [hb ha]] e. apply IH; [exact ha|]. apply scons_ext; [|exact e].
    exact (trans (hb γ) (interp_ext _ _ _ _ _ e)).
  - intros [hty ha] e [h1 h2]. split.
    + exact (transpS (fun X => _ ∈ X) (trans (hty γ) (interp_ext _ _ _ _ _ e)) h1).
    + exact (IH _ _ _ ha (scons_ext _ _ _ _ (eqS_refl _) e) h2).
Qed.

Lemma tset_agree g1 v1 g2 v2 T γ γ' :
  tagree g1 v1 g2 v2 T -> (forall i, γ i ≡ γ' i) -> tset g1 v1 T γ ≡ tset g2 v2 T γ'.
Proof.
  intros ha e. apply ZFext; intros x hx; apply in_tset in hx; apply in_tset;
    destruct hx as [bs [h1 [h2 h3]]]; exists bs; split; try exact h1; split; try exact h2.
  - exact (tsat_agree _ _ _ _ _ _ _ _ ha e h3).
  - exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ha) (fun i => sym (e i)) h3).
Qed.

Lemma tsmall_agree g1 v1 g2 v2 n T γ γ' :
  tagree g1 v1 g2 v2 T -> (forall i, γ i ≡ γ' i) ->
  tsmall g1 v1 n T γ -> tsmall g2 v2 n T γ'.
Proof.
  induction T as [|d T IH] in γ, γ' |- *; cbn; [intros _ _ h; exact h|].
  destruct (decl_body d) as [b|].
  - intros [_ [hb ha]] e. apply IH; [exact ha|]. apply scons_ext; [|exact e].
    exact (trans (hb γ) (interp_ext _ _ _ _ _ e)).
  - intros [hty ha] e [h1 h2].
    pose proof (trans (hty γ) (interp_ext g2 v2 (decl_type d) _ _ e)) as et.
    split.
    + exact (transpS (fun X => X ∈ 𝕍 n) et h1).
    + intros a ha'. apply (IH _ _ ha (scons_ext _ _ _ _ (eqS_refl a) e)).
      apply h2. exact (transpS (fun X => a ∈ X) (sym et) ha').
Qed.

Definition ind_agree g1 v1 g2 v2 mdecl idecl : SProp :=
  tagree g1 v1 g2 v2 (ptel mdecl) ∧
  (forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl ->
     tagree g1 v1 g2 v2 (ctel cdecl) ∧
     forall γ, map (interp g1 v1 γ) cdecl.(cstr_indices) ≡ map (interp g2 v2 γ) cdecl.(cstr_indices)).

Lemma ind_agree_sym g1 v1 g2 v2 mdecl idecl :
  ind_agree g1 v1 g2 v2 mdecl idecl -> ind_agree g2 v2 g1 v1 mdecl idecl.
Proof.
  intros [hp hc]. split; [exact (tagree_sym _ _ _ _ _ hp)|].
  intros k cdecl hk. destruct (hc k cdecl hk) as [ht hi].
  split; [exact (tagree_sym _ _ _ _ _ ht)|intros γ; exact (sym (hi γ))].
Qed.

Lemma penv_agree g1 v1 g2 v2 mdecl pv :
  tagree g1 v1 g2 v2 (ptel mdecl) -> forall i, penv g1 v1 mdecl pv i ≡ penv g2 v2 mdecl pv i.
Proof. intros h. exact (tenv_agree _ _ _ _ _ _ _ _ h (fun i => eqS_refl _)). Qed.

Lemma map_interp_env g v (E E' : nat -> ZFSet) l :
  (forall i, E i ≡ E' i) -> map (interp g v E) l ≡ map (interp g v E') l.
Proof.
  intros e. induction l as [|t l IH]; cbn; [reflexivity|].
  exact (fequal2 (fun x y => x :: y) (interp_ext _ _ _ _ _ e) IH).
Qed.

Lemma ctor_fits_agree g1 v1 g2 v2 mdecl idecl pv iv k bs :
  ind_agree g1 v1 g2 v2 mdecl idecl ->
  ctor_fits g1 v1 mdecl idecl pv iv k bs -> ctor_fits g2 v2 mdecl idecl pv iv k bs.
Proof.
  intros [hp hc]. unfold ctor_fits.
  destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|intros h; exact h].
  destruct (hc k cdecl hk) as [ht hi].
  intros [h1 [h2 h3]]. split; [exact h1|split].
  - exact (tsat_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp) h2).
  - refine (trans _ h3). unfold cindices. apply sym. refine (trans (hi _) _).
    apply map_interp_env.
    exact (tenv_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp)).
Qed.

Lemma is_ctor_val_agree g1 v1 g2 v2 mdecl idecl pv iv x :
  ind_agree g1 v1 g2 v2 mdecl idecl ->
  is_ctor_val g1 v1 mdecl idecl pv iv x -> is_ctor_val g2 v2 mdecl idecl pv iv x.
Proof.
  intros ha [k [bs [h1 h2]]]. exists k. exists bs.
  split; [exact h1|exact (ctor_fits_agree _ _ _ _ _ _ _ _ _ _ ha h2)].
Qed.

Lemma mapi_rec_eqS_nth {A} (f f' : nat -> A -> ZFSet) l n :
  (forall k a, nth_error l k = Some a -> f (n + k) a ≡ f' (n + k) a) ->
  mapi_rec f l n ≡ mapi_rec f' l n.
Proof.
  induction l as [|a l IH] in n |- *; intros h; cbn; [reflexivity|].
  refine (fequal2 (fun x y => x :: y) _ _).
  - specialize (h 0 a eq_refl). now rw Nat.add_0_r in h.
  - apply IH. intros k b hk. specialize (h (S k) b hk). now rw Nat.add_succ_r in h.
Qed.

(** Agreement of constructor interpretations also preserves the computed
    observation index, including dependent result-index guards. *)
Lemma constructor_observation_agree g1 g2 mdecl idecl u1 v1 u2 v2 args k :
 ind_agree g1 (subst_instance_valuation u1 v1) g2 (subst_instance_valuation u2 v2) mdecl idecl ->
 constructor_observation g1 mdecl idecl u1 v1 args k ≡
 constructor_observation g2 mdecl idecl u2 v2 args k.
Proof.
 intro agreement. apply ZFext; intros encoded member.
 - apply (fstS (constructor_observation_values _ _ _ _ _ _ _ _)) in member.
   apply (sndS (constructor_observation_values _ _ _ _ _ _ _ _)).
   destruct member as [bs [encoded_eq fits]]. exists bs. split; [exact encoded_eq|].
   exact (ctor_fits_agree _ _ _ _ _ _ _ _ _ _ agreement fits).
 - apply (fstS (constructor_observation_values _ _ _ _ _ _ _ _)) in member.
   apply (sndS (constructor_observation_values _ _ _ _ _ _ _ _)).
   destruct member as [bs [encoded_eq fits]]. exists bs. split; [exact encoded_eq|].
   exact (ctor_fits_agree _ _ _ _ _ _ _ _ _ _ (ind_agree_sym _ _ _ _ _ _ agreement) fits).
Qed.
Lemma constructor_observation_index_agree g1 g2 mdecl idecl u1 v1 u2 v2 args :
 ind_agree g1 (subst_instance_valuation u1 v1) g2 (subst_instance_valuation u2 v2) mdecl idecl ->
 constructor_observation_index g1 mdecl idecl u1 v1 args ≡
 constructor_observation_index g2 mdecl idecl u2 v2 args.
Proof.
 intro agreement. unfold constructor_observation_index. apply fequal.
 unfold mapi. apply mapi_rec_eqS_nth. intros k cd found.
 exact (constructor_observation_agree _ _ _ _ _ _ _ _ _ _ agreement).
Qed.

Lemma ind_carrier_agree g1 v1 g2 v2 mdecl idecl pv :
  ind_agree g1 v1 g2 v2 mdecl idecl ->
  ind_carrier g1 v1 mdecl idecl pv ≡ ind_carrier g2 v2 mdecl idecl pv.
Proof.
  intros [hp hc]. unfold ind_carrier. destruct Sort.is_propositional; [reflexivity|].
  apply fequal. unfold mapi. apply mapi_rec_eqS_nth. intros k cdecl hk.
  destruct (hc k cdecl hk) as [ht _].
  exact (fequal (fun X => repl X _) (tset_agree _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp))).
Qed.

Lemma ind_sem_agree g1 g2 mdecl idecl u1 v1 u2 v2 args :
  ind_agree g1 (subst_instance_valuation u1 v1) g2 (subst_instance_valuation u2 v2) mdecl idecl ->
  ind_sem g1 mdecl idecl u1 v1 args ≡ ind_sem g2 mdecl idecl u2 v2 args.
Proof.
  intros ha. unfold ind_sem.
  pose proof (ind_carrier_agree _ _ _ _ mdecl idecl (firstn mdecl.(ind_npars) args) ha) as hc.
  apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp; destruct hx as [h1 h2]; split.
  - exact (transpS (fun X => x ∈ X) hc h1).
  - exact (is_ctor_val_agree _ _ _ _ _ _ _ _ _ ha h2).
  - exact (transpS (fun X => x ∈ X) (sym hc) h1).
  - exact (is_ctor_val_agree _ _ _ _ _ _ _ _ _ (ind_agree_sym _ _ _ _ _ _ ha) h2).
Qed.

Lemma branch_sem_agree g1 g2 mdecl idecl k u1 v1 u2 v2 pv cv :
  ind_agree g1 (subst_instance_valuation u1 v1) g2 (subst_instance_valuation u2 v2) mdecl idecl ->
  branch_sem g1 mdecl idecl k u1 v1 pv cv ≡ branch_sem g2 mdecl idecl k u2 v2 pv cv.
Proof.
  intros [hp hc]. unfold branch_sem.
  destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|reflexivity].
  destruct (hc k cdecl hk) as [ht _].
  apply map_eqS. induction (seq 0 #|cstr_args cdecl|) as [|i l IH]; constructor; [|exact IH].
  constructor. exact (tenv_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp) i).
Qed.

(** *** Where agreement comes from *)

Lemma tagree_vagree g v1 v2 T : genv_ok g -> vagree v1 v2 -> tagree g v1 g v2 T.
Proof.
  intros hg hv. induction T as [|d T IH]; cbn; [exact ttS|].
  split; [intros γ; exact (interp_agree _ _ _ _ _ hg hv)|].
  destruct (decl_body d); [|exact IH].
  split; [intros γ; exact (interp_agree _ _ _ _ _ hg hv)|exact IH].
Qed.

Lemma map_interp_vagree g v1 v2 γ l :
  genv_ok g -> vagree v1 v2 -> map (interp g v1 γ) l ≡ map (interp g v2 γ) l.
Proof.
  intros hg hv. induction l as [|t l IH]; cbn; [reflexivity|].
  exact (fequal2 (fun x y => x :: y) (interp_agree _ _ _ _ _ hg hv) IH).
Qed.

Lemma ind_agree_vagree g v1 v2 mdecl idecl :
  genv_ok g -> vagree v1 v2 -> ind_agree g v1 g v2 mdecl idecl.
Proof.
  intros hg hv. split; [exact (tagree_vagree _ _ _ _ hg hv)|].
  intros k cdecl _. split; [exact (tagree_vagree _ _ _ _ hg hv)|].
  intros γ. exact (map_interp_vagree _ _ _ _ _ hg hv).
Qed.

Lemma tagree_tclosed P g1 g2 v k T :
  genv_agree P g1 g2 -> tclosed P k T -> tagree g1 v g2 v T.
Proof.
  intros hg. induction T as [|d T IH] in k |- *; cbn; [intros _; exact ttS|].
  destruct (decl_body d) as [b|]; cbn; intros h; apply andb_prop in h; destruct h as [h h3];
    apply andb_prop in h; destruct h as [h1 h2].
  - split; [intros γ; exact (interp_genv _ _ _ _ _ γ P h1 hg)|].
    split; [intros γ; exact (interp_genv _ _ _ _ _ γ P h2 hg)|exact (IH _ h3)].
  - split; [intros γ; exact (interp_genv _ _ _ _ _ γ P h1 hg)|exact (IH _ h3)].
Qed.

Lemma map_interp_genv P g1 g2 v k γ l :
  genv_agree P g1 g2 -> forallb (wfm P k) l -> map (interp g1 v γ) l ≡ map (interp g2 v γ) l.
Proof.
  intros hg. induction l as [|t l IH]; cbn; [reflexivity|].
  intros h. apply andb_prop in h. destruct h as [h1 h2].
  exact (fequal2 (fun x y => x :: y) (interp_genv _ _ _ _ _ γ P h1 hg) (IH h2)).
Qed.

Lemma ind_agree_closed P g1 g2 v mdecl idecl :
  genv_agree P g1 g2 -> ind_closed P mdecl idecl -> ind_agree g1 v g2 v mdecl idecl.
Proof.
  intros hg hcl. split; [exact (tagree_tclosed _ _ _ _ _ _ hg (ic_params _ _ _ hcl))|].
  intros k cdecl hk.
  destruct (proj1 (Forall_forall _ _) (ic_ctors _ _ _ hcl) cdecl (nth_error_In _ _ hk))
    as [ha [hi _]].
  split; [exact (tagree_tclosed _ _ _ _ _ _ hg ha)|].
  intros γ. exact (map_interp_genv _ _ _ _ _ γ _ hg hi).
Qed.

(** Canonical source elimination for a metadata-derived unary observation. *)
Definition unary_observation_case g md body (view : unary_observation_view body)
 u v params (branch : ZFSet -> ZFSet) value :=
 case_sel value [branch (nth 0 (branch_sem g md body 0 u v params value) ∅)].
Lemma unary_observation_case_correct g md body (view : unary_observation_view body)
 u v params branch value : #|params| = md.(ind_npars) ->
 value ∈ ind_sem g md body u v params ->
 unary_observation_case g md body view u v params branch value ≡ branch (dnth 0 (psnd value)).
Proof.
 intros count member. apply (fstS (unary_observation_values g md body view u v params value count)) in member.
 destruct member as [a [present value_eq]]. unfold unary_observation_case.
 refine (trans (fequal (fun args => case_sel value [branch (nth 0 args ∅)])
   (unary_observation_branch g md body view u v params value)) _).
 refine (transpS (fun value => case_sel value [branch (dnth 0 (psnd value))] ≡
   branch (dnth 0 (psnd value))) (sym value_eq) _).
 exact (case_sel_ctor 0 (enc [a]) [branch (dnth 0 (psnd ⟨tag 0;enc [a]⟩))] ltac:(cbn; lia)).
Qed.

Lemma unary_observation_elimination g md body (view : unary_observation_view body)
 u v params (B : ZFSet -> ZFSet) branch : #|params| = md.(ind_npars) ->
 (forall a, a ∈ unary_observation g md body view u v params -> branch a ∈ B ⟨tag 0;enc [a]⟩) ->
 forall value, value ∈ ind_sem g md body u v params ->
 unary_observation_case g md body view u v params branch value ∈ B value.
Proof.
 intros count step value member.
 pose proof (unary_observation_case_correct g md body view u v params branch value count member) as observed.
 apply (fstS (unary_observation_values g md body view u v params value count)) in member.
 destruct member as [a [present same]].
 refine (transpS (fun result => result ∈ B value) (sym observed) _).
 refine (transpS (fun value => branch (dnth 0 (psnd value)) ∈ B value) (sym same) _).
 assert (observation : dnth 0 (psnd ⟨tag 0;enc [a]⟩) ≡ a).
 { refine (trans (fequal (dnth 0) (psnd_pair _ _)) _).
   exact (dnth_enc 0 [a] ltac:(cbn; lia)). }
 exact (transpS (fun result => branch result ∈ B ⟨tag 0;enc [a]⟩)
   (sym observation) (step a present)).
Qed.

Theorem unary_observation_factorization
 g md body (view : unary_observation_view body) u v pv
 g' md' body' (view' : unary_observation_view body') u' v' pv' :
 #|pv| = md.(ind_npars) -> #|pv'| = md'.(ind_npars) ->
 unary_observation g md body view u v pv ≡
 unary_observation g' md' body' view' u' v' pv' ->
 ind_sem g md body u v pv ≡ ind_sem g' md' body' u' v' pv'.
Proof.
 intros count count' same. apply ZFext; intros x member.
 - apply (fstS (unary_observation_values _ _ _ view _ _ _ _ count)) in member.
   apply (sndS (unary_observation_values _ _ _ view' _ _ _ _ count')).
   destruct member as [a [present value]]. exists a. split; [|exact value].
   exact (transpS (fun code => a ∈ code) same present).
 - apply (fstS (unary_observation_values _ _ _ view' _ _ _ _ count')) in member.
   apply (sndS (unary_observation_values _ _ _ view _ _ _ _ count)).
   destruct member as [a [present value]]. exists a. split; [|exact value].
   exact (transpS (fun code => a ∈ code) (sym same) present).
Qed.

(** Two unary source families with projection fields factor through the
    observed component, independently of all other parameter values. *)
Theorem unary_projection_factorization
 g md body (view : unary_observation_view body) u v pv
 g' md' body' (view' : unary_observation_view body') u' v' pv'
 p pu parameters sort i pu' parameters' sort' i' :
 uov_type _ view = tProj p pu parameters sort (tRel i) ->
 uov_type _ view' = tProj p pu' parameters' sort' (tRel i') ->
 Sort.is_propositional sort = false -> Sort.is_propositional sort' = false ->
 #|pv| = md.(ind_npars) -> #|pv'| = md'.(ind_npars) ->
 dnth p.(proj_arg) (psnd (penv g (subst_instance_valuation u v) md pv i)) ≡
 dnth p.(proj_arg) (psnd (penv g' (subst_instance_valuation u' v') md' pv' i')) ->
 ind_sem g md body u v pv ≡ ind_sem g' md' body' u' v' pv'.
Proof.
 intros shape shape' informative informative' count count' same.
 apply (unary_observation_factorization g md body view u v pv
   g' md' body' view' u' v' pv' count count').
 refine (trans (unary_projection_observation g md body view u v pv p pu parameters sort i shape informative) _).
 refine (trans same _).
 exact (sym (unary_projection_observation g' md' body' view' u' v' pv' p pu' parameters' sort' i' shape' informative')).
Qed.

End ModelInductive.
