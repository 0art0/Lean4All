(* Distributed under the terms of the MIT license. *)
(** * The body checks of the compiled MVP target (route (b), step (b4))

    [nested_body_check] for every body of [mvp_compile] ([nbc_arity],
    [nbc_constructors], [nbc_sorts], [nbc_relevance]), the parameter
    premises of the compiled-target theorem, and the end-to-end target
    theorem from the source [on_inductive] and the decidable MVP
    restrictions only. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICClosed PCUICClosedTyp PCUICCtxInst PCUICInductiveRenaming
  PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICPositivityDefault.
From MetaRocq.SetModel Require Import GuardInst.
From MetaRocq.SetModel Require Import NestedMvpIContainer.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualChecking NestedStagedTyping NestedInductiveRenaming FreshNameInvariance NestedMvpCompile
  NestedMvpTarget NestedMvpTyping NestedMutualSyntax NestedMvpCtorTyping NestedSupportedTarget
  SupportedSpec ModelNestedBlockRealization SetTheory ModelNestedMutualRealization NestedMvpInfer NestedMvpILead NestedMvpConv NestedMvpCvLead.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
Import MetaRocq.SetModel.Nested.ModelNestedMutualRealization.ModelNestedChecking.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Section WithOrc1.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.


(** ** Generic facts *)

Lemma map_fixed_All {A} (g : A -> A) l : map g l = l -> All (fun y => g y = y) l.
Proof. induction l as [|a l IH]; cbn; [constructor|]. intros [= e1 e2]. constructor; [exact e1|exact (IH e2)]. Qed.

Lemma ind_fixed_mind f x (i : inductive) : nested_map_inductive f i = i -> f x <> x -> ~~ (x == inductive_mind i).
Proof.
  destruct i as [m j]. rw /nested_map_inductive /=. intros [= e] hx.
  destruct (eqb_spec x m) as [->|]; [congruence|reflexivity].
Qed.

Definition prim_values (p : prim_val) : list term :=
  match p.π2 with primArrayModel a => a.(array_type) :: a.(array_default) :: a.(array_value) | _ => [] end.

Lemma no_ind_occ_of_fixed f x t : nested_map_names f t = t -> f x <> x -> no_ind_occ x t.
Proof.
  intros e hx.
  induction t using term_forall_list_ind; cbn in *.
  all: try solve [match goal with |- context [string_names_blocks ?n] =>
    destruct n as [[sS iS] [sC iC] [sL iL] sU sN sO sF];
    cbn [string_names_blocks nested_map_string_names nested_map_inductive forallb inductive_mind] in *;
    injection e; intros; repeat (apply/andP; split);
    try (match goal with |- ~~ (?y == ?m) => destruct (eqb_spec y m) as [->|]; [subst; exfalso; auto|reflexivity] end);
    auto end].
  all: try (match goal with |- context [test_prim _ ?p] =>
    have ev := f_equal (fun t => match t with tPrim p => prim_values p | _ => [] end) e; cbn in ev;
    destruct p as [? []]; cbn in *; try reflexivity end).
  all: try (match goal with ev : _ :: _ :: _ = _ :: _ :: _ |- context [array_value ?a] =>
    injection ev as et ed ev2; apply map_fixed_All in ev2;
    match goal with X : _ × _ × All _ _ |- _ => destruct X as [xt [xd xv]] end;
    repeat (apply/andP; split);
    [eapply All_forallb, All_impl; [exact (All_mix xv ev2)|]; intros ? [h1 h2]; exact (h1 h2)
    |exact (xd ed)|exact (xt et)] end).
  all:
    try (match goal with ci : case_info, p : predicate term |- _ =>
           destruct ci as [[m j] np r]; destruct p; cbn in * end);
    try (match goal with s : projection |- _ => destruct s as [[m j] np a]; cbn in * end);
    try (match goal with i : inductive |- _ => destruct i as [m j]; cbn in * end);
    try injection e; intros;
    repeat match goal with H : map ?g ?l = ?l |- _ => apply map_fixed_All in H end;
    repeat (apply/andP; split).
  all: try (match goal with |- ~~ (?y == ?m) => destruct (eqb_spec y m) as [->|]; [subst; exfalso; auto|reflexivity] end).
  all: solve_all.
  all: try (match goal with |- context [?y == ?m] => destruct (eqb_spec y m) as [->|]; [subst; exfalso; auto|reflexivity] end).
  all: try solve [match goal with H0 : nested_map_string_names ?g ?n = ?n, hx : ?g ?k = ?k -> False |- False =>
    apply hx; destruct n as [[sS iS] [sC iC] [sL iL] sU sN sO sF];
    unfold nested_map_string_names, nested_map_inductive in H0; cbn in *; injection H0; intros; congruence end].
  1: (apply b0; exact (f_equal bbody b)).
  1,2: (rw /test_def; apply/andP; split; [apply a0; exact (f_equal dtype b)|apply b0; exact (f_equal dbody b)]).
Qed.

Lemma mvp_check_ind_sorts (φ φ' : global_env_ext) kelim ctors ctors' cunivs fin fin' s :
  Sort.is_propositional s = false ->
  UnivConstraintSet.Subset (global_ext_constraints φ) (global_ext_constraints φ') ->
  check_ind_sorts φ kelim ctors cunivs fin s ->
  check_ind_sorts φ' (Some (match kelim with Some e => e | None => IntoAny end)) ctors' cunivs fin' s.
Proof.
  intros hp hsub [[ha] [hs]]. split; constructor.
  - left. destruct kelim as [e|]; [|reflexivity].
    destruct ha as [ha|[? _]]; [exact ha|discriminate].
  - destruct s as [| |l]; try discriminate. cbn in hs |- *.
    eapply Forall_impl; [exact hs|]. intros us hus. eapply Forall_impl; [exact hus|].
    intros a [h|h]; [now left|right]. exact (leq_sort_subset _ _ _ _ hsub h).
Qed.

(** G2: the sort check of a polymorphic container, read at a consistent
    instance. *)
Lemma mvp_check_ind_sorts_inst {cf : checker_flags} {gc : GuardChecker} {pst : PositivityStable} Σ0 univs φ' (u : Instance.t)
  kelim ctors ctors' cunivs fin fin' s :
  wf_ext_wk (Σ0, univs) -> consistent_instance_ext (Σ0, φ') univs u ->
  Sort.is_propositional s = false ->
  check_ind_sorts (Σ0, univs) kelim ctors cunivs fin s ->
  check_ind_sorts (Σ0, φ') (Some (match kelim with Some e => e | None => IntoAny end)) ctors'
    (map (map (subst_instance u)) cunivs) fin' s@[u].
Proof.
  intros wk hu hp [[ha] [hs]].
  have hv := consistent_instance_valid_constraints Σ0 univs u φ' wk hu. specialize (hv pst).
  destruct s as [| |l]; try discriminate. split; constructor.
  - left. destruct kelim as [e|]; [|reflexivity].
    destruct ha as [ha|[? _]]; [|discriminate]. rw -ha. now destruct e.
  - cbn in hs |- *. apply Forall_map. eapply Forall_impl; [exact hs|]. intros us hus.
    apply Forall_map. eapply Forall_impl; [exact hus|].
    intros a [h|h]; [left; now destruct a|right].
    exact (leq_sort_subst_instance _ _ u hv a (sType l) h).
Qed.

(** G6b: the same with a common suffix of capture sorts, each below the
    instantiated body sort ([mvp_cap_sorts_okb]). *)
Lemma mvp_check_ind_sorts_inst_caps {cf : checker_flags} {gc : GuardChecker} {pst : PositivityStable} Σ0 univs φ' (u : Instance.t)
  kelim ctors ctors' cunivs fin fin' s (cs : list sort) :
  wf_ext_wk (Σ0, univs) -> consistent_instance_ext (Σ0, φ') univs u ->
  Sort.is_propositional s = false ->
  Forall (fun a => constructor_arg_smaller (PCUICLookup.global_ext_constraints (Σ0, φ')) a s@[u]) cs ->
  check_ind_sorts (Σ0, univs) kelim ctors cunivs fin s ->
  check_ind_sorts (Σ0, φ') (Some (match kelim with Some e => e | None => IntoAny end)) ctors'
    (map (fun cu => map (subst_instance u) cu ++ cs) cunivs) fin' s@[u].
Proof.
  intros wk hu hp hcs [[ha] [hs]].
  have hv := consistent_instance_valid_constraints Σ0 univs u φ' wk hu. specialize (hv pst).
  destruct s as [| |l]; try discriminate. split; constructor.
  - left. destruct kelim as [e|]; [|reflexivity].
    destruct ha as [ha|[? _]]; [|discriminate]. rw -ha. now destruct e.
  - cbn in hs |- *. apply Forall_map. eapply Forall_impl; [exact hs|]. intros us hus.
    apply (proj2 (List.Forall_app _ _ _)); split; [|exact hcs].
    apply Forall_map. eapply Forall_impl; [exact hus|].
    intros a [h|h]; [left; now destruct a|right].
    exact (leq_sort_subst_instance _ _ u hv a (sType l) h).
Qed.

Lemma nested_parameters_prepend_universes bs view :
  nested_constructor_universes (nested_parameters_prepend bs view) =
  nested_constructor_universes view ++ List.rev (map nb_sort bs).
Proof.
  induction bs as [|b bs IH]; cbn; [now rw app_nil_r|]. now rw IH app_assoc.
Qed.

Lemma mvp_fields_universes field q T res :
  nested_constructor_universes (mvp_fields field q T res) = List.rev (map decl_sort T).
Proof.
  induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rw IH.
Qed.

(** G7e (E4): a sort check from the elimination side of another one and
    explicit bounds of the constructor arguments. *)
Lemma mvp_check_ind_sorts_gen (φ φ' : global_env_ext) kelim ctors ctors' cunivs cunivs' fin fin' s s' :
  Sort.is_propositional s = false -> Sort.is_propositional s' = false ->
  check_ind_sorts φ kelim ctors cunivs fin s ->
  Forall (Forall (fun a => constructor_arg_smaller (PCUICLookup.global_ext_constraints φ') a s')) cunivs' ->
  check_ind_sorts φ' (Some (match kelim with Some e => e | None => IntoAny end)) ctors' cunivs' fin' s'.
Proof.
  intros hp hp' [[ha] _] hs. destruct s as [| |l]; try discriminate. destruct s' as [| |l']; try discriminate.
  split; constructor.
  - left. destruct kelim as [e|]; [|reflexivity].
    destruct ha as [ha|[? _]]; [|discriminate]. rw -ha. now destruct e.
  - exact hs.
Qed.

Lemma Forall_mapi_rec {A B} (P : B -> Prop) (f : nat -> A -> B) l n :
  (forall p x, P (f p x)) -> Forall P (mapi_rec f l n).
Proof. intros h. induction l in n |- *; cbn; constructor; auto. Qed.

(** G7e (E4, P3): the fields of a compiled original constructor are below
    the source sort.  A field holding a copy has the copy's sort, the least
    upper bound of the container sort (the source sort of that field) and of
    the capture sorts (source sorts of earlier fields of the same
    constructor), all below the source body sort by the source's own check:
    no comparison is decided against the constraint graph. *)
Lemma mvp_original_universes_smaller {cf : checker_flags} φ D kn target md b c l :
  mvp_caps_okb D kn target md -> In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  Forall (fun a => constructor_arg_smaller φ a (sType l)) (map decl_sort c.(cstr_args)) ->
  Forall (fun a => constructor_arg_smaller φ a (sType l))
    (nested_constructor_universes (mvp_original_constructor D kn target md c).2).
Proof.
  intros hcaps hb hc hs.
  have hsrc : forall d, In d (List.rev c.(cstr_args)) -> constructor_arg_smaller φ d.(decl_sort) (sType l).
  { intros d hd. apply in_rev in hd. exact (proj1 (Forall_forall _ _) hs _ (in_map decl_sort _ _ hd)). }
  rw /mvp_original_constructor. cbn [snd]. rw mvp_fields_universes.
  apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [d [<- hd]].
  apply In_nth_error in hd as [i hi].
  destruct (mvp_orig_sorts_nth _ _ _ _ _ _ _ _ _ hi) as [d0 [hd0 ->]]. cbn [mvp_set_sort decl_sort Nat.add].
  have hin0 := nth_error_In _ _ hd0.
  rw /mvp_orig_sort. destruct (mvp_occurrence _ _ _ _ _) as [[ind k]|] eqn:ho; [|exact (hsrc _ hin0)].
  destruct (mvp_container D k) as [cmd|] eqn:hcm; [|exact (hsrc _ hin0)].
  rw /mvp_key_sort /mvp_cap_sort. destruct (mvp_cap_sorts_okb _ _ _); [exact (hsrc _ hin0)|].
  apply mvp_arg_smaller_lift_lub; [exact (hsrc _ hin0)|].
  apply (mvp_binders_sim_Forall_sort (fun s => constructor_arg_smaller φ s (sType l)) _ _
    (mvp_caps_okb_spec D kn target md b c i d0 ind k hcaps hb hc hd0 ho)).
  rw /mvp_cap_binders /mapi. apply Forall_mapi_rec. intros p x.
  destruct (nth_error (List.rev c.(cstr_args)) (i - 1 - x)) as [d'|] eqn:hn; cbn.
  - exact (hsrc _ (nth_error_In _ _ hn)).
  - right. cbn. intros v _. change (0 <= val v l)%nat. apply Nat.le_0_l.
Qed.

(** G7e (E4, P1, P2, P4): the arguments of a copy constructor compiled at
    the lifted sort are below it.  Fixed fields keep their bound (P2),
    recursive fields are lifted on both sides (P4), captures are below the
    lift by construction (P1). *)
Lemma mvp_arg_smaller_leq {cf : checker_flags} φ a b s : leq_sort φ b a ->
  constructor_arg_smaller φ a s -> constructor_arg_smaller φ b s.
Proof.
  intros hle [h|h]; [left|right; etransitivity; [exact hle|exact h]].
  destruct a, b; try discriminate h; try reflexivity; cbn in hle; contradiction.
Qed.

(** E2 stage 3 (K1): [hupk] bounds the copy sort of a β-field over a lifted
    body (the source of the innermost lift) by the sort of the container
    field. *)
Lemma mvp_copy_universes_smaller {cf : checker_flags} φ D kn target md k cmd bc c l :
  mvp_copy_orderb D k.1.1 cmd -> In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) ->
  mvp_cap_sorts_okb (mvp_key_caps D kn target md k) k.1.2 cmd = false ->
  (forall i d b, nth_error (List.rev c.(cstr_args)) i = Some d ->
     mvp_beta_src_b target mvp_ssw (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) = Some b ->
     leq_sort φ b d.(decl_sort)@[k.1.2]) ->
  Forall (fun a => constructor_arg_smaller φ a (sType l)) (map (subst_instance k.1.2) (map decl_sort c.(cstr_args))) ->
  Forall (fun a => constructor_arg_smaller φ a (mvp_sort_lift (mvp_key_caps D kn target md k) (sType l)))
    (nested_constructor_universes (mvp_copy_constructor D kn target md k.1.1 cmd k c).2).
Proof.
  intros hro hb hc eo hupk hs.
  have hsrc : forall d, In d (List.rev c.(cstr_args)) -> constructor_arg_smaller φ d.(decl_sort)@[k.1.2] (sType l).
  { intros d hd. apply in_rev in hd. apply (proj1 (Forall_forall _ _) hs).
    apply (in_map (subst_instance k.1.2)). exact (in_map decl_sort _ _ hd). }
  rw /mvp_copy_constructor. cbn [snd]. rw nested_parameters_prepend_universes mvp_fields_universes.
  apply (proj2 (List.Forall_app _ _ _)); split.
  - apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [d [<- hd]].
    apply In_nth_error in hd as [i hi].
    destruct (mvp_copy_sorts_nth _ _ _ _ _ _ _ _ _ _ _ hi) as [d0 [hd0 ->]]. cbn [mvp_set_sort decl_sort Nat.add].
    rw mvp_inst_sorts_rev' /mvp_inst_sorts nth_error_map in hd0.
    destruct (nth_error (List.rev c.(cstr_args)) i) as [d1|] eqn:hd1; [|discriminate]. cbn in hd0. injection hd0 as <-.
    have hin1 := nth_error_In _ _ hd1.
    rw /mvp_copy_sort. cbn [decl_type decl_sort].
    destruct (mvp_classify _ _ _ _ _ _) as [b' idx|na s1 s2 X b' idx|] eqn:hcl.
    + rw /mvp_key_sort /mvp_cap_sort eo. apply mvp_arg_smaller_lift_rec. exact (hsrc _ hin1).
    + rw /mvp_key_sort /mvp_cap_sort !eo.
      apply nth_error_split in hd1 as (Ξ1 & Ξ2 & eA & el). subst i.
      destruct (mvp_copy_orderb_pi D _ cmd hro bc c hb hc Ξ1 d1 Ξ2 na s1 s2 X b' idx eA hcl) as (_ & cb & _ & _ & hsp).
      apply mvp_arg_smaller_lift_pi. rw -PCUICUnivSubst.product_subst_instance hsp. exact (hsrc _ hin1).
    + apply mvp_arg_smaller_lift_fixed. destruct (mvp_beta_src_b target mvp_ssw _) as [b|] eqn:esrc; [|exact (hsrc _ hin1)].
      exact (mvp_arg_smaller_leq _ _ _ _ (hupk i d1 b hd1 esrc) (hsrc _ hin1)).
  - apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [nb [<- hnb]].
    exact (mvp_sort_lift_cap φ _ l nb hnb).
Qed.

(** The same when the capture sort check passes: the copy keeps the
    container's sort, the captures are below it ([hcaps]). *)
Lemma mvp_copy_universes_smaller_id {cf : checker_flags} φ D kn target md k cmd c s :
  mvp_cap_sorts_okb (mvp_key_caps D kn target md k) k.1.2 cmd = true ->
  (forall i d b, nth_error (List.rev c.(cstr_args)) i = Some d ->
     mvp_beta_src_b target mvp_ssw (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) = Some b ->
     leq_sort φ b d.(decl_sort)@[k.1.2]) ->
  Forall (fun a => constructor_arg_smaller φ a s) (map (subst_instance k.1.2) (map decl_sort c.(cstr_args))) ->
  Forall (fun a => constructor_arg_smaller φ a s) (List.rev (map nb_sort (mvp_key_caps D kn target md k))) ->
  Forall (fun a => constructor_arg_smaller φ a s)
    (nested_constructor_universes (mvp_copy_constructor D kn target md k.1.1 cmd k c).2).
Proof.
  intros eo hupk hs hcaps.
  have hsrc : forall d, In d (List.rev c.(cstr_args)) -> constructor_arg_smaller φ d.(decl_sort)@[k.1.2] s.
  { intros d hd. apply in_rev in hd. apply (proj1 (Forall_forall _ _) hs).
    apply (in_map (subst_instance k.1.2)). exact (in_map decl_sort _ _ hd). }
  rw /mvp_copy_constructor. cbn [snd]. rw nested_parameters_prepend_universes mvp_fields_universes.
  apply (proj2 (List.Forall_app _ _ _)); split; [|exact hcaps].
  apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [d [<- hd]].
  apply In_nth_error in hd as [i hi].
  destruct (mvp_copy_sorts_nth _ _ _ _ _ _ _ _ _ _ _ hi) as [d0 [hd0 ->]]. cbn [mvp_set_sort decl_sort Nat.add].
  rw mvp_inst_sorts_rev' /mvp_inst_sorts nth_error_map in hd0.
  destruct (nth_error (List.rev c.(cstr_args)) i) as [d1|] eqn:hd1; [|discriminate]. cbn in hd0. injection hd0 as <-.
  have hin1 := nth_error_In _ _ hd1.
  rw /mvp_copy_sort. cbn [decl_type decl_sort].
  destruct (mvp_classify _ _ _ _ _ _) as [b' idx|na s1 s2 X b' idx|] eqn:hcl.
  - rw /mvp_key_sort /mvp_cap_sort eo. exact (hsrc _ hin1).
  - rw eo. exact (hsrc _ hin1).
  - destruct (mvp_beta_src_b target mvp_ssw _) as [b|] eqn:esrc; [|exact (hsrc _ hin1)].
    exact (mvp_arg_smaller_leq _ _ _ _ (hupk i d1 b hd1 esrc) (hsrc _ hin1)).
Qed.

Lemma sorts_local_ctx_assumptions {P} Σ Γ Δ us :
  sorts_local_ctx P Σ Γ Δ us -> (forall d, In d Δ -> d.(decl_body) = None) -> us = map decl_sort Δ.
Proof.
  induction Δ as [|[na [b|] t s] Δ IH] in us |- *; destruct us as [|u us]; cbn; try contradiction; try reflexivity.
  - intros _ h. now specialize (h _ (or_introl eq_refl)).
  - intros _ h. now specialize (h _ (or_introl eq_refl)).
  - intros [hr [_ [e]]] h. subst. f_equal. apply IH; [exact hr|]. intros d hd. apply h. now right.
Qed.

(** ** Locating a copy from its position *)

Lemma mvp_dedup_nodup l : NoDup (mvp_dedup l).
Proof.
  induction l as [|k l IH]; cbn; constructor.
  - rw filter_In. intros [_ h]. now rw eqb_refl in h.
  - now apply NoDup_filter.
Qed.

(** Run 9, stage 2: the inner keys are a prefix of the keys, so an inner key
    has the same base in both lists. *)
Lemma mvp_filter_filter {A} (P Q : A -> bool) l : filter P (filter Q l) = filter (fun x => P x && Q x) l.
Proof.
  induction l as [|a l IH]; [reflexivity|]. cbn. destruct (P a) eqn:hp, (Q a) eqn:hq; cbn; rw ?hp ?IH; reflexivity.
Qed.

Lemma mvp_filter_true {A} (l : list A) : filter (fun _ => true) l = l.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn. now rw IH. Qed.

Lemma mvp_base_in_dedup_app Σ (P : mvp_key -> bool) l1 l2 k : In k l1 -> P k = true ->
  mvp_base_in Σ (filter P (mvp_dedup (l1 ++ l2))) k = mvp_base_in Σ (filter P (mvp_dedup l1)) k.
Proof.
  induction l1 as [|k0 l1 IH] in P |- *; [intros []|]. intros hin hP.
  have hstep : k <> k0 -> In k l1 /\ (P k && negb (k0 == k)) = true.
  { intros ne. destruct hin as [e|hin]; [congruence|]. split; [exact hin|].
    rw hP /=. destruct (eqb_spec k0 k); [congruence|reflexivity]. }
  cbn [app mvp_dedup filter]. rw !mvp_filter_filter.
  destruct (P k0) eqn:hP0.
  - cbn [mvp_base_in]. destruct (eqb_spec k k0) as [->|ne]; [reflexivity|]. f_equal.
    destruct (hstep ne) as [h1 h2]. exact (IH _ h1 h2).
  - have ne : k <> k0 by (intros ->; congruence).
    destruct (hstep ne) as [h1 h2]. exact (IH _ h1 h2).
Qed.

Lemma mvp_dedup_nodup_id l : NoDup l -> mvp_dedup l = l.
Proof.
  induction 1 as [|k l hn hnd IH]; [reflexivity|]. cbn. rw IH. f_equal.
  clear -hn. induction l as [|k' l IH]; [reflexivity|]. cbn.
  destruct (eqb_spec k k') as [->|ne]; [exfalso; apply hn; now left|]. cbn. f_equal.
  apply IH. intros h; apply hn; now right.
Qed.

Lemma mvp_base_inner Σ kn target md k : In k (mvp_inner_keys Σ kn target md) ->
  mvp_base Σ kn target md k = mvp_base_in Σ (mvp_inner_keys Σ kn target md) k.
Proof.
  intros hin. rw /mvp_base /mvp_keys.
  have h := mvp_base_in_dedup_app Σ (fun _ => true) _
    (concat (map (fun b => concat (map (fun c => mvp_ctor_keys (hxf:=hxf) Σ kn target md (List.rev c.(cstr_args))) b.(ind_ctors))) md.(ind_bodies)))
    k hin eq_refl.
  rw !mvp_filter_true in h. rw h.
  (* stage 4 (D1): the inner keys are duplicate-free by construction *)
  rw (mvp_dedup_nodup_id _ (mvp_inner_keys_nodup Σ kn target md)). reflexivity.
Qed.

Lemma mvp_copies_in_inv Σ kn target md keys r v : NoDup keys ->
  nth_error (concat (map (mvp_copies_of Σ kn target md) keys)) r = Some v ->
  { k & { cmd & { b & { bc |
    In k keys /\
    mvp_container Σ k = Some cmd /\
    nth_error cmd.(ind_bodies) b = Some bc /\
    r = mvp_base_in Σ keys k + b /\
    v = mvp_copy_body Σ kn target md k.1.1 cmd k bc } } } }.
Proof.
  induction keys as [|k' keys IH] in r |- *; cbn [map concat].
  { intros _ h. exfalso. destruct r; discriminate. }
  intros hnd h. have hnd' : NoDup keys by (inversion hnd; assumption).
  have hk' : ~ In k' keys by (inversion hnd; assumption).
  destruct (lt_dec r #|mvp_copies_of Σ kn target md k'|) as [lt|ge].
  - rw nth_error_app_lt // in h. move: h lt. rw /mvp_copies_of.
    destruct (mvp_container Σ k') as [cmd|] eqn:hc; [|cbn; lia].
    intros h _. rw nth_error_map in h. destruct (nth_error _ r) as [bc|] eqn:hb; [|discriminate].
    injection h as <-. exists k', cmd, r, bc. refine (conj (or_introl eq_refl) (conj hc (conj hb (conj _ eq_refl)))).
    cbn. now rw eqb_refl.
  - rw nth_error_app_ge in h; [lia|].
    destruct (IH _ hnd' h) as (k & cmd & b & bc & [hin [hc [hb [er ev]]]]).
    exists k, cmd, b, bc. refine (conj (or_intror hin) (conj hc (conj hb (conj _ ev)))).
    cbn. destruct (eqb_spec k k') as [->|]; [contradiction|].
    rw mvp_copies_of_length in ge er. lia.
Qed.

(** ** Assembling a body check of an MVP-shaped target *)

Lemma nested_mvp_body_check_of {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) source target
  universes params originals copies r view :
  let md := nested_declaration_block target universes params originals copies in
  let u := abstract_ind_instance md in
  nth_error (originals ++ copies) r = Some view ->
  Σ ⨾ [] ⊢ ind_type (nested_declaration_body target u #|originals| params r view) :
    tSort (ind_type_sort (nested_declaration_body target u #|originals| params r view)) ->
  All (fun c => nested_constructor_valid source target md #|originals| (nested_binders_context params) c.2)
    view.(nbv_constructors) ->
  All (fun c => nested_constructor_parameters target u #|originals| params c.2) view.(nbv_constructors) ->
  All (fun c => nested_constructor_typed (arities_env Σ target md) target u #|originals| r view.(nbv_sort)
    (nested_binders_context params) c.2) view.(nbv_constructors) ->
  check_ind_sorts Σ (Some view.(nbv_elimination))
    (map (nested_declaration_constructor target u #|originals| params r view.(nbv_sort)) view.(nbv_constructors))
    (map (fun ctor => nested_constructor_universes ctor.2) view.(nbv_constructors)) Finite view.(nbv_sort) ->
  isSortRel view.(nbv_sort) view.(nbv_relevance) ->
  All (fun c => ctx_inst (fun Γ t T => lift_typing typing (arities_env Σ target md) Γ (TermTyp t T))
     (nested_binders_context params ,,, List.rev (nested_constructor_fields target u #|originals| c.2))
     (skipn #|params| (nested_constructor_result c.2))
     (List.rev (lift_context #|nested_constructor_fields target u #|originals| c.2| 0 (nested_body_indices view))))
    view.(nbv_constructors) ->
  nested_body_check Σ source target md #|originals| params r view.
Proof.
  intros md u hr har hv hp ht hs hrel hi.
  split; [exact har| |exact hs|exact hrel].
  eapply All_impl; [exact (All_mix hi (All_mix hv (All_mix hp ht)))|].
  intros c [hic [hvc [hpc htc]]]. split; [exact hvc|exact hpc|exact htc|exact hic].
Qed.

(** The [ncc_indices] premise of an index-free body (every copy, G4). *)
Lemma nested_mvp_empty_indices {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) target md
  (params : list nested_binder) u originals (view : nested_body_view) :
  view.(nbv_captures) = [] -> view.(nbv_indices) = [] ->
  (forall c, In c view.(nbv_constructors) -> skipn #|params| (nested_constructor_result c.2) = []) ->
  All (fun c => ctx_inst (fun Γ t T => lift_typing typing (arities_env Σ target md) Γ (TermTyp t T))
     (nested_binders_context params ,,, List.rev (nested_constructor_fields target u originals c.2))
     (skipn #|params| (nested_constructor_result c.2))
     (List.rev (lift_context #|nested_constructor_fields target u originals c.2| 0 (nested_body_indices view))))
    view.(nbv_constructors).
Proof.
  intros hcap hidx hres. apply All_of_In. intros c hc.
  rw (hres c hc) /nested_body_indices hcap hidx /=. constructor.
Qed.

Lemma All2_map_eq {A B} (R : A -> B -> Type) (f : A -> B) l l' :
  All2 R l l' -> (forall a b, In a l -> R a b -> b = f a) -> l' = map f l.
Proof.
  induction 1 as [|a b l l' r _ IH]; cbn; [reflexivity|]. intros h.
  f_equal; [exact (h _ _ (or_introl eq_refl) r)|]. apply IH. intros. eapply h; [right|]; eassumption.
Qed.

Lemma mvp_fields_universes_rev field q args res :
  nested_constructor_universes (mvp_fields field q (List.rev args) res) = map decl_sort args.
Proof. now rw mvp_fields_universes map_rev List.rev_involutive. Qed.

Lemma on_ind_body_cunivs {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} Σ kn mdecl i idecl (ob : on_ind_body (lift_typing typing) Σ kn mdecl i idecl) :
  forallb (fun c => forallb is_assumption (List.rev c.(cstr_args))) idecl.(ind_ctors) ->
  ind_cunivs ob = map (fun c => map decl_sort c.(cstr_args)) idecl.(ind_ctors).
Proof.
  intros hnd. eapply All2_map_eq; [exact (onConstructors ob)|]. intros c us hc oc.
  apply (sorts_local_ctx_assumptions _ _ _ _ (on_cargs oc)). intros d hd.
  apply (assumption_fields_none (List.rev c.(cstr_args))); [|now apply In_rev in hd].
  exact (proj1 (forallb_forall _ _) hnd c hc).
Qed.

Lemma mono_constraints_subset Σ0 univs :
  UnivConstraintSet.Subset (global_ext_constraints (Σ0, Monomorphic_ctx)) (global_ext_constraints (Σ0, univs)).
Proof.
  intros x hx. apply UnivConstraintSet.union_spec in hx. apply UnivConstraintSet.union_spec.
  destruct hx as [h|h]; [|now right]. cbn in h. now apply UnivConstraintSet.empty_spec in h.
Qed.


(** ** Valid parameter binders *)

Lemma nested_binders_valid_of source target Γ bs :
  (forall n b, nth_error bs n = Some b ->
    closedn (#|Γ| + n) b.(nb_type) && no_ind_occ source b.(nb_type) && no_ind_occ target b.(nb_type)) ->
  nested_binders_valid source target Γ bs.
Proof.
  induction bs as [|b bs IH] in Γ |- *; intros h; constructor.
  - move: (h 0 b eq_refl). rw Nat.add_0_r. rw /nested_retained /no_block_occ. now move=> /andP [/andP [-> ->] ->].
  - apply IH. intros n b' hn. cbn. rw -Nat.add_succ_r. exact (h (S n) b' hn).
Qed.

Lemma closed_ctx_rev_nth (Γ : context) n d : closed_ctx Γ -> nth_error (List.rev Γ) n = Some d -> closed_decl n d.
Proof.
  induction Γ as [|d' Γ IH] in n |- *; [destruct n; discriminate|].
  intros hc hn. move: hc. rw closedn_ctx_cons. move=> /andP [hΓ hd']. cbn in hn.
  destruct (lt_dec n #|Γ|) as [lt|ge].
  - rw nth_error_app_lt in hn; [now rw List.length_rev|]. exact (IH _ hΓ hn).
  - rw nth_error_app_ge in hn; [rw List.length_rev; lia|]. rw List.length_rev in hn.
    destruct (n - #|Γ|) as [|m] eqn:e; cbn in hn; [|destruct m; discriminate].
    injection hn as <-. replace n with #|Γ| by lia. exact hd'.
Qed.

(** ** The body checks of [mvp_compile] *)

Section Env.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
(** The SOURCE block is typed at an arbitrary stable positivity criterion
    [pc] that accepts what the production criterion accepts ([acc]; the
    normalizing gate arm uses a trivial one for the normalized block).  The
    environment below it is well formed at the production criterion
    ([wfp]), which is where the compiled target is checked, hence at [pc]
    ([wfΣ0], by [wf_production_transfer]). *)
Context {pc : PositivityCriterion} {mvp_pst : PositivityStable}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).

Let D := Σ0.(declarations).
Let Σ : global_env_ext := (Σ0, md.(ind_universes)).
Let mt := mvp_compile D kn target md.
Let o := #|mvp_originals D kn target md|.

Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context {hpxs : mvp_px_sound hxf}.
Context (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (acc : accepts_production_positivity pc).
Let wfΣ0 : wf Σ0 := wf_production_transfer acc Σ0 wfp.
Context (hud : on_udecl Σ0.(universes) md.(ind_universes))
  (fkn : fresh_global kn D) (ftg : fresh_global target D) (ne : kn <> target)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md) (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_asmb orc hxf md)
  (hfo : mvp_fields_okb D kn target md) (hcv : mvp_copies_validb D kn target md)
  (hord : mvp_order_capb D kn target md) (hsorts : mvp_copy_sorts_okb D kn target md)
  (hcopy : mvp_copy_capb D kn target md) {wd : bool} (hdeps : mvp_deps_gokb wd D kn target md)
  (hs2 : mvp_s2_keys_okb D kn target md = true).


(** G4: the compiled originals carry the source indices (fixed by the renaming). *)
Lemma mvp_original_indices_eq i b : nth_error md.(ind_bodies) i = Some b ->
  nested_body_indices (mvp_original_body D kn target md b) = b.(ind_indices).
Proof. exact (mvp_original_body_indices Σ0 kn target md wfΣ0 fkn onI hidx i b). Qed.

Lemma mvp_original_arity_wf i b : nth_error md.(ind_bodies) i = Some b ->
  wf_local Σ (nested_binders_context (mvp_params md) ,,, nested_body_indices (mvp_original_body D kn target md b)).
Proof.
  intros hb. rw (mvp_original_indices_eq i b hb) mvp_params_context //.
  eapply (mvp_indices_wf Σ0 kn); eassumption.
Qed.

Lemma mvp_params_wf_ext : wf_local Σ (nested_binders_context (mvp_params md)).
Proof. rw mvp_params_context //. exact (onParams onI). Qed.

(** The arities alone (no constructor): typed and relevance-compatible.
    They give the well-formedness of the target arities environment, used
    to weaken the late fields inferred in the parameter context. *)
Lemma mvp_original_arity_check i b : nth_error md.(ind_bodies) i = Some b ->
  nested_arity_check Σ target mt o (mvp_params md) i (mvp_original_body D kn target md b).
Proof.
  intros hb. have ob := mvp_source_body Σ0 kn md onI i b hb. split.
  - apply (nested_declaration_arity_typed Σ wfp); [|exact (mvp_body_sort_wf Σ0 kn md wfΣ0 onI i b hb)].
    rw nested_binders_context_app. exact (mvp_original_arity_wf i b hb).
  - exact (ind_relevance_compat ob).
Qed.

(** G5: the copy arity's binder context, from the copy index restriction
    ([copy_indices_wf]). *)
Lemma mvp_copy_arity_wf k cmd b0 bc : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx (mvp_copy_cv D) (mvp_key_ue D kn k cmd target md) D k bc ->
  wf_local Σ (nested_binders_context (mvp_params md ++ mvp_key_caps D kn target md k ++ mvp_copy_indices k bc)).
Proof.
  intros hk hcm hb hc.
  exact (@mvp_copy_arity_wf_caps _ ft _ cf gc _ mvp_pst gcc Σ0 kn target md hup hpxs wfΣ0 hud fkn onI hsrc hpa hord hcopy hs2 k cmd b0 bc hk hcm hb hc).
Qed.

Lemma mvp_copy_arity_check k cmd b0 bc : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  nested_arity_check Σ target mt o (mvp_params md) (#|md.(ind_bodies)| + (mvp_base D kn target md k + b0))
    (mvp_copy_body D kn target md k.1.1 cmd k bc).
Proof.
  intros hk hcm hb.
  have hmono := mvp_key_consistent Σ0 kn target md wfΣ0 onI hsrc k cmd hk hcm.
  have ob := Alli_nth_error _ _ _ _ _ _ (onInductives (@copy_onI cf gc _ mvp_pst gcc Σ0 wfΣ0 k cmd hcm)) hb.
  split.
  - apply (nested_declaration_arity_typed Σ wfp); [|exact (@mvp_copy_sort_wf _ ft _ cf gc _ mvp_pst gcc Σ0 kn target md hup hpxs wfΣ0 hud fkn onI hsrc hord hcopy hs2 k cmd b0 bc hk hcm hb)].
    cbn. apply (mvp_copy_arity_wf k cmd b0 bc hk hcm hb).
    exact (mvp_copy_indices_wb_spec _ _ _ D k cmd (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 (mvp_copy_capb_spec D kn target md hcopy) k cmd hk hcm))))))) b0 bc hb).
  - have hr' := ind_relevance_compat ob. cbn [mvp_copy_body nbv_sort nbv_relevance].
    rw /mvp_key_sort mvp_cap_sort_relevance.
    move: hr'. now destruct (ind_sort bc).
Qed.

Lemma mvp_arities_check : Alli (nested_arity_check Σ target mt o (mvp_params md)) 0
  (mvp_originals D kn target md ++ mvp_copies D kn target md).
Proof.
  apply forall_nth_error_Alli. intros r view hr. cbn [Nat.add].
  destruct (lt_dec r o) as [lt|ge].
  - rw nth_error_app_lt // in hr. rw /mvp_originals nth_error_map in hr.
    destruct (nth_error md.(ind_bodies) r) as [b|] eqn:hb; [|discriminate]. injection hr as <-.
    exact (mvp_original_arity_check r b hb).
  - rw nth_error_app_ge in hr; [lia|]. rw /mvp_copies in hr.
    destruct (mvp_copies_in_inv _ _ _ _ _ _ _ (mvp_dedup_nodup _) hr) as (k & cmd & b0 & bc & [hin [hc [hb [er ev]]]]).
    subst view.
    have -> : r = #|md.(ind_bodies)| + (mvp_base D kn target md k + b0).
    { rw /mvp_base -er. move: ge. rw /o mvp_originals_length. lia. }
    exact (mvp_copy_arity_check k cmd b0 bc hin hc hb).
Qed.

Lemma mvp_params_typed_ext : nested_binders_typed Σ [] (mvp_params md).
Proof. apply nested_binders_typed_of_wf_local. rw app_nil_r (mvp_params_context md hpa). exact (onParams onI). Qed.

Lemma mvp_target_arities_wf : wf (positivity_criterion := pcuic_positivity_criterion) (arities_env Σ target mt).1.
Proof.
  have h := mvp_arities_check. have ht := mvp_params_typed_ext.
  rw /Σ /mt /o /mvp_compile /D in h ht |- *. move: wfp ftg hud h ht. clear.
  destruct Σ0 as [u r rt]. cbn. intros wfΣ0' ftg' hud' h ht.
  exact (nested_arities_env_wf_of_arities u rt r target md.(ind_universes) (mvp_params md) _ _ wfΣ0' ftg' hud' ht h).
Qed.

(** The same at the criterion of the source block, for the lemmas of
    [NestedMvpCtorTyping] (stated at one criterion). *)
Lemma mvp_target_arities_wf_pc : wf (arities_env Σ target mt).1.
Proof. exact (wf_production_transfer acc _ mvp_target_arities_wf). Qed.

(** Run 136: the body checks read the full indexed check (validity of the
    compiled block); the arity part above only the assumption part. *)
Context (hidxc : mvp_indexed_capb D kn target md).

Lemma mvp_original_body_check i b : nth_error md.(ind_bodies) i = Some b ->
  nested_body_check Σ kn target mt o (mvp_params md) i (mvp_original_body D kn target md b).
Proof.
  intros hb.
  have hr : nth_error (mvp_originals D kn target md ++ mvp_copies D kn target md) i =
    Some (mvp_original_body D kn target md b).
  { rw nth_error_app_lt; [rw mvp_originals_length; now apply nth_error_Some_length in hb|].
    rw /mvp_originals nth_error_map hb. reflexivity. }
  have hnd : forallb (fun c => forallb is_assumption (List.rev c.(cstr_args))) b.(ind_ctors).
  { move: (proj1 (forallb_forall _ _) hsrc b (nth_error_In _ _ hb)) => /andP [_ h].
    apply forallb_forall. intros c hc. move: (proj1 (forallb_forall _ _) h c hc) => /andP [? _]. done. }
  have hnp : Sort.is_propositional b.(ind_sort) = false.
  { move: (proj1 (forallb_forall _ _) hsrc b (nth_error_In _ _ hb)) => /andP [h _].
    destruct (Sort.is_propositional _); [discriminate|reflexivity]. }
  have ob := mvp_source_body Σ0 kn md onI i b hb.
  apply (nested_mvp_body_check_of Σ kn target md.(ind_universes) (mvp_params md) _ _ i _ hr).
  - apply (nested_declaration_arity_typed Σ wfp); [|exact (mvp_body_sort_wf Σ0 kn md wfΣ0 onI i b hb)].
    rw nested_binders_context_app. exact (mvp_original_arity_wf i b hb).
  - exact (All_nth_error _ _ _ _ _ (mvp_compile_valid D kn target md ne hsrc hfo hcv hidxc) hr).
  - exact (All_nth_error _ _ _ _ _ (mvp_compile_parameters D kn target md) hr).
  - apply forall_nth_error_All. intros j c hj. cbn in hj. rw nth_error_map in hj.
    destruct (nth_error b.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (mvp_original_ncc_typed Σ0 kn target md wfΣ0 hud fkn ftg ne onI hsrc hblk hpa hidxc mvp_target_arities_wf_pc hord hsorts
      hcopy (proj1 (andb_prop _ _ hcv)) hdeps i b j c' hb hc).
  - cbn [mvp_original_body nbv_constructors nbv_sort nbv_elimination].
    apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ _ _ hnp hnp (ind_sorts ob)).
    have hsm : Forall (Forall (fun a => constructor_arg_smaller (PCUICLookup.global_ext_constraints Σ) a b.(ind_sort)))
      (ind_cunivs ob).
    { destruct (ind_sorts ob) as [_ [hs]]. move: hs hnp. destruct (ind_sort b); try discriminate. intros hs _. exact hs. }
    rw (on_ind_body_cunivs _ _ _ _ _ ob hnd) in hsm.
    move: hsm hnp. destruct (ind_sort b) as [| |l]; try discriminate. intros hsm _.
    rw map_map. apply Forall_map. apply Forall_forall. intros c hc.
    apply (mvp_original_universes_smaller _ D kn target md b c l (proj1 (andb_prop _ _ hcv)) (nth_error_In _ _ hb) hc).
    exact (proj1 (Forall_forall _ _) hsm _ (in_map (fun c => map decl_sort (cstr_args c)) _ _ hc)).
  - exact (ind_relevance_compat ob).
  - apply forall_nth_error_All. intros j c hj. cbn in hj. rw nth_error_map in hj.
    destruct (nth_error b.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    have hpl : #|mvp_params md| = #|md.(ind_params)| by rw /mvp_params List.length_rev length_map.
    rw (mvp_original_indices_eq i b hb) mvp_params_context // hpl.
    exact (mvp_original_ncc_indices Σ0 kn target md wfΣ0 hud fkn ftg ne onI hsrc hblk hpa hidxc mvp_target_arities_wf_pc hord hsorts
      hcopy (proj1 (andb_prop _ _ hcv)) hdeps i b j c' hb hc).
Qed.
Lemma mvp_copy_body_check k cmd b0 bc : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  nested_body_check Σ kn target mt o (mvp_params md) (#|md.(ind_bodies)| + (mvp_base D kn target md k + b0))
    (mvp_copy_body D kn target md k.1.1 cmd k bc).
Proof.
  intros hk hcm hb.
  set r := #|md.(ind_bodies)| + _.
  have hr : nth_error (mvp_originals D kn target md ++ mvp_copies D kn target md) r =
    Some (mvp_copy_body D kn target md k.1.1 cmd k bc).
  { rw nth_error_app_ge; [rw mvp_originals_length; lia|].
    rw mvp_originals_length /r. replace (_ + _ - _) with (mvp_base D kn target md k + b0) by lia.
    exact (mvp_copies_nth D kn target md k cmd b0 bc hk hcm hb). }
  have hmono := mvp_key_consistent Σ0 kn target md wfΣ0 onI hsrc k cmd hk hcm.
  have [hnp hcs] := copy_body_ishape Σ0 kn target md hsrc k cmd hk hcm bc (nth_error_In _ _ hb).
  have hnd : forallb (fun c => forallb is_assumption (List.rev c.(cstr_args))) bc.(ind_ctors).
  { apply forallb_forall. intros c hc. have h := hcs c hc. apply forallb_forall. intros d hd.
    exact (proj1 (forallb_forall _ _) h d (proj2 (in_rev _ _) hd)). }
  have ob := Alli_nth_error _ _ _ _ _ _ (onInductives (@copy_onI cf gc _ mvp_pst gcc Σ0 wfΣ0 k cmd hcm)) hb.
  apply (nested_mvp_body_check_of Σ kn target md.(ind_universes) (mvp_params md) _ _ r _ hr).
  - apply (nested_declaration_arity_typed Σ wfp); [|exact (@mvp_copy_sort_wf _ ft _ cf gc _ mvp_pst gcc Σ0 kn target md hup hpxs wfΣ0 hud fkn onI hsrc hord hcopy hs2 k cmd b0 bc hk hcm hb)].
    cbn. apply (mvp_copy_arity_wf k cmd b0 bc hk hcm hb).
    exact (mvp_copy_indices_wb_spec _ _ _ D k cmd (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 (mvp_copy_capb_spec D kn target md hcopy) k cmd hk hcm))))))) b0 bc hb).
  - exact (All_nth_error _ _ _ _ _ (mvp_compile_valid D kn target md ne hsrc hfo hcv hidxc) hr).
  - exact (All_nth_error _ _ _ _ _ (mvp_compile_parameters D kn target md) hr).
  - apply forall_nth_error_All. intros j c hj. cbn in hj. rw nth_error_map in hj.
    destruct (nth_error bc.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (mvp_copy_ncc_typed Σ0 kn target md wfΣ0 hud fkn ftg onI hsrc hblk hpa hidxc mvp_target_arities_wf_pc hord
      hcopy hs2 k cmd b0 bc j c' hk hcm hb hc).
  - cbn [mvp_copy_body nbv_constructors nbv_sort nbv_elimination].
    have wk : wf_ext_wk (positivity_criterion := pcuic_positivity_criterion) (Σ0, cmd.(ind_universes)).
    { split; [exact wfp|]. exact (mvp_container_udecl Σ0 wfp k cmd hcm). }
    have hnp' : Sort.is_propositional bc.(ind_sort)@[k.1.2] = false by (move: hnp; destruct (ind_sort bc)).
    (* E2 stage 3 (K1): the copy sort of a β-field over a lifted body is
       below the sort of the container field, by the lifts of the body *)
    have hupk : forall c, In c bc.(ind_ctors) -> forall i d b, nth_error (List.rev c.(cstr_args)) i = Some d ->
      mvp_beta_src_b target mvp_ssw (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) = Some b ->
      leq_sort (PCUICLookup.global_ext_constraints Σ) b d.(decl_sort)@[k.1.2].
    { intros c hc i d b hn hs.
      destruct (mvp_s2b target mvp_ssw (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type)))) eqn:es2.
      { (* Run 30 (S2): a lifted reference, by the lifts of the field itself *)
        rw (mvp_beta_src_b_s2 target mvp_ssw _ es2) in hs.
        exact (mvp_up_chain_leq _ (mvp_up_sound_ext Σ hup) _ _
          (mvp_s2_key_okb_up D target mvp_ssw k cmd (mvp_s2_keys_okb_spec D kn target md hs2 k cmd hk hcm)
             bc c i d b (nth_error_In _ _ hb) hc hn es2 hs)). }
      rw (mvp_beta_src_b_nos2 target mvp_ssw _ es2) in hs.
      have hbk := proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 (mvp_copy_capb_spec D kn target md hcopy) k cmd hk hcm)))))).
      exact (mvp_up_chain_leq _ (mvp_up_sound_ext Σ hup) _ _
        (mvp_beta_key_okb_wyl_up _ _ _ _ _ _ _ _ _ _ _ _ hbk bc c i d b (nth_error_In _ _ hb) hc hn hs)). }
    destruct (mvp_cap_sorts_okb (mvp_key_caps D kn target md k) k.1.2 cmd) eqn:eo.
    + (* today's capture sort check passes: the copy keeps the container's sort *)
      rw (mvp_key_sort_id _ _ _ _ _ _ _ eo).
      have hcsorts : Forall (fun a => constructor_arg_smaller (PCUICLookup.global_ext_constraints Σ) a bc.(ind_sort)@[k.1.2])
        (List.rev (map nb_sort (mvp_key_caps D kn target md k))).
      { apply Forall_forall. intros a ha. apply in_rev, in_map_iff in ha. destruct ha as [nb [<- hnb]].
        apply (mvp_cap_sort_okb_smaller _ _ _ hnp').
        exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) eo bc (nth_error_In _ _ hb)) nb hnb). }
      have hinst := mvp_check_ind_sorts_inst (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := gcc)) Σ0 _ _ k.1.2 _ _ [] _ _ Finite _ wk hmono hnp (ind_sorts ob).
      have [l' el'] : { l' | bc.(ind_sort)@[k.1.2] = sType l' }.
      { move: hnp. destruct (ind_sort bc) as [| |l0]; try discriminate. intros _. now eexists. }
      rw el' in hinst, hcsorts |- *.
      apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ (sType l') (sType l') eq_refl eq_refl hinst).
      rw map_map. apply Forall_map. apply Forall_forall. intros c hc.
      apply (mvp_copy_universes_smaller_id _ D kn target md k cmd c _ eo (hupk c hc)); [|exact hcsorts].
      destruct hinst as [_ [hs]]. cbn in hs. rw (on_ind_body_cunivs _ _ _ _ _ ob hnd) in hs.
      exact (proj1 (Forall_forall _ _) hs _
        (in_map (map (subst_instance k.1.2)) _ _ (in_map (fun c => map decl_sort (cstr_args c)) _ _ hc))).
    + (* otherwise the copy lives at the least upper bound of the container
         sort and of the capture sorts *)
      have hro := proj1 (mvp_containers_orderb_spec D kn target md) (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ hord)))) k cmd hk hcm.
      have hinst := mvp_check_ind_sorts_inst (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := gcc)) Σ0 _ _ k.1.2 _ _ [] _ _ Finite _ wk hmono hnp (ind_sorts ob).
      have [l' el'] : { l' | bc.(ind_sort)@[k.1.2] = sType l' }.
      { move: hnp. destruct (ind_sort bc) as [| |l0]; try discriminate. intros _. now eexists. }
      rw /mvp_key_sort /mvp_cap_sort eo. rw el' in hinst |- *.
      have hp' : Sort.is_propositional (mvp_sort_lift (mvp_key_caps D kn target md k) (sType l')) = false
        by rw mvp_sort_lift_univ.
      apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ (sType l') _ eq_refl hp' hinst).
      rw map_map. apply Forall_map. apply Forall_forall. intros c hc.
      apply (mvp_copy_universes_smaller _ D kn target md k cmd bc c l' hro (nth_error_In _ _ hb) hc eo (hupk c hc)).
      destruct hinst as [_ [hs]]. cbn in hs. rw (on_ind_body_cunivs _ _ _ _ _ ob hnd) in hs.
      exact (proj1 (Forall_forall _ _) hs _
        (in_map (map (subst_instance k.1.2)) _ _ (in_map (fun c => map decl_sort (cstr_args c)) _ _ hc))).
  - have hr' := ind_relevance_compat ob. cbn [mvp_copy_body nbv_sort nbv_relevance].
    rw /mvp_key_sort mvp_cap_sort_relevance.
    move: hr'. now destruct (ind_sort bc).
  - apply forall_nth_error_All. intros j c hj. cbn in hj. rw nth_error_map in hj.
    destruct (nth_error bc.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (mvp_copy_ncc_indices Σ0 kn target md wfΣ0 hud fkn ftg onI hsrc hblk hpa hidxc mvp_target_arities_wf_pc hord
      hcopy hs2 k cmd b0 bc j c' hk hcm hb hc).
Qed.
Lemma mvp_bodies_check : Alli (nested_body_check Σ kn target mt o (mvp_params md)) 0
  (mvp_originals D kn target md ++ mvp_copies D kn target md).
Proof.
  apply forall_nth_error_Alli. intros r view hr. cbn [Nat.add].
  destruct (lt_dec r o) as [lt|ge].
  - rw nth_error_app_lt // in hr. rw /mvp_originals nth_error_map in hr.
    destruct (nth_error md.(ind_bodies) r) as [b|] eqn:hb; [|discriminate]. injection hr as <-.
    exact (mvp_original_body_check r b hb).
  - rw nth_error_app_ge in hr; [lia|]. rw /mvp_copies in hr.
    destruct (mvp_copies_in_inv _ _ _ _ _ _ _ (mvp_dedup_nodup _) hr) as (k & cmd & b0 & bc & [hin [hc [hb [er ev]]]]).
    subst view.
    have -> : r = #|md.(ind_bodies)| + (mvp_base D kn target md k + b0).
    { rw /mvp_base -er. move: ge. rw /o mvp_originals_length. lia. }
    exact (mvp_copy_body_check k cmd b0 bc hin hc hb).
Qed.

Lemma mvp_params_valid : nested_binders_valid kn target [] (mvp_params md).
Proof.
  apply nested_binders_valid_of. intros n b hn. cbn.
  rw /mvp_params -map_rev nth_error_map in hn.
  destruct (nth_error (List.rev md.(ind_params)) n) as [d|] eqn:hd; [|discriminate]. injection hn as <-. cbn.
  have hcl := closed_ctx_rev_nth _ _ _ (mvp_params_closed Σ0 kn md wfΣ0 onI) hd.
  have hin : In d md.(ind_params) by (apply In_rev; exact (nth_error_In _ _ hd)).
  have hfix : nested_map_names (mvp_swap kn target) d.(decl_type) = d.(decl_type).
  { have e := mvp_params_fixed Σ0 kn target md wfΣ0 fkn ftg onI.
    clear -e hin. induction (ind_params md) as [|d' Γ IH]; [destruct hin|].
    cbn in e. injection e as e1 e2. destruct hin as [<-|hin]; [|exact (IH hin e2)].
    destruct d' as [na bo ty srt]; cbn in *. now injection e1. }
  move: hcl. rw /test_decl. destruct d as [na [bo|] ty srt]; cbn in *.
  - exfalso. move: (proj1 (forallb_forall _ _) hpa _ hin). discriminate.
  - move=> hcl. rw hcl /=. apply/andP; split.
    + apply (no_ind_occ_of_fixed (mvp_swap kn target)); [exact hfix|]. rw /mvp_swap eqb_refl. now intros ->.
    + apply (no_ind_occ_of_fixed (mvp_swap kn target)); [exact hfix|]. rw /mvp_swap.
      destruct (eqb_spec target kn) as [->|]; [congruence|]. rw eqb_refl. exact ne.
Qed.

Lemma mvp_params_typed : nested_binders_typed Σ [] (mvp_params md).
Proof. apply nested_binders_typed_of_wf_local. rw app_nil_r (mvp_params_context md hpa). exact (onParams onI). Qed.
End Env.

(** ** The end-to-end compiled target (step (b4))

    From the source [on_inductive] and the decidable MVP restrictions
    only: the compiled block extends the environment well-formedly and is
    a plain supported declaration. No typing premise on the compiled
    target is left to the caller. *)

(** The source block typed at any stable criterion that accepts what the
    production one accepts; the compiled target is checked at production
    (ruling 5: the normalizing gate arm calls this at a trivial
    criterion). *)
Theorem mvp_compiled_target_environment_gen {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable} {wd : bool}
  univs retro rest kn target md {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf} :
  let Σ0 := mk_global_env univs rest retro in
  let mt := mvp_compile rest kn target md in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  on_udecl univs md.(ind_universes) ->
  fresh_global kn rest -> fresh_global target rest -> kn <> target ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  mvp_source_okb md -> mvp_block_okb md -> forallb is_assumption md.(ind_params) ->
  mvp_indexed_capb rest kn target md ->
  mvp_fields_okb rest kn target md -> mvp_copies_validb rest kn target md ->
  mvp_order_capb rest kn target md -> mvp_copy_sorts_okb rest kn target md -> mvp_copy_capb rest kn target md ->
  mvp_deps_gokb wd rest kn target md -> mvp_s2_keys_okb rest kn target md = true ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((target, InductiveDecl mt) :: rest) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) target mt ×
   (supported_decl target mt /\ plain_decl target mt) ×
   forall sel, iblock_shape mt sel).
Proof.
  intros Σ0 mt wfp acc hud fkn ftg ne onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2.
  have hidxa := mvp_indexed_capb_asmb _ _ _ _ hidx.
  apply (nested_compiled_target_environment_unstaged univs retro rest kn target md.(ind_universes) (mvp_params md)
    (mvp_originals (hxf:=hxf) rest kn target md) (mvp_copies (hxf:=hxf) rest kn target md)); [exact wfp|exact ftg|exact hud|..].
  - eapply mvp_params_valid; eassumption.
  - eapply mvp_params_typed; eassumption.
  - eapply mvp_bodies_check; eassumption.
  - exact (mvp_compile_itargetb rest kn target md hsrc hdeps hfo hcopy).
Qed.

Theorem mvp_compiled_target_environment {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {wd : bool}
  univs retro rest kn target md {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf} :
  let Σ0 := mk_global_env univs rest retro in
  let mt := mvp_compile rest kn target md in
  wf Σ0 -> on_udecl univs md.(ind_universes) ->
  fresh_global kn rest -> fresh_global target rest -> kn <> target ->
  on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  mvp_source_okb md -> mvp_block_okb md -> forallb is_assumption md.(ind_params) ->
  mvp_indexed_capb rest kn target md ->
  mvp_fields_okb rest kn target md -> mvp_copies_validb rest kn target md ->
  mvp_order_capb rest kn target md -> mvp_copy_sorts_okb rest kn target md -> mvp_copy_capb rest kn target md ->
  mvp_deps_gokb wd rest kn target md -> mvp_s2_keys_okb rest kn target md = true ->
  wf (mk_global_env univs ((target, InductiveDecl mt) :: rest) retro) ×
  (on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) target mt ×
   (supported_decl target mt /\ plain_decl target mt) ×
   forall sel, iblock_shape mt sel).
Proof.
  intros Σ0 mt wfΣ0 hud fkn ftg ne onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2.
  exact (mvp_compiled_target_environment_gen (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := gcc))
    univs retro rest kn target md wfΣ0 (fun _ _ _ h => h) hud fkn ftg ne onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2).
Qed.

(** ** The end-to-end target model for an MVP-restricted nested block *)


End WithOrc1.
Module MvpCompiledTargetModel (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import T := NestedSupportedTarget.NestedSupportedTargetModel Z C.

Theorem mvp_compiled_target_model {cf : checker_flags} {orc : mvp_orc} {wd : bool} univs retro rest kn target md
  {hup : mvp_up_sound univs.2} :
  let Σ0 := mk_global_env univs rest retro in
  let mt := mvp_compile rest kn target md in
  wf Σ0 -> env_model Σ0 -> on_udecl univs md.(ind_universes) ->
  fresh_global kn rest -> fresh_global target rest -> kn <> target ->
  on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  mvp_source_okb md -> mvp_block_okb md -> forallb is_assumption md.(ind_params) ->
  mvp_indexed_capb rest kn target md ->
  mvp_fields_okb rest kn target md -> mvp_copies_validb rest kn target md ->
  mvp_order_capb rest kn target md -> mvp_copy_sorts_okb rest kn target md -> mvp_copy_capb rest kn target md ->
  mvp_deps_gokb wd rest kn target md ->
  wf (mk_global_env univs ((target, InductiveDecl mt) :: rest) retro) ×
  env_model (mk_global_env univs ((target, InductiveDecl mt) :: rest) retro).
Proof.
  intros Σ0 mt wfΣ0 model hud fkn ftg ne onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps.
  (* Run 30: the switch is off at [mvp_hx_off], the S2 check is [true] *)
  have hs2 : mvp_s2_keys_okb (orc:=orc) (hxf:=mvp_hx_off) rest kn target md = true := eq_refl.
  have hidxa := mvp_indexed_capb_asmb (hxf:=mvp_hx_off) _ _ _ _ hidx.
  apply (nested_compiled_target_model_unstaged univs retro rest kn target md.(ind_universes) (mvp_params md)
    (mvp_originals (hxf:=mvp_hx_off) rest kn target md) (mvp_copies (hxf:=mvp_hx_off) rest kn target md)); [exact wfΣ0|exact model|exact ftg|exact hud|..].
  - eapply (mvp_params_valid (hxf:=mvp_hx_off) (pc := pcuic_positivity_criterion) Σ0 kn target md wfΣ0 (fun _ _ _ h => h)); eassumption.
  - eapply mvp_params_typed; eassumption.
  - eapply (mvp_bodies_check (hxf:=mvp_hx_off) (gcc := structural_guard_checker_correct)
      (mvp_pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := structural_guard_checker_correct))
      Σ0 kn target md wfΣ0 (fun _ _ _ h => h)); eassumption.
  - exact (mvp_compile_itargetb rest kn target md hsrc hdeps hfo hcopy).
Qed.
End MvpCompiledTargetModel.
