(* Distributed under the terms of the MIT license. *)
(** Generic realization of first-order containers at a completed target
    (milestone M5).

    A *first-order container* is an ordinary (possibly mutual) inductive
    block with [n] uniform parameters, all assumptions of sort [Type0], no
    indices, informative bodies and non-dependent constructor fields, each
    field being either a parameter or a recursive occurrence of one of the
    block's bodies at exactly the block's parameters
    ([container_source_shape]).  This generalizes the one-parameter,
    one-body templates of [ModelNestedPolynomialRealization.v] to arbitrary
    arity and mutual container blocks.

    - [container_original_fixed_point]: the original container's semantics,
      at small parameters, is the joint least fixed point of its constructor
      algebra over (body, value) ([em_ind] gives closure, [em_rec] gives
      leastness).
    - [completed_container_copy]: in an actual completed finite target, a
      copy of the container (one family per body, parameters sent to
      arbitrary non-copy families) is the same least fixed point, the
      parameter families being frozen at completed membership.
    - [completed_container_realization]: hence the original container
      evaluated at the completed parameter families **equals** the copy.
      The container is only evaluated at completed families (route M0).
    - [completed_container_small]: so the original container at completed
      arguments is small. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint NestedFiniteTarget ModelNestedPolynomialRealization.
(** N-ary generalization of [ModelNestedFinitePair.v] (milestone M5).

    In an actual completed finite target, one [main] family and an arbitrary
    selection [copies] of other families (finitely many, e.g. given by a list
    [nth]-indexed copies, see [finite_copy_list]) are decomposed into the
    nested least fixed point of [NestedFixedPoint]: the copies form one joint
    least fixed point on [nat * ZFSet] (family index, value), every other
    family is frozen at its completed membership.  Both the nested
    fixed-point equation of the main family and the copy fixed points at the
    completed main family are derived from ordinary constructor closure and
    target induction; nothing is supplied as a realization premise. *)
Import MetaRocq.SetModel.Nested.ModelNestedPolynomialRealization.ModelNestedFinitePair.
Module ModelNestedFiniteFamily (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedFinitePair.ModelNestedFinitePair Z C.
Import L.
Set Default Goal Selector "!".

(** The selection of the families listed in [copies] ([nth]-indexed). *)
Definition finite_copy_list (copies : list nat) (j : nat) : bool := existsb (Nat.eqb j) copies.
Lemma finite_copy_list_nth copies b j : nth_error copies b = Some j -> finite_copy_list copies j = true.
Proof.
 intro found. apply existsb_exists. exists j. split; [exact (nth_error_In _ _ found)|apply Nat.eqb_refl].
Qed.
Lemma finite_copy_list_spec copies j : finite_copy_list copies j = true -> In j copies.
Proof. intro chosen. apply existsb_exists in chosen as [i [inside same]]. apply Nat.eqb_eq in same. now subst i. Qed.

Section Family.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 target families (declared : declared_minductive Σ target (finite_target target families))
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx)))
 (main : nat) (copies : nat -> bool) (main_free : copies main = false).
Let completed := finite_completed Σ target v.
Definition finite_family_members (X : nested_pred ZFSet) (Y : nested_pred (nat * ZFSet)) j a :=
 if Nat.eqb j main then X a else if copies j then Y (j,a) else a ∈ completed j.
Definition finite_family_main X Y := finite_algebra families (finite_family_members X Y) main.
Definition finite_family_copy X Y (ja : nat * ZFSet) :=
 if copies ja.1 then finite_algebra families (finite_family_members X Y) ja.1 ja.2 else FalseS.
Lemma finite_family_members_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 forall j, nested_le (finite_family_members X Y j) (finite_family_members X' Y' j).
Proof. intros hx hy j a. unfold finite_family_members. destruct (Nat.eqb j main); [apply hx|].
 destruct (copies j); [apply hy|exact (fun h => h)]. Qed.
Lemma finite_family_main_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (finite_family_main X Y) (finite_family_main X' Y').
Proof. intros hx hy x step. refine (finite_algebra_mono families _ _ _ _ x step). now apply finite_family_members_mono. Qed.
Lemma finite_family_copy_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (finite_family_copy X Y) (finite_family_copy X' Y').
Proof.
 intros hx hy [j x] step. unfold finite_family_copy in *; cbn in *. destruct (copies j); [|exact step].
 refine (finite_algebra_mono families _ _ _ _ x step). now apply finite_family_members_mono.
Qed.
Let mono_main := finite_family_main_mono.
Let mono_copy := finite_family_copy_mono.
Lemma finite_family_included : forall ix,
 mutual_carrier finite_family_main finite_family_copy ix ->
 match ix with inl a => a ∈ completed main
 | inr ja => ja.2 ∈ completed ja.1 end.
Proof.
 apply nested_lfp_least. intros [a|[j a]] step.
 - apply (finite_completed_closed Σ modeled target families declared v valid).
   refine (finite_algebra_mono families _ _ _ _ a step).
   intros i x; unfold finite_family_members; destruct (Nat.eqb_spec i main); [subst i; exact (fun h => h)|].
   destruct (copies i); exact (fun h => h).
 - cbn in step. unfold finite_family_copy in step; cbn in step. destruct (copies j); [|destruct step].
   apply (finite_completed_closed Σ modeled target families declared v valid).
   refine (finite_algebra_mono families _ _ _ _ a step).
   intros i x; unfold finite_family_members; destruct (Nat.eqb_spec i main); [subst i; exact (fun h => h)|].
   destruct (copies i); exact (fun h => h).
Qed.
Lemma finite_family_completed : forall j a, a ∈ completed j ->
 finite_family_members (mutual_main finite_family_main finite_family_copy)
   (mutual_container finite_family_main finite_family_copy) j a.
Proof.
 apply (finite_completed_induction Σ modeled target families declared v).
 intros j a step. unfold finite_family_members at 1.
 destruct (Nat.eqb_spec j main) as [same|other]; [subst j|].
 - exact (nested_lfp_closed _ (mutual_operator_mono _ _ mono_main mono_copy) (inl a) step).
 - destruct (copies j) eqn:chosen.
   + apply (nested_lfp_closed _ (mutual_operator_mono _ _ mono_main mono_copy) (inr (j,a))).
     cbn. unfold finite_family_copy; cbn. rw chosen. exact step.
   + apply (finite_completed_closed Σ modeled target families declared v valid).
     refine (finite_algebra_mono families _ _ _ j a step). intros i x.
     unfold finite_family_members. destruct (Nat.eqb_spec i main); [subst i; apply (finite_family_included (inl x))|].
     destruct (copies i); [apply (finite_family_included (inr (i,x)))|exact (fun h => h)].
Qed.
Theorem finite_family_main_exact a : a ∈ completed main ↔
 mutual_main finite_family_main finite_family_copy a.
Proof.
 split; [|apply (finite_family_included (inl a))]. intro member.
 have result := finite_family_completed main a member.
 unfold finite_family_members in result. now rw Nat.eqb_refl in result.
Qed.
Theorem finite_family_copy_exact j a : copies j = true -> a ∈ completed j ↔
 mutual_container finite_family_main finite_family_copy (j,a).
Proof.
 intro chosen. split; [|apply (finite_family_included (inr (j,a)))]. intro member.
 have result := finite_family_completed j a member.
 unfold finite_family_members in result. destruct (Nat.eqb_spec j main) as [same|_].
 - subst j. rw main_free in chosen. discriminate chosen.
 - now rw chosen in result.
Qed.
(** The nested fixed-point equation of the main family. *)
Theorem finite_family_nested_main a : a ∈ completed main ↔
 nested_main finite_family_main finite_family_copy a.
Proof.
 have same := nested_mutual_main finite_family_main finite_family_copy mono_main mono_copy a.
 split; intro member.
 - exact (sndS same (fstS (finite_family_main_exact a) member)).
 - exact (sndS (finite_family_main_exact a) (fstS same member)).
Qed.
(** The joint copy fixed point at the completed main family. *)
Theorem finite_family_at_completed j a : copies j = true -> a ∈ completed j ↔
 nested_lfp (finite_family_copy (fun x => x ∈ completed main)) (j,a).
Proof.
 intro chosen.
 have same := mutual_container_at_completed_main finite_family_main finite_family_copy mono_main mono_copy (j,a).
 assert (copy_mono : forall X, nested_mono (finite_family_copy X)).
 { intros X P Q grow. apply finite_family_copy_mono; [exact (fun _ h => h)|exact grow]. }
 split.
 - intro member. have least := sndS same (fstS (finite_family_copy_exact j a chosen) member).
   apply (least _). intros x step. apply (nested_lfp_closed _ (copy_mono _)).
   refine (finite_family_copy_mono _ _ _ _ _ (fun _ h => h) x step).
   intros y inside. exact (sndS (finite_family_main_exact y) inside).
 - intro member. apply (sndS (finite_family_copy_exact j a chosen)), (fstS same).
   apply (member _). intros x step. apply (nested_lfp_closed _ (copy_mono _)).
   refine (finite_family_copy_mono _ _ _ _ _ (fun _ h => h) x step).
   intros y inside. exact (fstS (finite_family_main_exact y) inside).
Qed.
(** Nested induction for the main family: a predicate closed under the main
    algebra, the copies being their joint least fixed point at the predicate. *)
Theorem finite_family_nested_induction (P : nested_pred ZFSet) :
 nested_le (nested_operator finite_family_main finite_family_copy P) P ->
 forall a, a ∈ completed main -> P a.
Proof. intros closed a member. exact (fstS (finite_family_nested_main a) member P closed). Qed.
End Family.

(** [nth]-indexed copies. *)
Section Listed.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 target families (declared : declared_minductive Σ target (finite_target target families))
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx)))
 (main : nat) (copies : list nat) (main_free : ~ In main copies).
Lemma finite_copy_list_main_free : finite_copy_list copies main = false.
Proof.
 destruct (finite_copy_list copies main) eqn:chosen; [|reflexivity].
 destruct (main_free (finite_copy_list_spec _ _ chosen)).
Qed.
Theorem finite_family_list_nested_main a : a ∈ finite_completed Σ target v main ↔
 nested_main (finite_family_main Σ target families v main (finite_copy_list copies))
   (finite_family_copy Σ target families v main (finite_copy_list copies)) a.
Proof. exact (finite_family_nested_main Σ modeled target families declared v valid main _ a). Qed.
Theorem finite_family_list_at_completed b j a : nth_error copies b = Some j ->
 a ∈ finite_completed Σ target v j ↔
 nested_lfp (finite_family_copy Σ target families v main (finite_copy_list copies)
   (fun x => x ∈ finite_completed Σ target v main)) (j,a).
Proof.
 intro found. exact (finite_family_at_completed Σ modeled target families declared v valid main _
   finite_copy_list_main_free j a (finite_copy_list_nth _ _ _ found)).
Qed.
End Listed.

(** The pair decomposition is the instance [copies := Nat.eqb copy]. *)
Section PairInstance.
Context {cf : checker_flags} (Σ : global_env) (target : kername) (families : list finite_family) (v : valuation) (main copy : nat).
Lemma finite_family_pair_members X Y j a :
 finite_family_members Σ target v main (Nat.eqb copy) X Y j a ↔
 finite_pair_members Σ target v main copy X (fun b => Y (copy,b)) j a.
Proof.
 unfold finite_family_members,finite_pair_members. destruct (Nat.eqb j main); [split; exact (fun h => h)|].
 rw (Nat.eqb_sym copy j). destruct (Nat.eqb_spec j copy); [subst j|]; split; exact (fun h => h).
Qed.
Lemma finite_family_pair_main X Y x :
 finite_family_main Σ target families v main (Nat.eqb copy) X Y x ↔
 finite_pair_main Σ target families v main copy X (fun b => Y (copy,b)) x.
Proof.
 split; apply finite_algebra_mono; intros j a; apply finite_family_pair_members.
Qed.
Lemma finite_family_pair_copy X Y x :
 finite_family_copy Σ target families v main (Nat.eqb copy) X Y (copy,x) ↔
 finite_pair_copy Σ target families v main copy X (fun b => Y (copy,b)) x.
Proof.
 unfold finite_family_copy; cbn. rw Nat.eqb_refl.
 split; apply finite_algebra_mono; intros j a; apply finite_family_pair_members.
Qed.
End PairInstance.

Theorem finite_family_pair_nested_main {cf : checker_flags} Σ (modeled : env_model Σ) target families
 (declared : declared_minductive Σ target (finite_target target families)) v
 (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))) main copy (different : main <> copy) a :
 nested_main (finite_family_main Σ target families v main (Nat.eqb copy))
   (finite_family_copy Σ target families v main (Nat.eqb copy)) a ↔
 nested_main (finite_pair_main Σ target families v main copy) (finite_pair_copy Σ target families v main copy) a.
Proof.
 have family := finite_family_nested_main Σ modeled target families declared v valid main (Nat.eqb copy) a.
 have pair := finite_pair_nested_main Σ modeled target families declared v valid main copy a.
 split; intro member; [exact (fstS pair (sndS family member))|exact (fstS family (sndS pair member))].
Qed.

(** Smallness: every family of an actual completed finite target, in
    particular the main family and each copy, belongs to the universe at
    the target's declared sort [Type0]. *)
Theorem finite_family_main_small {cf : checker_flags} Σ (wellformed : wf Σ) (modeled : env_model Σ)
 target families (declared : declared_minductive Σ target (finite_target target families))
 main b (found : nth_error families main = Some b) v
 (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))) :
 finite_completed Σ target v main ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0).
Proof. exact (finite_completed_family_small Σ wellformed modeled target families declared main b found v valid). Qed.
End ModelNestedFiniteFamily.

Module ModelNestedContainerRealization (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedFiniteFamily Z C.
Import L.
Set Default Goal Selector "!".

(** ** Syntax *)

(** A field is the [p]-th parameter (outermost first) or the [b]-th body of
    the block, applied to the block's parameters. *)
Inductive container_ref := cr_param (p : nat) | cr_self (b : nat).
Record container_field := { cfd_name : aname; cfd_sort : sort; cfd_ref : container_ref }.
Definition container_ref_ok (n m : nat) (r : container_ref) : bool :=
 match r with cr_param p => p <? n | cr_self b => b <? m end.
(** [templates]: for each body, for each constructor, its fields. *)
Definition container_templates_ok n (templates : list (list (list container_field))) : bool :=
 forallb (forallb (forallb (fun f => container_ref_ok n #|templates| f.(cfd_ref)))) templates.

Definition container_args (n depth : nat) : list term := map (fun p => tRel (depth + (n - S p))) (seq 0 n).
Definition container_field_type kn n depth r : term :=
 match r with
 | cr_param p => tRel (depth + (n - S p))
 | cr_self b => tInd (mkInd kn b) [] (container_args n depth)
 end.
Fixpoint container_source_context kn n (fields : list container_field) depth : context :=
 match fields with
 | [] => []
 | f::rest => vass f.(cfd_name) f.(cfd_sort) (container_field_type kn n depth f.(cfd_ref)) ::
    container_source_context kn n rest (S depth)
 end.
Lemma container_context_length kn n fields : forall depth, #|container_source_context kn n fields depth| = #|fields|.
Proof. induction fields; intro depth; cbn; [reflexivity|now rw IHfields]. Qed.
Lemma container_context_assumptions kn n fields : forall depth,
 context_assumptions (container_source_context kn n fields depth) = #|fields|.
Proof. induction fields; intro depth; cbn; [reflexivity|now rw IHfields]. Qed.
Lemma container_context_nth kn n fields q f : nth_error fields q = Some f -> forall depth,
 nth_error (container_source_context kn n fields depth) q =
 Some (vass f.(cfd_name) f.(cfd_sort) (container_field_type kn n (depth+q) f.(cfd_ref))).
Proof.
 induction fields as [|first rest IH] in q |- *; [destruct q; discriminate|].
 destruct q as [|q]; cbn; intros found depth.
 - inversion found; subst first. now rw Nat.add_0_r.
 - rw (IH q found (S depth)). now replace (S depth+q)%nat with (depth+S q)%nat by lia.
Qed.

Record container_source_shape (kn : kername) (md : mutual_inductive_body) templates := {
 css_count : md.(ind_npars) = #|md.(ind_params)|;
 css_parameters : Forall (fun d => d.(decl_body) = None /\ d.(decl_type) = tSort Sort.type0) md.(ind_params);
 css_universes : md.(ind_universes) = Monomorphic_ctx;
 css_refs : container_templates_ok md.(ind_npars) templates = true;
 css_bodies : All2 (fun body ctors =>
   (Sort.is_propositional body.(ind_sort) = false) *
   All2 (fun cd fields =>
     (cd.(cstr_args) = List.rev (container_source_context kn md.(ind_npars) fields 0)) *
     (cd.(cstr_indices) = [])) body.(ind_ctors) ctors)%type
   md.(ind_bodies) templates
}.

(** ** The constructor algebra *)

Definition container_values (A : nat -> nested_pred ZFSet) (P : nested_pred (nat * ZFSet))
 (fields : list container_field) (values : list ZFSet) :=
 #|values| ≡ #|fields| ∧ forall q f a,
 nth_error fields q = Some f -> nth_error values q = Some a ->
 match f.(cfd_ref) with cr_param p => A p a | cr_self b => P (b,a) end.
Definition container_operator (templates : list (list (list container_field))) A
 (P : nested_pred (nat * ZFSet)) (bx : nat * ZFSet) :=
 match nth_error templates bx.1 with
 | None => FalseS
 | Some ctors => exS nat (fun k => match nth_error ctors k with
   | None => FalseS
   | Some fields => exS (list ZFSet) (fun values =>
      container_values A P fields values ∧ bx.2 ≡ ⟨tag k;enc values⟩)
   end)
 end.
Definition container_params (As : list ZFSet) (p : nat) (a : ZFSet) := a ∈ nth p As ∅.
Lemma container_values_mono A A' P P' fields values :
 (forall p a, A p a -> A' p a) -> nested_le P P' ->
 container_values A P fields values -> container_values A' P' fields values.
Proof.
 intros parameters recursive [length each]. split; [exact length|]. intros q f a found value.
 have member := each q f a found value. destruct f.(cfd_ref); [apply parameters|apply recursive]; exact member.
Qed.
Lemma container_operator_mono templates A : nested_mono (container_operator templates A).
Proof.
 intros P Q grow [b x] step. unfold container_operator in *; cbn in *.
 destruct (nth_error templates b) as [ctors|]; [|exact step]. destruct step as [k step]. exists k.
 destruct (nth_error ctors k) as [fields|]; [|exact step].
 destruct step as [values [fit code]]. exists values. split; [|exact code].
 exact (container_values_mono _ _ _ _ _ _ (fun _ _ h => h) grow fit).
Qed.
(** Extensionality in the referenced parameters and bodies only. *)
Lemma container_field_ok n templates b ctors k fields q f :
 container_templates_ok n templates = true -> nth_error templates b = Some ctors ->
 nth_error ctors k = Some fields -> nth_error fields q = Some f ->
 container_ref_ok n #|templates| f.(cfd_ref) = true.
Proof.
 intros ok tb ck fq. unfold container_templates_ok in ok.
 rw forallb_forall in ok. have h := ok _ (nth_error_In _ _ tb).
 rw forallb_forall in h. have h' := h _ (nth_error_In _ _ ck).
 rw forallb_forall in h'. exact (h' _ (nth_error_In _ _ fq)).
Qed.
Lemma container_operator_ext n templates A A' P P' b x :
 container_templates_ok n templates = true ->
 (forall p a, p < n -> A p a -> A' p a) -> (forall b' a, b' < #|templates| -> P (b',a) -> P' (b',a)) ->
 container_operator templates A P (b,x) -> container_operator templates A' P' (b,x).
Proof.
 intros ok parameters recursive step. unfold container_operator in *; cbn in *.
 destruct (nth_error templates b) as [ctors|] eqn:tb; [|exact step]. destruct step as [k step]. exists k.
 destruct (nth_error ctors k) as [fields|] eqn:ck; [|exact step].
 destruct step as [values [[length each] code]]. exists values. split; [|exact code].
 split; [exact length|]. intros q f a fq value. have member := each q f a fq value.
 have fok := container_field_ok n templates b ctors k fields q f ok tb ck fq.
 destruct f.(cfd_ref) as [p|b']; cbn in fok.
 - apply parameters; [apply Nat.ltb_lt; exact fok|exact member].
 - apply recursive; [apply Nat.ltb_lt; exact fok|exact member].
Qed.
Lemma container_lfp_ext n templates A A' b x :
 container_templates_ok n templates = true -> (forall p a, p < n -> A p a -> A' p a) ->
 nested_lfp (container_operator templates A) (b,x) -> nested_lfp (container_operator templates A') (b,x).
Proof.
 intros ok parameters member. apply (member (fun bx => nested_lfp (container_operator templates A') bx)).
 intros [b' x'] step. apply (nested_lfp_closed _ (container_operator_mono templates A')).
 exact (container_operator_ext n templates A A' _ _ b' x' ok parameters (fun _ _ _ h => h) step).
Qed.

(** ** Helpers on telescopes *)

Lemma map_seq_nth (f : nat -> ZFSet) (l : list ZFSet) :
 (forall p, p < #|l| -> f p ≡ nth p l ∅) -> map f (seq 0 #|l|) ≡ l.
Proof.
 induction l as [|a l IH] in f |- *; intro pointwise; [reflexivity|].
 cbn [length seq map]. rw -seq_shift map_map.
 refine (fequal2 (fun x y => x :: y) (pointwise 0 ltac:(cbn; lia)) (IH (fun p => f (S p)) _)).
 intros p bound. exact (pointwise (S p) ltac:(cbn; lia)).
Qed.
Lemma forall_assumptions (Γ : context) :
 Forall (fun d => d.(decl_body) = None /\ d.(decl_type) = tSort Sort.type0) Γ -> assumption_context Γ.
Proof.
 induction 1 as [|[na [b|] ty s] Γ [body _] _ IH]; cbn in *; [constructor|discriminate|].
 exact (assumption_context_vass na s ty Γ IH).
Qed.
Lemma container_parameters_tsat g w (T : context) γ (As : list ZFSet) :
 Forall (fun d => d.(decl_body) = None /\ d.(decl_type) = tSort Sort.type0) T -> #|As| = #|T| ->
 (forall a, In a As -> a ∈ 𝕍 (lvl w Sort.type0)) -> tsat g w T γ As.
Proof.
 induction 1 as [|d T [body type] _ IH] in γ,As |- *; intros length small; [exact ttS|].
 destruct As as [|a As]; [discriminate length|]. cbn. rw body type. split.
 - exact (small a (or_introl eq_refl)).
 - apply IH; [cbn in length; lia|intros b inside; exact (small b (or_intror inside))].
Qed.

(** ** The original container *)

Section Original.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 kn md templates (shape : container_source_shape kn md templates)
 (declared : declared_minductive Σ kn md)
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))).
Let g := genv_of Σ.(declarations).
Let n := md.(ind_npars).
Let w := subst_instance_valuation [] v.
Definition container_original b As := g.(g_ind) (mkInd kn b) [] v As.
Definition container_source_lfp As := nested_lfp (container_operator templates (container_params As)).
Let original_members As (ba : nat * ZFSet) := ba.2 ∈ container_original ba.1 As.

Lemma container_penv As : #|As| = n -> forall p, p < n -> penv g w md As (n - S p) ≡ nth p As ∅.
Proof.
 intros length p bound. unfold penv,ptel.
 have count := css_count _ _ _ shape. fold n in count.
 refine (trans (tenv_assumption_context g w md.(ind_params) junk As
   (forall_assumptions _ (css_parameters _ _ _ shape)) ltac:(lia) (n - S p) ltac:(lia)) _).
 rw rev_nth; [lia|]. now replace (#|As| - S (n - S p)) with p by lia.
Qed.
Lemma container_args_interp E As depth : #|As| = n ->
 (forall p, p < n -> E (depth + (n - S p)) ≡ nth p As ∅) ->
 map (interp g w E) (container_args n depth) ≡ As.
Proof.
 intros length pointwise. unfold container_args. rw map_map. cbn.
 rw -length. apply map_seq_nth. rw length. exact pointwise.
Qed.
Lemma container_field_domain E As depth r : #|As| = n -> container_ref_ok n #|templates| r = true ->
 (forall p, p < n -> E (depth + (n - S p)) ≡ nth p As ∅) ->
 interp g w E (container_field_type kn n depth r) ≡
 match r with cr_param p => nth p As ∅ | cr_self b => container_original b As end.
Proof.
 intros length ok pointwise. destruct r as [p|b]; cbn in ok |- *.
 - apply pointwise. apply Nat.ltb_lt. exact ok.
 - refine (trans (fequal (fun l => g.(g_ind) (mkInd kn b) [] w l) (container_args_interp E As depth length pointwise)) _).
   apply finite_empty_instance_stable, genv_of_ok.
Qed.
Lemma container_source_tsat E As fields values : #|As| = n ->
 forallb (fun f => container_ref_ok n #|templates| f.(cfd_ref)) fields = true -> forall depth,
 (forall p, p < n -> E (depth + (n - S p)) ≡ nth p As ∅) ->
 (#|values| ≡ #|fields| ∧ tsat g w (container_source_context kn n fields depth) E values) ↔
 container_values (container_params As) (original_members As) fields values.
Proof.
 intro length. induction fields as [|f rest IH] in E,values |- *; intros ok depth pointwise.
 - split; intros [size fit]; split; try exact size.
   + intros q f a found. destruct q; discriminate.
   + constructor.
 - cbn in ok. apply andb_true_iff in ok as [fok rok].
   destruct values as [|a values]; [split; intros [size fit]; destruct (eqS_S_0 _ (sym size))|].
   have domain := container_field_domain E As depth f.(cfd_ref) length fok pointwise.
   split.
   + intros [size [inside tail]]. split; [exact size|]. intros [|q] f' a' found value.
     * inversion found; inversion value; subst f' a'.
       have member := transpS (fun X => a ∈ X) domain inside. destruct f.(cfd_ref); exact member.
     * destruct (fstS (IH (scons a E) values rok (S depth) pointwise) (mkAndS (fequal Nat.pred size) tail)) as [_ each].
       exact (each q f' a' found value).
   + intros [size each]. split; [exact size|]. split.
     * apply (transpS (fun X => a ∈ X) (sym domain)). have member := each 0 f a eq_refl eq_refl.
       destruct f.(cfd_ref); exact member.
     * apply (sndS (IH (scons a E) values rok (S depth) pointwise)). split; [exact (fequal Nat.pred size)|].
       intros q f' a' found value. exact (each (S q) f' a' found value).
Qed.
Lemma container_tenv_field E fields values q f a :
 nth_error fields q = Some f -> nth_error values q = Some a -> forall depth,
 tenv g w (container_source_context kn n fields depth) E values (#|fields| - S q) ≡ a.
Proof.
 induction fields as [|first rest IH] in E,values,q |- *; [destruct q; discriminate|].
 destruct values as [|b values]; [destruct q; discriminate|].
 destruct q as [|q]; cbn; intros found value depth.
 - inversion value; subst b.
   replace (S #|rest| - 1) with (#|container_source_context kn n rest (S depth)| + 0) by (rw container_context_length; lia).
   exact (tenv_shift g w _ (scons a E) values 0).
 - exact (IH (scons b E) values q found value (S depth)).
Qed.
Lemma container_lookup b body ctors k cd fields :
 nth_error md.(ind_bodies) b = Some body -> nth_error templates b = Some ctors ->
 nth_error body.(ind_ctors) k = Some cd -> nth_error ctors k = Some fields ->
 (Sort.is_propositional body.(ind_sort) = false) *
 (cd.(cstr_args) = List.rev (container_source_context kn n fields 0)) * (cd.(cstr_indices) = []) *
 (forallb (fun f => container_ref_ok n #|templates| f.(cfd_ref)) fields = true).
Proof.
 intros bfound tb cfound ck.
 have [informative all] := All2_nth_error _ _ _ (css_bodies _ _ _ shape) bfound tb.
 have [args results] := All2_nth_error _ _ _ all cfound ck.
 split; [split; [split; [exact informative|exact args]|exact results]|].
 apply forallb_forall. intros f inside. destruct (In_nth_error _ _ inside) as [q fq].
 exact (container_field_ok n templates b ctors k fields q f (css_refs _ _ _ shape) tb ck fq).
Qed.
Lemma container_source_fits As b body ctors k cd fields values indices : #|As| = n ->
 nth_error md.(ind_bodies) b = Some body -> nth_error templates b = Some ctors ->
 nth_error body.(ind_ctors) k = Some cd -> nth_error ctors k = Some fields ->
 ctor_fits g w md body As indices k values ↔
 (container_values (container_params As) (original_members As) fields values ∧ (nil : list ZFSet) ≡ indices).
Proof.
 intros length bfound tb cfound ck.
 destruct (container_lookup b body ctors k cd fields bfound tb cfound ck) as [[[_ args] results] ok].
 unfold ctor_fits. rw cfound.
 unfold ctel,cindices. rw args results List.rev_involutive context_assumptions_rev container_context_assumptions.
 cbn [map].
 have tsat_eq := container_source_tsat (penv g w md As) As fields values length ok 0 (container_penv As length).
 split.
 - intros [size [fit result]]. split; [|exact result]. exact (fstS tsat_eq (mkAndS size fit)).
 - intros [fit result]. destruct (sndS tsat_eq fit) as [size tfit].
   split; [exact size|]. split; [exact tfit|exact result].
Qed.
Lemma container_original_closed As : #|As| = n -> (forall a, In a As -> a ∈ 𝕍 (lvl w Sort.type0)) ->
 forall bx, container_operator templates (container_params As) (original_members As) bx ->
 original_members As bx.
Proof.
 intros length small [b x] step. unfold container_operator in step; cbn in step |- *.
 destruct (nth_error templates b) as [ctors|] eqn:tb; [|destruct step].
 destruct step as [k step]. destruct (nth_error ctors k) as [fields|] eqn:ck; [|destruct step].
 destruct step as [values [fit code]].
 destruct (All2_nth_error_Some_r b ctors (css_bodies _ _ _ shape) tb) as [body [bfound [informative all]]].
 destruct (All2_nth_error_Some_r k fields all ck) as [cd [cfound _]].
 assert (inform : ind_informative body).
 { left. intro empty. rw empty nth_error_nil in cfound. discriminate. }
 assert (body_found : declared_inductive Σ (mkInd kn b) md body) by (split; [exact declared|exact bfound]).
 have count := css_count _ _ _ shape. fold n in count.
 assert (parameters : pars_fit g md w As).
 { split.
   - fold n. rw length Nat.leb_refl. exact ttS.
   - fold n. rw -length firstn_all. unfold ptel.
     apply container_parameters_tsat; [apply Forall_rev, (css_parameters _ _ _ shape)|rw ?length_rev ?List.length_rev; lia|exact small]. }
 assert (instance : consistent_instance_ext (Σ,Monomorphic_ctx) md.(ind_universes) []).
 { unfold consistent_instance_ext. rw (css_universes _ _ _ shape). reflexivity. }
 destruct (em_ind Σ modeled Monomorphic_ctx (mkInd kn b) md body [] v As body_found inform instance valid parameters) as [same].
 unfold container_original. apply (transpS (fun X => x ∈ X) (sym same)).
 assert (value : x ≡ ctor_sem md body k [] v (As ++ values)).
 { unfold ctor_sem,ctor_val. fold n. rw skipn_all_app_eq; [lia|]. rw informative. exact code. }
 apply (transpS (fun x => x ∈ ind_sem g md body [] v As) (sym value)).
 have intro := ind_sem_intro g md body k [] v As [] values ltac:(lia)
   (sndS (container_source_fits As b body ctors k cd fields values [] length bfound tb cfound ck) (mkAndS fit (eqS_refl _))).
 rw app_nil_r in intro. exact intro.
Qed.
Lemma container_source_recursion As j idecl ctors k cd fields values : #|As| = n ->
 nth_error md.(ind_bodies) j = Some idecl -> nth_error templates j = Some ctors ->
 nth_error idecl.(ind_ctors) k = Some cd -> nth_error ctors k = Some fields ->
 container_values (container_params As) (original_members As) fields values ->
 rec_ih g kn [] v w (fun j args x => container_source_lfp args (j,x)) cd
   (tenv g w (ctel cd) (penv g w md As) values) ->
 container_values (container_params As) (container_source_lfp As) fields values.
Proof.
 intros length bfound tb cfound ck [size each] ih.
 destruct (container_lookup j idecl ctors k cd fields bfound tb cfound ck) as [[[_ args] results] ok].
 unfold ctel in ih. rw args List.rev_involutive in ih.
 pose (E := tenv g w (container_source_context kn n fields 0) (penv g w md As) values).
 split; [exact size|]. intros q f a fq value.
 have member := each q f a fq value.
 destruct f.(cfd_ref) as [p|b] eqn:recursive; [exact member|].
 assert (bound : q < #|fields|) by (apply nth_error_Some; rw fq; discriminate).
 assert (lookup : nth_error (cstr_args cd) (#|fields| - S q) =
   Some (vass f.(cfd_name) f.(cfd_sort) (tInd (mkInd kn b) [] (container_args n q)))).
 { have forward := container_context_nth kn n fields q f fq 0.
   cbn in forward. rw recursive in forward.
   assert (bound_context : q < #|container_source_context kn n fields 0|) by (rw container_context_length; exact bound).
   rw (nth_error_rev _ _ bound_context) container_context_length in forward.
   rw args. exact forward. }
 assert (value_eq : E (#|fields| - S q) ≡ a).
 { exact (container_tenv_field (penv g w md As) fields values q f a fq value 0). }
 assert (args_eq : map (interp g w (fun i => E (S (#|fields| - S q) + i))) (container_args n q) ≡ As).
 { apply container_args_interp; [exact length|]. intros p pbound.
   unfold E. replace (S (#|fields| - S q) + (q + (n - S p)))%nat
     with (#|container_source_context kn n fields 0| + (n - S p))%nat by (rw container_context_length; lia).
   exact (trans (tenv_shift g w _ _ values (n - S p)) (container_penv As length p pbound)). }
 apply (transpS (fun x => container_source_lfp As (b,x)) value_eq).
 apply (transpS (fun l => container_source_lfp l (b,E (#|fields| - S q))) args_eq).
 refine (ih (#|fields| - S q) (vass f.(cfd_name) f.(cfd_sort) (tInd (mkInd kn b) [] (container_args n q)))
   [] (mkInd kn b) [] (container_args n q) sProp lookup eq_refl eq_refl eq_refl ∅ empty_in_oneS _).
 change (E (#|fields| - S q) ∈ g.(g_ind) (mkInd kn b) [] v
   (map (interp g w (fun i => E (S (#|fields| - S q) + i))) (container_args n q))).
 apply (transpS (fun l => E (#|fields| - S q) ∈ g.(g_ind) (mkInd kn b) [] v l) (sym args_eq)).
 exact (transpS (fun a => a ∈ container_original b As) (sym value_eq) member).
Qed.
(** Leastness holds at every argument list. *)
Theorem container_original_least As b x : x ∈ container_original b As -> container_source_lfp As (b,x).
Proof.
 assert (step : rec_step g kn md [] v (fun j args x => container_source_lfp args (j,x))).
 { intros j idecl k cd pv iv values bfound cfound count parameters fit ih.
   destruct (All2_nth_error_Some j idecl (css_bodies _ _ _ shape) bfound) as [ctors [tb [informative all]]].
   destruct (All2_nth_error_Some k cd all cfound) as [fields [ck _]].
   destruct (fstS (container_source_fits pv j idecl ctors k cd fields values iv count bfound tb cfound ck) fit)
     as [fields_fit result].
   apply (transpS (fun iv => container_source_lfp (pv ++ iv) (j, ctor_val idecl k values)) result).
   rw app_nil_r. apply (nested_lfp_closed _ (container_operator_mono templates (container_params pv))).
   unfold container_operator; cbn. rw tb. exists k. rw ck. exists values. split.
   - exact (container_source_recursion pv j idecl ctors k cd fields values count bfound tb cfound ck fields_fit ih).
   - unfold ctor_val. rw informative. reflexivity. }
 intro member.
 assert (size : #|([] : Instance.t)| = #|abstract_instance md.(ind_universes)|).
 { rw (css_universes _ _ _ shape). reflexivity. }
 destruct (em_rec Σ modeled kn md [] v (fun j args x => container_source_lfp args (j,x))
   declared size step b As x member) as [result]. exact result.
Qed.
Theorem container_original_fixed_point As b x : #|As| = n ->
 (forall a, In a As -> a ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0)) ->
 x ∈ container_original b As ↔ container_source_lfp As (b,x).
Proof.
 intros length small. split; [apply container_original_least|].
 intro least. exact (least (original_members As) (container_original_closed As length small) ).
Qed.
End Original.

(** ** The copy in a completed finite target *)

Definition container_target (params copies : list nat) (f : container_field) : nat :=
 match f.(cfd_ref) with cr_param p => nth p params 0 | cr_self b => nth b copies 0 end.
(** Body [b] of the container is copied as family [nth b copies], whose
    constructors have the container's fields (up to names) with parameters
    sent to the families [params]. *)
Definition container_copy_shape families templates params copies :=
 All2 (fun ctors j => sigT (fun family : finite_family => (nth_error families j = Some family) *
   (map (fun c => map snd c.2) family.(ff_constructors) = map (map (container_target params copies)) ctors)))%type
   templates copies.

Section Copy.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 target families (declared : declared_minductive Σ target (finite_target target families))
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx)))
 templates (params copies : list nat)
 (refs : container_templates_ok #|params| templates = true)
 (shape : container_copy_shape families templates params copies)
 (params_free : forallb (fun j => negb (finite_copy_list copies j)) params = true).
Let completed := finite_completed Σ target v.
Let selected := finite_copy_list copies.
Let A := container_params (map completed params).
Lemma container_copy_length : #|templates| = #|copies|.
Proof. exact (All2_length shape). Qed.
Lemma container_copy_nth b : b < #|templates| -> nth_error copies b = Some (nth b copies 0).
Proof. intro bound. apply nth_error_nth'. rw -container_copy_length. exact bound. Qed.
Lemma container_param_free p : p < #|params| -> selected (nth p params 0) = false.
Proof.
 intro bound. have free := params_free. apply forallb_forall with (x := nth p params 0) in free.
 - destruct (selected (nth p params 0)) eqn:chosen; [|reflexivity]. unfold selected in chosen.
   rw chosen in free. discriminate free.
 - apply nth_In. exact bound.
Qed.
Lemma container_param_member p a : p < #|params| -> A p a ↔ a ∈ completed (nth p params 0).
Proof.
 intro bound. unfold A,container_params. rw (nth_indep _ ∅ (completed 0)); [rw length_map; exact bound|].
 rw map_nth. split; exact (fun h => h).
Qed.
Lemma container_field_values P' (fields' : list finite_field) fields values :
 map snd fields' = map (container_target params copies) fields ->
 (forall q f, nth_error fields q = Some f -> container_ref_ok #|params| #|templates| f.(cfd_ref) = true) ->
 finite_field_values (fun i a => if finite_copy_list copies i then P' (i,a) else a ∈ completed i) fields' values ↔
 container_values A (fun ba => P' (nth ba.1 copies 0,ba.2)) fields values.
Proof.
 intros same ok.
 assert (count : #|fields'| = #|fields|) by (rw -(length_map snd fields') same length_map; reflexivity).
 assert (at_q : forall q, option_map snd (nth_error fields' q) = option_map (container_target params copies) (nth_error fields q)).
 { intro q. rw -!nth_error_map same. reflexivity. }
 unfold finite_field_values,container_values. rw count.
 split; intros [length each]; split; try exact length.
 - intros q f a fq value. specialize (at_q q). rw fq in at_q.
   destruct (nth_error fields' q) as [[na i]|] eqn:found; cbn in at_q; [|discriminate at_q].
   inversion at_q; subst i. have member := each q na _ a found value. have fok := ok q f fq.
   unfold container_target in member. destruct f.(cfd_ref) as [p|b']; cbn in fok, member.
   + apply Nat.ltb_lt in fok. apply (sndS (container_param_member p a fok)).
     have free := container_param_free p fok. unfold selected in free. rw free in member. exact member.
   + apply Nat.ltb_lt in fok. rw (finite_copy_list_nth _ _ _ (container_copy_nth b' fok)) in member. exact member.
 - intros q na i a found value. specialize (at_q q). rw found in at_q.
   destruct (nth_error fields q) as [f|] eqn:fq; cbn in at_q; [|discriminate at_q].
   inversion at_q; subst i. have member := each q f a fq value. have fok := ok q f fq.
   unfold container_target. destruct f.(cfd_ref) as [p|b']; cbn in fok, member |- *.
   + apply Nat.ltb_lt in fok. have free := container_param_free p fok. unfold selected in free. rw free.
     exact (fstS (container_param_member p a fok) member).
   + apply Nat.ltb_lt in fok. rw (finite_copy_list_nth _ _ _ (container_copy_nth b' fok)). exact member.
Qed.
Lemma container_selected_step P b ctors x : nth_error templates b = Some ctors ->
 finite_selected_operator Σ target families v selected P (nth b copies 0,x) ↔
 container_operator templates A (fun ba => P (nth ba.1 copies 0,ba.2)) (b,x).
Proof.
 intro tb. destruct (All2_nth_error_Some b ctors shape tb) as [j [cb [family [found ctors_eq]]]].
 rw (nth_error_nth _ _ _ cb).
 unfold finite_selected_operator; cbn. unfold selected. rw (finite_copy_list_nth _ _ _ cb).
 unfold finite_algebra. rw found. unfold container_operator; cbn. rw tb.
 assert (entries : forall k, option_map (fun c => map snd c.2) (nth_error family.(ff_constructors) k) =
   option_map (map (container_target params copies)) (nth_error ctors k)).
 { intro k. rw -!nth_error_map ctors_eq. reflexivity. }
 split; intros [k step]; exists k; specialize (entries k);
 destruct (nth_error family.(ff_constructors) k) as [[name fields']|] eqn:fk;
 destruct (nth_error ctors k) as [source|] eqn:ck; cbn in entries; try discriminate entries; try exact step.
 all: inversion entries as [same]; destruct step as [values [fit code]]; exists values; split; try exact code.
 all: have ok : forall q f, nth_error source q = Some f -> container_ref_ok #|params| #|templates| f.(cfd_ref) = true
   by (intros q f fq; exact (container_field_ok _ templates b ctors k source q f refs tb ck fq)).
 - exact (fstS (container_field_values P fields' source values same ok) fit).
 - exact (sndS (container_field_values P fields' source values same ok) fit).
Qed.
Theorem completed_container_copy b j x : nth_error copies b = Some j ->
 x ∈ completed j ↔ nested_lfp (container_operator templates A) (b,x).
Proof.
 intro cb.
 have bound : b < #|templates| by (rw container_copy_length; apply nth_error_Some; rw cb; discriminate).
 have jeq : j = nth b copies 0 by (rw (nth_error_nth _ _ _ cb)).
 subst j.
 have chosen := finite_copy_list_nth _ _ _ cb.
 have sel := finite_completed_selected Σ modeled target families declared v valid selected _ x chosen.
 split.
 - intro member. have least := fstS sel member.
   apply (least (fun jx => forall b', b' < #|templates| -> nth b' copies 0 = jx.1 ->
     nested_lfp (container_operator templates A) (b',jx.2))); [|exact bound|reflexivity].
   intros [i a] step b' bound' same. cbn in same. subst i.
   destruct (nth_error templates b') as [ctors|] eqn:tb; [|apply nth_error_None in tb; lia].
   apply (nested_lfp_closed _ (container_operator_mono templates A)).
   have converted := fstS (container_selected_step _ b' ctors a tb) step.
   refine (container_operator_ext #|params| templates A A _ _ b' a refs (fun _ _ _ h => h) _ converted).
   intros b'' a' bound'' h. exact (h b'' bound'' eq_refl).
 - intro least. apply (sndS sel).
   apply (least (fun ba => ba.1 < #|templates| -> nested_lfp (finite_selected_operator Σ target families v selected)
     (nth ba.1 copies 0,ba.2))); [|exact bound].
   intros [b' a] step bound'. cbn in bound' |- *.
   destruct (nth_error templates b') as [ctors|] eqn:tb; [|apply nth_error_None in tb; lia].
   apply (nested_lfp_closed _ (finite_selected_mono Σ target families v selected) (nth b' copies 0,a)).
   apply (sndS (container_selected_step _ b' ctors a tb)).
   refine (container_operator_ext #|params| templates A A _ _ b' a refs (fun _ _ _ h => h) _ step).
   intros b'' a' bound'' h. exact (h bound'').
Qed.
End Copy.

(** ** Realization *)

Section Realization.
Context {cf : checker_flags} (Σ : global_env) (wellformed : wf Σ) (modeled : env_model Σ)
 target families (target_declared : declared_minductive Σ target (finite_target target families))
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx)))
 kn md templates (source_shape : container_source_shape kn md templates)
 (source_declared : declared_minductive Σ kn md)
 (params copies : list nat) (params_length : #|params| = md.(ind_npars))
 (params_found : forallb (fun j => j <? #|families|) params = true)
 (copy_shape : container_copy_shape families templates params copies)
 (params_free : forallb (fun j => negb (finite_copy_list copies j)) params = true).
Let completed := finite_completed Σ target v.
Lemma completed_parameters_small : forall a, In a (map completed params) ->
 a ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0).
Proof.
 intros a inside. apply in_map_iff in inside as [j [same inside]]. subst a.
 apply forallb_forall with (x := j) in params_found; [|exact inside]. apply Nat.ltb_lt in params_found.
 destruct (nth_error families j) as [family|] eqn:found; [|apply nth_error_None in found; lia].
 exact (finite_completed_family_small Σ wellformed modeled target families target_declared j family found v valid).
Qed.
(** The original container evaluated at the completed parameter families is
    the copy, body by body. *)
Theorem completed_container_realization b j : nth_error copies b = Some j ->
 completed j ≡ container_original Σ kn v b (map completed params).
Proof.
 intro cb.
 have refs : container_templates_ok #|params| templates = true by (rw params_length; exact (css_refs _ _ _ source_shape)).
 assert (length : #|map completed params| = md.(ind_npars)) by (rw length_map; exact params_length).
 apply ZFext; intros x member.
 - apply (sndS (container_original_fixed_point Σ modeled kn md templates source_shape source_declared v valid
     (map completed params) b x length completed_parameters_small)).
   exact (fstS (completed_container_copy Σ modeled target families target_declared v valid templates params copies
     refs copy_shape params_free b j x cb) member).
 - apply (sndS (completed_container_copy Σ modeled target families target_declared v valid templates params copies
     refs copy_shape params_free b j x cb)).
   exact (fstS (container_original_fixed_point Σ modeled kn md templates source_shape source_declared v valid
     (map completed params) b x length completed_parameters_small) member).
Qed.
Theorem completed_container_small b : b < #|templates| ->
 container_original Σ kn v b (map completed params) ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0).
Proof.
 intro bound.
 destruct (nth_error copies b) as [j|] eqn:cb;
   [|apply nth_error_None in cb; rw -(All2_length copy_shape) in cb; lia].
 destruct (All2_nth_error_Some_r b j copy_shape cb) as [ctors [_ [family [found _]]]].
 apply (transpS (fun X => X ∈ _) (completed_container_realization b j cb)).
 exact (finite_completed_family_small Σ wellformed modeled target families target_declared j family found v valid).
Qed.
End Realization.
End ModelNestedContainerRealization.
