(** * The capture-stripping value translation τ (milestone G6b, option S1)

    With open key arguments (G6b) a copy of a container carries the captured
    constructor fields as leading fixed fields, so a value of the copy is
    [⟨tag k; enc (captures ++ fields)⟩] while the corresponding value of the
    container instance is [⟨tag k; enc fields⟩].  The compiled block and the
    container instance are therefore no longer the same sets, and the source
    inductive [mkInd kn i] cannot be read as the compiled original.

    Option S1 keeps the compiled block and its plain model and reads the
    source inductive as the image of the compiled family under a value
    translation τ which strips the capture fields inside copy values,
    recursively.  This file is the generic core of that translation, over an
    arbitrary block [md] at [kn] whose selected bodies are characterised by
    [iblock_operator] ([ModelNestedIndexedRealization.v]):

    - [tau_operator], [tau_rel]: τ as the least relation on
      (body, index values, compiled value, translated value).  A constructor
      value [⟨tag k; enc values⟩] of body [b] is related to
      [⟨tag k; enc (skipn (caps b) values')⟩] when the fields are related:
      fixed fields are equal, recursive fields are related recursively at
      their own body and index values, function fields are related pointwise
      in the same function space.  Later fields and index values are read in
      the environment of the compiled values.
    - [tau_domain]: the compiled side of a related pair is in the family.
    - [tau_functional]: τ is a partial function.
    - [tau_injective]: τ is injective on each fibre (body, index values),
      as soon as the index values determine the capture fields
      ([tau_capdet]; in a copy the captures are leading result indices).
    - [tau_total]: τ is defined on the whole family, for blocks without
      function fields into the block ([tau_nopib], a decidable restriction
      of the first version: it only concerns blocks with captures, which are
      rejected today).
    - [tau_refl], [tau_identity]: without captures τ is the identity (so the
      capture-free case agrees with the plain reading).
    - [tau_img], [tau_img_spec]: the image family, by replacement.

    No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd.

(** ** The decidable restriction of the first version: no function field
    into the block *)
Fixpoint tau_nopi_fieldsb (kn : kername) (sel : nat -> bool) (uv : Instance.t) (n q : nat) (T : context) : bool :=
 match T with
 | [] => true
 | d :: T =>
   match classify_ifield kn sel uv n q d.(decl_type) with
   | ik_pi _ _ _ _ _ _ => false
   | _ => true
   end && tau_nopi_fieldsb kn sel uv n (S q) T
 end.
Definition tau_nopib (kn : kername) (md : mutual_inductive_body) (sel : nat -> bool) : bool :=
 forallb (fun body => forallb (fun cd =>
   tau_nopi_fieldsb kn sel (abstract_instance md.(ind_universes)) md.(ind_npars) 0 (List.rev cd.(cstr_args)))
   body.(ind_ctors)) md.(ind_bodies).

Module ModelNestedTau (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedNewInd.ModelNestedNewInd Z C.
Import L.
Set Default Goal Selector "!".

Module Tau.

(** (body, (index values, (compiled value, translated value))) *)
Definition tau_point : Set := (nat * (list ZFSet * (ZFSet * ZFSet)))%type.

Definition tau_field (g : genv) kn md sel u v
 (P : nested_pred tau_point) (q : nat) (E : nat -> ZFSet) (t : term) (a a' : ZFSet) : SProp :=
 match classify_ifield kn sel (abstract_instance md.(ind_universes)) md.(ind_npars) q t with
 | ik_rec b idx => P (b, (map (interp g (subst_instance_valuation u v) E) idx, (a, a')))
 | ik_pi _ s1 s2 X b idx =>
   (a ∈ interp g (subst_instance_valuation u v) E X ⇒
        𝕍 (lvl (subst_instance_valuation u v) (Sort.sort_of_product s1 s2)) ∧
    a' ∈ interp g (subst_instance_valuation u v) E X ⇒
        𝕍 (lvl (subst_instance_valuation u v) (Sort.sort_of_product s1 s2))) ∧
   (∀ d ∈ interp g (subst_instance_valuation u v) E X,
     P (b, (map (interp g (subst_instance_valuation u v) (scons d E)) idx,
       (setAppArr (interp g (subst_instance_valuation u v) E X)
          (𝕍 (lvl (subst_instance_valuation u v) (Sort.sort_of_product s1 s2))) a d,
        setAppArr (interp g (subst_instance_valuation u v) E X)
          (𝕍 (lvl (subst_instance_valuation u v) (Sort.sort_of_product s1 s2))) a' d))))
 | ik_fixed => a ∈ interp g (subst_instance_valuation u v) E t ∧ a' ≡ a
 end.
Fixpoint tau_fields (g : genv) kn md sel u v (P : nested_pred tau_point) q (E : nat -> ZFSet)
 (T : context) (values values' : list ZFSet) : SProp :=
 match T, values, values' with
 | [], [], [] => TrueS
 | d :: T, a :: values, a' :: values' =>
   tau_field g kn md sel u v P q E d.(decl_type) a a' ∧
   tau_fields g kn md sel u v P (S q) (scons a E) T values values'
 | _, _, _ => FalseS
 end.
Definition tau_operator (g : genv) kn md sel (caps : nat -> nat) u v As
 (P : nested_pred tau_point) (p : tau_point) : SProp :=
 if sel p.1 then
   match nth_error md.(ind_bodies) p.1 with
   | None => FalseS
   | Some body => exS nat (fun k => match nth_error body.(ind_ctors) k with
     | None => FalseS
     | Some cd => exS (list ZFSet) (fun values => exS (list ZFSet) (fun values' =>
        tau_fields g kn md sel u v P 0
          (penv g (subst_instance_valuation u v) md As) (List.rev cd.(cstr_args)) values values' ∧
        (cindices g (subst_instance_valuation u v) md cd As values ≡ p.2.1 ∧
         (p.2.2.1 ≡ ⟨tag k;enc values⟩ ∧ p.2.2.2 ≡ ⟨tag k;enc (skipn (caps p.1) values')⟩))))
     end)
   end
 else FalseS.
Definition tau_rel (g : genv) kn md sel caps u v As : nested_pred tau_point :=
 nested_lfp (tau_operator g kn md sel caps u v As).

(** The image family: the translated values of a body at given index
    values.  It is cut out of the universe of the body's sort by separation
    (τ preserves the rank, [tau_rank]) rather than built by replacement:
    separation is extensional in its predicate without any hypothesis, which
    the instance invariance of the interpretation ([genv_ok]) needs at
    arbitrary instances and valuations. *)
Definition tau_img (g : genv) kn md sel caps u v As (b : nat) (Is : list ZFSet) : ZFSet :=
 match nth_error md.(ind_bodies) b with
 | Some body =>
   { y ϵ 𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort)) ∣
     ∃ x ∈ g.(g_ind) (mkInd kn b) u v (As ++ Is), tau_rel g kn md sel caps u v As (b, (Is, (x, y))) }
 | None => ∅
 end.

Lemma tau_fields_mono g kn md sel u v (P Q : nested_pred tau_point) : nested_le P Q ->
 forall T q E values values', tau_fields g kn md sel u v P q E T values values' ->
 tau_fields g kn md sel u v Q q E T values values'.
Proof.
 intros grow T. induction T as [|d T IH]; intros q E [|a values] [|a' values']; cbn; try (intro h; exact h).
 intros [h rest]. split; [|exact (IH _ _ _ _ rest)].
 unfold tau_field in *. destruct (classify_ifield _ _ _ _ _ _).
 - exact (grow _ h).
 - destruct h as [harr hall]. split; [exact harr|]. intros e he. exact (grow _ (hall e he)).
 - exact h.
Qed.
Lemma tau_operator_mono g kn md sel caps u v As : nested_mono (tau_operator g kn md sel caps u v As).
Proof.
 intros P Q grow [b [I [x y]]] step. unfold tau_operator in *; cbn in *.
 destruct (sel b); [|exact step]. destruct (nth_error md.(ind_bodies) b) as [body|]; [|exact step].
 destruct step as [k step]. exists k. destruct (nth_error body.(ind_ctors) k) as [cd|]; [|exact step].
 destruct step as [values [values' [fit rest]]]. exists values, values'. split; [|exact rest].
 exact (tau_fields_mono g kn md sel u v P Q grow _ _ _ _ _ fit).
Qed.
Lemma tau_fields_length g kn md sel u v P T : forall q E values values',
 tau_fields g kn md sel u v P q E T values values' -> #|values| ≡ #|T| ∧ #|values'| ≡ #|T|.
Proof.
 induction T as [|d T IH]; intros q E [|a values] [|a' values']; cbn; intro h; try (destruct h; fail).
 - split; exact (eqS_refl _).
 - destruct h as [_ rest]. destruct (IH _ _ _ _ rest) as [l1 l2]. split; [exact (fequal S l1)|exact (fequal S l2)].
Qed.

Lemma tau_enc_inj xs ys : #|xs| ≡ #|ys| -> enc xs ≡ enc ys -> xs ≡ ys.
Proof.
 intros sizes encoded. refine (trans (sym (dec_enc xs)) _).
 exact (trans (fequal2 dec sizes encoded) (dec_enc ys)).
Qed.
Lemma skipn_length_eqS {A} c (l l' : list A) : #|l| ≡ #|l'| -> #|skipn c l| ≡ #|skipn c l'|.
Proof.
 intro e. rw !length_skipn. exact (fequal (fun m => m - c) e).
Qed.

Section Rel.
Context {cf : checker_flags} (g : genv) (kn : kername) (md : mutual_inductive_body) (sel : nat -> bool)
 (caps : nat -> nat) (u : Instance.t) (v : valuation) (As : list ZFSet).

Abbreviation rel := (tau_rel g kn md sel caps u v As).
Abbreviation lfp := (nested_lfp (iblock_operator g kn md sel u v As)).

(** *** The compiled side is in the family *)

Lemma tau_fields_domain T : forall q E values values',
 tau_fields g kn md sel u v (fun p : tau_point => lfp (p.1, (p.2.1, p.2.2.1))) q E T values values' ->
 iblock_fields g kn md sel u v lfp q E T values.
Proof.
 induction T as [|d T IH]; intros q E [|a values] [|a' values']; cbn; intro h; try (destruct h; fail).
 - exact ttS.
 - destruct h as [f rest]. split; [|exact (IH _ _ _ _ rest)].
   unfold tau_field in f. unfold iblock_field. destruct (classify_ifield _ _ _ _ _ _).
   + exact f.
   + destruct f as [[ha _] hall]. split; [exact ha|]. intros e he. exact (hall e he).
   + exact (fstS f).
Qed.
Theorem tau_domain p : rel p -> lfp (p.1, (p.2.1, p.2.2.1)).
Proof.
 revert p. apply nested_lfp_least. intros [b [I [x y]]] step. cbn.
 apply (nested_lfp_closed _ (iblock_operator_mono g kn md sel u v As)).
 unfold tau_operator in step. unfold iblock_operator. cbn in *.
 destruct (sel b); [|exact step]. destruct (nth_error md.(ind_bodies) b) as [body|]; [|exact step].
 destruct step as [k step]. exists k. destruct (nth_error body.(ind_ctors) k) as [cd|]; [|exact step].
 destruct step as [values [values' [fit [idx [ex _]]]]]. exists values. split; [|split; [exact idx|exact ex]].
 exact (tau_fields_domain _ _ _ _ _ fit).
Qed.

(** *** τ is a partial function *)

Definition tau_fun_pred : nested_pred tau_point :=
 fun p => forall y', rel (p.1, (p.2.1, (p.2.2.1, y'))) -> p.2.2.2 ≡ y'.

Lemma tau_fields_functional T : forall q E values vs vs2,
 tau_fields g kn md sel u v tau_fun_pred q E T values vs ->
 tau_fields g kn md sel u v rel q E T values vs2 -> vs ≡ vs2.
Proof.
 induction T as [|d T IH]; intros q E [|a values] [|a' vs] [|a2 vs2]; cbn; intros h h2;
   try (destruct h; fail); try (destruct h2; fail).
 - reflexivity.
 - destruct h as [f rest]. destruct h2 as [f2 rest2].
   refine (fequal2 cons _ (IH _ _ _ _ _ rest rest2)).
   unfold tau_field in f, f2. destruct (classify_ifield _ _ _ _ _ _).
   + exact (f a2 f2).
   + destruct f as [[ha ha'] hall]. destruct f2 as [[_ ha2] hall2].
     apply (setArr_funext ha' ha2). intros e he. exact (hall e he _ (hall2 e he)).
   + exact (trans (sndS f) (sym (sndS f2))).
Qed.

Theorem tau_functional p : rel p -> forall y', rel (p.1, (p.2.1, (p.2.2.1, y'))) -> p.2.2.2 ≡ y'.
Proof.
 revert p. apply (nested_lfp_least _ tau_fun_pred). intros [b [I [x y]]] step y' rel'. cbn in rel' |- *.
 have step' := nested_lfp_unfold _ (tau_operator_mono g kn md sel caps u v As) _ rel'.
 unfold tau_operator in step, step'. cbn in step, step'.
 destruct (sel b); [|destruct step]. destruct (nth_error md.(ind_bodies) b) as [body|]; [|destruct step].
 destruct step as [k step]. destruct step' as [k2 step'].
 destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:ck; [|destruct step].
 destruct (nth_error body.(ind_ctors) k2) as [cd2|] eqn:ck2; [|destruct step'].
 destruct step as [values [vs [fit [idx [ex ey]]]]]. destruct step' as [values2 [vs2 [fit2 [idx2 [ex2 ey2]]]]].
 destruct (pair_inj _ _ _ _ (trans (sym ex) ex2)) as [etag eenc].
 have ek := tag_inj _ _ etag. revert ck2 fit2 idx2 ex2 ey2 etag eenc. destruct ek. intros ck2.
 rw ck in ck2. injection ck2 as <-. intros fit2 idx2 ex2 ey2 _ eenc.
 have ev := tau_enc_inj _ _
   (trans (fstS (tau_fields_length _ _ _ _ _ _ _ _ _ _ _ _ fit))
     (sym (fstS (tau_fields_length _ _ _ _ _ _ _ _ _ _ _ _ fit2)))) eenc.
 revert fit2 idx2 ex2. destruct ev. intros fit2 _ _.
 have e := tau_fields_functional _ _ _ _ _ _ fit fit2.
 exact (trans ey (trans (fequal (fun l => ⟨tag k;enc (skipn (caps b) l)⟩) e) (sym ey2))).
Qed.

(** *** τ is injective on each fibre *)

(** The index values of a constructor value determine its capture fields.
    For a copy the captures are passed as leading result indices; for a body
    without captures the statement is trivial. *)
Definition tau_capdet : SProp :=
 forall b body k cd values values2,
 nth_error md.(ind_bodies) b = Some body -> nth_error body.(ind_ctors) k = Some cd ->
 #|values| ≡ #|cd.(cstr_args)| -> #|values2| ≡ #|cd.(cstr_args)| ->
 cindices g (subst_instance_valuation u v) md cd As values ≡
 cindices g (subst_instance_valuation u v) md cd As values2 ->
 firstn (caps b) values ≡ firstn (caps b) values2.

Definition tau_inj_pred : nested_pred tau_point :=
 fun p => forall x2, rel (p.1, (p.2.1, (x2, p.2.2.2))) -> p.2.2.1 ≡ x2.

Lemma tau_fields_injective T : forall c q E values values2 vs vs2,
 tau_fields g kn md sel u v tau_inj_pred q E T values vs ->
 tau_fields g kn md sel u v rel q E T values2 vs2 ->
 firstn c values ≡ firstn c values2 -> skipn c vs ≡ skipn c vs2 -> values ≡ values2.
Proof.
 induction T as [|d T IH]; intros c q E [|a values] [|a2 values2] [|a' vs] [|a2' vs2]; cbn [tau_fields]; intros h h2;
   try (destruct h; fail); try (destruct h2; fail).
 - intros _ _. reflexivity.
 - destruct c as [|c]; cbn [firstn skipn]; intros ef es.
   + have ea' : a' ≡ a2' := fequal (hd ∅) es.
     have es' : vs ≡ vs2 := fequal (@tl ZFSet) es.
     revert h2. destruct ea'. intros h2.
     destruct h as [f rest]. destruct h2 as [f2 rest2].
     assert (ea : a ≡ a2).
     { unfold tau_field in f, f2. destruct (classify_ifield _ _ _ _ _ _).
       - exact (f a2 f2).
       - destruct f as [[ha _] hall]. destruct f2 as [[ha2 _] hall2].
         apply (setArr_funext ha ha2). intros e he. exact (hall e he _ (hall2 e he)).
       - exact (trans (sym (sndS f)) (sndS f2)). }
     revert rest2. clear f2. destruct ea. intros rest2.
     exact (fequal (cons a) (IH 0 _ _ _ _ _ _ rest rest2 (eqS_refl _) es')).
   + have ea : a ≡ a2 := fequal (hd ∅) ef.
     have ef' : firstn c values ≡ firstn c values2 := fequal (@tl ZFSet) ef.
     revert h2. destruct ea. intros h2.
     destruct h as [_ rest]. destruct h2 as [_ rest2].
     exact (fequal (cons a) (IH c _ _ _ _ _ _ rest rest2 ef' es)).
Qed.

Theorem tau_injective : tau_capdet ->
 forall p, rel p -> forall x2, rel (p.1, (p.2.1, (x2, p.2.2.2))) -> p.2.2.1 ≡ x2.
Proof.
 intros capdet. apply (nested_lfp_least _ tau_inj_pred). intros [b [I [x y]]] step x2 rel2. cbn in rel2 |- *.
 have step2 := nested_lfp_unfold _ (tau_operator_mono g kn md sel caps u v As) _ rel2.
 unfold tau_operator in step, step2. cbn in step, step2.
 destruct (sel b); [|destruct step]. destruct (nth_error md.(ind_bodies) b) as [body|] eqn:eb; [|destruct step].
 destruct step as [k step]. destruct step2 as [k2 step2].
 destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:ck; [|destruct step].
 destruct (nth_error body.(ind_ctors) k2) as [cd2|] eqn:ck2; [|destruct step2].
 destruct step as [values [vs [fit [idx [ex ey]]]]]. destruct step2 as [values2 [vs2 [fit2 [idx2 [ex2 ey2]]]]].
 destruct (pair_inj _ _ _ _ (trans (sym ey) ey2)) as [etag eenc].
 have ek := tag_inj _ _ etag. revert ck2 fit2 idx2 ex2 ey2 etag eenc. destruct ek. intros ck2.
 rw ck in ck2. injection ck2 as <-. intros fit2 idx2 ex2 ey2 _ eenc.
 destruct (tau_fields_length _ _ _ _ _ _ _ _ _ _ _ _ fit) as [l1 l1'].
 destruct (tau_fields_length _ _ _ _ _ _ _ _ _ _ _ _ fit2) as [l2 l2'].
 have es := tau_enc_inj _ _ (skipn_length_eqS (caps b) _ _ (trans l1' (sym l2'))) eenc.
 rw List.length_rev in l1. rw List.length_rev in l2.
 have ef := capdet b body k cd values values2 eb ck l1 l2 (trans idx (sym idx2)).
 have e := tau_fields_injective _ _ _ _ _ _ _ _ fit fit2 ef es.
 exact (trans ex (trans (fequal (fun l => ⟨tag k;enc l⟩) e) (sym ex2))).
Qed.

(** *** τ is total (first version: no function field into the block) *)

Lemma tau_fields_total T : forall q E values,
 tau_nopi_fieldsb kn sel (abstract_instance md.(ind_universes)) md.(ind_npars) q T = true ->
 iblock_fields g kn md sel u v (fun p => exS ZFSet (fun y => rel (p.1, (p.2.1, (p.2.2, y))))) q E T values ->
 exS (list ZFSet) (fun vs => tau_fields g kn md sel u v rel q E T values vs).
Proof.
 induction T as [|d T IH]; intros q E [|a values] nopi h; cbn in h; try (destruct h; fail).
 - exists []. exact ttS.
 - cbn in nopi. apply andb_prop in nopi as [np nrest]. destruct h as [f rest].
   destruct (IH _ _ _ nrest rest) as [vs hvs].
   unfold iblock_field in f.
   destruct (classify_ifield kn sel (abstract_instance md.(ind_universes)) md.(ind_npars) q d.(decl_type)) eqn:kind.
   + destruct f as [y hy]. exists (y :: vs). split; [|exact hvs]. unfold tau_field. rw kind. exact hy.
   + discriminate np.
   + exists (a :: vs). split; [|exact hvs]. unfold tau_field. rw kind. split; [exact f|reflexivity].
Qed.

Theorem tau_total : tau_nopib kn md sel = true ->
 forall p, lfp p -> exS ZFSet (fun y => rel (p.1, (p.2.1, (p.2.2, y)))).
Proof.
 intros nopi. apply nested_lfp_least. intros [b [I x]] step. unfold iblock_operator in step. cbn in step |- *.
 destruct (sel b) eqn:sb; [|destruct step]. destruct (nth_error md.(ind_bodies) b) as [body|] eqn:eb; [|destruct step].
 destruct step as [k step]. destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:ck; [|destruct step].
 destruct step as [values [fit [idx ex]]].
 have h1 := proj1 (forallb_forall _ _) nopi body (nth_error_In _ _ eb). cbn beta in h1.
 have np := proj1 (forallb_forall _ _) h1 cd (nth_error_In _ _ ck). cbn beta in np.
 destruct (tau_fields_total _ _ _ _ np fit) as [vs hvs].
 exists ⟨tag k;enc (skipn (caps b) vs)⟩.
 apply (nested_lfp_closed _ (tau_operator_mono g kn md sel caps u v As)).
 unfold tau_operator. cbn. rw sb eb. exists k. rw ck. exists values, vs.
 split; [exact hvs|split; [exact idx|split; [exact ex|reflexivity]]].
Qed.

(** *** τ preserves the rank (first version: no function field) *)

Lemma tau_pair_univ_inv n a b : ⟨a;b⟩ ∈ 𝕍 n -> a ∈ 𝕍 n ∧ b ∈ 𝕍 n.
Proof.
 intro h.
 assert (hp : {a ; b} ∈ 𝕍 n).
 { refine (ZFuniv_trans n _ _ _ h). apply ZFinpairing. right. reflexivity. }
 split; refine (ZFuniv_trans n _ _ _ hp); apply ZFinpairing; [left|right]; reflexivity.
Qed.
Lemma tau_enc_univ_inv n l : enc l ∈ 𝕍 n -> all_in (fun a => a ∈ 𝕍 n) l.
Proof.
 induction l as [|a l IH]; cbn; intro h; [exact ttS|].
 destruct (tau_pair_univ_inv _ _ _ h) as [ha hl]. split; [exact ha|exact (IH hl)].
Qed.
Lemma tau_all_in_skipn (P : ZFSet -> SProp) c l : all_in P l -> all_in P (skipn c l).
Proof.
 induction c as [|c IH] in l |- *; [intro h; exact h|].
 destruct l as [|a l]; cbn; [intro h; exact h|]. intros [_ h]. exact (IH _ h).
Qed.
Lemma tau_fields_rank n T : forall q E values values',
 tau_nopi_fieldsb kn sel (abstract_instance md.(ind_universes)) md.(ind_npars) q T = true ->
 tau_fields g kn md sel u v (fun p : tau_point => p.2.2.1 ∈ 𝕍 n -> p.2.2.2 ∈ 𝕍 n) q E T values values' ->
 all_in (fun a => a ∈ 𝕍 n) values -> all_in (fun a => a ∈ 𝕍 n) values'.
Proof.
 induction T as [|d T IH]; intros q E [|a values] [|a' values'] nopi h; cbn in h |- *; try (destruct h; fail).
 - intros _. exact ttS.
 - cbn in nopi. apply andb_prop in nopi as [np nrest]. destruct h as [f rest]. intros [ha hvs].
   split; [|exact (IH _ _ _ _ nrest rest hvs)].
   unfold tau_field in f.
   destruct (classify_ifield kn sel (abstract_instance md.(ind_universes)) md.(ind_npars) q d.(decl_type)).
   + exact (f ha).
   + discriminate np.
   + destruct f as [_ e]. exact (transpS (fun z => z ∈ 𝕍 n) (sym e) ha).
Qed.
Theorem tau_rank n : tau_nopib kn md sel = true -> forall p, rel p -> p.2.2.1 ∈ 𝕍 n -> p.2.2.2 ∈ 𝕍 n.
Proof.
 intros nopi. refine (nested_lfp_least _ (fun p : tau_point => p.2.2.1 ∈ 𝕍 n -> p.2.2.2 ∈ 𝕍 n) _).
 intros [b [I [x y]]] step. unfold tau_operator in step. cbn in step |- *.
 destruct (sel b); [|destruct step]. destruct (nth_error md.(ind_bodies) b) as [body|] eqn:eb; [|destruct step].
 destruct step as [k step]. destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:ck; [|destruct step].
 destruct step as [values [values' [fit [_ [ex ey]]]]]. intro hx.
 have h1 := proj1 (forallb_forall _ _) nopi body (nth_error_In _ _ eb). cbn beta in h1.
 have np := proj1 (forallb_forall _ _) h1 cd (nth_error_In _ _ ck). cbn beta in np.
 apply (transpS (fun z => z ∈ 𝕍 n) (sym ey)).
 have hx' := transpS (fun z => z ∈ 𝕍 n) ex hx.
 destruct (tau_pair_univ_inv _ _ _ hx') as [_ henc].
 apply setMkPair_sorting; [apply tag_in_univ|]. apply enc_in_univ. apply tau_all_in_skipn.
 exact (tau_fields_rank n _ _ _ _ _ np fit (tau_enc_univ_inv _ _ henc)).
Qed.

(** *** Without captures τ is the identity *)

Lemma tau_fields_refl T : forall q E values,
 iblock_fields g kn md sel u v (fun p => rel (p.1, (p.2.1, (p.2.2, p.2.2)))) q E T values ->
 tau_fields g kn md sel u v rel q E T values values.
Proof.
 induction T as [|d T IH]; intros q E [|a values] h; cbn in h |- *; try (destruct h; fail).
 - exact ttS.
 - destruct h as [f rest]. split; [|exact (IH _ _ _ rest)].
   unfold iblock_field in f. unfold tau_field. destruct (classify_ifield _ _ _ _ _ _).
   + exact f.
   + destruct f as [ha hall]. split; [split; exact ha|]. intros e he. exact (hall e he).
   + split; [exact f|reflexivity].
Qed.
Theorem tau_refl : (forall b, caps b = 0) -> forall p, lfp p -> rel (p.1, (p.2.1, (p.2.2, p.2.2))).
Proof.
 intros nocaps. apply nested_lfp_least. intros [b [I x]] step. unfold iblock_operator in step. cbn in step |- *.
 apply (nested_lfp_closed _ (tau_operator_mono g kn md sel caps u v As)).
 unfold tau_operator. cbn.
 destruct (sel b); [|exact step]. destruct (nth_error md.(ind_bodies) b) as [body|]; [|exact step].
 destruct step as [k step]. exists k. destruct (nth_error body.(ind_ctors) k) as [cd|]; [|exact step].
 destruct step as [values [fit [idx ex]]]. exists values, values.
 split; [exact (tau_fields_refl _ _ _ _ fit)|split; [exact idx|split; [exact ex|]]].
 rw (nocaps b). exact ex.
Qed.
Theorem tau_identity : (forall b, caps b = 0) -> forall p, rel p -> p.2.2.1 ≡ p.2.2.2.
Proof.
 intros nocaps [b [I [x y]]] r. cbn.
 have r' := tau_refl nocaps _ (tau_domain _ r). cbn in r'.
 exact (sym (tau_functional _ r x r')).
Qed.
End Rel.

(** *** The image family *)
Section Img.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g)
 kn md sel (shape : iblock_shape md sel)
 (declared : declared_minductive Σ kn md)
 φ u (instance : consistent_instance_ext (Σ,φ) md.(ind_universes) u)
 v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 (caps : nat -> nat) (nopi : tau_nopib kn md sel = true) {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes)).

Theorem tau_img_spec As Is b y : #|As| = md.(ind_npars) -> sel b = true ->
 y ∈ tau_img g kn md sel caps u v As b Is ↔
 (∃ x ∈ iblock_original g kn b u v As Is, tau_rel g kn md sel caps u v As (b, (Is, (x, y)))).
Proof.
 intros length selected. unfold tau_img. split.
 - destruct (nth_error md.(ind_bodies) b) as [body|]; intro hy.
   + apply ZFincomp in hy. exact (sndS hy).
   + destruct (ZFinempty _ hy).
 - intros [x [hx r]].
   have step := nested_lfp_unfold _ (tau_operator_mono g kn md sel caps u v As) _ r.
   unfold tau_operator in step. cbn in step.
   destruct (sel b); [|destruct step].
   destruct (nth_error md.(ind_bodies) b) as [body|] eqn:eb; [|destruct step].
   destruct step as [k step]. destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:ck; [|destruct step].
   assert (di : declared_inductive Σ (mkInd kn b) md body) by (split; [exact declared|exact eb]).
   assert (inf : ind_informative body) by (left; intro e; rw e in ck; destruct k; discriminate ck).
   destruct (rm_sub _ _ modeled φ (mkInd kn b) md body u v (As ++ Is) x di inf valid hx) as [[fit _]].
   pose proof (GR.realized_completed_family_small Σ g modeled φ (mkInd kn b) md body u v (As ++ Is) di inf
     (proj1 (ibs_bodies _ _ shape b body eb)) instance valid
     (instance_valuation_satisfies Σ Σ0 φ md.(ind_universes) u v wellformed heq0
        (rm_udecl _ _ modeled kn md declared) instance valid) fit) as small.
   apply ZFincomp. split; [|exists x; split; [exact hx|exact r]].
   exact (tau_rank g kn md sel caps u v As _ nopi _ r (ZFuniv_trans _ _ _ hx small)).
Qed.

(** Without captures the image family is the family itself. *)
Theorem tau_img_identity As Is b : #|As| = md.(ind_npars) -> sel b = true -> (forall b, caps b = 0) ->
 tau_img g kn md sel caps u v As b Is ≡ iblock_original g kn b u v As Is.
Proof.
 intros length selected nocaps. apply ZFext; intros y hy.
 - destruct (fstS (tau_img_spec As Is b y length selected) hy) as [x [hx r]].
   have e := tau_identity (cf:=cf) g kn md sel caps u v As nocaps _ r. cbn in e.
   exact (transpS (fun z => z ∈ iblock_original g kn b u v As Is) e hx).
 - apply (sndS (tau_img_spec As Is b y length selected)). exists y. split; [exact hy|].
   have least := iblock_least Σ g modeled kn md sel shape declared φ u instance v valid As Is b y length selected hy.
   exact (tau_refl g kn md sel caps u v As nocaps _ least).
Qed.
End Img.

End Tau.
End ModelNestedTau.
