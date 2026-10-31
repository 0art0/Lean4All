(* Distributed under the terms of the MIT license. *)
(** Constructor signatures for a nested family and its specialized container.
    The existing mutual W-bound supplies universe-small sets. The constructor
    obligations here still have to be derived from a PCUIC specialization;
    this module does not extend [only_supported]. *)
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelW ModelNested NestedFixedPoint.
Module ModelNestedSignature (Import Z : IZFU).
Module Import W := ModelW.ModelW Z.
Module N := ModelNested.ModelNested Z.
Import L.
Set Default Goal Selector "!".

(** [false] names the original family, [true] its container copy.
    Only family names are tagged; constructor VALUES are left unchanged. *)
Definition specialized_family_name (side : bool) i := ⟨ tag (if side then 1 else 0) ; i ⟩.
Definition specialized_select (X Y : nested_pred (ZFSet * ZFSet)) (side : bool) :=
 if side then Y else X.

Section Signature.
Context (K : ZFSet) (side : ZFSet -> bool) (bd NR : ZFSet -> ZFSet)
 (npos : ZFSet -> nat) (Dom : ZFSet -> nat -> ZFSet -> ZFSet)
 (cside : ZFSet -> nat -> ZFSet -> ZFSet -> bool)
 (cb : ZFSet -> nat -> ZFSet -> ZFSet -> ZFSet)
 (mkv : ZFSet -> ZFSet -> (nat -> ZFSet -> ZFSet) -> ZFSet).

Definition specialized_children X Y c nr h : SProp :=
 forall p d, p < npos c -> d ∈ Dom c p nr ->
 specialized_select X Y (cside c p nr d) (cb c p nr d, h p d).
Definition specialized_constructor_operator target X Y (ix : ZFSet * ZFSet) : SProp :=
 exS ZFSet (fun c => c ∈ K ∧ side c ≡ target ∧ bd c ≡ fst ix ∧
 exS ZFSet (fun nr => nr ∈ NR c ∧
 exS (nat -> ZFSet -> ZFSet) (fun h => specialized_children X Y c nr h ∧ snd ix ≡ mkv c nr h))).
Definition signature_main_operator := specialized_constructor_operator false.
Definition signature_container_operator := specialized_constructor_operator true.

Lemma specialized_constructor_mono target X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (specialized_constructor_operator target X Y) (specialized_constructor_operator target X' Y').
Proof.
 intros inclX inclY [i x] [c [hc [hs [hi [nr [hnr [h [children eq]]]]]]]].
 exists c. split; [exact hc|]. split; [exact hs|]. split; [exact hi|].
 exists nr. split; [exact hnr|]. exists h. split; [|exact eq].
 intros p d hp hd. specialize (children p d hp hd).
 unfold specialized_select in *. destruct (cside c p nr d); [apply inclY|apply inclX]; exact children.
Qed.

Section Bound.
Context (n : nat)
 (hK : K ∈ 𝕍 n)
 (hNR : forall c, c ∈ K -> NR c ∈ 𝕍 n)
 (hDom : forall c p nr, c ∈ K -> p < npos c -> nr ∈ NR c -> Dom c p nr ∈ 𝕍 n)
 (hext : forall c nr h h', c ∈ K -> nr ∈ NR c ->
   (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ 𝕍 n) ->
   (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ≡ h' p d) -> mkv c nr h ≡ mkv c nr h')
 (hsmall : forall c nr h, c ∈ K -> nr ∈ NR c ->
   (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ 𝕍 n) -> mkv c nr h ∈ 𝕍 n)
 (hinj : forall c c' nr nr' h h', c ∈ K -> c' ∈ K ->
   specialized_family_name (side c) (bd c) ≡ specialized_family_name (side c') (bd c') ->
   nr ∈ NR c -> nr' ∈ NR c' ->
   (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ 𝕍 n) ->
   (forall p d, p < npos c' -> d ∈ Dom c' p nr' -> h' p d ∈ 𝕍 n) -> mkv c nr h ≡ mkv c' nr' h' ->
   c ≡ c' ∧ nr ≡ nr' ∧ (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ≡ h' p d)).

Lemma specialized_signature_bound :
 exS (ZFSet -> ZFSet) (fun H => (forall i, H i ∈ 𝕍 n) ∧
 nested_le
  (mutual_operator signature_main_operator signature_container_operator
    (N.nested_bound (fun i => H (specialized_family_name false i))
                    (fun i => H (specialized_family_name true i))))
  (N.nested_bound (fun i => H (specialized_family_name false i))
                  (fun i => H (specialized_family_name true i)))).
Proof.
 destruct (W_bound_gen n K (fun c => specialized_family_name (side c) (bd c)) NR npos Dom
  (fun c p nr d => specialized_family_name (cside c p nr d) (cb c p nr d))
  mkv hK hNR hDom hext hsmall hinj) as [H [small closed]].
 exists H. split; [exact small|].
 intros [[i x]|[i x]] [c [hc [hs [hi [nr [hnr [h [children eq]]]]]]]];
   cbn in hs, hi, eq |- *;
   refine (transpS (fun x => x ∈ _) (sym eq) _);
   refine (transpS (fun s => mkv c nr h ∈ H (specialized_family_name s i)) hs _);
   refine (transpS (fun i => mkv c nr h ∈ H (specialized_family_name (side c) i)) hi _);
   apply closed; try assumption;
   intros p d hp hd; specialize (children p d hp hd);
   unfold specialized_select in children; destruct (cside c p nr d); exact children.
Qed.

(** No bound or monotonicity premise is left over: both are derived from the
    constructor signature. The ordinary container is instantiated with the
    actual main SETS, not an unrelated recursive predicate. *)
Theorem specialized_signature_set_model :
 exS (ZFSet -> ZFSet) (fun Main => exS (ZFSet -> ZFSet) (fun Container =>
 (forall i, Main i ∈ 𝕍 n) ∧ (forall i, Container i ∈ 𝕍 n) ∧
 (forall i x, x ∈ Main i ↔ nested_main signature_main_operator signature_container_operator (i,x)) ∧
 (forall i x, x ∈ Container i ↔ nested_container signature_container_operator
    (fun ix => snd ix ∈ Main (fst ix)) (i,x)) ∧
 (forall c nr h, c ∈ K -> nr ∈ NR c ->
    specialized_children (fun ix => snd ix ∈ Main (fst ix))
                         (fun ix => snd ix ∈ Container (fst ix)) c nr h ->
    mkv c nr h ∈ (if side c then Container else Main) (bd c)))).
Proof.
 destruct specialized_signature_bound as [H [small closed]].
 pose (BI := fun i => H (specialized_family_name false i)).
 pose (BJ := fun i => H (specialized_family_name true i)).
 pose (F := signature_main_operator). pose (G := signature_container_operator).
 pose (fm := specialized_constructor_mono false). pose (gm := specialized_constructor_mono true).
 pose (Main := N.nested_set F G BI).
 pose (Container := N.specialized_set F G BJ).
 assert (main : forall i x, x ∈ Main i ↔ nested_main F G (i,x)).
 { intros i x. exact (N.in_nested_set F G fm gm BI BJ closed i x). }
 assert (container : forall i x, x ∈ Container i ↔ specialized_container F G (i,x)).
 { intros i x. exact (N.in_specialized_set F G fm gm BI BJ closed i x). }
 exists Main, Container. split; [intro i; apply N.nested_set_small, small|].
 split; [intro i; apply N.specialized_set_small, small|]. split; [exact main|]. split.
 - intros i x. split; intro hx.
   + apply container in hx. refine (nested_container_mono G gm _ _ _ (i,x) hx).
     intros [j y] hy. exact (sndS (main j y) hy).
   + apply container. refine (nested_container_mono G gm _ _ _ (i,x) hx).
     intros [j y] hy. exact (fstS (main j y) hy).
 - intros c nr h hc hnr children.
   assert (rule : specialized_constructor_operator (side c)
     (nested_main F G) (specialized_container F G) (bd c, mkv c nr h)).
   { exists c. split; [exact hc|]. split; [reflexivity|]. split; [reflexivity|].
     exists nr. split; [exact hnr|]. exists h. split; [|reflexivity].
     intros p d hp hd. specialize (children p d hp hd).
     unfold specialized_select in *. destruct (cside c p nr d).
     - apply container. exact children.
     - apply main. exact children. }
   destruct (side c).
   + apply container. refine (nested_lfp_closed (G (nested_main F G)) _ _ rule).
     intros Y Y' incl. apply gm; [intros j hj; exact hj|exact incl].
   + apply main. exact (nested_lfp_closed (nested_operator F G) (nested_operator_mono F G fm gm) _ rule).
Qed.
End Bound.
End Signature.
End ModelNestedSignature.
