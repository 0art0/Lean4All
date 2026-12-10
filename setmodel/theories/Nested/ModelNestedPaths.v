(* Distributed under the terms of the MIT license. *)
(** Reachable constructor data for families with potentially large indices.
    Paths contain only constructor/position tags and small local data. Their
    decoded family indices are unrestricted sets; they are not stored as node
    data or required to belong to the value universe. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelW ModelObservations.
From MetaRocq.SetModel Require Import GuardInst.
Module ModelNestedPaths (Import Z : IZFU).
Include ModelW.ModelW Z.
Include ModelObservations.ModelObservations Z.
Import L.
Set Default Goal Selector "!".
Lemma nested_in_union_map {A : Set} (F : A -> ZFSet) l y (Q : SProp) :
  y ∈ union_list (map F l) -> (forall x, In x l -> y ∈ F x -> Q) -> Q.
Proof.
  induction l as [|x l IH]; cbn; [intros h; destruct (ZFinempty _ h)|].
  intros h hQ. apply inSetUnion in h. destruct h as [h|h].
  - exact (hQ x (or_introl eq_refl) h).
  - exact (IH h (fun x' hx => hQ x' (or_intror hx))).
Qed.

Lemma nested_union_map_in {A : Set} (F : A -> ZFSet) l x y :
  In x l -> y ∈ F x -> y ∈ union_list (map F l).
Proof.
  induction l as [|x' l IH]; cbn; [intros []|]. intros [<-|hx] hy; apply inSetUnion; [left; exact hy|right].
  exact (IH hx hy).
Qed.

Section Paths.
Context (C P : nat)
 (NR : ZFSet -> nat -> ZFSet)
 (Dom : ZFSet -> nat -> nat -> ZFSet -> ZFSet)
 (child : ZFSet -> nat -> nat -> ZFSet -> ZFSet -> ZFSet).
Definition nested_path_step path c nr p d := ⟨ path ; ⟨ tag c ; ⟨ nr ; ⟨ tag p ; d ⟩ ⟩ ⟩ ⟩.
Definition nested_path_next i code :=
 tsel C (pfst code) (fun c => tsel P (pfst (psnd (psnd code)))
   (fun p => child i c p (pfst (psnd code)) (psnd (psnd (psnd code))))).
Lemma nested_path_next_step i c nr p d : c < C -> p < P ->
 nested_path_next i ⟨ tag c ; ⟨ nr ; ⟨ tag p ; d ⟩ ⟩ ⟩ ≡ child i c p nr d.
Proof.
 intros hc hp. unfold nested_path_next.
 refine (trans (fequal2 (fun a r => tsel C a (fun c =>
   tsel P (pfst (psnd r)) (fun p => child i c p (pfst r) (psnd (psnd r)))))
   (pfst_pair _ _) (psnd_pair _ _)) _).
 refine (trans (tsel_tag C c _ hc) _).
 refine (trans (fequal2 (fun a r => tsel P (pfst r) (fun p => child i c p a (psnd r)))
   (pfst_pair _ _) (psnd_pair _ _)) _).
 refine (trans (fequal2 (fun a b => tsel P a (fun p => child i c p nr b))
   (pfst_pair _ _) (psnd_pair _ _)) _).
 exact (tsel_tag P p _ hp).
Qed.
Context (root : ZFSet).
Fixpoint nested_path_index k path :=
 match k with
 | 0 => root
 | S k => nested_path_next (nested_path_index k (pfst path)) (psnd path)
 end.
Lemma nested_path_index_step k path c nr p d : c < C -> p < P ->
 nested_path_index (S k) (nested_path_step path c nr p d) ≡
 child (nested_path_index k path) c p nr d.
Proof.
 intros hc hp. cbn [nested_path_index]. unfold nested_path_step.
 refine (trans (fequal2 (fun a b => nested_path_next (nested_path_index k a) b)
   (pfst_pair _ _) (psnd_pair _ _)) _).
 exact (nested_path_next_step _ _ _ _ _ hc hp).
Qed.
Fixpoint nested_paths k :=
 match k with
 | 0 => setSingl ∅
 | S k => union_list (map (fun c => union_list (map (fun p =>
   ⋃ (repl (nested_paths k) (fun path =>
     ⋃ (repl (NR (nested_path_index k path) c) (fun nr =>
       repl (Dom (nested_path_index k path) c p nr) (fun d => nested_path_step path c nr p d))))))
   (seq 0 P))) (seq 0 C))
 end.
Lemma nested_path_step_in k path c nr p d :
 path ∈ nested_paths k -> c < C -> p < P ->
 nr ∈ NR (nested_path_index k path) c -> d ∈ Dom (nested_path_index k path) c p nr ->
 nested_path_step path c nr p d ∈ nested_paths (S k).
Proof.
 intros path_in hc hp nr_in d_in. cbn [nested_paths].
 apply (nested_union_map_in _ _ c); [apply in_seq; lia|].
 apply (nested_union_map_in _ _ p); [apply in_seq; lia|].
 apply ZFinunion. eexists. split; [exact (repl_in _ _ path path_in)|].
 apply ZFinunion. eexists. split; [exact (repl_in _ _ nr nr_in)|].
 exact (repl_in _ _ d d_in).
Qed.
Lemma nested_path_successor k next : next ∈ nested_paths (S k) ->
 exS nat (fun c => ltS c C ∧ exS nat (fun p => ltS p P ∧
 exS ZFSet (fun path => path ∈ nested_paths k ∧ exS ZFSet (fun nr =>
 nr ∈ NR (nested_path_index k path) c ∧ exS ZFSet (fun d =>
 d ∈ Dom (nested_path_index k path) c p nr ∧ nested_path_step path c nr p d ≡ next))))).
Proof.
 cbn [nested_paths]. intro h.
 apply (nested_in_union_map _ _ _ _ h). intros c hc inner.
 apply in_seq in hc. destruct hc as [_ hc].
 apply (nested_in_union_map _ _ _ _ inner). intros p hp inner'.
 apply in_seq in hp. destruct hp as [_ hp].
 apply ZFinunion in inner'. destruct inner' as [A [hA hx]].
 apply in_repl in hA. destruct hA as [path [path_in e]].
 have h1 := transpS (fun A => next ∈ A) e hx.
 apply ZFinunion in h1. destruct h1 as [B [hB hx']].
 apply in_repl in hB. destruct hB as [nr [nr_in e']].
 have h2 := transpS (fun B => next ∈ B) e' hx'.
 apply in_repl in h2. destruct h2 as [d [d_in e'']].
 exists c. split; [apply lt_ltS; lia|]. exists p. split; [apply lt_ltS; lia|].
 exists path. split; [exact path_in|]. exists nr. split; [exact nr_in|].
 exists d. split; [exact d_in|exact (sym e'')].
Qed.
Section Validity.
Context (Valid : ZFSet -> SProp) (root_valid : Valid root)
 (child_valid : forall i c p nr d, Valid i -> c < C -> p < P -> nr ∈ NR i c ->
   d ∈ Dom i c p nr -> Valid (child i c p nr d)).
Theorem nested_path_valid k path : path ∈ nested_paths k -> Valid (nested_path_index k path).
Proof.
 induction k in path |- *; intro present; [exact root_valid|].
 destruct (nested_path_successor _ _ present) as [c [hc [p [hp [previous [hprev [nr [hnr [d [hd e]]]]]]]]]].
 destruct e. refine (transpS Valid (sym (nested_path_index_step _ _ _ _ _ _ (ltS_lt _ _ hc) (ltS_lt _ _ hp))) _).
 exact (child_valid _ _ _ _ _ (IHk _ hprev) (ltS_lt _ _ hc) (ltS_lt _ _ hp) hnr hd).
Qed.
Context (n : nat)
 (NR_small : forall i c, Valid i -> c < C -> NR i c ∈ 𝕍 n)
 (Dom_small : forall i c p nr, Valid i -> c < C -> p < P -> nr ∈ NR i c -> Dom i c p nr ∈ 𝕍 n).
Lemma nested_path_union_small A f : A ∈ 𝕍 n -> (∀ a ∈ A, f a ∈ 𝕍 n) -> ⋃ (repl A f) ∈ 𝕍 n.
Proof.
 intros small values. apply union_in_univ; [exact (repl_in_univ _ _ _ small values)|].
 intros y hy. apply in_repl in hy. destruct hy as [a [ha e]].
 exact (transpS (fun Y => Y ∈ 𝕍 n) (sym e) (values a ha)).
Qed.
Theorem nested_paths_small k : nested_paths k ∈ 𝕍 n.
Proof.
 induction k as [|k IH]; cbn [nested_paths]; [apply setSingl_sorting, empty_in_univ|].
 apply union_seq_in_univ. intros c _ hc. apply union_seq_in_univ. intros p _ hp.
 apply nested_path_union_small; [exact IH|]. intros path path_in.
 pose proof (nested_path_valid _ _ path_in) as valid.
 apply nested_path_union_small; [apply NR_small; [exact valid|lia]|]. intros nr nr_in.
 apply repl_in_univ; [apply Dom_small; [exact valid|lia|lia|exact nr_in]|]. intros d d_in.
 unfold nested_path_step. apply setMkPair_sorting; [exact (ZFuniv_trans _ _ _ path_in IH)|].
 apply setMkPair_sorting; [apply tag_in_univ|].
 apply setMkPair_sorting; [exact (ZFuniv_trans _ _ _ nr_in (NR_small _ c valid ltac:(lia)))|].
 apply setMkPair_sorting; [apply tag_in_univ|].
 exact (ZFuniv_trans _ _ _ d_in (Dom_small _ c p nr valid ltac:(lia) ltac:(lia) nr_in)).
Qed.
End Validity.
End Paths.
End ModelNestedPaths.
