(* Distributed under the terms of the MIT license. *)
(** Reachable W-bounds with source constructor constraints. Values determine
    observation data only on admissible nodes. Administrative family indices
    still require no smallness bound; no stronger choice principle is used. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedPaths ModelNestedGuardedW.
Module ModelNestedGuardedPathBound (Import Z : IZFU).
Include ModelNestedPaths.ModelNestedPaths Z.
Module GW := ModelNestedGuardedW.ModelNestedGuardedW Z.
Import L.
Set Default Goal Selector "!".
Section Bound.
Context (C P : nat) (NR : ZFSet -> nat -> ZFSet)
 (Dom : ZFSet -> nat -> nat -> ZFSet -> ZFSet)
 (child : ZFSet -> nat -> nat -> ZFSet -> ZFSet -> ZFSet)
 (mkv : ZFSet -> nat -> ZFSet -> (nat -> ZFSet -> ZFSet) -> ZFSet)
 (root : ZFSet)
 (Admissible : ZFSet -> nat -> ZFSet -> (nat -> ZFSet -> ZFSet) -> SProp).
Let index := nested_path_index C P child root.
Let paths := nested_paths C P NR Dom child root.
Definition nested_path_kinds k := union_list (map (fun c =>
 repl (paths k) (fun path => ⟨path;tag c⟩)) (seq 0 C)).
Definition nested_path_result (_ : nat) kind := pfst kind.
Definition nested_path_data k kind := tsel C (psnd kind) (fun c => NR (index k (pfst kind)) c).
Definition nested_path_domain k kind p nr := tsel C (psnd kind) (fun c => Dom (index k (pfst kind)) c p nr).
Definition nested_path_child (_ : nat) kind p nr d := ⟨pfst kind;⟨psnd kind;⟨nr;⟨tag p;d⟩⟩⟩⟩.
Definition nested_path_value k kind nr h := tsel C (psnd kind) (fun c => mkv (index k (pfst kind)) c nr h).
Lemma nested_path_kinds_in k path c : path ∈ paths k -> c < C -> ⟨path;tag c⟩ ∈ nested_path_kinds k.
Proof. intros hp hc. apply (nested_union_map_in _ _ c); [apply in_seq; lia|exact (repl_in _ _ path hp)]. Qed.
Lemma nested_path_kinds_inv k kind : kind ∈ nested_path_kinds k ->
 exS nat (fun c => ltS c C ∧ exS ZFSet (fun path => path ∈ paths k ∧ ⟨path;tag c⟩ ≡ kind)).
Proof.
 intro present. apply (nested_in_union_map _ _ _ _ present). intros c hc hp.
 apply in_seq in hc. destruct hc as [_ hc]. apply in_repl in hp. destruct hp as [path [hp eq]].
 exists c. split; [apply lt_ltS; lia|]. exists path. split; [exact hp|exact (sym eq)].
Qed.
Lemma nested_path_select (F : ZFSet -> nat -> ZFSet) path c : c < C ->
 tsel C (psnd ⟨path;tag c⟩) (F (pfst ⟨path;tag c⟩)) ≡ F path c.
Proof.
 intro hc. refine (trans (fequal2 (fun a b => tsel C b (F a)) (pfst_pair _ _) (psnd_pair _ _)) _).
 exact (tsel_tag _ _ _ hc).
Qed.
Lemma nested_path_data_eq k path c : c < C -> nested_path_data k ⟨path;tag c⟩ ≡ NR (index k path) c.
Proof. apply (nested_path_select (fun path c => NR (index k path) c)). Qed.
Lemma nested_path_domain_eq k path c p nr : c < C ->
 nested_path_domain k ⟨path;tag c⟩ p nr ≡ Dom (index k path) c p nr.
Proof. apply (nested_path_select (fun path c => Dom (index k path) c p nr)). Qed.
Lemma nested_path_value_eq k path c nr h : c < C ->
 nested_path_value k ⟨path;tag c⟩ nr h ≡ mkv (index k path) c nr h.
Proof. apply (nested_path_select (fun path c => mkv (index k path) c nr h)). Qed.
Lemma nested_path_child_eq k path c p nr d :
 nested_path_child k ⟨path;tag c⟩ p nr d ≡ nested_path_step path c nr p d.
Proof. exact (fequal2 (fun a b => ⟨a;⟨b;⟨nr;⟨tag p;d⟩⟩⟩⟩) (pfst_pair _ _) (psnd_pair _ _)). Qed.

Definition nested_path_admissible k kind nr h : SProp :=
 forall path c, kind ≡ ⟨path;tag c⟩ -> Admissible (index k path) c nr h.
Lemma nested_path_admissible_intro k path c nr h :
 Admissible (index k path) c nr h -> nested_path_admissible k ⟨path;tag c⟩ nr h.
Proof.
 intros admissible path' c' same. destruct (pair_inj _ _ _ _ same) as [path_eq tags].
 destruct path_eq. destruct (tag_inj _ _ tags). exact admissible.
Qed.

Context (Valid : ZFSet -> SProp) (root_valid : Valid root)
 (child_valid : forall i c p nr d, Valid i -> c < C -> p < P -> nr ∈ NR i c ->
   d ∈ Dom i c p nr -> Valid (child i c p nr d)) (n : nat)
 (NR_small : forall i c, Valid i -> c < C -> NR i c ∈ 𝕍 n)
 (Dom_small : forall i c p nr, Valid i -> c < C -> p < P -> nr ∈ NR i c -> Dom i c p nr ∈ 𝕍 n)
 (value_ext : forall i c nr h h', Valid i -> c < C -> nr ∈ NR i c ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ∈ 𝕍 n) ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ≡ h' p d) -> mkv i c nr h ≡ mkv i c nr h')
 (value_small : forall i c nr h, Valid i -> c < C -> nr ∈ NR i c ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ∈ 𝕍 n) -> mkv i c nr h ∈ 𝕍 n)
 (value_inj : forall i c c' nr nr' h h', Valid i -> c < C -> c' < C -> nr ∈ NR i c -> nr' ∈ NR i c' -> Admissible i c nr h -> Admissible i c' nr' h' ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ∈ 𝕍 n) ->
   (forall p d, p < P -> d ∈ Dom i c' p nr' -> h' p d ∈ 𝕍 n) ->
   mkv i c nr h ≡ mkv i c' nr' h' -> c ≡ c' ∧ nr ≡ nr' ∧
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ≡ h' p d)).
Let valid k path := nested_path_valid C P NR Dom child root Valid root_valid child_valid k path.
Let small k := nested_paths_small C P NR Dom child root Valid root_valid child_valid n NR_small Dom_small k.
Theorem nested_reachable_bound :
 exS (nat -> ZFSet -> ZFSet) (fun B => (forall k path, B k path ∈ 𝕍 n) ∧
 (forall k path c nr h, path ∈ paths k -> c < C -> nr ∈ NR (index k path) c -> Admissible (index k path) c nr h ->
   (forall p d, p < P -> d ∈ Dom (index k path) c p nr ->
     h p d ∈ B (S k) (nested_path_step path c nr p d)) ->
   mkv (index k path) c nr h ∈ B k path)).
Proof.
 destruct (GW.Guarded.W_bound_nat n nested_path_kinds nested_path_result nested_path_data P
   nested_path_domain nested_path_child nested_path_value nested_path_admissible) as [B [bounded closed]].
 - intro k. apply union_seq_in_univ. intros c _ hc.
   apply repl_in_univ; [exact (small k)|]. intros path hp.
   apply setMkPair_sorting; [exact (ZFuniv_trans _ _ _ hp (small k))|apply tag_in_univ].
 - intros k kind hk. destruct (nested_path_kinds_inv _ _ hk) as [c [hc [path [hp eq]]]]. destruct eq.
   exact (transpS (fun x => x ∈ 𝕍 n) (sym (pfst_pair _ _)) (ZFuniv_trans _ _ _ hp (small k))).
 - intros k kind hk. destruct (nested_path_kinds_inv _ _ hk) as [c [hc [path [hp eq]]]]. destruct eq.
   exact (transpS (fun x => x ∈ 𝕍 n) (sym (nested_path_data_eq _ _ _ (ltS_lt _ _ hc)))
     (NR_small _ _ (valid _ _ hp) (ltS_lt _ _ hc))).
 - intros k kind p nr hk hp hnr. destruct (nested_path_kinds_inv _ _ hk) as [c [hc [path [hr eq]]]]. destruct eq.
   have nr_in := transpS (fun X => nr ∈ X) (nested_path_data_eq _ _ _ (ltS_lt _ _ hc)) hnr.
   exact (transpS (fun X => X ∈ 𝕍 n) (sym (nested_path_domain_eq _ _ _ _ _ (ltS_lt _ _ hc)))
     (Dom_small _ _ _ _ (valid _ _ hr) (ltS_lt _ _ hc) hp nr_in)).
 - intros k kind p nr d hk hp hnr hd.
   destruct (nested_path_kinds_inv _ _ hk) as [c [hc [path [hr eq]]]]. destruct eq.
   have nr_in := transpS (fun X => nr ∈ X) (nested_path_data_eq _ _ _ (ltS_lt _ _ hc)) hnr.
   have d_in := transpS (fun X => d ∈ X) (nested_path_domain_eq _ _ _ _ _ (ltS_lt _ _ hc)) hd.
   refine (transpS (fun X => X ∈ 𝕍 n) (sym (nested_path_child_eq _ _ _ _ _ _)) _).
   exact (ZFuniv_trans _ _ _ (nested_path_step_in C P NR Dom child root k path c nr p d hr (ltS_lt _ _ hc) hp nr_in d_in) (small (S k))).
 - intros k kind nr h h' hk hnr hh equal.
   destruct (nested_path_kinds_inv _ _ hk) as [c [hc [path [hr eq]]]]. destruct eq.
   have nr_in := transpS (fun X => nr ∈ X) (nested_path_data_eq _ _ _ (ltS_lt _ _ hc)) hnr.
   refine (trans (nested_path_value_eq _ _ _ _ _ (ltS_lt _ _ hc)) _).
   refine (trans _ (sym (nested_path_value_eq _ _ _ _ _ (ltS_lt _ _ hc)))).
   apply value_ext; [exact (valid _ _ hr)|exact (ltS_lt _ _ hc)|exact nr_in| |];
     intros p d hp hd;
     have hd' := transpS (fun X => d ∈ X) (sym (nested_path_domain_eq _ _ _ _ _ (ltS_lt _ _ hc))) hd.
   + exact (hh _ _ hp hd').
   + exact (equal _ _ hp hd').
 - intros k kind nr h hk hnr hh.
   destruct (nested_path_kinds_inv _ _ hk) as [c [hc [path [hr eq]]]]. destruct eq.
   have nr_in := transpS (fun X => nr ∈ X) (nested_path_data_eq _ _ _ (ltS_lt _ _ hc)) hnr.
   refine (transpS (fun X => X ∈ 𝕍 n) (sym (nested_path_value_eq _ _ _ _ _ (ltS_lt _ _ hc))) _).
   apply value_small; [exact (valid _ _ hr)|exact (ltS_lt _ _ hc)|exact nr_in|].
   intros p d hp hd. apply (hh _ _ hp).
   exact (transpS (fun X => d ∈ X) (sym (nested_path_domain_eq _ _ _ _ _ (ltS_lt _ _ hc))) hd).
 - intros k kind kind' nr nr' h h' hk hk' same hnr hnr' admissible admissible' hh hh' equal.
   destruct (nested_path_kinds_inv _ _ hk) as [c [hc [path [hr eq]]]]. destruct eq.
   destruct (nested_path_kinds_inv _ _ hk') as [c' [hc' [path' [hr' eq]]]]. destruct eq.
   have path_eq : path ≡ path' := trans (sym (pfst_pair _ _)) (trans same (pfst_pair _ _)).
   destruct path_eq.
   have nr_in := transpS (fun X => nr ∈ X) (nested_path_data_eq _ _ _ (ltS_lt _ _ hc)) hnr.
   have nr_in' := transpS (fun X => nr' ∈ X) (nested_path_data_eq _ _ _ (ltS_lt _ _ hc')) hnr'.
   assert (hs : forall p d, p < P -> d ∈ Dom (index k path) c p nr -> h p d ∈ 𝕍 n).
   { intros p d hp hd. apply (hh _ _ hp).
     exact (transpS (fun X => d ∈ X) (sym (nested_path_domain_eq _ _ _ _ _ (ltS_lt _ _ hc))) hd). }
   assert (hs' : forall p d, p < P -> d ∈ Dom (index k path) c' p nr' -> h' p d ∈ 𝕍 n).
   { intros p d hp hd. apply (hh' _ _ hp).
     exact (transpS (fun X => d ∈ X) (sym (nested_path_domain_eq _ _ _ _ _ (ltS_lt _ _ hc'))) hd). }
   have values := trans (sym (nested_path_value_eq _ _ _ _ _ (ltS_lt _ _ hc)))
     (trans equal (nested_path_value_eq _ _ _ _ _ (ltS_lt _ _ hc'))).
   destruct (value_inj _ _ _ _ _ _ _ (valid _ _ hr) (ltS_lt _ _ hc) (ltS_lt _ _ hc') nr_in nr_in' (admissible path c (eqS_refl _)) (admissible' path c' (eqS_refl _)) hs hs' values)
     as [ctors [data children]].
   split; [exact (fequal (fun c => ⟨path;tag c⟩) ctors)|]. split; [exact data|].
   intros p d hp hd. apply (children _ _ hp).
   exact (transpS (fun X => d ∈ X) (nested_path_domain_eq _ _ _ _ _ (ltS_lt _ _ hc)) hd).
 - exists B. split; [exact bounded|]. intros k path c nr h hr hc hnr admissible children.
   have nr_in := transpS (fun X => nr ∈ X) (sym (nested_path_data_eq _ _ _ hc)) hnr.
   assert (ready : forall p d, p < P -> d ∈ nested_path_domain k ⟨path;tag c⟩ p nr ->
     h p d ∈ B (S k) (nested_path_child k ⟨path;tag c⟩ p nr d)).
   { intros p d hp hd. refine (transpS (fun X => h p d ∈ B (S k) X)
       (sym (nested_path_child_eq _ _ _ _ _ _)) _).
     apply (children _ _ hp). exact (transpS (fun X => d ∈ X) (nested_path_domain_eq _ _ _ _ _ hc) hd). }
   have result := closed _ _ _ _ (nested_path_kinds_in _ _ _ hr hc) nr_in (nested_path_admissible_intro _ _ _ _ _ admissible) ready.
   refine (transpS (fun X => X ∈ B k path) (nested_path_value_eq _ _ _ _ _ hc) _).
   exact (transpS (fun X => nested_path_value k ⟨path;tag c⟩ nr h ∈ B k X) (pfst_pair _ _) result).
Qed.
End Bound.
End ModelNestedGuardedPathBound.
