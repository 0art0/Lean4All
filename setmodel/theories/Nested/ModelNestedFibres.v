(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect MetaRocq.Utils.utils MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory.
Require MetaRocq.SetModel.Nested.ModelNestedPaths MetaRocq.SetModel.Nested.NestedFixedPoint.

(* ---- run 212: merged from ModelNestedPathBound.v ---- *)
Module ModelNestedPathBound.
(** W-bounds for reachable fibres. No universe bound is placed on the decoded
    family indices, or on the union of all fibres' nonrecursive data. *)
Import Stdlib.ssr.ssreflect.
Import MetaRocq.Utils.utils.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.Nested.ModelNestedPaths.
Module ModelNestedPathBound (Import Z : IZFU).
Include ModelNestedPaths.ModelNestedPaths Z.
Import L.
Set Default Goal Selector "!".
Section Bound.
Context (C P : nat) (NR : ZFSet -> nat -> ZFSet)
 (Dom : ZFSet -> nat -> nat -> ZFSet -> ZFSet)
 (child : ZFSet -> nat -> nat -> ZFSet -> ZFSet -> ZFSet)
 (mkv : ZFSet -> nat -> ZFSet -> (nat -> ZFSet -> ZFSet) -> ZFSet)
 (root : ZFSet).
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
 (value_inj : forall i c c' nr nr' h h', Valid i -> c < C -> c' < C -> nr ∈ NR i c -> nr' ∈ NR i c' ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ∈ 𝕍 n) ->
   (forall p d, p < P -> d ∈ Dom i c' p nr' -> h' p d ∈ 𝕍 n) ->
   mkv i c nr h ≡ mkv i c' nr' h' -> c ≡ c' ∧ nr ≡ nr' ∧
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ≡ h' p d)).
Let valid k path := nested_path_valid C P NR Dom child root Valid root_valid child_valid k path.
Let small k := nested_paths_small C P NR Dom child root Valid root_valid child_valid n NR_small Dom_small k.
Theorem nested_reachable_bound :
 exS (nat -> ZFSet -> ZFSet) (fun B => (forall k path, B k path ∈ 𝕍 n) ∧
 (forall k path c nr h, path ∈ paths k -> c < C -> nr ∈ NR (index k path) c ->
   (forall p d, p < P -> d ∈ Dom (index k path) c p nr ->
     h p d ∈ B (S k) (nested_path_step path c nr p d)) ->
   mkv (index k path) c nr h ∈ B k path)).
Proof.
 destruct (W_bound_nat n nested_path_kinds nested_path_result nested_path_data P
   nested_path_domain nested_path_child nested_path_value) as [B [bounded closed]].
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
 - intros k kind kind' nr nr' h h' hk hk' same hnr hnr' hh hh' equal.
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
   destruct (value_inj _ _ _ _ _ _ _ (valid _ _ hr) (ltS_lt _ _ hc) (ltS_lt _ _ hc') nr_in nr_in' hs hs' values)
     as [ctors [data children]].
   split; [exact (fequal (fun c => ⟨path;tag c⟩) ctors)|]. split; [exact data|].
   intros p d hp hd. apply (children _ _ hp).
   exact (transpS (fun X => d ∈ X) (nested_path_domain_eq _ _ _ _ _ (ltS_lt _ _ hc)) hd).
 - exists B. split; [exact bounded|]. intros k path c nr h hr hc hnr children.
   have nr_in := transpS (fun X => nr ∈ X) (sym (nested_path_data_eq _ _ _ hc)) hnr.
   assert (ready : forall p d, p < P -> d ∈ nested_path_domain k ⟨path;tag c⟩ p nr ->
     h p d ∈ B (S k) (nested_path_child k ⟨path;tag c⟩ p nr d)).
   { intros p d hp hd. refine (transpS (fun X => h p d ∈ B (S k) X)
       (sym (nested_path_child_eq _ _ _ _ _ _)) _).
     apply (children _ _ hp). exact (transpS (fun X => d ∈ X) (nested_path_domain_eq _ _ _ _ _ hc) hd). }
   have result := closed _ _ _ _ (nested_path_kinds_in _ _ _ hr hc) nr_in ready.
   refine (transpS (fun X => X ∈ B k path) (nested_path_value_eq _ _ _ _ _ hc) _).
   exact (transpS (fun X => nested_path_value k ⟨path;tag c⟩ nr h ∈ B k X) (pfst_pair _ _) result).
Qed.
End Bound.
End ModelNestedPathBound.
End ModelNestedPathBound.

(* ---- run 212: host file ModelNestedFibres.v ---- *)
(** Least fixed-point families with large administrative indices. Each fibre
    is small in the value universe; the index set and the union of all local
    constructor data need not be. Constructor values are supplied explicitly,
    so erased administrative prefixes need not be reintroduced. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint.
Import ModelNestedFibres.ModelNestedPathBound.
Module ModelNestedFibres (Import Z : IZFU).
Include ModelNestedPathBound.ModelNestedPathBound Z.
Import L.
Set Default Goal Selector "!".
Section Fibres.
Context (C P : nat) (NR : ZFSet -> nat -> ZFSet)
 (Dom : ZFSet -> nat -> nat -> ZFSet -> ZFSet)
 (child : ZFSet -> nat -> nat -> ZFSet -> ZFSet -> ZFSet)
 (mkv : ZFSet -> nat -> ZFSet -> (nat -> ZFSet -> ZFSet) -> ZFSet)
 (Valid : ZFSet -> SProp).
Definition nested_fibre_operator (R : nested_pred (ZFSet * ZFSet)) : nested_pred (ZFSet * ZFSet) :=
 fun ix => Valid ix.1 ∧ exS nat (fun c => ltS c C ∧ (∃ nr ∈ NR ix.1 c,
 exS (nat -> ZFSet -> ZFSet) (fun h =>
 (forall p d, p < P -> d ∈ Dom ix.1 c p nr -> R (child ix.1 c p nr d, h p d)) ∧
 ix.2 ≡ mkv ix.1 c nr h))).
Lemma nested_fibre_operator_mono : nested_mono nested_fibre_operator.
Proof.
 intros R S included [i x] [valid [c [hc [nr [hnr [h [children value]]]]]]].
 split; [exact valid|]. exists c. split; [exact hc|]. exists nr. split; [exact hnr|].
 exists h. split; [intros p d hp hd; exact (included _ (children _ _ hp hd))|exact value].
Qed.
Context (n : nat)
 (child_valid : forall i c p nr d, Valid i -> c < C -> p < P -> nr ∈ NR i c ->
   d ∈ Dom i c p nr -> Valid (child i c p nr d))
 (NR_small : forall i c, Valid i -> c < C -> NR i c ∈ 𝕍 n)
 (Dom_small : forall i c p nr, Valid i -> c < C -> p < P -> nr ∈ NR i c -> Dom i c p nr ∈ 𝕍 n)
 (value_ext : forall i c nr h h', Valid i -> c < C -> nr ∈ NR i c ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ∈ 𝕍 n) ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ≡ h' p d) -> mkv i c nr h ≡ mkv i c nr h')
 (value_small : forall i c nr h, Valid i -> c < C -> nr ∈ NR i c ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ∈ 𝕍 n) -> mkv i c nr h ∈ 𝕍 n)
 (value_inj : forall i c c' nr nr' h h', Valid i -> c < C -> c' < C -> nr ∈ NR i c -> nr' ∈ NR i c' ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ∈ 𝕍 n) ->
   (forall p d, p < P -> d ∈ Dom i c' p nr' -> h' p d ∈ 𝕍 n) ->
   mkv i c nr h ≡ mkv i c' nr' h' -> c ≡ c' ∧ nr ≡ nr' ∧
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ≡ h' p d)).
Lemma nested_fibre_values_small :
 nested_le (nested_lfp nested_fibre_operator) (fun ix => ix.2 ∈ 𝕍 n).
Proof.
 apply nested_lfp_least. intros [i x] [valid [c [hc [nr [hnr [h [children value]]]]]]].
 refine (transpS (fun X => X ∈ 𝕍 n) (sym value) _).
 exact (value_small _ _ _ _ valid (ltS_lt _ _ hc) hnr children).
Qed.
Definition nested_fibre_set i := ZFcomp (𝕍 n) (fun x => nested_lfp nested_fibre_operator (i,x)).
Lemma nested_fibre_membership i x : x ∈ nested_fibre_set i ↔ nested_lfp nested_fibre_operator (i,x).
Proof.
 split; [intro present; apply ZFincomp in present; exact (sndS present)|].
 intro present. apply ZFincomp. split; [exact (nested_fibre_values_small _ present)|exact present].
Qed.
Lemma nested_fibre_path_bound root B
 (closed : forall k path c nr h, path ∈ nested_paths C P NR Dom child root k -> c < C ->
   nr ∈ NR (nested_path_index C P child root k path) c ->
   (forall p d, p < P -> d ∈ Dom (nested_path_index C P child root k path) c p nr ->
     h p d ∈ B (S k) (nested_path_step path c nr p d)) ->
   mkv (nested_path_index C P child root k path) c nr h ∈ B k path) :
 nested_le (nested_lfp nested_fibre_operator) (fun ix => forall k path,
 path ∈ nested_paths C P NR Dom child root k -> nested_path_index C P child root k path ≡ ix.1 ->
 ix.2 ∈ B k path).
Proof.
 apply nested_lfp_least. intros [i x] [valid [c [hc [nr [hnr [h [children value]]]]]]].
 intros k path path_in equal. cbn in equal |- *. destruct equal.
 refine (transpS (fun X => X ∈ B k path) (sym value) _).
 apply closed; [exact path_in|exact (ltS_lt _ _ hc)|exact hnr|].
 intros p d hp hd. apply (children p d hp hd (S k) (nested_path_step path c nr p d)).
 - exact (nested_path_step_in C P NR Dom child root k path c nr p d path_in (ltS_lt _ _ hc) hp hnr hd).
 - exact (nested_path_index_step C P child root k path c nr p d (ltS_lt _ _ hc) hp).
Qed.
Theorem nested_fibre_set_small i : Valid i -> nested_fibre_set i ∈ 𝕍 n.
Proof.
 intro valid. destruct (nested_reachable_bound C P NR Dom child mkv i Valid valid child_valid n
   NR_small Dom_small value_ext value_small value_inj) as [B [bounded closed]].
 assert (root_in : ∅ ∈ nested_paths C P NR Dom child i 0) by (apply inSetSingl; reflexivity).
 assert (bound : forall x, nested_lfp nested_fibre_operator (i,x) -> x ∈ B 0 ∅).
 { intros x hx. exact (nested_fibre_path_bound i B closed _ hx 0 ∅ root_in ltac:(reflexivity)). }
 assert (equal : nested_fibre_set i ≡ ZFcomp (B 0 ∅) (fun x => nested_lfp nested_fibre_operator (i,x))).
 { apply ZFext; intros x hx.
   - apply nested_fibre_membership in hx. apply ZFincomp. split; [exact (bound _ hx)|exact hx].
   - apply ZFincomp in hx. apply nested_fibre_membership. exact (sndS hx). }
 exact (transpS (fun X => X ∈ 𝕍 n) (sym equal) (setComp_sorting n (bounded 0 ∅))).
Qed.
Theorem nested_fibre_set_equation i x : x ∈ nested_fibre_set i ↔
 nested_fibre_operator (fun ix => ix.2 ∈ nested_fibre_set ix.1) (i,x).
Proof.
 split; intro hx.
 - apply nested_fibre_membership in hx.
   refine (nested_fibre_operator_mono _ _ _ _ (nested_lfp_unfold _ nested_fibre_operator_mono _ hx)).
   intros [j y] hy. apply nested_fibre_membership. exact hy.
 - apply nested_fibre_membership. apply (nested_lfp_closed _ nested_fibre_operator_mono).
   refine (nested_fibre_operator_mono _ _ _ _ hx).
   intros [j y] hy. apply nested_fibre_membership in hy. exact hy.
Qed.
Theorem nested_fibre_set_induction (Q : ZFSet -> ZFSet -> SProp) :
 (forall i x, nested_fibre_operator (fun ix => ix.2 ∈ nested_fibre_set ix.1 ∧ Q ix.1 ix.2) (i,x) -> Q i x) ->
 forall i x, x ∈ nested_fibre_set i -> Q i x.
Proof.
 intros step i x hx. apply nested_fibre_membership in hx.
 refine (nested_lfp_ind _ nested_fibre_operator_mono (fun ix => Q ix.1 ix.2) _ _ hx).
 intros [j y] hy. apply step. refine (nested_fibre_operator_mono _ _ _ _ hy).
 intros [a b] [hb hQ]. split; [apply nested_fibre_membership; exact hb|exact hQ].
Qed.
End Fibres.

(** Restricting the bound construction to an invariant set of indices does
    not restrict the inductive family at those indices. In particular, a
    small copy need not bound an unreachable, larger original family. *)
Section GuardErasure.
Context (C P : nat) (NR : ZFSet -> nat -> ZFSet)
 (Dom : ZFSet -> nat -> nat -> ZFSet -> ZFSet)
 (child : ZFSet -> nat -> nat -> ZFSet -> ZFSet -> ZFSet)
 (mkv : ZFSet -> nat -> ZFSet -> (nat -> ZFSet -> ZFSet) -> ZFSet)
 (Valid : ZFSet -> SProp)
 (child_valid : forall i c p nr d, Valid i -> c < C -> p < P -> nr ∈ NR i c ->
   d ∈ Dom i c p nr -> Valid (child i c p nr d)).
Let guarded := nested_fibre_operator C P NR Dom child mkv Valid.
Let full := nested_fibre_operator C P NR Dom child mkv (fun _ => TrueS).
Lemma nested_fibre_forget_guard : nested_le (nested_lfp guarded) (nested_lfp full).
Proof.
 apply nested_lfp_least. intros ix [valid constructors].
 apply (nested_lfp_closed full (nested_fibre_operator_mono C P NR Dom child mkv (fun _ => TrueS))).
 split; [exact ttS|exact constructors].
Qed.
Lemma nested_fibre_restore_guard : nested_le (nested_lfp full)
 (fun ix => Valid ix.1 -> nested_lfp guarded ix).
Proof.
 apply nested_lfp_least.
 intros [i x] [_ [c [hc [nr [hnr [h [children value]]]]]]] valid.
 apply (nested_lfp_closed guarded (nested_fibre_operator_mono C P NR Dom child mkv Valid)).
 split; [exact valid|]. exists c. split; [exact hc|]. exists nr. split; [exact hnr|].
 exists h. split; [|exact value]. intros p d hp hd. apply (children _ _ hp hd).
 exact (child_valid _ _ _ _ _ valid (ltS_lt _ _ hc) hp hnr hd).
Qed.
Theorem nested_fibre_guard_irrelevant i x : Valid i ->
 nested_lfp guarded (i,x) ↔ nested_lfp full (i,x).
Proof.
 intro valid. split; [exact (nested_fibre_forget_guard _)|].
 intro present. exact (nested_fibre_restore_guard _ present valid).
Qed.
Theorem nested_fibre_source_membership n
 (small : forall i c nr h, Valid i -> c < C -> nr ∈ NR i c ->
   (forall p d, p < P -> d ∈ Dom i c p nr -> h p d ∈ 𝕍 n) -> mkv i c nr h ∈ 𝕍 n)
 i x : Valid i ->
 x ∈ nested_fibre_set C P NR Dom child mkv Valid n i ↔ nested_lfp full (i,x).
Proof.
 intro valid. split; intro present.
 - apply (fstS (nested_fibre_guard_irrelevant i x valid)).
   exact (fstS (nested_fibre_membership C P NR Dom child mkv Valid n small i x) present).
 - apply (sndS (nested_fibre_membership C P NR Dom child mkv Valid n small i x)).
   exact (sndS (nested_fibre_guard_irrelevant i x valid) present).
Qed.
End GuardErasure.
End ModelNestedFibres.

(* ---- run 212: merged from ModelNestedObservedFamily.v ---- *)
Module ModelNestedObservedFamily.
(** An auxiliary family indexed by an observed type. Its indices range over a
    universe, while each fibre is small in that same universe. The fixed point
    uses the original one-field constructor representation; no captured payload
    is included in its index or values. *)
Import Stdlib.ssr.ssreflect.
Import MetaRocq.Utils.utils.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.Nested.NestedFixedPoint.
Module ModelNestedObservedFamily (Import Z : IZFU).
Include ModelNestedFibres.ModelNestedFibres Z.
Import L.
Set Default Goal Selector "!".
Definition observed_data (A : ZFSet) (_ : nat) := A.
Definition observed_domain (_ : ZFSet) (_ _ : nat) (_ : ZFSet) := ∅.
Definition observed_value (_ : ZFSet) (_ : nat) x (_ : nat -> ZFSet -> ZFSet) := ⟨tag 0;enc [x]⟩.
Lemma observed_value_small n A c nr h : A ∈ 𝕍 n -> c < 1 -> nr ∈ observed_data A c ->
 (forall p d, p < 0 -> d ∈ observed_domain A c p nr -> h p d ∈ 𝕍 n) -> observed_value A c nr h ∈ 𝕍 n.
Proof.
 intros small _ present _. apply setMkPair_sorting; [apply tag_in_univ|].
 apply enc_in_univ. split; [exact (ZFuniv_trans _ _ _ present small)|exact ttS].
Qed.
Definition observed_child (_ : ZFSet) (_ _ : nat) (_ _ : ZFSet) := ∅.
Definition observed_family n := nested_fibre_set 1 0 observed_data observed_domain observed_child observed_value (fun A => A ∈ 𝕍 n) n.
Theorem observed_family_small n A : A ∈ 𝕍 n -> observed_family n A ∈ 𝕍 n.
Proof.
 intro valid. unfold observed_family. refine (nested_fibre_set_small 1 0 observed_data observed_domain observed_child observed_value
   (fun A => A ∈ 𝕍 n) n _ _ _ _ (observed_value_small n) _ A valid).
 - intros i c p nr d hi hc hp. lia.
 - intros i c hi hc. exact hi.
 - intros i c p nr hi hc hp. lia.
 - intros; reflexivity.
 - intros i c c' nr nr' h h' hi hc hc' hn hn' hh hh' equal.
   assert (c = c') by lia. subst c'. split; [reflexivity|].
   have tuple := enc_inj [nr] [nr'] eq_refl (sndS (pair_inj _ _ _ _ equal)).
   split; [exact (fequal (fun l => nth 0 l ∅) tuple)|]. intros p d hp. lia.
Qed.
Theorem observed_family_values n A x : x ∈ observed_family n A ↔
 A ∈ 𝕍 n ∧ (∃ a ∈ A, x ≡ ⟨tag 0;enc [a]⟩).
Proof.
 split; intro present.
 - apply (fstS (nested_fibre_set_equation 1 0 observed_data observed_domain observed_child observed_value (fun A => A ∈ 𝕍 n) n
     (observed_value_small n) A x)) in present.
   destruct present as [valid [c [hc [a [ha [h [children value]]]]]]].
   split; [exact valid|]. exists a. split; [exact ha|exact value].
 - apply (sndS (nested_fibre_set_equation 1 0 observed_data observed_domain observed_child observed_value (fun A => A ∈ 𝕍 n) n
     (observed_value_small n) A x)).
   destruct present as [valid [a [ha value]]]. split; [exact valid|].
   exists 0. split; [apply lt_ltS; lia|]. exists a. split; [exact ha|].
   exists (fun _ _ => ∅). split; [intros p d hp; lia|exact value].
Qed.
Lemma observed_constructor n A a : A ∈ 𝕍 n -> a ∈ A ->
 ⟨tag 0;enc [a]⟩ ∈ observed_family n A.
Proof.
 intros valid present. apply (sndS (observed_family_values _ _ _)).
 split; [exact valid|]. exists a. split; [exact present|reflexivity].
Qed.
Definition observed_case (branch : ZFSet -> ZFSet) value := branch (dnth 0 (psnd value)).
Lemma observed_case_constructor branch a :
 observed_case branch ⟨tag 0;enc [a]⟩ ≡ branch a.
Proof.
 unfold observed_case. apply fequal.
 refine (trans (fequal (dnth 0) (psnd_pair _ _)) _). apply pfst_pair.
Qed.
Theorem observed_dependent_elimination n A (B : ZFSet -> ZFSet) branch :
 (forall a, a ∈ A -> branch a ∈ B ⟨tag 0;enc [a]⟩) ->
 forall value, value ∈ observed_family n A -> observed_case branch value ∈ B value.
Proof.
 intros step value present. apply (fstS (observed_family_values _ _ _)) in present.
 destruct present as [_ [a [ha value_eq]]].
 refine (transpS (fun value => observed_case branch value ∈ B value) (sym value_eq) _).
 exact (transpS (fun result => result ∈ B ⟨tag 0;enc [a]⟩)
   (sym (observed_case_constructor _ _)) (step _ ha)).
Qed.
End ModelNestedObservedFamily.
End ModelNestedObservedFamily.
