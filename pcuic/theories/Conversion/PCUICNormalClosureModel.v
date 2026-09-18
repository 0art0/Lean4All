(* Distributed under the terms of the MIT license. *)
(** A checked model of the closure lemma.

   [COMPLETENESS_PLAN.md] (section 3) proves completeness of the deep
   comparator from normalization derivations alone, through a closure lemma:
   equality of normal forms is stable under related closures. This file
   proves that lemma for a small model, to fix the architecture before the
   development for the full calculus: the lambda fragment of the PCUIC
   syntax, an untyped weak-head step ([wh1]: beta and its congruence), and a
   deep normalization derivation ([nfd], [nfne]) that reduces to weak-head
   normal form and then normalizes under the binder or along the spine.

   [clos] relates a variable to itself, two instances [g.[σ]] and [g'.[σ']]
   of sources with the same normal form under pointwise related
   substitutions, and two applications of related closures. The proof has
   the shape planned for the real judgments.

   - [sim], the one-step simulation, by induction on the closure alone: a
     weak-head step of the left closure is matched by a reduction of the right
     one to a related closure, and an abstraction on the left applied to a
     related argument is matched likewise. No derivation is measured. A
     variable of the source is replaced by its closure without any step being
     taken, and an argument met along a neutral source becomes a closure.
   - [closure_red], the reduction case, from [sim] along the reduction and
     [whn_lrel]: a closure whose left side is a weak-head normal form is
     LEFT-STRUCTURED ([lrel]), the right side being reduced only as far as
     its head: a variable; an abstraction that is an instance of a source,
     against the unreduced right closure; or a neutral application, against an
     application of the right side.
   - [closure_nf], the normal forms, by induction on the size of the left
     derivation, from the reduction case: the right derivation, which is never
     measured, is transported along the reduction the reduction case returns,
     and a neutral on the left forces a neutral on the right ([lrel_wne],
     [lrel_nfne]).

   Arguments are never normalized before they are used; they stay closures.
   No conversion is inverted. The model has no typing, no eta, no irrelevant
   test and no neutral type inference. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICInstConv.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

Inductive nform := NRel (i : nat) | NLam (b : nform) | NApp (f a : nform).

Inductive wh1 : term -> term -> Type :=
| wh_beta na A b a : wh1 (tApp (tLambda na A b) a) (b {0 := a})
| wh_app f f' a : wh1 f f' -> wh1 (tApp f a) (tApp f' a).
Derive Signature for wh1.

Inductive nfd : term -> nform -> Type :=
| nfd_step t u n : wh1 t u -> nfd u n -> nfd t n
| nfd_lam na A b nb : nfd b nb -> nfd (tLambda na A b) (NLam nb)
| nfd_ne t n : nfne t n -> nfd t n
with nfne : term -> nform -> Type :=
| nfne_rel i : nfne (tRel i) (NRel i)
| nfne_app f a nf na : nfne f nf -> nfd a na -> nfne (tApp f a) (NApp nf na).
Derive Signature for nfd nfne.

Fixpoint nfd_size {t n} (d : nfd t n) : nat :=
  match d with
  | nfd_step _ _ _ _ d => S (nfd_size d)
  | nfd_lam _ _ _ _ d => S (nfd_size d)
  | nfd_ne _ _ d => S (nfne_size d)
  end
with nfne_size {t n} (d : nfne t n) : nat :=
  match d with
  | nfne_rel _ => 1
  | nfne_app _ _ _ _ df da => S (nfne_size df + nfd_size da)
  end.

(* Determinism. *)
Lemma wh1_det {t u v} : wh1 t u -> wh1 t v -> u = v.
Proof.
  intro h. revert v. induction h; intros v h'; depelim h'.
  - reflexivity.
  - depelim h'.
  - depelim h.
  - now rw (IHh _ h').
Qed.

Lemma nfne_nostep {t n u} : nfne t n -> wh1 t u -> False.
Proof.
  intro h. revert u. induction h; intros u s; depelim s.
  - depelim h.
  - exact (IHh _ s).
Qed.

Lemma nfd_step_inv {t u n} (d : nfd t n) : wh1 t u -> { d' : nfd u n | nfd_size d' < nfd_size d }.
Proof.
  intro s. destruct d.
  - rw (wh1_det s w). exists d. cbn. lia.
  - depelim s.
  - exfalso. exact (nfne_nostep n0 s).
Qed.

(* Instantiation and application spines. *)
Lemma wh1_inst σ {t u} : wh1 t u -> wh1 t.[σ] u.[σ].
Proof.
  induction 1; cbn.
  - replace ((b {0 := a}).[σ]) with ((b.[up 1 σ]) {0 := a.[σ]}) by now sigma.
    apply wh_beta.
  - now apply wh_app.
Qed.

Lemma wh1_mkApps {f f'} l : wh1 f f' -> wh1 (mkApps f l) (mkApps f' l).
Proof. revert f f'. induction l; cbn; intros f f' h; [exact h|]. apply IHl. now apply wh_app. Qed.

Local Open Scope sigma_scope.

(* ---------------------------------------------------------------------- *)
(* Second architecture: application is a congruence of the relation, the
   steps inside the function position are collected, and the relation on
   weak-head normal forms is left-structured with the right side unreduced. *)

Inductive clos : term -> term -> Type :=
| c_rel i : clos (tRel i) (tRel i)
| c_clos g g' n σ σ' : nfd g n -> nfd g' n -> (forall x, clos (σ x) (σ' x)) -> clos g.[σ] g'.[σ']
| c_app f f' a a' : clos f f' -> clos a a' -> clos (tApp f a) (tApp f' a').

Lemma clos_shift {t t'} : clos t t' -> clos t.[↑] t'.[↑].
Proof.
  induction 1 as [i|g g' n σ σ' S S' hs IH|f f' a a' hf IHf ha IHa].
  - cbn. apply c_rel.
  - rw !inst_assoc. exact (c_clos g g' n _ _ S S' IH).
  - cbn. now apply c_app.
Qed.

Lemma clos_up {σ σ'} : (forall x, clos (σ x) (σ' x)) -> forall x, clos ((⇑ σ) x) ((⇑ σ') x).
Proof.
  intros h [|x]; [apply c_rel|]. unfold up, subst_compose. cbn. apply clos_shift, h.
Qed.

Lemma clos_cons {a a' σ σ'} : clos a a' -> (forall x, clos (σ x) (σ' x)) ->
  forall x, clos ((a ⋅ σ) x) ((a' ⋅ σ') x).
Proof. intros ha h [|x]; [exact ha|exact (h x)]. Qed.

(* Reductions, indexed by their length. *)
Inductive redn : nat -> term -> term -> Type :=
| red_refl t : redn 0 t t
| red_step n t u v : wh1 t u -> redn n u v -> redn (S n) t v.

Definition red t u := ∑ n, redn n t u.

Lemma redn_trans {n m t u v} : redn n t u -> redn m u v -> redn (n + m)%nat t v.
Proof. induction 1; [auto|]. intro h. cbn. eapply red_step; [eassumption|auto]. Qed.

Lemma red_trans {t u v} : red t u -> red u v -> red t v.
Proof. intros [n r] [m r']. exists (n + m)%nat. exact (redn_trans r r'). Qed.

Lemma redn_inst σ {n t u} : redn n t u -> redn n t.[σ] u.[σ].
Proof. induction 1; [apply red_refl|eapply red_step; [exact (wh1_inst σ w)|exact IHX]]. Qed.

Lemma red_inst σ {t u} : red t u -> red t.[σ] u.[σ].
Proof. intros [n r]. exists n. exact (redn_inst σ r). Qed.

Lemma redn_app a {n t u} : redn n t u -> redn n (tApp t a) (tApp u a).
Proof. induction 1; [apply red_refl|eapply red_step; [exact (wh_app _ _ a w)|exact IHX]]. Qed.

Lemma red_app a {t u} : red t u -> red (tApp t a) (tApp u a).
Proof. intros [n r]. exists n. exact (redn_app a r). Qed.

Lemma red_one {t u} : wh1 t u -> red t u.
Proof. intro w. exists 1. eapply red_step; [exact w|apply red_refl]. Qed.

Lemma red_id t : red t t.
Proof. exists 0. apply red_refl. Qed.

Lemma nfd_red_of {t u m} (r : red t u) (d : nfd t m) : nfd u m.
Proof.
  destruct r as [n r]. induction r; [exact d|]. apply IHr. exact (proj1_sig (nfd_step_inv d w)).
Qed.

(* The inversions of the sources, as reductions of this kind. *)
Lemma src_lam_inv {g nb} : nfd g (NLam nb) -> ∑ na A b, red g (tLambda na A b) × nfd b nb.
Proof.
  intro d. remember (NLam nb) as n eqn:e.
  induction d as [t u n w d IH|na A b nb' d _|t n s].
  - destruct (IH e) as (na & A & b & r & db). exists na, A, b. split; [|exact db].
    exact (red_trans (red_one w) r).
  - injection e as ->. exists na, A, b. split; [apply red_id|exact d].
  - subst n. inversion s.
Qed.

Lemma src_rel_inv {g i} : nfd g (NRel i) -> red g (tRel i).
Proof.
  intro d. remember (NRel i) as n eqn:e.
  induction d as [t u n w d IH|na A b nb' d _|t n s].
  - exact (red_trans (red_one w) (IH e)).
  - discriminate e.
  - subst n. inversion s; subst. apply red_id.
Qed.

Lemma src_app_inv {g nf na} : nfd g (NApp nf na) -> ∑ f a, red g (tApp f a) × nfne f nf × nfd a na.
Proof.
  intro d. remember (NApp nf na) as n eqn:e.
  induction d as [t u n w d IH|na0 A b nb' d _|t n s].
  - destruct (IH e) as (f & a & r & hf & ha). exists f, a. repeat split; try assumption.
    exact (red_trans (red_one w) r).
  - discriminate e.
  - subst n. inversion s; subst. eexists _, _. repeat split; try eassumption. apply red_id.
Qed.

(* Weak-head normal forms. *)
Inductive wne : term -> Type :=
| wne_rel i : wne (tRel i)
| wne_app f a : wne f -> wne (tApp f a).
Derive Signature for wne.

Definition whn (t : term) : Type := wne t + (∑ na A b, t = tLambda na A b).

Lemma wne_nostep {t u} : wne t -> wh1 t u -> False.
Proof.
  intro h. revert u. induction h; intros u s; depelim s.
  - depelim h.
  - exact (IHh _ s).
Qed.

Lemma whn_nostep {t u} : whn t -> wh1 t u -> False.
Proof.
  intros [h|(na & A & b & ->)] s; [exact (wne_nostep h s)|depelim s].
Qed.

Lemma whn_redn {n t u} : whn t -> redn n t u -> u = t.
Proof. intros h r. destruct r; [reflexivity|]. exfalso. exact (whn_nostep h w). Qed.

Lemma redn_step_inv {n t u W} : redn n t W -> whn W -> wh1 t u -> ∑ m, (n = S m) × redn m u W.
Proof.
  intros r hW s. destruct r as [t|n t u0 v w r].
  - exfalso. exact (whn_nostep hW s).
  - exists n. split; [reflexivity|]. now rw (wh1_det s w).
Qed.

(* The steps taken inside the function position. *)
Lemma red_app_inv {n F A W} (R : redn n (tApp F A) W) : whn W ->
  ∑ F0 nF n2, redn nF F F0 × redn n2 (tApp F0 A) W × (nF + n2 <= n)%nat ×
    ((∑ na B b, F0 = tLambda na B b) + (wne F0 × (W = tApp F0 A))).
Proof.
  intro hW. remember (tApp F A) as t eqn:et. revert F et.
  induction R as [t|n t u v w R IH]; intros F ->.
  - exists F, 0, 0. repeat split; [apply red_refl|apply red_refl|lia|]. right.
    destruct hW as [h|(na & B & b & e)]; [|discriminate e].
    depelim h. now split.
  - depelim w.
    + exists (tLambda na A0 b), 0, (S n). repeat split; [apply red_refl| |lia|].
      * eapply red_step; [apply wh_beta|exact R].
      * left. now do 3 eexists.
    + destruct (IH hW _ eq_refl) as (F0 & nF & n2 & RF & R2 & hs & hc).
      exists F0, (S nF), n2. repeat split; [eapply red_step; eassumption|exact R2|lia|exact hc].
Qed.

(* The left-structured relation. *)
Inductive lrel : term -> term -> Type :=
| l_rel i : lrel (tRel i) (tRel i)
| l_lam na A b nb g' σ σ' : nfd b nb -> nfd g' (NLam nb) -> (forall x, clos (σ x) (σ' x)) ->
    lrel (tLambda na A b).[σ] g'.[σ']
| l_app F T'F a a' : wne F -> lrel F T'F -> clos a a' -> lrel (tApp F a) (tApp T'F a').

Derive Signature for lrel.

Lemma lrel_lam_inv {na B b T'} : lrel (tLambda na B b) T' ->
  ∑ b0 nb g' σ σ', (b = b0.[up 1 σ]) × (T' = g'.[σ']) × nfd b0 nb × nfd g' (NLam nb) ×
    (forall x, clos (σ x) (σ' x)).
Proof.
  intro h. remember (tLambda na B b) as t eqn:et.
  destruct h as [i|na0 A0 b0 nb g' σ σ' Sb Sg hs|F T'F a a' hne hl ha]; try discriminate et.
  cbn in et. injection et as _ _ eb. exists b0, nb, g', σ, σ'. repeat split; try assumption. now symmetry.
Qed.

Definition red_out (T' W : term) : Type := ∑ T'0, red T' T'0 × lrel W T'0.

Lemma beta_inst (σ : nat -> term) b a : (b.[up 1 σ]) {0 := a} = b.[a ⋅ σ].
Proof.
  unfold subst1. rw subst0_inst inst_assoc. apply inst_ext.
  rw (up_Up σ) subst_consn_tip. now rw Up_comp.
Qed.

(* One-step simulation: a step of the left closure is matched by a reduction
   of the right one, and an abstraction on the left can be applied. By
   induction on the closure alone. *)
Definition sim_prop (F F' : term) : Type :=
  (forall T1, wh1 F T1 -> ∑ T'1, clos T1 T'1 × red F' T'1) ×
  (forall na B b, F = tLambda na B b -> forall A A', clos A A' ->
     ∑ T'1, clos (b {0 := A}) T'1 × red (tApp F' A') T'1).

Lemma sim {F F'} (H : clos F F') : sim_prop F F'.
Proof.
  induction H as [i|g g' m σ σ' S S' hs IHH|F F' A A' HF IHF HA _].
  - split; [intros T1 w; depelim w|intros na B b e; discriminate e].
  - revert g' S'. induction S as [t u m w S1 _|na B b nb Sb _|t m s]; intros g' S'.
    + split.
      * intros T1 w1. rw -(wh1_det (wh1_inst σ w) w1).
        exists g'.[σ']. split; [exact (c_clos u g' m σ σ' S1 S' hs)|apply red_id].
      * intros na B b e. exfalso. pose proof (wh1_inst σ w) as w1. rw e in w1. depelim w1.
    + split; [intros T1 w; cbn in w; depelim w|].
      intros na0 B0 b0 e A A' hA. cbn in e. injection e as _ _ <-.
      destruct (src_lam_inv S') as (na' & B' & b' & rg' & Sb').
      exists b'.[A' ⋅ σ']. rw beta_inst. split.
      * exact (c_clos b b' nb _ _ Sb Sb' (clos_cons hA hs)).
      * refine (red_trans (red_app A' (red_inst σ' rg')) _). cbn.
        refine (red_trans (red_one (wh_beta _ _ _ _)) _). rw beta_inst. apply red_id.
    + revert g' S'. induction s as [y|f c nf nc sf IHf Sc]; intros g' S'.
      * pose proof (red_inst σ' (src_rel_inv S')) as r'. cbn in r'.
        destruct (IHH y) as [h1 h2]. split.
        -- intros T1 w. destruct (h1 T1 w) as (T'1 & hc & r). exists T'1. split; [exact hc|exact (red_trans r' r)].
        -- intros na B b e A A' hA. destruct (h2 na B b e A A' hA) as (T'1 & hc & r).
           exists T'1. split; [exact hc|exact (red_trans (red_app A' r') r)].
      * destruct (src_app_inv S') as (f' & c' & r' & sf' & Sc').
        pose proof (red_inst σ' r') as r''. cbn in r''.
        assert (hA : clos c.[σ] c'.[σ']) by exact (c_clos c c' nc σ σ' Sc Sc' hs).
        destruct (IHf f' (nfd_ne _ _ sf')) as [h1 h2].
        split; [|intros na B b e; discriminate e].
        intros T1 w. cbn in w. depelim w.
        -- match goal with
           | e : tLambda _ _ _ = f.[σ] |- _ => destruct (h2 _ _ _ (eq_sym e) _ _ hA) as (T'1 & hc & r)
           | e : f.[σ] = tLambda _ _ _ |- _ => destruct (h2 _ _ _ e _ _ hA) as (T'1 & hc & r)
           end.
           exists T'1. split; [exact hc|exact (red_trans r'' r)].
        -- destruct (h1 _ w) as (T'F & hc & r).
           exists (tApp T'F c'.[σ']). split; [exact (c_app _ _ _ _ hc hA)|].
           exact (red_trans r'' (red_app _ r)).
  - destruct IHF as [h1 h2]. split; [|intros na B b e; discriminate e].
    intros T1 w. depelim w.
    + destruct (h2 _ _ _ eq_refl _ _ HA) as (T'1 & hc & r). exists T'1. now split.
    + destruct (h1 _ w) as (T'F & hc & r).
      exists (tApp T'F A'). split; [exact (c_app _ _ _ _ hc HA)|exact (red_app _ r)].
Qed.

(* Along a reduction. *)
Lemma sim_red {n T W} (R : redn n T W) : forall T', clos T T' -> ∑ T'1, clos W T'1 × red T' T'1.
Proof.
  induction R as [t|n t u v w R IH]; intros T' H.
  - exists T'. split; [exact H|apply red_id].
  - destruct ((sim H).1 u w) as (T'1 & hc & r). destruct (IH T'1 hc) as (T'2 & hc2 & r2).
    exists T'2. split; [exact hc2|exact (red_trans r r2)].
Qed.

(* A closure whose left side is a weak-head normal form is left-structured. *)
Lemma whn_lrel {W T'} (H : clos W T') : whn W -> red_out T' W.
Proof.
  induction H as [i|g g' m σ σ' S S' hs IHH|F F' A A' HF IHF HA _]; intro hW.
  - exists (tRel i). split; [apply red_id|apply l_rel].
  - revert g' S' hW. induction S as [t u m w S1 _|na B b nb Sb _|t m s]; intros g' S' hW.
    + exfalso. exact (whn_nostep hW (wh1_inst σ w)).
    + exists g'.[σ']. split; [apply red_id|exact (l_lam na B b nb g' σ σ' Sb S' hs)].
    + revert g' S' hW. induction s as [y|f c nf nc sf IHf Sc]; intros g' S' hW.
      * destruct (IHH y hW) as (T'0 & r & hl). exists T'0. split; [|exact hl].
        exact (red_trans (red_inst σ' (src_rel_inv S')) r).
      * destruct (src_app_inv S') as (f' & c' & r' & sf' & Sc').
        assert (hA : clos c.[σ] c'.[σ']) by exact (c_clos c c' nc σ σ' Sc Sc' hs).
        cbn in hW. destruct hW as [hne|(?&?&?&e)]; [|discriminate e]. depelim hne.
        destruct (IHf f' (nfd_ne _ _ sf') (inl hne)) as (T'F & r & hl).
        exists (tApp T'F c'.[σ']). split; [|now apply l_app].
        refine (red_trans (red_inst σ' r') _). cbn. exact (red_app _ r).
  - destruct hW as [hne|(?&?&?&e)]; [|discriminate e]. depelim hne.
    destruct (IHF (inl hne)) as (T'F & r & hl).
    exists (tApp T'F A'). split; [exact (red_app _ r)|now apply l_app].
Qed.

Theorem closure_red {T T'} (H : clos T T') {W n} (R : redn n T W) : whn W -> red_out T' W.
Proof.
  intro hW. destruct (sim_red R T' H) as (T'1 & hc & r).
  destruct (whn_lrel hc hW) as (T'0 & r0 & hl). exists T'0. split; [exact (red_trans r r0)|exact hl].
Qed.

(* ---------------------------------------------------------------------- *)
(* Normal forms, from the reduction case. *)

Lemma nfne_wne {t n} : nfne t n -> wne t.
Proof. induction 1; [apply wne_rel|now apply wne_app]. Qed.

(* A derivation reduces its subject to a weak-head normal form and then
   normalizes it, within its size. *)
Lemma nfd_whn {T N} (D : nfd T N) :
  ∑ n W, redn n T W × whn W × ∑ DW : nfd W N, (n + nfd_size DW <= nfd_size D)%nat.
Proof.
  induction D as [t u m w D IH|na A b nb D _|t m s].
  - destruct IH as (n & W & R & hW & DW & hs).
    exists (S n), W. repeat split; [eapply red_step; eassumption|exact hW|].
    exists DW. cbn. lia.
  - exists 0, (tLambda na A b). repeat split; [apply red_refl|right; now do 3 eexists|].
    exists (nfd_lam na A b nb D). lia.
  - exists 0, t. repeat split; [apply red_refl|left; exact (nfne_wne s)|].
    exists (nfd_ne t m s). lia.
Qed.

Lemma nfd_expand {t u m} : red t u -> nfd u m -> nfd t m.
Proof.
  intros [n r] d. induction r; [exact d|]. eapply nfd_step; [eassumption|auto].
Qed.

(* A neutral on the left forces a neutral on the right. *)
Lemma lrel_wne {F T'} : lrel F T' -> wne F -> ∑ F', red T' F' × wne F'.
Proof.
  induction 1 as [i|na A b nb g' σ σ' Sb Sg hs|F T'F a a' hne hl IH ha]; intro h.
  - exists (tRel i). split; [apply red_id|apply wne_rel].
  - cbn in h. depelim h.
  - destruct (IH hne) as (F' & r & hF'). exists (tApp F' a'). split; [exact (red_app a' r)|now apply wne_app].
Qed.

Lemma nfd_wne_inv {t N} (D : nfd t N) : wne t -> { d : nfne t N | nfne_size d < nfd_size D }.
Proof.
  intro h. destruct D.
  - exfalso. exact (wne_nostep h w).
  - depelim h.
  - exists n0. cbn. lia.
Qed.

Lemma nfd_lambda_inv {na A b N} (D : nfd (tLambda na A b) N) :
  ∑ nb (Db : nfd b nb), (N = NLam nb) × (nfd_size Db < nfd_size D).
Proof.
  depelim D.
  - match goal with H : wh1 (tLambda _ _ _) _ |- _ => depelim H end.
  - eexists _, D. split; [reflexivity|cbn; lia].
  - match goal with H : nfne (tLambda _ _ _) _ |- _ => depelim H end.
Qed.

Section Nf.
Context (k : nat).
Context (IHk : forall T T' (H : clos T T') N N' (D : nfd T N), nfd_size D <= k -> nfd T' N' -> N = N').

Lemma lrel_nfne {F T'} (hl : lrel F T') : wne F ->
  forall nF N' (dF : nfne F nF), nfne_size dF <= S k -> nfd T' N' -> nF = N'.
Proof.
  induction hl as [i|na A b nb g' σ σ' Sb Sg hs|F T'F a a' hne hl IH ha]; intros h nF N' dF hk D'.
  - depelim dF. destruct (nfd_wne_inv D' (wne_rel i)) as [d' _]. depelim d'. reflexivity.
  - cbn in h. depelim h.
  - depelim dF. cbn in hk.
    destruct (lrel_wne hl hne) as (F' & r & hF').
    pose proof (nfd_red_of (red_app a' r) D') as D'1.
    destruct (nfd_wne_inv D'1 (wne_app _ a' hF')) as [d' _]. depelim d'.
    f_equal.
    + refine (IH hne _ _ dF ltac:(lia) _). exact (nfd_expand r (nfd_ne _ _ d')).
    + match goal with da : nfd a _, da' : nfd a' _ |- _ =>
        exact (IHk _ _ ha _ _ da ltac:(lia) da') end.
Qed.

End Nf.

Theorem closure_nf k : forall T T' (H : clos T T') N N' (D : nfd T N), nfd_size D <= k ->
  nfd T' N' -> N = N'.
Proof.
  induction k as [|k IHk].
  { intros T T' H N N' D hk. exfalso. destruct D; cbn in hk; lia. }
  intros T T' H N N' D hk D'.
  destruct (nfd_whn D) as (n & W & R & hW & DW & hs).
  destruct (closure_red H R hW) as (T'0 & r0 & hl).
  pose proof (nfd_red_of r0 D') as D'0.
  destruct hl as [i|na A b nb g' σ σ' Sb Sg hs0|F T'F a a' hne hl ha].
  - destruct (nfd_wne_inv DW (wne_rel i)) as [d _]. destruct (nfd_wne_inv D'0 (wne_rel i)) as [d' _].
    depelim d. depelim d'. reflexivity.
  - destruct (src_lam_inv Sg) as (na' & A' & b' & rg' & Sb').
    pose proof (nfd_red_of (red_inst σ' rg') D'0) as D'1. cbn in DW, D'1.
    destruct (nfd_lambda_inv DW) as (nb1 & Db & -> & hb).
    destruct (nfd_lambda_inv D'1) as (nb2 & Db' & -> & _).
    f_equal.
    assert (eu : forall (τ : nat -> term) t, t.[⇑ τ] = t.[up 1 τ]) by (intros; now sigma).
    pose proof (IHk _ _ (c_clos b b' nb _ _ Sb Sb' (clos_up hs0))) as hK.
    rw (eu σ b) (eu σ' b') in hK.
    refine (hK _ _ Db _ Db').
    exact (proj1 (Nat.lt_succ_r _ _) (Nat.lt_le_trans _ _ _ hb
      (Nat.le_trans _ _ _ (Nat.le_trans _ _ _ (Nat.le_add_l _ _) hs) hk))).
  - destruct (nfd_wne_inv DW (wne_app _ a hne)) as [d hd].
    refine (lrel_nfne k IHk (l_app F T'F a a' hne hl ha) (wne_app _ a hne) _ _ d ltac:(lia) D'0).
Qed.

Theorem closure_lemma' T T' N N' : clos T T' -> nfd T N -> nfd T' N' -> N = N'.
Proof. intros H D D'. exact (closure_nf (nfd_size D) T T' H N N' D (le_n _) D'). Qed.

