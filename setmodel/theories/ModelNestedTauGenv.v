(** * The τ reading of a nested block with captures (milestone G6b, S1)

    A nested block [kn] whose keys capture constructor fields is not read as
    its compiled target [tg]/[mt] ([nested_step]) but as the image of the
    target family under the value translation τ of [ModelNestedTau.v]:

    - [nested_tau_step]: [mkInd kn j] is [tau_img j] of the target family at
      the same parameters and indices ([j] below the number of source
      bodies); constructors and branches are those of [nested_step] (a
      constructor value only depends on its tag and fields).
    - [tau_target_genv]: the same reading under the target name: the target
      interpretation [block_step g tg mt] where every family of [tg] is
      replaced by its τ-image.  [nested_tau_step] is its renaming
      ([nested_tau_step_rename_on]), so a source term is read by
      [nested_tau_step] as its compiled renaming is read by
      [tau_target_genv].
    - [tau_img_agree], [nested_tau_step_ok]: τ-images, hence these
      interpretations, only depend on the instance through the values of
      its universes ([genv_ok]).

    No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedNewInd ModelNestedTau ModelNestedTauCopy.

Module ModelNestedTauGenv (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauCopy.ModelNestedTauCopy Z C.
Import L.
Import Tau.
Import TauCopy.
Set Default Goal Selector "!".

Module TauGenv.

(** ** τ only depends on the valuation through the values of the universes *)
Section Agree.
Context (g : genv) (hg : genv_ok g) (kn : kername) (md : mutual_inductive_body) (sel : nat -> bool)
 (caps : nat -> nat) (nopi : tau_nopib kn md sel = true)
 (u : Instance.t) (v : valuation) (u' : Instance.t) (v' : valuation)
 (agree : vagree (subst_instance_valuation u v) (subst_instance_valuation u' v')) (As : list ZFSet).

Lemma tau_fields_agree (P : nested_pred tau_point) T : forall q E E' values values',
 tau_nopi_fieldsb kn sel (abstract_instance md.(ind_universes)) md.(ind_npars) q T = true ->
 (forall i, E i ≡ E' i) ->
 tau_fields g kn md sel u v P q E T values values' -> tau_fields g kn md sel u' v' P q E' T values values'.
Proof.
 induction T as [|d T IH]; intros q E E' [|a values] [|a' values'] np ext h; cbn in h |- *; try (destruct h; fail).
 - exact ttS.
 - cbn in np. apply andb_prop in np as [np nrest]. destruct h as [f rest].
   split; [|refine (IH _ _ _ _ _ nrest _ rest); apply scons_ext; [reflexivity|exact ext]].
   unfold tau_field in *.
   destruct (classify_ifield kn sel (abstract_instance md.(ind_universes)) md.(ind_npars) q d.(decl_type)).
   + refine (transpS (fun l => P (b, (l, (a, a')))) _ f). apply ST.map_eqS. intros t _.
     exact (trans (interp_agree g _ _ t E hg agree) (interp_ext g _ t E E' ext)).
   + discriminate np.
   + destruct f as [m e]. split; [|exact e].
     exact (transpS (fun X => a ∈ X) (trans (interp_agree g _ _ _ E hg agree) (interp_ext g _ _ E E' ext)) m).
Qed.

Lemma tau_operator_agree (P : nested_pred tau_point) p :
 tau_operator g kn md sel caps u v As P p -> tau_operator g kn md sel caps u' v' As P p.
Proof.
 destruct p as [b [I [x y]]]. unfold tau_operator. cbn.
 destruct (sel b); [|intro h; exact h]. destruct (nth_error md.(ind_bodies) b) as [body|] eqn:eb; [|intro h; exact h].
 intros [k step]. exists k. destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:ck; [|exact step].
 destruct step as [values [values' [fit [idx rest]]]]. exists values, values'.
 have h1 := proj1 (forallb_forall _ _) nopi body (nth_error_In _ _ eb). cbn beta in h1.
 have np := proj1 (forallb_forall _ _) h1 cd (nth_error_In _ _ ck). cbn beta in np.
 assert (pe : forall i, penv g (subst_instance_valuation u v) md As i ≡ penv g (subst_instance_valuation u' v') md As i).
 { exact (penv_agree _ _ _ _ _ _ (tagree_vagree g _ _ _ hg agree)). }
 split; [exact (tau_fields_agree P _ _ _ _ _ _ np pe fit)|split; [|exact rest]].
 refine (trans _ idx). unfold cindices. apply ST.map_eqS. intros t _.
 refine (trans (interp_agree g _ _ t _ hg (vagree_sym _ _ agree)) _). apply interp_ext. intro i.
 exact (tenv_agree g _ g _ (ctel cd) _ _ values (tagree_vagree g _ _ _ hg (vagree_sym _ _ agree)) (fun i => sym (pe i)) i).
Qed.

Lemma tau_rel_agree p : tau_rel g kn md sel caps u v As p -> tau_rel g kn md sel caps u' v' As p.
Proof.
 revert p. refine (nested_lfp_least _ (tau_rel g kn md sel caps u' v' As) _). intros p step.
 apply (nested_lfp_closed _ (tau_operator_mono g kn md sel caps u' v' As)). exact (tau_operator_agree _ _ step).
Qed.
End Agree.

Lemma tau_img_agree (g : genv) (hg : genv_ok g) kn md sel caps (nopi : tau_nopib kn md sel = true)
 u1 u2 v1 v2 As b Is : inst_agree u1 u2 v1 v2 ->
 tau_img g kn md sel caps u1 v1 As b Is ≡ tau_img g kn md sel caps u2 v2 As b Is.
Proof.
 intro ia. have va := vagree_inst _ _ _ _ ia. unfold tau_img.
 destruct (nth_error md.(ind_bodies) b) as [body|]; [|reflexivity].
 rewrite (lvl_vagree _ _ body.(ind_sort) va).
 pose proof hg as hg'. destruct hg' as [_ [hi _]].
 apply comp_ext; [reflexivity| |]; intros y [x [hx r]]; exists x; split.
 - exact (transpS (fun A => x ∈ A) (hi _ _ _ _ _ _ ia) hx).
 - exact (tau_rel_agree g hg kn md sel caps nopi u1 v1 u2 v2 va As _ r).
 - exact (transpS (fun A => x ∈ A) (sym (hi _ _ _ _ _ _ ia)) hx).
 - exact (tau_rel_agree g hg kn md sel caps nopi u2 v2 u1 v1 (vagree_sym _ _ va) As _ r).
Qed.

(** ** The interpretations *)

(** The τ-image of the target family [j], at parameters and indices. *)
Definition tau_ind (gt : genv) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
 (j : nat) (u : Instance.t) (v : valuation) (args : list ZFSet) : ZFSet :=
 tau_img gt tg mt xpredT caps u v (firstn mt.(ind_npars) args) j (skipn mt.(ind_npars) args).

Definition tau_target_genv (g : genv) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat) : genv :=
 let gt := block_step g tg mt in
 mk_genv gt.(g_const)
  (fun ind u v args => if ind.(inductive_mind) == tg
     then tau_ind gt tg mt caps ind.(inductive_ind) u v args
     else gt.(g_ind) ind u v args)
  gt.(g_ctor) gt.(g_branch).

Definition nested_tau_step (g : genv) (kn tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
 (nb : nat) : genv :=
 let gt := block_step g tg mt in
 mk_genv g.(g_const)
  (fun ind u v args => if ind.(inductive_mind) == kn
     then (if ind.(inductive_ind) <? nb then tau_ind gt tg mt caps ind.(inductive_ind) u v args else ∅)
     else g.(g_ind) ind u v args)
  (nested_step g kn tg mt nb).(g_ctor) (nested_step g kn tg mt nb).(g_branch).

Lemma tau_ind_agree g tg mt caps (hg : genv_ok g) (nopi : tau_nopib tg mt xpredT = true) j u1 u2 v1 v2 args :
 inst_agree u1 u2 v1 v2 ->
 tau_ind (block_step g tg mt) tg mt caps j u1 v1 args ≡ tau_ind (block_step g tg mt) tg mt caps j u2 v2 args.
Proof.
 intro ia. exact (tau_img_agree _ (block_step_ok g tg mt hg) tg mt xpredT caps nopi u1 u2 v1 v2 _ j _ ia).
Qed.

Lemma tau_target_genv_ok g tg mt caps : genv_ok g -> tau_nopib tg mt xpredT = true ->
 genv_ok (tau_target_genv g tg mt caps).
Proof.
 intros hg nopi. destruct (block_step_ok g tg mt hg) as [tc [ti [tk tb]]].
 split; [exact tc|split; [|split; [exact tk|exact tb]]]. cbn.
 intros ind *. intro ia. destruct (_ == tg); [exact (tau_ind_agree g tg mt caps hg nopi _ _ _ _ _ _ ia)|exact (ti _ _ _ _ _ _ ia)].
Qed.

Lemma nested_tau_step_ok g kn tg mt caps nb : genv_ok g -> tau_nopib tg mt xpredT = true ->
 genv_ok (nested_tau_step g kn tg mt caps nb).
Proof.
 intros hg nopi. destruct (nested_step_ok g kn tg mt nb hg) as [sc [_ [sk sb]]].
 pose proof hg as hg'. destruct hg' as [hc [hi _]].
 split; [exact hc|split; [|split; [exact sk|exact sb]]]. cbn.
 intros ind *. intro ia. destruct (_ == kn); [|exact (hi _ _ _ _ _ _ ia)].
 destruct (_ <? nb); [exact (tau_ind_agree g tg mt caps hg nopi _ _ _ _ _ _ ia)|reflexivity].
Qed.

(** The source reading is the renaming of the reading under the target
    name. *)
Lemma nested_tau_step_rename_on (g : genv) kn tg mt caps nb :
 GR.genv_rename_on (src_ind_ok kn tg nb) (GR.rename_to kn tg)
   (nested_tau_step g kn tg mt caps nb) (tau_target_genv g tg mt caps).
Proof.
 split; [intros; reflexivity|].
 split; [|split]; intros [m i]; intros *;
   rw /src_ind_ok /kn_bounded /nested_tau_step /tau_target_genv /nested_step /block_step /ind_of /ctor_of /branch_of
      /nested_map_inductive /GR.rename_to /=;
   repeat first [ match goal with |- context [?a == ?b] => destruct (eqb_spec a b) end
                | match goal with |- context [?a <? ?b] => destruct (Nat.ltb_spec a b) end ];
   cbn; intros; first [reflexivity | discriminate | congruence].
Qed.

(** The two readings agree with the target interpretation off the block. *)
Lemma tau_target_genv_agree g tg mt caps :
 genv_agree (fun c => negb (c == tg)) (tau_target_genv g tg mt caps) (block_step g tg mt).
Proof.
 split; [intros; reflexivity|]. split; [|split; intros; reflexivity].
 intros ind u v args. cbn. destruct (_ == tg); [discriminate|reflexivity].
Qed.

End TauGenv.
End ModelNestedTauGenv.
