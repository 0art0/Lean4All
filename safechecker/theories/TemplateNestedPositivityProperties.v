(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity.

(** The selected recursive prefix covers exactly the parameters which can
    contain the current block. Its length is metadata, not execution fuel. *)
Lemma nested_template_prefix_bound kn args :
 nested_template_prefix kn args <= #|args|.
Proof.
 induction args as [|a args ih]; cbn; [lia|].
 destruct (nested_template_prefix kn args); [destruct (template_no_ind_occ kn a)|]; lia.
Qed.

Lemma nested_template_prefix_suffix kn args :
 forallb (template_no_ind_occ kn) (skipn (nested_template_prefix kn args) args) = true.
Proof.
 induction args as [|a args ih]; [reflexivity|].
 cbn [nested_template_prefix].
 destruct (nested_template_prefix kn args) eqn:prefix.
 - destruct (template_no_ind_occ kn a) eqn:absent; cbn; cbn in ih;
   rewrite ?absent, ?ih; reflexivity.
 - cbn. exact ih.
Qed.

Lemma nested_template_prefix_minimal kn args n :
 forallb (template_no_ind_occ kn) (skipn n args) = true ->
 nested_template_prefix kn args <= n.
Proof.
 revert n. induction args as [|a args ih]; intros n absent; [cbn; lia|].
 destruct n as [|n].
 - cbn in absent. apply andb_prop in absent as [head tail].
   specialize (ih 0 tail). cbn [nested_template_prefix].
   assert (nested_template_prefix kn args = 0) by lia. rewrite H, head. lia.
 - cbn in absent. specialize (ih n absent). cbn [nested_template_prefix].
   destruct (nested_template_prefix kn args); [destruct (template_no_ind_occ kn a)|]; lia.
Qed.

From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.SafeChecker Require Import PartialFixpointGraph.
From Partial Require Import Util Partial PFix.

Lemma nested_template_prefix_candidates lower upper candidate (bounded : lower <= upper) :
 In candidate (seq lower (S upper - lower)) <-> lower <= candidate <= upper.
Proof. rewrite in_seq. lia. Qed.

Section PrefixSearch.
Context (f : forall q, orec nested_template_request nested_template_response (nested_template_response q))
 (heads : list nested_template_head) (bound : nested_bound) (rec : list bool) (depth : nat) (ind marker : inductive)
 (u : Instance.t) (md : Ast.Env.mutual_inductive_body) (actual sources : list Ast.term).
Let attempt n := nested_template_constructors heads bound rec depth ind marker u md n actual sources.
Let search candidates := nested_template_prefixes heads bound rec depth ind marker u md actual sources candidates.

Lemma nested_template_prefixes_sound candidates :
 orec_returns f (search candidates) true ->
 exists n, In n candidates /\ orec_returns f (attempt n) true.
Proof.
 induction candidates as [|n candidates ih]; cbn [search nested_template_prefixes].
 - intro execution. apply orec_returns_ret_inv in execution. discriminate.
 - intro execution. apply orec_returns_bind_inv in execution.
   destruct execution as [accepted [checked continued]].
   destruct accepted.
   + exists n. split; [left; reflexivity|exact checked].
   + destruct (ih continued) as [chosen [member checked']].
     exists chosen. split; [right; exact member|exact checked'].
Qed.

Lemma nested_template_prefixes_complete candidates
 (terminates : forall n, In n candidates -> exists accepted, orec_returns f (attempt n) accepted)
 (success : exists n, In n candidates /\ orec_returns f (attempt n) true) :
 orec_returns f (search candidates) true.
Proof.
 induction candidates as [|n candidates ih].
 - destruct success as [chosen [member _]]. contradiction.
 - destruct success as [chosen [[same|member] checked]].
   + subst chosen. cbn [search nested_template_prefixes].
     eapply orec_returns_bind; [exact checked|constructor].
   + destruct (terminates n (or_introl eq_refl)) as [accepted tested].
     cbn [search nested_template_prefixes].
     eapply orec_returns_bind; [exact tested|].
     destruct accepted; [constructor|].
     apply ih.
     * intros k present. apply terminates. right. exact present.
     * exists chosen. split; assumption.
Qed.

Lemma nested_template_prefixes_total candidates
 (terminates : forall n, In n candidates -> exists accepted, orec_returns f (attempt n) accepted) :
 exists accepted, orec_returns f (search candidates) accepted.
Proof.
 induction candidates as [|n candidates ih].
 - exists false. constructor.
 - destruct (terminates n (or_introl eq_refl)) as [accepted tested].
   destruct accepted.
   + exists true. cbn [search nested_template_prefixes].
     eapply orec_returns_bind; [exact tested|constructor].
   + destruct ih as [result continued].
     * intros k present. apply terminates. right. exact present.
     * exists result. cbn [search nested_template_prefixes].
       eapply orec_returns_bind; [exact tested|exact continued].
Qed.
End PrefixSearch.

(** Every declaratively admissible prefix is enumerated; increasing the
    prefix also preserves the checked absence/closedness of the suffix. *)
Lemma nested_template_prefix_cover kn npars args chosen
 (within : chosen <= npars)
 (absent : forallb (template_no_ind_occ kn) (skipn chosen args) = true) :
 In chosen (seq (nested_template_prefix kn (firstn npars args))
   (S npars - nested_template_prefix kn (firstn npars args))).
Proof.
 assert (bound : nested_template_prefix kn (firstn npars args) <= npars).
 { eapply Nat.le_trans; [apply nested_template_prefix_bound|].
   rewrite length_firstn. lia. }
 apply (proj2 (nested_template_prefix_candidates _ _ _ bound)). split; [|exact within].
 apply nested_template_prefix_minimal. rewrite skipn_firstn_comm.
 generalize (npars - chosen) as count.
 revert absent. generalize (skipn chosen args).
 intros xs valid count. revert xs valid.
 induction count; intros [|x xs] valid; cbn; try reflexivity.
 cbn in valid. apply andb_prop in valid as [head tail].
 rewrite head. cbn. apply IHcount. exact tail.
Qed.

Lemma nested_template_prefix_suffix_monotone kn depth args lower upper
 (increases : lower <= upper)
 (valid : forallb (nested_template_absent kn depth) (skipn lower args) = true) :
 forallb (nested_template_absent kn depth) (skipn upper args) = true.
Proof.
 replace upper with ((upper - lower) + lower) by lia.
 rewrite <- (Stdlib.Lists.List.skipn_skipn (upper - lower) lower args).
 apply forallb_skipn. exact valid.
Qed.
