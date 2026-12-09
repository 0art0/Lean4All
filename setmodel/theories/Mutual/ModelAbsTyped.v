(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping
  PCUICCases PCUICCtxInst.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelAbsSem ModelFix ModelFixOk ModelAbsSyntax.

(** * Replacing recursive calls, semantically, relative to typing

    [ModelAbsSem.abstract_sem] replaces every call by its induction hypothesis
    at every assignment of the variables.  For a recursive family of
    propositions the two differ at arguments outside their domains, so the
    replacement is only sound where the arguments are typed.  The typed
    replacement property [PabsT0] is stated and proved with the soundness
    induction ([ModelSound]); this file holds the facts on blocks of
    fixpoints that its use needs: the domains of spines along products, the
    kernel's induction hypotheses, and the call site of a branch. *)

Module ModelAbsTyped (Import Z : IZFU).
Include ModelFixOk.ModelFixOk Z.
Import L.

Set Default Goal Selector "!".

Lemma dsetn_env g v m t γ γ' e : (forall i, γ i ≡ γ' i) -> e ∈ dsetn g v m t γ -> e ∈ dsetn g v m t γ'.
Proof.
  induction m as [|m IH] in t, γ, γ', e |- *; [intros hγ he; exact he|].
  up_induct t. intros hγ he.
  destruct t; try (exfalso; exact nu); try (cbn in he; destruct (ZFinempty _ he)).
  destruct (Sort.is_propositional sB) eqn:hs; [cbn in he; rw hs in he; destruct (ZFinempty _ he)|].
  destruct (fstS (in_dsetn_prod _ _ _ _ _ _ _ _ _ _ hs) he) as [a [ha [e' [he' ee]]]].
  refine (transpS (fun x => x ∈ _) (sym ee) _).
  apply pair_in_dsetn; [exact hs|exact (transpS (fun X => a ∈ X) (interp_ext _ _ _ _ _ hγ) ha)|].
  refine (IH _ _ _ _ _ he'). intros [|i]; [reflexivity|apply hγ].
Qed.

(** The arguments of a spine along a telescope of assumptions, each in its
    annotated domain, form a tuple of the products of the telescope. *)
Lemma spine_ArgsIn_dsetn_tel g v Δt s T σ args E :
  Forall (fun d => d.(decl_body) = None) Δt -> #|args| = #|Δt| -> Sort.is_propositional s = false ->
  ArgsIn g v E (app_spine_tel Δt s T σ args) ->
  tup (map (interp g v E) args) ∈
    dsetn g v #|Δt| (it_mkProd_or_LetIn (List.rev Δt) s T) (ctx_env #|σ| (map (interp g v E) σ) E).
Proof.
  induction Δt as [|d Δt IH] in σ, args |- *; intros hd hl hs hin; destruct args as [|a args];
    cbn in hl; try discriminate; [cbn; apply inSetSingl; reflexivity|].
  inversion hd as [|? ? hb hd']; subst. cbn in hin. rw hb in hin. cbn in hin. destruct hin as [ha hin].
  have e : forall s0 t0, it_mkProd_or_LetIn [d] s0 t0 = tProd d.(decl_name) d.(decl_sort) s0 d.(decl_type) t0
    by (intros; rw /it_mkProd_or_LetIn /= /mkProd_or_LetIn hb //).
  cbn [List.rev length map tup]. rw it_mkProd_or_LetIn_app e.
  apply pair_in_dsetn.
  - rw it_sort_of_prod_propositional. exact hs.
  - exact (transpS (fun X => _ ∈ X) (interp_subst_list _ _ _ _ _) ha).
  - refine (dsetn_env _ _ _ _ _ _ _ _ (IH (a :: σ) args hd' ltac:(lia) hs hin)).
    intros [|i]; cbn; unfold ctx_env; cbn; [reflexivity|].
    destruct (Nat.ltb_spec i #|σ|); destruct (Nat.ltb_spec (S i) (S #|σ|)); try lia; [reflexivity|].
    reflexivity.
Qed.

Lemma spine_ArgsIn_dsetn g v Δ s T args E :
  Forall (fun d => d.(decl_body) = None) Δ -> #|args| = #|Δ| -> Sort.is_propositional s = false ->
  ArgsIn g v E (app_spine Δ s T args) ->
  tup (map (interp g v E) args) ∈ dsetn g v #|Δ| (it_mkProd_or_LetIn Δ s T) E.
Proof.
  intros hd hl hs hin. unfold app_spine in hin.
  have h := spine_ArgsIn_dsetn_tel g v (List.rev Δ) s T [] args E (Forall_rev hd)
              ltac:(rw List.length_rev; exact hl) hs hin.
  rw List.rev_involutive List.length_rev in h. refine (dsetn_env _ _ _ _ _ _ _ _ h).
  intros i. unfold ctx_env. cbn. rw Nat.sub_0_r. reflexivity.
Qed.

(** ** The induction hypotheses of a branch, syntactically

    Their telescopes are assumptions, and their indices do not mention the
    [m + 1 + q] variables between the type of the recursive argument at
    position [m] and the [q]-th hypothesis. *)
Definition ihs_ok (ihs : list FixShape.ih_entry) : Prop :=
  forall q e, nth_error ihs q = Some e ->
    Forall (fun d => d.(decl_body) = None) e.(FixShape.ih_tele) /\
    exists xs, e.(FixShape.ih_idx) = map (lift (e.(FixShape.ih_pos) + 1 + q) #|e.(FixShape.ih_tele)|) xs.

Lemma ih_entries_ok kn npars shapes nidx nB dctx brctx ihs :
  FixShape.ih_entries kn npars shapes nidx nB dctx brctx = Some ihs -> ihs_ok ihs.
Proof.
  intros h q e hq.
  destruct (ih_entries_spec _ _ _ _ _ _ _ _ h q e hq)
    as [m dd decl Δd ind0 u0 args0 s0 Δ T sT i' u' args' sI k' sh hdd hdecl hass hdec hkn hstrip hup hsh hshi hnargs ->].
  cbn. split.
  - apply lift_context_assumptions. exact (strip_prods_ass _ _ _ _ (strip_prods_s_strip _ _ _ _ _ _ hstrip)).
  - exists (skipn npars args'). rw lift_context_length //.
Qed.

Section CallSite.
  Context (g : genv).

  (** ** The call site of a branch

      The kernel's handler [branch_call] meets the call-site hypothesis of
      [AbsHyps] whenever its calls denote what they replace given that their
      arguments are related ([StkRel]) and the arguments of the replacement
      are in their domains: the fixed arguments are variables, the recursive
      argument [y b̄] is a variable applied to arguments of the replacement,
      the index arguments are forced by [b̄] ([abstract_inj] and the canonical
      preimage [unabs]), and the remaining arguments are arguments of the
      replacement. *)
  Lemma branch_call_site v nloc nfix nB nfixed nrest nidx nidxs ihs BaseRel
    (hbase_ext : forall Bo Ba Bo' Ba', (forall i, Bo i ≡ Bo' i) -> (forall i, Ba i ≡ Ba' i) ->
       BaseRel Bo Ba -> BaseRel Bo' Ba')
    (hbase_loc : forall Bo Ba, BaseRel Bo Ba -> forall i, i < nloc -> Ba (#|ihs| + i) ≡ Bo i)
    (hbase_out : forall Bo Ba, BaseRel Bo Ba -> forall i, nloc + nfix <= i -> Ba (i - nfix + #|ihs|) ≡ Bo i) :
    ihs_ok ihs ->
    (forall k k' stk r Eo Ea so,
       FixShape.branch_call nB nfixed nrest nidx nidxs ihs k k' stk = Some r ->
       AgreeE BaseRel k Eo Ea -> StkRel g v Eo Ea so stk -> ArgsIn g v Ea (spine_annots r) ->
       interp g v Ea r ≡ interp g v Eo (mkApps (tRel (k + nloc + nfix - 1 - k')) so)) ->
    AbsHyps g v nloc nfix #|ihs| (FixShape.branch_call nB nfixed nrest nidx nidxs ihs) BaseRel.
  Proof.
    intros hok hsem.
    have hass : Forall (fun e => Forall (fun d => d.(decl_body) = None) e.(FixShape.ih_tele)) ihs.
    { apply Forall_forall. intros e he. destruct (In_nth_error _ _ he) as [q hq]. exact (proj1 (hok q e hq)). }
    have hcs := branch_call_syn nloc nfix nB nfixed nrest nidx nidxs ihs hass.
    split; [exact hbase_ext|split; [exact hbase_loc|split; [exact hbase_out|]]].
    intros k k' stk r so Eo Ea hc hso ha hin hbox.
    refine (hsem k k' stk r Eo Ea so hc ha (stkrel_of _ _ _ _ _ _ _ _ _ _ _ hso _) hin).
    intros p ao aa hpo hpa.
    (* the shape of the call *)
    destruct (branch_call_shape _ _ _ _ _ _ _ _ _ _ hc) as [hlen [hfx [recarg [jj [bargs [hr [ea [hjj hf]]]]]]]].
    destruct (find_ih_shape _ _ _ _ _ _ _ _ _ _ _ hf)
      as [q [e [hq [_ [hpos [hdef [hlb [hidx [_ [_ er]]]]]]]]]].
    rw Nat.sub_0_r in hq. have hql := nth_error_Some_length hq.
    destruct (hok q e hq) as [hte [xs hxs]].
    set (N1 := nfixed + nth k' nidxs 0) in *.
    set (L := k + #|ihs| - q) in *.
    set (SP := app_spine (lift_context L 0 (FixShape.ih_tele e)) (FixShape.ih_sort e)
                 (lift L #|FixShape.ih_tele e| (FixShape.ih_body e)) (map aa_arg bargs)) in *.
    have hSP : map aa_arg SP = map aa_arg bargs.
    { apply app_spine_args; [exact (lift_context_assumptions _ _ _ hte)|rw length_map lift_context_length //]. }
    have hSPl : #|SP| = #|bargs| by (rw -(length_map aa_arg SP) hSP length_map //).
    have hsp : spine_annots r = SP ++ skipn (N1 + 1) stk by (rw er spine_annots_mkApps //).
    (* the arguments of the replacement denote what their preimages do *)
    assert (hb : forall t a b, nth_error (SP ++ skipn (N1 + 1) stk) t = Some a ->
               FixShape.abstract nloc nfix #|ihs| (FixShape.branch_call nB nfixed nrest nidx nidxs ihs) k [] b =
                 Some a.(aa_arg) -> interp g v Ea a.(aa_arg) ≡ interp g v Eo b).
    { intros t a b ht eb. rw -hsp in ht. destruct (All_nth_error _ _ _ _ _ hbox ht) as [h]. exact (h b eb). }
    assert (hbarg : forall t a b, nth_error bargs t = Some a ->
               FixShape.abstract nloc nfix #|ihs| (FixShape.branch_call nB nfixed nrest nidx nidxs ihs) k [] b =
                 Some a.(aa_arg) -> interp g v Ea a.(aa_arg) ≡ interp g v Eo b).
    { intros t a b ht eb.
      have hm : nth_error (map aa_arg SP) t = Some a.(aa_arg) by rw hSP nth_error_map ht //.
      rw nth_error_map in hm. destruct (nth_error SP t) as [a'|] eqn:ha'; cbn in hm; [|discriminate].
      injection hm as hm. rw -hm in eb |- *. apply (hb t a' b); [|exact eb].
      rw nth_error_app1 //. exact (nth_error_Some_length ha'). }
    (* the recursive argument of the original call *)
    destruct (All2_nth_error_Some_r _ _ hso hr) as [ao_r [hro har]].
    have har' := proj2 (proj2 (proj2 (proj2 (proj2 har)))). rw ea in har'.
    destruct (abs_spine_inv _ _ _ _ (cs_head _ _ _ _ _ hcs) _ _ _ _ har' (or_intror (proj1 hjj)))
      as [i [bo [eao [hfi [evi hbo]]]]].
    have hstb : StkRel g v Eo Ea bo bargs.
    { apply (stkrel_of _ _ _ _ _ _ _ _ _ _ _ hbo). intros t ao' aa' h1 h2.
      exact (hbarg t aa' _ h2 (proj2 (proj2 (proj2 (proj2 (proj2 (All2_nth_error _ _ _ hbo h1 h2))))))). }
    have habs := proj2 (proj2 (proj2 (proj2 (proj2 (All2_nth_error _ _ _ hso hpo hpa))))).
    have hcase : p < nfixed \/ (nfixed <= p < N1) \/ p = N1 \/ N1 < p by lia.
    destruct hcase as [hp|[hp|[hp|hp]]].
    - (* a fixed argument: a variable *)
      destruct (hfx p hp) as [a [ha' ea']]. rw hpa in ha'. injection ha' as <-.
      rw ea' in habs.
      have hj : k + #|ihs| <= k + #|ihs| + nB + nrest + nidx + nfixed - p by lia.
      destruct (abs_rel_inv _ _ _ _ (cs_head _ _ _ _ _ hcs) _ _ _ habs (or_intror hj)) as [i' [-> [hfi' ev]]].
      rw ea' -ev. exact (agree_var g v nloc nfix #|ihs| BaseRel hbase_loc hbase_out k Eo Ea i' ha hfi').
    - (* an index argument: forced by the arguments of the recursive argument *)
      have hix : nth_error (map aa_arg (firstn (nth k' nidxs 0) (skipn nfixed stk))) (p - nfixed) = Some aa.(aa_arg).
      { rw nth_error_map nth_error_firstn_lt; [lia|]. rw nth_error_skipn.
        replace (nfixed + (p - nfixed)) with p by lia. rw hpa //. }
      rw hidx hxs !nth_error_map in hix.
      destruct (nth_error xs (p - nfixed)) as [y|]; cbn in hix; [|discriminate]. injection hix as hix.
      set (n := #|FixShape.ih_tele e|) in *.
      set (s := List.rev (map aa_arg bo)). set (s' := List.rev (map aa_arg bargs)).
      have hsl : #|s| = n by (rw /s List.length_rev length_map (All2_length hbo) hlb //).
      set (w := lift (k + FixShape.ih_pos e + 1) n y).
      have ew : aa.(aa_arg) = subst s' 0 (lift #|ihs| (#|s| + k) w).
      { rw -hix /w hsl simpl_lift; try lia. rw simpl_lift; try lia. f_equal. f_equal. lia. }
      have hss : All2 (fun a a' => FixShape.abstract nloc nfix #|ihs|
                         (FixShape.branch_call nB nfixed nrest nidx nidxs ihs) k [] a = Some a') s s'.
      { apply All2_rev. apply All2_map. eapply All2_impl; [exact hbo|]. intros x x' hx.
        exact (proj2 (proj2 (proj2 (proj2 (proj2 hx))))). }
      have hc' := abstract_subst_clean _ _ _ _ _ (cs_short _ _ _ _ _ hcs) (cs_app _ _ _ _ _ hcs)
                    (cs_lift _ _ _ _ _ hcs) k s s' hss w.
      rw -ew in hc'.
      have he := abstract_inj _ _ _ _ (cs_head _ _ _ _ _ hcs) (cs_inj _ _ _ _ _ hcs) _ _ _ _ _ habs hc' eq_refl.
      assert (hoc : interp g v Eo ao.(aa_arg) ≡ interp g v Eo (subst s 0 (unabs nloc nfix (#|s| + k) w))).
      { refine (trans (sym (interp_erase _ _ _ _)) _). rw he. exact (interp_erase _ _ _ _). }
      refine (trans _ (sym hoc)). rw ew.
      refine (trans (interp_subst_list _ _ _ _ _) (sym (trans (interp_subst_list _ _ _ _ _) _))).
      assert (hvals : map (interp g v Ea) s' ≡ map (interp g v Eo) s).
      { apply map_interp_All2. apply All2_rev. apply All2_map.
        eapply All2_impl; [exact hstb|]. intros x x' [_ hx]. exact hx. }
      have hsl' : #|s'| = #|s| by (rw /s' List.length_rev length_map hlb hsl //).
      rw hsl'. apply sym.
      exact (abstract_nocall_sem g v nloc nfix #|ihs| BaseRel hbase_ext hbase_loc hbase_out (#|s| + k) []
               (unabs nloc nfix (#|s| + k) w) _ _ _ [] (abstract_unabs _ _ _ _ _ _ _)
               (agree_ctx _ hbase_ext _ _ _ #|s| _ _ hvals ha) All2_nil).
    - (* the recursive argument: a variable applied to arguments of the replacement *)
      subst p. rw hpa in hr. injection hr as <-. rw hro in hpo. injection hpo as <-.
      rw ea eao. refine (mkApps_rel g v Eo Ea _ _ _ _ _ hstb).
      rw -evi. exact (agree_var g v nloc nfix #|ihs| BaseRel hbase_loc hbase_out k Eo Ea i ha hfi).
    - (* a remaining argument: an argument of the replacement *)
      apply (hb (#|SP| + (p - (N1 + 1))) aa _); [|exact habs].
      rw nth_error_app2; [lia|]. replace (#|SP| + (p - (N1 + 1)) - #|SP|) with (p - (N1 + 1)) by lia.
      rw nth_error_skipn. replace (N1 + 1 + (p - (N1 + 1))) with p by lia. exact hpa.
  Qed.
End CallSite.

End ModelAbsTyped.
