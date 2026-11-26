(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4 (run 135): the capture hypotheses of the [_np]
    source realization, from the syntactic shape of the target constructors

    [tau_sem_nil_np] (ModelNestedTauNewIndNp.v) and
    [tau_source_realization_np] (ModelNestedTauSourceNp.v) take three
    hypotheses on the leading captures [Cap] of the target body [bt]:
    [Cap_fixed] (every capture field is classified [ik_fixed]), [cap_shape]
    (the first [ncap] fields of every target constructor are [Cap]) and
    [capix_val] (the first [ncap] result indices read back the capture
    values).  Here they are reduced to syntax:
    - [classify_ifield_noocc]: a field without occurrence of the target is
      [ik_fixed], hence [Cap_fixed_of_noocc];
    - [capix_val_rels]: indices that are the variables of the captures,
      [to_extended_list_k (rev Cap) #|rest|] under [rest] further fields,
      read back the capture values, hence [capix_val_of_rels];
    - [cap_shape_of_split]: a constructor whose reversed arguments split
      as [Cap ++ rest] has [firstn ncap (rev args) = Cap].
    Additive: nothing existing is edited.  No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICCtxInst.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelInterp ModelTelescope.
From MetaRocq.SetModel Require Import ModelNestedIndexedRealization ModelNestedTau ModelNestedTauNewIndNp.

Set Default Goal Selector "!".

Module ModelNestedTauCapNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauNewIndNp.ModelNestedTauNewIndNp Z C.
Import L.

Module TauCapNp.

(** A field without occurrence of the target is fixed. *)
Lemma indexed_rec_noocc kt sel uv n depth t : no_ind_occ kt t -> indexed_rec kt sel uv n depth t = None.
Proof.
  destruct t; cbn; try reflexivity.
  move=> /andP [hne _]. move: hne. case: (eqb_spec kt (inductive_mind ind)) => [e|ne] //= _.
  case: (eqb_spec (inductive_mind ind) kt) => [e'|_] //=. by subst.
Qed.

Lemma classify_ifield_noocc kt sel uv n depth t : no_ind_occ kt t -> classify_ifield kt sel uv n depth t = ik_fixed.
Proof.
  intros h. rewrite /classify_ifield (indexed_rec_noocc _ _ _ _ _ _ h).
  destruct t; try reflexivity. cbn in h. move/andP: h => [_ hB].
  case: Sort.is_propositional => //. by rewrite (indexed_rec_noocc _ _ _ _ _ _ hB).
Qed.

Lemma Cap_fixed_of_noocc kt sel uv n (Cap : context) :
  (forall q d, nth_error Cap q = Some d -> no_ind_occ kt d.(decl_type)) ->
  forall q d, nth_error Cap q = Some d -> classify_ifield kt sel uv n (q + 0) d.(decl_type) = ik_fixed.
Proof. intros h q d hd. exact (classify_ifield_noocc _ _ _ _ _ _ (h q d hd)). Qed.

(** The variables of the captures read back the capture values. *)
Lemma capix_val_rels g w γ (Cap rest : context) gv rv :
  Forall (fun d => d.(decl_body) = None) Cap -> #|gv| = #|Cap| ->
  map (interp g w (tenv g w rest (tenv g w Cap γ gv) rv)) (to_extended_list_k (List.rev Cap) #|rest|) ≡ gv.
Proof.
  intros hn hl.
  rewrite -(Nat.add_0_r #|rest|) to_extended_list_k_lift map_map.
  refine (trans (map_eqS_all _ (fun t => interp g w (fun n => tenv g w Cap γ gv n) t) _ _) _).
  { intros t. refine (trans (interp_lift0 _ _ _ _ _) _). apply interp_ext. intros n. exact (tenv_shift _ _ _ _ _ n). }
  apply (to_extended_list_sem g w w (List.rev Cap) γ gv).
  - rewrite context_assumptions_rev hl. clear hl. induction hn as [|d Cap e _ IH]; [reflexivity|].
    cbn. rewrite e. cbn. congruence.
  - intros i _. rewrite List.rev_involutive. reflexivity.
Qed.

(** The [capix_val] hypothesis, from the syntactic shape of a constructor:
    its first [ncap] reversed arguments are [Cap] and its first [ncap]
    result indices are the variables of [Cap]. *)
Lemma capix_val_of_rels g w γ (Cap : context) ncap (t : constructor_body) gv rv :
  Forall (fun d => d.(decl_body) = None) Cap -> #|Cap| = ncap -> #|gv| = ncap ->
  firstn ncap t.(cstr_indices) = to_extended_list_k (List.rev Cap) (#|t.(cstr_args)| - ncap) ->
  ncap <= #|t.(cstr_args)| ->
  map (interp g w (tenv g w (skipn ncap (List.rev t.(cstr_args))) (tenv g w Cap γ gv) rv))
    (firstn ncap t.(cstr_indices)) ≡ gv.
Proof.
  intros hn hl hg ei hle. rewrite ei.
  have -> : #|t.(cstr_args)| - ncap = #|skipn ncap (List.rev t.(cstr_args))| by rewrite length_skipn List.length_rev.
  apply capix_val_rels; [exact hn|congruence].
Qed.

(** The [cap_shape] hypothesis, from a split of the reversed arguments. *)
Lemma cap_shape_of_split (Cap : context) ncap (t : constructor_body) rest :
  #|Cap| = ncap -> List.rev t.(cstr_args) = Cap ++ rest -> firstn ncap (List.rev t.(cstr_args)) = Cap.
Proof. intros hl e. rewrite e -hl firstn_app Nat.sub_diag firstn_O app_nil_r firstn_all //. Qed.

End TauCapNp.
End ModelNestedTauCapNp.
