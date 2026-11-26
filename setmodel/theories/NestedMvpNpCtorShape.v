(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4 (run 135): the constructors of an np-compiled
    original body are [mvp_np_tctor]s with the moved parameters before the
    first occurrence

    For a target body [nested_declaration_body tg u o params j
    (mvp_original_body (mvp_np_body gs b))] whose moved parameters [gs] do
    not mention [kn], every constructor is [mvp_np_tctor c] for a source
    constructor [c] of [b], with [#|gs| <= mvp_first_occ (rev (args c ++ gs))]:
    the premise [hct]/[hctb] of ModelNestedTauCapNpC.v / ModelNestedTauCapNpB.v.
    Additive: nothing existing is edited.  No axiom, no admitted statement. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpInfer NestedMvpIContainer NestedMvpTarget NestedMvpNonUniform.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

From MetaRocq.SetModel Require Import NestedMvpNonUniform NestedMvpNpCapSyn.

Set Default Goal Selector "!".

Section NpCtorShape.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Lemma mvp_first_occ_noocc_app (A T : context) :
  (forall d, In d A -> no_ind_occ kn d.(decl_type)) -> #|A| <= mvp_first_occ Σ kn (A ++ T).
Proof.
  induction A as [|d A IH]; intros h; [cbn; lia|]. cbn.
  rewrite /mvp_genuine (h d (or_introl eq_refl)) andb_false_r /=.
  have := IH (fun d' hd => h d' (or_intror hd)). lia.
Qed.

Lemma mvp_np_first_occ (gs : context) (c : constructor_body) :
  (forall d, In d gs -> no_ind_occ kn d.(decl_type)) ->
  #|gs| <= mvp_first_occ Σ kn (List.rev (c.(cstr_args) ++ gs)).
Proof.
  intros h. rewrite List.rev_app_distr -(List.length_rev gs). apply mvp_first_occ_noocc_app.
  intros d hd. apply h. now apply List.in_rev.
Qed.

Lemma mvp_np_body_ctors (gs : context) (tg : kername) (u : Instance.t) (o : nat) (params : list nested_binder)
    (j : nat) (b : one_inductive_body) :
  (forall d, In d gs -> no_ind_occ kn d.(decl_type)) ->
  forall k (t : constructor_body), nth_error (nested_declaration_body tg u o params j
                 (mvp_original_body Σ kn target md (mvp_np_body gs b))).(ind_ctors) k = Some t ->
  exists c, t = mvp_np_tctor Σ kn target md gs tg u o params j b.(ind_sort) c /\
    #|gs| <= mvp_first_occ Σ kn (List.rev (c.(cstr_args) ++ gs)).
Proof.
  intros h k t ht. cbn in ht. rewrite !nth_error_map in ht.
  destruct (nth_error (ind_ctors b) k) as [c|] eqn:hc; cbn in ht; [|discriminate].
  injection ht as <-. exists c. split; [reflexivity|]. now apply mvp_np_first_occ.
Qed.

End NpCtorShape.
