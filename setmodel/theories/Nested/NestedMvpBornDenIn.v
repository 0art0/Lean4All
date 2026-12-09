(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICReflect.
Require MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.SetModel.Nested.SupportedNestedSpec.
Require MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMutualSyntax.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.NestedMvpBorn Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.

(* ---- run 212: merged from NestedMvpBornDen.v ---- *)
Module NestedMvpBornDen.
(** * Decision F, τ for born keys (run 66): normalisation preserves the
    denotation

    The born normalisation [mvp_born_norm] replaces, innermost first, every
    target-language container occurrence [tInd C u args] whose key [k'] is
    born ([mvp_born_key]) by the reference [mvp_born_ref] to the copy of
    [k'], with the capture arguments followed by the index arguments.

    DESIGN §4 phrased against the model: there is no syntactic τ; the model
    reads a container occurrence through the τ-image of its copy, and the
    per-key statement is the born analogue of [tau_ref_stmt]
    ([ModelNestedTauSource.v]): in the target environment a container
    occurrence and the reference to the copy of its key denote the same set.
    This file proves, for an arbitrary denotation [den] that is a congruence
    on [tInd] arguments (as [interp g w E] is: [g_ind] is applied to the
    denotations of the arguments), that the per-key statement at the final
    table implies that [mvp_born_norm] preserves the denotation of every
    term ([mvp_born_norm_den]).  The base of a key read in an intermediate
    table is its base in the final table ([mvp_base_in_app]), since the
    tables only grow ([mvp_born_norm_ext]).

    No axiom, no admitted statement. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICReflect MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Import MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpBorn.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BornDen.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).

Lemma mvp_badd_in k bs T : In k (mvp_bkeys (mvp_badd k bs T)).
Proof.
  rw /mvp_badd. destruct existsb eqn:e.
  - apply existsb_exists in e as [[k0 c0] [hin he]]. move/andP: he => [hk _]. apply eqb_eq in hk. cbn in hk. subst k0.
    apply in_map_iff. by exists (k, c0).
  - rw /mvp_bkeys map_app. apply in_or_app. right. by left.
Qed.

Lemma mvp_bkeys_prefix_in T E k : In k (mvp_bkeys T) -> In k (mvp_bkeys (T ++ E)).
Proof. rw /mvp_bkeys map_app. intros h. apply in_or_app. by left. Qed.

(** An arbitrary denotation, a congruence on [tInd] arguments. *)
Context {X : Type} (R : X -> X -> Prop) (Rrefl : forall x, R x x) (Rtrans : forall x y z, R x y -> R y z -> R x z).
Context (den : term -> X).
Context (hcong : forall ind u l l', Forall2 (fun a a' => R (den a) (den a')) l l' -> R (den (tInd ind u l)) (den (tInd ind u l'))).
Context (Tf : mvp_btab) (d : nat) (cty : nat -> option nested_binder).

(** The per-key statement at the final table [Tf]: a born container
    occurrence denotes the reference to the copy of its key. *)
Definition mvp_born_key_den : Prop :=
  forall ind u args ind' k' cs bs c b0,
    mvp_born_key Σ target d cty (tInd ind u args) = Some (ind', k', cs, bs) ->
    mvp_bcontainer Σ ind' = Some (c, b0) -> In k' (mvp_bkeys Tf) ->
    R (den (tInd ind u args)) (den (mvp_born_ref Σ target md Tf d ind' k' (map tRel (List.rev cs) ++ skipn c.(ind_npars) args))).

Hypothesis hkey : mvp_born_key_den.

Lemma mvp_born_ref_app T E ind' k' idx : In k' (mvp_bkeys T) ->
  mvp_born_ref Σ target md (T ++ E) d ind' k' idx = mvp_born_ref Σ target md T d ind' k' idx.
Proof. intros h. rw /mvp_born_ref {1}/mvp_bkeys map_app -/(mvp_bkeys T) (mvp_base_in_app Σ _ _ _ h). reflexivity. Qed.

Theorem mvp_born_norm_den t : forall T, (exists E, Tf = (mvp_born_norm Σ target md T d cty t).1 ++ E) ->
  R (den t) (den (mvp_born_norm Σ target md T d cty t).2).
Proof.
  induction t using term_forall_list_ind; intros T hpre; cbn [mvp_born_norm fst snd] in hpre |- *; try exact (Rrefl _).
  rename i into ind. rename X0 into Xa.
  set (go := fix go (T : mvp_btab) (l : list term) {struct l} : mvp_btab * list term :=
    match l with [] => (T, []) | a :: l => let r := mvp_born_norm Σ target md T d cty a in let r' := go r.1 l in (r'.1, r.2 :: r'.2) end) in hpre |- *.
  have hgoext : forall l T, exists E, (go T l).1 = T ++ E.
  { intros l. induction l as [|a l IH]; intros T0; cbn; [exists []; by rw app_nil_r|].
    destruct (mvp_born_norm_ext Σ target md d cty a T0) as [E1 e1]. destruct (IH (mvp_born_norm Σ target md T0 d cty a).1) as [E2 e2].
    exists (E1 ++ E2). by rw e2 e1 app_assoc. }
  have hgo : forall l, All (fun a => forall T, (exists E, Tf = (mvp_born_norm Σ target md T d cty a).1 ++ E) ->
      R (den a) (den (mvp_born_norm Σ target md T d cty a).2)) l ->
    forall T, (exists E, Tf = (go T l).1 ++ E) -> Forall2 (fun a a' => R (den a) (den a')) l (go T l).2.
  { intros l hl. induction hl as [|a l Ha Hl IH]; intros T0 [E e]; cbn; [constructor|]. constructor.
    - apply Ha. destruct (hgoext l (mvp_born_norm Σ target md T0 d cty a).1) as [E1 e1].
      exists (E1 ++ E). cbn in e. by rw e e1 app_assoc.
    - apply IH. by exists E. }
  destruct (hgoext args T) as [E1 e1].
  destruct mvp_born_key as [[[[ind' k'] cs] bs]|] eqn:hbk.
  - destruct mvp_bcontainer as [[c b0]|] eqn:hbc; cbn [fst snd] in hpre |- *; [|exact (Rrefl _)].
    destruct hpre as [E he].
    have hin : In k' (mvp_bkeys (mvp_badd k' bs (go T args).1)) := mvp_badd_in k' bs _.
    destruct (mvp_badd_ext k' bs (go T args).1) as [E2 e2].
    refine (Rtrans _ _ _ (hcong ind u _ _ (hgo args Xa T _)) _).
    + exists (E2 ++ E). by rw he e2 app_assoc.
    + have hk := hkey ind u (go T args).2 ind' k' cs bs c b0 hbk hbc.
      rw he mvp_born_ref_app in hk; [exact hin|].
      exact (hk (mvp_bkeys_prefix_in _ _ _ hin)).
  - cbn [fst snd] in hpre |- *. exact (hcong ind u _ _ (hgo args Xa T hpre)).
Qed.

End BornDen.
End NestedMvpBornDen.

(* ---- run 212: host file NestedMvpBornDenIn.v ---- *)
(** * Decision F, τ for born keys (run 67): the per-key statement with its
    telescope

    [mvp_born_norm_den] ([NestedMvpBornDen.v]) asks the per-key statement for
    every born occurrence whose key is in the final table [Tf], whatever the
    capture telescope [bs] computed at the occurrence.  The model reads the
    captured values in the telescope of the copy, [mvp_bcaps Tf k'], which
    is [bs] only when the pair [(k', bs)] is in [Tf] and the keys of [Tf] are
    distinct (as [mvp_born_closedb] checks).  This file proves the variant
    [mvp_born_norm_den_in] whose per-key statement [mvp_born_key_den_in]
    additionally assumes [In (k', bs) Tf]: [mvp_badd k' bs T] always
    contains the pair ([mvp_badd_in_pair]).  [mvp_bcaps_nodup] reads the
    telescope of a key of a table with distinct keys.

    No axiom, no admitted statement. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn.
Import NestedMvpBornDenIn.NestedMvpBornDen.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Lemma mvp_forallb2_binder_eq bs bs' : forallb2 mvp_binder_eqb bs bs' -> bs = bs'.
Proof.
  induction bs as [|b bs IH] in bs' |- *; destruct bs' as [|b' bs']; cbn; try discriminate; [reflexivity|].
  move/andP => [h1 h2]. f_equal; [exact (mvp_binder_eqb_eq _ _ h1)|exact (IH _ h2)].
Qed.

Lemma mvp_badd_in_pair k bs T : In (k, bs) (mvp_badd k bs T).
Proof.
  rw /mvp_badd. destruct existsb eqn:e.
  - apply existsb_exists in e as [[k0 c0] [hin he]]. move/andP: he => [hk hc]. apply eqb_eq in hk. cbn in hk, hc.
    subst k0. by rw (mvp_forallb2_binder_eq _ _ hc).
  - apply in_or_app. right. by left.
Qed.

Lemma mvp_bcaps_nodup T k bs : NoDup (mvp_bkeys T) -> In (k, bs) T -> mvp_bcaps T k = bs.
Proof.
  rw /mvp_bcaps /mvp_bkeys. induction T as [|[k0 c0] T IH]; cbn; [intros _ []|].
  intros hnd hin. inversion hnd as [|? ? hn hnd']; subst. destruct (eqb_spec k k0) as [<-|ne]; cbn.
  - destruct hin as [e|hin]; [by injection e|]. exfalso. apply hn. apply in_map_iff. by exists (k, bs).
  - destruct hin as [e|hin]; [injection e as -> _; contradiction|exact (IH hnd' hin)].
Qed.

(** Generic form (run 138): the normalisation is any function [nrm] with
    the unfolding equations of [mvp_born_norm], parameterised by the key
    step [kf] (key, telescope, index arguments as a function of the
    container body), the table insertion [add] and the table membership
    [inT] assumed by the per-key statement.  [mvp_born_norm_den_in] is the
    instance [mvp_born_key]/[mvp_badd]/[In (k, bs)]; the bixn
    normalisation of [NestedMvpBornNu.v] is another instance. *)
Section BornDenG.
Context (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).
Context {X : Type} (R : X -> X -> Prop) (Rrefl : forall x, R x x) (Rtrans : forall x y z, R x y -> R y z -> R x z).
Context (den : term -> X).
Context (hcong : forall ind u l l', Forall2 (fun a a' => R (den a) (den a')) l l' -> R (den (tInd ind u l)) (den (tInd ind u l'))).
Context (Tf : mvp_btab) (d : nat).
Context (kf : inductive -> Instance.t -> list term -> option (inductive * mvp_key * list nested_binder * (mutual_inductive_body -> list term))).
Context (add : mvp_key -> list nested_binder -> mvp_btab -> mvp_btab).
Context (add_ext : forall k bs T, exists E, add k bs T = T ++ E).
Context (inT : mvp_key -> list nested_binder -> mvp_btab -> Prop).
Context (inT_add : forall k bs T, inT k bs (add k bs T)).
Context (inT_app : forall k bs T E, inT k bs T -> inT k bs (T ++ E)).
Context (inT_keys : forall k bs T, inT k bs T -> In k (mvp_bkeys T)).
Context (nrm : mvp_btab -> term -> mvp_btab * term).
Context (nrm_other : forall T t, (forall ind u args, t <> tInd ind u args) -> nrm T t = (T, t)).
Fixpoint mvp_born_gos (T : mvp_btab) (l : list term) : mvp_btab * list term :=
  match l with [] => (T, []) | a :: l => let r := nrm T a in let r' := mvp_born_gos r.1 l in (r'.1, r.2 :: r'.2) end.
Context (nrm_ind : forall T ind u args, nrm T (tInd ind u args) =
  let r := mvp_born_gos T args in
  match kf ind u r.2 with
  | Some (ind', k', bs, ix) =>
    match mvp_bcontainer Σ ind' with
    | Some (c, _) => (add k' bs r.1, mvp_born_ref Σ target md (add k' bs r.1) d ind' k' (ix c))
    | None => (T, tInd ind u args)
    end
  | None => (r.1, tInd ind u r.2)
  end).

Definition mvp_born_key_den_g : Prop :=
  forall ind u args ind' k' bs ix c b0,
    kf ind u args = Some (ind', k', bs, ix) -> mvp_bcontainer Σ ind' = Some (c, b0) -> inT k' bs Tf ->
    R (den (tInd ind u args)) (den (mvp_born_ref Σ target md Tf d ind' k' (ix c))).
Hypothesis hkey : mvp_born_key_den_g.

Lemma mvp_born_nrm_ext t : forall T, exists E, (nrm T t).1 = T ++ E.
Proof.
  induction t using term_forall_list_ind; intros T;
    try (rw nrm_other; [intros ? ? ? ?; discriminate|exists []; by rw app_nil_r]).
  rename X0 into Xa.
  have hgo : forall l, All (fun a => forall T, exists E, (nrm T a).1 = T ++ E) l -> forall T, exists E, (mvp_born_gos T l).1 = T ++ E.
  { intros l hl. induction hl as [|a l Ha Hl IH]; intros T0; cbn; [exists []; by rw app_nil_r|].
    destruct (Ha T0) as [E1 e1]. destruct (IH (nrm T0 a).1) as [E2 e2]. exists (E1 ++ E2). by rw e2 e1 app_assoc. }
  rw nrm_ind. cbv zeta. destruct (hgo _ Xa T) as [E1 e1].
  destruct kf as [[[[ind' k'] bs] ix]|]; cbn [fst snd]; [|by exists E1].
  destruct mvp_bcontainer as [[c b0]|]; cbn [fst]; [|exists []; by rw app_nil_r].
  destruct (add_ext k' bs (mvp_born_gos T args).1) as [E2 e2]. exists (E1 ++ E2). by rw e2 e1 app_assoc.
Qed.

Theorem mvp_born_norm_den_g t : forall T, (exists E, Tf = (nrm T t).1 ++ E) -> R (den t) (den (nrm T t).2).
Proof.
  induction t using term_forall_list_ind; intros T hpre;
    try (rw nrm_other; [intros ? ? ? ?; discriminate|exact (Rrefl _)]).
  rename i into ind. rename X0 into Xa.
  have hgoext : forall l T, exists E, (mvp_born_gos T l).1 = T ++ E.
  { intros l. induction l as [|a l IH]; intros T0; cbn; [exists []; by rw app_nil_r|].
    destruct (mvp_born_nrm_ext a T0) as [E1 e1]. destruct (IH (nrm T0 a).1) as [E2 e2].
    exists (E1 ++ E2). by rw e2 e1 app_assoc. }
  have hgo : forall l, All (fun a => forall T, (exists E, Tf = (nrm T a).1 ++ E) -> R (den a) (den (nrm T a).2)) l ->
    forall T, (exists E, Tf = (mvp_born_gos T l).1 ++ E) -> Forall2 (fun a a' => R (den a) (den a')) l (mvp_born_gos T l).2.
  { intros l hl. induction hl as [|a l Ha Hl IH]; intros T0 [E e]; cbn; [constructor|]. constructor.
    - apply Ha. destruct (hgoext l (nrm T0 a).1) as [E1 e1].
      exists (E1 ++ E). cbn in e. by rw e e1 app_assoc.
    - apply IH. by exists E. }
  rw nrm_ind in hpre |- *. cbv zeta in hpre |- *.
  destruct (hgoext args T) as [E1 e1].
  destruct kf as [[[[ind' k'] bs] ix]|] eqn:hbk.
  - destruct mvp_bcontainer as [[c b0]|] eqn:hbc; cbn [fst snd] in hpre |- *; [|exact (Rrefl _)].
    destruct hpre as [E he].
    have hin : inT k' bs (add k' bs (mvp_born_gos T args).1) := inT_add k' bs _.
    destruct (add_ext k' bs (mvp_born_gos T args).1) as [E2 e2].
    refine (Rtrans _ _ _ (hcong ind u _ _ (hgo args Xa T _)) _).
    + exists (E2 ++ E). by rw he e2 app_assoc.
    + have hk := hkey ind u (mvp_born_gos T args).2 ind' k' bs ix c b0 hbk hbc.
      rw he mvp_born_ref_app in hk; [exact (inT_keys _ _ _ hin)|].
      apply hk. exact (inT_app _ _ _ _ hin).
  - cbn [fst snd] in hpre |- *. exact (hcong ind u _ _ (hgo args Xa T hpre)).
Qed.
End BornDenG.

Section BornDenIn.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).
Context {X : Type} (R : X -> X -> Prop) (Rrefl : forall x, R x x) (Rtrans : forall x y z, R x y -> R y z -> R x z).
Context (den : term -> X).
Context (hcong : forall ind u l l', Forall2 (fun a a' => R (den a) (den a')) l l' -> R (den (tInd ind u l)) (den (tInd ind u l'))).
Context (Tf : mvp_btab) (d : nat) (cty : nat -> option nested_binder).

(** The per-key statement, for the pairs of the final table. *)
Definition mvp_born_key_den_in : Prop :=
  forall ind u args ind' k' cs bs c b0,
    mvp_born_key Σ target d cty (tInd ind u args) = Some (ind', k', cs, bs) ->
    mvp_bcontainer Σ ind' = Some (c, b0) -> In (k', bs) Tf ->
    R (den (tInd ind u args)) (den (mvp_born_ref Σ target md Tf d ind' k' (map tRel (List.rev cs) ++ skipn c.(ind_npars) args))).
Hypothesis hkey : mvp_born_key_den_in.

Theorem mvp_born_norm_den_in t : forall T, (exists E, Tf = (mvp_born_norm Σ target md T d cty t).1 ++ E) ->
  R (den t) (den (mvp_born_norm Σ target md T d cty t).2).
Proof.
  refine (mvp_born_norm_den_g Σ target md R Rrefl Rtrans den hcong Tf d
    (fun ind u l => match mvp_born_key Σ target d cty (tInd ind u l) with
      | Some (ind', k', cs, bs) => Some (ind', k', bs, fun c => map tRel (List.rev cs) ++ skipn c.(ind_npars) l)
      | None => None end)
    mvp_badd mvp_badd_ext (fun k bs T => In (k, bs) T) mvp_badd_in_pair
    (fun k bs T E h => in_or_app _ _ _ (or_introl h)) (fun k bs T h => in_map fst T (k, bs) h)
    (fun T => mvp_born_norm Σ target md T d cty) _ _ _ t).
  - intros T t0 h. destruct t0; try reflexivity. by destruct (h _ _ _ eq_refl).
  - intros T ind u args. cbn [mvp_born_norm]. fold (mvp_born_gos (fun T => mvp_born_norm Σ target md T d cty) T args).
    cbv zeta. destruct mvp_born_key as [[[[ind' k'] cs] bs]|]; reflexivity.
  - intros ind u args ind' k' bs ix c b0 hk hbc hin.
    destruct mvp_born_key as [[[[i1 k1] cs] bs1]|] eqn:hbk; [|discriminate].
    injection hk as -> -> -> <-. exact (hkey ind u args ind' k' cs bs c b0 hbk hbc hin).
Qed.
End BornDenIn.
