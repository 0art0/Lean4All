(** * Run 113, item 1 (D107-1): copy-arity agreement with relevance and names

    The arguments 13/1 24/1 25/0 25/1 56/1 of the real block refer to copies
    of the target ([I target j], [j >= #md]).  To type them in a source
    environment, that environment must declare the copy arities.  This file
    gives the agreement notions this needs:

    - [mvp_varity_r]: [mvp_varity] plus relevance and name;
    - [mvp_cpsa_r]: the generalised [hcpsa] (agreement up to [mvp_varity_r]);
      [mvp_cpsa_r_old] recovers the old [hcpsa] statement;
      [mvp_bshare_cpsa_r] is [mvp_bshare_cpsa] at [mvp_varity_r];
    - [mvp_mt0_r]: the generalised [hmt0] (equal arity bodies);
      [mvp_mt0_r_old] recovers the old [hmt0] statement;
      [nested_declaration_body_arities] / [mvp_mt0_r_views]: two declaration
      blocks over the same parameters whose copy views agree up to
      [mvp_varity_r] satisfy [mvp_mt0_r].

    Names are part of the agreement: the guard predicate is abstract and its
    laws only transport it along environments that keep [ind_name]
    ([guard_annotation_lookup_agreement] keeps it in the skeleton,
    [rename_oib] keeps it), so a typing transport between arity environments
    that differ in body names is not derivable. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMvpCompile NestedMvpInfer
  NestedMvpIContainer NestedMvpShare NestedMvpCtorTyping NestedMvpBorn NestedMvpBornChecks NestedMvpBornArity.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Definition mvp_varity_r (v : nested_body_view) := (mvp_varity v, v.(nbv_relevance), v.(nbv_name)).

Lemma mvp_varity_r_varity v v' : mvp_varity_r v = mvp_varity_r v' -> mvp_varity v = mvp_varity v'.
Proof. rw /mvp_varity_r. intros e. now injection e. Qed.

Definition mvp_cpsa_r (old cps : list nested_body_view) : Type :=
  forall i v, nth_error old i = Some v -> ∑ v', (nth_error cps i = Some v') × (mvp_varity_r v' = mvp_varity_r v).

Lemma mvp_cpsa_r_old old cps : mvp_cpsa_r old cps ->
  forall i v, nth_error old i = Some v -> ∑ v', (nth_error cps i = Some v') × (mvp_varity v' = mvp_varity v).
Proof.
  intros h i v hv. destruct (h i v hv) as [v' [e1 e2]]. exists v'. split; [exact e1|exact (mvp_varity_r_varity _ _ e2)].
Qed.

Definition mvp_mt0_r (mt mt0 : mutual_inductive_body) : Type :=
  forall i b, nth_error mt0.(ind_bodies) i = Some b ->
    ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (arities_body b' = arities_body b).

Lemma mvp_mt0_r_old mt mt0 : mvp_mt0_r mt mt0 ->
  forall i b, nth_error mt0.(ind_bodies) i = Some b ->
    ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) × (b'.(ind_indices) = b.(ind_indices)).
Proof.
  intros h i b hb. destruct (h i b hb) as [b' [e1 e2]]. exists b'. split; [exact e1|].
  split; [exact (f_equal ind_sort e2)|exact (f_equal ind_indices e2)].
Qed.

Lemma nested_declaration_body_arities target u n params r r' v v' : mvp_varity_r v = mvp_varity_r v' ->
  arities_body (nested_declaration_body target u n params r v) = arities_body (nested_declaration_body target u n params r' v').
Proof.
  destruct v as [na c ix s el rl cs], v' as [na' c' ix' s' el' rl' cs'].
  rw /mvp_varity_r /mvp_varity /=. intros e. injection e as -> -> -> -> ->. reflexivity.
Qed.

Lemma mvp_mt0_r_views target univs params originals cps cps0 :
  (forall i v, nth_error cps0 i = Some v -> ∑ v', (nth_error cps i = Some v') × (mvp_varity_r v' = mvp_varity_r v)) ->
  mvp_mt0_r (nested_declaration_block target univs params originals cps)
    (nested_declaration_block target univs params originals cps0).
Proof.
  intros h i b. rw /nested_declaration_block /= !nth_error_mapi.
  destruct (lt_dec i #|originals|) as [lt|ge].
  - rw !nth_error_app_lt //. destruct nth_error as [o|]; [|discriminate]. cbn. intros [= <-].
    eexists; split; [reflexivity|]. reflexivity.
  - rw !nth_error_app_ge; [lia|lia|]. destruct (nth_error cps0 _) as [v|] eqn:hv; [|discriminate].
    cbn. intros [= <-]. destruct (h _ _ hv) as [v' [e1 e2]]. rw e1 /=.
    eexists; split; [reflexivity|]. exact (nested_declaration_body_arities _ _ _ _ _ _ _ _ e2).
Qed.

Section BornR.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

Lemma mvp_nth_varity_r_prefix (l1 l2 E : list nested_body_view) i v :
  map mvp_varity_r l1 = map mvp_varity_r l2 -> nth_error l1 i = Some v ->
  ∑ v', (nth_error (l2 ++ E) i = Some v') × (mvp_varity_r v' = mvp_varity_r v).
Proof.
  induction l1 as [|a l1 IH] in l2, i |- *; [destruct i; discriminate|].
  destruct l2 as [|a2 l2]; [discriminate|]. intros e h. cbn [map] in e.
  have e1 := f_equal (hd (mvp_varity_r a)) e. have e2 := f_equal (@tl _) e. cbn [hd] in e1. cbn [tl] in e2.
  destruct i as [|i]; cbn in h |- *.
  - injection h as <-. exists a2. split; [reflexivity|exact (eq_sym e1)].
  - exact (IH l2 i e2 h).
Qed.

(** [mvp_bshare_cpsa] with relevance and names: the generalised premise holds
    at the born copies of [mvp_bshare]. *)
Lemma mvp_bshare_cpsa_r D kn target md :
  let b := mvp_bshare D kn target md in
  mvp_cpsa_r (mvp_copies D kn target md)
    (mvp_copies_T D target md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) b.(bsh_T)).
Proof.
  cbv zeta. intros i v h. rw mvp_bshare_T.
  have ek : mvp_bkeys (mvp_btab_born D kn target md) =
    mvp_keys D kn target md ++ skipn #|mvp_keys D kn target md| (mvp_bkeys (mvp_btab_born D kn target md)).
  { destruct (mvp_btab_born_ext D kn target md) as [E eE].
    have e : mvp_bkeys (mvp_btab_born D kn target md) = mvp_keys D kn target md ++ mvp_bkeys E.
    { by rw eE /mvp_bkeys map_app -/(mvp_bkeys (mvp_btab_c D kn target md)) mvp_bkeys_c. }
    rw {2}e skipn_all_app. exact e. }
  rw /mvp_copies_T ek map_app concat_app.
  apply (mvp_nth_varity_r_prefix (mvp_copies D kn target md)); [|exact h].
  rw /mvp_copies !concat_map !map_map. f_equal. apply map_ext_in. intros k hk.
  rw /mvp_copies_of /mvp_copies_of_b. destruct mvp_container as [cmd|]; [|reflexivity].
  rw !map_map. apply map_ext. intros bc.
  rw /mvp_varity_r /mvp_varity /mvp_copy_body /mvp_copy_body_b /mvp_key_sort /=.
  rw (mvp_keys_born_caps D kn target md k hk). reflexivity.
Qed.

End BornR.
