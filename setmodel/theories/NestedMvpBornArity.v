(** * Run 68, item 2.1 (layer A): the arities of the born block of
    [mvp_bshare] are typed, and its arities environment is well formed.

    - [mvp_bshare_cps0], [mvp_bshare_cpsa]: the Env premises [hcps0]/[hcpsa]
      of [NestedMvpCtorTyping] at the born copies of [mvp_bshare] (the old
      copies are a prefix, with the same arities);
    - [mvp_copies_T_in_inv]: inversion of a lookup in [mvp_copies_T];
    - [mvp_born_arities_check], [mvp_born_target_arities_wf(_pc)]: the
      analogues of [mvp_arities_check], [mvp_target_arities_wf(_pc)]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax NestedMutualTyping
  NestedStagedTyping NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpBodyCheck NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornKey
  NestedMvpBornCons NestedMvpBornAll.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BornArity.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

Lemma mvp_copies_T_in_inv D target md ik keys T r v : NoDup (mvp_bkeys T) ->
  nth_error (mvp_copies_T D target md ik keys T) r = Some v ->
  { k & { cmd & { b & { bc & [× In k (mvp_bkeys T), mvp_container D k = Some cmd, nth_error cmd.(ind_bodies) b = Some bc,
     r = mvp_base_in D (mvp_bkeys T) k + b & v = mvp_copy_body_b D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc] } } } }.
Proof.
  rewrite /mvp_copies_T. move: r. generalize (mvp_bkeys T) as l.
  induction l as [|k' l IH]; intros r; cbn [map concat].
  { intros _ h. exfalso. destruct r; discriminate. }
  intros hnd h. have hnd' : NoDup l by (inversion hnd; assumption).
  have hk' : ~ In k' l by (inversion hnd; assumption).
  destruct (lt_dec r #|mvp_copies_of_b D target md ik keys T k'|) as [lt|ge].
  - rewrite nth_error_app_lt // in h. move: h lt. rewrite /mvp_copies_of_b.
    destruct (mvp_container D k') as [cmd|] eqn:hc; [|cbn; lia].
    intros h _. rewrite nth_error_map in h. destruct (nth_error _ r) as [bc|] eqn:hb; [|discriminate].
    injection h as <-. exists k', cmd, r, bc. split; [now left|exact hc|exact hb| |reflexivity].
    cbn. now rewrite eqb_refl.
  - rewrite nth_error_app_ge in h; [lia|].
    destruct (IH _ hnd' h) as (k & cmd & b & bc & [hin hc hb er ev]).
    exists k, cmd, b, bc. split; [now right|exact hc|exact hb| |exact ev].
    cbn. destruct (eqb_spec k k') as [->|]; [contradiction|].
    rewrite mvp_copies_of_b_length in ge er. lia.
Qed.

Lemma mvp_nth_varity_prefix (l1 l2 E : list nested_body_view) i v :
  map mvp_varity l1 = map mvp_varity l2 -> nth_error l1 i = Some v ->
  ∑ v', (nth_error (l2 ++ E) i = Some v') × (mvp_varity v' = mvp_varity v).
Proof.
  induction l1 as [|a l1 IH] in l2, i |- *; [destruct i; discriminate|].
  destruct l2 as [|a2 l2]; [discriminate|]. intros e h. cbn [map] in e.
  have e1 := f_equal (hd (mvp_varity a)) e. have e2 := f_equal (@tl _) e. cbn [hd] in e1. cbn [tl] in e2.
  destruct i as [|i]; cbn in h |- *.
  - injection h as <-. exists a2. split; [reflexivity|exact (eq_sym e1)].
  - exact (IH l2 i e2 h).
Qed.

(** The parameters of every constructor of a block with born copies (any table). *)
Theorem mvp_born_parameters D kn target md ik keys T :
  All (fun view => All (fun ctor => nested_constructor_parameters target (mvp_instance md)
      #|mvp_originals D kn target md| (mvp_params md) ctor.2) view.(nbv_constructors))
    (mvp_originals D kn target md ++ mvp_copies_T D target md ik keys T).
Proof.
  have hpl : #|mvp_params md| = mvp_npars md by rewrite /mvp_params List.length_rev length_map.
  apply All_app_inv.
  - exact (fst (All_app (mvp_compile_parameters D kn target md))).
  - rewrite /mvp_copies_T. induction (mvp_bkeys T) as [|k ks IH]; cbn [map concat]; [constructor|].
    apply All_app_inv; [|exact IH]. rewrite /mvp_copies_of_b. destruct mvp_container as [cmd|]; [|constructor].
    apply All_map, All_of_In. intros bo _. cbn. apply All_map, All_of_In. intros c _. cbn.
    apply (mvp_fields_parameters_prepend _ _ _ _ _ _ _ _
      (fun q => mvp_cap_args #|mvp_bcaps T k| q ++ mvp_copy_cindices k c q)).
    intros q. now rewrite hpl.
Qed.

Lemma mvp_born_nodup D target md T : mvp_born_closedb D target md T -> NoDup (mvp_bkeys T).
Proof.
  rewrite /mvp_born_closedb => /andP [/Nat.eqb_eq hd _].
  apply mvp_dedup_length_nodup. rewrite hd /mvp_bkeys length_map //.
Qed.

(** [hcps0] and [hcpsa] at the born copies of [mvp_bshare]. *)
Lemma mvp_bshare_cps0 D kn target md :
  let b := mvp_bshare D kn target md in
  md.(ind_bodies) = [] -> mvp_copies_T D target md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) b.(bsh_T) = [].
Proof.
  cbv zeta. intros hb. rewrite mvp_bshare_T /mvp_btab_born /mvp_btab_init.
  have hk : mvp_keys_k D kn target md (mvp_inner_keys D kn target md) = [].
  { rewrite mvp_keys_k_eq /mvp_keys /mvp_inner_keys hb. reflexivity. }
  cbv zeta. rewrite hk /=. rewrite mvp_born_pass_none //.
Qed.

Lemma mvp_bshare_cpsa D kn target md :
  let b := mvp_bshare D kn target md in
  forall i v, nth_error (mvp_copies D kn target md) i = Some v ->
  ∑ v', (nth_error (mvp_copies_T D target md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) b.(bsh_T)) i = Some v') ×
    (mvp_varity v' = mvp_varity v).
Proof.
  cbv zeta. intros i v h. rewrite mvp_bshare_T.
  have ek : mvp_bkeys (mvp_btab_born D kn target md) =
    mvp_keys D kn target md ++ skipn #|mvp_keys D kn target md| (mvp_bkeys (mvp_btab_born D kn target md)).
  { destruct (mvp_btab_born_ext D kn target md) as [E eE].
    have e : mvp_bkeys (mvp_btab_born D kn target md) = mvp_keys D kn target md ++ mvp_bkeys E.
    { by rewrite eE /mvp_bkeys map_app -/(mvp_bkeys (mvp_btab_c D kn target md)) mvp_bkeys_c. }
    rewrite {2}e skipn_all_app. exact e. }
  rewrite /mvp_copies_T ek map_app concat_app.
  apply (mvp_nth_varity_prefix (mvp_copies D kn target md)); [|exact h].
  rewrite /mvp_copies !concat_map !map_map. f_equal. apply map_ext_in. intros k hk.
  rewrite /mvp_copies_of /mvp_copies_of_b. destruct mvp_container as [cmd|]; [|reflexivity].
  rewrite !map_map. apply map_ext. intros bc.
  rewrite /mvp_varity /mvp_copy_body /mvp_copy_body_b /mvp_key_sort /=.
  rewrite (mvp_keys_born_caps D kn target md k hk). reflexivity.
Qed.

Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let D := Σ0.(declarations).
Let b := mvp_bshare D kn target md.
Let ik := b.(bsh_sh).(msh_ik).
Let keys := b.(bsh_sh).(msh_keys).
Let T := b.(bsh_T).
Let cps := mvp_copies_T D target md ik keys T.
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let o := #|mvp_originals D kn target md|.
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (acc : accepts_production_positivity pc).
Let wfΣ0 : wf Σ0 := wf_production_transfer acc Σ0 wfp.
Context (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn D) (ftg : fresh_global target D)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb D kn target md)
  (hsrc : mvp_source_okb md)
  (hok : mvp_born_okb_bsh D kn target md b).

Lemma mvp_born_original_arity_check i bo : nth_error md.(ind_bodies) i = Some bo ->
  nested_arity_check Σ target mt o (mvp_params md) i (mvp_original_body D kn target md bo).
Proof. intros hb. exact (mvp_original_arity_check Σ0 kn target md wfp acc fkn onI hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) i bo hb). Qed.

Lemma mvp_born_copy_arity_check k cmd b0 bc : In k (mvp_bkeys T) -> mvp_container D k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  nested_arity_check Σ target mt o (mvp_params md) (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_copy_body_b D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc).
Proof.
  intros hk hcm hb.
  have hcons := mvp_bshare_key_consistent (pst := pst) (gcc := gcc) Σ0 kn target md wfΣ0 hud fkn onI hsrc hok k cmd hk hcm.
  have hc := proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (mvp_born_okb_bsh_inv D kn target md b hok)))))).
  have hatl := mvp_bkey_atl D kn target md b k cmd hc hk hcm.
  have [_ [hargs hcix]] := mvp_container_capb_atl_bsh_inv D target md _ _ _ _ _ _ hatl.
  have hue := mvp_bkey_hue (orc := orc) (ft := ft) (hxf := hxf) (pst := pst) (gcc := gcc) Σ0 kn target md wfΣ0 hud fkn onI T b.(bsh_mt) k cmd hcm.
  have ob := Alli_nth_error _ _ _ _ _ _ (onInductives (@copy_onI cf gc _ pst gcc Σ0 wfΣ0 k cmd hcm)) hb.
  split.
  - apply (nested_declaration_arity_typed Σ wfp).
    + cbn. exact (copy_arity_wf_g (pst := pst) (gcc := gcc) Σ0 kn target md (hup := hup) wfΣ0 onI hpa _ hue k cmd hcm hcons _ _ hargs
        b0 bc hb (mvp_copy_indices_wb_spec _ _ _ D k cmd hcix b0 bc hb)).
    + exact (copy_key_sort_wf_g (pst := pst) (gcc := gcc) Σ0 target md (hup := hup) wfΣ0 _ hue k cmd _ _ hargs _
        (copy_body_sort_wf (pst := pst) (gcc := gcc) Σ0 md wfΣ0 k cmd hcm hcons b0 bc hb)).
  - have hr' := ind_relevance_compat ob. cbn [mvp_copy_body_b nbv_sort nbv_relevance].
    rewrite mvp_cap_sort_relevance.
    move: hr'. now destruct (ind_sort bc).
Qed.

Lemma mvp_born_arities_check : Alli (nested_arity_check Σ target mt o (mvp_params md)) 0
  (mvp_originals D kn target md ++ cps).
Proof.
  have hnd : NoDup (mvp_bkeys T) by exact (mvp_born_nodup D target md T (proj1 (mvp_born_okb_bsh_inv D kn target md b hok))).
  apply forall_nth_error_Alli. intros r view hr. cbn [Nat.add].
  destruct (lt_dec r o) as [lt|ge].
  - rewrite nth_error_app_lt // in hr. rewrite /mvp_originals nth_error_map in hr.
    destruct (nth_error md.(ind_bodies) r) as [bo|] eqn:hb; [|discriminate]. injection hr as <-.
    exact (mvp_born_original_arity_check r bo hb).
  - rewrite nth_error_app_ge in hr; [lia|].
    destruct (mvp_copies_T_in_inv D target md ik keys T _ _ hnd hr) as (k & cmd & b0 & bc & [hin hc hb er ev]).
    subst view.
    have -> : r = #|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0).
    { rewrite -er. move: ge. rewrite /o mvp_originals_length. lia. }
    exact (mvp_born_copy_arity_check k cmd b0 bc hin hc hb).
Qed.

Lemma mvp_born_target_arities_wf : wf (positivity_criterion := pcuic_positivity_criterion) (arities_env Σ target mt).1.
Proof.
  have h := mvp_born_arities_check. have ht := mvp_params_typed_ext Σ0 kn md onI hpa.
  rewrite /Σ /mt /o /D in h ht |- *. move: wfp ftg hud h ht. clear.
  destruct Σ0 as [u r rt]. cbn. intros wfΣ0' ftg' hud' h ht.
  exact (nested_arities_env_wf_of_arities u rt r target md.(ind_universes) (mvp_params md) _ _ wfΣ0' ftg' hud' ht h).
Qed.

Lemma mvp_born_target_arities_wf_pc : wf (arities_env Σ target mt).1.
Proof. exact (wf_production_transfer acc _ mvp_born_target_arities_wf). Qed.

End BornArity.
