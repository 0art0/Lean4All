(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpShare.
Require MetaRocq.SetModel.Nested.NestedMvpBorn Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.Utils.utils.
Require MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.Syntax.PCUICReflect MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpShare.
Require MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpCvLead.
Require MetaRocq.SetModel.Nested.NestedMvpLateG.
(** * Decision F stage 3, layer 1 (run 59): the decidable checks over the born table

    The gate-side checks that a gate reading the born keys (decision F,
    stage 3) evaluates, computed once through a shared record built on top
    of [NestedMvpShare.mvp_share] (the inner keys, the old keys and the old
    originals are reused; only the born pass, the born copies and the born
    block are added).  NOT read by any gate yet: the consumers (constructor
    typing of a born-copy reference, the τ side) are the next layer, see the
    run 59 RESUME block of [NESTED_MODEL_HANDOFF.md].

    - [mvp_rec_fields_okb_b]: the recursive-field check of a container
      copy, where a fixed field that the born pass turns into a born-copy
      reference ([mvp_born_at] gives [Some]) is accepted like a recursive
      field (design §5: a born field is typed like a [mk_rec] field of the
      copy it references).
    - [mvp_container_capb_bsh]: the per-entry capture check
      ([mvp_container_capb_sh]) with that recursive-field check, read on the
      born block and the entry's own telescope.
    - [mvp_copy_capb_bsh], [mvp_copies_validb_bsh]: the copy conjuncts over
      the born table; [mvp_born_okb_bsh]: closure + both.

    Equations: [mvp_bshare_mt] (the shared born block is [mvp_compile_born]),
    [mvp_bshare_T] (its table is [mvp_btab_born]). *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations
  NestedSupportedTarget NestedMvpCompile NestedMvpInfer NestedMvpConv NestedMvpCvLead NestedMvpTarget NestedMvpShare
  NestedMvpShareChecks NestedMvpBorn.

Import PCUICEnvironment.

Section BornChecks.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

(** ** The shared born record *)
Record mvp_bshared := {
  bsh_sh : mvp_shared ;
  bsh_T : mvp_btab ;
  bsh_cps : list nested_body_view ;
  bsh_mt : mutual_inductive_body }.

Definition mvp_bshare_of (sh : mvp_shared) : mvp_bshared :=
  let ik := sh.(msh_ik) in
  let keys := sh.(msh_keys) in
  let T := mvp_born_pass Σ target md Σ (mvp_btab0 Σ kn target md ik keys) keys in
  let cps := mvp_copies_T Σ target md ik keys T in
  {| bsh_sh := sh ; bsh_T := T ; bsh_cps := cps ;
     bsh_mt := nested_declaration_block target md.(ind_universes) (mvp_params md) sh.(msh_origs) cps |}.

Definition mvp_bshare : mvp_bshared := mvp_bshare_of (mvp_share Σ kn target md).

Lemma mvp_bshare_T : bsh_T mvp_bshare = mvp_btab_born Σ kn target md.
Proof.
  rw /mvp_btab_born /mvp_btab_init /mvp_bkeys /mvp_btab0 map_map map_id. reflexivity.
Qed.

Lemma mvp_bshare_cps : bsh_cps mvp_bshare = mvp_copies_born Σ kn target md.
Proof. reflexivity. Qed.

Lemma mvp_bshare_mt : bsh_mt mvp_bshare = mvp_compile_born Σ kn target md.
Proof.
  rw /mvp_bshare /mvp_bshare_of /mvp_compile_born. cbn [bsh_mt].
  rw mvp_share_origs. reflexivity.
Qed.

(** ** The born index-instance check (run 62)

    A born field becomes the reference [mvp_born_ref] to the copy of its
    key [k'], with arguments the capture variables [map tRel (rev cs)]
    followed by the index arguments [skipn npars' r2] of the normalised
    occurrence.  Their expected types are the index telescope of the born
    copy, i.e. the container's indices INSTANTIATED AT THE NORMALISED
    uniform arguments [k'.2] (copy references, target terms).  A check on
    the container side (as [mvp_lead_instb_g] for [mk_rec] fields) types
    the indices against the telescope instantiated at the UNnormalised
    arguments, which is not convertible in the target environment to the
    copy telescope (a container occurrence and the reference to its copy
    are distinct inductives); see the run 62 RESUME block.  The decidable
    check of run 62 is therefore the degenerate instance check: the born
    container body has NO index ([is_nil ind_indices]); then the index
    part of the reference is empty and the copy's index telescope is
    empty, and only the capture arguments remain to be typed.  It restricts
    only the new born acceptance ([mvp_born_okb_bsh], not read by any gate). *)
Definition mvp_born_ixb (r : option (mvp_btab * inductive * mvp_key * list term)) : bool :=
  match r with
  | Some (_, ind', _, _) =>
    match mvp_bcontainer Σ ind' with Some (_, b) => is_nil b.(ind_indices) | None => false end
  | None => false
  end.

Lemma mvp_born_ixb_some r : mvp_born_ixb r -> isSome r.
Proof. by destruct r as [[[[]]]|]. Qed.

(** Inversion of a born key. *)
Lemma mvp_born_key_inv d cty t ind' k' cs bs : mvp_born_key Σ target d cty t = Some (ind', k', cs, bs) ->
  exists u args c b, t = tInd ind' u args /\ mvp_bcontainer Σ ind' = Some (c, b) /\
    #|args| = c.(ind_npars) + #|b.(ind_indices)| /\ cs = mvp_occ_captures Σ d t /\
    mvp_born_binders cty 0 (List.rev cs) = Some bs /\
    k' = (ind'.(inductive_mind), u, map (mvp_abstract cs d) (firstn c.(ind_npars) args)) /\
    mvp_icontainer c.
Proof.
  rw /mvp_born_key. destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try discriminate.
  destruct (inductive_mind ind == target); [discriminate|].
  destruct (mvp_bcontainer Σ ind) as [[c b]|] eqn:ec; [|discriminate].
  destruct (mvp_icontainer c && _ && _ && _) eqn:hc; [|discriminate].
  destruct mvp_born_binders as [bs'|] eqn:eb; [|discriminate].
  intros [= <- <- <- <-]. move/andP: hc => [/andP [/andP [hic hl] _] _].
  exists u, args, c, b. repeat split; try reflexivity; try assumption. exact (proj1 (Nat.eqb_eq _ _) hl).
Qed.

(** Inversion of a born field: the reference arguments are the capture
    variables followed by the normalised index arguments. *)
Lemma mvp_born_field_inv T d cty t T' ind' k' idx :
  mvp_born_field Σ target md T d cty t = Some (T', ind', k', idx) ->
  exists u args cs bs c b, t = tInd ind' u args /\
    mvp_born_key Σ target d cty (tInd ind' u (mvp_born_norms Σ target md T d cty args).2) = Some (ind', k', cs, bs) /\
    mvp_bcontainer Σ ind' = Some (c, b) /\
    #|(mvp_born_norms Σ target md T d cty args).2| = c.(ind_npars) + #|b.(ind_indices)| /\
    mvp_born_binders cty 0 (List.rev cs) = Some bs /\
    T' = mvp_badd k' bs (mvp_born_norms Σ target md T d cty args).1 /\
    idx = map tRel (List.rev cs) ++ skipn c.(ind_npars) (mvp_born_norms Σ target md T d cty args).2.
Proof.
  rw /mvp_born_field. destruct no_ind_occ; [discriminate|].
  destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try discriminate.
  destruct (inductive_mind ind == target); [discriminate|].
  destruct mvp_born_key as [[[[ind0 k0] cs] bs]|] eqn:ek; [|discriminate].
  destruct (mvp_bcontainer Σ ind0) as [[c b0]|] eqn:ec; [|discriminate].
  intros [= <- <- <- <-].
  destruct (mvp_born_key_inv _ _ _ _ _ _ _ ek) as (u' & args' & c' & b & [= <- <- <-] & ec' & hl & _ & hb & _).
  rw ec in ec'. injection ec' as <- <-.
  exists u, args, cs, bs, c, b0. repeat split; try reflexivity; assumption.
Qed.

Lemma mvp_born_binders_length cty l : forall p bs, mvp_born_binders cty p l = Some bs -> #|bs| = #|l|.
Proof.
  induction l as [|i l IH]; intros p bs; cbn; [by intros [= <-]|].
  destruct (cty i); [|discriminate]. destruct mvp_born_binders as [bs'|] eqn:e; [|discriminate].
  intros [= <-]. cbn. f_equal. exact (IH _ _ e).
Qed.

(** Soundness of the index-instance check: the born container body has no
    index, the reference arguments are exactly the capture variables, one
    per binder of the born telescope, and the copy's index telescope is
    empty. *)
Lemma mvp_born_field_noix T d cty t T' ind' k' idx :
  mvp_born_field Σ target md T d cty t = Some (T', ind', k', idx) ->
  mvp_born_ixb (Some (T', ind', k', idx)) ->
  exists cs bs c b, mvp_bcontainer Σ ind' = Some (c, b) /\ b.(ind_indices) = [] /\
    mvp_copy_indices k' b = [] /\ idx = map tRel (List.rev cs) /\
    mvp_born_binders cty 0 (List.rev cs) = Some bs /\ #|bs| = #|cs| /\ T' = mvp_badd k' bs (mvp_born_norms Σ target md T d cty (match t with tInd _ _ args => args | _ => [] end)).1.
Proof.
  intros h. destruct (mvp_born_field_inv _ _ _ _ _ _ _ _ h) as (u & args & cs & bs & c & b & -> & ek & ec & hl & hb & eT & ei).
  intros hi. have hn : is_nil b.(ind_indices) by move: hi; rw /mvp_born_ixb ec.
  destruct (ind_indices b) eqn:eb; [|discriminate].
  exists cs, bs, c, b. split; [exact ec|split; [exact eb|split; [by rw /mvp_copy_indices eb|]]].
  split; [rw ei skipn_all2; [cbn in hl; lia|]; by rw app_nil_r|].
  split; [exact hb|split; [rw (mvp_born_binders_length _ _ _ _ hb); apply List.length_rev|exact eT]].
Qed.

Lemma mvp_born_at_noix T C cmd k kc Tc q tc T' ind' k' idx :
  mvp_born_at Σ target md T C cmd k kc Tc q tc = Some (T', ind', k', idx) ->
  mvp_born_ixb (Some (T', ind', k', idx)) ->
  mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc = mk_fixed /\
  exists cs bs c b, mvp_bcontainer Σ ind' = Some (c, b) /\ b.(ind_indices) = [] /\
    mvp_copy_indices k' b = [] /\ idx = map tRel (List.rev cs) /\
    mvp_born_binders (mvp_born_capty Σ target k kc C cmd Tc q) 0 (List.rev cs) = Some bs /\ #|bs| = #|cs|.
Proof.
  rw /mvp_born_at. destruct mvp_classify; try discriminate. intros h hi. split; [reflexivity|].
  destruct (mvp_born_field_noix _ _ _ _ _ _ _ _ h hi) as (cs & bs & c & b & h1 & h2 & h3 & h4 & h5 & h6 & _).
  exists cs, bs, c, b. repeat split; assumption.
Qed.

(** ** A closed table is a fixed point of every born field (run 62)

    Every table operation only appends ([mvp_*_ext]); [mvp_born_closedb]
    says that a step over any key keeps the length.  Hence every born field
    of a copy of a key of a closed table returns the table itself, its
    [mvp_badd] is a no-op: the born key is already in the table, with the
    born capture telescope as its captures ([mvp_bcaps]), and the keys are
    pairwise distinct. *)
Lemma app_length_same {A} (T E : list A) : #|T ++ E| = #|T| -> E = [].
Proof. rw length_app. destruct E; [reflexivity|cbn; lia]. Qed.

Lemma ext_squeeze {A} (T T' : list A) E E' : T' = T ++ E -> T = T' ++ E' -> T' = T.
Proof.
  intros e1 e2. have h : #|T| = #|T| + #|E| + #|E'| by rw {1}e2 e1 !length_app.
  destruct E; [by rw e1 app_nil_r|cbn in h; lia].
Qed.

Lemma fold_left_squeeze {B A : Type} (f : list B -> A -> list B) (l : list A) :
  (forall K a, exists E, f K a = K ++ E) -> forall K, #|fold_left f l K| = #|K| -> forall a, In a l -> f K a = K.
Proof.
  intros hf. induction l as [|a l IH]; intros K hl a' hin; [destruct hin|]. cbn in hl.
  have [E1 e1] := hf K a. have [E2 e2] := fold_left_ext_app f l hf (f K a).
  have hE : E1 ++ E2 = [] by apply (app_length_same K); rw app_assoc -e1 -e2.
  have eK : f K a = K by apply app_eq_nil in hE; rw e1 (proj1 hE) app_nil_r.
  destruct hin as [<-|hin]; [exact eK|]. rw eK in hl. exact (IH K hl a' hin).
Qed.

Lemma mvp_born_fields_fixed C cmd k kc Tc F : forall T q, mvp_born_fields Σ target md T C cmd k kc Tc q F = T ->
  forall n d r, nth_error F n = Some d -> mvp_born_at Σ target md T C cmd k kc Tc (q + n) d.(decl_type) = Some r -> r.1.1.1 = T.
Proof.
  induction F as [|d0 F IH]; intros T q h n d r hn hr; [by destruct n|]. cbn in h.
  set (T' := match mvp_born_at Σ target md T C cmd k kc Tc q d0.(decl_type) with Some r => r.1.1.1 | None => T end) in h.
  have eT' : T' = T.
  { have [E1 e1] : exists E, T' = T ++ E.
    { rw /T'. destruct mvp_born_at as [r0|] eqn:e; [exact (mvp_born_at_ext Σ target md _ _ _ _ _ _ _ _ _ e)|exists []; by rw app_nil_r]. }
    have [E2 e2] := mvp_born_fields_ext Σ target md C cmd k kc Tc F T' (S q). rw h in e2. exact (ext_squeeze _ _ _ _ e1 e2). }
  destruct n as [|n]; cbn in hn.
  - injection hn as <-. rw Nat.add_0_r in hr. move: eT'. rw /T' hr. done.
  - rw eT' in h. apply (IH T (S q) h n d r hn). by rw Nat.add_succ_l -Nat.add_succ_r.
Qed.

Lemma mvp_born_step_fixed T k cmd : mvp_container Σ k = Some cmd -> #|mvp_born_step Σ target md T k| = #|T| ->
  forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) ->
  mvp_born_fields Σ target md T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args)) 0 (List.rev c.(cstr_args)) = T.
Proof.
  rw /mvp_born_step. intros hc hl bc c hb hcin. rw hc in hl.
  have hf : forall K (c : constructor_body), exists E, (let Tc := List.rev c.(cstr_args) in
      mvp_born_fields Σ target md K k.1.1 cmd k (mvp_bcaps T k) Tc 0 Tc) = K ++ E.
  { intros K c'. apply mvp_born_fields_ext. }
  have h1 := fold_left_squeeze _ _ (fun K b => fold_left_ext_app _ _ hf K) T hl bc hb.
  exact (fold_left_squeeze _ _ hf T (f_equal (@length _) h1) c hcin).
Qed.

Lemma mvp_dedup_complete l k : In k l -> In k (mvp_dedup l).
Proof.
  induction l as [|a l IH]; cbn; [easy|]. intros [->|h]; [now left|].
  destruct (eqb_spec a k) as [->|ne]; [now left|right]. apply filter_In. split; [exact (IH h)|].
  apply negb_true_iff. destruct (eqb_spec a k); congruence.
Qed.

Lemma mvp_dedup_cons a l : mvp_dedup (a :: l) = a :: filter (fun k' => negb (a == k')) (mvp_dedup l).
Proof. reflexivity. Qed.

Lemma mvp_dedup_length_le l : #|mvp_dedup l| <= #|l|.
Proof.
  induction l as [|b l IH]; [reflexivity|]. rw mvp_dedup_cons !length_cons.
  match goal with |- context [filter ?f (mvp_dedup l)] => have := filter_length_le f (mvp_dedup l) end. lia.
Qed.

Lemma filter_length_lt_in {A} (f : A -> bool) l a : In a l -> f a = false -> #|filter f l| < #|l|.
Proof.
  induction l as [|b l IH]; [intros []|]. intros [->|h] hf; cbn [filter].
  - rw hf length_cons. have := filter_length_le f l. lia.
  - destruct (f b); rw !length_cons; [have := IH h hf; lia|have := filter_length_le f l; lia].
Qed.

Lemma mvp_dedup_length_nodup l : #|mvp_dedup l| = #|l| -> NoDup l.
Proof.
  induction l as [|a l IH]; intros h; [constructor|]. rw mvp_dedup_cons !length_cons in h.
  have hd := mvp_dedup_length_le l.
  match type of h with context [filter ?f (mvp_dedup l)] => set (f0 := f) in h end.
  have hle := filter_length_le f0 (mvp_dedup l).
  have e1 : #|mvp_dedup l| = #|l| by lia.
  constructor; [|exact (IH e1)]. intros hin.
  have hlt := filter_length_lt_in f0 _ a (mvp_dedup_complete _ _ hin) ltac:(by rw /f0 eqb_refl).
  lia.
Qed.

Lemma mvp_btab_nodup_eq (T : mvp_btab) e e' : NoDup (mvp_bkeys T) -> In e T -> In e' T -> e.1 = e'.1 -> e = e'.
Proof.
  induction T as [|x T IH]; [intros _ []|]. cbn. intros hn. inversion hn as [|? ? hx hn']; subst.
  intros [<-|h] [<-|h'] he; try reflexivity.
  - exfalso. apply hx. rw he. apply in_map. exact h'.
  - exfalso. apply hx. rw -he. apply in_map. exact h.
  - exact (IH hn' h h' he).
Qed.

Lemma mvp_badd_fixed k bs T : mvp_badd k bs T = T -> NoDup (mvp_bkeys T) -> In k (mvp_bkeys T) /\ mvp_bcaps T k = bs.
Proof.
  rw /mvp_badd. destruct existsb eqn:ex; cycle 1.
  { intros e. exfalso. have := f_equal (@length _) e. rw length_app /=. lia. }
  intros _ hn. apply existsb_exists in ex as [e [hin he]]. move/andP: he => [hk hb].
  apply eqb_eq in hk. subst k. split; [apply in_map; exact hin|].
  rw /mvp_bcaps. destruct find as [e'|] eqn:ef.
  - have [hin' he'] := find_some _ _ ef. apply eqb_eq in he'.
    rw (mvp_btab_nodup_eq T e' e hn hin' hin (eq_sym he')). symmetry. exact (mvp_binders_eqb_eq _ _ hb).
  - exfalso. have := find_none _ _ ef e hin. by rw eqb_refl.
Qed.

(** A born field of a copy of a key of a closed table: the table is
    unchanged, the born key is in the table with the born telescope as its
    captures. *)
Theorem mvp_born_closed_field T k cmd bc c q d T' ind' k' idx :
  mvp_born_closedb Σ target md T -> In k (mvp_bkeys T) -> mvp_container Σ k = Some cmd ->
  In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) q = Some d ->
  mvp_born_at Σ target md T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args)) q d.(decl_type) = Some (T', ind', k', idx) ->
  T' = T /\ NoDup (mvp_bkeys T) /\ In k' (mvp_bkeys T) /\
  exists cs, mvp_born_binders (mvp_born_capty Σ target k (mvp_bcaps T k) k.1.1 cmd (List.rev c.(cstr_args)) q) 0 (List.rev cs) = Some (mvp_bcaps T k').
Proof.
  rw /mvp_born_closedb. move/andP => [/Nat.eqb_eq hd /forallb_forall hs] hk hc hb hcin hq ha.
  have hn : NoDup (mvp_bkeys T) by apply mvp_dedup_length_nodup; rw hd /mvp_bkeys length_map.
  have hstep := mvp_born_step_fixed T k cmd hc (proj1 (Nat.eqb_eq _ _) (hs k hk)) bc c hb hcin.
  have eT := mvp_born_fields_fixed _ _ _ _ _ _ _ _ hstep q d _ hq ha. cbn in eT.
  split; [exact eT|split; [exact hn|]]. subst T'.
  move: ha. rw /mvp_born_at. destruct mvp_classify; try discriminate. intros hf.
  destruct (mvp_born_field_inv _ _ _ _ _ _ _ _ hf) as (u & args & cs & bs & c' & b & _ & _ & _ & _ & hbs & eT & _).
  have [E eE] := mvp_born_norms_ext Σ target md (#|mvp_bcaps T k| + q) (mvp_born_capty Σ target k (mvp_bcaps T k) k.1.1 cmd (List.rev c.(cstr_args)) q) args T.
  have [E' eE'] := mvp_badd_ext k' bs (mvp_born_norms Σ target md T (#|mvp_bcaps T k| + q) (mvp_born_capty Σ target k (mvp_bcaps T k) k.1.1 cmd (List.rev c.(cstr_args)) q) args).1.
  rw -eT in eE'. have e1 := ext_squeeze _ _ _ _ eE eE'. rw e1 in eT.
  destruct (mvp_badd_fixed _ _ _ (eq_sym eT) hn) as [hk' hcaps].
  split; [exact hk'|]. exists cs. by rw hcaps.
Qed.

(** With the born index-instance check: the born key [k'] has its copies in
    the table, its container body has no indices, the index arguments of the
    reference are the captured variables, and the capture telescope is the
    table entry of [k']. *)
Theorem mvp_born_closed_noix T k cmd bc c q d T' ind' k' idx :
  mvp_born_closedb Σ target md T -> In k (mvp_bkeys T) -> mvp_container Σ k = Some cmd ->
  In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) q = Some d ->
  mvp_born_at Σ target md T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args)) q d.(decl_type) = Some (T', ind', k', idx) ->
  mvp_born_ixb (Some (T', ind', k', idx)) ->
  T' = T /\ In k' (mvp_bkeys T) /\ k'.1.1 = ind'.(inductive_mind) /\
  exists cs c' b, mvp_container Σ k' = Some c' /\ mvp_bcontainer Σ ind' = Some (c', b) /\
    nth_error c'.(ind_bodies) ind'.(inductive_ind) = Some b /\
    b.(ind_indices) = [] /\ idx = map tRel (List.rev cs) /\
    mvp_born_binders (mvp_born_capty Σ target k (mvp_bcaps T k) k.1.1 cmd (List.rev c.(cstr_args)) q) 0 (List.rev cs) = Some (mvp_bcaps T k').
Proof.
  intros hcl hk hc hb hcin hq ha hi.
  destruct (mvp_born_closed_field T k cmd bc c q d T' ind' k' idx hcl hk hc hb hcin hq ha) as (eT0 & hn & hk' & _).
  subst T'. move: ha hi. rw /mvp_born_at. destruct mvp_classify; try discriminate. intros hf hi.
  destruct (mvp_born_field_inv _ _ _ _ _ _ _ _ hf) as (u & args & cs & bs & c' & b & _ & hkey & hbc & hl & hbs & eT & eidx).
  have [E eE] := mvp_born_norms_ext Σ target md (#|mvp_bcaps T k| + q) (mvp_born_capty Σ target k (mvp_bcaps T k) k.1.1 cmd (List.rev c.(cstr_args)) q) args T.
  have [E' eE'] := mvp_badd_ext k' bs (mvp_born_norms Σ target md T (#|mvp_bcaps T k| + q) (mvp_born_capty Σ target k (mvp_bcaps T k) k.1.1 cmd (List.rev c.(cstr_args)) q) args).1.
  rw -eT in eE'. have e1 := ext_squeeze _ _ _ _ eE eE'. rw e1 in eT.
  destruct (mvp_badd_fixed _ _ _ (eq_sym eT) hn) as [_ hcaps].
  destruct (mvp_born_key_inv _ _ _ _ _ _ _ hkey) as (u' & args' & c2 & b2 & _ & ebc2 & _ & _ & _ & ek & hic2).
  have ek1 : k'.1.1 = ind'.(inductive_mind) by rw ek.
  have hnil : b.(ind_indices) = [].
  { move: hi. rw /mvp_born_ixb hbc. destruct (ind_indices b); [reflexivity|discriminate]. }
  split; [reflexivity|split; [exact hk'|split; [exact ek1|]]].
  destruct (mvp_bcontainer_inv _ _ _ _ hbc) as [c3 [hl3 [ec3 enb]]].
  exists cs, c', b. split.
  { rw /mvp_container ek1 hl3 -ec3. reflexivity. }
  split; [exact hbc|]. split; [exact enb|split; [exact hnil|split]].
  - rw eidx skipn_all2; [rw hl hnil /=; lia|]. by rw app_nil_r.
  - by rw hcaps.
Qed.

(** ** The recursive-field check with born fields *)
Section RecB.
Context (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (Tc : context).
Let classify q t := mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q t.

Definition mvp_rec_field_oldb (q : nat) (t : term) : bool :=
  no_ind_occ C t || match classify q t with mk_fixed => false | _ => true end.

(** Run 63 (coordinator decision 1): the born sort check.  The recorded
    sort of the copy field ([mvp_copy_sort_sh], shared with the old copies)
    must be the copy sort of the referenced born copy, and have the
    relevance of the source field's sort (the resort relation of
    [lift_typing_resort]).  Restricts only the new born acceptance. *)
Definition mvp_born_sortb (q : nat) (d : context_decl) (r : option (mvp_btab * inductive * mvp_key * list term)) : bool :=
  match r with
  | Some (_, ind', k', _) =>
    match mvp_bcontainer Σ ind' with
    | Some (c', b) =>
      let σ := mvp_copy_sort_sh target C cmd k kc q (mvp_set_sort (subst_instance k.1.2 d.(decl_sort)) d) in
      (σ == mvp_cap_sort (mvp_bcaps T k') k'.1.2 c' (subst_instance k'.1.2 b.(ind_sort))) &&
      (relevance_of_sort σ == relevance_of_sort d.(decl_sort))
    | None => false
    end
  | None => false
  end.

(** Run 63 (coordinator decision 2, plus the reduct link): a captured
    earlier field [tRel i], [i < q], of a born occurrence does not mention
    the container [C], is not itself a born field (a field not mentioning
    [C] can be born, e.g. [x : A] at a key [A := Box Tree]), so that its
    copy is the generic fixed field, and its key-specialised reduct as read by the
    born pass ([mvp_born_red], with certificates) is the one the copy field
    reads ([mvp_beta_or_b]): its binder type is then literally the type of
    the variable in the copy context.  Restricts only the new born
    acceptance.  The captured types are moreover closed (implied, for an
    accepted table, by the closedness of the capture telescope of the born
    key, [copy_caps_closedb]; checked here so that the capture typing does
    not need the lowering algebra), and a captured variable of the key is
    in the capture telescope [kc] (the born pass reads [nth_error kc] at a
    truncated index). *)
Definition mvp_born_capb (q : nat) (idx : list term) : bool :=
  forallb (fun t => match t with
    | tRel i =>
      if i <? q then
        match nth_error Tc (q - 1 - i) with
        | Some dc => no_ind_occ C dc.(decl_type) &&
            match mvp_born_at Σ target md T C cmd k kc Tc (q - 1 - i) dc.(decl_type) with None => true | Some _ => false end &&
            (mvp_born_red Σ target k (q - 1 - i) dc.(decl_type) ==
             mvp_beta_or_b target mvp_ssw (subst (List.rev k.2) (q - 1 - i) (subst_instance k.1.2 dc.(decl_type)))) &&
            closedn 0 (mvp_born_red Σ target k (q - 1 - i) dc.(decl_type))
        | None => false
        end
      else (i - q <? #|kc|) && match nth_error kc (#|kc| - 1 - (i - q)) with
        | Some b => closedn 0 b.(nb_type)
        | None => false
        end
    | _ => true
    end) idx.

(** Run 63: the born acceptance of a field: index instance (run 62),
    sort, captures. *)
Definition mvp_born_fieldb (q : nat) (d : context_decl) : bool :=
  let r := mvp_born_at Σ target md T C cmd k kc Tc q d.(decl_type) in
  mvp_born_ixb r && mvp_born_sortb q d r &&
  match r with Some (_, _, _, idx) => mvp_born_capb q idx | None => false end.

Fixpoint mvp_rec_fields_okb_b (q : nat) (F : context) : bool :=
  match F with
  | [] => true
  | d :: F =>
    (if mvp_rec_field_oldb q d.(decl_type) then true
     else mvp_born_fieldb q d) &&
    mvp_rec_fields_okb_b (S q) F
  end.

(** Run 63: every born field (also one not mentioning [C], e.g. the field
    [x : A] of a copy at [A := Box Tree], which [mvp_rec_fields_okb_b]
    accepts as an old field) passes the born field check. *)
Fixpoint mvp_born_fields_okb (q : nat) (F : context) : bool :=
  match F with
  | [] => true
  | d :: F =>
    match mvp_born_at Σ target md T C cmd k kc Tc q d.(decl_type) with
    | Some _ => mvp_born_fieldb q d
    | None => true
    end && mvp_born_fields_okb (S q) F
  end.

(** ** Run 64: the born lead and the born reduct checks

    Coordinator decision (a): a born field may sit in the source lead
    ([mvp_slead]).  The generic field induction ([copy_fields_typed_gb])
    needs every born field at or after its lead, and no β-field after a
    born field.  The born block therefore uses the SHORTENED lead
    [min g gb], where [g] is the source lead and [gb := mvp_born_first 0 Tc]
    the position of the first born field.  [mvp_born_leadb] checks:
    - no β-field after the first born field (always);
    - when [gb < g]: the lead checks of the container at [gb] (or the
      container is index-free), and the late-field check on every
      non-born fixed non-β field after [gb], at the late lead
      [min (mvp_slead true ..) gb].
    When [g <= gb] the shortened lead is the source lead and the existing
    checks apply.  Decidable; restricts only the born acceptance. *)
Fixpoint mvp_born_first (q : nat) (F : context) : nat :=
  match F with
  | [] => 0
  | d :: F =>
    match mvp_born_at Σ target md T C cmd k kc Tc q d.(decl_type) with
    | Some _ => 0
    | None => S (mvp_born_first (S q) F)
    end
  end.

Definition mvp_born_betaf (i : nat) (d : context_decl) : bool :=
  isSome (mvp_beta target (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type)))).

Definition mvp_born_leadb (bc : one_inductive_body) (c : constructor_body) : bool :=
  let gb := mvp_born_first 0 Tc in
  let g := mvp_slead target mvp_ssw k 0 Tc in
  let g1 := Nat.min (mvp_slead target true k 0 Tc) gb in
  alli (fun i d => (i <=? gb) || negb (mvp_born_betaf i d)) 0 Tc &&
  (if g <=? gb then true else
   (mvp_cmd_index_freeb cmd || mvp_lead_ctorb_at_g (mvp_lead_cvic (mvp_copy_cvy Σ) Σ) C cmd gb bc c) &&
   alli (fun i d => (i <=? gb) || negb (no_ind_occ C d.(decl_type)) || mvp_born_betaf i d ||
      isSome (mvp_born_at Σ target md T C cmd k kc Tc i d.(decl_type)) ||
      mvp_copy_late_fieldb Σ cmd i d || mvp_copy_late_field1b Σ cmd (List.rev (firstn g1 Tc)) g1 i d) 0 Tc).

(** Coordinator decision (b): on a fixed field that is not born, the born
    reduct ([mvp_born_red], which reads the certificates) is the plain
    reduct [mvp_beta_or_b] that the generic copy field reads.  Checked on
    the new keys of the table (an old key reads the old field).
    Decidable; restricts only the born acceptance. *)
Definition mvp_born_redb (q : nat) (d : context_decl) : bool :=
  match classify q d.(decl_type) with
  | mk_fixed =>
    match mvp_born_at Σ target md T C cmd k kc Tc q d.(decl_type) with
    | Some _ => true
    | None => mvp_born_red Σ target k q d.(decl_type) ==
              mvp_beta_or_b target mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)))
    end
  | _ => true
  end.

Lemma mvp_rec_fields_okb_b_of q F : mvp_rec_fields_okb C cmd q F -> mvp_rec_fields_okb_b q F.
Proof.
  induction F as [|d F IH] in q |- *; [done|]. cbn.
  move/andP => [h1 h2]. apply/andP; split; [|exact (IH _ h2)].
  rw /mvp_rec_field_oldb. by rw h1.
Qed.
End RecB.

Definition mvp_rec_ctors_okb_b (T : mvp_btab) (k : mvp_key) (kc : list nested_binder) (cmd : mutual_inductive_body) : bool :=
  mvp_ctors_allb cmd (fun Tc => mvp_rec_fields_okb_b T k.1.1 cmd k kc Tc 0 Tc).

(** ** The per-entry capture check *)
Definition mvp_container_capb_atl_bsh (T : mvp_btab) (ue : option LevelSet.t) (k : mvp_key)
  (cmd : mutual_inductive_body) (mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if closedu_instance 0 k.1.2 then
  if mvp_args_capb_mt ue Σ target md mt caps k cmd then
  if mvp_rec_ctors_okb_b T k caps cmd then
  if mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) then
  if mvp_lead_yb mvp_yx Σ k.1.1 cmd then
  if mvp_copy_indices_wb mvp_wx (mvp_copy_cv Σ) ue Σ k cmd then
    if mvp_beta_key_okb_y ue Σ target md mvp_yx (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd then true
    else if mvp_bx then
      mvp_beta_key_okb_wyl ue Σ target md mvp_yx (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
    else false
  else false else false else false else false else false else false.

Definition mvp_container_capb_bsh (T : mvp_btab) (k : mvp_key) (cmd mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if mvp_container_capb_atl_bsh T None k cmd mt caps then true
  else mvp_container_capb_atl_bsh T (Some (mvp_levels md cmd)) k cmd mt caps.

Lemma mvp_ctors_allb_impl cmd (p p' : context -> bool) :
  (forall c, p c -> p' c) -> mvp_ctors_allb cmd p -> mvp_ctors_allb cmd p'.
Proof.
  intros h a. apply (proj2 (mvp_ctors_allb_spec cmd _)). intros b c hb hc.
  apply h. exact (proj1 (mvp_ctors_allb_spec cmd _) a b c hb hc).
Qed.

Lemma mvp_container_capb_atl_bsh_of T ue k cmd mt caps :
  mvp_container_capb_atl_sh ue Σ k cmd target md mt caps -> mvp_container_capb_atl_bsh T ue k cmd mt caps.
Proof.
  rw /mvp_container_capb_atl_sh /mvp_container_capb_atl_bsh /mvp_rec_ctors_okb_b.
  destruct closedu_instance; [|done]. destruct mvp_args_capb_mt; [|done].
  destruct (mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0)) eqn:hr; [|done].
  rw (mvp_ctors_allb_impl cmd _ _ (fun Tc => mvp_rec_fields_okb_b_of T k.1.1 cmd k caps Tc 0 Tc) hr).
  exact id.
Qed.

Lemma mvp_container_capb_bsh_of T k cmd mt caps :
  mvp_container_capb_sh Σ k cmd target md mt caps -> mvp_container_capb_bsh T k cmd mt caps.
Proof.
  rw /mvp_container_capb_sh /mvp_container_capb_bsh.
  destruct (mvp_container_capb_atl_sh None _ _ _ _ _ _ _) eqn:h1.
  - by rw (mvp_container_capb_atl_bsh_of T _ _ _ _ _ h1).
  - intros h2. destruct mvp_container_capb_atl_bsh; [done|]. exact (mvp_container_capb_atl_bsh_of T _ _ _ _ _ h2).
Qed.

(** ** The copy conjuncts over the born table *)
Definition mvp_copy_capb_bsh (b : mvp_bshared) : bool :=
  forallb (fun e : mvp_key * list nested_binder => match mvp_container Σ e.1 with
    | Some cmd => mvp_container_capb_bsh b.(bsh_T) e.1 cmd b.(bsh_mt) e.2
    | None => true end) b.(bsh_T) &&
  mvp_copies_recb_sh target md #|b.(bsh_sh).(msh_origs)| b.(bsh_cps) &&
  mvp_caps_closedb_k Σ kn target md b.(bsh_sh).(msh_ik).

Definition mvp_copies_validb_bsh (b : mvp_bshared) : bool :=
  mvp_caps_okb_sh Σ kn target md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_tbl) &&
  mvp_copies_validb_in kn target b.(bsh_mt) #|b.(bsh_sh).(msh_origs)| (mvp_npars md) b.(bsh_cps).

(** Run 63: the born field check on every born field of every copy of the
    table (decidable; restricts only the born acceptance). *)
Definition mvp_born_allb (T : mvp_btab) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in forallb (fun b => forallb (fun c =>
        let Tc := List.rev c.(cstr_args) in mvp_born_fields_okb T k.1.1 cmd k kc Tc 0 Tc)
        b.(ind_ctors)) cmd.(ind_bodies)
    | None => true end) (mvp_bkeys T).

(** Run 64: the born lead check on every constructor of every key of the
    table, and the born reduct check on the new keys. *)
Definition mvp_born_ctorsb (keys : list mvp_key) (T : mvp_btab) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in forallb (fun b => forallb (fun c =>
        let Tc := List.rev c.(cstr_args) in
        mvp_born_leadb T k.1.1 cmd k kc Tc b c &&
        (existsb (fun k0 => k == k0) keys || alli (mvp_born_redb T k.1.1 cmd k kc Tc) 0 Tc))
        b.(ind_ctors)) cmd.(ind_bodies)
    | None => true end) (mvp_bkeys T).

(** Run 66: the instance of every born-only key (not among [keys]) is
    consistent with no constraint: the container is monomorphic with the
    empty instance, or polymorphic without constraints with an instance of
    the right length whose levels lie in [mvp_levels md cmd]
    ([mvp_poly_inst]; decidable; restricts only the born acceptance).  The
    old keys get the consistency from the source check
    ([mvp_key_consistent]). *)
Definition mvp_born_consb (keys : list mvp_key) (T : mvp_btab) : bool :=
  forallb (fun k => if existsb (fun k0 => k == k0) keys then true else
    match mvp_container Σ k with
    | Some cmd => if mvp_poly_inst cmd.(ind_universes) k.1.2
        then forallb (mvp_univ_okb (mvp_levels md cmd)) k.1.2 else false
    | None => true end) (mvp_bkeys T).

(** Run 66: the shape of every key of the table, as the copy constructor
    lemmas read it: an inductive container with as many parameters as the
    key arguments ([mvp_icontainer]), the container order and second-stage
    key checks of the gate ([mvp_copy_orderb], [mvp_s2_key_okb]), and the
    β key check with the alternatives over the compiled block
    ([mvp_beta_alt]) at the [ue] chosen by the born capture check
    ([mvp_bkey_ue], inlined).  Decidable; restricts only the born
    acceptance. *)
Definition mvp_born_keyb (b : mvp_bshared) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => let caps := mvp_bcaps b.(bsh_T) k in
      let ue := if mvp_container_capb_atl_bsh b.(bsh_T) None k cmd b.(bsh_mt) caps then None else Some (mvp_levels md cmd) in
      if mvp_icontainer cmd then if cmd.(ind_npars) =? #|k.2| then
      if mvp_copy_orderb Σ k.1.1 cmd then
      if mvp_s2_key_okb Σ target mvp_ssw k cmd then
        mvp_beta_key_okb_wyl ue Σ target md true (mvp_beta_alt ue Σ target md kn caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
      else false else false else false else false
    | None => true end) (mvp_bkeys b.(bsh_T)).

(** Run 69: the validity of the ORIGINAL constructors inside the born
    block (the old [mvp_compile_valid] reads [mvp_fields_okb], which the
    born-accepted blocks fail).  Decidable; restricts only the born
    acceptance. *)
Definition mvp_origs_validb_bsh (b : mvp_bshared) : bool :=
  mvp_copies_validb_in kn target b.(bsh_mt) #|b.(bsh_sh).(msh_origs)| (mvp_npars md) b.(bsh_sh).(msh_origs).

Definition mvp_born_okb_bsh (b : mvp_bshared) : bool :=
  if mvp_born_closedb Σ target md b.(bsh_T) then
  if mvp_born_allb b.(bsh_T) then
  if mvp_born_ctorsb b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_consb b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_keyb b then
  if mvp_copies_validb_bsh b then
  if mvp_copy_capb_bsh b then mvp_origs_validb_bsh b
  else false else false else false else false else false else false else false.

End BornChecks.

(* ---- run 212: merged from NestedMvpBornLeadX.v ---- *)
Module NestedMvpBornLeadX.
(** * Run 119 (D118-6): the born lead check over the run 63 walk at abstract checks

    The born lead check of a constructor ([mvp_born_leadb],
    NestedMvpBornChecks.v) reads the container lead check with the gate's
    instance check [mvp_lead_cvic (mvp_copy_cvy Σ) Σ] and the late fields
    with the strict checker.  Here both are parameters (NestedMvpLateG.v):
    [mvp_born_leadb_x lic lsc], [mvp_born_ctorsb_x lic lsc], the form read
    by the constructor typing (NestedMvpBornCtor.v, NestedMvpBornIdx.v,
    NestedMvpBornOld.v).  The former checks are the instances at the gate's
    checks, by conversion, and imply the abstract ones when the abstract
    checks accept what the gate's accept ([mvp_born_leadb_x_of],
    [mvp_born_ctorsb_x_of]).  The checks over a born walk and the n3
    conjunct of the acceptance are in NestedMvpBornLeadGx.v. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICReflect MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Import MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpBorn MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpLateG.
Set Default Goal Selector "!".

Import PCUICEnvironment.

Section BornX.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool).
Context (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).

Section Key.
Context (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (Tc : context).

Definition mvp_born_leadb_x (bc : one_inductive_body) (c : constructor_body) : bool :=
  let gb := mvp_born_first Σ target md T C cmd k kc Tc 0 Tc in
  let g := mvp_slead target mvp_ssw k 0 Tc in
  let g1 := Nat.min (mvp_slead target true k 0 Tc) gb in
  alli (fun i d => (i <=? gb) || negb (mvp_born_betaf target k i d)) 0 Tc &&
  (if g <=? gb then true else
   (mvp_cmd_index_freeb cmd || mvp_lead_ctorb_at_g lic C cmd gb bc c) &&
   alli (fun i d => (i <=? gb) || negb (no_ind_occ C d.(decl_type)) || mvp_born_betaf target k i d ||
      isSome (mvp_born_at Σ target md T C cmd k kc Tc i d.(decl_type)) ||
      mvp_late_fieldb_g lsc cmd i d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 Tc)) g1 i d) 0 Tc).

Lemma mvp_born_leadb_x_of (hli : mvp_lic_le Σ lic) (hls : mvp_lsc_le Σ lsc) bc c :
  mvp_born_leadb Σ target md T C cmd k kc Tc bc c -> mvp_born_leadb_x bc c.
Proof.
  rw /mvp_born_leadb /mvp_born_leadb_x. cbv zeta. move/andP => [-> h2]. cbn [andb].
  destruct (_ <=? _); [reflexivity|]. move/andP: h2 => [h3 h4]. apply/andP; split.
  - move/orP: h3 => [->|h3]; [reflexivity|]. apply/orP; right.
    exact (mvp_lead_ctorb_at_g_mono _ _ hli C cmd _ bc c h3).
  - refine (alli_impl _ _ _ _ _ h4). intros i d. cbv beta.
    move/orP => [/orP [->|h5]|h6]; [reflexivity| |].
    + by rw (mvp_late_fieldb_g_of Σ lsc hls cmd i d h5) !orbT.
    + by rw (mvp_late_field1b_g_of Σ lsc hls cmd _ _ i d h6) !orbT.
Qed.
End Key.

Definition mvp_born_ctorsb_x (keys : list mvp_key) (T : mvp_btab) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in forallb (fun b => forallb (fun c =>
        let Tc := List.rev c.(cstr_args) in
        mvp_born_leadb_x T k.1.1 cmd k kc Tc b c &&
        (existsb (fun k0 => k == k0) keys || alli (mvp_born_redb Σ target md T k.1.1 cmd k kc Tc) 0 Tc))
        b.(ind_ctors)) cmd.(ind_bodies)
    | None => true end) (mvp_bkeys T).

Lemma mvp_born_ctorsb_x_of (hli : mvp_lic_le Σ lic) (hls : mvp_lsc_le Σ lsc) keys T :
  mvp_born_ctorsb Σ target md keys T -> mvp_born_ctorsb_x keys T.
Proof.
  rw /mvp_born_ctorsb /mvp_born_ctorsb_x. move/forallb_forall => h. apply forallb_forall => k hk.
  move: (h k hk). destruct (mvp_container Σ k) as [cmd|]; [|done]. cbv zeta.
  move/forallb_forall => hb. apply forallb_forall => bc hbc. move: (hb bc hbc) => /forallb_forall hc.
  apply forallb_forall => c hcc. move: (hc c hcc) => /andP [h1 ->]. rw andbT.
  exact (mvp_born_leadb_x_of T k.1.1 cmd k _ _ hli hls bc c h1).
Qed.
End BornX.

End NestedMvpBornLeadX.

(* ---- run 212: merged from NestedMvpBornKey.v ---- *)
Module NestedMvpBornKey.
(** * Decision F stage 3 (run 65): the per-key hypotheses of the born table

    [born_field_typed] / [born_ctor_typed] take, for every key [k'] of the
    born table [T], hypotheses [hkey] about the copy of [k'].  Since run 65
    the argument check in them reads the bodies of the BORN block
    ([mvp_args_capb_mt .. mt ..], option (i) of run 64: the generic
    [Section Copy] of [NestedMvpCtorTyping] reads any block [mt0] whose
    bodies agree in sort and indices with the section block).

    This file discharges the parts of [hkey] read off the born capture
    conjunct [mvp_copy_capb_bsh] of [mvp_born_okb_bsh]: for every key of the
    table, at the [ue] that the gate chooses for it ([mvp_bkey_ue]),
    - [mvp_ue_ok ue (global_ext_levels Σ)];
    - [mvp_args_capb_mt ue .. (bsh_mt b) (mvp_bcaps T k) k cmd];
    - [mvp_copy_ix_wb .. ue .. k bc] for every body [bc];
    - [closedu_instance 0 k.1.2].
    The consistency of the instance and the well-formedness of the copy
    sorts of a born key are NOT read off the gate here (see the handoff). *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.NestedMvpBorn.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Lemma mvp_bcaps_in (T : mvp_btab) k : In k (mvp_bkeys T) -> In (k, mvp_bcaps T k) T.
Proof.
  rw /mvp_bkeys /mvp_bcaps. intros h.
  destruct (find (fun e => k == e.1) T) as [e|] eqn:hf.
  - apply find_some in hf as [hin he]. apply eqb_eq in he. subst k. by destruct e.
  - apply in_map_iff in h as [e [<- hin]]. have := find_none _ _ hf e hin. by rw eqb_refl.
Qed.

Section BornKey.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

Section Gate.
Context (D : global_declarations) (kn target : kername) (md : mutual_inductive_body).

(** The [ue] the born capture check chooses for the key [k]. *)
Definition mvp_bkey_ue (T : mvp_btab) (mt : mutual_inductive_body) (k : mvp_key) (cmd : mutual_inductive_body) : option LevelSet.t :=
  if mvp_container_capb_atl_bsh D target md T None k cmd mt (mvp_bcaps T k) then None else Some (mvp_levels md cmd).

Lemma mvp_container_capb_atl_bsh_inv T ue k cmd mt caps :
  mvp_container_capb_atl_bsh D target md T ue k cmd mt caps ->
  closedu_instance 0 k.1.2 /\ mvp_args_capb_mt ue D target md mt caps k cmd = true /\
  mvp_copy_indices_wb mvp_wx (mvp_copy_cv D) ue D k cmd.
Proof.
  rw /mvp_container_capb_atl_bsh.
  case: closedu_instance => //. case: mvp_args_capb_mt => //. case: mvp_rec_ctors_okb_b => //.
  case: mvp_ctors_allb => //. case: mvp_lead_yb => //. case: mvp_copy_indices_wb => //.
Qed.

Lemma mvp_bkey_atl (b : mvp_bshared) k cmd :
  mvp_copy_capb_bsh D kn target md b -> In k (mvp_bkeys b.(bsh_T)) -> mvp_container D k = Some cmd ->
  mvp_container_capb_atl_bsh D target md b.(bsh_T) (mvp_bkey_ue b.(bsh_T) b.(bsh_mt) k cmd) k cmd b.(bsh_mt)
    (mvp_bcaps b.(bsh_T) k).
Proof.
  rw /mvp_copy_capb_bsh. move/andP => [/andP [hf _] _] hk hcm.
  have h := proj1 (forallb_forall _ _) hf _ (mvp_bcaps_in _ _ hk). cbv beta in h. cbn [fst snd] in h.
  rw hcm in h. move: h. rw /mvp_container_capb_bsh /mvp_bkey_ue.
  case e: (mvp_container_capb_atl_bsh D target md (bsh_T b) None k cmd (bsh_mt b) (mvp_bcaps (bsh_T b) k)); move=> h;
    [exact e|exact h].
Qed.

(** The gate-read parts of [hkey] at the chosen [ue]. *)
Lemma mvp_bkey_gate (b : mvp_bshared) k cmd b0 bc :
  mvp_copy_capb_bsh D kn target md b -> In k (mvp_bkeys b.(bsh_T)) -> mvp_container D k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  closedu_instance 0 k.1.2 /\
  mvp_args_capb_mt (mvp_bkey_ue b.(bsh_T) b.(bsh_mt) k cmd) D target md b.(bsh_mt) (mvp_bcaps b.(bsh_T) k) k cmd = true /\
  mvp_copy_ix_wb mvp_wx (mvp_copy_cv D) (mvp_bkey_ue b.(bsh_T) b.(bsh_mt) k cmd) D k bc.
Proof.
  intros hc hk hcm hb.
  have [hu [ha hi]] := mvp_container_capb_atl_bsh_inv _ _ _ _ _ _ (mvp_bkey_atl b k cmd hc hk hcm).
  split; [exact hu|split; [exact ha|]].
  exact (proj1 (forallb_forall _ _) hi bc (nth_error_In _ _ hb)).
Qed.
End Gate.

Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let D := Σ0.(declarations).
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs) (fkn : fresh_global kn D)
  (onI : on_inductive (lift_typing typing) Σ kn md).

Lemma mvp_bkey_hue T mt k cmd : mvp_container D k = Some cmd ->
  mvp_ue_ok (mvp_bkey_ue D target md T mt k cmd) (global_ext_levels Σ).
Proof.
  intros hcm. rw /mvp_bkey_ue. destruct mvp_container_capb_atl_bsh; [exact I|]. cbn.
  intros l hl. apply LevelSet.union_spec. right.
  exact (mvp_key_levels Σ0 kn md wfΣ0 hud fkn onI k cmd hcm l hl).
Qed.

(** The born block of [mvp_bshare] is the block of [born_ctor_typed] at
    the table and keys of the share. *)
Lemma mvp_bshare_mt_T :
  let b := mvp_bshare D kn target md in
  b.(bsh_mt) = nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md)
    (mvp_copies_T D target md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) b.(bsh_T)).
Proof.
  cbv zeta. rw /mvp_bshare /mvp_bshare_of. cbn [bsh_mt bsh_sh bsh_T]. by rw mvp_share_origs.
Qed.

(** Run 65, item 1: the [ue], [mvp_args_capb_mt] and [mvp_copy_ix_wb]
    parts of [hkey] of [born_field_typed] / [born_ctor_typed], for every key
    of the table of [mvp_bshare], from the born capture conjunct. *)
Theorem mvp_bshare_hkey_gate (hc : mvp_copy_capb_bsh D kn target md (mvp_bshare D kn target md)) :
  let b := mvp_bshare D kn target md in
  let T := b.(bsh_T) in
  let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md)
    (mvp_copies_T D target md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) T) in
  forall k' cmd' b0 bc', In k' (mvp_bkeys T) -> mvp_container D k' = Some cmd' ->
  nth_error cmd'.(ind_bodies) b0 = Some bc' ->
  {ue' : option LevelSet.t & mvp_ue_ok ue' (global_ext_levels Σ) /\
    closedu_instance 0 k'.1.2 /\
    mvp_args_capb_mt ue' D target md mt (mvp_bcaps T k') k' cmd' = true /\
    mvp_copy_ix_wb mvp_wx (mvp_copy_cv D) ue' D k' bc'}.
Proof.
  intros b T mt k' cmd' b0 bc' hk hcm hb.
  exists (mvp_bkey_ue D target md T b.(bsh_mt) k' cmd').
  split; [exact (mvp_bkey_hue T b.(bsh_mt) k' cmd' hcm)|].
  rw /mt -mvp_bshare_mt_T. exact (mvp_bkey_gate D kn target md b k' cmd' b0 bc' hc hk hcm hb).
Qed.
End BornKey.
End NestedMvpBornKey.
