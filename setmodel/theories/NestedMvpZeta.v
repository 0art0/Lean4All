(* Distributed under the terms of the MIT license. *)
(** * Eliminating block-free let-in constructor fields (run 20, Z1)

    [mvp_zeta_block kn md] removes every let-in among the constructor
    fields of [md], substituting its body into the fields and indices that
    follow ([smash_context] for the fields, [mvp_zeta_term] for the indices,
    which walks the fields the same way), and rebuilds the stored
    constructor types by the formula of [cstr_eq].  Parameters, sorts,
    eliminations, relevance, universes and variance are kept.

    The pass is decidable and partial: it refuses a body with projections
    and a block whose parameters are not all assumptions or whose variance
    check fails once rebuilt (as the normalizing pass does).  The gate asks
    besides that every let-in field's body and type be block-free
    ([mvp_zeta_freeb]). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICPositivityDefault.
From MetaRocq.SetModel Require SupportedNestedSpec.
From MetaRocq.SetModel Require Import NestedMvpNormPass.
Set Default Goal Selector "!".

(** [mvp_zeta_term acc Γ t]: [t] lives under [acc ,,, Γ] ([acc] innermost);
    the result lives under [smash_context acc Γ]. *)
Fixpoint mvp_zeta_term (acc Γ : context) (t : term) : term :=
  match Γ with
  | [] => t
  | d :: Γ =>
    match d.(decl_body) with
    | Some b => mvp_zeta_term (subst_context [b] 0 acc) Γ (subst [b] #|acc| t)
    | None => mvp_zeta_term (acc ++ [d]) Γ t
    end
  end.

Section Zeta.
Context (kn : kername).

Definition mvp_zeta_ctor (md : mutual_inductive_body) (i : nat) (b : one_inductive_body)
  (c : constructor_body) : constructor_body :=
  let args' := smash_context [] c.(cstr_args) in
  let idx' := map (mvp_zeta_term [] c.(cstr_args)) c.(cstr_indices) in
  {| cstr_name := c.(cstr_name); cstr_args := args'; cstr_indices := idx';
     cstr_type := mvp_ctor_type kn md i b args' idx'; cstr_arity := c.(cstr_arity) |}.

Definition mvp_zeta_body (md : mutual_inductive_body) (i : nat) (b : one_inductive_body) :
  option one_inductive_body :=
  if Sort.is_sprop b.(ind_sort) then None else
  match b.(ind_projs) with
  | [] =>
    Some {| ind_name := b.(ind_name); ind_indices := b.(ind_indices); ind_sort := b.(ind_sort);
            ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort); ind_kelim := b.(ind_kelim);
            ind_ctors := map (mvp_zeta_ctor md i b) b.(ind_ctors); ind_projs := [];
            ind_relevance := b.(ind_relevance) |}
  | _ => None
  end.

Definition mvp_zeta_block (md : mutual_inductive_body) : option mutual_inductive_body :=
  match mvp_omapi (mvp_zeta_body md) 0 md.(ind_bodies) with
  | Some bs' =>
    let md' := {| ind_finite := md.(ind_finite); ind_npars := md.(ind_npars);
                  ind_npars_rec := md.(ind_npars_rec); ind_params := md.(ind_params);
                  ind_bodies := bs'; ind_universes := md.(ind_universes);
                  ind_variance := md.(ind_variance) |} in
    if forallb SupportedNestedSpec.is_assumption md.(ind_params) && pcuic_inductive_variance_ok kn md'
    then Some md' else None
  | None => None
  end.

(** The decidable side conditions of the arm: some let-in field exists (so the
    arm never duplicates an existing one), and every let-in field is
    block-free. *)
Definition mvp_decl_letb (d : context_decl) : bool :=
  match d.(decl_body) with Some _ => true | None => false end.

Definition mvp_has_letb (md : mutual_inductive_body) : bool :=
  existsb (fun b => existsb (fun c => existsb mvp_decl_letb c.(cstr_args)) b.(ind_ctors)) md.(ind_bodies).

Definition mvp_zeta_free_declb (d : context_decl) : bool :=
  match d.(decl_body) with
  | Some t => no_ind_occ kn t && no_ind_occ kn d.(decl_type)
  | None => true
  end.

Definition mvp_zeta_freeb (md : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (fun c => forallb mvp_zeta_free_declb c.(cstr_args)) b.(ind_ctors)) md.(ind_bodies).

End Zeta.

(** ** Basic facts *)

Lemma mvp_zeta_smash_assumptions (acc Γ : context) :
  context_assumptions (smash_context acc Γ) = context_assumptions acc + context_assumptions Γ.
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH] in acc |- *; cbn; [lia| |].
  - rw IH context_assumptions_subst. reflexivity.
  - rw IH context_assumptions_app /=. lia.
Qed.

Lemma mvp_zeta_block_inv kn md md' : mvp_zeta_block kn md = Some md' ->
  md'.(ind_finite) = md.(ind_finite) /\ md'.(ind_npars) = md.(ind_npars) /\
  md'.(ind_npars_rec) = md.(ind_npars_rec) /\ md'.(ind_params) = md.(ind_params) /\
  md'.(ind_universes) = md.(ind_universes) /\ md'.(ind_variance) = md.(ind_variance) /\
  forallb SupportedNestedSpec.is_assumption md.(ind_params) /\ pcuic_inductive_variance_ok kn md' /\
  mvp_omapi (mvp_zeta_body kn md) 0 md.(ind_bodies) = Some md'.(ind_bodies).
Proof.
  rw /mvp_zeta_block. destruct mvp_omapi as [bs'|]; [|discriminate].
  destruct (forallb _ _ && _) eqn:h; [|discriminate]. intros [= <-]. move/andP: h => [h1 h2].
  cbn. repeat split; assumption.
Qed.

Lemma mvp_zeta_body_inv kn md i b b' : mvp_zeta_body kn md i b = Some b' ->
  Sort.is_sprop b.(ind_sort) = false /\ b.(ind_projs) = [] /\
  b' = {| ind_name := b.(ind_name); ind_indices := b.(ind_indices); ind_sort := b.(ind_sort);
          ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort); ind_kelim := b.(ind_kelim);
          ind_ctors := map (mvp_zeta_ctor kn md i b) b.(ind_ctors); ind_projs := [];
          ind_relevance := b.(ind_relevance) |}.
Proof.
  rw /mvp_zeta_body. destruct (Sort.is_sprop _) eqn:hs; [discriminate|].
  destruct (ind_projs b) eqn:hp; [|discriminate]. intros [= <-]. now repeat split.
Qed.

Lemma mvp_zeta_arities kn md md' : mvp_zeta_block kn md = Some md' ->
  arities_decl md' = arities_decl md.
Proof.
  intros h. destruct (mvp_zeta_block_inv _ _ _ h) as [e1 [e2 [e3 [e4 [e5 [e6 [_ [_ e7]]]]]]]].
  unfold arities_decl. rw e1 e2 e3 e4 e5. f_equal.
  refine (mvp_omapi_map _ arities_body arities_body _ _ _ _ e7).
  intros i x y hy. destruct (mvp_zeta_body_inv _ _ _ _ _ hy) as [_ [_ ->]]. reflexivity.
Qed.

(** ** The zeta map at a depth *)

(** [mvp_zeta_term acc Γ] only reads the length of [acc]. *)
Fixpoint mvp_zt (n : nat) (Γ : context) (t : term) : term :=
  match Γ with
  | [] => t
  | d :: Γ =>
    match d.(decl_body) with
    | Some b => mvp_zt n Γ (subst [b] n t)
    | None => mvp_zt (S n) Γ t
    end
  end.

Lemma mvp_zeta_term_zt Γ : forall acc t, mvp_zeta_term acc Γ t = mvp_zt #|acc| Γ t.
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH]; intros acc t; cbn; [reflexivity| |].
  - rw IH subst_context_length. reflexivity.
  - rw IH length_app /= Nat.add_1_r. reflexivity.
Qed.

Lemma mvp_zt_prod Γ : forall n na sA sB A B,
  mvp_zt n Γ (tProd na sA sB A B) = tProd na sA sB (mvp_zt n Γ A) (mvp_zt (S n) Γ B).
Proof.
  induction Γ as [|[na' [b|] ty s] Γ IH]; intros n na sA sB A B; cbn; [reflexivity| |].
  - rw IH. reflexivity.
  - rw IH. reflexivity.
Qed.

Lemma mvp_zt_up Γ : forall n s l A, mvp_zt n Γ (tUp s l A) = tUp s l (mvp_zt n Γ A).
Proof.
  induction Γ as [|[na' [b|] ty s'] Γ IH]; intros n s l A; cbn; [reflexivity| |]; now rw IH.
Qed.

Lemma mvp_zt_upA Γ : forall n T l f, mvp_zt n Γ (tUpA T l f) = tUpA (mvp_zt n Γ T) l (mvp_zt n Γ f).
Proof.
  induction Γ as [|[na' [b|] ty s'] Γ IH]; intros n T l f; cbn; [reflexivity| |]; now rw IH.
Qed.

Lemma mvp_zt_ind Γ : forall n ind u args, mvp_zt n Γ (tInd ind u args) = tInd ind u (map (mvp_zt n Γ) args).
Proof.
  induction Γ as [|[na' [b|] ty s'] Γ IH]; intros n ind u args; cbn; [now rw map_id| |].
  - rw IH map_map. reflexivity.
  - now rw IH.
Qed.

(** The smashed context: an assumption is read through the lets outside it. *)
Lemma mvp_smash_cons Γ : forall d acc,
  smash_context (d :: acc) Γ = map_decl (mvp_zt #|acc| Γ) d :: smash_context acc Γ.
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH]; intros d acc; cbn.
  - now rw map_decl_id.
  - rw subst_context_snoc IH subst_context_length compose_map_decl Nat.add_0_r. reflexivity.
  - change ((d :: acc) ++ ?x) with (d :: (acc ++ x)). rw IH length_app /= Nat.add_1_r. reflexivity.
Qed.

Lemma mvp_smash_nil_ass d Γ : d.(decl_body) = None ->
  smash_context [] (d :: Γ) = map_decl (mvp_zt 0 Γ) d :: smash_context [] Γ.
Proof. intros hb. destruct d as [na bo ty s]; cbn in hb; subst bo. exact (mvp_smash_cons Γ _ []). Qed.

Lemma mvp_smash_nil_let d b Γ : d.(decl_body) = Some b -> smash_context [] (d :: Γ) = smash_context [] Γ.
Proof. intros hb. destruct d as [na bo ty s]; cbn in hb; subst bo. reflexivity. Qed.

(** The position of an assumption in the smashed context. *)
Lemma mvp_smash_nth Γ : forall q dd, nth_error Γ q = Some dd -> dd.(decl_body) = None ->
  exists pre, smash_context [] Γ = pre ++ map_decl (mvp_zt 0 (skipn (S q) Γ)) dd :: smash_context [] (skipn (S q) Γ) /\
    #|pre| = context_assumptions (firstn q Γ).
Proof.
  induction Γ as [|d Γ IH]; intros q dd hq hb; [destruct q; discriminate|].
  destruct q as [|q]; cbn in hq.
  - injection hq as <-. exists []. rw (mvp_smash_nil_ass _ _ hb). split; reflexivity.
  - destruct (IH q dd hq hb) as [pre [e hl]]. destruct (decl_body d) as [b|] eqn:hd.
    + exists pre. rw (mvp_smash_nil_let _ _ _ hd) e. split; [reflexivity|]. cbn. now rw hd.
    + exists (map_decl (mvp_zt 0 Γ) d :: pre). rw (mvp_smash_nil_ass _ _ hd) e. split; [reflexivity|].
      cbn. rw hd hl. reflexivity.
Qed.

(** The shape of a recursive argument survives the zeta map. *)
Lemma mvp_decompose_subst σ T : forall k0 s0 Δ ind u args s',
  PCUICInductiveRenaming.decompose_prods T s0 = (Δ, tInd ind u args, s') ->
  exists Δ', PCUICInductiveRenaming.decompose_prods (subst σ k0 T) s0 = (Δ', tInd ind u (map (subst σ (k0 + #|Δ|)) args), s') /\
    #|Δ'| = #|Δ|.
Proof.
  induction T; intros k0 s0 Δ ind' u' args' s'' h; cbn in h |- *; try discriminate.
  - exact (IHT k0 _ Δ ind' u' args' s'' h).
  - match type of h with context [PCUICInductiveRenaming.decompose_prods ?B ?sB] =>
      destruct (PCUICInductiveRenaming.decompose_prods B sB) as [[Δ2 T2'] s2'] eqn:e2 end.
    injection h as <- -> <-.
    destruct (IHT2 (S k0) _ Δ2 ind' u' args' _ e2) as [Δ' [e hl]]. rw e.
    eexists. split.
    + replace (k0 + #|Δ2 ++ _|) with (S k0 + #|Δ2|) by (rw length_app /=; lia). reflexivity.
    + rw !length_app hl. reflexivity.
  - injection h as <- <- <- <- <-. exists []. rw Nat.add_0_r. split; reflexivity.
  - exact (IHT2 k0 _ Δ ind' u' args' s'' h).
Qed.

Lemma mvp_decompose_zt Γ : forall n T s Δ ind u args s',
  PCUICInductiveRenaming.decompose_prods T s = (Δ, tInd ind u args, s') ->
  exists Δ', PCUICInductiveRenaming.decompose_prods (mvp_zt n Γ T) s = (Δ', tInd ind u (map (mvp_zt (n + #|Δ|) Γ) args), s') /\
    #|Δ'| = #|Δ|.
Proof.
  induction Γ as [|[na [b|] ty s0] Γ IH]; intros n T s Δ ind u args s' h; cbn.
  - exists Δ. rw map_id. split; [exact h|reflexivity].
  - destruct (mvp_decompose_subst [b] T n s Δ ind u args s' h) as [Δ1 [e1 l1]].
    destruct (IH n _ s Δ1 ind u _ s' e1) as [Δ2 [e2 l2]]. exists Δ2. rw e2 map_map l1. split; [reflexivity|lia].
  - destruct (IH (S n) T s Δ ind u args s' h) as [Δ2 [e2 l2]]. exists Δ2. rw e2. split; [|exact l2].
    do 3 f_equal; try lia.
Qed.

(** ** No match on the block (restriction z6)

    The model of the zeta'd block interprets the matches on the block with
    the branch telescopes of the zeta'd constructors; the source block's own
    terms must not read them. *)
Fixpoint mvp_nocase (kn : kername) (t : term) : bool :=
  match t with
  | tProd _ _ _ A B => mvp_nocase kn A && mvp_nocase kn B
  | tLambda _ _ _ A B t => mvp_nocase kn A && mvp_nocase kn B && mvp_nocase kn t
  | tLetIn _ _ b B t T => mvp_nocase kn b && mvp_nocase kn B && mvp_nocase kn t && mvp_nocase kn T
  | tApp _ _ _ A B u w => mvp_nocase kn A && mvp_nocase kn B && mvp_nocase kn u && mvp_nocase kn w
  | tInd _ _ args => forallb (mvp_nocase kn) args
  | tConstruct _ _ _ args => forallb (mvp_nocase kn) args
  | tCase ci p c brs =>
    negb (kn == ci.(ci_ind).(inductive_mind)) && forallb (mvp_nocase kn) p.(pparams) && mvp_nocase kn c &&
    forallb (fun br => mvp_nocase kn br.(bbody)) brs
  | tProj _ _ _ _ c => mvp_nocase kn c
  | tFix mfix _ => forallb (fun d => mvp_nocase kn d.(dtype) && mvp_nocase kn d.(dbody)) mfix
  | tUp _ _ A => mvp_nocase kn A
  | tUpA _ _ f => mvp_nocase kn f (* the set model reads an arity lift as its body *)
  | tStr _ _ e => mvp_nocase kn e (* a literal is read as its expansion *)
  | _ => true
  end.

Definition mvp_nocase_decl kn (d : context_decl) : bool :=
  option_default (mvp_nocase kn) d.(decl_body) true && mvp_nocase kn d.(decl_type).

Definition mvp_nocase_ctx kn (Γ : context) : bool := forallb (mvp_nocase_decl kn) Γ.

Definition mvp_nocase_block kn (md : mutual_inductive_body) : bool :=
  mvp_nocase_ctx kn md.(ind_params) &&
  forallb (fun b => mvp_nocase_ctx kn b.(ind_indices) &&
    forallb (fun c => mvp_nocase_ctx kn c.(cstr_args) && forallb (mvp_nocase kn) c.(cstr_indices)) b.(ind_ctors))
    md.(ind_bodies).

(** ** Run 193: recursive fields are not hidden behind lets (moved from
    NestedMvpContainerZ.v, where [zt_recarg_okb] decides it; hypothesis of
    [container_model_zeta], ModelNestedZetaBlock.v). *)
Definition zt_recarg_ok (kn : kername) (Γ : context) : Prop :=
  forall q dd, nth_error Γ q = Some dd -> dd.(decl_body) = None ->
  forall Δ ind u args s, PCUICInductiveRenaming.decompose_prods (mvp_zt 0 (skipn (S q) Γ) dd.(decl_type)) sProp = (Δ, tInd ind u args, s) ->
  ind.(inductive_mind) = kn ->
  exists Δ0 args0 s0, PCUICInductiveRenaming.decompose_prods dd.(decl_type) sProp = (Δ0, tInd ind u args0, s0).

Definition zt_block_recarg_ok (kn : kername) (md : mutual_inductive_body) : Prop :=
  forall i b k c, nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) k = Some c ->
  zt_recarg_ok kn c.(cstr_args).

(** Run 196: the deciders (moved from NestedMvpContainerZ.v). *)

Definition zt_recarg_declb (kn : kername) (Γ : context) (d : context_decl) : bool :=
  match d.(decl_body) with
  | Some _ => true
  | None =>
    match PCUICInductiveRenaming.decompose_prods (mvp_zt 0 Γ d.(decl_type)) sProp with
    | (_, tInd ind u _, _) =>
      if eqb ind.(inductive_mind) kn then
        match PCUICInductiveRenaming.decompose_prods d.(decl_type) sProp with
        | (_, tInd ind0 u0 _, _) => eqb ind0 ind && eqb u0 u
        | _ => false
        end
      else true
    | _ => true
    end
  end.

Fixpoint zt_recarg_okb (kn : kername) (Γ : context) : bool :=
  match Γ with
  | [] => true
  | d :: Γ => zt_recarg_declb kn Γ d && zt_recarg_okb kn Γ
  end.

Lemma zt_recarg_okb_spec kn Γ : zt_recarg_okb kn Γ -> zt_recarg_ok kn Γ.
Proof.
  induction Γ as [|d Γ IH]; intros h q dd hq; [destruct q; discriminate|].
  cbn in h. move/andP: h => [hd hr].
  destruct q as [|q].
  - cbn in hq. injection hq as <-. intros hbd Δ ind u args s hdec hind.
    move: hd. rw /zt_recarg_declb hbd /= hdec hind eqb_refl.
    destruct (PCUICInductiveRenaming.decompose_prods (decl_type d) sProp) as [[Δ0 T0] s0].
    destruct T0 as [] ; try discriminate.
    destruct (eqb_spec ind0 ind) as [->|]; [|discriminate]. destruct (eqb_spec ui u) as [->|]; [|discriminate]. intros _. now exists Δ0, args0, s0.
  - exact (IH hr q dd hq).
Qed.

Definition zt_block_recarg_okb (kn : kername) (md : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (fun c => zt_recarg_okb kn c.(cstr_args)) b.(ind_ctors)) md.(ind_bodies).

Lemma zt_block_recarg_okb_spec kn md : zt_block_recarg_okb kn md -> zt_block_recarg_ok kn md.
Proof.
  intros h i b k c hb hc. apply zt_recarg_okb_spec.
  have hb' := proj1 (forallb_forall _ _) h b (nth_error_In _ _ hb).
  exact (proj1 (forallb_forall _ _) hb' c (nth_error_In _ _ hc)).
Qed.

(** Run 196 (mechanism A1r): the guarded zeta image of a declared block, the
    container of its keys ([NestedMvpCompile.mvp_container]).  It is the image
    only when the block has a let-in constructor field, the image exists and no
    recursive field is hidden behind a let; the declared block otherwise. *)
Definition mvp_zeta_gd (kn : kername) (c : mutual_inductive_body) : mutual_inductive_body :=
  if mvp_has_letb c then
    match mvp_zeta_block kn c with
    | Some c' => if zt_block_recarg_okb kn c then c' else c
    | None => c
    end
  else c.

Lemma mvp_zeta_gd_spec kn c : mvp_zeta_gd kn c = c \/
  (mvp_has_letb c /\ zt_block_recarg_okb kn c /\ mvp_zeta_block kn c = Some (mvp_zeta_gd kn c)).
Proof.
  rw /mvp_zeta_gd. destruct (mvp_has_letb c) eqn:hl; [|now left].
  destruct (mvp_zeta_block kn c) eqn:e; [|now left].
  destruct (zt_block_recarg_okb kn c) eqn:hr; [|now left]. right. now repeat split.
Qed.

Lemma mvp_zeta_gd_noletb kn c : mvp_has_letb c = false -> mvp_zeta_gd kn c = c.
Proof. intros h. rw /mvp_zeta_gd h. reflexivity. Qed.

(** The guarded image keeps the universes, parameters, number of
    parameters, number of bodies and arities of the raw block. *)
Lemma mvp_zeta_gd_inv kn c :
  (mvp_zeta_gd kn c).(ind_universes) = c.(ind_universes) /\ (mvp_zeta_gd kn c).(ind_params) = c.(ind_params) /\
  (mvp_zeta_gd kn c).(ind_npars) = c.(ind_npars) /\ #|(mvp_zeta_gd kn c).(ind_bodies)| = #|c.(ind_bodies)| /\
  arities_decl (mvp_zeta_gd kn c) = arities_decl c.
Proof.
  destruct (mvp_zeta_gd_spec kn c) as [e|[_ [_ hz]]]; [rw e; now repeat split|].
  destruct (mvp_zeta_block_inv _ _ _ hz) as [_ [e2 [_ [e4 [e5 [_ [_ [_ e7]]]]]]]].
  split; [exact e5|split; [exact e4|split; [exact e2|split]]].
  - exact (proj1 (NestedMvpNormPass.mvp_omapi_nth _ _ _ _ e7)).
  - exact (mvp_zeta_arities _ _ _ hz).
Qed.

(** Run 198: a body of the guarded image comes from the raw body at the
    same index, with the same indices. *)
Lemma mvp_zeta_gd_body kn c i b : nth_error (mvp_zeta_gd kn c).(ind_bodies) i = Some b ->
  exists b0, nth_error c.(ind_bodies) i = Some b0 /\ b0.(ind_indices) = b.(ind_indices).
Proof.
  destruct (mvp_zeta_gd_spec kn c) as [e|[_ [_ hz]]]; [rw e => h; now exists b|].
  destruct (mvp_zeta_block_inv _ _ _ hz) as (_ & _ & _ & _ & _ & _ & _ & _ & ho).
  intros h. destruct (mvp_omapi_nth_rev _ _ _ _ ho _ _ h) as [b0 [hb0 hz0]].
  exists b0. split; [exact hb0|]. destruct (mvp_zeta_body_inv _ _ _ _ _ hz0) as (_ & _ & ->). reflexivity.
Qed.
