(* Distributed under the terms of the MIT license. *)
(** * Run 130, layers A1/A2 of option (A′): non-uniform data parameters
      of a top block read as leading indices

    A block whose last [k := ind_npars - ind_npars_rec] parameters are
    non-uniform (here [convSpec0], whose last parameter [Γ : context]
    changes in recursive premises) is refused by [mvp_block_okb], whose
    third conjunct asks [ind_npars_rec = #|ind_params|].  Option (A′)
    (user decision, design/R122-convSpec0.md §2, design/R129-Aprime-plan.md)
    reads those parameters as CAPTURES of the original bodies, i.e. leading
    indices of every body and leading fields of every constructor.

    [mvp_np_md md] is that reading, as a declaration: the parameters are the
    uniform prefix, [ind_params := skipn k], every body gets the dropped
    parameters as leading indices, every constructor gets them as leading
    arguments and the matching variables as leading conclusion indices.
    [ind_type], [cstr_type] and every [tInd kn args] node are untouched: the
    de Bruijn layout is the same (lemmas [mvp_np_*_type],
    [mvp_np_cstr_concl], [mvp_np_params_split]).  The transformation fires
    only on a decidable shape ([mvp_np_okb]: [k > 0], all parameters are
    assumptions and counted by [ind_npars]); otherwise it is the identity,
    so every old statement is the special case [k = 0]
    ([mvp_np_md_id], [mvp_np_md_k0], [mvp_block_okb_np_of]).

    A1: [mvp_block_okb_np := mvp_block_okb ∘ mvp_np_md], with
    [mvp_block_okb_np_spec] (under [mvp_np_okb] only finiteness and the
    variance are left).  A2: [mvp_compile_born_np], the born compile of the
    transformed block; old compile = special case
    ([mvp_compile_born_np_of]).

    Recorder note (run 130): the run 129 emulation [apr_md]
    (design/upb-recorder/r129/aprime/apr_emulation.v) has the same value on
    [convSpec0] (it writes the leading conclusion indices as explicit
    [tRel]s; here they are [to_extended_list_k] of the dropped
    parameters, equal when they are assumptions).

    Nothing is wired into the gate; no existing definition is changed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn.
From Stdlib Require Import ssreflect ssrbool.

Import PCUICEnvironment.

Set Default Goal Selector "!".

(** ** The transformation *)

(** Number of non-uniform parameters. *)
Definition mvp_np_k (md : mutual_inductive_body) : nat := md.(ind_npars) - md.(ind_npars_rec).

(** The dropped (non-uniform) parameters, as a context (innermost first,
    like [ind_params]): the last [k] parameters of the telescope. *)
Definition mvp_np_gs (md : mutual_inductive_body) : context := firstn (mvp_np_k md) md.(ind_params).

(** The kept (uniform) prefix. *)
Definition mvp_np_params (md : mutual_inductive_body) : context := skipn (mvp_np_k md) md.(ind_params).

(** Decidable shape on which the transformation fires. *)
Definition mvp_np_okb (md : mutual_inductive_body) : bool :=
  (0 <? mvp_np_k md) && (md.(ind_npars) =? #|md.(ind_params)|) && forallb is_assumption md.(ind_params).

Definition mvp_np_ctor (gs : context) (c : constructor_body) : constructor_body :=
  {| cstr_name := c.(cstr_name); cstr_args := c.(cstr_args) ++ gs;
     cstr_indices := to_extended_list_k gs #|c.(cstr_args)| ++ c.(cstr_indices);
     cstr_type := c.(cstr_type); cstr_arity := c.(cstr_arity) + #|gs| |}.

Definition mvp_np_body (gs : context) (b : one_inductive_body) : one_inductive_body :=
  {| ind_name := b.(ind_name); ind_indices := b.(ind_indices) ++ gs; ind_sort := b.(ind_sort);
     ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort); ind_kelim := b.(ind_kelim);
     ind_ctors := map (mvp_np_ctor gs) b.(ind_ctors); ind_projs := b.(ind_projs);
     ind_relevance := b.(ind_relevance) |}.

Definition mvp_np_md_raw (md : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := md.(ind_finite); ind_npars := md.(ind_npars_rec); ind_npars_rec := md.(ind_npars_rec);
     ind_params := mvp_np_params md; ind_bodies := map (mvp_np_body (mvp_np_gs md)) md.(ind_bodies);
     ind_universes := md.(ind_universes); ind_variance := md.(ind_variance) |}.

Definition mvp_np_md (md : mutual_inductive_body) : mutual_inductive_body :=
  if mvp_np_okb md then mvp_np_md_raw md else md.

(** ** Old statements as special cases *)

Lemma mvp_np_md_id md : mvp_np_okb md = false -> mvp_np_md md = md.
Proof. rw /mvp_np_md => ->. reflexivity. Qed.

Lemma mvp_np_md_k0 md : md.(ind_npars) <= md.(ind_npars_rec) -> mvp_np_md md = md.
Proof.
  intros h. apply mvp_np_md_id. rw /mvp_np_okb /mvp_np_k.
  have -> : ind_npars md - ind_npars_rec md = 0 by lia. reflexivity.
Qed.

Lemma mvp_np_md_raw_eq md : mvp_np_okb md = true -> mvp_np_md md = mvp_np_md_raw md.
Proof. rw /mvp_np_md => ->. reflexivity. Qed.

Lemma mvp_np_okb_spec md :
  mvp_np_okb md = true <->
  0 < mvp_np_k md /\ md.(ind_npars) = #|md.(ind_params)| /\ forallb is_assumption md.(ind_params).
Proof.
  rw /mvp_np_okb. split.
  - move=> /andP [/andP [/Nat.ltb_lt h1 /Nat.eqb_eq h2] h3]. auto.
  - intros (h1 & h2 & h3). apply/andP; split; [apply/andP; split|exact h3].
    + by apply/Nat.ltb_lt.
    + by apply/Nat.eqb_eq.
Qed.

(** ** Run 150: the widened shape [mvp_np_okbw]

    [npars_rec <= npars] instead of [0 < k]: at [k = 0] the raw
    transformation is the identity ([mvp_np_md_raw_k0]), so
    [mvp_np_md md = mvp_np_md_raw md] still holds ([mvp_np_md_raw_eqw]).
    Lemmas below that only use the shape are stated under [mvp_np_okbw]
    ([_w]); the old names are their instances ([mvp_np_okbw_of]). *)

Definition mvp_np_okbw (md : mutual_inductive_body) : bool :=
  (md.(ind_npars_rec) <=? md.(ind_npars)) && (md.(ind_npars) =? #|md.(ind_params)|) && forallb is_assumption md.(ind_params).

Lemma mvp_np_okbw_spec md :
  mvp_np_okbw md = true <->
  md.(ind_npars_rec) <= md.(ind_npars) /\ md.(ind_npars) = #|md.(ind_params)| /\ forallb is_assumption md.(ind_params).
Proof.
  rw /mvp_np_okbw. split.
  - move=> /andP [/andP [/Nat.leb_le h1 /Nat.eqb_eq h2] h3]. auto.
  - intros (h1 & h2 & h3). apply/andP; split; [apply/andP; split|exact h3].
    + by apply/Nat.leb_le.
    + by apply/Nat.eqb_eq.
Qed.

Lemma mvp_np_okbw_of md : mvp_np_okb md = true -> mvp_np_okbw md = true.
Proof.
  move=> /mvp_np_okb_spec [h1 [h2 h3]]. apply/mvp_np_okbw_spec. rw /mvp_np_k in h1. repeat split; [lia|exact h2|exact h3].
Qed.

Lemma mvp_np_body_nil b : mvp_np_body [] b = b.
Proof.
  destruct b as [na idx so ty tys ke ctors projs rel]. rw /mvp_np_body /=. rw app_nil_r. f_equal.
  induction ctors as [|c cs IH]; [reflexivity|]. cbn [map]. rw IH. f_equal.
  destruct c as [cn args cidx cty car]. rw /mvp_np_ctor /=. rw app_nil_r Nat.add_0_r. reflexivity.
Qed.

Lemma mvp_np_md_raw_k0 md : md.(ind_npars_rec) = md.(ind_npars) -> mvp_np_md_raw md = md.
Proof.
  destruct md as [fin np npr pars bods uni var]. cbn. intros e. subst npr.
  rw /mvp_np_md_raw /mvp_np_params /mvp_np_gs /mvp_np_k /= Nat.sub_diag /=.
  have -> : map (mvp_np_body []) bods = bods by elim: bods => [|b bs IH] //=; rw IH mvp_np_body_nil.
  reflexivity.
Qed.

Lemma mvp_np_md_raw_eqw md : mvp_np_okbw md = true -> mvp_np_md md = mvp_np_md_raw md.
Proof.
  intros h. destruct (mvp_np_okb md) eqn:ho; [exact (mvp_np_md_raw_eq md ho)|].
  rw (mvp_np_md_id md ho). symmetry. apply mvp_np_md_raw_k0.
  move: h => /mvp_np_okbw_spec [h1 [h2 h3]]. move: ho. rw /mvp_np_okb /mvp_np_k.
  destruct (Nat.eq_dec (ind_npars_rec md) (ind_npars md)) as [e|ne]; [exact (fun _ => e)|].
  have -> : (0 <? ind_npars md - ind_npars_rec md) = true by apply/Nat.ltb_lt; lia.
  by rw (proj2 (Nat.eqb_eq _ _) h2) h3.
Qed.

(** ** A1: the block check *)

Definition mvp_block_okb_np (md : mutual_inductive_body) : bool := mvp_block_okb (mvp_np_md md).

(** The old check implies the new one, on the same declaration. *)
Lemma mvp_np_md_of_block_okb md : mvp_block_okb md = true -> mvp_np_md md = md.
Proof.
  move=> /mvp_block_okb_spec [_ [_ e]]. destruct (mvp_np_okb md) eqn:h.
  - apply mvp_np_okb_spec in h as (h1 & h2 & _). rw /mvp_np_k in h1. lia.
  - by apply mvp_np_md_id.
Qed.

Lemma mvp_block_okb_np_of md : mvp_block_okb md = true -> mvp_block_okb_np md = true.
Proof. intros h. rw /mvp_block_okb_np (mvp_np_md_of_block_okb md h). exact h. Qed.

Lemma mvp_np_params_length_w md :
  mvp_np_okbw md = true -> #|mvp_np_params md| = md.(ind_npars_rec).
Proof.
  move=> /mvp_np_okbw_spec [h1 [h2 _]]. rw /mvp_np_params length_skipn. rw /mvp_np_k. lia.
Qed.
Lemma mvp_np_params_length md :
  mvp_np_okb md = true -> #|mvp_np_params md| = md.(ind_npars_rec).
Proof. intros h. exact (mvp_np_params_length_w md (mvp_np_okbw_of md h)). Qed.

Lemma mvp_np_gs_length_w md : mvp_np_okbw md = true -> #|mvp_np_gs md| = mvp_np_k md.
Proof.
  move=> /mvp_np_okbw_spec [h1 [h2 _]]. rw /mvp_np_gs length_firstn. rw /mvp_np_k. lia.
Qed.
Lemma mvp_np_gs_length md : mvp_np_okb md = true -> #|mvp_np_gs md| = mvp_np_k md.
Proof. intros h. exact (mvp_np_gs_length_w md (mvp_np_okbw_of md h)). Qed.

(** On the shape of [mvp_np_okb], the third conjunct of the block check
    holds by construction: only finiteness and the variance are left. *)
Lemma mvp_block_okb_np_spec md :
  mvp_np_okb md = true ->
  mvp_block_okb_np md = true <-> md.(ind_finite) = Finite /\ md.(ind_variance) = None.
Proof.
  intros h. rw /mvp_block_okb_np (mvp_np_md_raw_eq md h) mvp_block_okb_spec /=.
  rw (mvp_np_params_length md h). intuition.
Qed.

(** Either the old check, or the transformation fired and the block is
    finite without variance. *)
Lemma mvp_block_okb_np_cases md :
  mvp_block_okb_np md = true ->
  mvp_block_okb md = true \/
  (mvp_np_okb md = true /\ md.(ind_finite) = Finite /\ md.(ind_variance) = None).
Proof.
  rw /mvp_block_okb_np. destruct (mvp_np_okb md) eqn:h.
  - intros hb. right. split; [reflexivity|]. by apply (mvp_block_okb_np_spec md h).
  - rw (mvp_np_md_id md h). by left.
Qed.

(** ** The layout is unchanged *)

Lemma mvp_np_params_split md : mvp_np_params md ,,, mvp_np_gs md = md.(ind_params).
Proof. rw /app_context /mvp_np_params /mvp_np_gs. apply firstn_skipn. Qed.

Lemma mvp_np_md_bodies_w md :
  mvp_np_okbw md = true -> (mvp_np_md md).(ind_bodies) = map (mvp_np_body (mvp_np_gs md)) md.(ind_bodies).
Proof. intros h. by rw (mvp_np_md_raw_eqw md h). Qed.
Lemma mvp_np_md_bodies md :
  mvp_np_okb md = true -> (mvp_np_md md).(ind_bodies) = map (mvp_np_body (mvp_np_gs md)) md.(ind_bodies).
Proof. intros h. exact (mvp_np_md_bodies_w md (mvp_np_okbw_of md h)). Qed.

Lemma mvp_np_md_npars_w md : mvp_np_okbw md = true -> (mvp_np_md md).(ind_npars) = md.(ind_npars_rec).
Proof. intros h. by rw (mvp_np_md_raw_eqw md h). Qed.
Lemma mvp_np_md_npars md : mvp_np_okb md = true -> (mvp_np_md md).(ind_npars) = md.(ind_npars_rec).
Proof. intros h. exact (mvp_np_md_npars_w md (mvp_np_okbw_of md h)). Qed.

Lemma mvp_np_md_npars_rec md : (mvp_np_md md).(ind_npars_rec) = md.(ind_npars_rec).
Proof. rw /mvp_np_md. by destruct mvp_np_okb. Qed.

Lemma mvp_np_md_universes md : (mvp_np_md md).(ind_universes) = md.(ind_universes).
Proof. rw /mvp_np_md. by destruct mvp_np_okb. Qed.

Lemma mvp_np_md_finite md : (mvp_np_md md).(ind_finite) = md.(ind_finite).
Proof. rw /mvp_np_md. by destruct mvp_np_okb. Qed.

Lemma mvp_np_md_variance md : (mvp_np_md md).(ind_variance) = md.(ind_variance).
Proof. rw /mvp_np_md. by destruct mvp_np_okb. Qed.

Lemma mvp_np_md_bodies_length md : #|(mvp_np_md md).(ind_bodies)| = #|md.(ind_bodies)|.
Proof. rw /mvp_np_md. destruct mvp_np_okb; [by rw /= length_map|reflexivity]. Qed.

(** The parameters and the indices of a body, as one telescope, are those of
    the source: the dropped parameters moved from the end of one to the
    start of the other. *)
Lemma mvp_np_body_telescope gs (params : context) b :
  (params ,,, gs) ,,, b.(ind_indices) = params ,,, (mvp_np_body gs b).(ind_indices).
Proof. rw /app_context /=. by rw app_assoc. Qed.

Lemma mvp_np_ctor_telescope gs (params : context) c :
  (params ,,, gs) ,,, c.(cstr_args) = params ,,, (mvp_np_ctor gs c).(cstr_args).
Proof. rw /app_context /=. by rw app_assoc. Qed.

Lemma mvp_np_body_type gs b : (mvp_np_body gs b).(ind_type) = b.(ind_type).
Proof. reflexivity. Qed.

Lemma mvp_np_ctor_type gs c : (mvp_np_ctor gs c).(cstr_type) = c.(cstr_type).
Proof. reflexivity. Qed.

Lemma mvp_np_ctor_name gs c : (mvp_np_ctor gs c).(cstr_name) = c.(cstr_name).
Proof. reflexivity. Qed.

Lemma mvp_np_body_name gs b : (mvp_np_body gs b).(ind_name) = b.(ind_name).
Proof. reflexivity. Qed.

Lemma mvp_np_ctor_args_length gs c : #|(mvp_np_ctor gs c).(cstr_args)| = #|c.(cstr_args)| + #|gs|.
Proof. by rw /= length_app. Qed.

(** Local copies of [PCUICCtxInst.reln_alt_app] and
    [PCUICCtxInst.to_extended_list_k_app_ctx] (that file is not imported
    here, to keep the dependency cone small). *)
Lemma mvp_np_reln_alt_app k (Δ Γ : context) :
  reln_alt k (Δ ++ Γ) = reln_alt k Δ ++ reln_alt (#|Δ| + k) Γ.
Proof.
  induction Δ as [|d Δ ih] in k |- *; cbn; [reflexivity|].
  destruct d as [na [b|] ty]; cbn;
    rw ih; (replace (#|Δ| + (k + 1)) with (S #|Δ| + k) by lia); reflexivity.
Qed.

Lemma mvp_np_to_extended_list_k_app_ctx (Γ Δ : context) k :
  to_extended_list_k (Γ ,,, Δ) k =
  to_extended_list_k Γ (#|Δ| + k) ++ to_extended_list_k Δ k.
Proof.
  rw /app_context /to_extended_list_k !reln_alt_eq !app_nil_r.
  by rw mvp_np_reln_alt_app rev_app_distr.
Qed.

(** The conclusion of every constructor is literally the same term. *)
Lemma mvp_np_cstr_concl_w kn md i c :
  mvp_np_okbw md = true ->
  cstr_concl kn (mvp_np_md md) i (mvp_np_ctor (mvp_np_gs md) c) = cstr_concl kn md i c.
Proof.
  intros h. rw /cstr_concl (mvp_np_md_raw_eqw md h) /= /abstract_ind_instance /=.
  f_equal. have e := mvp_np_params_split md.
  transitivity (to_extended_list_k (mvp_np_params md ,,, mvp_np_gs md) #|cstr_args c| ++ cstr_indices c);
    last by rw e.
  rw mvp_np_to_extended_list_k_app_ctx length_app -app_assoc. f_equal. f_equal. lia.
Qed.
Lemma mvp_np_cstr_concl kn md i c :
  mvp_np_okb md = true ->
  cstr_concl kn (mvp_np_md md) i (mvp_np_ctor (mvp_np_gs md) c) = cstr_concl kn md i c.
Proof. intros h. exact (mvp_np_cstr_concl_w kn md i c (mvp_np_okbw_of md h)). Qed.

(** ** A3 helpers: the typing contexts of [mvp_np_md] are those of [md]

    The leading captures [gs] are the innermost parameters, so a field
    context or an index context of [mvp_np_md md] over the shifted
    parameters is, as a context, the one of [md] over all its parameters;
    the types [ind_type] / [cstr_type] are unchanged ([mvp_np_body_type],
    [mvp_np_ctor_type]). *)

Lemma mvp_np_ctx_shift md (Δ : context) :
  mvp_np_params md ,,, (Δ ++ mvp_np_gs md) = md.(ind_params) ,,, Δ.
Proof. rw /app_context -app_assoc. f_equal. apply (mvp_np_params_split md). Qed.

Lemma mvp_np_ctor_ctx md c :
  mvp_np_params md ,,, (mvp_np_ctor (mvp_np_gs md) c).(cstr_args) = md.(ind_params) ,,, c.(cstr_args).
Proof. apply mvp_np_ctx_shift. Qed.

Lemma mvp_np_body_ctx md b :
  mvp_np_params md ,,, (mvp_np_body (mvp_np_gs md) b).(ind_indices) = md.(ind_params) ,,, b.(ind_indices).
Proof. apply mvp_np_ctx_shift. Qed.

Lemma mvp_np_md_params_w md : mvp_np_okbw md = true -> (mvp_np_md md).(ind_params) = mvp_np_params md.
Proof. intros h. by rw (mvp_np_md_raw_eqw md h). Qed.
Lemma mvp_np_md_params md : mvp_np_okb md = true -> (mvp_np_md md).(ind_params) = mvp_np_params md.
Proof. intros h. exact (mvp_np_md_params_w md (mvp_np_okbw_of md h)). Qed.

Lemma mvp_np_gs_assumptions_w md :
  mvp_np_okbw md = true -> context_assumptions (mvp_np_gs md) = mvp_np_k md.
Proof.
  move=> h. have hl := mvp_np_gs_length_w md h. move: h => /andP [_ ha].
  have hg : forallb is_assumption (mvp_np_gs md).
  { move: ha. rw /mvp_np_gs. generalize (mvp_np_k md) (ind_params md) => n l.
    elim: l n => [|d l IH] [|n] /=; try (intros; reflexivity).
    move=> /andP [hd hl']. by rw hd (IH n hl'). }
  rw -hl. clear hl. induction (mvp_np_gs md) as [|d l IH] => //=.
  move: hg => /= /andP [hd hl']. destruct d as [na [b|] ty]; cbn in hd |- * => //. by rw IH.
Qed.
Lemma mvp_np_gs_assumptions md :
  mvp_np_okb md = true -> context_assumptions (mvp_np_gs md) = mvp_np_k md.
Proof. intros h. exact (mvp_np_gs_assumptions_w md (mvp_np_okbw_of md h)). Qed.

Lemma mvp_np_ctor_assumptions_w md c :
  mvp_np_okbw md = true ->
  context_assumptions (mvp_np_ctor (mvp_np_gs md) c).(cstr_args) = context_assumptions c.(cstr_args) + mvp_np_k md.
Proof. move=> h /=. by rw context_assumptions_app (mvp_np_gs_assumptions_w md h). Qed.
Lemma mvp_np_ctor_assumptions md c :
  mvp_np_okb md = true ->
  context_assumptions (mvp_np_ctor (mvp_np_gs md) c).(cstr_args) = context_assumptions c.(cstr_args) + mvp_np_k md.
Proof. intros h. exact (mvp_np_ctor_assumptions_w md c (mvp_np_okbw_of md h)). Qed.

(** ** A2: the born compile of the transformed block *)

Section BornNp.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (kn target : kername).

Definition mvp_compile_born_np (md : mutual_inductive_body) : mutual_inductive_body :=
  mvp_compile_born Σ kn target (mvp_np_md md).

Lemma mvp_compile_born_np_of md : mvp_block_okb md = true -> mvp_compile_born_np md = mvp_compile_born Σ kn target md.
Proof. intros h. by rw /mvp_compile_born_np (mvp_np_md_of_block_okb md h). Qed.

Lemma mvp_compile_born_np_k0 md :
  md.(ind_npars) <= md.(ind_npars_rec) -> mvp_compile_born_np md = mvp_compile_born Σ kn target md.
Proof. intros h. by rw /mvp_compile_born_np (mvp_np_md_k0 md h). Qed.

End BornNp.
