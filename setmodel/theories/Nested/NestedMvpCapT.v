(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICReflect.
Require MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.SetModel.Nested.SupportedNestedSpec.
Require MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMutualSyntax.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMvpNorm.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpShare Stdlib.ssr.ssreflect.
Require Stdlib.ssr.ssrbool.
(** * Run 124 (D123-1 (c), L2a): the lifted-sort functions over an abstract
    capture-sort test

    The typing chain of the copies (Section Copy of [NestedMvpCtorTyping.v]
    and above) was stated at the syntactic capture test [mvp_cap_sort_okb]
    ([mvp_cap_sort], [mvp_cap_sorts_okb], [mvp_copy_sort_sh],
    [mvp_copy_sorts_sh]).  The emitted block uses the oracle test
    [mvp_cap_sort_okb_u] ([NestedMvpBornIxW.v]).  This file gives the same
    functions over an arbitrary per-binder test [cso]:

    - [mvp_cap_sorts_okb_t cso], [mvp_cap_sort_t cso], [mvp_copy_sort_sh_t cso],
      [mvp_copy_sorts_sh_t cso];
    - the old functions are the instances at [mvp_cap_sort_okb]: by
      conversion for the non-recursive ones ([_syn], [reflexivity]), by
      induction for the list ([mvp_copy_sorts_sh_t_syn]).

    The gate-evaluated definitions of [NestedMvpCompile.v] and
    [NestedMvpShare.v] are untouched.  No property of [cso] is assumed here:
    the soundness of the test is a hypothesis of the consumers that need it. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpNorm NestedMvpCompile NestedMvpShare.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Import PCUICEnvironment.

Section CapT.
Context (cso : sort -> nested_binder -> bool).

Definition mvp_cap_sorts_okb_t (caps : list nested_binder) (ui : Instance.t) (cmd : mutual_inductive_body) : bool :=
  forallb (fun bc => forallb (cso bc.(ind_sort)@[ui]) caps) cmd.(ind_bodies).

Definition mvp_cap_sort_t (caps : list nested_binder) (ui : Instance.t) (cmd : mutual_inductive_body) (s : sort) : sort :=
  if mvp_cap_sorts_okb_t caps ui cmd then s else mvp_sort_lift caps s.

Lemma mvp_cap_sort_t_id caps ui cmd s : mvp_cap_sorts_okb_t caps ui cmd = true -> mvp_cap_sort_t caps ui cmd s = s.
Proof. rw /mvp_cap_sort_t. now intros ->. Qed.

Lemma mvp_cap_sort_t_lift caps ui cmd s : mvp_cap_sorts_okb_t caps ui cmd = false ->
  mvp_cap_sort_t caps ui cmd s = mvp_sort_lift caps s.
Proof. rw /mvp_cap_sort_t. now intros ->. Qed.

Lemma mvp_cap_sorts_okb_t_nil ui cmd : mvp_cap_sorts_okb_t [] ui cmd = true.
Proof. rw /mvp_cap_sorts_okb_t. induction (ind_bodies cmd); cbn; auto. Qed.

Context {hxf : mvp_hxf} (target : kername).

Definition mvp_copy_sort_sh_t (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (q : nat) (d : context_decl) : sort :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
  | mk_rec _ _ => mvp_cap_sort_t kc k.1.2 cmd d.(decl_sort)
  | mk_pi _ s1 s2 _ _ _ =>
    if mvp_cap_sorts_okb_t kc k.1.2 cmd then d.(decl_sort)
    else Sort.sort_of_product (subst_instance k.1.2 s1) (mvp_cap_sort_t kc k.1.2 cmd (subst_instance k.1.2 s2))
  | mk_fixed =>
    match mvp_beta_src_b target mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) with
    | Some b => b
    | None => d.(decl_sort)
    end
  end.

Fixpoint mvp_copy_sorts_sh_t (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_copy_sort_sh_t C cmd k kc q d) d :: mvp_copy_sorts_sh_t C cmd k kc (S q) T
  end.

Lemma mvp_copy_sorts_sh_t_length C cmd k kc q T : #|mvp_copy_sorts_sh_t C cmd k kc q T| = #|T|.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rw IH. Qed.

End CapT.

(** ** The old functions are the instances at the syntactic test *)
Lemma mvp_cap_sorts_okb_t_syn caps ui cmd :
  mvp_cap_sorts_okb_t mvp_cap_sort_okb caps ui cmd = mvp_cap_sorts_okb caps ui cmd.
Proof. reflexivity. Qed.

Lemma mvp_cap_sort_t_syn caps ui cmd s : mvp_cap_sort_t mvp_cap_sort_okb caps ui cmd s = mvp_cap_sort caps ui cmd s.
Proof. reflexivity. Qed.

Lemma mvp_copy_sort_sh_t_syn {hxf : mvp_hxf} target C cmd k kc q d :
  mvp_copy_sort_sh_t mvp_cap_sort_okb target C cmd k kc q d = mvp_copy_sort_sh target C cmd k kc q d.
Proof. reflexivity. Qed.

Lemma mvp_copy_sorts_sh_t_syn {hxf : mvp_hxf} target C cmd k kc q T :
  mvp_copy_sorts_sh_t mvp_cap_sort_okb target C cmd k kc q T = mvp_copy_sorts_sh target C cmd k kc q T.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rw IH. Qed.

(* ---- run 212: merged from NestedMvpFixT.v ---- *)
Module NestedMvpFixT.
(** * Run 125 (D124-1, L2b): the copy sort over an abstract fixed arm
    [mvp_copy_sort_sh_t cso] ([NestedMvpCapT.v]) gives a fixed field the
    source of its innermost lift ([mvp_beta_src_b]), or its own sort.  The
    emitted born block gives it [mvp_src_sw_b2] ([NestedMvpBornBeta2.v]).
    [mvp_copy_sort_sh_ft cso fxs] takes the fixed arm as an argument
    [fxs : term -> sort -> sort] (the instantiated field type and sort);
    [mvp_copy_sort_sh_t cso] is the instance [fxs := mvp_fix_sort_beta]
    (by conversion). *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICReflect MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Import MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpShare.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section FixT.
Context (cso : sort -> nested_binder -> bool) (fxs : term -> sort -> sort).

Definition mvp_copy_sort_sh_ft (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (q : nat) (d : context_decl) : sort :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
  | mk_rec _ _ => mvp_cap_sort_t cso kc k.1.2 cmd d.(decl_sort)
  | mk_pi _ s1 s2 _ _ _ =>
    if mvp_cap_sorts_okb_t cso kc k.1.2 cmd then d.(decl_sort)
    else Sort.sort_of_product (subst_instance k.1.2 s1) (mvp_cap_sort_t cso kc k.1.2 cmd (subst_instance k.1.2 s2))
  | mk_fixed => fxs (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)
  end.

End FixT.

(** The fixed arm of [mvp_copy_sort_sh_t]. *)
Definition mvp_fix_sort_beta {hxf : mvp_hxf} (target : kername) (X : term) (s : sort) : sort :=
  match mvp_beta_src_b target mvp_ssw X with Some b => b | None => s end.

Lemma mvp_copy_sort_sh_ft_beta {hxf : mvp_hxf} cso target C cmd k kc q d :
  mvp_copy_sort_sh_ft cso (mvp_fix_sort_beta target) C cmd k kc q d = mvp_copy_sort_sh_t cso target C cmd k kc q d.
Proof. reflexivity. Qed.
End NestedMvpFixT.
