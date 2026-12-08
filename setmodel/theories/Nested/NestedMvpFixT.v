(** * Run 125 (D124-1, L2b): the copy sort over an abstract fixed arm
    [mvp_copy_sort_sh_t cso] ([NestedMvpCapT.v]) gives a fixed field the
    source of its innermost lift ([mvp_beta_src_b]), or its own sort.  The
    emitted born block gives it [mvp_src_sw_b2] ([NestedMvpBornBeta2.v]).
    [mvp_copy_sort_sh_ft cso fxs] takes the fixed arm as an argument
    [fxs : term -> sort -> sort] (the instantiated field type and sort);
    [mvp_copy_sort_sh_t cso] is the instance [fxs := mvp_fix_sort_beta]
    (by conversion). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpNorm NestedMvpCompile NestedMvpShare NestedMvpCapT.
From Stdlib Require Import ssreflect ssrbool.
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
