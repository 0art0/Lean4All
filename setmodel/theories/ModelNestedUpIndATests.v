(* Distributed under the terms of the MIT license. *)
(** Run 48: tests of the lift push through a telescope with an arity entry
    ([NestedMvpNorm.nc_upinda], [NestedMvpUpIndA.mvp_nupinda]), read only at
    the normaliser switch on.  The container is the constraint-free
    polymorphic
    [psig@{u v} (A : Type@{u}) (P : A -> Type@{v}) : Type@{max(u,v)}]
    (the telescope of [sigT]; no constructor is needed, the step reads the
    declaration's telescope, variance and sort only), declared with the
    variance [[Irrelevant; Irrelevant]].  The redex is
    [tUp Set Type1 (psig@{Set,Set} nat (fun _ : nat => nat))]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMvpCompileTests NestedMvpUpInd NestedMvpUpIndA NestedMvpNorm.
Import PCUICEnvironment.
Local Open Scope bs_scope.

Definition r48_lu : Universe.t := Universe.make (LevelExpr.make (Level.lvar 0)).
Definition r48_lv : Universe.t := Universe.make (LevelExpr.make (Level.lvar 1)).
Definition r48_an : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition r48_ar (A : term) (su sv : sort) : term := tProd r48_an su (Sort.super sv) A (tSort sv).
Definition r48_psig_name : kername := (MPfile [], "psig").
Definition r48_psig_body (indices : context) : one_inductive_body :=
  {| ind_name := "psig"; ind_indices := indices; ind_sort := sType (Universe.sup r48_lu r48_lv);
     ind_type := tSort (sType (Universe.sup r48_lu r48_lv)); ind_type_sort := Sort.super (sType (Universe.sup r48_lu r48_lv));
     ind_kelim := Some IntoAny; ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}.
(** [params] is in context order: the family first. *)
Definition r48_psig_params (dom : term) : context :=
  [vass r48_an (Sort.sort_of_product (sType r48_lu) (Sort.super (sType r48_lv))) (r48_ar dom (sType r48_lu) (sType r48_lv));
   vass r48_an (Sort.super (sType r48_lu)) (tSort (sType r48_lu))].
Definition r48_psig_decl (fin : recursivity_kind) (v : option (list Variance.t)) (cs : UnivConstraintSet.t) (dom : term) :=
  {| ind_finite := fin; ind_npars := 2; ind_npars_rec := 2; ind_params := r48_psig_params dom;
     ind_bodies := [r48_psig_body []]; ind_universes := Polymorphic_ctx ([nAnon; nAnon], cs); ind_variance := v |}.
Definition r48_irr2 := Some [Variance.Irrelevant; Variance.Irrelevant].
Definition r48_env := [(r48_psig_name, InductiveDecl (r48_psig_decl Finite r48_irr2 UnivConstraintSet.empty (tRel 0)))].
Definition r48_nrE (fl : mvp_nfl) (env : global_declarations) c t := mvp_nred (nfl := fl) (lookup_global env) c t.
Definition r48_nr (fl : mvp_nfl) c t := r48_nrE fl r48_env c t.

Definition r48_s0 : sort := sType nmc_uset.
Definition r48_ut1 : Universe.t := Universe.make LevelExpr.type1.
Definition r48_s1 : sort := sType r48_ut1.
Definition r48_fam : term := tLambda r48_an r48_s0 (Sort.super r48_s0) nmc_nat (tSort r48_s0) nmc_nat.
Definition r48_psig (u v : Universe.t) (A P : term) : term := tInd (mkInd r48_psig_name 0) [u; v] [A; P].
Definition r48_src_sort : sort := subst_instance_sort [nmc_uset; nmc_uset] (sType (Universe.sup r48_lu r48_lv)).
Definition r48_tgt_sort : sort := subst_instance_sort [nmc_uset; r48_ut1] (sType (Universe.sup r48_lu r48_lv)).
Definition r48_redex : term := tUp r48_src_sort r48_s1 (r48_psig nmc_uset nmc_uset nmc_nat r48_fam).
(** The family argument after the push: the arity lift of [fun _ => nat]. *)
Definition r48_fam_up : term := tUpA (r48_ar nmc_nat r48_s0 r48_s0) r48_s1 r48_fam.
Definition r48_pushed : term := r48_psig nmc_uset r48_ut1 nmc_nat r48_fam_up.

(** Accepted at the switch on only: without [keep] the lift is consumed,
    with [keep] an identity lift from the moved node's own sort stays (the
    node the compiler's run 41 rewrite needs). *)
Example r48_upinda_accepted :
  (option_map (fun t => t == r48_pushed) (r48_nr mvp_nfl_on (nc_upinda false [false; true]) r48_redex),
   option_map (fun t => t == tUp r48_tgt_sort r48_s1 r48_pushed) (r48_nr mvp_nfl_on (nc_upinda true [false; true]) r48_redex),
   r48_nr mvp_nfl_off (nc_upinda false [false; true]) r48_redex,
   r48_nr mvp_nfl_off (nc_upinda true [false; true]) r48_redex,
   (* the run 24 step refuses the arity entry *)
   r48_nr mvp_nfl_on (nc_upind [false; true]) r48_redex,
   mvp_nc_r23 (nc_upinda true [false; true]))
  = (Some true, Some true, None, None, None, false).
Proof. vm_compute. reflexivity. Qed.

(** With η ([nc_eta], run 44), the arity-lift β rule ([nc_upab]) and β, the
    family argument becomes a lambda over a lifted body:
    [fun x : nat => tUp Set Type1 nat], with the codomain annotation at the
    lifted sort. *)
Definition r48_eta_chain : mvp_nc := nc_seq nc_eta (nc_lam (nc_seq nc_upab (nc_up nc_beta))).
Definition r48_fam_lam : term := tLambda r48_an r48_s0 (Sort.super r48_s1) nmc_nat (tSort r48_s1) (tUp r48_s0 r48_s1 nmc_nat).
Example r48_upinda_eta :
  option_map (fun t => t == tUp r48_tgt_sort r48_s1 (r48_psig nmc_uset r48_ut1 nmc_nat r48_fam_lam))
    (r48_nr mvp_nfl_on (nc_seq (nc_upinda true [false; true]) (nc_up (nc_ind 1 r48_eta_chain))) r48_redex)
  = Some true.
Proof. vm_compute. reflexivity. Qed.

(** Refused neighbours, all at the switch on: no variance; an [Invariant]
    moved position; a coinductive declaration; constraints that survive the
    instance; a mask that moves the domain universe too (the family's domain is
    then a lifted type, and the entry is no longer an arity lift); a mask
    that moves nothing (the target sort does not cover [Type1]); a mask of
    the wrong length; a source sort that is not the container's sort at the
    instance; a family whose declared domain is not the earlier sort
    argument (the telescope [P : nat -> Type@{v}], not movable). *)
Example r48_upinda_refused :
  (r48_nrE mvp_nfl_on [(r48_psig_name, InductiveDecl (r48_psig_decl Finite None UnivConstraintSet.empty (tRel 0)))]
     (nc_upinda true [false; true]) r48_redex,
   r48_nrE mvp_nfl_on [(r48_psig_name, InductiveDecl (r48_psig_decl Finite (Some [Variance.Irrelevant; Variance.Invariant]) UnivConstraintSet.empty (tRel 0)))]
     (nc_upinda true [false; true]) r48_redex,
   r48_nrE mvp_nfl_on [(r48_psig_name, InductiveDecl (r48_psig_decl CoFinite r48_irr2 UnivConstraintSet.empty (tRel 0)))]
     (nc_upinda true [false; true]) r48_redex,
   r48_nrE mvp_nfl_on [(r48_psig_name, InductiveDecl (r48_psig_decl Finite r48_irr2
       (UnivConstraintSet.singleton (r48_lu, UnivConstraintType.ConstraintType.Le, r48_lu)) (tRel 0)))]
     (nc_upinda true [false; true]) r48_redex,
   r48_nr mvp_nfl_on (nc_upinda true [true; true]) r48_redex,
   r48_nr mvp_nfl_on (nc_upinda true [false; false]) r48_redex,
   r48_nr mvp_nfl_on (nc_upinda true [true]) r48_redex,
   r48_nr mvp_nfl_on (nc_upinda true [false; true]) (tUp r48_s1 r48_s1 (r48_psig nmc_uset nmc_uset nmc_nat r48_fam)),
   r48_nrE mvp_nfl_on [(r48_psig_name, InductiveDecl (r48_psig_decl Finite r48_irr2 UnivConstraintSet.empty nmc_nat))]
     (nc_upinda true [false; true]) r48_redex)
  = (None, None, None, None, None, None, None, None, None).
Proof. vm_compute. reflexivity. Qed.
