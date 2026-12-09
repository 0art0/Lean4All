(** * Run 125 (L2d, route B): a born field typed in the exact copy context

    The born-field hypothesis of the parametric constructor chain
    ([copy_born_ok_f], NestedMvpCtorTyping.v) receives a context relation [R]
    preserved by every pushed field ([copy_ctx_step]).  Instantiated with
    "the copy context is the exact prefix of the emitted fields"
    ([mvp_copy_ctxf]), a born field is discharged by a decidable check: the
    inferred type of its target in that context ([mvp_infer_cv], read through
    any lookup [lk] that agrees with the target environment) is the sort the
    chain asks for, the target has well-formed universes, and the relevance
    is the source one ([mvp_born_tyck]).

    No born-specific reasoning (walk, index instance, capture) is needed. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICGuardSpecification PCUICReflect PCUICWfUniverses.
From MetaRocq.SetModel Require Import GuardInst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpInfer NestedMvpConv NestedMvpCtorTyping NestedMvpCapT.
Import MetaRocq.SetModel.Nested.NestedMvpCapT.NestedMvpFixT.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section BornFieldCk.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} {hxf : mvp_hxf} {orc : mvp_orc}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body) (cps : list nested_body_view).
Context (k : mvp_key) (cmd : mutual_inductive_body) (kc : list nested_binder).
Context (cso : sort -> nested_binder -> bool) (base : nat) (vc : nested_field_view -> nested_field_view).
Context (fxt : term -> term) (fxs : term -> sort -> sort).

Let mt := nested_declaration_block target md.(ind_universes) (mvp_params md)
  (mvp_originals Σ0.(declarations) kn target md) cps.
Let Σt := arities_env (Σ0, md.(ind_universes)) target mt.
Local Abbreviation uabs := (abstract_ind_instance mt).
Local Abbreviation o := #|mvp_originals Σ0.(declarations) kn target md|.
Let C := k.1.1.
Let ui := k.1.2.
Let Γc : context := nested_binders_context kc.

(** The sort and the target of the emitted field at position [i]. *)
Definition mvp_copy_fsort (i : nat) (d : context_decl) : sort :=
  mvp_copy_sort_sh_ft cso fxs C cmd k kc i (mvp_set_sort d.(decl_sort)@[ui] d).

Definition mvp_copy_ftgt (fb : nat -> term -> option nested_field_view) (i : nat) (d : context_decl) : term :=
  nested_field_target target uabs o (mvp_copy_field_gbft target md cso fxt kc base vc fb C cmd k i d.(decl_type)).

(** The exact copy context of a source prefix. *)
Definition mvp_copy_ctxf (fb : nat -> term -> option nested_field_view) (Ξ1 : context) : context :=
  List.rev (mapi (fun i d => vass d.(decl_name) (mvp_copy_fsort i d) (mvp_copy_ftgt fb i d)) Ξ1).

Lemma mvp_copy_ctxf_snoc fb Ξ1 d :
  mvp_copy_ctxf fb (Ξ1 ++ [d]) = vass d.(decl_name) (mvp_copy_fsort #|Ξ1| d) (mvp_copy_ftgt fb #|Ξ1| d) :: mvp_copy_ctxf fb Ξ1.
Proof.
  rw /mvp_copy_ctxf mapi_app List.rev_app_distr /=. now rw Nat.add_0_r.
Qed.

Lemma mvp_copy_ctxf_step fb :
  copy_ctx_step Σ0 kn target md cps k cmd kc (cso := cso) base vc (fxt := fxt) (fxs := fxs) fb
    (fun Ξ1 Ξc => Ξc = mvp_copy_ctxf fb Ξ1).
Proof.
  intros Ξ1 d Ξc ->. rw mvp_copy_ctxf_snoc. reflexivity.
Qed.

Lemma mvp_copy_ctxf_nil fb : mvp_copy_ctxf fb [] = [].
Proof. reflexivity. Qed.

(** The decidable check for a born field at position [#|Ξ1|]. *)
Context (lk : kername -> option global_decl) (cv : context -> Sort.t -> term -> term -> bool).

Definition mvp_born_tyck (fb : nat -> term -> option nested_field_view) (Ξ1 : context) (d : context_decl)
  (v : nested_field_view) : bool :=
  let σ := mvp_copy_fsort #|Ξ1| d in
  let t := nested_field_target target uabs o v in
  (mvp_infer_cv lk mvp_poly_inst cv (md.(ind_params) ,,, (mvp_copy_ctxf fb Ξ1 ++ Γc)) t == Some (tSort σ)) &&
  wf_universes Σt t &&
  (relevance_of_sort σ == relevance_of_sort d.(decl_sort)).

Context {hup : mvp_up_sound (global_constraints Σ0)}.

Lemma copy_born_ok_tyck (wfΣt : wf Σt.1) (hlk : forall kn', lk kn' = lookup_env Σt.1 kn')
  (hcv : mvp_cv_sound Σt cv) (A : context) (fb : nat -> term -> option nested_field_view) (P : nat -> Prop) :
  (forall Ξ1 d Ξ2 v, A = Ξ1 ++ d :: Ξ2 -> fb #|Ξ1| d.(decl_type) = Some v -> mvp_born_tyck fb Ξ1 d v) ->
  copy_born_ok_f Σ0 kn target md cps k cmd kc (cso := cso) (fxt := fxt) (fxs := fxs) A fb P
    (fun Ξ1 Ξc => Ξc = mvp_copy_ctxf fb Ξ1).
Proof.
  intros hck Ξ1 d Ξ2 v Ξc eA hfb _ hw _ ->.
  move: (hck Ξ1 d Ξ2 v eA hfb). rw /mvp_born_tyck.
  move=> /andP [/andP [hi hu] hr].
  split.
  - exact (mvp_infer_cv_sound lk mvp_poly_inst Σt wfΣt hlk (mvp_poly_inst_sound Σt) (hup := hup) cv hcv
      _ _ _ (eqb_eq _ _ hi) hw hu).
  - exact (eqb_eq _ _ hr).
Qed.

End BornFieldCk.
