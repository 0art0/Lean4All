(* Distributed under the terms of the MIT license. *)
(** * Checking an inductive block: the arities

    A constructor's arguments are elaborated in the environment EXTENDED with
    the block's arities, which is what [arities_env] builds and what
    [on_constructor] asks for: a recursive occurrence is a [tInd] node naming
    the block, and that node has to be looked up.  So a block is checked in
    two stages, and this file is the first: the parameters, and for each body
    its indices, its sort and the two conditions its arity needs.  The result
    is a block with no constructors and no projections, well formed, which
    makes the extended environment well formed in turn.

    The arity itself is not elaborated: [ind_arity_eq] and [ind_type_sort_eq]
    pin it down as [it_mkProd_or_LetIn] of the parameters and the indices, so
    it is BUILT by [arity_body] and typed by [arity_on_type_rel]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion PCUICNormalization
  PCUICCertifiedNormalizationFuel TemplateBidirectional TemplateAnnotationSearch
  TemplateEnvUniverses TemplateEnvWalk TemplateEnvCheck PCUICTelescopeType.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section IndCheck.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (conversion_budget head_fuel : nat).

(** ** One body, before its constructors

    Everything an arity needs: the indices elaborated under the parameters,
    the declared sort shown well formed, and the declared relevance shown to
    be that sort's. *)
Record checked_body_shape (params : context)
    (raw : Ast.Env.one_inductive_body) : Type := {
  cb_indices : context;
  cb_indices_wf : wf_local Σ (params ,,, cb_indices);
  cb_indices_read : context_adaptation template_adaptation
    raw.(Ast.Env.ind_indices) (trans_local cb_indices);
  cb_sort_wf : wf_sort Σ raw.(Ast.Env.ind_sort);
  cb_relevance : isSortRel raw.(Ast.Env.ind_sort) raw.(Ast.Env.ind_relevance);
}.
Arguments cb_indices {params raw} _.
Arguments cb_indices_wf {params raw} _.
Arguments cb_indices_read {params raw} _.
Arguments cb_sort_wf {params raw} _.
Arguments cb_relevance {params raw} _.

Definition check_body_shape (fuel : nat) (params : context)
    (hp : wf_local Σ params) (raw : Ast.Env.one_inductive_body) :
  option (checked_body_shape params raw).
Proof.
  destruct (check_context_rel wfΣ hInj hNorm hApp guards conversion_budget
    head_fuel fuel params hp raw.(Ast.Env.ind_indices))
    as [[indices [hw hread]]|]; [|exact None].
  destruct (decide_reflected (wf_sort_reflect Σ (s := raw.(Ast.Env.ind_sort))))
    as [hs|_]; [|exact None].
  destruct (Classes.eq_dec (relevance_of_sort raw.(Ast.Env.ind_sort))
    raw.(Ast.Env.ind_relevance)) as [hrel|_]; [|exact None].
  exact (Some {| cb_indices := indices; cb_indices_wf := hw;
                 cb_indices_read := hread; cb_sort_wf := hs;
                 cb_relevance := hrel |}).
Defined.

Fixpoint check_body_shapes (fuel : nat) (params : context)
    (hp : wf_local Σ params) (raws : list Ast.Env.one_inductive_body) :
  option (All (checked_body_shape params) raws).
Proof.
  destruct raws as [|raw rest].
  - exact (Some All_nil).
  - destruct (check_body_shape fuel params hp raw) as [shape|]; [|exact None].
    destruct (check_body_shapes fuel params hp rest) as [shapes|]; [|exact None].
    exact (Some (All_cons shape shapes)).
Defined.

(** ** The bodies the shapes describe

    The arity is built, not elaborated, which is what makes [ind_arity_eq]
    and [ind_type_sort_eq] hold by [eq_refl]. *)
Definition All_uncons {A} {P : A -> Type} {x l} (h : All P (x :: l)) :
  P x × All P l.
Proof. depelim h. split; assumption. Defined.

Definition All_hd {A} {P : A -> Type} {x l} (h : All P (x :: l)) : P x :=
  (All_uncons h).1.
Definition All_tl {A} {P : A -> Type} {x l} (h : All P (x :: l)) : All P l :=
  (All_uncons h).2.

Fixpoint shapes_bodies (params : context) (raws : list Ast.Env.one_inductive_body) :
    All (checked_body_shape params) raws -> list one_inductive_body :=
  match raws return All (checked_body_shape params) raws ->
    list one_inductive_body with
  | [] => fun _ => []
  | raw :: rest => fun shapes =>
      arity_body params (All_hd shapes).(cb_indices) raw.(Ast.Env.ind_sort)
        raw.(Ast.Env.ind_name) raw.(Ast.Env.ind_kelim) raw.(Ast.Env.ind_relevance)
      :: shapes_bodies params rest (All_tl shapes)
  end.

(** Every one of them is a well-formed arities body, whatever block they end
    up in, as long as that block's parameters are the ones they were checked
    against. *)
Lemma shapes_on_ind_bodies {kn mdecl params} (eparams : mdecl.(ind_params) = params)
    (raws : list Ast.Env.one_inductive_body) :
  forall (shapes : All (checked_body_shape params) raws) (i : nat),
  Alli (on_ind_body (lift_typing typing) Σ kn mdecl) i
    (map arities_body (shapes_bodies params raws shapes)).
Proof.
  induction raws as [|raw rest ih]; intros shapes i; cbn; [constructor|].
  constructor.
  - exact (on_ind_body_arity wfΣ eparams (All_hd shapes).(cb_indices_wf)
      (All_hd shapes).(cb_sort_wf) (All_hd shapes).(cb_relevance)).
  - exact (ih (All_tl shapes) (S i)).
Qed.

(** ** The block of arities, and the environment it makes well formed *)
Definition arities_block (raw : Ast.Env.mutual_inductive_body)
    (params : context) (bodies : list one_inductive_body) :
    mutual_inductive_body :=
  {| ind_finite := raw.(Ast.Env.ind_finite);
     ind_npars := raw.(Ast.Env.ind_npars);
     ind_params := params;
     ind_bodies := bodies;
     ind_universes := raw.(Ast.Env.ind_universes);
     ind_variance := raw.(Ast.Env.ind_variance) |}.

(** What the first stage produces.  [ar_wf] is the point of it: the second
    stage elaborates the constructors' arguments in that environment. *)
Record checked_arities (kn : kername)
    (raw : Ast.Env.mutual_inductive_body) : Type := {
  ar_params : context;
  ar_params_wf : on_context (lift_typing typing) Σ ar_params;
  ar_params_read : context_adaptation template_adaptation
    raw.(Ast.Env.ind_params) (trans_local ar_params);
  ar_npars : context_assumptions ar_params = raw.(Ast.Env.ind_npars);
  ar_shapes : All (checked_body_shape ar_params) raw.(Ast.Env.ind_bodies);
  ar_wf : wf (arities_env Σ kn (arities_block raw ar_params
    (shapes_bodies ar_params raw.(Ast.Env.ind_bodies) ar_shapes)));
}.

Definition check_arities (fuel : nat) (kn : kername)
    (raw : Ast.Env.mutual_inductive_body) : option (checked_arities kn raw).
Proof.
  (* the environment has to be at the block's own universes, which is how the
     walk forms it, and the block's name has to be fresh *)
  destruct (Classes.eq_dec Σ.2 raw.(Ast.Env.ind_universes)) as [eu|_];
    [|exact None].
  destruct (fresh_global_dec kn Σ.1.(declarations)) as [fresh|_]; [|exact None].
  destruct (on_udecl_dec Σ.1.(universes) raw.(Ast.Env.ind_universes))
    as [hud|_]; [|exact None].
  destruct (check_context wfΣ hInj hNorm hApp guards conversion_budget head_fuel
    fuel raw.(Ast.Env.ind_params)) as [[params [hp hpread]]|]; [|exact None].
  destruct (Classes.eq_dec (context_assumptions params)
    raw.(Ast.Env.ind_npars)) as [enp|_]; [|exact None].
  destruct (check_body_shapes fuel params hp raw.(Ast.Env.ind_bodies))
    as [shapes|]; [|exact None].
  refine (Some {| ar_params := params; ar_params_wf := hp;
                  ar_params_read := hpread; ar_npars := enp;
                  ar_shapes := shapes; ar_wf := _ |}).
  (* the environment the declaration is checked in is this one, rebuilt from
     its own fields, at the block's universes *)
  assert (eΣ : (mk_global_env (universes Σ.1) (declarations Σ.1)
      (retroknowledge Σ.1), raw.(Ast.Env.ind_universes)) = Σ).
  { rw -eu. destruct Σ as [g u]. destruct g. reflexivity. }
  split; [exact wfΣ.1|].
  constructor; [exact wfΣ.2|].
  refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
  - exact hud.
  - cbn. rw eΣ.
    refine {| onInductives := _; onParams := _; onNpars := _ |}.
    + refine (shapes_on_ind_bodies (kn := kn) (params := params) _
        raw.(Ast.Env.ind_bodies) shapes 0). reflexivity.
    + exact hp.
    + exact enp.
Defined.

End IndCheck.
