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
  PCUICCumulativitySpec PCUICWfUniverses PCUICLiftSubst PCUICSubslet
  PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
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

(** * Checking an inductive block: one constructor

    The second stage, in the environment the first one made well formed.  A
    constructor's TYPE is not elaborated freely either: [cstr_eq] fixes its
    shape, so the canonical form is BUILT from the elaborated arguments and
    indices, and the input's own type is elaborated and compared with it.
    That comparison is what gives both [cstr_eq], by construction, and
    [on_ctype], by carrying the elaborated type's own sorting along it.

    Nothing here mentions the block, only its parameters, its universes and
    the body's sort, so a constructor can be checked before the block that
    contains it exists.  Positivity is the exception and is a pass of its
    own, since the relation reads the block's bodies. *)
Definition cstr_canonical (u : Instance.t) (kn : kername) (i : nat)
    (params args : context) (indices : list term) (s : Sort.t) : term :=
  it_mkProd_or_LetIn params (it_sort_of_prod args s)
    (it_mkProd_or_LetIn args s
      (tInd (mkInd kn i) u (to_extended_list_k params #|args| ++ indices))).

Section Constructors.
Context {cf : checker_flags} (res : elaboration_resources cf).
Context {Σ' : global_env_ext} (wfΣ' : wf Σ').

Local Definition normalize' : normalization_function (Σ := Σ') :=
  normalization_from_deep_normalization wfΣ' (res_norm res Σ' wfΣ')
    (res_inj res Σ' wfΣ') (res_app res Σ' wfΣ') (res_guard res Σ').

Record checked_constructor (kn : kername) (i : nat) (u : Instance.t)
    (params indices : context) (s : Sort.t) (r : relevance)
    (raw : Ast.Env.constructor_body) : Type := {
  cc_args : context;
  cc_args_wf : wf_local Σ' (params ,,, cc_args);
  cc_args_read : context_adaptation template_adaptation
    raw.(Ast.Env.cstr_args) (trans_local cc_args);
  cc_arity : context_assumptions cc_args = raw.(Ast.Env.cstr_arity);
  cc_indices : list term;
  cc_indices_inst :
    ctx_inst (fun Δ t T => lift_typing typing Σ' Δ (TermTyp t T))
      (params ,,, cc_args) cc_indices
      (List.rev (lift_context #|cc_args| 0 indices));
  cc_indices_read : All2 (fun rr a => template_adaptation rr (trans a))
    raw.(Ast.Env.cstr_indices) cc_indices;
  cc_type_rel : on_type_rel (lift_typing typing) Σ' []
    (cstr_canonical u kn i params cc_args cc_indices s) r;
  cc_type_read : template_adaptation raw.(Ast.Env.cstr_type)
    (trans (cstr_canonical u kn i params cc_args cc_indices s));
}.

Definition check_constructor (kn : kername) (i : nat) (u : Instance.t)
    (params indices : context) (s : Sort.t) (r : relevance)
    (hparams : wf_local Σ' params) (hindices : wf_local Σ' (params ,,, indices))
    (raw : Ast.Env.constructor_body) :
  option (checked_constructor kn i u params indices s r raw).
Proof.
  pose (fuel := res_fuel res).
  (* the arguments, under the parameters *)
  destruct (check_context_rel wfΣ' (res_inj res Σ' wfΣ') (res_norm res Σ' wfΣ')
    (res_app res Σ' wfΣ') (res_guard res Σ') (res_budget res) (res_head res)
    fuel params hparams raw.(Ast.Env.cstr_args)) as [[args [hargs hargsread]]|];
    [|exact None].
  destruct (Classes.eq_dec (context_assumptions args) raw.(Ast.Env.cstr_arity))
    as [earity|_]; [|exact None].
  (* the indices, against the block's own indices weakened by the arguments *)
  assert (htele : wf_tele (Σ := Σ') (params ,,, args)
      (List.rev (lift_context #|args| 0 indices))).
  { apply wf_tele_rev. exact (weakening_wf_local hindices hargs). }
  destruct (check_ctx_inst wfΣ' (res_inj res Σ' wfΣ') (res_norm res Σ' wfΣ')
    (res_app res Σ' wfΣ') (res_guard res Σ') (res_budget res) (res_head res)
    fuel (params ,,, args) hargs [] [] (emptyslet Σ' (params ,,, args))
    (List.rev (lift_context #|args| 0 indices)) htele raw.(Ast.Env.cstr_indices))
    as [[cindices [hinst hinstread]]|]; [|exact None].
  (* the input's own type, elaborated and compared with the canonical one *)
  destruct (infer_template wfΣ' (res_inj res Σ' wfΣ') (res_norm res Σ' wfΣ')
    (res_app res Σ' wfΣ') normalize' (res_budget res) (res_head res)
    (res_guard res Σ') fuel [] localenv_nil raw.(Ast.Env.cstr_type))
    as [inferred|]; [|exact None].
  destruct (expose_sort wfΣ' (res_inj res Σ' wfΣ') normalize' (res_head res)
    inferred) as [[T [sT [hT readT]]]|]; [|exact None].
  destruct (Classes.eq_dec T (cstr_canonical u kn i params args cindices s))
    as [ecanon|_]; [|exact None].
  destruct (Classes.eq_dec (relevance_of_sort sT) r) as [erel|_]; [|exact None].
  refine (Some {| cc_args := args; cc_args_wf := hargs;
                  cc_args_read := hargsread; cc_arity := earity;
                  cc_indices := cindices; cc_indices_inst := _;
                  cc_indices_read := hinstread;
                  cc_type_rel := _; cc_type_read := _ |}).
  - (* the walk ran over the telescope with the empty substitution *)
    rw -(subst_telescope_empty 0 (List.rev (lift_context #|args| 0 indices))).
    exact hinst.
  - split; [exact tt|]. exists sT.
    split; [rw -ecanon; exact hT|]. split; [exact Logic.I|exact erel].
  - rw -ecanon. exact readT.
Defined.

End Constructors.
