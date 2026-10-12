(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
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
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion PCUICNormalization
  PCUICCertifiedNormalizationFuel TemplateBidirectional TemplateAnnotationSearch
  TemplateEnvUniverses TemplateEnvWalk TemplateEnvCheck PCUICTelescopeType
  PCUICPositivityCheck PCUICIndProjCheck PCUICConstructorType TemplateConstructorCertification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section IndCheck.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ Property1 Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (conversion_budget head_fuel : nat).

(** ** One body, before its constructors

    Everything an arity needs: the indices elaborated under the parameters,
    the declared sort shown well formed, and the declared relevance shown to
    be that sort's. *)
(** The indices are data; that they are well formed, and that they read back
    to the input's, are propositions.  The sort's well-formedness and its
    relevance already were. *)
Record checked_body_shape (params : context)
    (raw : Ast.Env.one_inductive_body) : Type := {
  cb_indices : context;
  cb_indices_wf : ∥ wf_local Σ (params ,,, cb_indices) ∥;
  cb_indices_read : ∥ context_adaptation template_adaptation
    raw.(Ast.Env.ind_indices) (trans_local cb_indices) ∥;
  cb_sort_wf : wf_sort Σ raw.(Ast.Env.ind_sort);
  cb_relevance : isSortRel raw.(Ast.Env.ind_sort) raw.(Ast.Env.ind_relevance);
}.
Arguments cb_indices {params raw} _.
Arguments cb_indices_wf {params raw} _.
Arguments cb_indices_read {params raw} _.
Arguments cb_sort_wf {params raw} _.
Arguments cb_relevance {params raw} _.

Definition check_body_shape (fuel : nat) (params : context)
    (hp : ∥ wf_local Σ params ∥) (raw : Ast.Env.one_inductive_body) :
  option (checked_body_shape params raw).
Proof.
  destruct (check_context_rel wfΣ hInj hNorm hComparison guards conversion_budget
    head_fuel fuel params hp raw.(Ast.Env.ind_indices))
    as [[indices hΔ]|]; [|exact None].
  pose proof (hw := map_squash fst hΔ).
  pose proof (hread := map_squash snd hΔ).
  destruct (decide_reflected (wf_sort_reflect Σ (s := raw.(Ast.Env.ind_sort))))
    as [hs|_]; [|exact None].
  destruct (Classes.eq_dec (relevance_of_sort raw.(Ast.Env.ind_sort))
    raw.(Ast.Env.ind_relevance)) as [hrel|_]; [|exact None].
  exact (Some {| cb_indices := indices; cb_indices_wf := hw;
                 cb_indices_read := hread; cb_sort_wf := hs;
                 cb_relevance := hrel |}).
Defined.

Fixpoint check_body_shapes (fuel : nat) (params : context)
    (hp : ∥ wf_local Σ params ∥) (raws : list Ast.Env.one_inductive_body) :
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
  ∥ Alli (on_ind_body (lift_typing typing) Σ kn mdecl) i
    (map arities_body (shapes_bodies params raws shapes)) ∥.
Proof.
  induction raws as [|raw rest ih]; intros shapes i; cbn.
  - exact (sq Alli_nil).
  - (* the certificates are copied before they are opened: a local definition
       of this section mentions the assumptions, so they cannot be cleared *)
    pose proof (env := wfΣ). destruct env as [w].
    pose proof (head := (All_hd shapes).(cb_indices_wf)). destruct head as [hw].
    pose proof (tail := ih (All_tl shapes) (S i)). destruct tail as [ht].
    apply sq. constructor.
    + exact (on_ind_body_arity w eparams hw
        (All_hd shapes).(cb_sort_wf) (All_hd shapes).(cb_relevance)).
    + exact ht.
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
    stage elaborates the constructors' arguments in that environment.

    The block is required to have a SINGLE body.  A mutual block needs the
    same checks with the per-body lists zipped, and keeping the one body
    explicit here is what keeps the second stage free of dependent rewriting
    along the shape of that list. *)
Record checked_arities (kn : kername)
    (raw : Ast.Env.mutual_inductive_body) : Type := {
  ar_params : context;
  ar_params_wf : ∥ on_context (lift_typing typing) Σ ar_params ∥;
  ar_params_read : ∥ context_adaptation template_adaptation
    raw.(Ast.Env.ind_params) (trans_local ar_params) ∥;
  ar_npars : context_assumptions ar_params = raw.(Ast.Env.ind_npars);
  ar_body : Ast.Env.one_inductive_body;
  ar_bodies_eq : raw.(Ast.Env.ind_bodies) = [ar_body];
  ar_shape : checked_body_shape ar_params ar_body;
  ar_wf : ∥ wf (arities_env Σ kn (arities_block raw ar_params
    [arity_body ar_params ar_shape.(cb_indices) ar_body.(Ast.Env.ind_sort)
       ar_body.(Ast.Env.ind_name) ar_body.(Ast.Env.ind_kelim)
       ar_body.(Ast.Env.ind_relevance)])) ∥;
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
  destruct (check_context wfΣ hInj hNorm hComparison guards conversion_budget head_fuel
    fuel raw.(Ast.Env.ind_params)) as [[params hΠ]|]; [|exact None].
  pose proof (hp := map_squash fst hΠ).
  pose proof (hpread := map_squash snd hΠ).
  destruct (Classes.eq_dec (context_assumptions params)
    raw.(Ast.Env.ind_npars)) as [enp|_]; [|exact None].
  (* one body *)
  destruct raw.(Ast.Env.ind_bodies) as [|rawb rest] eqn:ebodies; [exact None|].
  destruct rest as [|rawb' rest']; [|exact None].
  destruct (check_body_shape fuel params hp rawb) as [shape|]; [|exact None].
  refine (Some {| ar_params := params; ar_params_wf := hp;
                  ar_params_read := hpread; ar_npars := enp;
                  ar_body := rawb; ar_bodies_eq := ebodies;
                  ar_shape := shape; ar_wf := _ |}).
  (* the environment the declaration is checked in is this one, rebuilt from
     its own fields, at the block's universes *)
  assert (eΣ : (mk_global_env (universes Σ.1) (declarations Σ.1)
      (retroknowledge Σ.1), raw.(Ast.Env.ind_universes)) = Σ).
  { rw -eu. destruct Σ as [g u]. destruct g. reflexivity. }
  pose proof (env := wfΣ). destruct env as [w].
  pose proof (indices_wf := shape.(cb_indices_wf)). destruct indices_wf as [hiw].
  pose proof (params_wf := hp). destruct params_wf as [hp0].
  apply sq.
  split; [exact w.1|].
  constructor; [exact w.2|].
  refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
  - exact hud.
  - cbn. rw eΣ.
    refine {| onInductives := _; onParams := _; onNpars := _ |}.
    + constructor; [|constructor].
      refine (on_ind_body_arity w _ hiw
        shape.(cb_sort_wf) shape.(cb_relevance)). reflexivity.
    + exact hp0.
    + exact enp.
Defined.

End IndCheck.

Arguments cb_indices {cf Σ params raw} _.
Arguments cb_indices_wf {cf Σ params raw} _.
Arguments cb_indices_read {cf Σ params raw} _.
Arguments cb_sort_wf {cf Σ params raw} _.
Arguments cb_relevance {cf Σ params raw} _.

Arguments ar_params {cf Σ kn raw} _.
Arguments ar_params_wf {cf Σ kn raw} _.
Arguments ar_params_read {cf Σ kn raw} _.
Arguments ar_npars {cf Σ kn raw} _.
Arguments ar_body {cf Σ kn raw} _.
Arguments ar_bodies_eq {cf Σ kn raw} _.
Arguments ar_shape {cf Σ kn raw} _.
Arguments ar_wf {cf Σ kn raw} _.

(** * Naming a block's recursive occurrences

    A Template declaration's constructor data is open over the block's
    arities, as de Bruijn references: that is what [abstract_inductive_block]
    of [PCUICToTemplate] produces when it reads a declaration back.  A PCUIC
    reference to the block is instead a [tInd] node NAMING it, so elaborating
    such data starts by naming those references, which is the inverse of that
    abstraction: a reference into the arities becomes the node, and anything
    above them loses the [ninds] slots the arities occupied.

    Readback abstracts occurrences at the declaration's universe instance.
    Explicit occurrences at other instances retain their names and universes.
    [TemplateBlockReadback] proves that naming recovers translated PCUIC
    constructor fields. *)
Fixpoint name_inductive_block (kn : kername) (ninds k : nat) (u : Instance.t)
    (t : Ast.term) : Ast.term :=
  match t with
  | Ast.tRel i =>
      if Nat.ltb i k then Ast.tRel i
      else if Nat.ltb i (k + ninds)
           then Ast.tInd (mkInd kn (ninds - S (i - k))) u
           else Ast.tRel (i - ninds)
  | Ast.tVar i => Ast.tVar i
  | Ast.tEvar n args =>
      Ast.tEvar n (List.map (name_inductive_block kn ninds k u) args)
  | Ast.tSort s => Ast.tSort s
  | Ast.tCast t ck A =>
      Ast.tCast (name_inductive_block kn ninds k u t) ck
        (name_inductive_block kn ninds k u A)
  | Ast.tProd na A B =>
      Ast.tProd na (name_inductive_block kn ninds k u A)
        (name_inductive_block kn ninds (S k) u B)
  | Ast.tLambda na A b =>
      Ast.tLambda na (name_inductive_block kn ninds k u A)
        (name_inductive_block kn ninds (S k) u b)
  | Ast.tLetIn na b A t =>
      Ast.tLetIn na (name_inductive_block kn ninds k u b)
        (name_inductive_block kn ninds k u A)
        (name_inductive_block kn ninds (S k) u t)
  | Ast.tApp f args =>
      Ast.mkApps (name_inductive_block kn ninds k u f)
        (List.map (name_inductive_block kn ninds k u) args)
  | Ast.tConst c ui => Ast.tConst c ui
  | Ast.tInd ind ui => Ast.tInd ind ui
  | Ast.tConstruct ind i ui => Ast.tConstruct ind i ui
  | Ast.tCase ci p c brs =>
      Ast.tCase ci
        {| Ast.puinst := p.(Ast.puinst);
           Ast.pparams := List.map (name_inductive_block kn ninds k u) p.(Ast.pparams);
           Ast.pcontext := p.(Ast.pcontext);
           Ast.preturn := name_inductive_block kn ninds
             (List.length p.(Ast.pcontext) + k) u p.(Ast.preturn) |}
        (name_inductive_block kn ninds k u c)
        (List.map (fun b =>
          {| Ast.bcontext := b.(Ast.bcontext);
             Ast.bbody := name_inductive_block kn ninds
               (List.length b.(Ast.bcontext) + k) u b.(Ast.bbody) |}) brs)
  | Ast.tProj pr c => Ast.tProj pr (name_inductive_block kn ninds k u c)
  | Ast.tFix defs i =>
      Ast.tFix (List.map (TemplateBasicAst.map_def
        (name_inductive_block kn ninds k u)
        (name_inductive_block kn ninds (List.length defs + k) u)) defs) i
  | Ast.tCoFix defs i =>
      Ast.tCoFix (List.map (TemplateBasicAst.map_def
        (name_inductive_block kn ninds k u)
        (name_inductive_block kn ninds (List.length defs + k) u)) defs) i
  | Ast.tInt i => Ast.tInt i
  | Ast.tFloat f => Ast.tFloat f
  | Ast.tString str => Ast.tString str
  | Ast.tArray ui elems d A =>
      Ast.tArray ui (List.map (name_inductive_block kn ninds k u) elems)
        (name_inductive_block kn ninds k u d)
        (name_inductive_block kn ninds k u A)
  end.

(** The same for a context of constructor arguments, whose declarations sit
    one deeper than the one before, as [abstract_block_context] records. *)
Definition name_block_context (kn : kername) (ninds base : nat)
    (u : Instance.t) (Γ : Ast.Env.context) : Ast.Env.context :=
  mapi (fun i d => TemplateBasicAst.map_decl
    (name_inductive_block kn ninds (base + (Nat.pred #|Γ| - i)) u) d) Γ.

(** * Checking an inductive block: one constructor

    The second stage, in the environment the first one made well formed.  A
    constructor's TYPE is not elaborated freely either: [cstr_eq] fixes its
    shape, so the canonical form is BUILT from the elaborated arguments and
    indices. The declared type's structure is checked against the input
    fields, and their certificates supply typing and readback when the
    declared arity matches. Independent type inference and annotation
    validation handle the remaining candidates. This supplies
    [on_ctype], while [cstr_eq] holds by construction.

    Nothing here mentions the block, only its parameters, its universes and
    the body's sort, so a constructor can be checked before the block that
    contains it exists.  Positivity is the exception and is a pass of its
    own, since the relation reads the block's bodies. *)

Definition cstr_decl (kn : kername) (i : nat) (u : Instance.t)
    (params : context) (s : Sort.t) (raw : Ast.Env.constructor_body)
    (args : context) (indices : list term) : constructor_body :=
  {| cstr_name := raw.(Ast.Env.cstr_name);
     cstr_args := args;
     cstr_indices := indices;
     cstr_type := cstr_canonical u kn i params args indices s;
     cstr_arity := raw.(Ast.Env.cstr_arity) |}.

(** * What a checked block says about the declaration it came from

    The constant checker states its readback by sending the checked
    declaration back with [trans_constant_body] and comparing it with the
    input.  A block cannot be stated that way: its constructor data is open
    over the block's arities as de Bruijn references, so the comparison has to
    be made against the NAMED input, which is the form the elaborator was run
    on, and which the elaborator's own adaptation results relate it to.
    Names, arities, counts, universes and sorts are compared outright, since
    they are copied from the input rather than elaborated. *)
Definition constructor_readback (kn : kername) (ninds : nat) (params : context)
    (u : Instance.t) (raw : Ast.Env.constructor_body)
    (cd : constructor_body) : Type :=
  (cd.(cstr_name) = raw.(Ast.Env.cstr_name)) ×
  (cd.(cstr_arity) = raw.(Ast.Env.cstr_arity)) ×
  context_adaptation template_adaptation
    (name_block_context kn ninds #|params| u raw.(Ast.Env.cstr_args))
    (trans_local cd.(cstr_args)) ×
  All2 (fun r a => template_adaptation r (trans a))
    (List.map (name_inductive_block kn ninds
       (#|params| + #|raw.(Ast.Env.cstr_args)|) u) raw.(Ast.Env.cstr_indices))
    cd.(cstr_indices) ×
  template_adaptation
    (name_inductive_block kn ninds 0 u raw.(Ast.Env.cstr_type))
    (trans cd.(cstr_type)).

Record block_readback (kn : kername) (raw : Ast.Env.mutual_inductive_body)
    (m : mutual_inductive_body) : Type := {
  br_finite : m.(ind_finite) = raw.(Ast.Env.ind_finite);
  br_npars : m.(ind_npars) = raw.(Ast.Env.ind_npars);
  br_universes : m.(ind_universes) = raw.(Ast.Env.ind_universes);
  br_variance : m.(ind_variance) = raw.(Ast.Env.ind_variance);
  br_params : context_adaptation template_adaptation
    raw.(Ast.Env.ind_params) (trans_local m.(ind_params));
  (** One body, as the first stage requires. *)
  br_raw_body : Ast.Env.one_inductive_body;
  br_raw_bodies : raw.(Ast.Env.ind_bodies) = [br_raw_body];
  br_body : one_inductive_body;
  br_bodies : m.(ind_bodies) = [br_body];
  br_name : br_body.(ind_name) = br_raw_body.(Ast.Env.ind_name);
  br_sort : br_body.(ind_sort) = br_raw_body.(Ast.Env.ind_sort);
  br_kelim : br_body.(ind_kelim) = Some br_raw_body.(Ast.Env.ind_kelim);
  br_relevance : br_body.(ind_relevance) = br_raw_body.(Ast.Env.ind_relevance);
  br_indices : context_adaptation template_adaptation
    br_raw_body.(Ast.Env.ind_indices) (trans_local br_body.(ind_indices));
  br_ctors : All2 (constructor_readback kn #|m.(ind_bodies)| m.(ind_params)
      (abstract_ind_instance m))
    br_raw_body.(Ast.Env.ind_ctors) br_body.(ind_ctors);
  br_projs : All2 (fun rp p => p.(proj_name) = rp.(Ast.Env.proj_name))
    br_raw_body.(Ast.Env.ind_projs) br_body.(ind_projs);
}.

Arguments br_finite {kn raw m} _.
Arguments br_npars {kn raw m} _.
Arguments br_universes {kn raw m} _.
Arguments br_variance {kn raw m} _.
Arguments br_params {kn raw m} _.
Arguments br_raw_body {kn raw m} _.
Arguments br_raw_bodies {kn raw m} _.
Arguments br_body {kn raw m} _.
Arguments br_bodies {kn raw m} _.
Arguments br_name {kn raw m} _.
Arguments br_sort {kn raw m} _.
Arguments br_kelim {kn raw m} _.
Arguments br_relevance {kn raw m} _.
Arguments br_indices {kn raw m} _.
Arguments br_ctors {kn raw m} _.
Arguments br_projs {kn raw m} _.

(** The walk needs the universes out of the readback, to form the environment
    the next declaration is checked in. *)
Lemma block_readback_universes (kn : kername)
    (raw : Ast.Env.mutual_inductive_body) (m : mutual_inductive_body) :
  block_readback kn raw m -> m.(ind_universes) = raw.(Ast.Env.ind_universes).
Proof. intro h. exact h.(br_universes). Qed.

Section Constructors.
Context {cf : checker_flags} (res : elaboration_resources cf).
Context {Σ' : global_env_ext} (wfΣ' : ∥ wf Σ' ∥).

Local Definition normalize' : annotation_normalization_function (Σ := Σ') :=
  normalization_from_deep_normalization wfΣ' (res_norm res Σ' wfΣ')
    (res_inj res Σ' wfΣ') (res_comparison_injectivity res Σ' wfΣ') (res_guard res Σ').

Record checked_constructor (kn : kername) (ninds i : nat) (u : Instance.t)
    (params indices : context) (s : Sort.t) (r : relevance)
    (raw : Ast.Env.constructor_body) : Type := {
  cc_args : context;
  cc_args_wf : ∥ wf_local Σ' (params ,,, cc_args) ∥;
  cc_arity : context_assumptions cc_args = raw.(Ast.Env.cstr_arity);
  cc_indices : list term;
  cc_indices_inst :
    ∥ ctx_inst (fun Δ t T => lift_typing typing Σ' Δ (TermTyp t T))
      (params ,,, cc_args) cc_indices
      (List.rev (lift_context #|cc_args| 0 indices)) ∥;
  cc_type_rel : ∥ on_type_rel (lift_typing typing) Σ' []
    (cstr_canonical u kn i params cc_args cc_indices s) r ∥;
  cc_read : ∥ constructor_readback kn ninds params u raw
    (cstr_decl kn i u params s raw cc_args cc_indices) ∥;
}.

(** Compatibility path for inputs whose declared type has a different
    structure from the constructor fields. *)
Definition infer_constructor_type (fuel : nat) (kn : kername) (i : nat) (u : Instance.t)
    (params args indices : context) (values : list term) (s : Sort.t)
    (hargs : ∥ wf_local Σ' (params ,,, args) ∥)
    (hvalues : ∥ ctx_inst (typing Σ') (params ,,, args) values
      (List.rev (lift_context #|args| 0 indices)) ∥)
    raw : option (rebuilt_type_result (Σ := Σ') [] raw
      (cstr_canonical u kn i params args values s)).
Proof.
  destruct (infer_template wfΣ' (res_inj res Σ' wfΣ') (res_norm res Σ' wfΣ')
    (res_comparison_injectivity res Σ' wfΣ') normalize' (res_budget res) (res_head res)
    (res_guard res Σ') fuel [] (sq localenv_nil) raw)
    as [inferred|]; [|exact None].
  destruct (expose_sort wfΣ' (res_inj res Σ' wfΣ') normalize' (res_head res)
    inferred) as [original|]; [|exact None].
  exact (certify_constructor_type wfΣ' (res_inj res Σ' wfΣ') (res_norm res Σ' wfΣ')
    (res_comparison_injectivity res Σ' wfΣ') normalize' (res_budget res) (res_head res)
    (res_guard res Σ') fuel kn i u params args indices values s hargs hvalues raw original).
Defined.

Definition check_constructor (kn : kername) (ninds i : nat) (u : Instance.t)
    (params indices : context) (s : Sort.t) (r : relevance)
    (hparams : ∥ wf_local Σ' params ∥)
    (hindices : ∥ wf_local Σ' (params ,,, indices) ∥)
    (rawparams : Ast.Env.context)
    (readparams : ∥ context_adaptation template_adaptation rawparams (trans_local params) ∥)
    (raw : Ast.Env.constructor_body) :
  option (checked_constructor kn ninds i u params indices s r raw).
Proof.
  pose (fuel := res_fuel res).
  (* the arguments, under the parameters, with the block's references named *)
  destruct (check_context_rel wfΣ' (res_inj res Σ' wfΣ') (res_norm res Σ' wfΣ')
    (res_comparison_injectivity res Σ' wfΣ') (res_guard res Σ') (res_budget res) (res_head res)
    fuel params hparams
    (name_block_context kn ninds #|params| u raw.(Ast.Env.cstr_args)))
    as [[args hΔ]|]; [|exact None].
  pose proof (hargs := map_squash fst hΔ).
  pose proof (readargs := map_squash snd hΔ).
  destruct (Classes.eq_dec (context_assumptions args) raw.(Ast.Env.cstr_arity))
    as [earity|_]; [|exact None].
  (* the indices, against the block's own indices weakened by the arguments *)
  pose proof (htele := sq3 (fun w hi ha =>
    wf_tele_rev (Σ := Σ') _ _ (weakening_wf_local (wfΣ := w) hi ha))
    wfΣ' hindices hargs).
  destruct (check_ctx_inst wfΣ' (res_inj res Σ' wfΣ') (res_norm res Σ' wfΣ')
    (res_comparison_injectivity res Σ' wfΣ') (res_guard res Σ') (res_budget res) (res_head res)
    fuel (params ,,, args) hargs [] [] (sq (emptyslet Σ' (params ,,, args)))
    (List.rev (lift_context #|args| 0 indices)) htele
    (List.map (name_inductive_block kn ninds
       (#|params| + #|raw.(Ast.Env.cstr_args)|) u) raw.(Ast.Env.cstr_indices)))
    as [[cindices hargs']|]; [|exact None].
  pose proof (hinst := map_squash fst hargs').
  pose proof (readind := map_squash snd hargs').
  assert (values_typed : ∥ ctx_inst (typing Σ') (params ,,, args) cindices
    (List.rev (lift_context #|args| 0 indices)) ∥).
  { destruct hinst as [walk]. apply sq.
    rw -(subst_telescope_empty 0 (List.rev (lift_context #|args| 0 indices))).
    eapply ctx_inst_impl; [exact walk|]. intros t A ht. exact (unlift_TermTyp ht). }
  destruct (match certify_constructor_shape wfΣ' kn i u params args indices cindices s
      hargs values_typed rawparams
      (name_block_context kn ninds #|params| u raw.(Ast.Env.cstr_args))
      (List.map (name_inductive_block kn ninds
        (#|params| + #|raw.(Ast.Env.cstr_args)|) u) raw.(Ast.Env.cstr_indices))
      readparams readargs readind (name_inductive_block kn ninds 0 u raw.(Ast.Env.cstr_type)) with
    | Some certified => Some certified
    | None => infer_constructor_type fuel kn i u params args indices cindices s
        hargs values_typed (name_inductive_block kn ninds 0 u raw.(Ast.Env.cstr_type))
    end)
    as [[sT hT]|]; [|exact None].
  destruct (Classes.eq_dec (relevance_of_sort sT) r) as [erel|_]; [|exact None].
  refine (Some {| cc_args := args; cc_args_wf := hargs; cc_arity := earity;
                  cc_indices := cindices; cc_indices_inst := _;
                  cc_type_rel := _; cc_read := _ |}).
  - destruct hinst as [hinst0]. apply sq.
    rw -(subst_telescope_empty 0 (List.rev (lift_context #|args| 0 indices))).
    exact hinst0.
  - destruct hT as [[hT0 readT]]. apply sq.
    split; [exact tt|]. exists sT.
    split; [exact hT0|]. split; [exact Logic.I|exact erel].
  - (* the readback: every field was either copied from the input or
       elaborated from it *)
    destruct readargs as [readargs0]. destruct readind as [readind0].
    destruct hT as [[hT0 readT]]. apply sq.
    split; [reflexivity|]. split; [reflexivity|].
    split; [exact readargs0|]. split; [exact readind0|].
    exact readT.
Defined.

End Constructors.

Arguments cc_args {cf Σ' kn ninds i u params indices s r raw} _.
Arguments cc_args_wf {cf Σ' kn ninds i u params indices s r raw} _.
Arguments cc_arity {cf Σ' kn ninds i u params indices s r raw} _.
Arguments cc_indices {cf Σ' kn ninds i u params indices s r raw} _.
Arguments cc_indices_inst {cf Σ' kn ninds i u params indices s r raw} _.
Arguments cc_type_rel {cf Σ' kn ninds i u params indices s r raw} _.
Arguments cc_read {cf Σ' kn ninds i u params indices s r raw} _.

(** * Checking an inductive block: the assembly *)
Section Block.
Context {cf : checker_flags} (res : elaboration_resources cf).

(** ** All the constructors of one body *)
Fixpoint check_constructors {Σ' : global_env_ext} (wfΣ' : ∥ wf Σ' ∥)
    (kn : kername) (ninds i : nat) (u : Instance.t) (params indices : context)
    (s : Sort.t) (r : relevance) (hparams : ∥ wf_local Σ' params ∥)
    (hindices : ∥ wf_local Σ' (params ,,, indices) ∥)
    (rawparams : Ast.Env.context)
    (readparams : ∥ context_adaptation template_adaptation rawparams (trans_local params) ∥)
    (raws : list Ast.Env.constructor_body) :
  option (All (@checked_constructor cf Σ' kn ninds i u params indices s r) raws).
Proof.
  destruct raws as [|raw rest].
  - exact (Some All_nil).
  - destruct (check_constructor res wfΣ' kn ninds i u params indices s r hparams
      hindices rawparams readparams raw) as [cc|]; [|exact None].
    destruct (check_constructors Σ' wfΣ' kn ninds i u params indices s r hparams
      hindices rawparams readparams rest) as [ccs|]; [|exact None].
    exact (Some (All_cons cc ccs)).
Defined.

(** The constructor declarations the checks describe, and the sorts of their
    arguments, which is what [ind_cunivs] is. *)
Fixpoint cstrs_bodies {Σ' : global_env_ext}
    {kn ninds i u params indices s r} (raws : list Ast.Env.constructor_body) :
    All (@checked_constructor cf Σ' kn ninds i u params indices s r) raws ->
    list constructor_body :=
  match raws return
    All (@checked_constructor cf Σ' kn ninds i u params indices s r) raws ->
    list constructor_body with
  | [] => fun _ => []
  | raw :: rest => fun ccs =>
      cstr_decl kn i u params s raw (All_hd ccs).(cc_args) (All_hd ccs).(cc_indices)
      :: cstrs_bodies rest (All_tl ccs)
  end.

Fixpoint cstrs_univs {Σ' : global_env_ext}
    {kn ninds i u params indices s r} (raws : list Ast.Env.constructor_body) :
    All (@checked_constructor cf Σ' kn ninds i u params indices s r) raws ->
    list constructor_univs :=
  match raws return
    All (@checked_constructor cf Σ' kn ninds i u params indices s r) raws ->
    list constructor_univs with
  | [] => fun _ => []
  | raw :: rest => fun ccs =>
      assumption_sorts (All_hd ccs).(cc_args) :: cstrs_univs rest (All_tl ccs)
  end.

(** And their readbacks, which every check produced. *)
Lemma cstrs_readback {Σ' : global_env_ext} {kn ninds i u params indices s r}
    (raws : list Ast.Env.constructor_body) :
  forall ccs : All (@checked_constructor cf Σ' kn ninds i u params indices s r) raws,
  ∥ All2 (constructor_readback kn ninds params u) raws (cstrs_bodies raws ccs) ∥.
Proof.
  induction raws as [|raw rest ih]; intro ccs; cbn; [exact (sq All2_nil)|].
  exact (sq2 (fun h t => All2_cons h t) (All_hd ccs).(cc_read) (ih (All_tl ccs))).
Qed.

(** ** Positivity, a pass over the built declarations

    It is the one condition of [on_constructor] that reads the block, so it
    cannot be checked before the block exists. *)
Fixpoint check_positives (kn : kername) (mdecl : mutual_inductive_body)
    (fuel i : nat) (cds : list constructor_body) :
  option (All (fun cd => positive_cstr kn mdecl i [] cd.(cstr_type)) cds).
Proof.
  destruct cds as [|cd rest].
  - exact (Some All_nil).
  - destruct (check_constructor_positive kn mdecl fuel i cd) as [hcd|];
      [|exact None].
    destruct (check_positives kn mdecl fuel i rest) as [hrest|]; [|exact None].
    exact (Some (All_cons hcd hrest)).
Defined.

(** ** The projections a record's single constructor determines

    Their types are not elaborated either: [on_proj] fixes each one as the
    field's type with the earlier fields replaced by projections, so they are
    BUILT, and [on_projections_field_dec] confirms them.  A projection the
    constructor has no field for gets a placeholder, which that decision then
    rejects. *)
Definition field_decls (params args : context) : context :=
  smash_context [] (args ++ params).

Definition proj_sorts (params args : context) (n : nat) : list sort :=
  map (fun k => match nth_error (field_decls params args)
                       (context_assumptions args - S k) with
                | Some d => d.(decl_sort)
                | None => Sort.type0
                end) (seq 0 n).

Definition proj_body_of (kn : kername) (i : nat) (u : Instance.t)
    (params args : context) (npars : nat) (sorts : list sort) (k : nat)
    (rp : Ast.Env.projection_body) : projection_body :=
  match nth_error (field_decls params args)
          (context_assumptions args - S k) with
  | Some d =>
      {| proj_name := rp.(Ast.Env.proj_name);
         proj_relevance := d.(decl_name).(binder_relevance);
         proj_type := subst (projs (mkInd kn i) npars u
             (to_extended_list_k (smash_context [] params) 1) sorts k) 0
             (lift 1 k d.(decl_type));
         proj_sort := d.(decl_sort) |}
  | None =>
      {| proj_name := rp.(Ast.Env.proj_name); proj_relevance := Relevant;
         proj_type := tSort Sort.type0; proj_sort := Sort.type0 |}
  end.

Definition proj_bodies (kn : kername) (i : nat) (u : Instance.t)
    (params args : context) (npars : nat)
    (raws : list Ast.Env.projection_body) : list projection_body :=
  mapi (proj_body_of kn i u params args npars
          (proj_sorts params args #|raws|)) raws.

(** A projection's name is the input's, whichever branch built it. *)
Lemma proj_bodies_names_rec (kn : kername) (i : nat) (u : Instance.t)
    (params args : context) (npars : nat) (sorts : list sort)
    (raws : list Ast.Env.projection_body) (k : nat) :
  All2 (fun rp p => p.(proj_name) = rp.(Ast.Env.proj_name)) raws
    (mapi_rec (proj_body_of kn i u params args npars sorts) raws k).
Proof.
  induction raws as [|rp rest ih] in k |- *; cbn; [constructor|].
  constructor; [|exact (ih (S k))].
  unfold proj_body_of.
  destruct (nth_error (field_decls params args)
    (context_assumptions args - S k)); reflexivity.
Qed.

Lemma proj_bodies_names (kn : kername) (i : nat) (u : Instance.t)
    (params args : context) (npars : nat)
    (raws : list Ast.Env.projection_body) :
  All2 (fun rp p => p.(proj_name) = rp.(Ast.Env.proj_name)) raws
    (proj_bodies kn i u params args npars raws).
Proof. exact (proj_bodies_names_rec _ _ _ _ _ _ _ raws 0). Qed.

(** A block with projections must have exactly one constructor, which is what
    [on_projections] asks for too. *)
Definition proj_bodies_of (kn : kername) (u : Instance.t) (params : context)
    (npars : nat) (cdecls : list constructor_body)
    (raws : list Ast.Env.projection_body) :
  option (∑ pdecls, All2 (fun rp p => p.(proj_name) = rp.(Ast.Env.proj_name))
    raws pdecls).
Proof.
  destruct raws as [|rp rps]; [exact (Some (existT _ [] All2_nil))|].
  destruct cdecls as [|cd [|cd' cds]]; [exact None| |exact None].
  exact (Some (existT _ (proj_bodies kn 0 u params cd.(cstr_args) npars
    (rp :: rps)) (proj_bodies_names _ _ _ _ _ _ _))).
Defined.

End Block.

(** * The block, assembled *)
Section Assembly.
Context {cf : checker_flags} (res : elaboration_resources cf).
Context {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥).

(** Adding a declaration extends an environment, which is what carries the
    parameters and the indices into the environment the constructors are
    checked in. *)
Lemma extends_add_global_decl (g : global_env) (d : kername * global_decl) :
  extends g (add_global_decl g d).
Proof.
  split; [apply incl_cs_refl| |apply Retroknowledge.extends_refl].
  intro c. unfold lookup_envs. cbn.
  destruct (c == d.1); [exists [d.2]|exists []]; reflexivity.
Qed.

(** The full body: stage one's arity data, with the constructors and the
    projections the checks produced.  Its [arities_body] is stage one's, which
    is what makes the environment the constructors were checked in the one the
    kernel's fields speak about. *)
Definition full_body (params : context) (raw : Ast.Env.one_inductive_body)
    (indices : context) (cdecls : list constructor_body)
    (pdecls : list projection_body) : one_inductive_body :=
  {| ind_name := raw.(Ast.Env.ind_name);
     ind_indices := indices;
     ind_sort := raw.(Ast.Env.ind_sort);
     ind_type := ind_arity params indices raw.(Ast.Env.ind_sort);
     ind_type_sort := ind_arity_sort params indices raw.(Ast.Env.ind_sort);
     ind_kelim := Some raw.(Ast.Env.ind_kelim);
     ind_ctors := cdecls;
     ind_projs := pdecls;
     ind_relevance := raw.(Ast.Env.ind_relevance) |}.

Lemma arities_body_full params raw indices cdecls pdecls :
  arities_body (full_body params raw indices cdecls pdecls)
  = arities_body (arity_body params indices raw.(Ast.Env.ind_sort)
      raw.(Ast.Env.ind_name) raw.(Ast.Env.ind_kelim) raw.(Ast.Env.ind_relevance)).
Proof. reflexivity. Qed.

(** ** Every checked constructor is a well-formed one

    What the block contributes is its parameters, its universes, the
    environment its arities make, and positivity; everything else the
    constructor's own check already established. *)
Lemma on_constructors_of_checked {Σ' kn ninds i u params indices s r}
    (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
    (eparams : mdecl.(ind_params) = params)
    (eu : abstract_ind_instance mdecl = u)
    (eΣ' : arities_env Σ kn mdecl = Σ')
    (eindices : idecl.(ind_indices) = indices)
    (esort : idecl.(ind_sort) = s)
    (erel : idecl.(ind_relevance) = r)
    (raws : list Ast.Env.constructor_body) :
  forall ccs : All (@checked_constructor cf Σ' kn ninds i u params indices s r) raws,
  All (fun cd => positive_cstr kn mdecl i [] cd.(cstr_type))
    (cstrs_bodies raws ccs) ->
  ∥ on_constructors (lift_typing typing) Σ kn mdecl i idecl idecl.(ind_indices)
    (cstrs_bodies raws ccs) (cstrs_univs raws ccs) ∥.
Proof.
  subst params u Σ' indices s r.
  induction raws as [|raw rest ih]; intros ccs hpos; [exact (sq All2_nil)|].
  cbn in hpos |- *.
  pose proof (tail := ih (All_tl ccs) (All_tl hpos)). destruct tail as [tail0].
  pose proof (ctype := (All_hd ccs).(cc_type_rel)). destruct ctype as [ctype0].
  pose proof (cargs := (All_hd ccs).(cc_args_wf)). destruct cargs as [cargs0].
  pose proof (cind := (All_hd ccs).(cc_indices_inst)). destruct cind as [cind0].
  apply sq. constructor; [|exact tail0].
  refine {| cstr_args_length := _; cstr_eq := _; on_ctype := _;
            on_cargs := _; on_cindices := _; on_ctype_positive := _;
            on_lets_in_type := Logic.I |}.
  - exact (All_hd ccs).(cc_arity).
  - reflexivity.
  - exact ctype0.
  - exact (sorts_local_ctx_of_wf_local _ cargs0).
  - exact cind0.
  - exact (All_hd hpos).
Qed.

(** ** The second stage

    Everything the first stage produced, taken apart, so that the block the
    constructors are checked against and the block the result declares are
    built from the same pieces. *)
Definition check_block_second (kn : kername)
    (raw : Ast.Env.mutual_inductive_body) (params : context)
    (hpar : ∥ on_context (lift_typing typing) Σ params ∥)
    (hpread : ∥ context_adaptation template_adaptation
      raw.(Ast.Env.ind_params) (trans_local params) ∥)
    (hnpars : context_assumptions params = raw.(Ast.Env.ind_npars))
    (rawb : Ast.Env.one_inductive_body)
    (erawb : raw.(Ast.Env.ind_bodies) = [rawb])
    (indices : context)
    (hindices : ∥ wf_local Σ (params ,,, indices) ∥)
    (hiread : ∥ context_adaptation template_adaptation
      rawb.(Ast.Env.ind_indices) (trans_local indices) ∥)
    (hsort : wf_sort Σ rawb.(Ast.Env.ind_sort))
    (hrel : isSortRel rawb.(Ast.Env.ind_sort) rawb.(Ast.Env.ind_relevance))
    (wfΣ' : ∥ wf (arities_env Σ kn (arities_block raw params
      [arity_body params indices rawb.(Ast.Env.ind_sort)
         rawb.(Ast.Env.ind_name) rawb.(Ast.Env.ind_kelim)
         rawb.(Ast.Env.ind_relevance)])) ∥) :
  option (∑ m : mutual_inductive_body,
    ∥ on_inductive (lift_typing typing) Σ kn m * block_readback kn raw m ∥).
Proof.
  pose (mar := arities_block raw params
    [arity_body params indices rawb.(Ast.Env.ind_sort)
       rawb.(Ast.Env.ind_name) rawb.(Ast.Env.ind_kelim)
       rawb.(Ast.Env.ind_relevance)]).
  pose (u := abstract_ind_instance mar).
  (* the parameters and the indices, in the extended environment *)
  pose proof (hpar' := sq2 (fun h w => weakening_env_wf_local Σ params h _ w
    (extends_add_global_decl _ _)) hpar wfΣ').
  pose proof (hidx' := sq2 (fun h w =>
    weakening_env_wf_local Σ (params ,,, indices) h _ w
      (extends_add_global_decl _ _)) hindices wfΣ').
  (* the constructors *)
  destruct (check_constructors res wfΣ' kn 1 0 u params indices
    rawb.(Ast.Env.ind_sort) rawb.(Ast.Env.ind_relevance) hpar' hidx'
    raw.(Ast.Env.ind_params) hpread rawb.(Ast.Env.ind_ctors)) as [ccs|]; [|exact None].
  (* the projections *)
  destruct (proj_bodies_of kn u params raw.(Ast.Env.ind_npars)
    (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs) rawb.(Ast.Env.ind_projs))
    as [[pdecls pread]|]; [|exact None].
  pose (full := full_body params rawb indices
    (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs) pdecls).
  pose (mfull := arities_block raw params [full]).
  (* positivity, in the block the declaration will be *)
  destruct (check_positives kn mfull (res_fuel res) 0
    (cstrs_bodies rawb.(Ast.Env.ind_ctors) ccs)) as [hpos|]; [|exact None].
  destruct (check_ind_sorts_dec Σ (Some rawb.(Ast.Env.ind_kelim))
    (cstrs_univs rawb.(Ast.Env.ind_ctors) ccs) raw.(Ast.Env.ind_finite)
    rawb.(Ast.Env.ind_sort)) as [hsorts|_]; [|exact None].
  destruct (on_projections_field_dec mfull kn 0 full indices)
    as [hprojs|_]; [|exact None].
  refine (Some (existT _ mfull _)).
  pose proof (env := wfΣ). destruct env as [w].
  pose proof (params_wf := hpar). destruct params_wf as [hpar0].
  pose proof (params_read := hpread). destruct params_read as [hpread0].
  pose proof (indices_wf := hindices). destruct indices_wf as [hindices0].
  pose proof (indices_read := hiread). destruct indices_read as [hiread0].
  pose proof (cstrs := on_constructors_of_checked mfull full eq_refl eq_refl
    eq_refl eq_refl eq_refl eq_refl rawb.(Ast.Env.ind_ctors) ccs hpos).
  destruct cstrs as [cstrs0].
  pose proof (reads := cstrs_readback rawb.(Ast.Env.ind_ctors) ccs).
  destruct reads as [reads0].
  apply sq. split.
  - refine {| onInductives := _; onParams := _; onNpars := _ |}.
    + constructor; [|constructor].
      refine {| ind_arity_eq := _; ind_type_sort_eq := _; onArity := _;
                ind_cunivs := cstrs_univs rawb.(Ast.Env.ind_ctors) ccs;
                onConstructors := _; onProjections := _;
                ind_sorts := _; ind_relevance_compat := _ |}.
      * reflexivity.
      * reflexivity.
      * exact (arity_on_type_rel w hindices0 hsort).
      * exact cstrs0.
      * exact hprojs.
      * exact hsorts.
      * exact hrel.
    + exact hpar0.
    + exact hnpars.
  - refine {| br_finite := _; br_npars := _;
              br_universes := _; br_variance := _;
              br_params := _; br_raw_body := rawb;
              br_raw_bodies := erawb; br_body := full; br_bodies := _;
              br_name := _; br_sort := _; br_kelim := _;
              br_relevance := _; br_indices := _;
              br_ctors := _; br_projs := _ |}.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + exact hpread0.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + exact hiread0.
    + exact reads0.
    + exact pread.
Defined.

(** ** Both stages *)
Definition check_inductive_at (kn : kername)
    (raw : Ast.Env.mutual_inductive_body) :
  option (∑ m : mutual_inductive_body,
    ∥ on_inductive (lift_typing typing) Σ kn m * block_readback kn raw m ∥).
Proof.
  destruct (check_arities wfΣ (res_inj res Σ wfΣ) (res_norm res Σ wfΣ)
    (res_comparison_injectivity res Σ wfΣ) (res_guard res Σ) (res_budget res) (res_head res)
    (res_fuel res) kn raw) as [ar|]; [|exact None].
  exact (check_block_second kn raw ar.(ar_params) ar.(ar_params_wf)
    ar.(ar_params_read) ar.(ar_npars) ar.(ar_body) ar.(ar_bodies_eq)
    ar.(ar_shape).(cb_indices) ar.(ar_shape).(cb_indices_wf)
    ar.(ar_shape).(cb_indices_read) ar.(ar_shape).(cb_sort_wf)
    ar.(ar_shape).(cb_relevance) ar.(ar_wf)).
Defined.

End Assembly.

(** * The inductive declaration checker the walk takes *)
Definition template_inductive_checker {cf : checker_flags}
    (res : elaboration_resources cf) : inductive_checker block_readback :=
  fun Σ wfΣ kn raw => check_inductive_at res wfΣ kn raw.

(** * The Template environment checker, with nothing left to supply

    Everything the walk asks for is now given: constants by elaboration,
    inductive blocks by the two stages above, name clashes and the universe
    conditions by their own decisions.  What remains open is the elaborator's
    own assumptions, which [elaboration_resources] collects, and the shape
    restrictions the two stages impose: one body per block, and constructor
    and arity types that elaborate to the canonical forms the kernel's
    equations fix. *)
Definition check_template_environment_bounded {cf : checker_flags}
    (res : elaboration_resources cf) (raw : Ast.Env.global_env) :
    option (checked_global_env template_adaptation block_readback raw) :=
  check_template_env res block_readback_universes
    (template_inductive_checker res) raw.

Theorem check_template_environment_bounded_sound {cf : checker_flags}
    (res : elaboration_resources cf) (raw : Ast.Env.global_env)
    (result : checked_global_env template_adaptation block_readback raw) :
  check_template_environment_bounded res raw = Some result -> ∥ wf result.π1 ∥.
Proof.
  exact (check_template_env_sound res block_readback_universes
    (template_inductive_checker res) raw result).
Qed.
