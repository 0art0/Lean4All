(** Elimination and universe checks consume only Template fields and sorts
    produced by the constructor checker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst UniversesDec Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICIndexedSingleton.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateEnvUniverses TemplateDirectConstructorCheck
  TemplateConstructorReadback PCUICTelescopeType TemplateDirectBlockConstructors.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Fixpoint direct_assumption_sorts (args : Ast.Env.context) (sorts : list sort) : option (list sort) :=
  match args, sorts with
  | [], [] => Some []
  | d :: args, s :: sorts => option_map
      (fun tail => match d.(TemplateBasicAst.decl_body) with None => s :: tail | Some _ => tail end)
      (direct_assumption_sorts args sorts)
  | _, _ => None
  end.

Lemma direct_assumption_sorts_trans args :
  direct_assumption_sorts (trans_local args) (map decl_sort args) = Some (assumption_sorts args).
Proof.
  induction args as [|[na [b|] A s] args ih]; cbn; rw ?ih; reflexivity.
Qed.

Lemma direct_assumption_sorts_mapi args sorts f n :
  direct_assumption_sorts (mapi_rec (fun i d => TemplateBasicAst.map_decl (f i) d) args n) sorts =
  direct_assumption_sorts args sorts.
Proof.
  induction args as [|[na [b|] A] args ih] in n, sorts |- *;
    destruct sorts; cbn; try reflexivity; rw ih; reflexivity.
Qed.

Lemma direct_assumption_sorts_abstract kn ninds npars u args :
  direct_assumption_sorts (abstract_block_context kn ninds npars u (trans_local args))
    (map decl_sort args) = Some (assumption_sorts args).
Proof.
  unfold abstract_block_context, mapi.
  rw direct_assumption_sorts_mapi. apply direct_assumption_sorts_trans.
Qed.

Fixpoint direct_index_position k (indices : list Ast.term) : option nat :=
  match indices with
  | [] => None
  | t :: indices => if match t with Ast.tRel n => Nat.eqb k n | _ => false end then Some 0
      else option_map S (direct_index_position k indices)
  end.

Lemma direct_rel_test_trans k t :
  (match trans t with Ast.tRel n => Nat.eqb k n | _ => false end) =
  (match up_rel_index t with Some n => Nat.eqb k n | None => false end).
Proof.
  induction t; cbn; try reflexivity; try assumption.
  all: try (destruct (trans t3); reflexivity).
  all: try (destruct args; reflexivity).
  destruct prim as [? v]; destruct v; reflexivity.
Qed.

Lemma direct_index_position_trans k indices :
  direct_index_position k (map trans indices) = constructor_index_position k indices.
Proof.
  induction indices as [|t indices ih]; cbn; [reflexivity|].
  rw direct_rel_test_trans ih. reflexivity.
Qed.

Fixpoint direct_fields_recoverable k (args : Ast.Env.context) (indices : list Ast.term) : bool :=
  match args with
  | [] => true
  | d :: args =>
      (match d.(TemplateBasicAst.decl_body) with
       | Some _ => true
       | None => match d.(TemplateBasicAst.decl_name).(binder_relevance) with
         | Irrelevant => true
         | Relevant => match direct_index_position k indices with Some _ => true | None => false end
         end
       end) && direct_fields_recoverable (S k) args indices
  end.

Definition direct_indices_cover (cd : Ast.Env.constructor_body) :=
  direct_fields_recoverable 0 cd.(Ast.Env.cstr_args) cd.(Ast.Env.cstr_indices).

Lemma direct_fields_recoverable_trans k args indices :
  direct_fields_recoverable k (trans_local args) (map trans indices) =
  constructor_arguments_recoverable_from k args indices.
Proof.
  induction args as [|[na [b|] A s] args ih] in k |- *;
    cbn; rw ?ih ?direct_index_position_trans; reflexivity.
Qed.

Lemma direct_indices_cover_trans cd :
  direct_indices_cover (direct_named_constructor_erasure cd) = constructor_arguments_recoverable cd.
Proof. apply direct_fields_recoverable_trans. Qed.

Definition direct_sprop_elimination kelim (ctors : list Ast.Env.constructor_body) : bool :=
  match kelim with
  | None | Some IntoSProp => true
  | Some _ => match ctors with [] => true | [cd] => direct_indices_cover cd | _ => false end
  end.

Lemma direct_sprop_elimination_spec kelim ctors :
  direct_sprop_elimination kelim (map direct_named_constructor_erasure ctors) = true <->
  check_sprop_elimination kelim ctors.
Proof.
  destruct kelim as [[| |]|]; cbn; try tauto.
  all: destruct ctors as [|cd [|cd' ctors]]; cbn; try tauto; try (split; [discriminate|contradiction]);
    change (direct_indices_cover (direct_named_constructor_erasure cd) = true <->
      constructor_indices_cover cd);
    rw direct_indices_cover_trans; apply constructor_arguments_recoverable_spec.
Qed.

Definition direct_prepared_inductive_sorts (prepared : prepared_universes) kelim
    (ctors : list Ast.Env.constructor_body) (sorts : list (list sort)) finite s : bool :=
  (is_allowed_ind_elimination kelim s ||
    match kelim, sorts with None, [] => true | _, _ => false end) &&
  match Sort.to_family s with
  | Sort.fSProp => direct_sprop_elimination kelim ctors
  | Sort.fProp => ind_eliminations_subset kelim (elim_sort_prop_ind finite sorts)
  | Sort.fType => if prepared_constructors_smaller_dec prepared sorts s then true else false
  end.

Definition direct_inductive_sorts constraints :=
  direct_prepared_inductive_sorts (prepare_universes constraints).

Lemma direct_inductive_permission kelim (sorts : list (list sort)) s :
  (is_allowed_ind_elimination kelim s ||
    match kelim, sorts with None, [] => true | _, _ => false end) = true <->
  (is_allowed_ind_elimination kelim s = true \/ (kelim = None /\ sorts = [])).
Proof.
  rw orb_true_iff. destruct kelim, sorts; cbn; intuition congruence.
Qed.

Lemma direct_inductive_sorts_spec {cf : checker_flags} (Σ : global_env_ext)
    kelim ctors sorts finite s :
  direct_inductive_sorts Σ kelim (map direct_named_constructor_erasure ctors) sorts finite s = true <->
  ∥ check_ind_sorts Σ kelim ctors sorts finite s ∥.
Proof.
  unfold direct_inductive_sorts, direct_prepared_inductive_sorts, check_ind_sorts. rw andb_true_iff direct_inductive_permission.
  destruct (Sort.to_family s); cbn.
  - rw direct_sprop_elimination_spec. split.
    + intros [permission allowed]. apply sq. split; constructor; assumption.
    + intros [[[permission] [allowed]]]. split; assumption.
  - split.
    + intros [permission allowed]. apply sq. split; constructor; assumption.
    + intros [[[permission] [allowed]]]. split; assumption.
  - destruct (prepared_constructors_smaller_dec (prepare_universes Σ) sorts s) as [small|large]; split.
    + intros [permission _]. apply sq. split; constructor; assumption.
    + intros [[[permission] [allowed]]]. split; [assumption|reflexivity].
    + intros [_ impossible]. discriminate.
    + intros [[[permission] [allowed]]]. contradiction.
Qed.

Fixpoint direct_constructor_sortss (datas : list direct_constructor_data) : option (list (list sort)) :=
  match datas with
  | [] => Some []
  | data :: datas =>
      match direct_assumption_sorts data.(direct_constructor_checked).(Ast.Env.cstr_args)
        data.(direct_constructor_sorts), direct_constructor_sortss datas with
      | Some sorts, Some tail => Some (sorts :: tail)
      | _, _ => None
      end
  end.

Definition direct_constructor_encoding kn ninds npars u cd data :=
  trans_constructor_body kn ninds npars u cd = data.(direct_constructor_checked) /\
  map decl_sort cd.(cstr_args) = data.(direct_constructor_sorts).

Lemma direct_constructor_sortss_trans kn ninds npars u cds datas
    (erased : All2 (direct_constructor_encoding kn ninds npars u) cds datas) :
  direct_constructor_sortss datas = Some (map (fun cd => assumption_sorts cd.(cstr_args)) cds).
Proof.
  induction erased as [|cd data cds datas [encoded sorts] rest ih]; cbn [direct_constructor_sortss map];
    [reflexivity|].
  rw -encoded -sorts. change
    (match direct_assumption_sorts (abstract_block_context kn ninds npars u (trans_local cd.(cstr_args)))
      (map decl_sort cd.(cstr_args)), direct_constructor_sortss datas with
     | Some ss, Some tail => Some (ss :: tail) | _, _ => None end =
       Some (assumption_sorts cd.(cstr_args) :: map (fun cd => assumption_sorts cd.(cstr_args)) cds)).
  rw direct_assumption_sorts_abstract ih. reflexivity.
Qed.

Lemma direct_constructor_names_trans kn ninds npars u cds datas
    (erased : All2 (direct_constructor_encoding kn ninds npars u) cds datas) :
  map (fun data => direct_name_constructor kn ninds npars u data.(direct_constructor_checked)) datas =
    map direct_named_constructor_erasure cds.
Proof.
  induction erased as [|cd data cds datas [encoded sorts] rest ih]; cbn; [reflexivity|].
  rw -encoded direct_name_constructor_trans ih. reflexivity.
Qed.

Definition direct_prepared_block_sorts kn ninds npars u (prepared : prepared_universes) kelim
    datas finite s : bool :=
  match direct_constructor_sortss datas with
  | None => false
  | Some sorts => direct_prepared_inductive_sorts prepared kelim
      (map (fun data => direct_name_constructor kn ninds npars u data.(direct_constructor_checked)) datas)
      sorts finite s
  end.

Definition direct_block_sorts kn ninds npars u constraints :=
  direct_prepared_block_sorts kn ninds npars u (prepare_universes constraints).

Theorem direct_block_sorts_spec {cf : checker_flags} (Σ : global_env_ext)
    kn ninds npars u kelim cds datas finite s
    (erased : All2 (direct_constructor_encoding kn ninds npars u) cds datas) :
  direct_block_sorts kn ninds npars u Σ kelim datas finite s = true <->
  ∥ check_ind_sorts Σ kelim cds (map (fun cd => assumption_sorts cd.(cstr_args)) cds) finite s ∥.
Proof.
  unfold direct_block_sorts, direct_prepared_block_sorts.
  rw (direct_constructor_sortss_trans _ _ _ _ _ _ erased)
    (direct_constructor_names_trans _ _ _ _ _ _ erased).
  apply direct_inductive_sorts_spec.
Qed.

Lemma direct_constructor_encoding_evidence {pc : PositivityCriterion} {pst : PositivityStable} {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    kn ninds i u params indices s raw data
    (evidence : direct_constructor_evidence Σ kn ninds i u params indices s raw data) :
  direct_constructor_encoding kn ninds #|params| u (constructor_source Σ kn ninds i u params indices s raw data evidence) data.
Proof.
  split;
    [exact (constructor_source_erasure Σ kn ninds i u params indices s raw data evidence)|
     exact (constructor_source_sorts Σ kn ninds i u params indices s raw data evidence)].
Qed.
