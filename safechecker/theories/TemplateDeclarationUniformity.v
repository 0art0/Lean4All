(* Distributed under the terms of the MIT license. *)

(** * UniformPrefixSelection *)

(** Finite, descending selection of a declaration's recursive parameter count.
    The numeric bound is the declared parameter count, not evaluation fuel.
    An undefined source check remains undefined; it is never treated as false.
    This module does not assume source checking terminates. *)
From MetaRocq.Utils Require Import utils.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Common Require BasicAst Universes config.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplateOccurrence PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateUniformityPrimitives TemplateNestedPositivityChecker TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateStagedEnvironment TemplateStagedConversion TemplateIndCheck TemplateConstructorReadback TemplateDirectPositivity PartialFixpoint PartialFixpointGraph TemplateNestedPositivityTypedChecker TemplateConversionEnvironmentModel PCUICNestedPositivitySpec TemplateNestedPositivityReflection TemplateBlockReadback TemplateConversionFoundations.
From Partial Require PFix.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICUniformParameters PCUICTelescopeWf PCUICGuardSpecification.
Set Default Goal Selector "!".

Lemma uniform_bind_observation {A B} (a : partial A) (f : A -> partial B) result :
  p_bind a f ↦ result -> exists first, a ↦ first /\ f first ↦ result.
Proof.
  destruct a as [domain value]. cbn. intros [completed observed].
  exists (value (ex_proj1 completed)). split.
  - split; [exact (ex_proj1 completed) |].
    intro other. exact (unique_value (guarded domain value) other (ex_proj1 completed)).
  - apply (proj2 (hasdef_equiv _ _ (ex_proj2 completed))). exact (observed completed).
Qed.

Lemma uniform_return_observation {A} (a result : A) :
  p_ret a ↦ result -> a = result.
Proof. intros [completed observed]. exact (observed completed). Qed.

Section Selection.
  Context (check : nat -> partial bool).

  Fixpoint uniform_prefix_select upper : partial (option nat) :=
    p_bind (check upper) (fun accepted =>
      if accepted then p_ret (Some upper)
      else match upper with
      | 0 => p_ret None
      | S previous => uniform_prefix_select previous
      end).

  Definition uniform_prefix_observations upper result :=
    match result with
    | Some n => n <= upper /\ check n ↦ true /\
        forall m, n < m <= upper -> check m ↦ false
    | None => forall m, m <= upper -> check m ↦ false
    end.

  Theorem uniform_prefix_select_observations upper result :
    uniform_prefix_select upper ↦ result -> uniform_prefix_observations upper result.
  Proof.
    revert result. induction upper as [|upper ih]; intros result execution;
      cbn [uniform_prefix_select] in execution;
      destruct (uniform_bind_observation _ _ _ execution) as [accepted [checked rest]];
      destruct accepted.
    - apply uniform_return_observation in rest. subst result. split; [lia |].
      split; [exact checked | intros m impossible; lia].
    - apply uniform_return_observation in rest. subst result.
      intros m bounded. assert (m = 0) by lia. now subst m.
    - apply uniform_return_observation in rest. subst result. split; [lia |].
      split; [exact checked | intros m impossible; lia].
    - specialize (ih _ rest). destruct result as [n|]; cbn [uniform_prefix_observations] in *.
      + destruct ih as [bounded [found maximal]]. split; [lia |].
        split; [exact found |]. intros m range.
        destruct (Nat.eq_dec m (S upper)) as [eq|neq].
        * now subst m.
        * apply maximal; lia.
      + intros m bounded. destruct (Nat.eq_dec m (S upper)) as [eq|neq].
        * now subst m.
        * apply ih; lia.
  Qed.

  (** Both truth values are certified. A false result must refute the source
      certificate, rather than mean merely that a preferred traversal failed. *)
  Theorem uniform_prefix_select_maximal (certificate : nat -> Type) upper n
      (accepts : forall m, m <= upper -> check m ↦ true -> ∥ certificate m ∥)
      (rejects : forall m, m <= upper -> check m ↦ false -> certificate m -> False) :
    uniform_prefix_select upper ↦ Some n ->
    n <= upper /\ ∥ certificate n ∥ /\
      forall m, m <= upper -> certificate m -> m <= n.
  Proof.
    intro execution. destruct (uniform_prefix_select_observations _ _ execution)
      as [bounded [found maximal]]. split; [exact bounded |].
    split; [now apply accepts |]. intros m mb cert.
    destruct (Nat.le_gt_cases m n); [assumption |].
    exfalso. eapply (rejects m); [exact mb | apply maximal; lia | exact cert].
  Qed.

  Theorem uniform_prefix_select_rejection (certificate : nat -> Type) upper
      (rejects : forall m, m <= upper -> check m ↦ false -> certificate m -> False) :
    uniform_prefix_select upper ↦ None ->
    forall m, m <= upper -> certificate m -> False.
  Proof.
    intros execution m bounded cert.
    pose proof (uniform_prefix_select_observations _ _ execution) as rejected.
    eapply (rejects m); [exact bounded | now apply rejected | exact cert].
  Qed.
End Selection.

(** Restricting an existing increasing search to a certified upper bound
    preserves successful executions, including with partial source checks.
    This does not assert that using the upper bound alone is equivalent. *)
Section BoundedOpeningSearch.
  Context (check : nat -> partial bool).

  Fixpoint uniform_prefix_any (candidates : list nat) : partial bool :=
    match candidates with
    | [] => p_ret false
    | n :: rest => p_bind (check n) (fun accepted =>
        if accepted then p_ret true else uniform_prefix_any rest)
    end.

  Lemma uniform_prefix_any_no_success candidates
      (rejected : forall n, In n candidates -> check n ↦ true -> False) :
    uniform_prefix_any candidates ↦ true -> False.
  Proof.
    induction candidates as [|n rest ih]; intro execution.
    - apply uniform_return_observation in execution. discriminate.
    - cbn [uniform_prefix_any] in execution.
      destruct (uniform_bind_observation _ _ _ execution) as [accepted [checked remaining]].
      destruct accepted.
      + eapply (rejected n); [now left | exact checked].
      + apply ih; [intros m member; apply rejected; now right | exact remaining].
  Qed.

  Theorem uniform_prefix_any_append candidates later :
    uniform_prefix_any candidates ↦ true -> uniform_prefix_any (candidates ++ later) ↦ true.
  Proof.
    induction candidates as [|n rest ih]; intro execution.
    - apply uniform_return_observation in execution. discriminate.
    - cbn [uniform_prefix_any] in execution.
      destruct (uniform_bind_observation _ _ _ execution) as [accepted [checked remaining]].
      cbn [app uniform_prefix_any]. eapply hasdef_bind; [exact checked |].
      destruct accepted; [apply hasdef_ret | now apply ih].
  Qed.

  Theorem uniform_prefix_any_cap candidates later
      (above_maximum : forall n, In n later -> check n ↦ true -> False) :
    uniform_prefix_any (candidates ++ later) ↦ true <-> uniform_prefix_any candidates ↦ true.
  Proof.
    split; [|apply uniform_prefix_any_append].
    induction candidates as [|n rest ih]; intro execution.
    - cbn [app] in execution. exfalso.
      eapply uniform_prefix_any_no_success; [exact above_maximum | exact execution].
    - cbn [app uniform_prefix_any] in execution.
      destruct (uniform_bind_observation _ _ _ execution) as [accepted [checked remaining]].
      cbn [uniform_prefix_any]. eapply hasdef_bind; [exact checked |].
      destruct accepted; [apply hasdef_ret | now apply ih].
  Qed.

  Corollary uniform_prefix_any_cap_sequence start kept extra
      (maximum : forall n, check n ↦ true -> n < start + kept) :
    uniform_prefix_any (seq start (kept + extra)) ↦ true <->
    uniform_prefix_any (seq start kept) ↦ true.
  Proof.
    rw seq_app. apply uniform_prefix_any_cap. intros n member checked.
    apply in_seq in member. specialize (maximum n checked). lia.
  Qed.
End BoundedOpeningSearch.

(** * TemplateDeclarationUniformity *)

(** Check original constructor sources at the declaration's recorded prefix.
    The traversal admits every member of the mutual block, keeps original
    binder domains, compares parameters by typed conversion, and treats SProp
    proofs as opaque leaves. It never specializes actual container parameters. *)
Import utils.
Import BasicAst Universes.
Import Ast AstUtils TemplateBasicAst.
Import PCUICToTemplateOccurrence.
Import TemplateUniformityPrimitives TemplateNestedPositivityChecker TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateStagedEnvironment TemplateStagedConversion TemplateIndCheck TemplateConstructorReadback TemplateDirectPositivity PartialFixpoint PartialFixpointGraph.
Import Util Partial PFix.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** A source-only certificate can keep any owner-free term. Unlike opening,
    there is no instantiated positivity payload that requires its traversal. *)
Definition declaration_uniform_nonproof declarations
 (run:forall q,partial(template_split_response q))owner marker u members nrec Γ parameters t:
 orec nested_typed_abstraction_request nested_typed_abstraction_response(option Ast.term):=
 if template_no_ind_occ owner.(inductive_mind) t then o_ret(Some t)else
 match t with
 | Ast.tProd na A B=>
   nested_typed_abstraction_call Γ parameters A(fun a=>
   match a with None=>o_ret None|Some a=>
   nested_typed_abstraction_call(mkdecl na None A::Γ)(map(Ast.lift 1 0)parameters)B
     (fun b=>o_ret(option_map(Ast.tProd na a)b))end)
 | Ast.tLambda na A b=>
   nested_typed_abstraction_call Γ parameters A(fun a=>
   match a with None=>o_ret None|Some a=>
   nested_typed_abstraction_call(mkdecl na None A::Γ)(map(Ast.lift 1 0)parameters)b
     (fun b=>o_ret(option_map(Ast.tLambda na a)b))end)
 | _=>let '(head,args):=AstUtils.decompose_app t in
   match head with
   | Ast.tInd ind v=>
     if eqb ind.(inductive_mind)owner.(inductive_mind)then
       if Nat.ltb ind.(inductive_ind) members && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
         orec_bind(o_lift(nested_typed_uniform_with run Γ(firstn nrec args)parameters))(fun uniform=>
           o_ret(match uniform with
           | Some true=>Some(Ast.mkApps(Ast.tInd marker u)(skipn nrec args))
           | _=>None end))
       else o_ret None
     else orec_bind(nested_typed_abstraction_args Γ parameters args)
       (fun args=>o_ret(option_map(Ast.mkApps(Ast.tInd ind v))args))
   | _=>match direct_positivity_reduct declarations t with
     | Some reduct=>nested_typed_abstraction_call Γ parameters reduct o_ret
     | None=>o_ret(if template_no_ind_occ owner.(inductive_mind)t then Some t else None)
     end
   end
 end.
Definition declaration_uniform_body declarations
 (run:forall q,partial(template_split_response q))owner marker u members nrec
 (request:nested_typed_abstraction_request):
 orec nested_typed_abstraction_request nested_typed_abstraction_response
   (nested_typed_abstraction_response request):=
 let '(Γ,(parameters,t)):=request in
 orec_bind(o_lift(nested_source_sort_with run Γ t))(fun sorted=>
 match sorted with
 | Some sSProp=>o_ret(Some t)
 | Some _=>declaration_uniform_nonproof declarations run owner marker u members nrec Γ parameters t
 | None=>o_ret None
 end).
Definition declaration_uniform_abstraction declarations run owner marker u members nrec Γ parameters t:=
 computational_pfix(declaration_uniform_body declarations run owner marker u members nrec)(Γ,(parameters,t)).


(** The source helper used for nested opening is singleton-specific. Declaration
    checking must name references using the size of the entire mutual block. *)
Definition declaration_uniform_source kn md i (cd : Ast.Env.constructor_body) :=
 let u := nested_template_instance md in
 let params := md.(Ast.Env.ind_params) in
 let members := #|md.(Ast.Env.ind_bodies)| in
 let fields := name_block_context kn members #|params| u cd.(Ast.Env.cstr_args) in
 let indices := map (name_inductive_block kn members (#|params| + #|fields|) u)
   cd.(Ast.Env.cstr_indices) in
 template_expand_lets params (template_products fields
   (Ast.mkApps (Ast.tInd (mkInd kn i) u) (template_variables params #|fields| ++ indices))).

Definition declaration_uniform_constructor declarations environment kn md i cd : partial bool :=
 if Nat.leb md.(Ast.Env.ind_npars_rec) md.(Ast.Env.ind_npars) then
 let nrec := md.(Ast.Env.ind_npars_rec) in
 let staged := stage_arities declarations kn (completed_mutual_signature md) in
 let source_declarations := staged_completed_view staged in
 let universes := template_environment_universes
   (UnivConstraintSet.union (constraints_of_udecl md.(Ast.Env.ind_universes))
     environment.(nested_global_constraints)) environment.(nested_retroknowledge)
     (staged_quot_names_of staged) in
 let run := staged_split_run staged universes in
 let parameters := firstn nrec (map Ast.tRel (List.rev (seq 0 md.(Ast.Env.ind_npars)))) in
 p_bind (declaration_uniform_abstraction source_declarations run (mkInd kn i) (mkInd kn i)
   (nested_template_instance md) #|md.(Ast.Env.ind_bodies)| nrec
   (nested_typed_parameter_context md.(Ast.Env.ind_params)) parameters
   (declaration_uniform_source kn md i cd))
   (fun result => p_ret (match result with Some _ => true | None => false end))
 else p_ret false.

Fixpoint declaration_uniform_constructors declarations environment kn md i constructors : partial bool :=
 match constructors with
 | [] => p_ret (Nat.leb md.(Ast.Env.ind_npars_rec) md.(Ast.Env.ind_npars))
 | cd :: rest => p_bind (declaration_uniform_constructor declarations environment kn md i cd)
   (fun accepted => if accepted then
     declaration_uniform_constructors declarations environment kn md i rest
     else p_ret false)
 end.

(** * TemplateDeclarationUniformitySpec *)

(** Declaration-wide abstraction grammar. Classification and uniformity are
    interfaces to typed readers/comparison, not proof-body reduction. A proof
    is retained opaquely, including occurrences in its body; all structural and reduction
    rules require a non-SProp classification. The interpretation used here is
    executable; its uniformity interface has the kernel-contract correctness
    theorem [nested_kernel_uniform_total]. *)
Import utils.
Import BasicAst Universes.
Import PCUICToTemplateOccurrence.
Import TemplateNestedPositivityTypedChecker TemplateNestedPositivityChecker TemplateConversion TemplateConversionTwoContexts TemplateDirectPositivity PartialFixpoint PartialFixpointGraph.
Import Util Partial PFix.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Inductive declaration_uniform_raw declarations run owner marker u members nrec :
 Ast.Env.context->list Ast.term->Ast.term->Ast.term->Type:=
| dura_proof Γ parameters t:
 nested_source_sort_with run Γ t ↦ Some sSProp ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters t t
| dura_closed Γ parameters t s:
 nested_source_sort_with run Γ t ↦ Some s ->
 template_no_ind_occ owner.(inductive_mind)t ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters t t
| dura_recursive Γ parameters t ind args s:
 nested_source_sort_with run Γ t ↦ Some s -> s<>sSProp ->
 AstUtils.decompose_app t=(Ast.tInd ind u,args) ->
 ind.(inductive_mind)=owner.(inductive_mind) -> ind.(inductive_ind)<members ->
 nested_typed_uniform_with run Γ(firstn nrec args)parameters ↦ Some true ->
 forallb(template_no_ind_occ owner.(inductive_mind))args ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters t
   (Ast.mkApps(Ast.tInd marker u)(skipn nrec args))
| dura_inductive Γ parameters t ind v args output s:
 nested_source_sort_with run Γ t ↦ Some s -> s<>sSProp ->
 AstUtils.decompose_app t=(Ast.tInd ind v,args) ->
 ind.(inductive_mind)<>owner.(inductive_mind) ->
 All2(declaration_uniform_raw declarations run owner marker u members nrec Γ parameters)args output ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters t
   (Ast.mkApps(Ast.tInd ind v)output)
| dura_product Γ parameters na A B A' B' s:
 nested_source_sort_with run Γ(Ast.tProd na A B) ↦ Some s -> s<>sSProp ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters A A' ->
 declaration_uniform_raw declarations run owner marker u members nrec
   (TemplateBasicAst.mkdecl na None A::Γ)(map(Ast.lift 1 0)parameters)B B' ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters
   (Ast.tProd na A B)(Ast.tProd na A' B')
| dura_lambda Γ parameters na A B A' B' s:
 nested_source_sort_with run Γ(Ast.tLambda na A B) ↦ Some s -> s<>sSProp ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters A A' ->
 declaration_uniform_raw declarations run owner marker u members nrec
   (TemplateBasicAst.mkdecl na None A::Γ)(map(Ast.lift 1 0)parameters)B B' ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters
   (Ast.tLambda na A B)(Ast.tLambda na A' B')
| dura_reduction Γ parameters t next output s:
 nested_source_sort_with run Γ t ↦ Some s -> s<>sSProp ->
 direct_positivity_reduct declarations t=Some next ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters next output ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters t output.

Section Soundness.
Context(declarations:Ast.Env.global_declarations)
 (run:forall q,partial(template_split_response q))(owner marker:inductive)(u:Instance.t)(members nrec:nat).
Let worker:=declaration_uniform_body declarations run owner marker u members nrec.
Let relation:=declaration_uniform_raw declarations run owner marker u members nrec.
Definition declaration_uniform_post(q:nested_typed_abstraction_request)
 (result:nested_typed_abstraction_response q):=
 forall output,result=Some output -> ∥relation q.1 q.2.1 q.2.2 output∥.
Lemma declaration_uniform_args_sound Γ parameters args a
 (k:option(list Ast.term)->orec nested_typed_abstraction_request nested_typed_abstraction_response
   (nested_typed_abstraction_response a)):
 orec_ind_step a(fun _=>True)declaration_uniform_post(k None) ->
 (forall output,All2(relation Γ parameters)args output ->
   orec_ind_step a(fun _=>True)declaration_uniform_post(k(Some output))) ->
 orec_ind_step a(fun _=>True)declaration_uniform_post
   (orec_bind(nested_typed_abstraction_args Γ parameters args)k).
Proof.
 revert k. induction args as[|arg args ih];intros k failed accepted;
 cbn[nested_typed_abstraction_args nested_typed_abstraction_call orec_bind orec_ind_step].
 - apply accepted. constructor.
 - split;[exact I|]. intros[left|]checked;[|exact failed].
   destruct(checked left eq_refl)as[head].
   apply nested_ind_bind_assoc. apply ih;[exact failed|].
   intros tail rest. apply accepted. constructor;assumption.
Qed.
Lemma declaration_uniform_nonproof_sound Γ parameters t s
 (sorted:nested_source_sort_with run Γ t ↦ Some s)(nonproof:s<>sSProp):
 orec_ind_step(Γ,(parameters,t))(fun _=>True)declaration_uniform_post
   (declaration_uniform_nonproof declarations run owner marker u members nrec Γ parameters t).
Proof.
 unfold declaration_uniform_nonproof.
 destruct(template_no_ind_occ owner.(inductive_mind)t)eqn:closed_free.
 - cbn[orec_ind_step declaration_uniform_post]. intros output same. injection same as <-.
   apply sq. eapply dura_closed; eassumption.
 - assert(reduce:orec_ind_step(Γ,(parameters,t))(fun _=>True)declaration_uniform_post
     (match direct_positivity_reduct declarations t with
      |Some next=>nested_typed_abstraction_call Γ parameters next o_ret
      |None=>o_ret(if template_no_ind_occ owner.(inductive_mind)t then Some t else None)end)).
   { destruct(direct_positivity_reduct declarations t)as[next|]eqn:step;
     cbn[nested_typed_abstraction_call orec_ind_step declaration_uniform_post].
     - split;[exact I|]. intros value checked output same.
       destruct(checked output same)as[rest]. apply sq. eapply dura_reduction;eassumption.
     - destruct(template_no_ind_occ owner.(inductive_mind)t)eqn:absent;
       intros output same;[|discriminate]. injection same as <-.
       apply sq. eapply dura_closed;eassumption. }
   assert(fallback:orec_ind_step(Γ,(parameters,t))(fun _=>True)declaration_uniform_post
     (let '(head,args):=AstUtils.decompose_app t in
      match head with
      |Ast.tInd ind v=>
       if eqb ind.(inductive_mind)owner.(inductive_mind)then
        if Nat.ltb ind.(inductive_ind) members && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
         orec_bind(o_lift(nested_typed_uniform_with run Γ(firstn nrec args)parameters))(fun uniform=>
          o_ret(match uniform with Some true=>Some(Ast.mkApps(Ast.tInd marker u)(skipn nrec args))|_=>None end))
        else o_ret None
       else orec_bind(nested_typed_abstraction_args Γ parameters args)
         (fun args=>o_ret(option_map(Ast.mkApps(Ast.tInd ind v))args))
      |_=>match direct_positivity_reduct declarations t with
       |Some next=>nested_typed_abstraction_call Γ parameters next o_ret
       |None=>o_ret(if template_no_ind_occ owner.(inductive_mind)t then Some t else None)end end)).
   { destruct(AstUtils.decompose_app t)as[head args]eqn:shape. destruct head;try exact reduce.
     destruct(eqb ind.(inductive_mind)owner.(inductive_mind))eqn:same_block.
     - destruct(Nat.ltb ind.(inductive_ind) members && eqb u0 u && forallb(template_no_ind_occ owner.(inductive_mind))args)eqn:checks.
       + apply andb_and in checks as[names free]. apply andb_and in names as[name universe].
         apply Nat.ltb_lt in name. apply eqb_eq in universe. subst u0.
         apply eqb_eq in same_block.
         cbn[orec_bind o_lift orec_ind_step]. intro domain.
         destruct(value(nested_typed_uniform_with run Γ(firstn nrec args)parameters)domain)as[[|]|]eqn:accepted;
         cbn[declaration_uniform_post];intros output same;try discriminate.
         injection same as <-. apply sq. eapply dura_recursive;try eassumption.
         apply(proj2(hasdef_equiv _ _ domain)). exact accepted.
       + cbn[orec_ind_step declaration_uniform_post]. intros output impossible. discriminate.
     - apply declaration_uniform_args_sound.
       + cbn[orec_ind_step declaration_uniform_post]. intros output impossible. discriminate.
       + intros output mapped. cbn[orec_ind_step declaration_uniform_post].
         intros result same. injection same as <-. apply sq. eapply dura_inductive;try eassumption.
         intro equality. rw equality eqb_refl in same_block. discriminate. }
   rw closed_free in fallback.
   destruct t;try exact fallback;
     cbn[nested_typed_abstraction_call orec_ind_step declaration_uniform_post].
   all:split;[exact I|];intros[left|]left_ok;[|intros output impossible;discriminate].
   all:destruct(left_ok left eq_refl)as[left_proof];split;[exact I|].
   all:intros[right|]right_ok output same;[|discriminate].
   all:injection same as <-;destruct(right_ok right eq_refl)as[right_proof];apply sq.
   + eapply dura_product;eassumption.
   + eapply dura_lambda;eassumption.
Qed.
Lemma declaration_uniform_worker_sound:
 funind worker(fun _=>True)declaration_uniform_post.
Proof.
 intros[Γ[parameters t]] _. unfold worker,declaration_uniform_body.
 cbn[orec_bind o_lift orec_ind_step]. intro domain.
 destruct(value(nested_source_sort_with run Γ t)domain)as[s|]eqn:classified.
 - assert(sorted:nested_source_sort_with run Γ t ↦ Some s).
   { apply(proj2(hasdef_equiv _ _ domain)). exact classified. }
   destruct s.
   + cbn[orec_ind_step declaration_uniform_post].
     intros output same. injection same as <-. apply sq. now apply dura_proof.
   + apply declaration_uniform_nonproof_sound with(s:=sProp);[exact sorted|discriminate].
   + apply declaration_uniform_nonproof_sound with(s:=sType t0);[exact sorted|discriminate].
 - cbn[orec_ind_step declaration_uniform_post]. intros output impossible. discriminate.
Qed.
Theorem declaration_uniform_sound Γ parameters source output:
 declaration_uniform_abstraction declarations run owner marker u members nrec Γ parameters source ↦ Some output ->
 ∥relation Γ parameters source output∥.
Proof.
 intro execution. apply(proj2(computational_pfix_graph_iff _ _ _))in execution.
 exact(funind_graph worker(fun _=>True)declaration_uniform_post
   (Γ,(parameters,source))(Some output)declaration_uniform_worker_sound I execution output eq_refl).
Qed.
End Soundness.

(** * TemplateDeclarationUniformitySources *)

(** Canonical constructor sources for every member of a checked mutual block. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICUniformParameters PCUICTelescopeWf PCUICGuardSpecification.
Import PCUICToTemplate.
Import TemplateConversion TemplateNestedPositivityChecker TemplateConversionEnvironmentModel PCUICNestedPositivitySpec TemplateNestedPositivityReflection TemplateConstructorReadback TemplateBlockReadback TemplateConversionFoundations.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.

Lemma declaration_uniform_translated_metadata kn md raw
 (translated : trans_minductive_body kn md = Some raw) :
 raw.(Ast.Env.ind_npars_rec) = md.(ind_npars_rec) /\
 #|raw.(Ast.Env.ind_bodies)| = #|md.(ind_bodies)|.
Proof.
 unfold trans_minductive_body in translated.
 destruct (map_option_out _) as [bodies|] eqn:found; cbn in translated;
   inversion translated; subst. split; [reflexivity|].
 pose proof (map_option_out_length _ _ found) as count. rw length_map in count. now symmetry.
Qed.

Lemma declaration_uniform_source_trans kn md i body cd raw
 (translated : trans_minductive_body kn md = Some raw) :
 declaration_uniform_source kn raw i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)|
     (abstract_ind_instance md) cd) =
 trans (uniform_constructor_source kn md i body cd).
Proof.
 destruct (nested_translated_block_data _ _ _ translated) as [params [instance count]].
 destruct (declaration_uniform_translated_metadata _ _ _ translated) as [_ members].
 pose proof (translated_constructor_naming kn #|md.(ind_bodies)| #|md.(ind_params)|
   (abstract_ind_instance md) cd) as [fields [indices ctype]].
 assert (field_count :
   #|(trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)|
      (abstract_ind_instance md) cd).(Ast.Env.cstr_args)| = #|trans_local cd.(cstr_args)|).
 { unfold trans_constructor_body, abstract_block_context. cbn. apply mapi_length. }
 rw field_count trans_local_length in indices.
 unfold declaration_uniform_source.
 rw params instance members trans_local_length fields trans_local_length indices
   template_variables_trans -map_app.
 change (template_expand_lets (trans_local md.(ind_params))
   (template_products (trans_local cd.(cstr_args)) (trans (cstr_concl kn md i cd))) =
   trans (uniform_constructor_source kn md i body cd)).
 rw (template_products_trans _ body.(ind_sort)).
 symmetry. apply trans_expand_lets.
Qed.

Lemma declaration_uniform_source_typed
 {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) kn md i body cd sorts
 (formed : wf (arities_env Σ kn md))
 (checked : on_constructor (lift_typing typing) Σ kn md i body body.(ind_indices) cd sorts) :
 ∑ T, typing (arities_env Σ kn md) (smash_context [] md.(ind_params))
   (uniform_constructor_source kn md i body cd) T.
Proof.
 destruct (on_ctype checked) as [_ [s [typed _]]].
 rw checked.(cstr_eq) in typed.
 destruct (it_mkProd_or_LetIn_body md.(ind_params) _ _ _ _ typed) as [T tail].
 exists (expand_lets md.(ind_params) T).
 pose proof (nested_expand_lets_typed (wfΣ := formed) md.(ind_params) [] _ _ tail) as expanded.
 rw /app_context app_nil_r in expanded. exact expanded.
Qed.

Lemma declaration_uniform_translated_bodies kn md raw
 (translated:trans_minductive_body kn md=Some raw):
 All2 (fun body result=>trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
   (abstract_ind_instance md) body=Some result) md.(ind_bodies) raw.(Ast.Env.ind_bodies).
Proof.
 unfold trans_minductive_body in translated.
 destruct(map_option_out _)as[bodies|]eqn:found;cbn in translated;
   inversion translated;subst.
 exact(All2_map_left_inv (map_option_Some _ _ _ found)).
Qed.

Lemma declaration_uniform_translated_constructors kn ninds npars u body raw
 (translated:trans_one_ind_body kn ninds npars u body=Some raw):
 raw.(Ast.Env.ind_ctors)=map(trans_constructor_body kn ninds npars u) body.(ind_ctors).
Proof.
 unfold trans_one_ind_body in translated. destruct body.(ind_kelim);
   cbn in translated;inversion translated;reflexivity.
Qed.

(** * TemplateDeclarationUniformityEnvironment *)

(** Validate recorded prefixes on checked declarations, oldest first. Each
    block is inspected against its completed prefix and its staged arities.
    This pass is shared by ordinary and nested environment checking. *)
Import utils.
Import Ast.
Import TemplateUniformityPrimitives.
Import Util Partial.
Import ssreflect ssrbool.
Set Default Goal Selector "!".

Fixpoint declaration_uniform_bodies declarations environment kn md start bodies : partial bool :=
 match bodies with
 | [] => p_ret true
 | body :: rest =>
   p_bind (declaration_uniform_constructors declarations environment kn md start body.(Ast.Env.ind_ctors))
     (fun accepted => if accepted then
       declaration_uniform_bodies declarations environment kn md (S start) rest
       else p_ret false)
 end.

Definition declaration_uniform_block declarations environment kn md : partial bool :=
 if Nat.leb md.(Ast.Env.ind_npars_rec) md.(Ast.Env.ind_npars) then
   declaration_uniform_bodies declarations environment kn md 0 md.(Ast.Env.ind_bodies)
 else p_ret false.

Fixpoint declaration_uniform_environment environment declarations : partial bool :=
 match declarations with
 | [] => p_ret true
 | (kn, declaration) :: prefix =>
   p_bind (declaration_uniform_environment environment prefix) (fun accepted =>
     if accepted then match declaration with
       | Ast.Env.ConstantDecl _ => p_ret true
       | Ast.Env.InductiveDecl md => declaration_uniform_block prefix environment kn md
       end
     else p_ret false)
 end.

Definition validate_declaration_uniformity (checked : Ast.Env.global_env) : partial (option Ast.Env.global_env) :=
 let environment := {| nested_global_constraints := checked.(Ast.Env.universes).2;
   nested_retroknowledge := checked.(Ast.Env.retroknowledge) |} in
 p_bind (declaration_uniform_environment environment checked.(Ast.Env.declarations))
   (fun accepted => p_ret (if accepted then Some checked else None)).

Definition with_declaration_uniformity (check : partial (option Ast.Env.global_env)) :=
 p_bind check (fun result => match result with
   | Some checked => validate_declaration_uniformity checked
   | None => p_ret None end).

Lemma declaration_uniform_constructors_observations declarations environment kn md i constructors :
 declaration_uniform_constructors declarations environment kn md i constructors ↦ true ->
 forall cd, In cd constructors -> declaration_uniform_constructor declarations environment kn md i cd ↦ true.
Proof.
 induction constructors as [|head rest ih]; intros execution cd member; [contradiction|].
 apply uniform_bind_observation in execution as [[|] [first tail]].
 - destruct member as [<-|member]; [exact first|exact (ih tail cd member)].
 - apply uniform_return_observation in tail. discriminate.
Qed.

Fixpoint declaration_uniform_environment_observations environment declarations : Prop :=
 match declarations with
 | [] => True
 | (kn, declaration) :: prefix =>
   declaration_uniform_environment_observations environment prefix /\
   match declaration with
   | Ast.Env.ConstantDecl _ => True
   | Ast.Env.InductiveDecl md => declaration_uniform_block prefix environment kn md ↦ true
   end
 end.

Lemma declaration_uniform_environment_observed environment declarations :
 declaration_uniform_environment environment declarations ↦ true ->
 declaration_uniform_environment_observations environment declarations.
Proof.
 induction declarations as [|[kn declaration] prefix ih]; intro execution; [exact I|].
 apply uniform_bind_observation in execution as [[|] [earlier current]].
 - split; [now apply ih|]. destruct declaration; [exact I|exact current].
 - apply uniform_return_observation in current. discriminate.
Qed.

Lemma with_declaration_uniformity_observed check checked :
 with_declaration_uniformity check ↦ Some checked ->
 check ↦ Some checked /\ validate_declaration_uniformity checked ↦ Some checked.
Proof.
 intro execution. apply uniform_bind_observation in execution as [[candidate|] [first rest]].
 - unfold validate_declaration_uniformity in rest.
   apply uniform_bind_observation in rest as [[|] [validated returned]].
   + apply uniform_return_observation in returned. inversion returned; subst.
     split; [exact first|]. eapply hasdef_bind; [exact validated|apply hasdef_ret].
   + apply uniform_return_observation in returned. discriminate.
 - apply uniform_return_observation in rest. discriminate.
Qed.

Lemma declaration_uniform_bodies_observed declarations environment kn md start bodies :
 declaration_uniform_bodies declarations environment kn md start bodies ↦ true ->
 forall i body,nth_error bodies i=Some body ->
 declaration_uniform_constructors declarations environment kn md (start+i) body.(Ast.Env.ind_ctors) ↦ true.
Proof.
 induction bodies as[|head rest ih] in start|-*;intros execution i body member;
   [destruct i;discriminate|].
 apply uniform_bind_observation in execution as[[|][first tail]];
   [|apply uniform_return_observation in tail;discriminate].
 destruct i.
 - inversion member;subst. now rw Nat.add_0_r.
 - replace(start+S i)with(S start+i)by lia. exact(ih _ tail _ _ member).
Qed.

Lemma declaration_uniform_constructors_total declarations environment kn md i constructors
 (total:forall cd,In cd constructors -> exists answer,
   declaration_uniform_constructor declarations environment kn md i cd ↦ answer):
 exists answer,declaration_uniform_constructors declarations environment kn md i constructors ↦ answer.
Proof.
 induction constructors as[|head rest ih].
 - eexists. apply hasdef_ret.
 - destruct(total head (or_introl eq_refl))as[[|] first].
   + destruct(ih (fun cd member=>total cd (or_intror member)))as[answer tail].
     exists answer. eapply hasdef_bind;eassumption.
   + exists false. eapply hasdef_bind;[exact first|apply hasdef_ret].
Qed.

Lemma declaration_uniform_bodies_total declarations environment kn md start bodies
 (total:forall i body,nth_error bodies i=Some body -> forall cd,In cd body.(Ast.Env.ind_ctors) ->
   exists answer,declaration_uniform_constructor declarations environment kn md (start+i) cd ↦ answer):
 exists answer,declaration_uniform_bodies declarations environment kn md start bodies ↦ answer.
Proof.
 induction bodies as[|head rest ih] in start,total|-*.
 - exists true. apply hasdef_ret.
 - assert(first:exists answer,declaration_uniform_constructors declarations environment kn md start head.(Ast.Env.ind_ctors) ↦ answer).
   { apply declaration_uniform_constructors_total. intros cd member.
     specialize(total 0 head eq_refl cd member). now rw Nat.add_0_r in total. }
   destruct first as[[|] first].
   + destruct(ih (S start))as[answer tail].
     * intros i body member cd present.
       specialize(total (S i) body member cd present).
       replace(start+S i)with(S start+i)in total by lia. exact total.
     * exists answer. eapply hasdef_bind;eassumption.
   + exists false. eapply hasdef_bind;[exact first|apply hasdef_ret].
Qed.
