(* Distributed under the terms of the MIT license. *)
(** Substitution and head reduction over the full kernel encoding.
    Terms and arguments retain their locally nameless variables. *)
From Stdlib Require ssreflect.
From Stdlib Require Import Bool.
From MetaRocq.Utils Require Import MRList MROption All_Forall.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificateRename PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import TemplateBlockReadback.
From Stdlib Require Import List Arith Lia Arith.Wf_nat Logic.ProofIrrelevance.
From MetaRocq.Utils Require Import MRSquash PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Syntax Require Import PCUICClosed.
From MetaRocq.Common Require Import BasicAst config Kernames Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICConversionBoundary PCUICAnnotatedCumulTyping PCUICCumulativitySpec PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalSound.
From MetaRocq.PCUIC Require Import PCUICAnnotatedProjection PCUICAnnotatedSpine PCUICAstUtils.
From MetaRocq.PCUIC.Syntax Require Import PCUICCases.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.Template Require AstUtils.
From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require TemplateLNSpineSubstitution.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateLNKernelReadback
  TemplateBetaSpine TemplateConversionDeltaHeights TemplateConversionDeltaHeightSoundness
  TemplateConversionVerdicts TemplateConversionPartial TemplateConversionSplitNeutrals
  TemplateConversionLazyDeltaCorrectness
  TemplateConversionSimulations TemplateConversionSplitTypes
  TemplateConversionFoundations TemplateConversion TemplateConversionPartialProofs
  TemplateConversionEnvironmentModel TemplateConversionDeltaFreeCaseSoundness
  TemplateConversionDeltaFreeApplications TemplateConversionDeltaFreeSoundness
  TemplateConversionDeltaFreeSteps TemplateConversionDeltaFreeQuotSoundness
  TemplateConversionDeltaFreeConstantSoundness
  TemplateNestedPositivitySoundness TemplateConversionTwoContexts TemplateConversionBackend
  TemplateConversionDeltaFreeWork TemplateConversionDeltaFreeTotality
  TemplateConversionDeltaFocusStrict TemplateConversionDeltaFocusStrictProgress TemplateConversionDeltaFreeFusion
  TemplateConversionHeadStableComplete TemplateConversionSplitTotality.
From MetaRocq.UntypedSafeChecker Require Import
  OracleWhnfAtoms OracleWhnfStatement OracleWhnfApp UntypedConversion UntypedRelevance UntypedSpineNormal.
From MetaRocq.SafeChecker Require Import TemplateConversionAgreements
  TemplateConversionSplitInferred TemplateConversionOrigins PCUICSafeConversionElChains.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalCertification.
From MetaRocq.PCUIC Require PCUICBranchInstantiation PCUICGlobalEnv.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require PCUICEquality PCUICIrrelevantFields.
From MetaRocq.Utils Require All_Forall.
From MetaRocq.Utils Require Import MRProd.
Import TemplateConversionAgreements.TemplateConversionSingleton.
Import ListNotations.
Import TemplateConversionTypeOrigins TemplateConversionTwoContextsInferredTotal.

Module TemplateLNKernelSubstitution.
Module K := TemplateLNKernelReadback.

(** The kernel encoding stores a free name as an offset from the cutoff.
    The index adjustment performed by parallel substitution therefore also
    adjusts the cutoff and preserves every free name. *)
Definition instantiate_at depth (values : list K.term) (body : K.term) : K.term :=
  K.encode (shared_subst (map K.syntax values) depth (K.syntax body)).

Definition instantiate := instantiate_at 0.

Local Lemma map_free_mkApps f depth head args :
  K.map_free f depth (Ast.mkApps head args) =
  Ast.mkApps (K.map_free f depth head) (map (K.map_free f depth) args).
Proof.
  destruct args as [|arg args]; [reflexivity|].
  destruct head; cbn [Ast.mkApps K.map_free K.map_free_step map]; try reflexivity.
  now rewrite map_app.
Qed.

Local Lemma map_free_lift_under f amount raw outer : forall cutoff,
  K.map_free f (amount + (cutoff + outer)) (Ast.lift amount cutoff raw) =
  Ast.lift amount cutoff (K.map_free f (cutoff + outer) raw).
Proof.
  revert raw. fix IH 1. intros raw cutoff.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default A|ind n|? ? ?];
    cbn [K.map_free K.map_free_step Ast.lift]; try reflexivity.
  - destruct (cutoff <=? i) eqn:shift; cbn [K.map_free K.map_free_step].
    + apply Nat.leb_le in shift.
      destruct (i <? cutoff + outer) eqn:bound.
      * apply Nat.ltb_lt in bound.
        now rewrite (proj2 (Nat.ltb_lt (amount + i) (amount + (cutoff + outer))) ltac:(lia)),
          (proj2 (Nat.leb_le cutoff i) shift).
      * apply Nat.ltb_ge in bound.
        rewrite (proj2 (Nat.ltb_ge (amount + i) (amount + (cutoff + outer))) ltac:(lia)),
          (proj2 (Nat.leb_le cutoff (cutoff + outer + f (i - (cutoff + outer)))) ltac:(lia)).
        f_equal. replace (amount + i - (amount + (cutoff + outer))) with
          (i - (cutoff + outer)) by lia. lia.
    + apply Nat.leb_gt in shift.
      now rewrite (proj2 (Nat.ltb_lt i (cutoff + outer)) ltac:(lia)),
        (proj2 (Nat.ltb_lt i (amount + (cutoff + outer))) ltac:(lia)),
        (proj2 (Nat.leb_gt cutoff i) shift).
  - f_equal. rewrite !map_map. induction args as [|arg args tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - now rewrite !IH.
  - replace (S (amount + (cutoff + outer))) with (amount + (S cutoff + outer)) by lia. now rewrite !IH.
  - replace (S (amount + (cutoff + outer))) with (amount + (S cutoff + outer)) by lia. now rewrite !IH.
  - replace (S (amount + (cutoff + outer))) with (amount + (S cutoff + outer)) by lia. now rewrite !IH.
  - rewrite IH. f_equal. rewrite !map_map. induction args as [|arg args tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - rewrite IH. f_equal.
    + destruct p as [instance params context ret invert].
      unfold Ast.map_predicate_k, Ast.map_predicate. cbn.
      replace (length context + (amount + (cutoff + outer))) with (amount + ((length context + cutoff) + outer)) by lia.
      replace (length context + (cutoff + outer)) with ((length context + cutoff) + outer) by lia.
      rewrite IH. f_equal.
      * rewrite !map_map. induction params as [|arg params tail]; cbn [map]; [reflexivity|].
        now rewrite IH, tail.
      * destruct invert as [indices|]; cbn [option_map]; [|reflexivity].
        f_equal. rewrite !map_map. induction indices as [|arg indices tail]; cbn [map]; [reflexivity|].
        now rewrite IH, tail.
    + rewrite !map_map.
      induction branches as [|[context body] branches tail]; cbn [map]; [reflexivity|].
      rewrite tail. unfold Ast.map_branch. cbn.
      replace (length context + (amount + (cutoff + outer))) with (amount + ((length context + cutoff) + outer)) by lia.
      replace (length context + (cutoff + outer)) with ((length context + cutoff) + outer) by lia.
      now rewrite IH.
  - now rewrite IH.
  - f_equal. rewrite !length_map, !map_map. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] defs tail]; intro size; cbn [map]; [reflexivity|].
    rewrite tail. unfold TemplateBasicAst.map_def. cbn.
    replace (size + (amount + (cutoff + outer))) with (amount + ((size + cutoff) + outer)) by lia.
    replace (size + (cutoff + outer)) with ((size + cutoff) + outer) by lia.
    now rewrite !IH.
  - f_equal. rewrite !length_map, !map_map. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] defs tail]; intro size; cbn [map]; [reflexivity|].
    rewrite tail. unfold TemplateBasicAst.map_def. cbn.
    replace (size + (amount + (cutoff + outer))) with (amount + ((size + cutoff) + outer)) by lia.
    replace (size + (cutoff + outer)) with ((size + cutoff) + outer) by lia.
    now rewrite !IH.
  - rewrite !IH. f_equal. rewrite !map_map.
    induction values as [|arg values tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - now rewrite IH.
Qed.

Local Lemma map_free_lift f amount raw : forall depth,
  K.map_free f (amount + depth) (Ast.lift amount depth raw) =
  Ast.lift amount depth (K.map_free f depth raw).
Proof.
  intro depth. pose proof (map_free_lift_under f amount raw 0 depth) as same.
  now rewrite Nat.add_0_r in same.
Qed.

(** Form a function eta body while keeping its free names encoded. *)
Definition eta_body (subject : K.term) : Ast.term :=
  Ast.mkApps (shared_lift 1 0 (K.syntax subject)) [Ast.tRel 0].

Lemma eta_body_read size subject :
  eta_body (K.read size subject) =
  K.syntax (K.read_at size 1 (Ast.mkApps (shared_lift 1 0 subject) [Ast.tRel 0])).
Proof.
  unfold eta_body, K.read, K.read_at, K.map_free_shared, syntax_equal.
  cbn [K.syntax]. rewrite map_free_mkApps, !shared_lift_exact.
  rewrite <- (map_free_lift (K.name_index size) 1 subject 0). reflexivity.
Qed.

Local Lemma map_free_subst_under f values raw outer : forall cutoff,
  K.map_free f (cutoff + outer) (Ast.subst values cutoff raw) =
  Ast.subst (map (K.map_free f outer) values) cutoff
    (K.map_free f (length values + (cutoff + outer)) raw).
Proof.
  revert raw. fix IH 1. intros raw cutoff.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u array default A|ind n|? ? ?];
    cbn [K.map_free K.map_free_step Ast.subst]; try reflexivity.
  - destruct (i <? length values + (cutoff + outer)) eqn:bound.
    + destruct (cutoff <=? i) eqn:at_cutoff.
      * apply Nat.ltb_lt in bound. apply Nat.leb_le in at_cutoff.
        rewrite nth_error_map.
        destruct (nth_error values (i - cutoff)) as [arg|] eqn:nth.
        -- cbn [option_map]. exact (map_free_lift_under f cutoff arg outer 0).
        -- apply nth_error_None in nth. cbn [K.map_free K.map_free_step option_map].
           rewrite length_map.
           now rewrite (proj2 (Nat.ltb_lt (i - length values) (cutoff + outer)) ltac:(lia)).
      * apply Nat.leb_gt in at_cutoff. cbn [K.map_free K.map_free_step].
        now rewrite (proj2 (Nat.ltb_lt i (cutoff + outer)) ltac:(lia)).
    + apply Nat.ltb_ge in bound.
      rewrite (proj2 (Nat.leb_le cutoff i) ltac:(lia)).
      rewrite (proj2 (Nat.leb_le cutoff
        (length values + (cutoff + outer) + f (i - (length values + (cutoff + outer)))))
        ltac:(lia)).
      rewrite nth_error_map.
      rewrite (proj2 (nth_error_None values (i - cutoff)) ltac:(lia)).
      rewrite (proj2 (nth_error_None values
        (length values + (cutoff + outer) + f (i - (length values + (cutoff + outer))) - cutoff))
        ltac:(lia)).
      cbn [K.map_free K.map_free_step option_map]. rewrite length_map.
      rewrite (proj2 (Nat.ltb_ge (i - length values) (cutoff + outer)) ltac:(lia)).
      f_equal. replace (i - length values - (cutoff + outer)) with
        (i - (length values + (cutoff + outer))) by lia. lia.
  - f_equal. rewrite !map_map. induction args as [|arg args tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - now rewrite !IH.
  - replace (S (length values + (cutoff + outer))) with (length values + (S cutoff + outer)) by lia.
    rewrite (IH A cutoff). f_equal. exact (IH B (S cutoff)).
  - replace (S (length values + (cutoff + outer))) with (length values + (S cutoff + outer)) by lia.
    rewrite (IH A cutoff). f_equal. exact (IH b (S cutoff)).
  - replace (S (length values + (cutoff + outer))) with (length values + (S cutoff + outer)) by lia.
    rewrite (IH v cutoff), (IH A cutoff). f_equal. exact (IH b (S cutoff)).
  - rewrite map_free_mkApps, IH. f_equal. rewrite !map_map.
    induction args as [|arg args tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - rewrite IH. f_equal.
    + destruct p as [instance params context ret invert].
      unfold Ast.map_predicate_k, Ast.map_predicate. cbn.
      replace (length context + (length values + (cutoff + outer))) with
        (length values + ((length context + cutoff) + outer)) by lia.
      replace (length context + (cutoff + outer)) with ((length context + cutoff) + outer) by lia.
      rewrite IH. f_equal.
      * rewrite !map_map. induction params as [|arg params tail]; cbn [map]; [reflexivity|].
        now rewrite IH, tail.
      * destruct invert as [indices|]; cbn [option_map]; [|reflexivity].
        f_equal. rewrite !map_map. induction indices as [|arg indices tail]; cbn [map]; [reflexivity|].
        now rewrite IH, tail.
    + rewrite !map_map.
      induction branches as [|[context body] branches tail]; cbn [map]; [reflexivity|].
      rewrite tail. unfold Ast.map_branch. cbn.
      replace (length context + (length values + (cutoff + outer))) with
        (length values + ((length context + cutoff) + outer)) by lia.
      replace (length context + (cutoff + outer)) with ((length context + cutoff) + outer) by lia.
      now rewrite IH.
  - now rewrite IH.
  - f_equal. rewrite !length_map, !map_map. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] defs tail]; intro size; cbn [map]; [reflexivity|].
    rewrite tail. unfold TemplateBasicAst.map_def. cbn.
    replace (size + (length values + (cutoff + outer))) with (length values + ((size + cutoff) + outer)) by lia.
    replace (size + (cutoff + outer)) with ((size + cutoff) + outer) by lia.
    now rewrite !IH.
  - f_equal. rewrite !length_map, !map_map. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] defs tail]; intro size; cbn [map]; [reflexivity|].
    rewrite tail. unfold TemplateBasicAst.map_def. cbn.
    replace (size + (length values + (cutoff + outer))) with (length values + ((size + cutoff) + outer)) by lia.
    replace (size + (cutoff + outer)) with ((size + cutoff) + outer) by lia.
    now rewrite !IH.
  - rewrite !IH. f_equal. rewrite !map_map.
    induction array as [|arg array tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - now rewrite IH.
Qed.

Local Lemma map_free_subst f values raw : forall depth,
  K.map_free f depth (Ast.subst values depth raw) =
  Ast.subst (map (K.map_free f 0) values) depth
    (K.map_free f (length values + depth) raw).
Proof.
  intro depth. pose proof (map_free_subst_under f values raw 0 depth) as same.
  now rewrite Nat.add_0_r in same.
Qed.

Theorem instantiate_read_at size depth values body :
  instantiate_at depth (map (K.read size) values)
    (K.read_at size (length values + depth) body)
  = K.read_at size depth (Ast.subst values depth body).
Proof.
  unfold instantiate_at, K.read, K.read_at. cbn [K.syntax].
  rewrite map_map. f_equal. symmetry. apply map_free_subst.
Qed.

Lemma instantiate_read size values body :
  instantiate (map (K.read size) values) (K.read_at size (length values) body) =
  K.read size (Ast.subst0 values body).
Proof.
  unfold instantiate. rewrite <- (Nat.add_0_r (length values)) at 1.
  apply instantiate_read_at.
Qed.

Corollary close_instantiate_read size values body :
  K.close size (instantiate (map (K.read size) values)
    (K.read_at size (length values) body)) = Ast.subst0 values body.
Proof. rewrite instantiate_read. apply K.close_read. Qed.

(** Recursive signatures use the ambient depth. Bodies bind the entire
    block, and unfolding instantiates those binders simultaneously. *)
Definition read_block size (defs : TemplateBasicAst.mfixpoint Ast.term) :=
  map (TemplateBasicAst.map_def (fun t => K.syntax (K.read size t))
    (fun t => K.syntax (K.read_at size (length defs) t))) defs.

Definition unfold_recursive is_cofix
    (encoded : TemplateBasicAst.mfixpoint Ast.term) index : option (nat * K.term) :=
  option_map (fun '(rarg, body) => (rarg, K.encode body))
    (template_unfold is_cofix encoded index).

Local Lemma recursive_subst_read size is_cofix defs :
  template_recursive_subst is_cofix (read_block size defs) =
  map (K.map_free (K.name_index size) 0) (template_recursive_subst is_cofix defs).
Proof.
  unfold template_recursive_subst. assert (size_defs : length (read_block size defs) = length defs)
    by (unfold read_block; apply length_map).
  rewrite size_defs. generalize (length defs) at 1 2. intro count.
  induction count as [|count IH]; [reflexivity|].
  cbn [map]. rewrite <- IH. destruct is_cofix;
    cbn [K.map_free K.map_free_step]; now rewrite Nat.add_0_r.
Qed.

Local Lemma recursive_subst_length is_cofix defs :
  length (template_recursive_subst is_cofix defs) = length defs.
Proof. unfold template_recursive_subst. induction (length defs); cbn; congruence. Qed.

Lemma unfold_recursive_read size is_cofix defs index :
  unfold_recursive is_cofix (read_block size defs) index =
  option_map (fun '(rarg, body) => (rarg, K.read size body))
    (template_unfold is_cofix defs index).
Proof.
  unfold unfold_recursive, template_unfold.
  assert (nth : nth_error (read_block size defs) index =
    option_map (TemplateBasicAst.map_def (fun t => K.syntax (K.read size t))
      (fun t => K.syntax (K.read_at size (length defs) t))) (nth_error defs index)).
  { unfold read_block. apply nth_error_map. }
  rewrite nth.
  destruct (nth_error defs index) as [def|]; [|reflexivity].
  cbn [option_map TemplateBasicAst.map_def TemplateBasicAst.rarg TemplateBasicAst.dbody].
  rewrite recursive_subst_read.
  unfold K.read, K.read_at. cbn [K.syntax].
  pose proof (map_free_subst (K.name_index size)
    (template_recursive_subst is_cofix defs) (TemplateBasicAst.dbody def) 0) as subst_agrees.
  rewrite Nat.add_0_r, recursive_subst_length in subst_agrees.
  change (option_map (fun '(rarg, body) => (rarg, K.encode body))
    (Some (TemplateBasicAst.rarg def, Ast.subst0
      (map (K.map_free (K.name_index size) 0) (template_recursive_subst is_cofix defs))
      (K.map_free (K.name_index size) (length defs) (TemplateBasicAst.dbody def)))) =
    Some (TemplateBasicAst.rarg def, K.encode (K.map_free (K.name_index size) 0
      (Ast.subst0 (template_recursive_subst is_cofix defs) (TemplateBasicAst.dbody def))))).
  now rewrite subst_agrees.
Qed.

(** Field declarations are visited from oldest to newest. Encoding a
    field's body treats earlier fields as binders, so instantiation can
    materialize local definitions using the values already collected. *)
Local Fixpoint read_fields size depth (fields : Ast.Env.context) : Ast.Env.context :=
  match fields with
  | [] => []
  | declaration :: tail =>
      TemplateBasicAst.map_decl (fun t => K.syntax (K.read_at size depth t)) declaration ::
      read_fields size (S depth) tail
  end.

Local Lemma context_values_outer_read size fields values args :
  template_context_values_outer (read_fields size (length values) fields)
    (map (K.map_free (K.name_index size) 0) values)
    (map (K.map_free (K.name_index size) 0) args) =
  option_map (fun '(values, args) =>
    (map (K.map_free (K.name_index size) 0) values,
     map (K.map_free (K.name_index size) 0) args))
    (template_context_values_outer fields values args).
Proof.
  revert values args. induction fields as [|[name value ty] fields IH]; intros values args;
    cbn [read_fields template_context_values_outer TemplateBasicAst.map_decl
      TemplateBasicAst.decl_body option_map K.syntax]; [reflexivity|].
  destruct value as [value|]; cbn [option_map].
  - pose proof (map_free_subst (K.name_index size) values value 0) as subst_agrees.
    rewrite Nat.add_0_r in subst_agrees.
    change (template_context_values_outer (read_fields size (S (length values)) fields)
      (Ast.subst0 (map (K.map_free (K.name_index size) 0) values)
        (K.map_free (K.name_index size) (length values) value) ::
          map (K.map_free (K.name_index size) 0) values)
      (map (K.map_free (K.name_index size) 0) args) =
      option_map (fun '(computed, rest) =>
        (map (K.map_free (K.name_index size) 0) computed,
         map (K.map_free (K.name_index size) 0) rest))
        (template_context_values_outer fields
          (TemplateSyntaxSharing.shared_subst0 values value :: values) args)).
    rewrite <- subst_agrees.
    exact (IH (TemplateSyntaxSharing.shared_subst0 values value :: values) args).
  - destruct args as [|arg args]; [reflexivity|].
    exact (IH (arg :: values) args).
Qed.

(** Constructor fields are already instantiated at the original parameters.
    This eliminates the branch binders using their locally nameless values. *)
Definition instantiate_branch size (fields : Ast.Env.context)
    (args : list K.term) (body : K.term) : option K.term :=
  match template_context_values_outer (read_fields size 0 (rev fields)) [] (map K.syntax args) with
  | Some (values, []) => Some (instantiate (map K.encode values) body)
  | _ => None
  end.

Local Lemma context_values_length fields args values :
  template_context_values fields args = Some values ->
  length values = length fields.
Proof.
  assert (outer_length : forall ctx initial arguments output rest,
    template_context_values_outer ctx initial arguments = Some (output, rest) ->
    length output = length ctx + length initial).
  { induction ctx as [|[na body ty] tail IH]; intros initial arguments output rest computed;
      cbn [template_context_values_outer TemplateBasicAst.decl_body] in computed.
    - now inversion computed.
    - destruct body as [body|].
      + specialize (IH _ _ _ _ computed). cbn in *. lia.
      + destruct arguments; [discriminate|].
        specialize (IH _ _ _ _ computed). cbn in *. lia. }
  unfold template_context_values.
  destruct (template_context_values_outer (rev fields) [] args) as [[computed [|arg rest]]|]
    eqn:selected; try discriminate.
  intros answer. injection answer as <-.
  apply outer_length in selected. now rewrite length_rev, Nat.add_0_r in selected.
Qed.

Lemma instantiate_branch_read size fields args body :
  instantiate_branch size fields (map (K.read size) args)
    (K.read_at size (length fields) body) =
  option_map (fun values => K.read size (Ast.subst0 values body))
    (template_context_values fields args).
Proof.
  unfold instantiate_branch, template_context_values. rewrite map_map.
  change (match template_context_values_outer
    (read_fields size (length (@nil Ast.term)) (rev fields))
    (map (K.map_free (K.name_index size) 0) []) (map (K.map_free (K.name_index size) 0) args) with
    | Some (values, []) => Some (instantiate (map K.encode values) (K.read_at size (length fields) body))
    | _ => None end =
    option_map (fun values => K.read size (Ast.subst0 values body))
      (match template_context_values_outer (rev fields) [] args with
       | Some (values, []) => Some values | _ => None end)).
  rewrite context_values_outer_read.
  destruct (template_context_values_outer (rev fields) [] args) as [[values [|arg rest]]|]
    eqn:computed; try reflexivity.
  assert (size_values : length values = length fields).
  { apply (context_values_length fields args values).
    unfold template_context_values. now rewrite computed. }
  cbn [option_map]. rewrite <- size_values, map_map.
  apply (f_equal Some (instantiate_read size values body)).
Qed.

(** Constructor field annotations may mention parameters. Encode the
    metadata beneath those binders before inserting encoded parameter values. *)
Local Fixpoint read_telescope size outer (fields : Ast.Env.context) : Ast.Env.context :=
  match fields with
  | [] => []
  | declaration :: tail =>
      TemplateBasicAst.map_decl
        (fun raw => K.syntax (K.read_at size (length tail + outer) raw)) declaration ::
      read_telescope size outer tail
  end.

Local Lemma read_fields_append size depth left right :
  read_fields size depth (left ++ right) =
  read_fields size depth left ++ read_fields size (length left + depth) right.
Proof.
  revert depth. induction left as [|head tail IH]; intros depth; [reflexivity|].
  cbn [length read_fields app]. rewrite IH.
  now replace (length tail + S depth) with (S (length tail) + depth) by lia.
Qed.

Local Lemma read_telescope_reverse size depth fields :
  rev (read_telescope size depth fields) = read_fields size depth (rev fields).
Proof.
  induction fields as [|head tail IH]; [reflexivity|].
  cbn [read_telescope rev]. rewrite read_fields_append, IH, length_rev. reflexivity.
Qed.

Local Lemma read_telescope_length size depth fields :
  length (read_telescope size depth fields) = length fields.
Proof. induction fields; cbn [read_telescope length]; congruence. Qed.

Local Lemma read_telescope_subst size values fields :
  template_subst_context (map (K.map_free (K.name_index size) 0) values) 0
    (read_telescope size (length values) fields) =
  read_telescope size 0 (template_subst_context values 0 fields).
Proof.
  induction fields as [|[na body ty] fields IH]; [reflexivity|].
  cbn [template_subst_context read_telescope]. rewrite IH.
  rewrite read_telescope_length.
  assert (length_fields : length (template_subst_context values 0 fields) = length fields).
  { clear IH. induction fields; cbn [template_subst_context length]; congruence. }
  rewrite length_fields. f_equal.
  assert (rename : forall raw,
    shared_subst (map (K.map_free (K.name_index size) 0) values) (length fields + 0)
      (K.syntax (K.read_at size (length fields + length values) raw)) =
    K.syntax (K.read_at size (length fields + 0)
      (shared_subst values (length fields + 0) raw))).
  { intro raw.
    pose proof (map_free_subst (K.name_index size) values raw (length fields + 0)) as same.
    rewrite Nat.add_0_r in same |- *.
    replace (length values + length fields) with (length fields + length values) in same by lia.
    exact (eq_sym same). }
  set (encoded_subst := shared_subst (map (K.map_free (K.name_index size) 0) values)
    (length fields + 0)).
  set (encode_source := fun raw => K.syntax (K.read_at size (length fields + length values) raw)).
  set (encode_target := fun raw => K.syntax (K.read_at size (length fields + 0) raw)).
  set (raw_subst := shared_subst values (length fields + 0)).
  change (TemplateBasicAst.mkdecl na (option_map encoded_subst (option_map encode_source body))
    (encoded_subst (encode_source ty)) =
    TemplateBasicAst.mkdecl na (option_map encode_target (option_map raw_subst body))
      (encode_target (raw_subst ty))).
  unfold encoded_subst, encode_source, encode_target, raw_subst.
  destruct body; cbn [option_map]; now rewrite !rename.
Qed.

Local Lemma context_names_length names fields renamed :
  template_context_names names fields = Some renamed ->
  length renamed = length names /\ length renamed = length fields.
Proof.
  revert names renamed.
  induction fields as [|head tail IH]; intros [|name names] renamed computed;
    cbn [template_context_names] in computed; try discriminate.
  - now injection computed as <-.
  - destruct (template_context_names names tail) as [rest|] eqn:selected; [|discriminate].
    cbn [option_map] in computed. injection computed as <-. destruct (IH _ _ selected) as [named original].
    cbn [length]. split; f_equal; assumption.
Qed.

Local Lemma read_telescope_names size depth names fields :
  template_context_names names (read_telescope size depth fields) =
  option_map (read_telescope size depth) (template_context_names names fields).
Proof.
  revert names. induction fields as [|[na body ty] fields IH]; intros [|name names];
    cbn [read_telescope template_context_names option_map]; try reflexivity.
  rewrite IH. destruct (template_context_names names fields) as [renamed|] eqn:computed;
    [|reflexivity].
  pose proof (proj2 (context_names_length _ _ _ computed)) as same.
  cbn [option_map read_telescope TemplateBasicAst.map_decl TemplateBasicAst.decl_body
    TemplateBasicAst.decl_type]. now rewrite same.
Qed.

Local Lemma context_values_telescope size fields args :
  template_context_values (read_telescope size 0 fields)
    (map (K.map_free (K.name_index size) 0) args) =
  option_map (map (K.map_free (K.name_index size) 0)) (template_context_values fields args).
Proof.
  unfold template_context_values. rewrite read_telescope_reverse.
  pose proof (context_values_outer_read size (rev fields) [] args) as same.
  cbn [length map] in same. rewrite same.
  now destruct (template_context_values_outer (rev fields) [] args) as [[values [|head tail]]|].
Qed.

Definition case_fields size ind inst md cd params names : option Ast.Env.context :=
  match template_context_values
      (read_telescope size 0 (TemplateBasicAst.map_context (subst_instance inst) md.(Ast.Env.ind_params)))
      params with
  | None => None
  | Some values =>
      let fields := TemplateBasicAst.map_context (subst_instance inst) cd.(Ast.Env.cstr_args) in
      let fields := template_subst_context (template_inductive_subst ind inst md)
        (length md.(Ast.Env.ind_params)) fields in
      template_context_names names
        (template_subst_context values 0 (read_telescope size (length values) fields))
  end.

Lemma case_fields_read size ind inst md cd params names :
  case_fields size ind inst md cd (map (fun raw => K.syntax (K.read size raw)) params) names =
  option_map (read_telescope size 0) (template_fields_context ind inst md cd params names).
Proof.
  unfold case_fields, template_fields_context, template_parameter_values.
  change (map (fun raw => K.syntax (K.read size raw)) params) with
    (map (K.map_free (K.name_index size) 0) params).
  rewrite context_values_telescope.
  destruct (template_context_values
    (TemplateBasicAst.map_context (subst_instance inst) (Ast.Env.ind_params md)) params)
    as [values|]; [|reflexivity].
  cbn [option_map]. rewrite length_map, read_telescope_subst, read_telescope_names.
  reflexivity.
Qed.

(** Move a prepared telescope's binders to the encoded context. *)
Fixpoint extend_telescope size (fields : Ast.Env.context) (locals : K.context) : K.context :=
  match fields with
  | [] => locals
  | declaration :: tail =>
      TemplateBasicAst.map_decl
        (fun raw => K.open_binders size (length tail) (K.encode raw)) declaration ::
      extend_telescope size tail locals
  end.

Lemma extend_telescope_read (Γ fields : Ast.Env.context) :
  extend_telescope (length Γ) (read_telescope (length Γ) 0 fields) (K.read_context Γ) =
  K.read_context (fields ++ Γ).
Proof.
  induction fields as [|[na body ty] fields IH]; [reflexivity|].
  cbn [extend_telescope read_telescope app]. rewrite IH.
  rewrite read_telescope_length, Nat.add_0_r.
  cbn [K.read_context]. rewrite length_app.
  destruct body as [body|]; cbn [option_map TemplateBasicAst.map_decl
    TemplateBasicAst.decl_type TemplateBasicAst.decl_name TemplateBasicAst.decl_body].
  - change (TemplateBasicAst.mkdecl na
      (Some (K.open_binders (length Γ) (length fields)
        (K.encode (K.syntax (K.read_at (length Γ) (length fields) body)))))
      (K.open_binders (length Γ) (length fields) (K.encode (K.syntax (K.read_at (length Γ) (length fields) ty))))
      :: K.read_context (fields ++ Γ) =
      TemplateBasicAst.mkdecl na (Some (K.read (length fields + length Γ) body))
        (K.read (length fields + length Γ) ty) :: K.read_context (fields ++ Γ)).
    change (K.encode (K.syntax (K.read_at (length Γ) (length fields) body))) with
      (K.read_at (length Γ) (length fields) body).
    change (K.encode (K.syntax (K.read_at (length Γ) (length fields) ty))) with
      (K.read_at (length Γ) (length fields) ty).
    now rewrite !K.open_binders_read.
  - change (TemplateBasicAst.mkdecl na None
      (K.open_binders (length Γ) (length fields) (K.encode (K.syntax (K.read_at (length Γ) (length fields) ty))))
      :: K.read_context (fields ++ Γ) =
      TemplateBasicAst.mkdecl na None (K.read (length fields + length Γ) ty)
        :: K.read_context (fields ++ Γ)).
    change (K.encode (K.syntax (K.read_at (length Γ) (length fields) ty))) with
      (K.read_at (length Γ) (length fields) ty).
    now rewrite K.open_binders_read.
Qed.

Definition case_indices size md id u params : option Ast.Env.context :=
  match template_context_values
      (read_telescope size 0 (TemplateBasicAst.map_context (subst_instance u) md.(Ast.Env.ind_params)))
      params with
  | None => None
  | Some values =>
      Some (template_subst_context values 0
        (read_telescope size (length values)
          (TemplateBasicAst.map_context (subst_instance u) id.(Ast.Env.ind_indices))))
  end.

Lemma case_indices_read size md id u params :
  case_indices size md id u (map (K.map_free (K.name_index size) 0) params) =
  option_map (read_telescope size 0) (template_indices_context u md id params).
Proof.
  unfold case_indices, template_indices_context, template_parameter_values.
  rewrite context_values_telescope.
  destruct (template_context_values
    (TemplateBasicAst.map_context (subst_instance u) md.(Ast.Env.ind_params)) params)
    as [values|]; [|reflexivity].
  cbn [option_map]. rewrite length_map, read_telescope_subst. reflexivity.
Qed.

Definition case_predicate size ci md id (p : Ast.predicate Ast.term) : option Ast.Env.context :=
  match case_indices size md id (Ast.puinst p) (Ast.pparams p), Ast.pcontext p with
  | Some indices, self :: names =>
      match template_context_names names indices with
      | Some indices =>
          let count := length indices in
          let self_type := Ast.mkApps (Ast.tInd (ci_ind ci) (Ast.puinst p))
            (map (shared_lift count 0) (Ast.pparams p) ++ template_context_arguments indices 0) in
          Some (Ast.Env.vass self self_type :: indices)
      | None => None
      end
  | _, _ => None
  end.

Local Lemma read_telescope_arguments size depth fields index :
  template_context_arguments (read_telescope size depth fields) index =
  template_context_arguments fields index.
Proof.
  induction fields as [|[na body ty] fields IH] in index |- *; [reflexivity|].
  destruct body; cbn [read_telescope template_context_arguments TemplateBasicAst.map_decl
    TemplateBasicAst.decl_body option_map]; now rewrite IH.
Qed.

Local Lemma map_free_context_arguments size fields index depth :
  depth >= length fields + index ->
  map (K.map_free (K.name_index size) depth) (template_context_arguments fields index) =
  template_context_arguments fields index.
Proof.
  induction fields as [|[na [body|] ty] fields IH] in index |- *;
    cbn [map template_context_arguments TemplateBasicAst.decl_body]; intro scoped;
    try reflexivity.
  - apply IH. cbn [length] in scoped. lia.
  - rewrite map_app, IH by (cbn [length] in scoped; lia).
    cbn [map K.map_free K.map_free_step].
    rewrite (proj2 (Nat.ltb_lt index depth)) by (cbn [length] in scoped; lia).
    reflexivity.
Qed.

Lemma case_predicate_read size ci md body p :
  case_predicate size ci md body
      (Ast.map_predicate_k id (K.map_free (K.name_index size)) 0 p) =
  option_map (read_telescope size 0) (template_predicate_context ci md body p).
Proof.
  destruct p as [u params names result invert].
  unfold case_predicate, template_predicate_context, Ast.map_predicate_k.
  cbn [Ast.puinst Ast.pparams Ast.pcontext]; unfold id. rewrite case_indices_read.
  destruct (template_indices_context u md body params) as [indices|]; [|reflexivity].
  destruct names as [|self names]; [reflexivity|].
  cbn [option_map]. rewrite read_telescope_names.
  destruct (template_context_names names indices) as [fields|]; [|reflexivity].
  cbn [option_map read_telescope]. rewrite read_telescope_length, Nat.add_0_r.
  apply f_equal. apply f_equal2; [|reflexivity].
  cbn [Ast.Env.vass TemplateBasicAst.map_decl TemplateBasicAst.decl_body
    TemplateBasicAst.decl_type TemplateBasicAst.decl_name].
  change (Ast.Env.vass self (Ast.mkApps (Ast.tInd ci u)
    (map (shared_lift0 (length fields)) (map (K.map_free (K.name_index size) 0) params)
      ++ template_context_arguments (read_telescope size 0 fields) 0)) =
    Ast.Env.vass self (K.map_free (K.name_index size) (length fields)
      (Ast.mkApps (Ast.tInd ci u) (map (shared_lift0 (length fields)) params ++
        template_context_arguments fields 0)))).
  f_equal.
  rewrite map_free_mkApps, map_app, map_map, read_telescope_arguments.
  rewrite map_free_context_arguments by lia.
  f_equal. rewrite !map_map. apply f_equal2; [|reflexivity]. apply map_ext. intro raw.
  pose proof (map_free_lift (K.name_index size) (length fields) raw 0) as lifted.
  rewrite Nat.add_0_r in lifted. exact (eq_sym lifted).
Qed.

(** Motive and branch types are built from encoded parameters and bodies.
    Only the original declaration metadata is read at this boundary. *)
Definition case_motive size ci md body (p : Ast.predicate Ast.term) : option Ast.term :=
  option_map (fun fields => template_abstract fields p.(Ast.preturn))
    (case_predicate size ci md body p).

Definition case_motive_application size ci md body p indices scrutinee : option Ast.term :=
  option_map (fun motive => Ast.mkApps motive (indices ++ [scrutinee]))
    (case_motive size ci md body p).

Local Lemma predicate_context_length ci md body p fields :
  template_predicate_context ci md body p = Some fields ->
  length fields = length p.(Ast.pcontext).
Proof.
  unfold template_predicate_context.
  destruct (template_indices_context p.(Ast.puinst) md body p.(Ast.pparams)); [|discriminate].
  destruct (Ast.pcontext p) as [|self names]; [discriminate|].
  destruct (template_context_names names c) as [indices|] eqn:named; [|discriminate].
  intros built. injection built as <-. cbn [length].
  now rewrite (proj1 (context_names_length _ _ _ named)).
Qed.

Local Lemma read_telescope_abstract size depth fields t :
  template_abstract (read_telescope size depth fields)
    (K.map_free (K.name_index size) (length fields + depth) t) =
  K.map_free (K.name_index size) depth (template_abstract fields t).
Proof.
  induction fields as [|[na [value|] ty] fields IH] in depth, t |- *; [reflexivity| |].
  all: cbn [read_telescope template_abstract TemplateBasicAst.map_decl
    TemplateBasicAst.decl_body TemplateBasicAst.decl_name TemplateBasicAst.decl_type option_map length].
  - specialize (IH depth (Ast.tLetIn na value ty t)).
    exact IH.
  - specialize (IH depth (Ast.tLambda na ty t)).
    exact IH.
Qed.

Lemma case_motive_read size ci md body p :
  case_motive size ci md body (Ast.map_predicate_k id (K.map_free (K.name_index size)) 0 p) =
  option_map (K.map_free (K.name_index size) 0) (template_motive ci md body p).
Proof.
  unfold case_motive, template_motive. rewrite case_predicate_read.
  destruct (template_predicate_context ci md body p) as [fields|] eqn:prepared;
    cbn [option_map Ast.map_predicate_k Ast.preturn]; [|reflexivity].
  rewrite <- (predicate_context_length _ _ _ _ _ prepared).
  now rewrite read_telescope_abstract.
Qed.

Lemma case_motive_application_read size ci md body p indices scrutinee :
  case_motive_application size ci md body
    (Ast.map_predicate_k id (K.map_free (K.name_index size)) 0 p)
    (map (K.map_free (K.name_index size) 0) indices)
    (K.map_free (K.name_index size) 0 scrutinee) =
  option_map (K.map_free (K.name_index size) 0)
    (template_motive_application ci md body p indices scrutinee).
Proof.
  unfold case_motive_application, template_motive_application. rewrite case_motive_read.
  destruct (template_motive ci md body p); cbn [option_map]; [|reflexivity].
  now rewrite map_free_mkApps, map_app.
Qed.

Definition case_branch_type size ci md body (p : Ast.predicate Ast.term) cd index names
  : option (Ast.Env.context * Ast.term) :=
  let u := p.(Ast.puinst) in
  let params := p.(Ast.pparams) in
  let ind := ci.(ci_ind) in
  match case_fields size ind u md cd params names,
    template_context_values
      (read_telescope size 0 (TemplateBasicAst.map_context (subst_instance u) md.(Ast.Env.ind_params))) params,
    case_motive size ci md body p with
  | Some fields, Some values, Some motive =>
      let count := length fields in
      let indices := map (fun raw =>
        shared_subst values count (K.map_free_shared (K.name_index size)
          (length values + count)
          (shared_subst (template_inductive_subst ind u md)
            (length md.(Ast.Env.ind_params) + count) (subst_instance u raw)))) cd.(Ast.Env.cstr_indices) in
      let constructor := Ast.mkApps (Ast.tConstruct ind index u)
        (map (shared_lift count 0) params ++ template_context_arguments fields 0) in
      Some (fields, Ast.mkApps (shared_lift count 0 motive) (indices ++ [constructor]))
  | _, _, _ => None
  end.

Lemma case_branch_type_read size ci md body p cd index names :
  case_branch_type size ci md body
    (Ast.map_predicate_k id (K.map_free (K.name_index size)) 0 p) cd index names =
  option_map (fun '(fields, ty) =>
    (read_telescope size 0 fields, K.map_free (K.name_index size) (length fields) ty))
    (template_branch_application ci md body p cd index names).
Proof.
  unfold case_branch_type, template_branch_application, template_parameter_values.
  rewrite case_motive_read.
  cbn [Ast.map_predicate_k Ast.puinst Ast.pparams]. unfold id.
  pose proof (case_fields_read size ci.(ci_ind) p.(Ast.puinst) md cd p.(Ast.pparams) names) as fields_read.
  change (map (fun raw => K.syntax (K.read size raw)) p.(Ast.pparams)) with
    (map (K.map_free (K.name_index size) 0) p.(Ast.pparams)) in fields_read.
  rewrite fields_read, context_values_telescope.
  destruct (template_fields_context ci.(ci_ind) p.(Ast.puinst) md cd p.(Ast.pparams) names)
    as [fields|]; [|reflexivity].
  destruct (template_context_values
    (TemplateBasicAst.map_context (subst_instance p.(Ast.puinst)) md.(Ast.Env.ind_params))
    p.(Ast.pparams)) as [values|]; [|reflexivity].
  destruct (template_motive ci md body p) as [motive|]; [|reflexivity].
  cbn [option_map]. rewrite read_telescope_length, length_map.
  repeat rewrite map_free_mkApps.
  rewrite map_app. cbn [map]. rewrite read_telescope_arguments.
  replace (K.map_free (K.name_index size) (length fields) (shared_lift (length fields) 0 motive))
    with (shared_lift (length fields) 0 (K.map_free (K.name_index size) 0 motive)).
  2: { pose proof (map_free_lift (K.name_index size) (length fields) motive 0) as same.
       now rewrite Nat.add_0_r in same. }
  f_equal. f_equal.
  apply f_equal2.
  - reflexivity.
  - apply f_equal2.
    + rewrite ?map_map. apply map_ext. intro raw.
      unfold K.map_free_shared, syntax_equal. symmetry. apply map_free_subst.
    + f_equal. rewrite map_free_mkApps, map_app.
      rewrite map_free_context_arguments by lia.
      f_equal. rewrite !map_map. apply f_equal2; [|reflexivity].
      apply map_ext. intro raw.
      pose proof (map_free_lift (K.name_index size) (length fields) raw 0) as same.
      rewrite Nat.add_0_r in same. exact (eq_sym same).
Qed.

Local Lemma read_telescope_assumptions size depth fields :
  template_assumptions (read_telescope size depth fields) = template_assumptions fields.
Proof.
  induction fields as [|[na [value|] ty] fields IH];
    cbn [read_telescope template_assumptions TemplateBasicAst.map_decl
      TemplateBasicAst.decl_body option_map]; now rewrite ?IH.
Qed.

Local Lemma extended_subst_length fields index :
  length (template_extended_subst fields index) = length fields.
Proof.
  induction fields as [|[na [value|] ty] fields IH] in index |- *;
    cbn [template_extended_subst length TemplateBasicAst.decl_body]; now rewrite ?IH.
Qed.

Local Lemma read_extended_subst size fields index :
  template_extended_subst (read_telescope size 0 fields) index =
  map (K.map_free (K.name_index size) (template_assumptions fields + index))
    (template_extended_subst fields index).
Proof.
  induction fields as [|[na [value|] ty] fields IH] in index |- *; [reflexivity| |].
  all: cbn [read_telescope template_extended_subst map template_assumptions
    TemplateBasicAst.map_decl TemplateBasicAst.decl_body option_map].
  - rewrite IH, length_map, extended_subst_length, read_telescope_assumptions.
    f_equal.
    unfold shared_subst0, shared_subst, shared_lift, K.read_at, K.map_free_shared, syntax_equal.
    cbn [K.syntax].
    pose proof (map_free_subst_under (K.name_index size)
      (template_extended_subst fields index)
      (Ast.lift (template_assumptions fields + index) (length fields) value)
      (template_assumptions fields + index) 0) as substitution.
    cbn [Nat.add] in substitution.
    rewrite extended_subst_length in substitution.
    replace (length fields + (template_assumptions fields + index))
      with ((template_assumptions fields + index) + length fields)
      in substitution by lia.
    rewrite map_free_lift in substitution.
    now rewrite Nat.add_0_r.
  - rewrite IH. cbn [K.map_free K.map_free_step].
    rewrite (proj2 (Nat.ltb_lt index (S (template_assumptions fields) + index))) by lia.
    f_equal. replace (template_assumptions fields + S index)
      with (S (template_assumptions fields) + index) by lia.
    reflexivity.
Qed.

Local Lemma read_expand_lets size fields raw :
  template_expand_lets (read_telescope size 0 fields)
    (K.map_free (K.name_index size) (length fields) raw) =
  K.map_free (K.name_index size) (template_assumptions fields)
    (template_expand_lets fields raw).
Proof.
  unfold template_expand_lets.
  rewrite read_extended_subst, read_telescope_length, read_telescope_assumptions, Nat.add_0_r.
  unfold shared_subst0, shared_subst, shared_lift, syntax_equal.
  pose proof (map_free_subst_under (K.name_index size) (template_extended_subst fields 0)
    (Ast.lift (template_assumptions fields) (length fields) raw)
    (template_assumptions fields) 0) as substitution.
  cbn [Nat.add] in substitution. rewrite extended_subst_length in substitution.
  rewrite (Nat.add_comm (length fields)) in substitution.
  now rewrite map_free_lift in substitution.
Qed.

Local Lemma make_projections_length ci p receiver names count fields :
  length (template_make_projections ci p receiver names count fields) = template_assumptions fields.
Proof.
  induction fields as [|[na [value|] ty] fields IH];
    cbn [template_make_projections template_assumptions TemplateBasicAst.decl_body length];
    now rewrite ?IH.
Qed.

Local Lemma read_make_projections size ci p receiver names count fields :
  count = length names -> length fields <= count ->
  template_make_projections ci (Ast.map_predicate_k id (K.map_free (K.name_index size)) 0 p)
    (K.map_free (K.name_index size) 0 receiver) names count (read_telescope size 0 fields) =
  map (K.map_free (K.name_index size) 0) (template_make_projections ci p receiver names count fields).
Proof.
  intros names_count fits.
  induction fields as [|[na [value|] ty] fields IH]; [reflexivity| |].
  all: cbn [read_telescope template_make_projections TemplateBasicAst.map_decl
    TemplateBasicAst.decl_body TemplateBasicAst.decl_type option_map] in *.
  all: rewrite ?read_telescope_length, ?Nat.add_0_r, IH by (cbn [length] in fits; lia).
  - reflexivity.
  - cbn [K.read_at K.syntax]. unfold K.map_free_shared, syntax_equal.
    rewrite read_expand_lets.
    cbn [map K.map_free K.map_free_step].
    unfold Ast.map_predicate_k, Ast.map_predicate, Ast.map_branch, id.
    cbn [Ast.pcontext Ast.pparams Ast.puinst Ast.preturn Ast.pinvert Ast.bcontext Ast.bbody
      K.map_free K.map_free_step].
    cbn [length].
    match goal with
    | |- context [Nat.ltb ?selected ?depth] =>
      rewrite (proj2 (Nat.ltb_lt selected depth) ltac:(cbn [length] in fits; lia))
    end.
    f_equal. f_equal. f_equal.
    unfold shared_lift0, shared_lift, shared_subst0, shared_subst, syntax_equal.
    pose proof (map_free_lift (K.name_index size) (length (Ast.pcontext p))
      (Ast.subst0 (template_make_projections ci p receiver names count fields)
        (template_expand_lets fields ty)) 0) as lift.
    rewrite Nat.add_0_r in lift.
    rewrite Nat.add_0_r, lift.
    f_equal.
    symmetry.
    rewrite map_free_subst.
    now rewrite make_projections_length, Nat.add_0_r.
Qed.

(** The guard compares types under the original constructor telescope.
    Preparing it does not expose the proof scrutinee. *)
Definition singleton_guard size ci md body p receiver cd (br : Ast.branch Ast.term)
    : option (Ast.Env.context * Ast.term * Ast.term) :=
  match p.(Ast.pinvert) with
  | None => None
  | Some indices =>
      match case_motive_application size ci md body p indices receiver,
          case_branch_type size ci md body p cd 0 br.(Ast.bcontext) with
      | Some result, Some (fields, branch_type) =>
          Some (fields, shared_lift0 (length fields) result, branch_type)
      | _, _ => None
      end
  end.

Definition singleton_reduct ci p receiver cd (br : Ast.branch Ast.term) fields :
    option K.term :=
  let names := map TemplateBasicAst.decl_name cd.(Ast.Env.cstr_args) in
  let projections := template_make_projections ci p receiver names (length fields) fields in
  option_map (fun values => instantiate (map K.encode values) (K.encode br.(Ast.bbody)))
    (template_context_values fields (List.rev projections)).

Lemma singleton_guard_read size ci md body p receiver cd br :
  singleton_guard size ci md body
    (Ast.map_predicate_k id (K.map_free (K.name_index size)) 0 p)
    (K.map_free (K.name_index size) 0 receiver) cd br =
  match p.(Ast.pinvert) with
  | None => None
  | Some indices =>
      match template_motive_application ci md body p indices receiver,
          template_branch_application ci md body p cd 0 br.(Ast.bcontext) with
      | Some result, Some (fields, branch_type) =>
          Some (read_telescope size 0 fields,
            K.map_free (K.name_index size) (length fields) (shared_lift0 (length fields) result),
            K.map_free (K.name_index size) (length fields) branch_type)
      | _, _ => None
      end
  end.
Proof.
  unfold singleton_guard.
  change (Ast.pinvert (Ast.map_predicate_k id (K.map_free (K.name_index size)) 0 p)) with
    (option_map (map (K.map_free (K.name_index size) 0)) p.(Ast.pinvert)).
  destruct p.(Ast.pinvert) as [indices|]; [|reflexivity].
  cbn [option_map]. rewrite case_motive_application_read, case_branch_type_read.
  destruct (template_motive_application ci md body p indices receiver) as [result|]; [|reflexivity].
  destruct (template_branch_application ci md body p cd 0 br.(Ast.bcontext))
    as [[fields branch_type]|]; [|reflexivity].
  cbn [option_map]. rewrite read_telescope_length.
  pose proof (map_free_lift (K.name_index size) (length fields) result 0) as lifted.
  rewrite Nat.add_0_r in lifted.
  unfold shared_lift0, shared_lift, syntax_equal. now rewrite lifted.
Qed.

Lemma singleton_reduct_read size ci p receiver cd (br : Ast.branch Ast.term) fields :
  length fields = length cd.(Ast.Env.cstr_args) ->
  length fields = length br.(Ast.bcontext) ->
  singleton_reduct ci (Ast.map_predicate_k id (K.map_free (K.name_index size)) 0 p)
    (K.map_free (K.name_index size) 0 receiver) cd
    (Ast.map_branch (K.map_free (K.name_index size) (length br.(Ast.bcontext))) br)
    (read_telescope size 0 fields) =
  option_map (fun values => K.read size (Ast.subst0 values br.(Ast.bbody)))
    (template_context_values fields (List.rev (template_make_projections ci p receiver
      (map TemplateBasicAst.decl_name cd.(Ast.Env.cstr_args)) (length fields) fields))).
Proof.
  intros ctor_length branch_length.
  unfold singleton_reduct. rewrite read_telescope_length.
  rewrite (read_make_projections size ci p receiver
    (map TemplateBasicAst.decl_name cd.(Ast.Env.cstr_args)) (length fields) fields).
  2: now rewrite length_map.
  2: apply Nat.le_refl.
  rewrite <- List.map_rev, context_values_telescope.
  destruct (template_context_values fields
    (List.rev (template_make_projections ci p receiver
      (map TemplateBasicAst.decl_name cd.(Ast.Env.cstr_args)) (length fields) fields)))
    as [values|] eqn:built; [|reflexivity].
  pose proof (context_values_length _ _ _ built) as length_values.
  cbn [option_map Ast.map_branch Ast.bbody]. rewrite map_map.
  replace (map (fun raw => K.encode (K.map_free (K.name_index size) 0 raw)) values)
    with (map (K.read size) values) by reflexivity.
  rewrite <- branch_length, <- length_values.
  change (Some (instantiate (map (K.read size) values)
    (K.read_at size (length values) br.(Ast.bbody))) =
    Some (K.read size (Ast.subst0 values br.(Ast.bbody)))).
  now rewrite instantiate_read.
Qed.

Local Definition with_singleton {A} declarations (raw : Ast.term)
    (apply_rule : case_info -> Ast.predicate Ast.term -> Ast.term ->
      Ast.Env.mutual_inductive_body -> Ast.Env.one_inductive_body ->
      Ast.Env.constructor_body -> Ast.branch Ast.term -> option A) : option A :=
  match raw with
  | Ast.tCase ci p receiver [br] =>
      match template_inductive declarations ci.(ci_ind) with
      | Some (md, body) =>
          match body.(Ast.Env.ind_relevance), body.(Ast.Env.ind_kelim), body.(Ast.Env.ind_ctors) with
          | Irrelevant, IntoAny, [cd] =>
              if template_constructor_fields_are_proofs cd then apply_rule ci p receiver md body cd br
              else None
          | _, _, _ => None
          end
      | None => None
      end
  | _ => None
  end.

(** A singleton step delegates just its type guard to encoded comparison. *)
Definition contract_singleton declarations
    (compare : K.context -> K.term -> K.term -> partial (option bool))
    (locals : K.context) rel (subject : K.term) : partial (option K.term) :=
  match rel with
  | Irrelevant => p_ret None
  | Relevant =>
      match with_singleton declarations (K.syntax subject) (fun ci p receiver md body cd br =>
          option_map (fun '(fields, lhs, rhs) =>
            (fields, lhs, rhs, fun _ : unit => singleton_reduct ci p receiver cd br fields))
            (singleton_guard (length locals) ci md body p receiver cd br)) with
      | None => p_ret None
      | Some (fields, lhs, rhs, reduct) =>
          p_bind (compare (extend_telescope (length locals) fields locals)
            (K.open_binders (length locals) (length fields) (K.encode lhs))
            (K.open_binders (length locals) (length fields) (K.encode rhs))) (fun answer =>
          p_ret (match answer with
          | Some true =>
              match reduct tt with
              | Some target =>
                  if eqb_template_term (K.syntax subject) (K.syntax target) then None
                  else Some target
              | None => None
              end
          | _ => None
          end))
      end
  end.


Definition relevant_case declarations ci :=
  match template_inductive declarations ci.(ci_ind) with
  | Some (_, idecl) => ReflectEq.eqb idecl.(Ast.Env.ind_relevance) Relevant
  | None => false
  end.

(** Attempt guarded singleton contraction at the head demanded by a relevant
    case, keeping the surrounding predicate and branches intact. *)
Definition fix_argument_index defs index :=
  match template_fix_relevance defs index, nth_error defs index with
  | Some Relevant, Some selected => Some (TemplateBasicAst.rarg selected)
  | _, _ => None
  end.

Local Fixpoint selected_computation {A} (step : Ast.term -> partial A)
    (args : list Ast.term) (index : nat) : option (partial A) :=
  match args, index with
  | argument :: _, 0 => Some (step argument)
  | _ :: tail, S index => selected_computation step tail index
  | _, _ => None
  end.

Local Lemma selected_computation_lookup {A} (step : Ast.term -> partial A) args index :
  selected_computation step args index = option_map step (nth_error args index).
Proof.
  revert index. induction args; intros []; cbn; auto.
Qed.

Definition quotient_eliminator declarations universes name instance :=
  if template_quot_registered universes name then
    match template_lookup declarations name with
    | Some (Ast.Env.ConstantDecl cb) =>
        match Ast.Env.cst_quot cb with
        | Some MetaRocq.Common.Environment.QuotLift =>
            match TemplatePartial.template_quot_relevance cb instance 5 with
            | Some Relevant => Some 5
            | _ => None
            end
        | Some MetaRocq.Common.Environment.QuotInd =>
            match TemplatePartial.template_quot_relevance cb instance 4 with
            | Some Relevant => Some 4
            | _ => None
            end
        | _ => None
        end
    | _ => None
    end
  else None.

Local Definition singleton_selected_argument step head args (selected_index : option nat) :=
  match selected_index with
  | Some selected =>
      match selected_computation step args selected with
      | Some child =>
          p_bind child (fun next =>
            p_ret (option_map (fun next => K.encode (Ast.tApp head
              (firstn selected args ++ K.syntax next :: skipn (S selected) args))) next))
      | None => p_ret None
      end
  | None => p_ret None
  end.

Local Definition singleton_fix_argument step defs index args :=
  singleton_selected_argument step (Ast.tFix defs index) args (fix_argument_index defs index).

Local Definition singleton_quot_argument declarations universes step name instance args :=
  singleton_selected_argument step (Ast.tConst name instance) args
    (quotient_eliminator declarations universes name instance).

Definition singleton_function (head : Ast.term) : bool :=
  match head with
  | Ast.tCase _ _ _ _ | Ast.tProj _ _ => true
  | _ => false
  end.

Local Lemma singleton_function_read size (head : Ast.term) :
  singleton_function (K.syntax (K.read size head)) = singleton_function head.
Proof. now destruct head. Qed.

Fixpoint contract_singleton_receiver declarations universes compare locals (subject : Ast.term)
    : partial (option K.term) :=
  match subject with
  | Ast.tCase ci p receiver branches =>
      if relevant_case declarations ci then
        p_bind (contract_singleton_receiver declarations universes compare locals receiver)
          (fun next => p_ret (option_map (fun next =>
            K.encode (Ast.tCase ci p (K.syntax next) branches)) next))
      else contract_singleton declarations compare locals Relevant (K.encode subject)
  | Ast.tApp (Ast.tConst name instance) args =>
      singleton_quot_argument declarations universes
        (contract_singleton_receiver declarations universes compare locals) name instance args
  | Ast.tApp (Ast.tFix defs index) args =>
      singleton_fix_argument (contract_singleton_receiver declarations universes compare locals) defs index args
  | Ast.tApp head ((_ :: _) as args) =>
      if singleton_function head then
        p_bind (contract_singleton_receiver declarations universes compare locals head)
          (fun next => p_ret (option_map (fun next =>
            K.encode (Ast.mkApps (K.syntax next) args)) next))
      else p_ret None
  | Ast.tProj p receiver =>
      p_bind (contract_singleton_receiver declarations universes compare locals receiver)
        (fun next => p_ret (option_map (fun next =>
          K.encode (Ast.tProj p (K.syntax next))) next))
  | _ => contract_singleton declarations compare locals Relevant (K.encode subject)
  end.

Definition contract_singleton_in_head declarations universes compare locals rel (subject : K.term) :=
  match rel with
  | Irrelevant => p_ret None
  | Relevant => contract_singleton_receiver declarations universes compare locals (K.syntax subject)
  end.

Lemma contract_singleton_projection_observes declarations universes compare locals p receiver next :
  contract_singleton_in_head declarations universes compare locals Relevant receiver ↦ next ->
  contract_singleton_in_head declarations universes compare locals Relevant
    (K.encode (Ast.tProj p (K.syntax receiver))) ↦
    option_map (fun child => K.encode (Ast.tProj p (K.syntax child))) next.
Proof.
  destruct receiver as [receiver]. intro observed.
  cbn [contract_singleton_in_head K.syntax contract_singleton_receiver] in observed |- *.
  eapply hasdef_bind; [exact observed|apply hasdef_ret].
Qed.

Lemma contract_singleton_relevant_case_observes declarations universes compare locals ci p receiver branches next :
  relevant_case declarations ci = true ->
  contract_singleton_in_head declarations universes compare locals Relevant receiver ↦ next ->
  contract_singleton_in_head declarations universes compare locals Relevant
    (K.encode (Ast.tCase ci p (K.syntax receiver) branches)) ↦
    option_map (fun child => K.encode (Ast.tCase ci p (K.syntax child) branches)) next.
Proof.
  destruct receiver as [receiver]. intros relevant observed.
  cbn [contract_singleton_in_head K.syntax contract_singleton_receiver] in observed |- *.
  rewrite relevant.
  eapply hasdef_bind; [exact observed|apply hasdef_ret].
Qed.

Lemma contract_singleton_application_observes declarations universes compare locals head arg args next :
  singleton_function (K.syntax head) = true ->
  contract_singleton_in_head declarations universes compare locals Relevant head ↦ next ->
  contract_singleton_in_head declarations universes compare locals Relevant
    (K.encode (Ast.tApp (K.syntax head) (arg :: args))) ↦
    option_map (fun child => K.encode (Ast.mkApps (K.syntax child) (arg :: args))) next.
Proof.
  destruct head as [head]. intros eligible observed.
  destruct head; cbn [K.syntax singleton_function] in eligible; try discriminate.
  all: cbn [contract_singleton_in_head K.syntax] in observed |- *.
  all: cbn [contract_singleton_receiver singleton_function].
  all: eapply hasdef_bind; [exact observed|apply hasdef_ret].
Qed.

Local Lemma singleton_selected_argument_observes declarations universes compare locals
    head args index receiver next :
  nth_error args index = Some (K.syntax receiver) ->
  contract_singleton_in_head declarations universes compare locals Relevant receiver ↦ next ->
  singleton_selected_argument (contract_singleton_receiver declarations universes compare locals)
    head args (Some index) ↦
    option_map (fun child => K.encode (Ast.tApp head
      (firstn index args ++ K.syntax child :: skipn (S index) args))) next.
Proof.
  intros chosen observed.
  unfold singleton_selected_argument. rewrite selected_computation_lookup, chosen.
  cbn [option_map]. eapply hasdef_bind; [exact observed|apply hasdef_ret].
Qed.

Lemma contract_singleton_fix_argument_observes declarations universes compare locals
    defs index args selected receiver next :
  fix_argument_index defs index = Some selected ->
  nth_error args selected = Some (K.syntax receiver) ->
  contract_singleton_in_head declarations universes compare locals Relevant receiver ↦ next ->
  contract_singleton_in_head declarations universes compare locals Relevant
    (K.encode (Ast.tApp (Ast.tFix defs index) args)) ↦
    option_map (fun child => K.encode (Ast.tApp (Ast.tFix defs index)
      (firstn selected args ++ K.syntax child :: skipn (S selected) args))) next.
Proof.
  intros dispatch chosen observed.
  change (singleton_selected_argument (contract_singleton_receiver declarations universes compare locals)
    (Ast.tFix defs index) args (fix_argument_index defs index) ↦
    option_map (fun child => K.encode (Ast.tApp (Ast.tFix defs index)
      (firstn selected args ++ K.syntax child :: skipn (S selected) args))) next).
  rewrite dispatch. eapply singleton_selected_argument_observes; eassumption.
Qed.

Lemma contract_singleton_quot_argument_observes declarations universes compare locals
    name instance args selected receiver next :
  quotient_eliminator declarations universes name instance = Some selected ->
  nth_error args selected = Some (K.syntax receiver) ->
  contract_singleton_in_head declarations universes compare locals Relevant receiver ↦ next ->
  contract_singleton_in_head declarations universes compare locals Relevant
    (K.encode (Ast.tApp (Ast.tConst name instance) args)) ↦
    option_map (fun child => K.encode (Ast.tApp (Ast.tConst name instance)
      (firstn selected args ++ K.syntax child :: skipn (S selected) args))) next.
Proof.
  intros dispatch chosen observed.
  change (singleton_selected_argument (contract_singleton_receiver declarations universes compare locals)
    (Ast.tConst name instance) args (quotient_eliminator declarations universes name instance) ↦
    option_map (fun child => K.encode (Ast.tApp (Ast.tConst name instance)
      (firstn selected args ++ K.syntax child :: skipn (S selected) args))) next).
  rewrite dispatch. eapply singleton_selected_argument_observes; eassumption.
Qed.

(** A prepared guard retains the encoded comparison request and a suspended
    reconstruction of the surrounding term. *)
Record singleton_request := {
  singleton_locals : K.context;
  singleton_left : K.term;
  singleton_right : K.term;
  singleton_finish : unit -> option K.term;
}.

Definition execute_singleton_request
    (compare : K.context -> K.term -> K.term -> partial (option bool))
    (planned : option singleton_request) : partial (option K.term) :=
  match planned with
  | None => p_ret None
  | Some request =>
      p_bind (compare request.(singleton_locals) request.(singleton_left) request.(singleton_right))
        (fun answer =>
          p_ret (match answer with Some true => request.(singleton_finish) tt | _ => None end))
  end.

Local Definition singleton_root_request declarations locals (subject : K.term) :=
  with_singleton declarations (K.syntax subject) (fun ci p receiver md body cd br =>
    option_map (fun '(fields, lhs, rhs) =>
      {| singleton_locals := extend_telescope (length locals) fields locals;
         singleton_left := K.open_binders (length locals) (length fields) (K.encode lhs);
         singleton_right := K.open_binders (length locals) (length fields) (K.encode rhs);
         singleton_finish := fun _ =>
           match singleton_reduct ci p receiver cd br fields with
           | Some target =>
               if eqb_template_term (K.syntax subject) (K.syntax target) then None else Some target
           | None => None
           end |})
      (singleton_guard (length locals) ci md body p receiver cd br)).

Local Definition rebuild_singleton_request (rebuild : K.term -> K.term) request :=
  {| singleton_locals := request.(singleton_locals);
     singleton_left := request.(singleton_left);
     singleton_right := request.(singleton_right);
     singleton_finish := fun _ => option_map rebuild (request.(singleton_finish) tt) |}.

Local Fixpoint selected_request (plan : Ast.term -> option singleton_request)
    (args : list Ast.term) (index : nat) : option singleton_request :=
  match args, index with
  | argument :: _, 0 => plan argument
  | _ :: tail, S index => selected_request plan tail index
  | _, _ => None
  end.

Local Definition singleton_argument_request plan head args selected :=
  match selected with
  | Some index =>
      option_map (rebuild_singleton_request (fun next =>
        K.encode (Ast.tApp head (firstn index args ++ K.syntax next :: skipn (S index) args))))
        (selected_request plan args index)
  | None => None
  end.

Local Fixpoint singleton_receiver_request declarations universes locals (subject : Ast.term)
    : option singleton_request :=
  match subject with
  | Ast.tCase ci p receiver branches =>
      if relevant_case declarations ci then
        option_map (rebuild_singleton_request (fun next =>
          K.encode (Ast.tCase ci p (K.syntax next) branches)))
          (singleton_receiver_request declarations universes locals receiver)
      else singleton_root_request declarations locals (K.encode subject)
  | Ast.tApp (Ast.tConst name instance) args =>
      singleton_argument_request (singleton_receiver_request declarations universes locals)
        (Ast.tConst name instance) args (quotient_eliminator declarations universes name instance)
  | Ast.tApp (Ast.tFix defs index) args =>
      singleton_argument_request (singleton_receiver_request declarations universes locals)
        (Ast.tFix defs index) args (fix_argument_index defs index)
  | Ast.tApp head ((_ :: _) as args) =>
      if singleton_function head then
        option_map (rebuild_singleton_request (fun next => K.encode (Ast.mkApps (K.syntax next) args)))
          (singleton_receiver_request declarations universes locals head)
      else None
  | Ast.tProj p receiver =>
      option_map (rebuild_singleton_request (fun next => K.encode (Ast.tProj p (K.syntax next))))
        (singleton_receiver_request declarations universes locals receiver)
  | _ => singleton_root_request declarations locals (K.encode subject)
  end.

Definition prepare_singleton_request declarations universes locals rel (subject : K.term) :=
  match rel with
  | Irrelevant => None
  | Relevant => singleton_receiver_request declarations universes locals (K.syntax subject)
  end.

Local Lemma singleton_root_request_observes declarations compare locals subject result :
  execute_singleton_request compare (singleton_root_request declarations locals subject) ↦ result <->
  contract_singleton declarations compare locals Relevant subject ↦ result.
Proof.
  unfold singleton_root_request, contract_singleton.
  destruct subject as [subject].
  destruct subject as [| | | | | | | | | | | |ci p receiver branches| | | | | | | | | ? ? ?];
    try reflexivity.
  destruct branches as [|br [|br' branches]]; try reflexivity.
  unfold with_singleton; cbn [K.syntax].
  destruct (template_inductive declarations ci.(ci_ind)) as [[md body]|]; try reflexivity.
  destruct (Ast.Env.ind_relevance body), (Ast.Env.ind_kelim body),
    (Ast.Env.ind_ctors body) as [|cd [|cd' constructors]]; try reflexivity.
  destruct (template_constructor_fields_are_proofs cd); try reflexivity.
  destruct (singleton_guard (length locals) ci md body p receiver cd br)
    as [[[fields lhs] rhs]|]; reflexivity.
Qed.

Local Lemma observed_bind_map {A B} (m : partial A) (f : A -> B) result :
  p_bind m (fun value => p_ret (f value)) ↦ result <->
  exists value, m ↦ value /\ f value = result.
Proof.
  split.
  - intros observed. apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in observed
      as [value [observed returned]].
    exists value. split; [exact observed|].
    now apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
  - intros [value [observed <-]]. now eapply hasdef_bind, hasdef_ret.
Qed.

Local Lemma rebuild_singleton_request_observes compare plan rebuild result :
  execute_singleton_request compare (option_map (rebuild_singleton_request rebuild) plan) ↦ result <->
  p_bind (execute_singleton_request compare plan)
    (fun next => p_ret (option_map rebuild next)) ↦ result.
Proof.
  destruct plan as [[locals lhs rhs finish]|]; cbn [option_map execute_singleton_request
    rebuild_singleton_request singleton_locals singleton_left singleton_right singleton_finish].
  - rewrite !observed_bind_map.
    split.
    + intros [answer [observed <-]].
      eexists. split.
      * apply observed_bind_map. eauto.
      * destruct answer as [[|]|]; reflexivity.
    + intros [next [observed <-]].
      apply observed_bind_map in observed as [answer [observed <-]].
      exists answer. split; [exact observed|]. destruct answer as [[|]|]; reflexivity.
  - rewrite observed_bind_map. split.
    + intros observed. apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed.
      exists None. split; [apply hasdef_ret|exact observed].
    + intros [next [observed <-]]. apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed.
      subst next. apply hasdef_ret.
Qed.

Local Lemma singleton_argument_request_observes compare plan step head args selected :
  (forall n child, nth_error args n = Some child -> forall result,
    execute_singleton_request compare (plan child) ↦ result <-> step child ↦ result) ->
  forall result,
  execute_singleton_request compare (singleton_argument_request plan head args selected) ↦ result <->
  singleton_selected_argument step head args selected ↦ result.
Proof.
  intros IH result. unfold singleton_argument_request, singleton_selected_argument.
  destruct selected as [index|]; [|reflexivity].
  rewrite selected_computation_lookup.
  assert (planned : selected_request plan args index =
    match nth_error args index with Some child => plan child | None => None end).
  { clear IH. revert index. induction args; intros []; cbn; auto. }
  rewrite planned.
  destruct (nth_error args index) as [child|] eqn:found; [|reflexivity].
  cbn [option_map].
  rewrite rebuild_singleton_request_observes, !observed_bind_map.
  now setoid_rewrite (IH index child found).
Qed.

Theorem prepare_singleton_request_observes declarations universes compare locals rel subject result :
  execute_singleton_request compare (prepare_singleton_request declarations universes locals rel subject) ↦ result <->
  contract_singleton_in_head declarations universes compare locals rel subject ↦ result.
Proof.
  destruct rel; [|reflexivity].
  destruct subject as [subject]. cbn [prepare_singleton_request contract_singleton_in_head K.syntax].
  revert subject result.
  fix IH 1.
  intros subject result.
  destruct subject as [| | | | | | | |head args| | | |ci p receiver branches|pr receiver| | | | | | | |? ? ?];
    cbn [singleton_receiver_request contract_singleton_receiver];
    try apply singleton_root_request_observes.
  - assert (children : forall n child, nth_error args n = Some child -> forall returned,
      execute_singleton_request compare (singleton_receiver_request declarations universes locals child) ↦ returned <->
      contract_singleton_receiver declarations universes compare locals child ↦ returned).
    { induction args as [|arg args Hargs]; intros [|n] child found returned;
        cbn in found; try discriminate.
      - injection found as <-. apply IH.
      - exact (Hargs n child found returned). }
    assert (function : forall returned,
      execute_singleton_request compare (singleton_receiver_request declarations universes locals head) ↦ returned <->
      contract_singleton_receiver declarations universes compare locals head ↦ returned) by apply IH.
    destruct head; try (destruct args; reflexivity);
      cbn [singleton_receiver_request contract_singleton_receiver singleton_function
        singleton_fix_argument singleton_quot_argument].
    all: try solve [apply singleton_argument_request_observes; exact children].
    all: destruct args; [reflexivity|].
    all: rewrite rebuild_singleton_request_observes, !observed_bind_map; now setoid_rewrite function.
  - destruct (relevant_case declarations ci); [|apply singleton_root_request_observes].
    rewrite rebuild_singleton_request_observes, !observed_bind_map. now setoid_rewrite (IH receiver).
  - rewrite rebuild_singleton_request_observes, !observed_bind_map. now setoid_rewrite (IH receiver).
Qed.

Local Definition raw_singleton_plan declarations raw :=
  with_singleton declarations raw (fun ci p receiver md body cd br =>
      match p.(Ast.pinvert) with
      | None => None
      | Some indices =>
          match template_motive_application ci md body p indices receiver,
              template_branch_application ci md body p cd 0 br.(Ast.bcontext) with
          | Some result, Some (fields, branch_type) =>
              Some (fields, shared_lift0 (length fields) result, branch_type, ci, p, receiver, cd, br)
          | _, _ => None
          end
      end).

(** A declaration prefix can rule out singleton elimination by metadata alone. *)
Definition no_singleton_guards declarations : Prop :=
  forall ind md body cd,
    template_inductive declarations ind = Some (md, body) ->
    body.(Ast.Env.ind_relevance) = Irrelevant ->
    body.(Ast.Env.ind_kelim) = IntoAny ->
    body.(Ast.Env.ind_ctors) = [cd] ->
    template_constructor_fields_are_proofs cd = false.

Local Lemma with_singleton_disabled {A} declarations raw
    (rule : case_info -> Ast.predicate Ast.term -> Ast.term ->
      Ast.Env.mutual_inductive_body -> Ast.Env.one_inductive_body ->
      Ast.Env.constructor_body -> Ast.branch Ast.term -> option A) :
  no_singleton_guards declarations ->
  with_singleton declarations raw rule = None.
Proof.
  intros disabled. destruct raw as [| | | | | | | | | | | |ci p receiver branches| | | | | | | | | ? ? ?];
    try reflexivity.
  destruct branches as [|br [|br' branches]]; try reflexivity.
  cbn [with_singleton].
  destruct (template_inductive declarations ci.(ci_ind)) as [[md body]|] eqn:declared; try reflexivity.
  destruct (Ast.Env.ind_relevance body) eqn:relevance, (Ast.Env.ind_kelim body) eqn:elimination,
    (Ast.Env.ind_ctors body) as [|cd [|cd' constructors]] eqn:constructors_eq; try reflexivity.
  now rewrite (disabled _ _ _ _ declared relevance elimination constructors_eq).
Qed.

Local Lemma singleton_argument_request_disabled plan head args selected :
  (forall n child, nth_error args n = Some child -> plan child = None) ->
  singleton_argument_request plan head args selected = None.
Proof.
  intros disabled. unfold singleton_argument_request.
  destruct selected as [index|]; [|reflexivity].
  assert (planned : selected_request plan args index =
    match nth_error args index with Some child => plan child | None => None end).
  { clear disabled. revert index. induction args; intros []; cbn; auto. }
  rewrite planned. destruct (nth_error args index) as [child|] eqn:looked; [|reflexivity].
  now rewrite (disabled _ _ looked).
Qed.

Lemma prepare_singleton_request_disabled declarations universes locals rel subject :
  no_singleton_guards declarations ->
  prepare_singleton_request declarations universes locals rel subject = None.
Proof.
  intros disabled. destruct rel; [|reflexivity].
  destruct subject as [subject]. cbn [prepare_singleton_request K.syntax].
  revert subject. fix IH 1. intros subject.
  destruct subject as [| | | | | | | |head args| | | |ci p receiver branches|pr receiver| | | | | | | |? ? ?];
    cbn [singleton_receiver_request];
    try (unfold singleton_root_request; now rewrite with_singleton_disabled).
  - assert (children : forall n child, nth_error args n = Some child ->
      singleton_receiver_request declarations universes locals child = None).
    { induction args as [|arg args Hargs]; intros [|n] child found; cbn in found; try discriminate.
      - injection found as <-. apply IH.
      - exact (Hargs n child found). }
    assert (function : singleton_receiver_request declarations universes locals head = None) by apply IH.
    destruct head; try (destruct args; reflexivity);
      cbn [singleton_receiver_request singleton_function].
    all: try solve [apply singleton_argument_request_disabled; exact children].
    all: destruct args; try reflexivity; try (unfold singleton_root_request; now rewrite with_singleton_disabled); cbn [singleton_receiver_request] in function; now rewrite function.
  - destruct (relevant_case declarations ci);
      [now rewrite (IH receiver)|unfold singleton_root_request; now rewrite with_singleton_disabled].
  - now rewrite (IH receiver).
Qed.

Local Definition raw_singleton_step declarations compare (raw_context : Ast.Env.context) raw
    : partial (option K.term) :=
  let size := length raw_context in
  match raw_singleton_plan declarations raw with
  | None => p_ret None
  | Some (fields, lhs, rhs, ci, p, receiver, cd, br) =>
      let extended := fields ++ raw_context in
      p_bind (compare (K.read_context extended)
        (K.read (length extended) lhs) (K.read (length extended) rhs)) (fun answer =>
      p_ret (match answer with
      | Some true =>
          match singleton_reduct ci (Ast.map_predicate_k id (K.map_free (K.name_index size)) 0 p)
              (K.map_free (K.name_index size) 0 receiver) cd
              (Ast.map_branch (K.map_free (K.name_index size) (length br.(Ast.bcontext))) br)
              (read_telescope size 0 fields) with
          | Some target =>
              if eqb_template_term (K.syntax (K.read size raw)) (K.syntax target) then None
              else Some target
          | None => None
          end
      | _ => None
      end))
  end.

Local Lemma contract_singleton_read declarations compare raw_context raw :
  contract_singleton declarations compare (K.read_context raw_context) Relevant
    (K.read (length raw_context) raw) = raw_singleton_step declarations compare raw_context raw.
Proof.
  unfold contract_singleton, raw_singleton_step, raw_singleton_plan, with_singleton.
  rewrite K.read_context_length.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default A|ind n|? ? ?];
    try reflexivity.
  destruct branches as [|br [|br' brs]]; try reflexivity.
  cbn [K.read K.read_at K.map_free_shared syntax_equal K.syntax K.map_free K.map_free_step map].
  destruct (template_inductive declarations (ci_ind ci)) as [[md body]|]; [|reflexivity].
  destruct body.(Ast.Env.ind_relevance), body.(Ast.Env.ind_kelim),
    body.(Ast.Env.ind_ctors) as [|cd [|cd' cds]]; try reflexivity.
  destruct (template_constructor_fields_are_proofs cd); [|reflexivity].
  rewrite Nat.add_0_r.
  rewrite singleton_guard_read.
  destruct p.(Ast.pinvert) as [indices|]; [|reflexivity].
  destruct (template_motive_application ci md body p indices c) as [ty|]; [|reflexivity].
  cbn [Ast.map_branch Ast.bcontext].
  destruct (template_branch_application ci md body p cd 0 br.(Ast.bcontext))
    as [[fields branch_type]|]; [|reflexivity].
  cbn [option_map]. rewrite extend_telescope_read, read_telescope_length, length_app.
  change (K.encode (K.map_free (K.name_index (length raw_context)) (length fields)
    (shared_lift0 (length fields) ty))) with
    (K.read_at (length raw_context) (length fields) (shared_lift0 (length fields) ty)).
  change (K.encode (K.map_free (K.name_index (length raw_context)) (length fields) branch_type)) with
    (K.read_at (length raw_context) (length fields) branch_type).
  now rewrite !K.open_binders_read.
Qed.

Definition case_branch size ind inst md cd params args (branch : Ast.branch Ast.term) :=
  match case_fields size ind inst md cd params branch.(Ast.bcontext) with
  | Some fields =>
      option_map (fun values => instantiate (map K.encode values) (K.encode branch.(Ast.bbody)))
        (template_context_values fields args)
  | None => None
  end.

Lemma case_branch_read size ind inst md cd params args (branch : Ast.branch Ast.term) :
  case_branch size ind inst md cd
    (map (K.map_free (K.name_index size) 0) params)
    (map (K.map_free (K.name_index size) 0) args)
    (Ast.map_branch (K.map_free (K.name_index size) (length branch.(Ast.bcontext))) branch) =
  match template_fields_context ind inst md cd params branch.(Ast.bcontext) with
  | Some fields => option_map (fun values => K.read size (Ast.subst0 values branch.(Ast.bbody)))
      (template_context_values fields args)
  | None => None
  end.
Proof.
  unfold case_branch. destruct branch as [names body]. cbn [Ast.map_branch Ast.bcontext Ast.bbody].
  erewrite case_fields_read.
  destruct (template_fields_context ind inst md cd params names) as [fields|]
    eqn:prepared; [|reflexivity].
  cbn [option_map]. rewrite context_values_telescope.
  destruct (template_context_values fields args) as [values|] eqn:computed; [|reflexivity].
  cbn [option_map]. rewrite map_map.
  pose proof (context_values_length _ _ _ computed) as count.
  assert (names_count : length fields = length names).
  { unfold template_fields_context in prepared.
    destruct (template_parameter_values md inst params); [|discriminate].
    exact (proj1 (context_names_length _ _ _ prepared)). }
  rewrite <- names_count, <- count.
  exact (f_equal Some (instantiate_read size values body)).
Qed.

(** Only a relevant case on an exposed constructor is considered here.
    The original constructor and branch metadata select the field telescope. *)
Local Definition with_constructor_branch {A} declarations universes ci inst
    (receiver : Ast.term) (branches : list (Ast.branch Ast.term))
    (reduce : Ast.Env.mutual_inductive_body -> Ast.Env.constructor_body ->
      list Ast.term -> Ast.branch Ast.term -> option A) : option A :=
  match template_inductive declarations ci.(ci_ind), AstUtils.decompose_app receiver with
  | Some (md, idecl), (Ast.tConstruct ind index actual, args) =>
      match idecl.(Ast.Env.ind_relevance) with
      | Irrelevant => None
      | Relevant =>
          if ReflectEq.eqb ind ci.(ci_ind) then
            match template_masked_compare universes ind actual inst with
            | Some true =>
                match nth_error idecl.(Ast.Env.ind_ctors) index, nth_error branches index with
                | Some ctor, Some branch => reduce md ctor (skipn ci.(ci_npar) args) branch
                | _, _ => None
                end
            | _ => None
            end
          else None
      end
  | _, _ => None
  end.

Definition contract_case declarations universes size relevance (subject : K.term) :=
  match relevance with
  | Irrelevant => None
  | Relevant =>
      match K.syntax subject with
      | Ast.tCase ci predicate receiver branches =>
          with_constructor_branch declarations universes ci predicate.(Ast.puinst) receiver branches
            (fun md ctor args branch => case_branch size ci.(ci_ind) predicate.(Ast.puinst)
              md ctor predicate.(Ast.pparams) args branch)
      | _ => None
      end
  end.

Local Definition raw_case_contract declarations universes (subject : Ast.term) :=
  match subject with
  | Ast.tCase ci predicate receiver branches =>
      with_constructor_branch declarations universes ci predicate.(Ast.puinst) receiver branches
        (fun md ctor args branch =>
          match template_fields_context ci.(ci_ind) predicate.(Ast.puinst)
            md ctor predicate.(Ast.pparams) branch.(Ast.bcontext) with
          | Some fields => option_map (fun values => Ast.subst0 values branch.(Ast.bbody))
              (template_context_values fields args)
          | None => None
          end)
  | _ => None
  end.

Lemma map_free_decompose f depth receiver :
  AstUtils.decompose_app (K.map_free f depth receiver) =
  let '(head, args) := AstUtils.decompose_app receiver in
  (K.map_free f depth head, map (K.map_free f depth) args).
Proof. now destruct receiver. Qed.

Lemma contract_case_read declarations universes size r subject :
  contract_case declarations universes size r (K.read size subject) =
  match r with
  | Relevant => option_map (K.read size) (raw_case_contract declarations universes subject)
  | Irrelevant => None
  end.
Proof.
  destruct r; [|reflexivity].
  destruct subject as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci predicate receiver branches|p c|defs n|defs n|w|x|str|u array default A|ind n|? ? ?];
    try reflexivity.
  cbn [contract_case raw_case_contract K.read K.read_at K.syntax K.map_free_shared syntax_equal
    K.map_free K.map_free_step].
  unfold Ast.map_predicate_k. cbn [Ast.puinst Ast.pparams id].
  unfold with_constructor_branch.
  change (id (Ast.puinst predicate)) with (Ast.puinst predicate).
  rewrite map_free_decompose.
  destruct (template_inductive declarations (ci_ind ci)) as [[md idecl]|]; [|reflexivity].
  destruct (AstUtils.decompose_app receiver) as [head arguments].
  destruct head as [i|name|key xs|s|t kind A|na A B|na A b|na v A b|nested xs
    |kn u|ind u|ind n u|info p c brs|p c|defs n|defs n|w|x|str|u array default A|ind n|? ? ?];
    try reflexivity.
  cbn [K.map_free K.map_free_step].
  destruct (Ast.Env.ind_relevance idecl); [|reflexivity].
  destruct (ReflectEq.eqb ind (ci_ind ci)); [|reflexivity].
  destruct (template_masked_compare universes ind u (Ast.puinst predicate))
    as [[|]|]; try reflexivity.
  rewrite nth_error_map.
  destruct (nth_error (Ast.Env.ind_ctors idecl) n) as [ctor|];
    destruct (nth_error branches n) as [branch|]; try reflexivity.
  cbn [option_map]. rewrite skipn_map, Nat.add_0_r.
  rewrite case_branch_read.
  destruct (template_fields_context (ci_ind ci) (Ast.puinst predicate) md ctor
    (Ast.pparams predicate) (Ast.bcontext branch)) as [fields|]; [|reflexivity].
  now destruct (template_context_values fields (skipn (ci_npar ci) arguments)).
Qed.

(** Replay an encoded case contraction after exposing its relevant receiver. *)
Lemma contract_case_replays declarations universes
    {model : TemplateConversionVerdicts.TemplateConversionLocalModel.template_local_model declarations universes}
    Γ ci predicate source receiver branches residual :
  (forall value,
    TemplateConversionVerdicts.TemplateConversionLocalModel.template_local_call
      (template_local_model := model) (request_whnf Γ receiver) (Some value) ->
    TemplateConversionVerdicts.TemplateConversionLocalModel.template_local_call
      (template_local_model := model) (request_whnf Γ source) (Some value)) ->
  contract_case declarations universes (length Γ) Relevant
    (K.read (length Γ) (Ast.tCase ci predicate receiver branches)) = Some residual ->
  exists head, residual = K.read (length Γ) head /\
    forall answer,
      TemplateConversionVerdicts.TemplateConversionLocalModel.template_local_call
        (template_local_model := model) (request_whnf Γ head) (Some answer) ->
      TemplateConversionVerdicts.TemplateConversionLocalModel.template_local_call
        (template_local_model := model) (request_whnf Γ (Ast.tCase ci predicate source branches)) (Some answer).
Proof.
  intros replay_receiver observed. rewrite contract_case_read in observed.
  cbn [raw_case_contract] in observed. unfold with_constructor_branch in observed.
  destruct (template_inductive declarations ci.(ci_ind)) as [[md id]|] eqn:declared; [|discriminate].
  destruct (AstUtils.decompose_app receiver) as [head args] eqn:decomposed.
  destruct head as [i|name|key xs|s|t kind A|na A B|na A b|na v A b|nested xs
    |kn u|ind u|ind n u|ci' p' c' bs|p c|defs n|defs n|w|x|str|u values default A|ind n|? ? ?];
    try discriminate observed.
  destruct (Ast.Env.ind_relevance id) eqn:relevant; [|discriminate].
  destruct (ReflectEq.eqb ind ci.(ci_ind)) eqn:family; [|discriminate].
  destruct (template_masked_compare universes ind u (Ast.puinst predicate))
    as [[|]|] eqn:instance_eq; try discriminate.
  destruct (nth_error (Ast.Env.ind_ctors id) n) as [ctor|] eqn:ctor_eq;
    destruct (nth_error branches n) as [branch|] eqn:branch_eq; try discriminate.
  destruct (template_fields_context ci.(ci_ind) (Ast.puinst predicate) md ctor
    (Ast.pparams predicate) (Ast.bcontext branch)) as [fields|] eqn:prepared; [|discriminate].
  destruct (template_context_values fields (skipn ci.(ci_npar) args)) as [values|]
    eqn:materialized; [|discriminate].
  cbn [option_map] in observed. injection observed as <-.
  exists (Ast.subst0 values branch.(Ast.bbody)). split; [reflexivity|].
  intros answer reduced.
  apply TemplateConversionPartialProofs.TemplateConversionPartialReduction.template_generic_whnf_case.
  unfold TemplatePartial.p_case_step.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
  rewrite declared, relevant.
  eapply (TemplateConversionPartialProofs.TemplateConversionPartialGraph.template_generic_bind
    declarations universes (model := model) _ _ (Ast.mkApps (Ast.tConstruct ind n u) args)).
  - apply (TemplateConversionPartialProofs.TemplateConversionPartialGraph.template_generic_head
      declarations universes (model := model)).
    apply replay_receiver.
    destruct receiver; cbn [AstUtils.decompose_app] in decomposed; try discriminate;
      inversion decomposed; subst.
    + eapply (TemplateConversionPartialProofs.TemplateConversionPartialGraph.template_generic_whnf_application
        declarations universes (model := model) _ _ _ _ [] (Ast.tConstruct ind n u)).
      * apply TemplateConversionPartialProofs.TemplateConversionPartialReduction.template_generic_whnf_leaf.
        exact I.
      * reflexivity.
      * apply TemplateConversionVerdicts.TemplateConversionLocalModel.template_local_ret.
    + exact (TemplateConversionPartialProofs.TemplateConversionPartialReduction.template_generic_whnf_leaf
        declarations universes (model := model) Γ (Ast.tConstruct ind n u) I).
  - rewrite AstUtils.decompose_app_mkApps by reflexivity.
    cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
    rewrite family, instance_eq, branch_eq, ctor_eq, prepared, materialized.
    unfold shared_subst0, shared_subst, syntax_equal.
    apply TemplateConversionPartialProofs.TemplateConversionPartialGraph.template_generic_head.
    exact reduced.
Qed.

(** Quotient eliminators inspect the registered declarations and the marked
    argument's relevance before looking for a constructor. *)
Local Definition quotient_contraction declarations matched args :=
  match nth_error args matched with
  | Some receiver =>
      match TemplatePartial.p_quot_mk_spine declarations receiver, nth_error args 3 with
      | Some payload, Some handler =>
          Some (Ast.mkApps handler (payload :: skipn (S matched) args))
      | _, _ => None
      end
  | None => None
  end.

Local Definition raw_quot_contract declarations universes (raw : Ast.term) :=
  match raw with
  | Ast.tApp (Ast.tConst name instance) args =>
      match quotient_eliminator declarations universes name instance with
      | Some matched => quotient_contraction declarations matched args
      | None => None
      end
  | _ => None
  end.

Definition contract_quot declarations universes r (subject : K.term) :=
  match r with
  | Irrelevant => None
  | Relevant => option_map K.encode (raw_quot_contract declarations universes (K.syntax subject))
  end.

Local Lemma quotient_payload_map_free declarations f raw :
  TemplatePartial.p_quot_mk_spine declarations (K.map_free f 0 raw) =
  option_map (K.map_free f 0) (TemplatePartial.p_quot_mk_spine declarations raw).
Proof.
  unfold TemplatePartial.p_quot_mk_spine.
  rewrite map_free_decompose.
  destruct (AstUtils.decompose_app raw) as [head args].
  destruct head as [i|name|key xs|s|t kind A|na A B|na A b|na v A b|nested xs
    |kn inst|ind inst|ind n inst|ci predicate receiver branches|p c|defs n|defs n|w|x|str|u array default A|ind n|? ? ?];
    try reflexivity.
  destruct args as [|ty [|rel [|payload [|extra args]]]]; try reflexivity.
  cbn [K.map_free K.map_free_step map].
  destruct (template_lookup declarations kn) as [[cb|md]|]; try reflexivity.
  destruct (Ast.Env.cst_quot cb) as [kind|]; try reflexivity.
  now destruct kind.
Qed.

Lemma contract_quot_read declarations universes size r raw :
  contract_quot declarations universes r (K.read size raw) =
  match r with
  | Relevant => option_map (K.read size) (raw_quot_contract declarations universes raw)
  | Irrelevant => None
  end.
Proof.
  destruct r; [|reflexivity].
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci predicate receiver branches|p c|defs n|defs n|w|x|str|u array default A|ind n|? ? ?];
    try reflexivity.
  destruct head as [i|name|key xs|s|t kind A|na A B|na A b|na v A b|nested xs
    |kn inst|ind inst|ind n inst|ci predicate receiver branches|p c|defs n|defs n|w|x|str|u array default A|ind n|? ? ?];
    try reflexivity.
  cbn [contract_quot raw_quot_contract K.read K.read_at K.syntax K.map_free_shared syntax_equal
    K.map_free K.map_free_step].
  destruct (quotient_eliminator declarations universes kn inst) as [matched|]; [|reflexivity].
  unfold quotient_contraction. rewrite !nth_error_map.
  destruct (nth_error args matched) as [receiver|]; [|reflexivity].
  cbn [option_map]. rewrite quotient_payload_map_free.
  destruct (TemplatePartial.p_quot_mk_spine declarations receiver) as [payload|]; [|reflexivity].
  destruct (nth_error args 3) as [handler|]; [|reflexivity].
  cbn [option_map]. rewrite skipn_map. unfold K.read, K.read_at, K.map_free_shared, syntax_equal.
  rewrite map_free_mkApps. reflexivity.
Qed.

Lemma map_free_beta_spine f args : forall newest older body,
  K.map_free f 0 (TemplateBetaSpine.beta_spine newest older body args) =
  TemplateBetaSpine.beta_spine (K.map_free f 0 newest) (map (K.map_free f 0) older)
    (K.map_free f (S (length older)) body) (map (K.map_free f 0) args).
Proof.
  assert (subst_agrees : forall newest older body,
    K.map_free f 0 (shared_subst0 (newest :: older) body) =
    shared_subst0 (K.map_free f 0 newest :: map (K.map_free f 0) older)
      (K.map_free f (S (length older)) body)).
  { intros newest older body.
    pose proof (map_free_subst f (newest :: older) body 0) as same.
    rewrite Nat.add_0_r in same. exact same. }
  induction args as [|a args IH]; intros newest older body.
  - apply subst_agrees.
  - assert (ordinary : forall raw,
      K.map_free f 0
        (match shared_subst0 (newest :: older) raw with
         | Ast.tLambda _ _ inner => TemplateBetaSpine.beta_spine a [] inner args
         | reduct => Ast.mkApps reduct (a :: args)
         end) =
      match shared_subst0 (K.map_free f 0 newest :: map (K.map_free f 0) older)
        (K.map_free f (S (length older)) raw) with
      | Ast.tLambda _ _ inner =>
          TemplateBetaSpine.beta_spine (K.map_free f 0 a) [] inner (map (K.map_free f 0) args)
      | reduct => Ast.mkApps reduct (map (K.map_free f 0) (a :: args))
      end).
    { intros raw. rewrite <- subst_agrees.
      destruct (shared_subst0 (newest :: older) raw);
        try solve [rewrite map_free_mkApps; reflexivity].
      apply (IH a []). }
    destruct body; try apply ordinary.
    cbn [TemplateBetaSpine.beta_spine K.map_free K.map_free_step map].
    rewrite IH.
    pose proof (map_free_subst f [] newest 0) as normalized.
    cbn [map length] in *.
    change (K.map_free f 0 (shared_subst0 [] newest) =
      shared_subst0 [] (K.map_free f 0 newest)) in normalized.
    now rewrite normalized.
Qed.

Local Definition projection_cofix projection receiver : option Ast.term :=
  match AstUtils.decompose_app receiver with
  | (Ast.tCoFix defs index, args) =>
      option_map (fun '(_, body) => Ast.tProj projection (Ast.mkApps (K.syntax body) args))
        (unfold_recursive true defs index)
  | _ => None
  end.

Local Definition raw_projection_cofix projection receiver : option Ast.term :=
  match AstUtils.decompose_app receiver with
  | (Ast.tCoFix defs index, args) =>
      option_map (fun '(_, body) => Ast.tProj projection (Ast.mkApps body args))
        (template_unfold true defs index)
  | _ => None
  end.

Local Lemma projection_cofix_read size projection receiver :
  projection_cofix projection (K.map_free (K.name_index size) 0 receiver) =
  option_map (K.map_free (K.name_index size) 0) (raw_projection_cofix projection receiver).
Proof.
  unfold projection_cofix, raw_projection_cofix. rewrite map_free_decompose.
  destruct (AstUtils.decompose_app receiver) as [head args].
  destruct head; try reflexivity.
  cbn [K.map_free K.map_free_step]. rewrite Nat.add_0_r.
  change (option_map (fun '(_, body) => Ast.tProj projection
    (Ast.mkApps (K.syntax body) (map (K.map_free (K.name_index size) 0) args)))
    (unfold_recursive true (read_block size mfix) idx) =
    option_map (K.map_free (K.name_index size) 0)
      (option_map (fun '(_, body) => Ast.tProj projection (Ast.mkApps body args))
        (template_unfold true mfix idx))).
  rewrite unfold_recursive_read.
  destruct (template_unfold true mfix idx) as [[rarg body]|]; [|reflexivity].
  cbn [option_map K.read K.read_at K.syntax K.map_free_shared syntax_equal].
  change (Some (Ast.tProj projection (Ast.mkApps (K.map_free (K.name_index size) 0 body)
    (map (K.map_free (K.name_index size) 0) args))) =
    Some (Ast.tProj projection (K.map_free (K.name_index size) 0 (Ast.mkApps body args)))).
  now rewrite map_free_mkApps.
Qed.

Local Definition projection_step projection receiver :=
  match TemplateDeltaHeights.projection_field projection receiver with
  | Some field => Some field
  | None => projection_cofix projection receiver
  end.

Local Definition raw_projection_step projection receiver :=
  match TemplateDeltaHeights.projection_field projection receiver with
  | Some field => Some field
  | None => raw_projection_cofix projection receiver
  end.

(** One head contraction. The caller
    supplies the relevance of the carrier before the term is inspected. *)
Definition contract_head (r : relevance) (subject : K.term) : option K.term :=
  match r with
  | Irrelevant => None
  | Relevant =>
      match K.syntax subject with
      | Ast.tApp (Ast.tLambda _ _ body) (arg :: rest) =>
          Some (K.encode (TemplateBetaSpine.beta_spine arg [] body rest))
      | Ast.tLetIn _ value _ body =>
          Some (instantiate [K.encode value] (K.encode body))
      | Ast.tCast body _ _ => Some (K.encode body)
      | Ast.tProj projection receiver =>
          option_map K.encode (projection_step projection receiver)
      | Ast.tNat ind value => Some (K.encode (Ast.native_nat_constructor ind value))
      | Ast.tStr _ _ expansion => Some (K.encode expansion)
      | _ => None
      end
  end.

Local Definition constructor_head (raw : Ast.term) : bool :=
  let '(head, args) := AstUtils.decompose_app raw in
  match head with
  | Ast.tConstruct _ _ _ => match args with [] => negb (Ast.isApp raw) | _ :: _ => true end
  | _ => false
  end.

Local Definition fix_contraction defs index args :=
  match template_fix_relevance defs index, nth_error defs index with
  | Some Relevant, Some selected =>
      match nth_error args selected.(TemplateBasicAst.rarg) with
      | Some argument =>
          if constructor_head argument then
            option_map (fun '(_, body) => Ast.mkApps (K.syntax body) args)
              (unfold_recursive false defs index)
          else None
      | None => None
      end
  | _, _ => None
  end.

(** A constructor argument enables an encoded fixpoint contraction. The
    selected binder must be relevant before the argument is examined. *)
Definition contract_fix r (subject : K.term) : option K.term :=
  match r with
  | Irrelevant => None
  | Relevant =>
      match K.syntax subject with
      | Ast.tApp (Ast.tFix defs index) args => option_map K.encode (fix_contraction defs index args)
      | _ => None
      end
  end.

Local Lemma telescope_binder_map_free f raw : forall n depth,
  template_telescope_binder n (K.map_free f depth raw) = template_telescope_binder n raw.
Proof.
  induction raw; intros binder_index depth; try reflexivity.
  - destruct binder_index; cbn [template_telescope_binder K.map_free K.map_free_step]; try reflexivity.
    apply IHraw2.
  - cbn [template_telescope_binder K.map_free K.map_free_step]. apply IHraw3.
Qed.

Local Lemma fix_relevance_read size defs index :
  template_fix_relevance (read_block size defs) index = template_fix_relevance defs index.
Proof.
  unfold template_fix_relevance, read_block.
  rewrite nth_error_map. destruct (nth_error defs index) as [[na ty body arg]|]; try reflexivity.
  change (option_map binder_relevance
    (template_telescope_binder arg (K.map_free (K.name_index size) 0 ty)) =
    option_map binder_relevance (template_telescope_binder arg ty)).
  now rewrite telescope_binder_map_free.
Qed.

Local Lemma constructor_head_map_free f depth raw :
  constructor_head (K.map_free f depth raw) = constructor_head raw.
Proof.
  unfold constructor_head. rewrite map_free_decompose.
  destruct (AstUtils.decompose_app raw) as [head args].
  destruct head; try reflexivity. destruct args; now destruct raw.
Qed.

Local Lemma fix_contraction_read size defs index args :
  fix_contraction (read_block size defs) index (map (K.map_free (K.name_index size) 0) args) =
  option_map (K.map_free (K.name_index size) 0) (fix_contraction defs index args).
Proof.
  unfold fix_contraction. rewrite fix_relevance_read.
  unfold read_block at 1. rewrite nth_error_map.
  destruct (template_fix_relevance defs index) as [[|]|], (nth_error defs index) as [[na ty body arg]|];
    try reflexivity.
  cbn [option_map TemplateBasicAst.map_def TemplateBasicAst.rarg]. rewrite nth_error_map.
  destruct (nth_error args arg) as [argument|]; [|reflexivity].
  cbn [option_map]. rewrite constructor_head_map_free.
  destruct (constructor_head argument); [|reflexivity].
  rewrite unfold_recursive_read.
  unfold unfold_recursive.
  destruct (template_unfold false defs index) as [[rarg reduced]|]; [|reflexivity].
  cbn [option_map K.syntax]. now rewrite map_free_mkApps.
Qed.

Theorem contract_fix_read size r raw :
  contract_fix r (K.read size raw) =
  option_map (K.read size) (option_map K.syntax (contract_fix r (K.encode raw))).
Proof.
  destruct r; [|reflexivity].
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default A|ind n|? ? ?];
    try reflexivity.
  destruct head as [i|name|key xs|s|t kind A|na A B|na A b|na v A b|fn xs
    |kn u|ind u|ind n u|ci p c branches|p c|defs index|defs index|w|x|str|u values default A|ind n|? ? ?];
    try reflexivity.
  assert (encoded_block :
    K.map_free (K.name_index size) 0 (Ast.tFix defs index) =
    Ast.tFix (read_block size defs) index).
  { cbn [K.map_free K.map_free_step]. now rewrite Nat.add_0_r. }
  change (contract_fix Relevant
    (K.encode (Ast.tApp (K.map_free (K.name_index size) 0 (Ast.tFix defs index))
      (map (K.map_free (K.name_index size) 0) args))) =
    option_map (K.read size) (option_map K.syntax (contract_fix Relevant
      (K.encode (Ast.tApp (Ast.tFix defs index) args))))).
  rewrite encoded_block. cbn [contract_fix K.syntax].
  rewrite fix_contraction_read. destruct (fix_contraction defs index args); reflexivity.
Qed.

Lemma fix_argument_read size defs index :
  fix_argument_index (read_block size defs) index = fix_argument_index defs index.
Proof.
  unfold fix_argument_index. rewrite fix_relevance_read.
  unfold read_block. rewrite nth_error_map.
  now destruct (nth_error defs index).
Qed.

(** Replay a fixpoint contraction after the demanded argument exposes a constructor. *)
Lemma contract_fix_argument_replays declarations universes
    {model : TemplateConversionVerdicts.TemplateConversionLocalModel.template_local_model declarations universes}
    Γ defs index args slot original exposed reduced :
  fix_argument_index defs index = Some slot ->
  nth_error args slot = Some original ->
  (forall answer, TemplateConversionVerdicts.TemplateConversionLocalModel.template_local_call
    (request_whnf Γ exposed) (Some answer) ->
    TemplateConversionVerdicts.TemplateConversionLocalModel.template_local_call
    (request_whnf Γ original) (Some answer)) ->
  contract_fix Relevant (K.read (length Γ) (Ast.tApp (Ast.tFix defs index)
    (firstn slot args ++ exposed :: skipn (S slot) args))) = Some reduced ->
  exists head, reduced = K.read (length Γ) head /\
    forall answer,
      TemplateConversionVerdicts.TemplateConversionLocalModel.template_local_call
        (request_whnf Γ head) (Some answer) ->
      TemplateConversionVerdicts.TemplateConversionLocalModel.template_local_call
        (request_whnf Γ (Ast.tApp (Ast.tFix defs index) args)) (Some answer).
Proof.
  intros position original_at replay. rewrite contract_fix_read.
  cbn [contract_fix K.syntax].
  unfold fix_contraction.
  destruct (template_fix_relevance defs index) as [[|]|] eqn:relevance; try discriminate.
  destruct (nth_error defs index) as [def|] eqn:selected; [|discriminate].
  unfold fix_argument_index in position. rewrite relevance, selected in position.
  injection position as <-.
  set (arg_index := TemplateBasicAst.rarg def) in *.
  set (replaced := firstn arg_index args ++ exposed :: skipn (S arg_index) args).
  assert (bound : arg_index < length args) by (apply nth_error_Some; congruence).
  assert (selected_exposed : nth_error replaced arg_index = Some exposed).
  { unfold replaced.
    assert (prefix : length (firstn arg_index args) = arg_index).
    { rewrite length_firstn. apply Nat.min_l. lia. }
    rewrite nth_error_app2 by (rewrite prefix; lia).
    now rewrite prefix, Nat.sub_diag. }
  rewrite selected_exposed.
  rename exposed into arg.
  unfold constructor_head.
  destruct (AstUtils.decompose_app arg) as [constructor fields] eqn:arg_shape.
  destruct constructor; try discriminate.
  unfold unfold_recursive.
  assert (unfolded : template_unfold false defs index =
      Some (TemplateBasicAst.rarg def,
        TemplateSyntaxSharing.shared_subst0 (template_recursive_subst false defs)
          (TemplateBasicAst.dbody def))).
  { unfold template_unfold. now rewrite selected. }
  rewrite unfolded.
  set (body := TemplateSyntaxSharing.shared_subst0 (template_recursive_subst false defs)
    (TemplateBasicAst.dbody def)) in *.
  destruct (match fields with [] => negb (Ast.isApp arg) | _ :: _ => true end)
    eqn:valid_shape; cbn [option_map K.syntax]; try discriminate.
  intros found. injection found as <-.
  exists (Ast.mkApps body replaced). split; [reflexivity|].
  intros answer continued.
  eapply (TemplateConversionPartialProofs.TemplateConversionPartialGraph.template_generic_whnf_application
    declarations universes (model := model) _ _ _ _ [] (Ast.tFix defs index)).
  - apply TemplateConversionPartialProofs.TemplateConversionPartialReduction.template_generic_whnf_leaf.
    exact I.
  - reflexivity.
  - cbn [app].
    eapply (TemplateConversionPartialProofs.TemplateConversionPartialReduction.template_generic_application_fix
      declarations universes (model := model) Γ defs index args arg_index body original arg _ _ _ fields);
      try eassumption.
    + apply replay. destruct arg; cbn [AstUtils.decompose_app] in arg_shape; try discriminate;
        inversion arg_shape; subst.
      * destruct fields as [|field fields]; [discriminate valid_shape|].
        eapply (TemplateConversionPartialProofs.TemplateConversionPartialGraph.template_generic_whnf_application
          declarations universes (model := model) _ _ _ _ [] (Ast.tConstruct ind idx u)).
        -- apply TemplateConversionPartialProofs.TemplateConversionPartialReduction.template_generic_whnf_leaf. exact I.
        -- reflexivity.
        -- apply TemplateConversionVerdicts.TemplateConversionLocalModel.template_local_ret.
      * apply TemplateConversionPartialProofs.TemplateConversionPartialReduction.template_generic_whnf_leaf.
        exact I.
Qed.

Local Lemma projection_field_map_free f depth projection receiver :
  TemplateDeltaHeights.projection_field projection (K.map_free f depth receiver) =
  option_map (K.map_free f depth) (TemplateDeltaHeights.projection_field projection receiver).
Proof.
  destruct receiver; try reflexivity.
  - destruct receiver; try reflexivity.
    destruct idx; [|reflexivity].
    unfold TemplateDeltaHeights.projection_field, AstUtils.decompose_app.
    cbn [K.map_free K.map_free_step].
    destruct (ReflectEq.eqb ind (proj_ind projection)); [apply nth_error_map|reflexivity].
  - destruct idx; [|reflexivity].
    unfold TemplateDeltaHeights.projection_field, AstUtils.decompose_app.
    cbn [K.map_free K.map_free_step].
    destruct (ReflectEq.eqb ind (proj_ind projection)); [|reflexivity].
    now destruct (proj_npars projection + proj_arg projection).
Qed.

Local Definition raw_head_contract raw :=
  match raw with
  | Ast.tApp (Ast.tLambda _ _ body) (arg :: rest) =>
      Some (TemplateBetaSpine.beta_spine arg [] body rest)
  | Ast.tLetIn _ value _ body => Some (Ast.subst0 [value] body)
  | Ast.tCast body _ _ => Some body
  | Ast.tProj projection receiver => raw_projection_step projection receiver
  | Ast.tNat ind value => Some (Ast.native_nat_constructor ind value)
  | Ast.tStr _ _ expansion => Some expansion
  | _ => None
  end.

Lemma contract_head_read size r raw :
  contract_head r (K.read size raw) =
  match r with
  | Relevant => option_map (K.read size) (raw_head_contract raw)
  | Irrelevant => None
  end.
Proof.
  destruct r; [|reflexivity].
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u array default A|ind n|? ? ?];
    try reflexivity.
  - change (Some (instantiate (map (K.read size) [v]) (K.read_at size 1 b)) =
      Some (K.read size (Ast.subst0 [v] b))).
    now rewrite instantiate_read.
  - destruct head; try reflexivity. destruct args as [|arg rest]; [reflexivity|].
    change (Some (K.encode (TemplateBetaSpine.beta_spine (K.map_free (K.name_index size) 0 arg) []
      (K.map_free (K.name_index size) 1 head2) (map (K.map_free (K.name_index size) 0) rest))) =
      Some (K.encode (K.map_free (K.name_index size) 0 (TemplateBetaSpine.beta_spine arg [] head2 rest)))).
    now rewrite (map_free_beta_spine (K.name_index size) rest arg [] head2).
  - change (option_map K.encode
        (projection_step p (K.map_free (K.name_index size) 0 c)) =
      option_map (K.read size) (raw_projection_step p c)).
    unfold projection_step, raw_projection_step. rewrite projection_field_map_free.
    destruct (TemplateDeltaHeights.projection_field p c); [reflexivity|].
    rewrite projection_cofix_read. now destruct (raw_projection_cofix p c).
  - change (Some (K.encode (Ast.native_nat_constructor ind n)) =
      Some (K.read size (Ast.native_nat_constructor ind n))).
    unfold Ast.native_nat_constructor. destruct (NatLit.pred_view n); reflexivity.
Qed.

(** Replay projection contraction after exposing the receiver. This includes
    unfolding a cofixpoint underneath the projection. *)
Lemma contract_projection_replays declarations universes
    {model : TemplateConversionVerdicts.TemplateConversionLocalModel.template_local_model declarations universes}
    Γ projection source receiver residual :
  (forall value,
    TemplateConversionVerdicts.TemplateConversionLocalModel.template_local_call
      (template_local_model := model) (request_whnf Γ receiver) (Some value) ->
    TemplateConversionVerdicts.TemplateConversionLocalModel.template_local_call
      (template_local_model := model) (request_whnf Γ source) (Some value)) ->
  contract_head Relevant (K.read (length Γ) (Ast.tProj projection receiver)) = Some residual ->
  exists head, residual = K.read (length Γ) head /\
    forall answer,
      TemplateConversionVerdicts.TemplateConversionLocalModel.template_local_call
        (template_local_model := model) (request_whnf Γ head) (Some answer) ->
      TemplateConversionVerdicts.TemplateConversionLocalModel.template_local_call
        (template_local_model := model) (request_whnf Γ (Ast.tProj projection source)) (Some answer).
Proof.
  intros replay observed. rewrite contract_head_read in observed.
  cbn [raw_head_contract] in observed.
  destruct (raw_projection_step projection receiver) as [head|] eqn:contracted;
    [|discriminate observed].
  injection observed as <-. exists head. split; [reflexivity|].
  intros answer execution.
  unfold raw_projection_step, TemplateDeltaHeights.projection_field, raw_projection_cofix in contracted.
  destruct (AstUtils.decompose_app receiver) as [root args] eqn:spine.
  eapply (TemplateConversionPartialProofs.TemplateConversionPartialGraph.template_generic_whnf_projection
    declarations universes (model := model) Γ projection source (Ast.mkApps root args)).
  - apply replay.
    destruct root; try discriminate contracted.
    all: destruct receiver; cbn [AstUtils.decompose_app] in spine; try discriminate;
      inversion spine; subst.
    all: try solve [apply TemplateConversionPartialProofs.TemplateConversionPartialReduction.template_generic_whnf_leaf; exact I].
    all: eapply TemplateConversionPartialProofs.TemplateConversionPartialGraph.template_generic_whnf_application;
      [apply TemplateConversionPartialProofs.TemplateConversionPartialReduction.template_generic_whnf_leaf; exact I
      |reflexivity
      |apply TemplateConversionVerdicts.TemplateConversionLocalModel.template_local_ret].
  - unfold TemplatePartial.p_projection_step.
    rewrite AstUtils.decompose_app_mkApps by (destruct root; try discriminate contracted; reflexivity).
    destruct root; try discriminate contracted.
    + destruct idx; [|discriminate contracted].
      destruct (ReflectEq.eqb ind (proj_ind projection)); [|discriminate contracted].
      destruct (nth_error args (proj_npars projection + proj_arg projection)) as [field|];
        [|discriminate contracted].
      injection contracted as <-.
      apply TemplateConversionPartialProofs.TemplateConversionPartialGraph.template_generic_head.
      exact execution.
    + destruct (template_unfold true mfix idx) as [[rarg body]|]; [|discriminate contracted].
      injection contracted as <-.
      apply TemplateConversionPartialProofs.TemplateConversionPartialGraph.template_generic_head.
      exact execution.
Qed.

(** A local definition is already stored in the names of its tail.
    Its body can therefore be returned directly. *)
Definition contract_local (locals : K.context) (r : relevance) (subject : K.term) : option K.term :=
  match r with
  | Irrelevant => None
  | Relevant =>
      match K.syntax subject with
      | Ast.tRel name =>
          match K.lookup locals name with
          | Some declaration =>
              match (TemplateBasicAst.decl_name declaration).(binder_relevance) with
              | Relevant => TemplateBasicAst.decl_body declaration
              | Irrelevant => None
              end
          | None => None
          end
      | _ => None
      end
  end.

Section ReadContextInsertion.
Context (original : Ast.Env.context) (extra opened : K.context).
Local Abbreviation prefix := (K.read_context original).
Local Abbreviation relocate := (K.weaken (length prefix) (length extra)).
Local Abbreviation shifted := (K.weaken_name (length prefix) (length extra)).
Local Abbreviation inserted :=
  (K.insert_context prefix extra opened).
Hypothesis scoped : forall i d,
  nth_error original i = Some d ->
  Ast.closedn (length original - S i) (TemplateBasicAst.decl_type d) = true /\
  (forall b, TemplateBasicAst.decl_body d = Some b ->
    Ast.closedn (length original - S i) b = true).

Lemma contract_inserted_local name r :
  contract_local inserted r (K.encode (Ast.tRel (shifted name))) =
  option_map relocate (contract_local (opened ++ prefix) r (K.encode (Ast.tRel name))).
Proof.
  destruct r; [|reflexivity].
  change ((match K.lookup inserted (shifted name) with
    | Some d => match binder_relevance (TemplateBasicAst.decl_name d) with
      | Relevant => TemplateBasicAst.decl_body d
      | Irrelevant => None
      end
    | None => None
    end) = option_map relocate (contract_local (opened ++ prefix) Relevant
      (K.encode (Ast.tRel name)))).
  rewrite (K.lookup_inserted_read_context original extra opened scoped name).
  unfold contract_local. cbn [K.syntax].
  destruct (K.lookup (opened ++ prefix) name) as [[na body ty]|] eqn:found;
    cbn [option_map TemplateBasicAst.map_decl TemplateBasicAst.decl_name TemplateBasicAst.decl_body].
  - repeat destruct binder_relevance; reflexivity.
  - reflexivity.
Qed.
End ReadContextInsertion.

Lemma contract_local_read (raw : Ast.Env.context) index declaration body :
  nth_error raw index = Some declaration ->
  TemplateBasicAst.decl_body declaration = Some body ->
  (TemplateBasicAst.decl_name declaration).(binder_relevance) = Relevant ->
  Ast.closedn (length raw - S index) body = true ->
  contract_local (K.read_context raw) Relevant (K.read (length raw) (Ast.tRel index)) =
    Some (K.read (length raw) (Ast.lift (S index) 0 body)).
Proof.
  intros selected defined relevant scoped.
  rewrite K.read_rel.
  cbn [contract_local K.syntax]. rewrite K.lookup_read_context, selected.
  cbn [option_map TemplateBasicAst.map_decl TemplateBasicAst.decl_name
    TemplateBasicAst.decl_body].
  rewrite defined, relevant. cbn [option_map].
  assert (size : length raw = S index + (length raw - S index)).
  { assert (index < length raw) by (apply nth_error_Some; congruence). lia. }
  rewrite size at 2. now rewrite K.read_weaken.
Qed.

(** A delta step obtains a global body through the declaration interface.
    Pending arguments already use local names and remain in that encoding. *)
Local Fixpoint unfold_constant_head (body : kername -> Instance.t -> option Ast.term)
    (subject : Ast.term) : option Ast.term :=
  match subject with
  | Ast.tConst kn u => body kn u
  | Ast.tApp head args =>
      option_map (fun head' => Ast.mkApps head' args) (unfold_constant_head body head)
  | _ => None
  end.

Local Definition global_body declarations (unfolds : kername -> bool) kn u :=
  if unfolds kn then
    match template_lookup declarations kn with
    | Some (Ast.Env.ConstantDecl declaration) =>
        match declaration.(Ast.Env.cst_relevance) with
        | Relevant => option_map (shared_instance u) declaration.(Ast.Env.cst_body)
        | Irrelevant => None
        end
    | _ => None
    end
  else None.

Definition contract_global declarations unfolds size (r : relevance) (subject : K.term) : option K.term :=
  match r with
  | Irrelevant => None
  | Relevant =>
      option_map K.encode
        (unfold_constant_head
          (fun kn u => option_map (fun t => K.syntax (K.read size t))
            (global_body declarations unfolds kn u)) (K.syntax subject))
  end.

Local Lemma unfold_constant_head_read f body raw :
  unfold_constant_head (fun kn u => option_map (K.map_free f 0) (body kn u))
    (K.map_free f 0 raw) =
  option_map (K.map_free f 0) (unfold_constant_head body raw).
Proof.
  induction raw; cbn [K.map_free K.map_free_step unfold_constant_head]; try reflexivity.
  rewrite IHraw. destruct (unfold_constant_head body raw); [|reflexivity].
  cbn [option_map]. now rewrite map_free_mkApps.
Qed.

Local Lemma unfold_constant_head_selected declarations unfolds raw next :
  unfold_constant_head (global_body declarations unfolds) raw = Some next ->
  TemplateDeltaHeights.unfold_head declarations raw = Some next.
Proof.
  revert next. induction raw; intros next stepped;
    cbn [unfold_constant_head TemplateDeltaHeights.unfold_head] in *; try discriminate.
  - destruct (unfold_constant_head (global_body declarations unfolds) raw)
      eqn:head; [|discriminate].
    now rewrite (IHraw _ eq_refl).
  - unfold global_body in stepped.
    destruct (unfolds _); [|discriminate].
    destruct (template_lookup declarations _) as [[decl|]|]; try discriminate.
    destruct decl.(Ast.Env.cst_relevance); [exact stepped|discriminate].
Qed.

Lemma contract_global_read declarations unfolds size raw :
  contract_global declarations unfolds size Relevant (K.read size raw) =
    option_map (K.read size) (unfold_constant_head (global_body declarations unfolds) raw).
Proof.
  unfold contract_global, K.read, K.read_at. cbn [K.syntax].
  change (option_map K.encode
    (unfold_constant_head (fun kn u => option_map (K.map_free (K.name_index size) 0)
      (global_body declarations unfolds kn u)) (K.map_free (K.name_index size) 0 raw)) = option_map (fun t => K.encode (K.map_free (K.name_index size) 0 t)) (unfold_constant_head (global_body declarations unfolds) raw)).
  rewrite unfold_constant_head_read.
  now destruct (unfold_constant_head (global_body declarations unfolds) raw).
Qed.

(** Stop at the first unsupported head, or when the contraction budget is
    exhausted. Either way the result is a reachable residual. *)
Definition contract_root declarations unfolds (locals : K.context) r subject :=
  match contract_head r subject with
  | Some next => Some next
  | None =>
      match contract_local locals r subject with
      | Some next => Some next
      | None => contract_global declarations unfolds (length locals) r subject
      end
  end.

(** After a root misses, expose the atomic head of a canonical spine.
    Its arguments remain encoded and are carried through unchanged. *)
Local Definition step_spine (step : Ast.term -> option K.term) head (args : list Ast.term) :=
  match args with
  | [] => None
  | _ :: _ =>
      if Ast.isApp head then None
      else option_map (fun residual => K.encode (Ast.mkApps (K.syntax residual) args)) (step head)
  end.

Definition contract_spine declarations unfolds locals r subject :=
  match r, K.syntax subject with
  | Relevant, Ast.tApp head args =>
      step_spine (fun head => contract_root declarations unfolds locals r (K.encode head)) head args
  | _, _ => None
  end.

Definition contract_application declarations unfolds locals r subject :=
  match contract_root declarations unfolds locals r subject with
  | Some next => Some next
  | None => contract_spine declarations unfolds locals r subject
  end.

Local Definition contract_redex declarations universes unfolds (locals : K.context) r subject :=
  match contract_application declarations unfolds locals r subject with
  | Some next => Some next
  | None =>
      match contract_fix r subject with
      | Some next => Some next
      | None =>
          match contract_quot declarations universes r subject with
          | Some next => Some next
          | None => contract_case declarations universes (length locals) r subject
          end
      end
  end.

Local Fixpoint step_argument (step : Ast.term -> option K.term) (args : list Ast.term)
    (index : nat) : option (list Ast.term) :=
  match args, index with
  | argument :: rest, 0 =>
      option_map (fun next => K.syntax next :: rest) (step argument)
  | argument :: rest, S index =>
      option_map (cons argument) (step_argument step rest index)
  | _, _ => None
  end.

Local Definition step_selected_argument step head args selected :=
  match selected with
  | Some index => option_map (fun args => K.encode (Ast.tApp head args))
      (step_argument step args index)
  | None => None
  end.

Local Definition step_fix_argument step defs index args :=
  step_selected_argument step (Ast.tFix defs index) args (fix_argument_index defs index).

Local Definition step_quot_argument declarations universes step name instance args :=
  step_selected_argument step (Ast.tConst name instance) args
    (quotient_eliminator declarations universes name instance).

Local Lemma step_argument_lookup step args index :
  step_argument step args index =
    match nth_error args index with
    | Some argument => option_map (fun next =>
        firstn index args ++ K.syntax next :: skipn (S index) args) (step argument)
    | None => None
    end.
Proof.
  revert index. induction args as [|argument rest IH]; intros [|index]; cbn; try reflexivity.
  rewrite IH. destruct (nth_error rest index); [|reflexivity].
  now destruct (step t).
Qed.

Fixpoint contract_step declarations universes unfolds locals (depth : nat) r subject :=
  match r with
  | Irrelevant => None
  | Relevant =>
      match contract_redex declarations universes unfolds locals Relevant subject with
      | Some next => Some next
      | None =>
          match depth, K.syntax subject with
          | S depth, Ast.tApp (Ast.tFix defs index) args =>
              step_fix_argument (fun argument =>
                contract_step declarations universes unfolds locals depth Relevant (K.encode argument))
                defs index args
          | S depth, Ast.tApp (Ast.tConst name instance) args =>
              step_quot_argument declarations universes (fun argument =>
                contract_step declarations universes unfolds locals depth Relevant (K.encode argument))
                name instance args
          | S depth, Ast.tApp head args =>
              step_spine (fun head =>
                contract_step declarations universes unfolds locals depth Relevant (K.encode head))
                head args
          | S depth, Ast.tProj projection receiver =>
              option_map (fun next => K.encode (Ast.tProj projection (K.syntax next)))
                (contract_step declarations universes unfolds locals depth Relevant (K.encode receiver))
          | S depth, Ast.tCase ci predicate receiver branches =>
              if relevant_case declarations ci then
                option_map (fun next => K.encode (Ast.tCase ci predicate (K.syntax next) branches))
                  (contract_step declarations universes unfolds locals depth Relevant (K.encode receiver))
              else None
          | _, _ => None
          end
      end
  end.

Fixpoint contract_heads declarations universes unfolds locals (fuel : nat) (r : relevance) (subject : K.term) : K.term :=
  match fuel with
  | O => subject
  | S fuel =>
      match contract_step declarations universes unfolds locals fuel r subject with
      | Some next => contract_heads declarations universes unfolds locals fuel r next
      | None => subject
      end
  end.

(** Receiver descent visits syntax structurally. The head-reduction loop
    below uses the partial fixpoint graph for successive reducts. *)
Local Fixpoint step_receivers declarations universes unfolds locals (raw : Ast.term) :=
  match contract_redex declarations universes unfolds locals Relevant (K.encode raw) with
  | Some next => Some next
  | None =>
      match raw with
      | Ast.tApp (Ast.tFix defs index) args =>
          step_fix_argument (step_receivers declarations universes unfolds locals) defs index args
      | Ast.tApp (Ast.tConst name instance) args =>
          step_quot_argument declarations universes
            (step_receivers declarations universes unfolds locals) name instance args
      | Ast.tApp head args =>
          step_spine (step_receivers declarations universes unfolds locals) head args
      | Ast.tProj projection receiver =>
          option_map (fun next => K.encode (Ast.tProj projection (K.syntax next)))
            (step_receivers declarations universes unfolds locals receiver)
      | Ast.tCase ci predicate receiver branches =>
          if relevant_case declarations ci then
            option_map (fun next => K.encode (Ast.tCase ci predicate (K.syntax next) branches))
              (step_receivers declarations universes unfolds locals receiver)
          else None
      | _ => None
      end
  end.

Definition head_step declarations universes unfolds locals r subject :=
  match r with
  | Irrelevant => None
  | Relevant => step_receivers declarations universes unfolds locals (K.syntax subject)
  end.

Local Fixpoint receiver_depth (raw : Ast.term) : nat :=
  match raw with
  | Ast.tApp (Ast.tFix _ _ | Ast.tConst _ _) args =>
      S (fold_right (fun arg depth => Nat.max (receiver_depth arg) depth) 0 args)
  | Ast.tApp head _ | Ast.tProj _ head => S (receiver_depth head)
  | Ast.tCase _ _ receiver _ => S (receiver_depth receiver)
  | _ => O
  end.

Local Lemma step_receivers_agrees declarations universes unfolds locals raw : forall depth,
  receiver_depth raw <= depth ->
  step_receivers declarations universes unfolds locals raw =
  contract_step declarations universes unfolds locals depth Relevant (K.encode raw).
Proof.
  revert raw. fix IH 1. intros raw depth bounded.
  destruct raw as
    [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p raw brs|p raw|defs n|defs n|w|x|str|u values default A|ind n|? ? ?];
    destruct depth as [|depth]; cbn [step_receivers contract_step K.syntax] in *; try reflexivity.
  all: cbn [receiver_depth] in bounded; try lia.
  1: exfalso; destruct head; cbn [receiver_depth] in bounded; lia.
  1: pose proof (IH head depth) as head_agrees;
    destruct head; cbn [receiver_depth] in bounded.
  all: try (
    lazymatch goal with
    | |- context [step_spine _ ?head ?arguments] =>
      destruct (contract_redex declarations universes unfolds locals Relevant
        (K.encode (Ast.tApp head arguments))) eqn:redex;
      [reflexivity|];
      unfold step_spine;
      destruct arguments as [|arg rest]; [reflexivity|];
      cbn [Ast.isApp];
      try rewrite (head_agrees ltac:(cbn [receiver_depth]; lia));
      reflexivity
    end).
  - destruct (contract_redex declarations universes unfolds locals Relevant
        (K.encode (Ast.tApp (Ast.tConst c u) args))); [reflexivity|].
    unfold step_quot_argument, step_selected_argument.
    destruct (quotient_eliminator declarations universes c u) as [selected|]; [|reflexivity].
    apply f_equal. revert selected bounded. induction args as [|argument rest IHargs];
      intros [|selected] bounded; cbn [step_argument]; try reflexivity.
    + rewrite (IH argument depth ltac:(cbn in bounded; lia)). reflexivity.
    + rewrite IHargs; [reflexivity|cbn in bounded; lia].
  - destruct (contract_redex declarations universes unfolds locals Relevant
        (K.encode (Ast.tApp (Ast.tFix mfix idx) args))); [reflexivity|].
    unfold step_fix_argument, step_selected_argument.
    destruct (fix_argument_index mfix idx) as [selected|]; [|reflexivity].
    apply f_equal. revert selected bounded. induction args as [|argument rest IHargs];
      intros [|selected] bounded; cbn [step_argument]; try reflexivity.
    + rewrite (IH argument depth ltac:(cbn in bounded; lia)). reflexivity.
    + rewrite IHargs; [reflexivity|cbn in bounded; lia].
  - destruct (contract_redex declarations universes unfolds locals Relevant (K.encode (Ast.tCase ci p raw brs)));
      [reflexivity|].
    destruct (relevant_case declarations ci); [|reflexivity].
    now rewrite (IH raw depth ltac:(lia)).
  - destruct (contract_redex declarations universes unfolds locals Relevant (K.encode (Ast.tProj p raw)));
      [reflexivity|].
    now rewrite (IH raw depth ltac:(lia)).
Qed.

Section HeadReduction.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison) (unfolds : kername -> bool)
  (locals : K.context) (r : relevance).

Local Abbreviation step := (head_step declarations universes unfolds locals r).

Local Definition head_body (subject : K.term) : orec K.term (fun _ => K.term) K.term :=
  match step subject with
  | Some next => o_rec next o_ret
  | None => o_ret subject
  end.

Definition reduce_head := computational_pfix head_body.

Inductive head_execution : K.term -> K.term -> Prop :=
| head_stable subject : step subject = None -> head_execution subject subject
| head_advance subject next residual : step subject = Some next ->
    head_execution next residual -> head_execution subject residual.

Local Lemma head_graph_execution (subject result : K.term) :
  graph head_body subject result -> head_execution subject result.
Proof.
  assert (run : forall a tree answer, @orec_graph _ _ head_body a tree answer ->
    forall current, head_body current = tree -> head_execution current answer).
  { intros a tree answer execution. induction execution; intros current same;
      unfold head_body in same; destruct (step current) eqn:reduced; try discriminate same.
    - injection same as ->. now apply head_stable.
    - injection same as inputs continuation. subst x k.
      apply orec_graph_returns in execution2.
      apply orec_returns_ret_inv in execution2. subst w.
      eapply head_advance; [exact reduced|]. apply IHexecution1. reflexivity. }
  intro execution. exact (run _ _ _ execution subject eq_refl).
Qed.

Local Lemma head_execution_graph (subject result : K.term) :
  head_execution subject result -> graph head_body subject result.
Proof.
  induction 1 as [subject stable|subject next residual advanced execution IH].
  - change (@orec_graph _ _ head_body subject
      (match step subject with Some next => o_rec next o_ret | None => o_ret subject end)
      subject).
    rewrite stable. constructor.
  - change (@orec_graph _ _ head_body subject
      (match step subject with Some next => o_rec next o_ret | None => o_ret subject end)
      residual).
    rewrite advanced. econstructor; [exact IH|constructor].
Qed.

Theorem reduce_head_execution subject result :
  reduce_head subject ↦ result <-> head_execution subject result.
Proof.
  split.
  - intro observed. apply head_graph_execution.
    exact (proj2 (computational_pfix_graph_iff head_body subject result) observed).
  - intro execution. apply (proj1 (computational_pfix_graph_iff head_body subject result)).
    now apply head_execution_graph.
Qed.

Theorem reduce_head_stable subject result :
  reduce_head subject ↦ result -> step result = None.
Proof.
  intro computed. apply reduce_head_execution in computed.
  induction computed; assumption.
Qed.

(** Accessibility of successful steps suffices for a defined result.
    The caller can establish this from the normalization certificate. *)
Theorem reduce_head_defined subject :
  Acc (fun next current => step current = Some next) subject ->
  defined (reduce_head subject).
Proof.
  intro accessible.
  assert (finished : exists residual, head_execution subject residual).
  { induction accessible as [current smaller IH].
    destruct (step current) as [next|] eqn:reduced.
    - destruct (IH next eq_refl) as [residual execution].
      exists residual. eapply head_advance; eassumption.
    - exists current. now apply head_stable. }
  destruct finished as [residual execution].
  exact (proj1 (proj2 (reduce_head_execution subject residual) execution)).
Qed.

End HeadReduction.

(** Evidence of conversion from identical residuals. A false result means
    this comparison produced no certificate. *)
Definition compare_heads declarations universes unfolds locals fuel r (left right : K.term) : bool :=
  match r with
  | Irrelevant => false
  | Relevant =>
      eqb_template_term (K.syntax left) (K.syntax right) ||
      eqb_template_term (K.syntax (contract_heads declarations universes unfolds locals fuel r left))
        (K.syntax (contract_heads declarations universes unfolds locals fuel r right))
  end.

(** Compare stable encoded heads, with a cheap exact comparison before reduction.
    False means that this test did not produce a conversion certificate. *)
Definition compare_head_residuals declarations universes unfolds locals
    (s : sort) (left right : K.term) : partial bool :=
  if Sort.is_sprop s then p_ret true
  else if eqb_template_term (K.syntax left) (K.syntax right) then p_ret true
  else
    p_bind (reduce_head declarations universes unfolds locals Relevant left) (fun lhs =>
    p_bind (reduce_head declarations universes unfolds locals Relevant right) (fun rhs =>
    p_ret (eqb_template_term (K.syntax lhs) (K.syntax rhs)))).

Theorem compare_head_residuals_defined declarations universes unfolds locals s left right :
  let step := head_step declarations universes unfolds locals Relevant in
  Acc (fun next current => step current = Some next) left ->
  Acc (fun next current => step current = Some next) right ->
  defined (compare_head_residuals declarations universes unfolds locals s left right).
Proof.
  cbn zeta. intros left_accessible right_accessible.
  unfold compare_head_residuals. destruct (Sort.is_sprop s); [constructor|].
  destruct (eqb_template_term (K.syntax left) (K.syntax right)); [constructor|].
  cbn [p_bind].
  exists (reduce_head_defined _ _ _ _ _ _ left_accessible).
  exists (reduce_head_defined _ _ _ _ _ _ right_accessible). constructor.
Qed.

(** A sorted SProp carrier is enough for proof irrelevance. No
    comparison or reduction of either proof is needed. *)
Definition compare_at_sort declarations universes unfolds locals fuel (s : sort) (left right : K.term) : bool :=
  if Sort.is_sprop s then true
  else compare_heads declarations universes unfolds locals fuel Relevant left right.

(** Relevance is determined by binder and declaration metadata. Keep
    bound binder marks separately from the immutable free declarations. *)
Local Definition declaration_relevance {T} (declaration : TemplateBasicAst.context_decl T) :=
  (TemplateBasicAst.decl_name declaration).(binder_relevance).

Local Fixpoint relevance_at declarations (locals : K.context) (bound : list relevance)
    (subject : Ast.term) : option relevance :=
  match subject with
  | Ast.tRel index =>
      if index <? length bound then nth_error bound index
      else option_map declaration_relevance (K.lookup locals (index - length bound))
  | Ast.tLambda na _ body | Ast.tLetIn na _ _ body =>
      relevance_at declarations locals (na.(binder_relevance) :: bound) body
  | Ast.tApp head _ | Ast.tCast head _ _ => relevance_at declarations locals bound head
  | Ast.tConst kn _ =>
      match template_lookup declarations kn with
      | Some (Ast.Env.ConstantDecl decl) => Some decl.(Ast.Env.cst_relevance)
      | _ => None
      end
  | Ast.tConstruct ind _ _ =>
      option_map (fun '(_, declared) => declared.(Ast.Env.ind_relevance))
        (template_inductive declarations ind)
  | Ast.tProj projection _ =>
      match template_inductive declarations projection.(proj_ind) with
      | Some (_, declared) =>
          option_map Ast.Env.proj_relevance (nth_error declared.(Ast.Env.ind_projs) projection.(proj_arg))
      | None => None
      end
  | Ast.tCase ci _ _ _ => Some ci.(ci_relevance)
  | Ast.tFix defs index | Ast.tCoFix defs index =>
      option_map (fun def => (TemplateBasicAst.dname def).(binder_relevance)) (nth_error defs index)
  | Ast.tSort _ | Ast.tProd _ _ _ | Ast.tInd _ _
  | Ast.tInt _ | Ast.tFloat _ | Ast.tString _ | Ast.tArray _ _ _ _ | Ast.tNat _ _ => Some Relevant
  | Ast.tStr _ _ expansion => relevance_at declarations locals bound expansion
  | Ast.tVar _ | Ast.tEvar _ _ => None
  end.

Definition term_relevance declarations locals (subject : K.term) :=
  relevance_at declarations locals [] (K.syntax subject).

Section InsertContext.
Context (prefix extra opened : K.context).

Lemma relevance_at_context_insertion declarations subject : forall bound,
  relevance_at declarations (K.insert_context prefix extra opened) bound
    (K.map_free (K.weaken_name (length prefix) (length extra)) (length bound) subject) =
  relevance_at declarations (opened ++ prefix) bound subject.
Proof.
  induction subject; intro bound; cbn [K.map_free K.map_free_step relevance_at];
    try reflexivity; try apply IHsubject; try apply IHsubject1; try apply IHsubject3.
  - destruct (n <? length bound) eqn:bound_name; [now rewrite bound_name|].
    apply Nat.ltb_ge in bound_name.
    assert (free : (length bound + (K.weaken_name (length prefix) (length extra)) (n - length bound) <? length bound) = false).
    { apply Nat.ltb_ge. lia. }
    rewrite free.
    replace (length bound + (K.weaken_name (length prefix) (length extra)) (n - length bound) - length bound)
      with ((K.weaken_name (length prefix) (length extra)) (n - length bound)) by lia.
    unfold K.weaken_name. rewrite K.lookup_inserted_context.
    destruct (n - length bound <=? length prefix); [reflexivity|].
    destruct (K.lookup (opened ++ prefix) (n - length bound)); reflexivity.
  - exact (IHsubject2 (binder_relevance na :: bound)).
  - rewrite nth_error_map.
    match goal with |- context [nth_error ?defs ?index] =>
      now destruct (nth_error defs index) end.
  - rewrite nth_error_map.
    match goal with |- context [nth_error ?defs ?index] =>
      now destruct (nth_error defs index) end.
Qed.

Lemma relevance_context_insertion declarations subject :
  term_relevance declarations (K.insert_context prefix extra opened)
    (K.weaken (length prefix) (length extra) subject) =
  term_relevance declarations (opened ++ prefix) subject.
Proof.
  change (relevance_at declarations (K.insert_context prefix extra opened) []
    (K.map_free (K.weaken_name (length prefix) (length extra)) 0 (K.syntax subject)) =
    relevance_at declarations (opened ++ prefix) [] (K.syntax subject)).
  exact (relevance_at_context_insertion declarations (K.syntax subject) []).
Qed.

End InsertContext.

Local Lemma relevance_at_read declarations locals : forall raw (bound : Ast.Env.context),
  relevance_at declarations (K.read_context locals) (map declaration_relevance bound)
    (K.syntax (K.read_at (length locals) (length bound) raw)) =
  Untyped.template_relevance declarations (bound ++ locals) raw.
Proof.
  fix IH 1. intros raw bound.
  destruct raw as [index|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u array default A|ind n|names payload expansion];
    try reflexivity.
  - cbn [K.read_at K.syntax K.map_free_shared syntax_equal K.map_free K.map_free_step
      relevance_at Untyped.template_relevance].
    rewrite length_map. destruct (index <? length bound) eqn:in_bound.
    + change ((if index <? length bound then nth_error (map declaration_relevance bound) index
        else option_map declaration_relevance (K.lookup (K.read_context locals)
          (index - length bound))) =
        option_map declaration_relevance (nth_error (bound ++ locals) index)).
      rewrite in_bound, nth_error_map, nth_error_app1; [reflexivity|now apply Nat.ltb_lt].
    + apply Nat.ltb_ge in in_bound.
      change ((if length bound + K.name_index (length locals) (index - length bound) <? length bound
        then nth_error (map declaration_relevance bound)
          (length bound + K.name_index (length locals) (index - length bound))
        else option_map declaration_relevance (K.lookup (K.read_context locals)
          (length bound + K.name_index (length locals) (index - length bound) - length bound))) =
        option_map declaration_relevance (nth_error (bound ++ locals) index)).
      rewrite (proj2 (Nat.ltb_ge
        (length bound + K.name_index (length locals) (index - length bound)) (length bound))
        ltac:(lia)).
      replace (length bound + K.name_index (length locals) (index - length bound) -
        length bound) with (K.name_index (length locals) (index - length bound)) by lia.
      rewrite nth_error_app2, K.lookup_read_context by exact in_bound.
      destruct (nth_error locals (index - length bound)); reflexivity.
  - exact (IH t bound).
  - exact (IH b (Ast.Env.vass na A :: bound)).
  - exact (IH b (Ast.Env.vdef na v A :: bound)).
  - exact (IH head bound).
  - cbn [K.read_at K.syntax K.map_free_shared syntax_equal K.map_free K.map_free_step
      relevance_at Untyped.template_relevance].
    now destruct (template_inductive declarations ind) as [[md declared]|].
  - cbn [K.read_at K.syntax K.map_free_shared syntax_equal K.map_free K.map_free_step
        relevance_at Untyped.template_relevance];
      rewrite nth_error_map;
      destruct (nth_error defs n); reflexivity.
  - cbn [K.read_at K.syntax K.map_free_shared syntax_equal K.map_free K.map_free_step
        relevance_at Untyped.template_relevance];
      rewrite nth_error_map;
      destruct (nth_error defs n); reflexivity.
  - exact (IH expansion bound).
Qed.

Theorem term_relevance_read declarations locals raw :
  term_relevance declarations (K.read_context locals) (K.read (length locals) raw) =
  Untyped.template_relevance declarations locals raw.
Proof. exact (relevance_at_read declarations locals raw []). Qed.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Theorem term_relevance_typed declarations Γ subject A s :
  template_environment_view Σ declarations ->
  typing Σ Γ subject A -> typing Σ Γ A (tSort s) ->
  term_relevance declarations (K.read_context (trans_local Γ))
    (K.read (length Γ) (trans subject)) = Some (relevance_of_sort s).
Proof.
  intros view typed sorted.
  replace (length Γ) with (length (trans_local Γ))
    by (unfold trans_local; now rewrite length_map).
  rewrite term_relevance_read.
  exact (relevance_typed_view wfΣ hInj hNorm view Γ subject A typed s sorted).
Qed.

Local Definition identity_head_call (q : template_request) : template_response q -> Prop :=
  match q as q return template_response q -> Prop with
  | request_whnf _ raw => fun answer => answer = Some raw
  | _ => fun _ => False
  end.

Local Lemma identity_head_typed Γ source A answer :
  typing Σ Γ source A -> is_relevant typing Σ Γ A -> answer <> None ->
  TemplateDeltaFreeSource.under identity_head_call
    (TemplatePartial.call_whnf (trans_local Γ) (trans source)) answer ->
  TemplateDeltaFreeSource.result (Σ := Σ) Γ source A answer.
Proof.
  intros typed _ _ execution. cbn [TemplatePartial.call_whnf] in execution.
  depelim execution. depelim execution. cbn [identity_head_call] in H. subst.
  now apply TemplateDeltaFreeSource.result_refl.
Qed.

Local Lemma quotient_contraction_execution declarations Γ name instance cb args matched residual :
  TemplatePartial.template_quot_relevance cb instance matched = Some Relevant ->
  quotient_contraction declarations matched args = Some residual ->
  TemplateDeltaFreeSource.under identity_head_call
    (TemplatePartial.p_quot_step declarations Γ (Ast.tConst name instance) cb instance args matched)
    (Some residual).
Proof.
  intros mark stepped. unfold quotient_contraction in stepped.
  unfold TemplatePartial.p_quot_step.
  destruct (nth_error args matched) as [receiver|]; [|discriminate].
  rewrite mark. cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
  eapply TemplateDeltaFreeSource.under_call with (value := Some receiver); [reflexivity|].
  destruct (TemplatePartial.p_quot_mk_spine declarations receiver) as [payload|]; [|discriminate].
  destruct (nth_error args 3) as [handler|]; [|discriminate].
  injection stepped as <-.
  eapply TemplateDeltaFreeSource.under_call
    with (value := Some (Ast.mkApps handler (payload :: skipn (S matched) args)));
    [reflexivity|constructor].
Qed.

Local Lemma quotient_spine_result declarations universes Γ source A name instance args matched residual :
  template_constants_translated Σ declarations ->
  typing Σ Γ source A -> is_relevant typing Σ Γ A ->
  trans source = Ast.tApp (Ast.tConst name instance) args ->
  quotient_eliminator declarations universes name instance = Some matched ->
  quotient_contraction declarations matched args = Some residual ->
  TemplateDeltaFreeSource.result (Σ := Σ) Γ source A (Some residual).
Proof.
  intros translated checked relevant erased selected stepped.
  destruct (UntypedSpineNormal.spine_normal wfΣ hNorm hInj source Γ A checked)
    as [normal [normal_erased [normal_conv normal_plain]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ normal_conv)) as checked_normal.
  eapply (TemplateDeltaFreeSource.result_conversion wfΣ); [exact normal_conv|].
  eapply (TemplateDeltaFreeSteps.result_strip_lifts wfΣ hNorm hInj);
    [exact checked_normal|exact relevant|].
  intros B typed related.
  assert (plain : UntypedSpineNormal.spine_plain (strip_lifts normal)).
  { unfold UntypedSpineNormal.spine_plain, strip_lifts.
    now rewrite UntypedSpineNormal.strip_up_strip_lifts. }
  assert (unlifted : strip_up (strip_lifts normal) = strip_lifts normal).
  { pose proof (strip_lifts_unlifted normal). destruct (strip_lifts normal); try reflexivity; contradiction. }
  assert (raw : trans (strip_lifts normal) = Ast.tApp (Ast.tConst name instance) args).
  { now rewrite trans_strip_lifts, normal_erased. }
  destruct (TemplateDeltaFreeQuotSource.constant_spine_unlifted
    wfΣ hNorm hInj Γ _ B name instance args typed unlifted plain raw)
    as [arguments [shape args_eq]].
  rewrite shape in typed |- *.
  destruct (annotated_mkApps_head typed) as [head_type head_typed].
  destruct (PCUICNormalSound.inversion_Const_parts head_typed) as [cb [declared _]].
  pose proof (fst translated name cb declared) as found.
  unfold quotient_eliminator in selected.
  destruct (template_quot_registered universes name); [|discriminate].
  rewrite found in selected. cbn [trans_constant_body Ast.Env.cst_quot] in selected.
  destruct (cst_quot cb) as [kind|] eqn:tag; [|discriminate].
  destruct kind; try discriminate.
  - destruct (TemplatePartial.template_quot_relevance (trans_constant_body cb) instance 5)
      as [[|]|] eqn:mark; try discriminate.
    injection selected as <-.
    eapply (TemplateDeltaFreeQuotSource.quot_lift_dispatch_generic wfΣ hNorm hInj hHeads
      identity_head_call identity_head_typed translated); try eassumption.
    cbn [trans]. rewrite args_eq. now apply quotient_contraction_execution.
  - destruct (TemplatePartial.template_quot_relevance (trans_constant_body cb) instance 4)
      as [[|]|] eqn:mark; try discriminate.
    injection selected as <-.
    eapply (TemplateDeltaFreeConstantSource.quot_ind_dispatch_generic wfΣ hNorm hInj
      identity_head_call); try eassumption.
    cbn [trans]. rewrite args_eq. now apply quotient_contraction_execution.
Qed.

Theorem contract_quot_reaches declarations universes Γ source result :
  template_constants_translated Σ declarations ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_quot declarations universes Relevant (K.read (length Γ) (trans source)) = Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated (carrier & s & typed & sorted & nonproof) stepped.
  rewrite contract_quot_read in stepped.
  destruct (trans source) as
    [i|name|key args|u|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c brs|p c|defs n|defs n|w|x|str|u array default A|ind n|? ? ?]
    eqn:erased; try discriminate.
  destruct head as
    [i|name|key xs|u|t kind A|na A B|na A b|na v A b|nested xs
    |kn instance|ind u|ind n u|ci p c brs|p c|defs n|defs n|w|x|str|u array default A|ind n|? ? ?];
    try discriminate.
  cbn [raw_quot_contract] in stepped.
  destruct (quotient_eliminator declarations universes kn instance) as [matched|] eqn:selected;
    [|discriminate].
  destruct (quotient_contraction declarations matched args) as [residual|] eqn:reduced;
    [|discriminate].
  cbn [option_map] in stepped. injection stepped as <-. rewrite K.close_read. split; [reflexivity|].
  assert (relevant : is_relevant typing Σ Γ carrier).
  { exists s. split; [exact sorted|constructor].
    destruct s; cbn in *; first [reflexivity | discriminate]. }
  destruct (quotient_spine_result declarations universes Γ source carrier kn instance args matched residual
    translated typed relevant erased selected reduced) as [[target [shape [_ converted]]]].
  intros T assigned. apply sq. exists target. injection shape as <-.
  split; [reflexivity|exact (PCUICNormalSound.conversion_retype wfΣ converted assigned)].
Qed.

Theorem contract_case_reaches declarations universes Γ source result :
  template_environment_view Σ declarations ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_case declarations universes (length Γ) Relevant
    (K.read (length Γ) (trans source)) = Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros view relevant computed. rewrite contract_case_read in computed.
  destruct (raw_case_contract declarations universes (trans source)) as [residual|] eqn:step;
    [|discriminate computed].
  injection computed as <-. rewrite K.close_read. split; [reflexivity|].
  eapply (reaches_lifts wfΣ hInj hNorm Γ (trans source)); [|exact relevant|reflexivity].
  intros plain unlifted_plain plain_relevant erasure. rewrite <- erasure in step.
  destruct plain as [index|var|ev es|s|s s' T|na sa sb C D|na sa sb C D body|na sb value C body D
    |na sa sb C D f a|kn u|ind u args|ind k u args|ci predicate receiver branches
    |p u params sort receiver|defs index|defs index|prim|T s' f|ind n|? ? ?]; try contradiction unlifted_plain;
    try solve [cbn [trans raw_case_contract] in step; discriminate step].
  all: try solve [cbn [trans] in step; destruct (trans f); discriminate step].
  all: try solve [cbn [trans] in step; destruct (map trans args); discriminate step].
  all: try solve [destruct prim as [? []]; discriminate step].
  intros A typed.
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md [id [declared [returned [scrutinee [side checked_branches]]]]]]].
  destruct (template_view_eliminable _ _ view ci.(ci_ind) md id declared
    (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed declared))
    as [rawmd [rawid [[block metadata] lookup]]].
  cbn [trans raw_case_contract] in step.
  unfold with_constructor_branch in step. rewrite lookup in step.
  destruct (AstUtils.decompose_app (trans receiver)) as [head arguments] eqn:decomposed.
  destruct head as [i|name|key xs|s0|t kind T|na0 C D|na0 C b|na0 v C b|f xs
    |kn0 inst0|ind inst|ind k inst|info p' c brs|proj c|ds n|ds n|w|x|str|u0 array default T|ind n|? ? ?];
    try discriminate step.
  rewrite (TemplateConversionCase.template_translated_relevance
    _ _ _ _ _ _ metadata) in step.
  destruct (ind_relevance id) eqn:relevance; [|discriminate step].
  destruct (ReflectEq.eqb ind (ci_ind ci)) eqn:family; [|discriminate step].
  apply ReflectEq.eqb_eq in family. subst ind.
  cbn [Ast.puinst Ast.pparams] in step.
  destruct (template_masked_compare universes (ci_ind ci) inst
    (puinst predicate)) as [[|]|]; try discriminate step.
  destruct (TemplateConversionSimulations.TemplateConversionSimulation.template_trans_constructor_inv
    wfΣ hInj hNorm scrutinee decomposed) as [source_args [shape source_arguments]].
  subst receiver. rewrite <- source_arguments in step.
  rewrite (TemplateConversionEnvironment.template_translated_inductive_constructors
    _ _ _ _ _ _ metadata), !nth_error_map in step.
  destruct (nth_error (ind_ctors id) k) as [ctor|] eqn:selected_ctor; [|discriminate step].
  destruct (nth_error branches k) as [branch|] eqn:selected_branch; [|discriminate step].
  cbn [option_map TemplateConversionCase.template_erased_predicate TemplateConversionCase.template_erased_branch Ast.puinst Ast.pparams Ast.bcontext Ast.bbody] in step.
  lazymatch type of step with
  | context[template_fields_context ?i ?u ?m ?ctor ?params ?names] =>
    destruct (template_fields_context i u m ctor params names) as [fields|] eqn:prepared
  end; [|discriminate step].
  destruct (template_context_values fields (skipn (ci_npar ci) (map trans source_args)))
    as [values|] eqn:selected_values; [|discriminate step].
  cbn [option_map] in step. injection step as <-.
  pose proof (TemplateDeltaFreeCaseSource.iota_raw_substitution wfΣ typed declared
    selected_ctor selected_branch block prepared selected_values) as erased_reduct.
  destruct (TemplateDeltaFreeCaseSource.case_constructor_branch wfΣ typed declared selected_branch)
    as [ctor' [chosen [branch_shape arity]]].
  pose proof (ComputationalSoundness.iota_step_comparison_injective wfΣ hNorm hInj
    declared relevance selected_branch arity typed) as converted.
  constructor. eexists. split; [exact (eq_sym erased_reduct)|exact converted].
Qed.

Local Lemma plain_fix_origin Γ source A defs index args :
  typing Σ Γ source A ->
  (match source with tUp _ _ _ => False | _ => True end) ->
  UntypedSpineNormal.plain source ->
  AstUtils.decompose_app (trans source) = (Ast.tFix defs index, args) ->
  exists mfix arguments,
    source = mkApps (tFix mfix index) arguments /\
    defs = map template_erased_definition mfix /\
    args = map (fun a => trans (aa_arg a)) arguments.
Proof.
  intros typed unlifted plain decomposed.
  destruct (PCUICAstUtils.decompose_app source) as [head arguments] eqn:spine.
  pose proof (decompose_app_notApp _ _ _ spine) as atomic.
  pose proof (decompose_app_inv spine) as shape.
  assert (head_plain : match head with tUp _ _ _ | tUpA _ _ _ => False | _ => True end).
  { unfold UntypedSpineNormal.plain in plain.
    rewrite <- TemplateDeltaFreeSteps.decompose_app_head, spine in plain.
    destruct head; try exact I; [|exact plain].
    destruct arguments as [|a arguments].
    - subst source. exact unlifted.
    - rewrite shape in typed.
      exact (TemplateConversionSimulation.typed_spine_head_not_lift wfΣ hInj hNorm
        typed ltac:(discriminate)). }
  rewrite (TemplateConversionSpine.template_decompose_trans spine) in decomposed.
  injection decomposed as head_eq args_eq.
  destruct head; cbn [TemplateConversionSpine.template_origin_head] in head_eq;
    try discriminate; try discriminate atomic; try contradiction.
  2: { destruct prim as [tag value]. destruct value; discriminate head_eq. }
  injection head_eq as <- <-.
  cbn [TemplateConversionSpine.template_origin_prefix map app] in args_eq.
  exists mfix, arguments. split; [exact shape|]. split; [reflexivity|exact (eq_sym args_eq)].
Qed.

Local Lemma plain_fix_result Γ source A defs index args raw :
  typing Σ Γ source A ->
  (match source with tUp _ _ _ => False | _ => True end) ->
  UntypedSpineNormal.plain source ->
  AstUtils.decompose_app (trans source) = (Ast.tFix defs index, args) ->
  fix_contraction defs index args = Some raw ->
  TemplateDeltaFreeSource.result (Σ := Σ) Γ source A (Some raw).
Proof.
  intros typed unlifted plain decomposed stepped.
  destruct (plain_fix_origin Γ source A defs index args typed unlifted plain decomposed)
    as [mfix [arguments [-> [-> ->]]]].
  unfold fix_contraction in stepped. fold template_erased_definition in stepped.
  destruct (template_fix_relevance (map template_erased_definition mfix) index)
    as [[|]|] eqn:marked; try discriminate.
  rewrite nth_error_map in stepped.
  destruct (nth_error mfix index) as [selected_def|] eqn:definition; cbn [option_map] in stepped; [|discriminate stepped].
  cbn [option_map template_erased_definition TemplateBasicAst.rarg] in stepped.
  rewrite nth_error_map in stepped.
  destruct (nth_error arguments (rarg selected_def)) as [argument|] eqn:selected; [|discriminate].
  unfold constructor_head in stepped. cbn [option_map] in stepped.
  destruct (AstUtils.decompose_app (trans (aa_arg argument))) as [raw_head fields] eqn:exposed.
  destruct raw_head; try discriminate.
  destruct (match fields with [] => negb (Ast.isApp (trans (aa_arg argument)))
                     | _ :: _ => true end); [|discriminate].
  unfold unfold_recursive in stepped.
  rewrite TemplateConversionFoundations.TemplateConversionContexts.trans_unfold_fix in stepped.
  destruct (unfold_fix mfix index) as [[rarg_index body]|] eqn:unfolded;
    cbn [option_map K.syntax] in stepped; [|discriminate].
  injection stepped as <-.
  assert (same_index : rarg selected_def = rarg_index).
  { unfold unfold_fix in unfolded. rewrite definition in unfolded. now injection unfolded. }
  rewrite same_index in selected.
  destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument_typed domain_sorted].
  pose proof (TemplateConversionFoundations.TemplateConversionContexts.template_fix_relevance_typed
    wfΣ hInj hNorm typed unfolded selected argument_typed domain_sorted) as actual.
  rewrite marked in actual. injection actual as actual.
  destruct (TemplateConversionSimulation.template_trans_constructor_inv wfΣ hInj hNorm
    argument_typed exposed) as [fields' [argument_shape field_erasure]].
  assert (constructor : is_constructor rarg_index (map aa_arg arguments) = true).
  { unfold is_constructor. rewrite nth_error_map, selected. cbn [option_map].
    change (PCUICAstUtils.isConstruct_app (aa_arg argument) = true).
    now rewrite argument_shape. }
  pose proof (ComputationalSoundness.fix_step_comparison_sound
    wfΣ typed unfolded constructor selected (eq_sym actual)) as converted.
  apply sq. exists (mkApps body arguments). split.
  - now rewrite trans_mkApps.
  - split; [exact (snd (conv_typing wfΣ _ _ _ _ converted))|exact converted].
Qed.

Local Lemma raw_fix_result Γ source A defs index args raw :
  typing Σ Γ source A ->
  is_relevant typing Σ Γ A ->
  AstUtils.decompose_app (trans source) = (Ast.tFix defs index, args) ->
  fix_contraction defs index args = Some raw ->
  TemplateDeltaFreeSource.result (Σ := Σ) Γ source A (Some raw).
Proof.
  intros typed relevant decomposed stepped.
  destruct (UntypedSpineNormal.spine_normal wfΣ hNorm hInj source Γ A typed)
    as [normal [erased [converted plain]]].
  eapply (TemplateDeltaFreeSource.result_conversion wfΣ); [exact converted|].
  eapply (TemplateDeltaFreeSteps.result_strip_lifts wfΣ hNorm hInj).
  - exact (snd (conv_typing wfΣ _ _ _ _ converted)).
  - exact relevant.
  - intros B checked _. eapply plain_fix_result; [exact checked| |exact plain| |exact stepped].
    + pose proof (TemplateConversionPartialSoundness.strip_lifts_unlifted normal) as unlifted.
      destruct (strip_lifts normal); try exact I; contradiction.
    + now rewrite TemplateConversionPartialSoundness.trans_strip_lifts, erased.
Qed.

Theorem contract_fix_reaches Γ source result :
  typed_relevant (Σ := Σ) Γ source ->
  contract_fix Relevant (K.read (length Γ) (trans source)) = Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros [A [s [typed [sorted relevant]]]] stepped.
  rewrite contract_fix_read in stepped.
  assert (raw_result : exists defs index args residual,
    AstUtils.decompose_app (trans source) = (Ast.tFix defs index, args) /\
    fix_contraction defs index args = Some residual /\ result = K.read (length Γ) residual).
  { destruct (trans source) as [i|name|key args|u|t kind T|na T U|na T b|na v T b|head args
      |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default T|ind n|? ? ?]
      eqn:source_erasure; try discriminate stepped.
    destruct head as [i|name|key xs|u|t kind T|na T U|na T b|na v T b|fn xs
      |kn u|ind u|ind n u|ci p c branches|p c|defs index|defs index|w|x|str|u values default T|ind n|? ? ?];
      try discriminate stepped.
    cbn [contract_fix K.syntax option_map] in stepped.
    destruct (fix_contraction defs index args) as [residual|] eqn:reduced;
      cbn [option_map K.syntax] in stepped; [|discriminate].
    exists defs, index, args, residual. split; [reflexivity|]. split; [exact reduced|].
    now injection stepped as <-. }
  destruct raw_result as [defs [index [args [residual [decomposed [step ->]]]]]].
  rewrite K.close_read. split; [reflexivity|]. intros T assigned.
  assert (relevance_A : is_relevant typing Σ Γ A).
  { exists s. split; [exact sorted|constructor].
    destruct s; cbn in relevant |- *; try discriminate; reflexivity. }
  destruct (raw_fix_result Γ source A defs index args residual
    typed relevance_A decomposed step) as [[target [erased [checked converted]]]].
  apply sq. exists target. split.
  - now injection erased.
  - exact (PCUICNormalSound.conversion_retype wfΣ converted assigned).
Qed.

Local Lemma raw_projection_cofix_reaches Γ source projection receiver result :
  typed_relevant (Σ := Σ) Γ source ->
  trans source = Ast.tProj projection receiver ->
  raw_projection_cofix projection receiver = Some result ->
  reaches (Σ := Σ) Γ source result.
Proof.
  intros relevant erased stepped.
  eapply (reaches_lifts wfΣ hInj hNorm Γ _); [|exact relevant|exact erased].
  intros t unlifted_t typed same.
  destruct t; try contradiction unlifted_t; try solve [cbn in same; discriminate same].
  all: try solve [cbn in same; destruct (trans t3); discriminate same].
  all: try solve [cbn in same; destruct (map trans args); discriminate same].
  all: try solve [match goal with p : prim_val |- _ =>
    destruct p as [? []]; cbn in same; discriminate same end].
  injection same as projection_eq receiver_eq. subst projection receiver.
  unfold raw_projection_cofix in stepped.
  destruct (AstUtils.decompose_app (trans t)) as [head args] eqn:decomposed.
  destruct head; try discriminate stepped.
  destruct (template_unfold true mfix idx) as [[rarg body]|] eqn:unfolded; [|discriminate stepped].
  injection stepped as <-. intros A assigned.
  destruct (TemplateDeltaFreeApplications.projection_cofix_source
    wfΣ hNorm hInj hHeads _ _ _ _ _ _ _ _ _ _ _ _ assigned decomposed unfolded)
    as [[target [erasure [_ converted]]]].
  injection erasure as target_erased. constructor. exists target. split; [exact (eq_sym target_erased)|exact converted].
Qed.

Local Lemma nat_constructor_reaches Γ source ind value :
  typed_relevant (Σ := Σ) Γ source -> trans source = Ast.tNat ind value ->
  reaches (Σ := Σ) Γ source (Ast.native_nat_constructor ind value).
Proof.
  intros typed erased. rewrite <- trans_nat_literal_view.
  eapply (reaches_lifts wfΣ hInj hNorm Γ _); [|exact typed|exact erased].
  intros t unlifted_t tr same.
  destruct t; try contradiction unlifted_t; try solve [cbn in same; discriminate same].
  all: try solve [cbn in same; destruct (trans t3); discriminate same].
  all: try solve [cbn in same; destruct (map trans args); discriminate same].
  all: try solve [match goal with p : prim_val |- _ =>
    destruct p as [? []]; cbn in same; discriminate same end].
  injection same as -> ->.
  destruct tr as (A & s & assigned & sorted & rel).
  eapply (OracleWhnfStatement.reaches_step wfΣ hInj hHeads hNorm).
  - exact assigned.
  - apply PCUICDeepNormal.dn_nat_literal.
  - apply reaches_refl.
Qed.

Local Lemma string_expansion_reaches Γ source names payload expansion :
  typed_relevant (Σ := Σ) Γ source ->
  trans source = Ast.tStr names payload expansion ->
  reaches (Σ := Σ) Γ source expansion.
Proof.
  intros typed erased.
  eapply (reaches_lifts wfΣ hInj hNorm Γ _); [|exact typed|exact erased].
  intros t unlifted tr same.
  destruct t; try contradiction unlifted; try solve [cbn in same; discriminate same].
  all: try solve [cbn in same; destruct (trans t3); discriminate same].
  all: try solve [cbn in same; destruct (map trans args); discriminate same].
  all: try solve [match goal with p : prim_val |- _ =>
    destruct p as [? []]; cbn in same; discriminate same end].
  injection same as <- <- <-.
  destruct tr as (A & s & assigned & sorted & rel).
  eapply (OracleWhnfStatement.reaches_step wfΣ hInj hHeads hNorm).
  - exact assigned.
  - apply PCUICDeepNormal.dn_str_literal.
  - apply reaches_refl.
Qed.

Theorem contract_head_reaches Γ source result :
  typed_relevant (Σ := Σ) Γ source ->
  contract_head Relevant (K.read (length Γ) (trans source)) = Some result ->
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros relevant stepped. rewrite contract_head_read in stepped.
  destruct (trans source) as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u array default A|ind n|? ? ?]
    eqn:erased; cbn [raw_head_contract] in stepped; try discriminate stepped.
  all: unfold raw_projection_step in stepped.
  all: try solve [
    lazymatch type of stepped with
    | context [TemplateDeltaHeights.projection_field ?projection ?receiver] =>
        destruct (TemplateDeltaHeights.projection_field projection receiver) eqn:field;
        [|discriminate stepped]
    | _ => idtac
    end;
    injection stepped as <-; rewrite K.close_read;
    intros T typed;
    destruct (prepare_zeta_sound wfΣ hNorm hInj hHeads source Γ T typed)
      as [target [target_erased [_ converted]]];
    rewrite erased in target_erased;
    cbn [TemplateDeltaHeights.prepare_zeta] in target_erased;
    try rewrite field in target_erased;
    constructor; exists target; split; assumption].
  - destruct head; try discriminate stepped. destruct args as [|arg args]; try discriminate stepped.
    injection stepped as <-. rewrite K.close_read.
    eapply reaches_trans.
    + exact wfΣ.
    + exact relevant.
    + eapply OracleWhnfApp.beta_spine;
        [exact wfΣ|exact hInj|exact hNorm|exact relevant|exact erased].
    + intros target typed reduced.
      eapply reaches_beta_spine; [exact wfΣ|exact hInj|exact hNorm|reflexivity|exact typed|exact reduced].
  - destruct (TemplateDeltaHeights.projection_field p c) eqn:field.
    + injection stepped as <-. rewrite K.close_read. intros T typed.
      destruct (prepare_zeta_sound wfΣ hNorm hInj hHeads source Γ T typed)
        as [target [target_erased [_ converted]]].
      rewrite erased in target_erased. cbn [TemplateDeltaHeights.prepare_zeta] in target_erased.
      rewrite field in target_erased. constructor. exists target. now split.
    + destruct (raw_projection_cofix p c) as [target|] eqn:cofix_step; [|discriminate stepped].
      injection stepped as <-. rewrite K.close_read.
      eapply raw_projection_cofix_reaches; eassumption.
  - injection stepped as <-. rewrite K.close_read. now apply nat_constructor_reaches.
  - injection stepped as <-. rewrite K.close_read. now eapply string_expansion_reaches.
Qed.

Theorem contract_local_reaches Γ source index declaration body :
  nth_error Γ index = Some declaration ->
  decl_body declaration = Some body ->
  (decl_name declaration).(binder_relevance) = Relevant ->
  Ast.closedn (length Γ - S index) (trans body) = true ->
  typed_relevant (Σ := Σ) Γ source ->
  trans source = Ast.tRel index ->
  let result := K.read (length Γ) (trans (lift0 (S index) body)) in
  contract_local (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans source)) =
    Some result /\ reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros selected defined binder scoped relevant erased result.
  assert (length_local : length (trans_local Γ) = length Γ) by (unfold trans_local; apply length_map).
  split.
  - unfold result. rewrite erased, TemplateConversionTranslation.trans_lift.
    rewrite <- length_local at 1 2.
    apply (contract_local_read _ index (trans_decl declaration)).
    + unfold trans_local. now rewrite nth_error_map, selected.
    + unfold trans_decl. cbn. now rewrite defined.
    + exact binder.
    + now rewrite length_local.
  - unfold result. rewrite K.close_read.
    eapply (reaches_lifts wfΣ hInj hNorm Γ (Ast.tRel index)); [|exact relevant|exact erased].
    intros t plain typed shape. destruct t; try contradiction plain;
      try solve [cbn in shape; discriminate shape].
    all: try solve [cbn in shape; destruct (trans t3); discriminate shape].
    all: try solve [cbn in shape; destruct (map trans args); discriminate shape].
    all: try solve [match goal with p : prim_val |- _ =>
        destruct p as [? []]; cbn in shape; discriminate shape end].
    injection shape as ->. destruct typed as [A [s [typed _]]].
    eapply (OracleWhnfStatement.reaches_step wfΣ hInj hHeads hNorm);
      [exact typed| |apply reaches_refl].
    apply PCUICDeepNormal.dn_rel. rewrite selected. cbn. now rewrite defined.
Qed.

Theorem contract_global_reaches declarations unfolds Γ source result :
  template_constants_translated Σ declarations ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_global declarations unfolds (length Γ) Relevant (K.read (length Γ) (trans source)) =
    Some result ->
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated [A [s [typed _]]] stepped.
  rewrite contract_global_read in stepped.
  destruct (unfold_constant_head (global_body declarations unfolds) (trans source)) as [raw|]
    eqn:reduced; [|discriminate].
  injection stepped as <-. rewrite K.close_read.
  intro B. intro source_typed.
  destruct (unfold_head_sound wfΣ translated source Γ B source_typed raw
    (unfold_constant_head_selected _ _ _ _ reduced)) as [target [erased [_ converted]]].
  constructor. exists target. now split.
Qed.

Definition scoped_local_bodies (Γ : context) : Prop :=
  forall index declaration body, nth_error Γ index = Some declaration ->
    decl_body declaration = Some body ->
    Ast.closedn (length Γ - S index) (trans body) = true.

Local Lemma scoped_bodies_from_context Γ :
  closed_ctx Γ = true -> scoped_local_bodies Γ.
Proof.
  induction Γ as [|declaration Γ IH]; intros scoped [|index] d body selected defined;
    try discriminate selected.
  all: rewrite closedn_ctx_cons in scoped.
  all: apply Bool.andb_true_iff in scoped as [tail head].
  - injection selected as <-.
    apply nested_trans_closed.
    unfold test_decl in head. rewrite defined in head.
    cbn [length Nat.add Nat.sub MROption.option_default] in *.
    replace (S (length Γ) - 1) with (length Γ) by lia.
    exact (proj1 (proj1 (Bool.andb_true_iff _ _) head)).
  - now apply (IH tail index d body selected defined).
Qed.

Local Lemma contract_root_reaches declarations unfolds Γ source result :
  template_constants_translated Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_root declarations unfolds (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) (trans source)) = Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated scoped relevant stepped.
  unfold contract_root in stepped.
  destruct (contract_head Relevant (K.read (length Γ) (trans source))) as [head|] eqn:made.
  - injection stepped as <-. split; [|now apply contract_head_reaches].
    rewrite contract_head_read in made.
    destruct (raw_head_contract (trans source)); [|discriminate].
    injection made as <-. now rewrite K.close_read.
  - destruct (contract_local _ Relevant _) as [local|] eqn:local_step.
    + injection stepped as <-.
      assert (size : length (trans_local Γ) = length Γ)
        by (unfold trans_local; apply length_map).
      assert (selected : exists index declaration body,
        trans source = Ast.tRel index /\ nth_error Γ index = Some declaration /\
        decl_body declaration = Some body /\ (decl_name declaration).(binder_relevance) = Relevant).
      { destruct (trans source) eqn:erased;
          try solve [cbn [contract_local K.read K.read_at K.map_free_shared
            K.map_free K.map_free_step K.syntax] in local_step; discriminate].
        rewrite K.read_rel, <- size in local_step.
        cbn [contract_local K.syntax] in local_step. rewrite K.lookup_read_context in local_step.
        unfold trans_local in local_step. rewrite nth_error_map in local_step.
        destruct (nth_error Γ n) as [declaration|] eqn:found; [|discriminate].
        cbn [option_map trans_decl TemplateBasicAst.map_decl TemplateBasicAst.decl_name
          TemplateBasicAst.decl_body] in local_step.
        destruct (decl_name declaration).(binder_relevance) eqn:binder; [|discriminate].
        destruct (decl_body declaration) as [body|] eqn:defined; [|discriminate].
        now exists n, declaration, body. }
      destruct selected as (index & declaration & body & erased & found & defined & binder).
      destruct (contract_local_reaches Γ source index declaration body found defined binder
        (scoped _ _ _ found defined) relevant erased) as [computed reached].
      rewrite local_step in computed. injection computed as ->.
      split; [now rewrite K.close_read|exact reached].
    + rewrite K.read_context_length in stepped.
      unfold trans_local in stepped. rewrite length_map in stepped.
      split; [|exact (contract_global_reaches declarations unfolds Γ source result translated relevant stepped)].
      rewrite contract_global_read in stepped.
      destruct (unfold_constant_head (global_body declarations unfolds) (trans source));
        [|discriminate].
      injection stepped as <-. now rewrite K.close_read.
Qed.

Local Lemma encoded_spine_reaches Γ source head arg args next result :
  typed_relevant (Σ := Σ) Γ source ->
  trans source = Ast.tApp head (arg :: args) ->
  Ast.isApp head = false ->
  (match head with Ast.tInd _ _ | Ast.tConstruct _ _ _ => False | _ => True end) ->
  (forall t, typed_relevant (Σ := Σ) Γ t -> trans t = head ->
    next = K.read (length Γ) (K.close (length Γ) next) /\
    reaches (Σ := Σ) Γ t (K.close (length Γ) next)) ->
  result = K.encode (Ast.mkApps (K.syntax next)
    (map (K.map_free (K.name_index (length Γ)) 0) (arg :: args))) ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros relevant erased atomic reducible head_certificate rebuilt.
  assert (source_spine : trans source = Ast.mkApps head (arg :: args)).
  { now rewrite atom_mkApps by (assumption || discriminate). }
  assert (stable : match head with
    | Ast.tInd _ _ | Ast.tConstruct _ _ _ => K.close (length Γ) next = head
    | _ => True end).
  { destruct head; try exact I; contradiction. }
  destruct (spine_source wfΣ hInj hNorm Γ head atomic source (arg :: args) relevant source_spine)
    as [rigid | [[h [typed erasure]]]].
  { destruct head; contradiction. }
  pose proof (proj1 (head_certificate h typed erasure)) as encoded.
  assert (encoded_spine :
    K.encode (Ast.mkApps (K.syntax next)
      (map (K.map_free (K.name_index (length Γ)) 0) (arg :: args))) =
    K.read (length Γ) (Ast.mkApps (K.close (length Γ) next) (arg :: args))).
  { rewrite encoded at 1.
    change (K.encode (Ast.mkApps
      (K.map_free (K.name_index (length Γ)) 0 (K.close (length Γ) next))
      (map (K.map_free (K.name_index (length Γ)) 0) (arg :: args))) =
      K.encode (K.map_free (K.name_index (length Γ)) 0
        (Ast.mkApps (K.close (length Γ) next) (arg :: args)))).
    now rewrite map_free_mkApps. }
  subst result. rewrite encoded_spine.
  rewrite K.close_read. split; [reflexivity|].
  assert (answer : OracleWhnfApp.head_answer (Σ := Σ) Γ head (K.close (length Γ) next)).
  { split; [|exact stable]. intros target target_typed target_erasure.
    exact (proj2 (head_certificate target target_typed target_erasure)). }
  exact (spine_head wfΣ hInj hNorm Γ head (K.close (length Γ) next)
    atomic answer source (arg :: args) relevant source_spine).
Qed.

Local Lemma contract_spine_reaches declarations unfolds Γ source result :
  template_constants_translated Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_spine declarations unfolds (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) (trans source)) = Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated scoped relevant stepped.
  destruct (trans source) as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u array default A|ind n|? ? ?]
    eqn:erased; try discriminate stepped.
  destruct args as [|arg args]; [discriminate stepped|].
  change ((if Ast.isApp (K.map_free (K.name_index (length Γ)) 0 head) then None
    else option_map (fun residual => K.encode (Ast.mkApps (K.syntax residual)
      (map (K.map_free (K.name_index (length Γ)) 0) (arg :: args))))
      (contract_root declarations unfolds (K.read_context (trans_local Γ)) Relevant
        (K.read (length Γ) head))) = Some result) in stepped.
  assert (preserves_app : Ast.isApp (K.map_free (K.name_index (length Γ)) 0 head) = Ast.isApp head).
  { now destruct head. }
  rewrite preserves_app in stepped.
  destruct (Ast.isApp head) eqn:atomic; [discriminate stepped|].
  destruct (contract_root declarations unfolds (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) head)) as [next|] eqn:computed; [|discriminate stepped].
  assert (head_certificate : forall t, typed_relevant (Σ := Σ) Γ t -> trans t = head ->
    next = K.read (length Γ) (K.close (length Γ) next) /\
    reaches (Σ := Σ) Γ t (K.close (length Γ) next)).
  { intros t typed erasure. rewrite <- erasure in computed.
    exact (contract_root_reaches declarations unfolds Γ t next translated scoped typed computed). }
  assert (reducible : match head with
    | Ast.tInd _ _ | Ast.tConstruct _ _ _ => False | _ => True end).
  { destruct head; try exact I; discriminate computed. }
  injection stepped as <-. eapply encoded_spine_reaches; try eassumption; reflexivity.
Qed.

Local Lemma contract_application_reaches declarations unfolds Γ source result :
  template_constants_translated Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_application declarations unfolds (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) (trans source)) = Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated scoped relevant stepped.
  unfold contract_application in stepped.
  destruct (contract_root declarations unfolds (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) (trans source))) as [next|] eqn:root.
  - injection stepped as <-. eapply contract_root_reaches; eassumption.
  - eapply contract_spine_reaches; eassumption.
Qed.

Local Lemma contract_redex_reaches declarations universes unfolds Γ source result :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_redex declarations universes unfolds (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) (trans source)) = Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated view scoped relevant stepped. unfold contract_redex in stepped.
  destruct (contract_application declarations unfolds (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) (trans source))) as [next|] eqn:root.
  - injection stepped as <-. eapply contract_application_reaches; eassumption.
  - destruct (contract_fix Relevant (K.read (length Γ) (trans source))) as [next|] eqn:fixed.
    + injection stepped as <-. eapply contract_fix_reaches; eassumption.
    + destruct (contract_quot declarations universes Relevant
        (K.read (length Γ) (trans source))) as [next|] eqn:quotient.
      * injection stepped as <-. eapply contract_quot_reaches; eassumption.
      * rewrite K.read_context_length in stepped.
        unfold trans_local in stepped. rewrite length_map in stepped.
        eapply contract_case_reaches; eassumption.
Qed.

Local Lemma reaches_encoded_receiver Γ raw residual next
  (plain : forall t, unlifted t -> typed_relevant (Σ := Σ) Γ t -> trans t = raw ->
    next = K.read (length Γ) (K.close (length Γ) next) /\
    reaches (Σ := Σ) Γ t residual)
  target (typed : typed_relevant (Σ := Σ) Γ target) (shape : trans target = raw) :
  next = K.read (length Γ) (K.close (length Γ) next) /\
  reaches (Σ := Σ) Γ target residual.
Proof.
  split.
  - revert typed shape. induction target; intros typed shape;
      try solve [lazymatch type of typed with
      | typed_relevant _ ?t => exact (proj1 (plain t I typed shape))
      end].
    + destruct typed as (A & r & assigned & _).
      let lifted := constr:(typed_relevant_up wfΣ _ _ _ _ _ assigned) in
      match goal with H : _ |- _ => exact (H lifted shape) end.
    + destruct typed as (A & r & assigned & _).
      let lifted := constr:(typed_relevant_upA wfΣ hInj hNorm _ _ _ _ _ assigned) in
      match goal with H : _ |- _ => exact (H lifted shape) end.
  - eapply (reaches_lifts wfΣ hInj hNorm Γ raw); [|exact typed|exact shape].
    intros t unlifted_t relevant same. exact (proj2 (plain t unlifted_t relevant same)).
Qed.

Local Lemma fix_argument_typed Γ mfix index arguments A selected argument :
  typing Σ Γ (mkApps (tFix mfix index) arguments) A ->
  fix_argument_index (map template_erased_definition mfix) index = Some selected ->
  nth_error arguments selected = Some argument ->
  typed_relevant (Σ := Σ) Γ (aa_arg argument).
Proof.
  intros checked chosen lookup.
  unfold fix_argument_index in chosen.
  destruct (template_fix_relevance (map template_erased_definition mfix) index) as [[|]|] eqn:marked;
    try discriminate.
  rewrite nth_error_map in chosen.
  destruct (nth_error mfix index) as [def|] eqn:definition; [|discriminate].
  injection chosen as <-.
  assert (unfolded : { body | unfold_fix mfix index = Some (rarg def, body) }).
  { unfold unfold_fix. rewrite definition. eexists. reflexivity. }
  destruct unfolded as [body unfolded].
  destruct (ComputationalSoundness.annotated_mkApps_argument checked lookup) as [assigned sorted].
  pose proof (TemplateConversionFoundations.TemplateConversionContexts.template_fix_relevance_typed
    wfΣ hInj hNorm checked unfolded lookup assigned sorted) as mark.
  rewrite marked in mark. injection mark as mark.
  eexists _, _. split; [exact assigned|]. split; [exact sorted|].
  destruct (aa_sdom argument); cbn in *; first [reflexivity | discriminate].
Qed.

Local Lemma fix_argument_result Γ source A defs index args selected argument residual :
  typing Σ Γ source A ->
  is_relevant typing Σ Γ A ->
  AstUtils.decompose_app (trans source) = (Ast.tFix defs index, args) ->
  fix_argument_index defs index = Some selected ->
  nth_error args selected = Some argument ->
  (forall t, typed_relevant (Σ := Σ) Γ t -> trans t = argument ->
    reaches (Σ := Σ) Γ t residual) ->
  TemplateDeltaFreeSource.result (Σ := Σ) Γ source A
    (Some (Ast.tApp (Ast.tFix defs index)
      (firstn selected args ++ residual :: skipn (S selected) args))).
Proof.
  intros typed relevant decomposed chosen selected_arg reached.
  destruct (UntypedSpineNormal.spine_normal wfΣ hNorm hInj source Γ A typed)
    as [normal [erased [converted plain]]].
  eapply (TemplateDeltaFreeSource.result_conversion wfΣ); [exact converted|].
  eapply (TemplateDeltaFreeSteps.result_strip_lifts wfΣ hNorm hInj).
  - exact (snd (conv_typing wfΣ _ _ _ _ converted)).
  - exact relevant.
  - intros B checked _.
    assert (unlifted : match strip_lifts normal with tUp _ _ _ => False | _ => True end).
    { pose proof (TemplateConversionPartialSoundness.strip_lifts_unlifted normal) as unlifted.
      destruct (strip_lifts normal); try exact I; contradiction. }
    rewrite <- erased, <- TemplateConversionPartialSoundness.trans_strip_lifts in decomposed.
    destruct (plain_fix_origin Γ _ B defs index args checked unlifted plain decomposed)
      as [mfix [arguments [shape [-> ->]]]].
    rewrite shape in checked |- *.
    rewrite nth_error_map in selected_arg.
    destruct (nth_error arguments selected) as [app_arg|] eqn:lookup; [|discriminate].
    injection selected_arg as <-.
    pose proof (fix_argument_typed Γ mfix index arguments B selected app_arg checked chosen lookup) as rel_arg.
    destruct (ComputationalSoundness.annotated_mkApps_argument checked lookup) as [assigned _].
    destruct (reached _ rel_arg eq_refl _ assigned) as [[target [target_erased target_conv]]].
    pose proof (template_spine_selected_split arguments selected app_arg lookup) as split_args.
    pose (replacement := mk_app_annot app_arg.(aa_name) app_arg.(aa_sdom) app_arg.(aa_scod)
      app_arg.(aa_dom) app_arg.(aa_cod) target).
    pose proof (ComputationalSoundness.mkApps_argument_comparison_sound wfΣ
      ltac:(rewrite <- split_args; exact checked)
      (fun T assigned => PCUICNormalSound.conversion_retype wfΣ target_conv assigned)) as whole.
    rewrite <- split_args in whole.
    apply sq. eexists. split; [|split; [exact (snd (conv_typing wfΣ _ _ _ _ whole))|exact whole]].
    rewrite trans_mkApps, map_app, <- firstn_map, skipn_map.
    cbn [replacement map aa_arg]. rewrite target_erased.
    destruct (firstn selected (map (fun a => trans (aa_arg a)) arguments)); reflexivity.
Qed.

Local Lemma quotient_argument_typed declarations universes Γ name instance arguments A selected argument :
  (forall kn cb, declared_constant Σ kn cb ->
    template_lookup declarations kn = Some (Ast.Env.ConstantDecl (trans_constant_body cb))) ->
  typing Σ Γ (mkApps (tConst name instance) arguments) A ->
  quotient_eliminator declarations universes name instance = Some selected ->
  nth_error arguments selected = Some argument ->
  typed_relevant (Σ := Σ) Γ (aa_arg argument).
Proof.
  intros translated checked chosen lookup.
  destruct (annotated_mkApps_head checked) as [head_type head_typed].
  destruct (PCUICNormalSound.inversion_Const_parts head_typed) as [cb [declared _]].
  pose proof (translated name cb declared) as found.
  destruct (ComputationalSoundness.annotated_mkApps_argument checked lookup) as [assigned sorted].
  assert (relevant_sort : Sort.is_sprop (aa_sdom argument) = false).
  { unfold quotient_eliminator in chosen.
    destruct (template_quot_registered universes name); [|discriminate].
    rewrite found in chosen. cbn [trans_constant_body Ast.Env.cst_quot] in chosen.
    destruct (cst_quot cb) as [kind|] eqn:tag; [|discriminate].
    destruct kind; try discriminate.
    - destruct (TemplatePartial.template_quot_relevance (trans_constant_body cb) instance 5)
        as [[|]|] eqn:mark; try discriminate.
      injection chosen as <-.
      pose proof (TemplateConversionPartialEndpoint.template_quot_relevance_typed
        wfΣ hInj hNorm QuotLift declared tag eq_refl checked lookup assigned sorted) as reflected.
      rewrite mark in reflected. destruct (aa_sdom argument);
        cbn in *; first [reflexivity|discriminate].
    - destruct (TemplatePartial.template_quot_relevance (trans_constant_body cb) instance 4)
        as [[|]|] eqn:mark; try discriminate.
      injection chosen as <-.
      pose proof (TemplateConversionPartialEndpoint.template_quot_relevance_typed
        wfΣ hInj hNorm QuotInd declared tag eq_refl checked lookup assigned sorted) as reflected.
      rewrite mark in reflected. destruct (aa_sdom argument);
        cbn in *; first [reflexivity|discriminate]. }
  eexists _, _. split; [exact assigned|]. now split.
Qed.

Local Lemma quotient_argument_origin declarations universes Γ source A name instance args selected argument :
  (forall kn cb, declared_constant Σ kn cb ->
    template_lookup declarations kn = Some (Ast.Env.ConstantDecl (trans_constant_body cb))) ->
  typing Σ Γ source A ->
  UntypedSpineNormal.spine_plain source ->
  strip_up source = source ->
  trans source = Ast.tApp (Ast.tConst name instance) args ->
  quotient_eliminator declarations universes name instance = Some selected ->
  nth_error args selected = Some argument ->
  { arguments & { a &
    (source = mkApps (tConst name instance) arguments) *
    ((map (fun arg => trans arg.(aa_arg)) arguments = args) *
    ((nth_error arguments selected = Some a) *
    ((trans (aa_arg a) = argument) * typed_relevant (Σ := Σ) Γ (aa_arg a)))) }}%type.
Proof.
  intros translated typed plain unlifted erased chosen selected_arg.
  destruct (TemplateDeltaFreeQuotSource.constant_spine_unlifted wfΣ hNorm hInj
    Γ _ A name instance args typed unlifted plain erased) as [arguments [shape <-]].
  rewrite nth_error_map in selected_arg.
  destruct (nth_error arguments selected) as [app_arg|] eqn:lookup; [|discriminate].
  injection selected_arg as <-.
  exists arguments, app_arg.
  split; [exact shape|]. split; [reflexivity|]. split; [exact lookup|].
  split; [reflexivity|].
  eapply quotient_argument_typed; [exact translated|now rewrite <- shape|exact chosen|exact lookup].
Qed.

Local Lemma quotient_argument_result declarations universes Γ source A name instance args selected argument residual :
  (forall kn cb, declared_constant Σ kn cb ->
    template_lookup declarations kn = Some (Ast.Env.ConstantDecl (trans_constant_body cb))) ->
  typing Σ Γ source A ->
  is_relevant typing Σ Γ A ->
  trans source = Ast.tApp (Ast.tConst name instance) args ->
  quotient_eliminator declarations universes name instance = Some selected ->
  nth_error args selected = Some argument ->
  (forall t, typed_relevant (Σ := Σ) Γ t -> trans t = argument ->
    reaches (Σ := Σ) Γ t residual) ->
  TemplateDeltaFreeSource.result (Σ := Σ) Γ source A
    (Some (Ast.tApp (Ast.tConst name instance)
      (firstn selected args ++ residual :: skipn (S selected) args))).
Proof.
  intros translated typed relevant erased chosen selected_arg reached.
  destruct (UntypedSpineNormal.spine_normal wfΣ hNorm hInj source Γ A typed)
    as [normal [normal_erased [converted plain]]].
  eapply (TemplateDeltaFreeSource.result_conversion wfΣ); [exact converted|].
  eapply (TemplateDeltaFreeSteps.result_strip_lifts wfΣ hNorm hInj).
  - exact (snd (conv_typing wfΣ _ _ _ _ converted)).
  - exact relevant.
  - intros B checked _.
    assert (core_plain : UntypedSpineNormal.spine_plain (strip_lifts normal)).
    { unfold UntypedSpineNormal.spine_plain, strip_lifts.
      now rewrite UntypedSpineNormal.strip_up_strip_lifts. }
    assert (unlifted : strip_up (strip_lifts normal) = strip_lifts normal).
    { pose proof (strip_lifts_unlifted normal). destruct (strip_lifts normal); try reflexivity; contradiction. }
    rewrite <- normal_erased, <- trans_strip_lifts in erased.
    destruct (quotient_argument_origin declarations universes Γ _ B name instance args selected argument
      translated checked core_plain unlifted erased chosen selected_arg)
      as [arguments [app_arg [shape [<- [lookup [same rel_arg]]]]]].
    rewrite shape in checked |- *.
    destruct (ComputationalSoundness.annotated_mkApps_argument checked lookup) as [assigned _].
    destruct (reached _ rel_arg same _ assigned) as [[target [target_erased target_conv]]].
    pose proof (template_spine_selected_split arguments selected app_arg lookup) as split_args.
    pose (replacement := mk_app_annot app_arg.(aa_name) app_arg.(aa_sdom) app_arg.(aa_scod)
      app_arg.(aa_dom) app_arg.(aa_cod) target).
    pose proof (ComputationalSoundness.mkApps_argument_comparison_sound wfΣ
      ltac:(rewrite <- split_args; exact checked)
      (fun T assigned => PCUICNormalSound.conversion_retype wfΣ target_conv assigned)) as whole.
    rewrite <- split_args in whole.
    apply sq. eexists. split; [|split; [exact (snd (conv_typing wfΣ _ _ _ _ whole))|exact whole]].
    rewrite trans_mkApps, map_app, <- firstn_map, skipn_map.
    cbn [replacement map aa_arg]. rewrite target_erased.
    destruct (firstn selected (map (fun a => trans (aa_arg a)) arguments)); reflexivity.
Qed.

Local Lemma contract_step_reaches declarations universes unfolds Γ depth source result :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_step declarations universes unfolds (K.read_context (trans_local Γ)) depth Relevant
    (K.read (length Γ) (trans source)) = Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated view scoped. revert source result.
  induction depth as [|depth IH]; intros source result relevant stepped;
    cbn [contract_step] in stepped;
    destruct (contract_redex declarations universes unfolds (K.read_context (trans_local Γ)) Relevant
      (K.read (length Γ) (trans source))) as [next|] eqn:base.
  1,3: injection stepped as <-; eapply contract_redex_reaches; eassumption.
  1: discriminate stepped.
  destruct (trans source) as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p receiver|defs n|defs n|w|x|str|u array default A|ind n|? ? ?]
    eqn:erased; try discriminate stepped.
  - destruct head as
      [i|name|key xs|s|t kind A|na A B|na A b|na v A b|fn xs
      |kn u|ind u|ind n u|ci p c branches|p c|defs index|defs index|w|x|str|u array default A|ind n|? ? ?];
      try discriminate stepped.
    all: try solve [
      lazymatch type of erased with
      | _ = Ast.tApp ?head ?arguments =>
        change (step_spine (fun t =>
          contract_step declarations universes unfolds (K.read_context (trans_local Γ))
            depth Relevant (K.encode t))
          (K.map_free (K.name_index (length Γ)) 0 head)
          (map (K.map_free (K.name_index (length Γ)) 0) arguments) = Some result) in stepped;
        destruct arguments as [|arg rest]; [discriminate stepped|];
        cbn [step_spine map K.map_free K.map_free_step Ast.isApp] in stepped;
        try discriminate stepped;
        change (option_map (fun next => K.encode (Ast.mkApps (K.syntax next)
          (map (K.map_free (K.name_index (length Γ)) 0) (arg :: rest))))
          (contract_step declarations universes unfolds (K.read_context (trans_local Γ))
            depth Relevant (K.read (length Γ) head)) = Some result) in stepped;
        assert (atomic : Ast.isApp head = false) by reflexivity;
        assert (reducible : match head with
          | Ast.tInd _ _ | Ast.tConstruct _ _ _ => False | _ => True end)
          by (exact I || (destruct depth; discriminate stepped));
        destruct (contract_step declarations universes unfolds (K.read_context (trans_local Γ))
          depth Relevant (K.read (length Γ) head)) as [next|] eqn:computed; [|discriminate];
        injection stepped as <-;
        eapply (encoded_spine_reaches Γ source head arg rest next);
        [exact relevant | exact erased | exact atomic | exact reducible | | reflexivity];
        intros subject typed same;
        exact (IH subject next typed ltac:(now rewrite same))
      end].
    all: try (change (None = Some result) in stepped; discriminate stepped).
    all: try solve [
      lazymatch type of erased with
      | _ = Ast.tApp (Ast.tApp _ _) ?args =>
        destruct args; discriminate stepped
      end].
    + assert (encoded_application : forall xs,
        K.syntax (K.read (length Γ) (Ast.tApp (Ast.tConst kn u) xs)) =
        Ast.tApp (Ast.tConst kn u)
          (map (K.map_free (K.name_index (length Γ)) 0) xs)).
      { reflexivity. }
      rewrite encoded_application in stepped.
      unfold step_quot_argument, step_selected_argument in stepped.
      destruct (quotient_eliminator declarations universes kn u) as [selected|] eqn:chosen; [|discriminate].
      rewrite step_argument_lookup, nth_error_map in stepped.
      destruct (nth_error args selected) as [argument|] eqn:selected_arg; [|discriminate].
      set (encode_arg := K.map_free (K.name_index (length Γ)) 0) in *.
      change (option_map (fun xs => K.encode (Ast.tApp (Ast.tConst kn u) xs))
        (option_map (fun next => firstn selected (map encode_arg args) ++ K.syntax next ::
          skipn (S selected) (map encode_arg args))
          (contract_step declarations universes unfolds (K.read_context (trans_local Γ))
            depth Relevant (K.read (length Γ) argument))) = Some result) in stepped.
      destruct (contract_step declarations universes unfolds (K.read_context (trans_local Γ))
        depth Relevant (K.read (length Γ) argument)) as [next|] eqn:reduced; [|discriminate].
      injection stepped as <-.
      assert (read_next : next = K.read (length Γ) (K.close (length Γ) next)).
      { destruct relevant as (carrier & carrier_sort & typed & sorted & relevant_sort).
        destruct (UntypedSpineNormal.spine_normal wfΣ hNorm hInj source Γ carrier typed)
          as [normal [normal_erased [converted plain]]].
        pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as normal_typed.
        destruct (UntypedSpineNormal.strip_lifts_typing normal_typed)
          as [T stripped].
        assert (core_plain : UntypedSpineNormal.spine_plain (strip_lifts normal)).
        { unfold UntypedSpineNormal.spine_plain, strip_lifts.
          now rewrite UntypedSpineNormal.strip_up_strip_lifts. }
        assert (unlifted : strip_up (strip_lifts normal) = strip_lifts normal).
        { pose proof (strip_lifts_unlifted normal).
          destruct (strip_lifts normal); try reflexivity; contradiction. }
        assert (core_erased : trans (strip_lifts normal) = Ast.tApp (Ast.tConst kn u) args).
        { now rewrite trans_strip_lifts, normal_erased, erased. }
        destruct (quotient_argument_origin declarations universes Γ _ T kn u args selected argument
          (fst translated) stripped core_plain unlifted core_erased chosen selected_arg)
          as [arguments [a [_ [_ [_ [same rel_arg]]]]]].
        rewrite <- same in reduced.
        exact (proj1 (IH _ _ rel_arg reduced)). }
      assert (read_spine :
        K.encode (Ast.tApp (Ast.tConst kn u)
          (firstn selected (map (K.map_free (K.name_index (length Γ)) 0) args) ++
            K.syntax next :: skipn (S selected) (map (K.map_free (K.name_index (length Γ)) 0) args))) =
        K.read (length Γ) (Ast.tApp (Ast.tConst kn u)
          (firstn selected args ++ K.close (length Γ) next :: skipn (S selected) args))).
      { pose proof (f_equal K.encode
          (encoded_application (firstn selected args ++ K.close (length Γ) next :: skipn (S selected) args))) as encoded.
        change (K.read (length Γ) (Ast.tApp (Ast.tConst kn u)
          (firstn selected args ++ K.close (length Γ) next :: skipn (S selected) args)) =
          K.encode (Ast.tApp (Ast.tConst kn u)
            (map encode_arg (firstn selected args ++
              K.close (length Γ) next :: skipn (S selected) args)))) in encoded.
        rewrite encoded.
        rewrite firstn_map, skipn_map, map_app. cbn [map].
        now rewrite read_next at 1. }
      fold encode_arg in read_spine. rewrite read_spine, K.close_read. split; [reflexivity|].
      destruct relevant as (carrier & carrier_sort & typed & sorted & nonproof).
      assert (carrier_relevant : is_relevant typing Σ Γ carrier).
      { exists carrier_sort. split; [exact sorted|constructor].
        destruct carrier_sort; cbn in *; first [reflexivity | discriminate]. }
      destruct (quotient_argument_result declarations universes Γ source carrier kn u args selected argument
        (K.close (length Γ) next) (fst translated) typed carrier_relevant erased chosen selected_arg)
        as [[target [target_erased [checked converted]]]].
      { intros arg rel same. rewrite <- same in reduced. exact (proj2 (IH _ _ rel reduced)). }
      intros T assigned. apply sq. exists target. split.
      * now injection target_erased.
      * exact (PCUICNormalSound.conversion_retype wfΣ converted assigned).
    + assert (encoded_block :
        K.map_free (K.name_index (length Γ)) 0 (Ast.tFix defs index) =
        Ast.tFix (read_block (length Γ) defs) index).
      { cbn [K.map_free K.map_free_step]. now rewrite Nat.add_0_r. }
      assert (encoded_fix : forall xs,
        K.syntax (K.read (length Γ) (Ast.tApp (Ast.tFix defs index) xs)) =
        Ast.tApp (Ast.tFix (read_block (length Γ) defs) index)
          (map (K.map_free (K.name_index (length Γ)) 0) xs)).
      { intro xs. change (Ast.tApp (K.map_free (K.name_index (length Γ)) 0 (Ast.tFix defs index))
          (map (K.map_free (K.name_index (length Γ)) 0) xs) =
          Ast.tApp (Ast.tFix (read_block (length Γ) defs) index)
            (map (K.map_free (K.name_index (length Γ)) 0) xs)).
        now rewrite encoded_block. }
      rewrite encoded_fix in stepped.
      unfold step_fix_argument, step_selected_argument in stepped.
      rewrite fix_argument_read in stepped.
      destruct (fix_argument_index defs index) as [selected|] eqn:chosen; [|discriminate].
      rewrite step_argument_lookup, nth_error_map in stepped.
      destruct (nth_error args selected) as [argument|] eqn:selected_arg; [|discriminate].
      set (encode_arg := K.map_free (K.name_index (length Γ)) 0) in *.
      change (option_map (fun xs => K.encode (Ast.tApp (Ast.tFix (read_block (length Γ) defs) index) xs))
        (option_map (fun next => firstn selected (map encode_arg args) ++ K.syntax next ::
          skipn (S selected) (map encode_arg args))
          (contract_step declarations universes unfolds (K.read_context (trans_local Γ))
            depth Relevant (K.read (length Γ) argument))) = Some result) in stepped.
      destruct (contract_step declarations universes unfolds (K.read_context (trans_local Γ))
        depth Relevant (K.read (length Γ) argument)) as [next|] eqn:reduced; [|discriminate].
      injection stepped as <-.
      assert (read_next : next = K.read (length Γ) (K.close (length Γ) next)).
      { destruct relevant as (carrier & carrier_sort & typed & sorted & relevant_sort).
        destruct (UntypedSpineNormal.spine_normal wfΣ hNorm hInj source Γ carrier typed)
          as [normal [normal_erased [converted plain]]].
        pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as normal_typed.
        destruct (UntypedSpineNormal.strip_lifts_typing normal_typed)
          as [T stripped].
        assert (unlifted : match strip_lifts normal with tUp _ _ _ => False | _ => True end).
        { pose proof (TemplateConversionPartialSoundness.strip_lifts_unlifted normal).
          destruct (strip_lifts normal); try exact I; contradiction. }
        assert (decomposed :
          AstUtils.decompose_app (trans (strip_lifts normal)) = (Ast.tFix defs index, args)).
        { now rewrite TemplateConversionPartialSoundness.trans_strip_lifts, normal_erased, erased. }
        destruct (plain_fix_origin Γ _ T defs index args stripped unlifted plain decomposed)
          as [mfix [arguments [shape [defs_eq args_eq]]]].
        rewrite shape in stripped.
        rewrite defs_eq in chosen.
        rewrite args_eq, nth_error_map in selected_arg.
        destruct (nth_error arguments selected) as [a|] eqn:lookup; [|discriminate].
        injection selected_arg as <-.
        exact (proj1 (IH _ _ (fix_argument_typed Γ _ _ _ _ _ _ stripped chosen lookup) reduced)). }
      assert (read_spine :
        K.encode (Ast.tApp (Ast.tFix (read_block (length Γ) defs) index)
          (firstn selected (map (K.map_free (K.name_index (length Γ)) 0) args) ++
            K.syntax next :: skipn (S selected) (map (K.map_free (K.name_index (length Γ)) 0) args))) =
        K.read (length Γ) (Ast.tApp (Ast.tFix defs index)
          (firstn selected args ++ K.close (length Γ) next :: skipn (S selected) args))).
      { pose proof (f_equal K.encode
          (encoded_fix (firstn selected args ++ K.close (length Γ) next :: skipn (S selected) args))) as encoded.
        change (K.read (length Γ) (Ast.tApp (Ast.tFix defs index)
          (firstn selected args ++ K.close (length Γ) next :: skipn (S selected) args)) =
          K.encode (Ast.tApp (Ast.tFix (read_block (length Γ) defs) index)
            (map encode_arg (firstn selected args ++
              K.close (length Γ) next :: skipn (S selected) args)))) in encoded.
        rewrite encoded.
        rewrite firstn_map, skipn_map, map_app. cbn [map].
        now rewrite read_next at 1. }
      fold encode_arg in read_spine. rewrite read_spine, K.close_read. split; [reflexivity|].
      destruct relevant as (carrier & carrier_sort & typed & sorted & nonproof).
      assert (carrier_relevant : is_relevant typing Σ Γ carrier).
      { exists carrier_sort. split; [exact sorted|constructor].
        destruct carrier_sort; cbn in *; first [reflexivity | discriminate]. }
      assert (raw_shape : AstUtils.decompose_app (trans source) = (Ast.tFix defs index, args)).
      { now rewrite erased. }
      destruct (fix_argument_result Γ source carrier defs index args selected argument
        (K.close (length Γ) next) typed carrier_relevant raw_shape chosen selected_arg)
        as [[target [target_erased [checked converted]]]].
      { intros arg rel same. rewrite <- same in reduced. exact (proj2 (IH _ _ rel reduced)). }
      intros T assigned. apply sq. exists target. split.
      * now injection target_erased.
      * exact (PCUICNormalSound.conversion_retype wfΣ converted assigned).
  - change ((if relevant_case declarations ci then
      option_map (fun next => K.encode (Ast.tCase ci
        (Ast.map_predicate_k id (K.map_free (K.name_index (length Γ))) 0 p)
        (K.syntax next) (Ast.map_branches_k (K.map_free (K.name_index (length Γ))) 0 branches)))
        (contract_step declarations universes unfolds (K.read_context (trans_local Γ)) depth Relevant
          (K.read (length Γ) c))
      else None) = Some result) in stepped.
    destruct (relevant_case declarations ci) eqn:allowed; [|discriminate stepped].
    destruct (contract_step declarations universes unfolds (K.read_context (trans_local Γ)) depth Relevant
      (K.read (length Γ) c)) as [next|] eqn:reduced; [|discriminate stepped].
    injection stepped as <-.
    assert (plain : forall t, unlifted t -> typed_relevant (Σ := Σ) Γ t ->
      trans t = Ast.tCase ci p c branches ->
      next = K.read (length Γ) (K.close (length Γ) next) /\
      reaches (Σ := Σ) Γ t (Ast.tCase ci p (K.close (length Γ) next) branches)).
    { intros t unlifted_t tr same.
      destruct t as [index|var|ev es|s|s s' T|na sa sb C D|na sa sb C D body|na sb value C body D
        |na sa sb C D f a|kn u|ind u args|ind k u args|info pred receiver brs
        |proj u params sort receiver|defs index|defs index|prim|T s' f|ind n|? ? ?];
        try contradiction unlifted_t; try solve [cbn in same; discriminate same].
      all: try solve [cbn in same; destruct (trans f); discriminate same].
      all: try solve [cbn in same; destruct (map trans args); discriminate same].
      all: try solve [destruct prim as [? []]; discriminate same].
      injection same as info_eq pred_eq receiver_eq branches_eq. subst info.
      destruct tr as (carrier & carrier_sort & typed & sorted & relevant_sort).
      destruct (ComputationalSoundness.annotated_case_parts typed)
        as [ps [md [idecl [declared [returned [scrutinee [side checked_branches]]]]]]].
      destruct (template_view_eliminable _ _ view ci.(ci_ind) md idecl declared
        (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed declared))
        as [rawmd [rawid [[block metadata] lookup]]].
      unfold relevant_case in allowed. rewrite lookup in allowed.
      rewrite (TemplateConversionCase.template_translated_relevance _ _ _ _ _ _ metadata) in allowed.
      apply ReflectEq.eqb_eq in allowed.
      destruct (TemplateConversionPartialEndpoint.template_case_scrutinee_relevant
        wfΣ hInj hNorm declared allowed typed scrutinee) as [r [receiver_sorted [receiver_relevance]]].
      assert (receiver_relevant : typed_relevant (Σ := Σ) Γ receiver).
      { eexists _, r. split; [exact scrutinee|]. split; [exact receiver_sorted|].
        destruct r; cbn in *; first [reflexivity | discriminate]. }
      rewrite <- receiver_eq in reduced.
      destruct (IH receiver next receiver_relevant reduced) as [encoded reached].
      split; [exact encoded|].
      intros A assigned.
      destruct (reached _ scrutinee) as [[target [erasure converted]]].
      constructor. exists (tCase ci pred target brs). split.
      - cbn [trans]. now rewrite pred_eq, erasure, branches_eq.
      - eapply (ComputationalSoundness.case_scrutinee_comparison_sound wfΣ assigned).
        intros T checked. exact (PCUICNormalSound.conversion_retype wfΣ converted checked). }
    destruct (reaches_encoded_receiver Γ _ _ next plain source relevant erased) as [encoded reached].
    assert (read_case :
      K.encode (Ast.tCase ci
        (Ast.map_predicate_k id (K.map_free (K.name_index (length Γ))) 0 p)
        (K.syntax next) (Ast.map_branches_k (K.map_free (K.name_index (length Γ))) 0 branches)) =
      K.read (length Γ) (Ast.tCase ci p (K.close (length Γ) next) branches)).
    { rewrite encoded at 1. reflexivity. }
    rewrite read_case, K.close_read. split; [reflexivity|exact reached].
  - change (option_map (fun next => K.encode (Ast.tProj p (K.syntax next)))
      (contract_step declarations universes unfolds (K.read_context (trans_local Γ)) depth Relevant
        (K.read (length Γ) receiver)) = Some result) in stepped.
    destruct (contract_step declarations universes unfolds (K.read_context (trans_local Γ)) depth Relevant
      (K.read (length Γ) receiver)) as [next|] eqn:reduced; [|discriminate stepped].
    injection stepped as <-.
    assert (projected : forall target, typed_relevant (Σ := Σ) Γ target ->
      trans target = Ast.tProj p receiver ->
      next = K.read (length Γ) (K.close (length Γ) next) /\
      reaches (Σ := Σ) Γ target (Ast.tProj p (K.close (length Γ) next))).
    { intros target target_relevant shape.
      assert (plain : forall t, unlifted t -> typed_relevant (Σ := Σ) Γ t ->
        trans t = Ast.tProj p receiver ->
        next = K.read (length Γ) (K.close (length Γ) next) /\
        reaches (Σ := Σ) Γ t (Ast.tProj p (K.close (length Γ) next))).
      { intros t unlifted_t typed same. destruct t; try contradiction unlifted_t;
          try solve [cbn in same; discriminate same].
        all: try solve [cbn in same; destruct (trans t3); discriminate same].
        all: try solve [cbn in same; destruct (map trans args); discriminate same].
        all: try solve [match goal with p : prim_val |- _ =>
            destruct p as [? []]; cbn in same; discriminate same end].
        injection same as projection_eq receiver_eq. subst p.
        destruct typed as (carrier & carrier_sort & typed & sorted & relevant_sort).
        destruct (annotated_projection_inversion typed)
          as [md [id [cd [pd [decl [instance_ok [receiver_typed _]]]]]]].
        assert (carrier_relevant : is_relevant typing Σ Γ carrier).
        { exists carrier_sort. split; [exact sorted|].
          constructor. destruct carrier_sort; try discriminate relevant_sort; reflexivity. }
        destruct (TemplateConversionPartialEndpoint.template_projection_scrutinee_relevant
          wfΣ hInj hNorm typed carrier_relevant receiver_typed)
          as [r [receiver_sorted [receiver_relevance]]].
        assert (receiver_relevant : typed_relevant (Σ := Σ) Γ t).
        { eexists _, r. split; [exact receiver_typed|]. split; [exact receiver_sorted|].
          destruct r; cbn in *; first [reflexivity | discriminate]. }
        rewrite <- receiver_eq in reduced.
        destruct (IH t next receiver_relevant reduced) as [encoded reached].
        split; [exact encoded|now apply (reaches_proj wfΣ)]. }
        exact (reaches_encoded_receiver Γ _ _ next plain target target_relevant shape). }
    destruct (projected source relevant erased) as [encoded reached].
    assert (read_projection :
      K.encode (Ast.tProj p (K.syntax next)) =
      K.read (length Γ) (Ast.tProj p (K.close (length Γ) next))).
    { rewrite encoded at 1. reflexivity. }
    rewrite read_projection, K.close_read. split; [reflexivity|exact reached].
Qed.

Theorem contract_heads_reaches declarations universes unfolds Γ fuel source :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ source ->
  reaches (Σ := Σ) Γ source
    (K.close (length Γ) (contract_heads declarations universes unfolds
      (K.read_context (trans_local Γ)) fuel Relevant (K.read (length Γ) (trans source)))).
Proof.
  intros translated view scoped. revert source.
  induction fuel as [|fuel IH]; intros source relevant; cbn [contract_heads].
  - rewrite K.close_read. apply reaches_refl.
  - destruct (contract_step declarations universes unfolds (K.read_context (trans_local Γ))
      fuel Relevant (K.read (length Γ) (trans source))) as [next|] eqn:step.
    2:{ rewrite K.close_read. apply reaches_refl. }
    destruct (contract_step_reaches declarations universes unfolds Γ fuel source next translated view scoped relevant step)
      as [encoded reached].
    eapply reaches_trans; [exact wfΣ|exact relevant|exact reached|].
    intros target typed erased. specialize (IH target typed).
    now rewrite erased, <- encoded in IH.
Qed.

Local Lemma reduce_head_encoded_reaches declarations universes unfolds Γ source result :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ source ->
  reduce_head declarations universes unfolds (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) (trans source)) ↦ result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated view scoped relevant reduced.
  apply reduce_head_execution in reduced.
  remember (K.read (length Γ) (trans source)) as initial eqn:encoded in reduced.
  revert source relevant encoded.
  induction reduced as [subject stable|subject next residual advanced executed IH];
    intros source relevant encoded.
  - rewrite encoded, K.close_read. split; [reflexivity|apply reaches_refl].
  - subst subject. unfold head_step in advanced.
    rewrite (step_receivers_agrees _ _ _ _ _
      (receiver_depth (K.syntax (K.read (length Γ) (trans source)))) (Nat.le_refl _)) in advanced.
    destruct (contract_step_reaches declarations universes unfolds Γ
      (receiver_depth (K.syntax (K.read (length Γ) (trans source)))) source next
      translated view scoped relevant advanced) as [read_next reached].
    split.
    + destruct relevant as [A [s [typed [sorted nonproof]]]].
      destruct (reached A typed) as [[target [erased converted]]].
      assert (target_relevant : typed_relevant (Σ := Σ) Γ target).
      { exists A, s. exact ((snd (conv_typing wfΣ _ _ _ _ converted)), (sorted, nonproof)). }
      refine (proj1 (IH target target_relevant _)). now rewrite erased.
    + eapply reaches_trans; [exact wfΣ|exact relevant|exact reached|].
      intros target typed erased. refine (proj2 (IH target typed _)). now rewrite erased.
Qed.

Theorem reduce_head_reaches declarations universes unfolds Γ source result :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ source ->
  reduce_head declarations universes unfolds (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) (trans source)) ↦ result ->
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated view scoped relevant evaluated.
  exact (proj2 (reduce_head_encoded_reaches declarations universes unfolds Γ source result
    translated view scoped relevant evaluated)).
Qed.

Theorem reduce_head_typed_result declarations universes unfolds Γ source A s result :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  typing Σ Γ source A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
  reduce_head declarations universes unfolds (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) (trans source)) ↦ result ->
  ∥ {target & (result = K.read (length Γ) (trans target)) *
    convSpec0 typing Σ Γ source target A} ∥.
Proof.
  intros translated view typed sorted relevant evaluated.
  pose proof (scoped_bodies_from_context Γ
    (closed_wf_local wfΣ (typing_wf_local typed))) as scoped.
  assert (source_relevant : typed_relevant (Σ := Σ) Γ source).
  { exists A, s. exact (typed, (sorted, relevant)). }
  destruct (reduce_head_encoded_reaches declarations universes unfolds Γ source result
    translated view scoped source_relevant evaluated) as [encoded reachable].
  destruct (reachable A typed) as [[target [erased conversion]]].
  constructor. exists target. split; [now rewrite erased|exact conversion].
Qed.

Local Lemma join_same_erasure Γ t u : trans t = trans u ->
  TemplateConversionJoin.template_erased_join Σ Γ Γ t u.
Proof.
  intros same.
  apply (TemplateConversionPartialSoundness.template_partial_shortcut_sound wfΣ hInj hNorm).
  rewrite same. apply TemplateConversionTwoContextsProgress.template_partial_shortcut_reflexive.
Qed.

Local Lemma equal_encoding_erasure size (t u : K.term) :
  eqb_template_term (K.syntax t) (K.syntax u) = true ->
  K.close size t = K.close size u.
Proof.
  destruct t as [t], u as [u]. cbn [K.syntax]. intros same.
  apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in same. now subst.
Qed.

Local Lemma join_reachable_residuals Γ left right lhs rhs :
  reaches (Σ := Σ) Γ left lhs -> reaches (Σ := Σ) Γ right rhs -> lhs = rhs ->
  TemplateConversionJoin.template_erased_join Σ Γ Γ left right.
Proof.
  intros left_run right_run same A B typed_left typed_right.
  destruct (left_run A typed_left) as [[t [et ct]]].
  destruct (right_run B typed_right) as [[u [eu cu]]].
  destruct (conv_typing wfΣ _ _ _ _ ct) as [_ typed_t].
  destruct (conv_typing wfΣ _ _ _ _ cu) as [_ typed_u].
  destruct (join_same_erasure Γ t u (eq_trans et (eq_trans same (eq_sym eu)))
    A B typed_t typed_u) as [[t' [u' [ct' [cu' equal]]]]].
  constructor. exists t', u'. split; [|split; [|exact equal]].
  - eapply conv_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed_left)|exact ct|exact ct'].
  - eapply conv_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed_right)|exact cu|exact cu'].
Qed.

(** The same residual test applies to values at a common carrier and
    to types at different sorts. An erased join retains both typings. *)
Local Lemma compare_heads_join declarations universes unfolds Γ fuel left right :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ left -> typed_relevant (Σ := Σ) Γ right ->
  compare_heads declarations universes unfolds (K.read_context (trans_local Γ)) fuel Relevant
    (K.read (length Γ) (trans left)) (K.read (length Γ) (trans right)) = true ->
  TemplateConversionJoin.template_erased_join Σ Γ Γ left right.
Proof.
  intros translated view scoped left_relevant right_relevant accepted.
  cbn [compare_heads] in accepted. apply Bool.orb_true_iff in accepted as [same|same].
  - apply (equal_encoding_erasure (length Γ)) in same. rewrite !K.close_read in same.
    now apply join_same_erasure.
  - eapply join_reachable_residuals.
    + eapply contract_heads_reaches; eassumption.
    + eapply contract_heads_reaches; eassumption.
    + now apply equal_encoding_erasure.
Qed.

Theorem compare_heads_sound declarations universes unfolds Γ fuel left right A s :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  scoped_local_bodies Γ ->
  typing Σ Γ left A -> typing Σ Γ right A -> typing Σ Γ A (tSort s) ->
  Sort.is_sprop s = false ->
  DeclarativeComparisonInjectivity Σ ->
  compare_heads declarations universes unfolds (K.read_context (trans_local Γ)) fuel Relevant
    (K.read (length Γ) (trans left)) (K.read (length Γ) (trans right)) = true ->
  ∥ convSpec0 typing Σ Γ left right A ∥.
Proof.
  intros translated view scoped typed_left typed_right sorted relevant comparison accepted.
  assert (left_relevant : typed_relevant (Σ := Σ) Γ left).
  { exists A, s. exact (typed_left, (sorted, relevant)). }
  assert (right_relevant : typed_relevant (Σ := Σ) Γ right).
  { exists A, s. exact (typed_right, (sorted, relevant)). }
  exact (TemplateConversionErasureCoherence.template_erased_join_conversion
    wfΣ hInj hHeads hNorm comparison
    (compare_heads_join declarations universes unfolds Γ fuel left right translated view scoped
      left_relevant right_relevant accepted) typed_left typed_right (chain_nil Σ Γ A)).
Qed.

Theorem compare_sorted_types_sound declarations universes unfolds Γ fuel left right sLeft sRight :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  typing Σ Γ left (tSort sLeft) -> typing Σ Γ right (tSort sRight) ->
  DeclarativeComparisonInjectivity Σ ->
  compare_heads declarations universes unfolds (K.read_context (trans_local Γ)) fuel Relevant
    (K.read (length Γ) (trans left)) (K.read (length Γ) (trans right)) = true ->
  ∥ Chain Σ Γ left right ∥.
Proof.
  intros translated view typed_left typed_right comparison accepted.
  pose proof (scoped_bodies_from_context Γ
    (closed_wf_local wfΣ (typing_wf_local typed_left))) as scoped.
  assert (sort_relevant : forall t s, typing Σ Γ t (tSort s) ->
    typed_relevant (Σ := Σ) Γ t).
  { intros t s typed. exists (tSort s), (Sort.super s).
    split; [exact typed|]. split.
    - exact (type_Sort Σ Γ s (typing_wf_local typed) (PCUICWfUniverses.typing_wf_sort wfΣ typed)).
    - now destruct s. }
  exact (TemplateConversionTwoContextsShortcuts.erased_join_type_chain
    wfΣ hInj hHeads hNorm comparison
    (compare_heads_join declarations universes unfolds Γ fuel left right translated view scoped
      (sort_relevant _ _ typed_left) (sort_relevant _ _ typed_right) accepted)
    typed_left typed_right).
Qed.

Theorem compare_at_sort_sound declarations universes unfolds Γ fuel left right A s :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  typing Σ Γ left A -> typing Σ Γ right A -> typing Σ Γ A (tSort s) ->
  DeclarativeComparisonInjectivity Σ ->
  compare_at_sort declarations universes unfolds (K.read_context (trans_local Γ)) fuel s
    (K.read (length Γ) (trans left)) (K.read (length Γ) (trans right)) = true ->
  ∥ convSpec0 typing Σ Γ left right A ∥.
Proof.
  intros translated view typed_left typed_right sorted comparison accepted.
  pose proof (scoped_bodies_from_context Γ
    (closed_wf_local wfΣ (typing_wf_local typed_left))) as scoped.
  unfold compare_at_sort in accepted.
  destruct (Sort.is_sprop s) eqn:proof_sort.
  - constructor. apply conv_PI; [exact typed_left|exact typed_right|].
    exists s. split; [exact sorted|].
    constructor. destruct s; try discriminate proof_sort; reflexivity.
  - eapply compare_heads_sound; eassumption.
Qed.

Theorem compare_head_residuals_sound declarations universes unfolds Γ left right A s :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  typing Σ Γ left A -> typing Σ Γ right A -> typing Σ Γ A (tSort s) ->
  DeclarativeComparisonInjectivity Σ ->
  compare_head_residuals declarations universes unfolds (K.read_context (trans_local Γ)) s
    (K.read (length Γ) (trans left)) (K.read (length Γ) (trans right)) ↦ true ->
  ∥ convSpec0 typing Σ Γ left right A ∥.
Proof.
  intros translated view typed_left typed_right sorted comparison computed.
  unfold compare_head_residuals in computed.
  destruct (Sort.is_sprop s) eqn:proof_sort.
  - constructor. apply conv_PI; [exact typed_left|exact typed_right|].
    exists s. split; [exact sorted|].
    constructor. destruct s; try discriminate proof_sort; reflexivity.
  - pose proof (scoped_bodies_from_context Γ
      (closed_wf_local wfΣ (typing_wf_local typed_left))) as scoped.
    destruct (eqb_template_term
      (K.syntax (K.read (length Γ) (trans left)))
      (K.syntax (K.read (length Γ) (trans right)))) eqn:same.
    { eapply (compare_heads_sound declarations universes unfolds Γ 0).
      1-8: eassumption. cbn [compare_heads]. now rewrite same. }
    apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in computed as [lhs [left_run tail]].
    apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in tail as [rhs [right_run returned]].
    destruct returned as [witness returned]. specialize (returned witness).
    change (eqb_template_term (K.syntax lhs) (K.syntax rhs) = true) in returned.
    assert (left_relevant : typed_relevant (Σ := Σ) Γ left).
    { exists A, s. exact (typed_left, (sorted, proof_sort)). }
    assert (right_relevant : typed_relevant (Σ := Σ) Γ right).
    { exists A, s. exact (typed_right, (sorted, proof_sort)). }
    pose proof (join_reachable_residuals Γ left right _ _
      (reduce_head_reaches declarations universes unfolds Γ left lhs translated view scoped
        left_relevant left_run)
      (reduce_head_reaches declarations universes unfolds Γ right rhs translated view scoped
        right_relevant right_run)
      (equal_encoding_erasure (length Γ) lhs rhs returned)) as joined.
    exact (TemplateConversionErasureCoherence.template_erased_join_conversion
      wfΣ hInj hHeads hNorm comparison joined typed_left typed_right (chain_nil Σ Γ A)).
Qed.


Local Lemma raw_singleton_plan_plain_under declarations Γ source T
    fields lhs rhs ci p receiver cd br :
  template_environment_view Σ declarations ->
  unlifted source -> typing Σ Γ source T ->
  raw_singleton_plan declarations (trans source) = Some (fields, lhs, rhs, ci, p, receiver, cd, br) ->
  ∥ { extension : context & { X : term & { Y : term & { s : sort &
    (fields ++ trans_local Γ = trans_local (extension ++ Γ)) × (lhs = trans X) × (rhs = trans Y) ×
    PCUICIrrelevantFields.assumptions_prop extension ×
    typing Σ (extension ++ Γ) X (tSort s) × typing Σ (extension ++ Γ) Y (tSort s) }}}} ∥.
Proof.
  intros view plain typed selected. unfold raw_singleton_plan, with_singleton in selected.
  revert fields lhs rhs ci p receiver cd br selected.
  destruct source as [index|var|ev es|s|s s' subject_type|na sa sb C D|na sa sb C D body|na sb value C body D
    |na sa sb C D f a|kn u|ind u args|ind k u args|ci predicate receiver branches
    |p u params sort receiver|defs index|defs index|prim|T' s' f|ind n|? ? ?];
    intros fields lhs rhs raw_ci raw_p raw_receiver raw_cd raw_br selected; try contradiction plain;
    try solve [cbn [trans] in selected; discriminate selected].
  all: try solve [cbn [trans] in selected; destruct (trans f);
    discriminate selected].
  all: try solve [cbn [trans] in selected; destruct (map trans args);
    discriminate selected].
  all: try solve [destruct prim as [? []]; discriminate selected].
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md [body [declared [returned [scrutinee [side checked_branches]]]]]]].
  destruct (template_view_eliminable _ _ view ci.(ci_ind) md body declared
    (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed declared))
    as [rawmd [rawbody [[block metadata] lookup]]].
  cbn [trans] in selected.
  destruct branches as [|br [|br' branches]]; cbn [map] in selected;
    try solve [discriminate selected].
  rewrite lookup, (TemplateConversionCase.template_translated_relevance _ _ _ _ _ _ metadata)
    in selected.
  destruct (ind_relevance body) eqn:relevance;
    try solve [discriminate selected].
  destruct rawbody.(Ast.Env.ind_kelim) eqn:elimination;
    try solve [discriminate selected].
  rewrite (TemplateConversionEnvironment.template_translated_inductive_constructors
    _ _ _ _ _ _ metadata) in selected.
  destruct (ind_ctors body) as [|cd [|cd' cds]] eqn:ctors; cbn [map] in selected;
    try solve [discriminate selected].
  assert (permitted : forall r, is_allowed_ind_elimination body.(ind_kelim) r = true).
  { rewrite (TemplateConversionCase.template_translated_elimination _ _ _ _ _ _ metadata), elimination.
    reflexivity. }
  assert (constraints : PCUICDeepNormal.normal_case_constraints Σ ci predicate
    predicate.(psort) md body).
  { assert (same : predicate.(psort) = ps) by (destruct side; assumption).
    rewrite same. constructor; destruct side; assumption. }
  assert (branch_shape : PCUICEquality.eq_context_upto_names br.(bcontext)
    (cstr_branch_context ci.(ci_ind) md cd)).
  { destruct checked_branches as [count checked_branches].
    pose proof (f_equal (fun ctors => nth_error ctors 0) ctors) as constructor_zero.
    exact (fst (All_Forall.All2i_nth_error checked_branches constructor_zero
      (eq_refl : nth_error [br] 0 = Some br))). }
  pose (data := ({| PCUICDeepNormal.ic_mdecl := md; PCUICDeepNormal.ic_idecl := body;
    PCUICDeepNormal.ic_cdecl := cd; PCUICDeepNormal.ic_branch := br;
    PCUICDeepNormal.ic_declared := declared; PCUICDeepNormal.ic_relevance := relevance;
    PCUICDeepNormal.ic_elimination := permitted; PCUICDeepNormal.ic_one_constructor := ctors;
    PCUICDeepNormal.ic_one_branch := eq_refl; PCUICDeepNormal.ic_constraints := constraints;
    PCUICDeepNormal.ic_branch_context := branch_shape |} : PCUICDeepNormal.irrelevant_case_data Σ Γ ci predicate receiver [br])).
  cbn [Ast.pinvert Ast.bcontext] in selected.
  fold (TemplateConversionCase.template_erased_predicate predicate) in selected.
  fold (TemplateConversionCase.template_erased_branch br) in selected.
  pose proof (TemplateConversionSingleton.template_singleton_motive_application
    wfΣ data typed block metadata) as motive_application.
  pose proof (TemplateConversionSingleton.template_singleton_branch_application
    wfΣ data typed block metadata) as branch_application.
  cbn [data PCUICDeepNormal.ic_mdecl PCUICDeepNormal.ic_cdecl PCUICDeepNormal.ic_branch] in branch_application.
  unfold TemplateConversionCase.template_erased_branch in branch_application.
  cbn [Ast.bcontext] in branch_application.
  rewrite motive_application, branch_application in selected.
  rewrite TemplateConversionSingleton.template_constructor_proof_fields in selected.
  destruct (constructor_fields_are_proofs cd) eqn:proof_fields;
    try solve [discriminate selected].
  cbv beta iota zeta in selected.
  pose proof (TemplateConversionSingleton.template_singleton_context_trans data) as context_trans.
  cbn [data PCUICDeepNormal.ic_mdecl PCUICDeepNormal.ic_idecl PCUICDeepNormal.ic_branch
    PCUICDeepNormal.ic_cdecl] in context_trans.
  cbn [data PCUICDeepNormal.ic_idecl PCUICDeepNormal.ic_mdecl] in selected.
  injection selected as <- <- <- _ _ _ _ _.
  change (trans_local (PCUICDeepNormal.ic_context data) =
    trans_local (case_branch_context_gen ci md predicate.(pparams)
      predicate.(puinst) (forget_types br.(bcontext)) cd) ++ trans_local Γ) in context_trans.
  rewrite <- context_trans.
  rewrite trans_local_length.
  lazymatch goal with
  | |- context[shared_lift0 ?n (trans ?a)] =>
    change (shared_lift0 n (trans a)) with (Ast.lift n 0 (trans a))
  end.
  rewrite <- trans_lift.
  destruct (ComputationalCertification.certification_case_data_typing_from_source wfΣ data typed)
    as [receiver_type [irrelevant [case_type [wf_context [lhs_typed rhs_typed]]]]].
  constructor. exists ((case_branch_result ci data.(PCUICDeepNormal.ic_mdecl)
    data.(PCUICDeepNormal.ic_idecl) predicate data.(PCUICDeepNormal.ic_branch)
    data.(PCUICDeepNormal.ic_cdecl)).1),
    (PCUICDeepNormal.ic_left data), (PCUICDeepNormal.ic_right data), predicate.(psort).
  repeat split; try reflexivity; try assumption.
  unfold case_branch_result. rewrite PCUICCases.case_branch_type_fst.
  apply (PCUICIrrelevantFields.irrelevant_branch_fields (wfΣ := wfΣ)
    declared relevance permitted).
  - rewrite ctors. reflexivity.
  - exact proof_fields.
  - exact branch_shape.
Qed.

Local Lemma raw_singleton_plan_typed_under declarations Γ source T
    fields lhs rhs ci p receiver cd br :
  template_environment_view Σ declarations -> typing Σ Γ source T ->
  raw_singleton_plan declarations (trans source) = Some (fields, lhs, rhs, ci, p, receiver, cd, br) ->
  ∥ { extension : context & { X : term & { Y : term & { s : sort &
    (fields ++ trans_local Γ = trans_local (extension ++ Γ)) × (lhs = trans X) × (rhs = trans Y) ×
    PCUICIrrelevantFields.assumptions_prop extension ×
    typing Σ (extension ++ Γ) X (tSort s) × typing Σ (extension ++ Γ) Y (tSort s) }}}} ∥.
Proof.
  intros view typed selected.
  destruct (UntypedSpineNormal.strip_lifts_typing typed) as [A core_typed].
  eapply raw_singleton_plan_plain_under; [exact view| |exact core_typed|].
  - exact (TemplateConversionPartialSoundness.strip_lifts_unlifted source).
  - now rewrite trans_strip_lifts.
Qed.

Local Lemma raw_singleton_plan_typed declarations Γ source T
    fields lhs rhs ci p receiver cd br :
  template_environment_view Σ declarations -> typing Σ Γ source T ->
  raw_singleton_plan declarations (trans source) = Some (fields, lhs, rhs, ci, p, receiver, cd, br) ->
  ∥ { Δ : context & { X : term & { Y : term & { s : sort &
    (fields ++ trans_local Γ = trans_local Δ) × (lhs = trans X) × (rhs = trans Y) ×
    typing Σ Δ X (tSort s) × typing Σ Δ Y (tSort s) }}}} ∥.
Proof.
  intros view typed planned.
  destruct (raw_singleton_plan_typed_under declarations Γ source T fields lhs rhs ci p receiver cd br
    view typed planned) as [(extension & X & Y & s & context_eq & left & right & fields_proofs & lhs_typed & rhs_typed)].
  constructor. exists (extension ++ Γ), X, Y, s. now repeat split.
Qed.

Local Lemma singleton_case_ordinary_stable declarations universes unfolds Γ ci p c brs :
  relevant_case declarations ci = false ->
  head_step declarations universes unfolds (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans (tCase ci p c brs))) = None.
Proof.
  intro irrelevant.
  unfold head_step.
  cbn [trans K.read K.read_at K.map_free_shared syntax_equal K.syntax K.map_free K.map_free_step
    step_receivers].
  rewrite irrelevant.
  unfold contract_redex, contract_application, contract_head, contract_spine,
    contract_fix, fix_contraction, contract_quot, contract_case, with_constructor_branch.
  cbn [K.syntax].
  unfold relevant_case in irrelevant.
  destruct (template_inductive declarations (ci_ind ci)) as [[md id]|] eqn:lookup;
    cbv beta iota zeta in *.
  - destruct (Ast.Env.ind_relevance id); try discriminate.
    lazymatch goal with
    | |- context[AstUtils.decompose_app ?receiver] =>
        destruct (AstUtils.decompose_app receiver) as [hd args]; destruct hd; reflexivity
    end.
  - reflexivity.
Qed.

(** The operands in a certified singleton step are the operands actually
    submitted by the encoded contraction. *)
Lemma contract_certified_singleton declarations compare Γ ci p c brs T
    (d : PCUICDeepNormal.irrelevant_case_data Σ Γ ci p c brs) answer :
  trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations ->
  typing Σ Γ (tCase ci p c brs) T ->
  (constructor_fields_are_proofs d.(PCUICDeepNormal.ic_cdecl) = true ->
  compare (K.read_context (trans_local (PCUICDeepNormal.ic_context d)))
    (K.read (length (PCUICDeepNormal.ic_context d)) (trans (PCUICDeepNormal.ic_left d)))
    (K.read (length (PCUICDeepNormal.ic_context d)) (trans (PCUICDeepNormal.ic_right d))) ↦ Some answer) ->
  (forall unfolds, head_step declarations (template_universes Σ) unfolds
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans (tCase ci p c brs))) = None) /\
  contract_singleton_in_head declarations (template_universes Σ) compare
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans (tCase ci p c brs))) ↦
    (if (constructor_fields_are_proofs d.(PCUICDeepNormal.ic_cdecl) && answer && negb (eqb_template_term (trans (tCase ci p c brs))
        (trans (PCUICDeepNormal.ic_reduct d))))%bool then
      Some (K.read (length Γ) (trans (PCUICDeepNormal.ic_reduct d))) else None).
Proof.
  intros translated typed compared.
  destruct (template_declared_inductive wfΣ translated d.(PCUICDeepNormal.ic_declared))
    as [rawmd [rawid [[block metadata] lookup]]].
  assert (irrelevant : relevant_case declarations ci = false).
  { unfold relevant_case. rewrite lookup, (template_translated_relevance _ _ _ _ _ _ metadata),
      d.(PCUICDeepNormal.ic_relevance). reflexivity. }
  split.
  { intro unfolds. now apply singleton_case_ordinary_stable. }
  assert (root :
    contract_singleton_in_head declarations (template_universes Σ) compare
      (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans (tCase ci p c brs))) =
    contract_singleton declarations compare
      (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans (tCase ci p c brs)))).
  { unfold contract_singleton_in_head.
    cbn [trans K.read K.read_at K.map_free_shared syntax_equal K.syntax K.map_free K.map_free_step
      contract_singleton_receiver].
    now rewrite irrelevant. }
  rewrite root, <- trans_local_length, contract_singleton_read.
  unfold raw_singleton_step.
  assert (plan :
    raw_singleton_plan declarations (trans (tCase ci p c brs)) =
      if constructor_fields_are_proofs d.(PCUICDeepNormal.ic_cdecl) then
      Some (trans_local (inst_case_branch_context p d.(PCUICDeepNormal.ic_branch)),
        trans (PCUICDeepNormal.ic_left d), trans (PCUICDeepNormal.ic_right d), ci,
        template_erased_predicate p, trans c,
        trans_constructor_body ci.(ci_ind).(inductive_mind)
          (length d.(PCUICDeepNormal.ic_mdecl).(ind_bodies))
          (length d.(PCUICDeepNormal.ic_mdecl).(ind_params))
          (Instance.of_level_instance (abstract_instance d.(PCUICDeepNormal.ic_mdecl).(ind_universes)))
          d.(PCUICDeepNormal.ic_cdecl), template_erased_branch d.(PCUICDeepNormal.ic_branch)) else None).
  { unfold raw_singleton_plan, with_singleton.
    change (trans (tCase ci p c brs)) with
      (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)).
    pose proof (raw_branches := f_equal (map template_erased_branch) d.(PCUICDeepNormal.ic_one_branch)).
    rewrite raw_branches. cbn [map].
    rewrite lookup, (template_translated_relevance _ _ _ _ _ _ metadata),
      d.(PCUICDeepNormal.ic_relevance),
      (template_translated_inductive_constructors _ _ _ _ _ _ metadata),
      d.(PCUICDeepNormal.ic_one_constructor),
      (template_singleton_permission d rawid metadata).
    cbn [map].
    rewrite template_constructor_proof_fields.
    destruct (constructor_fields_are_proofs d.(PCUICDeepNormal.ic_cdecl)); [|reflexivity].
    change (Ast.pinvert (template_erased_predicate p)) with (Some (map trans p.(pindices))).
    cbv beta iota zeta.
    unfold template_erased_branch at 1. cbn [Ast.bcontext].
    rewrite (template_singleton_motive_application wfΣ d typed block metadata).
    rewrite (template_singleton_branch_application wfΣ d typed block metadata).
    cbv beta iota zeta.
    rewrite <- (template_singleton_branch_context d).
    rewrite trans_local_length.
    unfold shared_lift0, shared_lift, syntax_equal.
    now rewrite <- trans_lift. }
  rewrite plan.
  destruct (constructor_fields_are_proofs d.(PCUICDeepNormal.ic_cdecl)) eqn:proof_fields;
    [|apply hasdef_ret].
  specialize (compared eq_refl).
  rewrite <- (template_singleton_branch_context d), <- (template_singleton_context_trans d).
  rewrite trans_local_length.
  eapply hasdef_bind; [exact compared|].
  destruct answer; cbn beta iota zeta; [|apply hasdef_ret].
  rewrite template_singleton_branch_context.
  rewrite singleton_reduct_read.
  2: { rewrite trans_local_length. unfold trans_constructor_body, abstract_block_context.
    cbn [Ast.Env.cstr_args].
    rewrite MRList.mapi_length, trans_local_length, inst_case_branch_context_length.
    pose proof (All_Forall.All2_length d.(PCUICDeepNormal.ic_branch_context)) as same.
    now rewrite cstr_branch_context_length in same. }
  2: { unfold template_erased_branch. cbn [Ast.bcontext].
    now rewrite length_map, trans_local_length, inst_case_branch_context_length. }
  destruct (template_singleton_reduct_trans d) as [values [built reduced]].
  rewrite <- (template_singleton_branch_context d), built.
  cbn [option_map Ast.bbody template_erased_branch].
  rewrite reduced, trans_local_length.
  assert (same_probe :
    eqb_template_term (K.syntax (K.read (length Γ) (trans (tCase ci p c brs))))
      (K.syntax (K.read (length Γ) (trans (PCUICDeepNormal.ic_reduct d)))) =
    eqb_template_term (trans (tCase ci p c brs)) (trans (PCUICDeepNormal.ic_reduct d))).
  { destruct (eqb_template_term _ _) eqn:encoded, (eqb_template_term
      (trans (tCase ci p c brs)) (trans (PCUICDeepNormal.ic_reduct d))) eqn:raw;
      try reflexivity.
    - apply (ReflectEq.elimP (eqb_template_term_spec _ _)) in encoded.
      apply (f_equal K.encode) in encoded.
      change (K.read (length Γ) (trans (tCase ci p c brs)) =
        K.read (length Γ) (trans (PCUICDeepNormal.ic_reduct d))) in encoded.
      apply (f_equal (K.close (length Γ))) in encoded.
      rewrite !K.close_read in encoded.
      rewrite eqb_template_term_physical in raw by exact encoded. discriminate.
    - apply (ReflectEq.elimP (eqb_template_term_spec _ _)) in raw.
      rewrite raw, eqb_template_term_physical in encoded by reflexivity. discriminate. }
  rewrite same_probe.
  destruct (eqb_template_term (trans (tCase ci p c brs))
    (trans (PCUICDeepNormal.ic_reduct d))); apply hasdef_ret.
Qed.

Local Lemma contract_singleton_defined_under_proof_fields declarations compare Γ source T :
  template_environment_view Σ declarations -> typing Σ Γ source T ->
  (forall extension X Y s, PCUICIrrelevantFields.assumptions_prop extension ->
    typing Σ (extension ++ Γ) X (tSort s) -> typing Σ (extension ++ Γ) Y (tSort s) ->
    defined (compare (K.read_context (trans_local (extension ++ Γ)))
      (K.read (length (extension ++ Γ)) (trans X)) (K.read (length (extension ++ Γ)) (trans Y)))) ->
  defined (contract_singleton declarations compare (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans source))).
Proof.
  intros view typed compare_defined.
  rewrite <- trans_local_length, contract_singleton_read.
  unfold raw_singleton_step.
  destruct (raw_singleton_plan declarations (trans source)) as [plan|] eqn:planned.
  2: constructor.
  destruct plan as [[[[[[[fields lhs] rhs] ci] p] receiver] cd] br].
  destruct (raw_singleton_plan_typed_under declarations Γ source T
    fields lhs rhs ci p receiver cd br view typed planned)
    as [[extension [X [Y [s [ctx [left [right [fields_proofs [lhs_typed rhs_typed]]]]]]]]]].
  cbn beta iota zeta. rewrite ctx, left, right, trans_local_length.
  cbn [p_bind]. exists (compare_defined extension X Y s fields_proofs lhs_typed rhs_typed). constructor.
Qed.

Theorem contract_singleton_defined_under declarations compare Γ source T :
  template_environment_view Σ declarations -> typing Σ Γ source T ->
  (forall extension X Y s, typing Σ (extension ++ Γ) X (tSort s) -> typing Σ (extension ++ Γ) Y (tSort s) ->
    defined (compare (K.read_context (trans_local (extension ++ Γ)))
      (K.read (length (extension ++ Γ)) (trans X)) (K.read (length (extension ++ Γ)) (trans Y)))) ->
  defined (contract_singleton declarations compare (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans source))).
Proof.
  intros view typed compares.
  apply (contract_singleton_defined_under_proof_fields declarations compare Γ source T view typed).
  intros extension X Y s _ left right. exact (compares extension X Y s left right).
Qed.

Theorem contract_singleton_defined declarations compare Γ source T :
  template_environment_view Σ declarations -> typing Σ Γ source T ->
  (forall Δ X Y s, typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
    defined (compare (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)))) ->
  defined (contract_singleton declarations compare (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans source))).
Proof.
  intros view typed compare_defined.
  exact (contract_singleton_defined_under declarations compare Γ source T view typed
    (fun extension => compare_defined (extension ++ Γ))).
Qed.

Local Lemma raw_singleton_reaches declarations compare Γ source result :
  template_environment_view Σ declarations ->
  (forall Δ X Y s,
    typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
    compare (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X))
      (K.read (length Δ) (trans Y)) ↦ Some true ->
    ∥ convSpec0 typing Σ Δ X Y (tSort s) ∥) ->
  unlifted source ->
  typed_relevant (Σ := Σ) Γ source ->
  raw_singleton_step declarations compare (trans_local Γ) (trans source) ↦ Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros view comparison plain relevant computed.
  unfold raw_singleton_step, raw_singleton_plan, with_singleton in computed.
  destruct source as [index|var|ev es|s|s s' T|na sa sb C D|na sa sb C D body|na sb value C body D
    |na sa sb C D f a|kn u|ind u args|ind k u args|ci predicate receiver branches
    |p u params sort receiver|defs index|defs index|prim|T s' f|ind n|? ? ?]; try contradiction plain;
    try solve [cbn [trans] in computed; apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in computed; discriminate computed].
  all: try solve [cbn [trans] in computed; destruct (trans f);
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in computed; discriminate computed].
  all: try solve [cbn [trans] in computed; destruct (map trans args);
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in computed; discriminate computed].
  all: try solve [destruct prim as [? []]; apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in computed; discriminate computed].
  destruct relevant as (T & s & typed & sorted & nonproof).
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md [body [declared [returned [scrutinee [side checked_branches]]]]]]].
  destruct (template_view_eliminable _ _ view ci.(ci_ind) md body declared
    (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed declared))
    as [rawmd [rawbody [[block metadata] lookup]]].
  cbn [trans] in computed.
  destruct branches as [|br [|br' branches]]; cbn [map] in computed;
    try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in computed; discriminate computed].
  rewrite lookup, (TemplateConversionCase.template_translated_relevance _ _ _ _ _ _ metadata)
    in computed.
  destruct (ind_relevance body) eqn:relevance;
    try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in computed; discriminate computed].
  destruct rawbody.(Ast.Env.ind_kelim) eqn:elimination;
    try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in computed; discriminate computed].
  rewrite (TemplateConversionEnvironment.template_translated_inductive_constructors
    _ _ _ _ _ _ metadata) in computed.
  destruct (ind_ctors body) as [|cd [|cd' cds]] eqn:ctors; cbn [map] in computed;
    try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in computed; discriminate computed].
  assert (permitted : forall r, is_allowed_ind_elimination body.(ind_kelim) r = true).
  { rewrite (TemplateConversionCase.template_translated_elimination _ _ _ _ _ _ metadata), elimination.
    reflexivity. }
  assert (constraints : PCUICDeepNormal.normal_case_constraints Σ ci predicate
    predicate.(psort) md body).
  { assert (same : predicate.(psort) = ps) by (destruct side; assumption).
    rewrite same. constructor; destruct side; assumption. }
  assert (branch_shape : PCUICEquality.eq_context_upto_names br.(bcontext)
    (cstr_branch_context ci.(ci_ind) md cd)).
  { destruct checked_branches as [count checked_branches].
    pose proof (f_equal (fun ctors => nth_error ctors 0) ctors) as constructor_zero.
    exact (fst (All_Forall.All2i_nth_error checked_branches constructor_zero
      (eq_refl : nth_error [br] 0 = Some br))). }
  pose (data := ({| PCUICDeepNormal.ic_mdecl := md; PCUICDeepNormal.ic_idecl := body;
    PCUICDeepNormal.ic_cdecl := cd; PCUICDeepNormal.ic_branch := br;
    PCUICDeepNormal.ic_declared := declared; PCUICDeepNormal.ic_relevance := relevance;
    PCUICDeepNormal.ic_elimination := permitted; PCUICDeepNormal.ic_one_constructor := ctors;
    PCUICDeepNormal.ic_one_branch := eq_refl; PCUICDeepNormal.ic_constraints := constraints;
    PCUICDeepNormal.ic_branch_context := branch_shape |} : PCUICDeepNormal.irrelevant_case_data Σ Γ ci predicate receiver [br])).
  cbn [Ast.pinvert Ast.bcontext] in computed.
  fold (TemplateConversionCase.template_erased_predicate predicate) in computed.
  fold (TemplateConversionCase.template_erased_branch br) in computed.
  pose proof (TemplateConversionSingleton.template_singleton_motive_application
    wfΣ data typed block metadata) as motive_application.
  pose proof (TemplateConversionSingleton.template_singleton_branch_application
    wfΣ data typed block metadata) as branch_application.
  cbn [data PCUICDeepNormal.ic_mdecl PCUICDeepNormal.ic_cdecl PCUICDeepNormal.ic_branch] in branch_application.
  unfold TemplateConversionCase.template_erased_branch in branch_application.
  cbn [Ast.bcontext] in branch_application.
  rewrite motive_application, branch_application in computed.
  rewrite TemplateConversionSingleton.template_constructor_proof_fields in computed.
  destruct (constructor_fields_are_proofs cd) eqn:proof_fields;
    try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in computed; discriminate computed].
  cbv beta iota zeta in computed.
  pose proof (TemplateConversionSingleton.template_singleton_context_trans data) as context_trans.
  cbn [data PCUICDeepNormal.ic_mdecl PCUICDeepNormal.ic_idecl PCUICDeepNormal.ic_branch
    PCUICDeepNormal.ic_cdecl] in context_trans.
  cbn [data PCUICDeepNormal.ic_idecl PCUICDeepNormal.ic_mdecl] in computed.
  rewrite <- context_trans in computed.
  rewrite !trans_local_length in computed.
  lazymatch type of computed with
  | context[shared_lift0 ?n (trans ?t)] =>
      change (shared_lift0 n (trans t)) with (Ast.lift n 0 (trans t)) in computed
  end.
  rewrite <- trans_lift in computed.
  fold (PCUICDeepNormal.ic_left data) in computed.
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ computed)
    as [answer [checked finished]].
  destruct answer as [[|]|]; try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in finished; discriminate finished].
  cbn beta iota in finished.
  destruct (ComputationalCertification.certification_case_data_typing_from_source wfΣ data typed)
    as [receiver_type [irrelevant [case_type [wf_context [lhs rhs]]]]].
  destruct (comparison _ _ _ _ lhs rhs checked) as [guard].
  pose proof (TemplateConversionSingleton.template_singleton_branch_context data) as fields_shape.
  cbn [data PCUICDeepNormal.ic_mdecl PCUICDeepNormal.ic_idecl PCUICDeepNormal.ic_branch
    PCUICDeepNormal.ic_cdecl] in fields_shape.
  rewrite singleton_reduct_read in finished.
  2: { rewrite fields_shape, trans_local_length.
       unfold trans_constructor_body, abstract_block_context. cbn [Ast.Env.cstr_args].
       rewrite MRList.mapi_length, trans_local_length, inst_case_branch_context_length.
       pose proof (All_Forall.All2_length branch_shape) as same_length.
       now rewrite cstr_branch_context_length in same_length. }
  2: { rewrite fields_shape. unfold TemplateConversionCase.template_erased_branch. cbn [Ast.bcontext].
       now rewrite length_map, trans_local_length, inst_case_branch_context_length. }
  destruct (TemplateConversionSingleton.template_singleton_reduct_trans data)
    as [values [values_eq reduct_eq]].
  cbn [data PCUICDeepNormal.ic_mdecl PCUICDeepNormal.ic_idecl PCUICDeepNormal.ic_branch
    PCUICDeepNormal.ic_cdecl] in values_eq, reduct_eq.
  rewrite values_eq in finished. cbn [option_map] in finished.
  change (Ast.bbody (template_erased_branch br)) with (trans br.(bbody)) in finished.
  fold Ast.subst in finished.
  rewrite reduct_eq in finished.
  destruct (eqb_template_term _ _) eqn:changed in finished;
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in finished; [discriminate|].
  injection finished as <-. rewrite K.close_read. split; [reflexivity|].
  intros A assigned.
  destruct (TemplateDeltaFreeCaseSource.result_singleton wfΣ typed data proof_fields guard)
    as [[target [shape [_ converted]]]].
  constructor. exists target. injection shape as <-.
  split; [reflexivity|exact (PCUICNormalSound.conversion_retype wfΣ converted assigned)].
Qed.

Theorem contract_singleton_reaches declarations compare Γ source result :
  template_environment_view Σ declarations ->
  (forall Δ X Y s,
    typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
    compare (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X))
      (K.read (length Δ) (trans Y)) ↦ Some true ->
    ∥ convSpec0 typing Σ Δ X Y (tSort s) ∥) ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_singleton declarations compare (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) (trans source)) ↦ Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros view comparison typed computed.
  rewrite <- trans_local_length in computed. rewrite contract_singleton_read in computed.
  refine (reaches_encoded_receiver Γ (trans source) _ result _ source typed eq_refl).
  intros target unlifted_target target_typed erased.
  eapply raw_singleton_reaches; [exact view|exact comparison|exact unlifted_target|exact target_typed|].
  now rewrite erased.
Qed.

Local Lemma plain_projection_receiver Γ source p raw :
  unlifted source -> typed_relevant (Σ := Σ) Γ source ->
  trans source = Ast.tProj p raw ->
  ∥ { u : _ & { params : _ & { s : _ & { receiver : term &
    (source = tProj p u params s receiver) × (trans receiver = raw) ×
    typed_relevant (Σ := Σ) Γ receiver }}}} ∥.
Proof.
  intros plain typed same.
  destruct source as [index|var|ev es|s|s s' A|na sa sb C D|na sa sb C D body|na sb v C body D
    |na sa sb C D f a|kn u|ind u args|ind k u args|info pred receiver branches
    |pr u params sort receiver|defs index|defs index|prim|A s' f|ind n|? ? ?]; try contradiction plain;
    try solve [cbn in same; discriminate same].
  all: try solve [cbn in same; destruct (trans f); discriminate same].
  all: try solve [cbn in same; destruct (map trans args); discriminate same].
  all: try solve [match goal with primitive : prim_val |- _ =>
      destruct primitive as [? []]; cbn in same; discriminate same end].
  injection same as projection_eq receiver_eq. subst pr.
  destruct typed as (carrier & carrier_sort & typed & sorted & relevant_sort).
  destruct (annotated_projection_inversion typed)
    as [md [id [cd [pd [decl [instance_ok [receiver_typed _]]]]]]].
  assert (carrier_relevant : is_relevant typing Σ Γ carrier).
  { exists carrier_sort. split; [exact sorted|].
    constructor. destruct carrier_sort; try discriminate relevant_sort; reflexivity. }
  destruct (TemplateConversionPartialEndpoint.template_projection_scrutinee_relevant
    wfΣ hInj hNorm typed carrier_relevant receiver_typed)
    as [r [receiver_sorted [receiver_relevance]]].
  constructor. exists u, params, sort, receiver.
  split; [reflexivity|]. split; [exact receiver_eq|].
  eexists _, r. split; [exact receiver_typed|]. split; [exact receiver_sorted|].
  destruct r; cbn in *; first [reflexivity | discriminate].
Qed.

Local Lemma relevant_projection_receiver Γ source p raw :
  typed_relevant (Σ := Σ) Γ source -> trans source = Ast.tProj p raw ->
  ∥ { receiver : term & (trans receiver = raw) × typed_relevant (Σ := Σ) Γ receiver } ∥.
Proof.
  intros typed erased.
  assert (strip_relevant : forall t, typed_relevant (Σ := Σ) Γ t ->
    typed_relevant (Σ := Σ) Γ (strip_lifts t)).
  { fix IH 1. intros t relevant.
    destruct t as [index|var|ev es|s|s s' A|na sa sb C D|na sa sb C D body|na sb v C body D
      |na sa sb C D f a|kn u|ind u args|ind k u args|info pred receiver branches
      |pr u params sort receiver|defs index|defs index|prim|A s' f|ind n|? ? ?];
      try exact relevant.
    - destruct relevant as (carrier & r & assigned & _).
      exact (IH A (typed_relevant_up wfΣ _ _ _ _ _ assigned)).
    - destruct relevant as (carrier & r & assigned & _).
      exact (IH f (typed_relevant_upA wfΣ hInj hNorm _ _ _ _ _ assigned)). }
  destruct (plain_projection_receiver Γ (strip_lifts source) p raw
    (TemplateConversionPartialSoundness.strip_lifts_unlifted source)
    (strip_relevant source typed) (eq_trans (trans_strip_lifts source) erased))
    as [[ui [ps [r [child [_ [same child_typed]]]]]]].
  constructor. exists child. exact (same, child_typed).
Qed.

Local Lemma encoded_projection_receiver_reaches Γ source p raw next :
  typed_relevant (Σ := Σ) Γ source ->
  trans source = Ast.tProj p raw ->
  (forall receiver, typed_relevant (Σ := Σ) Γ receiver -> trans receiver = raw ->
    next = K.read (length Γ) (K.close (length Γ) next) /\
    reaches (Σ := Σ) Γ receiver (K.close (length Γ) next)) ->
  next = K.read (length Γ) (K.close (length Γ) next) /\
  reaches (Σ := Σ) Γ source (Ast.tProj p (K.close (length Γ) next)).
Proof.
  intros typed erased receiver_step.
  refine (reaches_encoded_receiver Γ (Ast.tProj p raw)
    (Ast.tProj p (K.close (length Γ) next)) next _ source typed erased).
  intros t plain relevant shape.
  destruct (plain_projection_receiver Γ t p raw plain relevant shape)
    as [[u [params [s [receiver [-> [same receiver_typed]]]]]]].
  destruct (receiver_step receiver receiver_typed same) as [encoded reached].
  split; [exact encoded|now apply (reaches_proj wfΣ)].
Qed.

Local Lemma plain_relevant_case_receiver declarations Γ source T ci p c brs :
  template_environment_view Σ declarations ->
  unlifted source -> typing Σ Γ source T ->
  trans source = Ast.tCase ci p c brs ->
  relevant_case declarations ci = true ->
  ∥ { predicate : predicate term & { receiver : term & { branches : list (branch term) &
    (source = tCase ci predicate receiver branches) ×
    (TemplateConversionCase.template_erased_predicate predicate = p) × (trans receiver = c) ×
    (map TemplateConversionCase.template_erased_branch branches = brs) ×
    typed_relevant (Σ := Σ) Γ receiver }}} ∥.
Proof.
  intros view plain typed erased relevant.
  destruct source as [index|var|ev es|s|s s' A|na sa sb C D|na sa sb C D body|na sb v C body D
    |na sa sb C D f a|kn u|ind u args|ind k u args|info pred receiver branches
    |pr u params sort receiver|defs index|defs index|prim|A s' f|ind n|? ? ?];
    try contradiction plain; try solve [cbn in erased; discriminate erased].
  all: try solve [cbn in erased; destruct (trans f); discriminate erased].
  all: try solve [cbn in erased; destruct (map trans args); discriminate erased].
  all: try solve [destruct prim as [? []]; discriminate erased].
  injection erased as info_eq pred_eq receiver_eq branches_eq. subst info.
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md [idecl [declared [returned [scrutinee [side checked_branches]]]]]]].
  destruct (template_view_eliminable _ _ view ci.(ci_ind) md idecl declared
    (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed declared))
    as [rawmd [rawid [[block metadata] lookup]]].
  unfold relevant_case in relevant. rewrite lookup in relevant.
  rewrite (TemplateConversionCase.template_translated_relevance _ _ _ _ _ _ metadata) in relevant.
  apply ReflectEq.eqb_eq in relevant.
  destruct (TemplateConversionPartialEndpoint.template_case_scrutinee_relevant
    wfΣ hInj hNorm declared relevant typed scrutinee) as [r [receiver_sorted [receiver_relevance]]].
  constructor. exists pred, receiver, branches. split; [reflexivity|].
  split; [exact pred_eq|]. split; [exact receiver_eq|]. split; [exact branches_eq|].
  eexists _, r. split; [exact scrutinee|]. split; [exact receiver_sorted|].
  destruct r; cbn in *; first [reflexivity | discriminate].
Qed.

Local Lemma relevant_case_receiver declarations Γ source T ci p c brs :
  template_environment_view Σ declarations ->
  typing Σ Γ source T ->
  trans source = Ast.tCase ci p c brs ->
  relevant_case declarations ci = true ->
  ∥ { receiver : term & (trans receiver = c) * typed_relevant (Σ := Σ) Γ receiver } ∥.
Proof.
  intros view typed erased relevant.
  destruct (UntypedSpineNormal.strip_lifts_typing typed) as [A core].
  pose proof (TemplateConversionPartialSoundness.strip_lifts_unlifted source) as plain.
  rewrite <- trans_strip_lifts in erased.
  destruct (plain_relevant_case_receiver declarations Γ _ A ci p c brs
    view plain core erased relevant) as [[pred [receiver [branches [_ [_ [same [_ checked]]]]]]]].
  constructor. exists receiver. exact (same, checked).
Qed.

Local Lemma encoded_case_receiver_reaches declarations Γ source ci p c brs next :
  template_environment_view Σ declarations ->
  typed_relevant (Σ := Σ) Γ source ->
  trans source = Ast.tCase ci p c brs ->
  relevant_case declarations ci = true ->
  (forall receiver, typed_relevant (Σ := Σ) Γ receiver -> trans receiver = c ->
    next = K.read (length Γ) (K.close (length Γ) next) /\
    reaches (Σ := Σ) Γ receiver (K.close (length Γ) next)) ->
  next = K.read (length Γ) (K.close (length Γ) next) /\
  reaches (Σ := Σ) Γ source (Ast.tCase ci p (K.close (length Γ) next) brs).
Proof.
  intros view typed erased relevant receiver_step.
  assert (plain_case : forall t, unlifted t -> typed_relevant (Σ := Σ) Γ t ->
    trans t = Ast.tCase ci p c brs ->
    next = K.read (length Γ) (K.close (length Γ) next) /\
    reaches (Σ := Σ) Γ t (Ast.tCase ci p (K.close (length Γ) next) brs)).
  { intros t plain tr same.
    destruct tr as (A & s & assigned & sorted & nonproof).
    destruct (plain_relevant_case_receiver declarations Γ t A ci p c brs
      view plain assigned same relevant)
      as [[pred [receiver [branches [shape [pred_eq [receiver_eq [branches_eq receiver_typed]]]]]]]].
    subst t.
    destruct (receiver_step receiver receiver_typed receiver_eq) as [encoded reached].
    split; [exact encoded|].
    intros T checked.
    destruct receiver_typed as (Treceiver & r & scrutinee & _).
    destruct (reached _ scrutinee) as [[target [target_eq converted]]].
    constructor. exists (tCase ci pred target branches). split.
    - cbn [trans]. unfold TemplateConversionCase.template_erased_predicate in pred_eq.
      unfold TemplateConversionCase.template_erased_branch in branches_eq.
      now rewrite pred_eq, target_eq, branches_eq.
    - eapply (ComputationalSoundness.case_scrutinee_comparison_sound wfΣ checked).
      intros U typed_receiver. exact (PCUICNormalSound.conversion_retype wfΣ converted typed_receiver). }
  exact (reaches_encoded_receiver Γ _ _ next plain_case source typed erased).
Qed.

Local Lemma relevant_fix_argument Γ source defs index args selected argument :
  typed_relevant (Σ := Σ) Γ source ->
  trans source = Ast.tApp (Ast.tFix defs index) args ->
  fix_argument_index defs index = Some selected ->
  nth_error args selected = Some argument ->
  ∥ {a : term & (trans a = argument × typed_relevant (Σ := Σ) Γ a)} ∥.
Proof.
  intros [carrier [carrier_sort [typed [sorted marked]]]] erased chosen lookup.
  destruct (UntypedSpineNormal.spine_normal wfΣ hNorm hInj source Γ carrier typed)
    as [normal [normal_erased [converted plain]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as normal_typed.
  destruct (UntypedSpineNormal.strip_lifts_typing normal_typed) as [T stripped].
  assert (unlifted : match strip_lifts normal with tUp _ _ _ => False | _ => True end).
  { pose proof (TemplateConversionPartialSoundness.strip_lifts_unlifted normal).
    destruct (strip_lifts normal); try exact I; contradiction. }
  assert (decomposed :
    AstUtils.decompose_app (trans (strip_lifts normal)) = (Ast.tFix defs index, args)).
  { now rewrite TemplateConversionPartialSoundness.trans_strip_lifts, normal_erased, erased. }
  destruct (plain_fix_origin Γ _ T defs index args stripped unlifted plain decomposed)
    as [mfix [arguments [shape [defs_eq args_eq]]]].
  rewrite shape in stripped. rewrite defs_eq in chosen.
  rewrite args_eq, nth_error_map in lookup.
  destruct (nth_error arguments selected) as [a|] eqn:found; [|discriminate].
  injection lookup as lookup.
  constructor. exists (aa_arg a). split; [exact lookup|].
  exact (fix_argument_typed Γ _ _ _ _ _ _ stripped chosen found).
Qed.

Local Lemma relevant_quot_argument declarations universes Γ source name instance args selected argument :
  template_environment_view Σ declarations ->
  typed_relevant (Σ := Σ) Γ source ->
  trans source = Ast.tApp (Ast.tConst name instance) args ->
  quotient_eliminator declarations universes name instance = Some selected ->
  nth_error args selected = Some argument ->
  ∥ {a : term & (trans a = argument × typed_relevant (Σ := Σ) Γ a)} ∥.
Proof.
  intros view [carrier [carrier_sort [typed [sorted marked]]]] erased chosen lookup.
  destruct (UntypedSpineNormal.spine_normal wfΣ hNorm hInj source Γ carrier typed)
    as [normal [normal_erased [converted plain]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as normal_typed.
  destruct (UntypedSpineNormal.strip_lifts_typing normal_typed) as [T stripped].
  assert (core_plain : UntypedSpineNormal.spine_plain (strip_lifts normal)).
  { unfold UntypedSpineNormal.spine_plain, strip_lifts.
    now rewrite UntypedSpineNormal.strip_up_strip_lifts. }
  assert (unlifted : strip_up (strip_lifts normal) = strip_lifts normal).
  { pose proof (strip_lifts_unlifted normal).
    destruct (strip_lifts normal); try reflexivity; contradiction. }
  rewrite <- normal_erased, <- trans_strip_lifts in erased.
  destruct (quotient_argument_origin declarations universes Γ _ T name instance args selected argument
    (template_view_constant Σ declarations view) stripped core_plain unlifted erased chosen lookup)
    as [arguments [app_arg [_ [_ [_ [same relevant]]]]]].
  constructor. now exists (aa_arg app_arg).
Qed.

Local Lemma singleton_fix_argument_read declarations universes compare Γ defs index args :
  contract_singleton_in_head declarations universes compare (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (Ast.tApp (Ast.tFix defs index) args)) =
  match fix_argument_index defs index with
  | Some selected =>
      match nth_error args selected with
      | Some argument =>
          p_bind (contract_singleton_in_head declarations universes compare (K.read_context (trans_local Γ))
            Relevant (K.read (length Γ) argument)) (fun next =>
              p_ret (option_map (fun next => K.encode
                (Ast.tApp (Ast.tFix (read_block (length Γ) defs) index)
                  (firstn selected (map (K.map_free (K.name_index (length Γ)) 0) args) ++
                    K.syntax next :: skipn (S selected)
                      (map (K.map_free (K.name_index (length Γ)) 0) args)))) next))
      | None => p_ret None
      end
  | None => p_ret None
  end.
Proof.
  assert (block : K.map_free (K.name_index (length Γ)) 0 (Ast.tFix defs index) =
    Ast.tFix (read_block (length Γ) defs) index).
  { cbn [K.map_free K.map_free_step]. now rewrite Nat.add_0_r. }
  lazymatch goal with |- _ = ?rhs => change (contract_singleton_receiver declarations universes compare (K.read_context (trans_local Γ))
    (Ast.tApp (K.map_free (K.name_index (length Γ)) 0 (Ast.tFix defs index))
      (map (K.map_free (K.name_index (length Γ)) 0) args)) = rhs) end.
  rewrite block. cbn [contract_singleton_receiver].
  unfold singleton_fix_argument, singleton_selected_argument. rewrite fix_argument_read.
  destruct (fix_argument_index defs index) as [selected|]; [|reflexivity].
  rewrite selected_computation_lookup, nth_error_map. now destruct (nth_error args selected).
Qed.

Local Lemma singleton_fix_rebuild_read size defs index args selected next :
  next = K.read size (K.close size next) ->
  K.encode (Ast.tApp (Ast.tFix (read_block size defs) index)
    (firstn selected (map (K.map_free (K.name_index size) 0) args) ++
      K.syntax next :: skipn (S selected) (map (K.map_free (K.name_index size) 0) args))) =
  K.read size (Ast.tApp (Ast.tFix defs index)
    (firstn selected args ++ K.close size next :: skipn (S selected) args)).
Proof.
  intros encoded. rewrite encoded at 1.
  unfold K.read, K.read_at, K.map_free_shared, syntax_equal.
  cbn [K.map_free K.map_free_step K.syntax].
  now rewrite Nat.add_0_r, map_app, firstn_map, skipn_map.
Qed.

Local Lemma singleton_quot_argument_read declarations universes compare Γ name instance args :
  contract_singleton_in_head declarations universes compare (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (Ast.tApp (Ast.tConst name instance) args)) =
  match quotient_eliminator declarations universes name instance with
  | Some selected =>
      match nth_error args selected with
      | Some argument =>
          p_bind (contract_singleton_in_head declarations universes compare (K.read_context (trans_local Γ))
            Relevant (K.read (length Γ) argument)) (fun next =>
              p_ret (option_map (fun next => K.encode
                (Ast.tApp (Ast.tConst name instance)
                  (firstn selected (map (K.map_free (K.name_index (length Γ)) 0) args) ++
                    K.syntax next :: skipn (S selected)
                      (map (K.map_free (K.name_index (length Γ)) 0) args)))) next))
      | None => p_ret None
      end
  | None => p_ret None
  end.
Proof.
  assert (block : K.map_free (K.name_index (length Γ)) 0 (Ast.tConst name instance) =
    Ast.tConst name instance).
  { reflexivity. }
  lazymatch goal with |- _ = ?rhs => change (contract_singleton_receiver declarations universes compare (K.read_context (trans_local Γ))
    (Ast.tApp (K.map_free (K.name_index (length Γ)) 0 (Ast.tConst name instance))
      (map (K.map_free (K.name_index (length Γ)) 0) args)) = rhs) end.
  rewrite block. cbn [contract_singleton_receiver].
  unfold singleton_quot_argument, singleton_selected_argument.
  destruct (quotient_eliminator declarations universes name instance) as [selected|]; [|reflexivity].
  rewrite selected_computation_lookup, nth_error_map. now destruct (nth_error args selected).
Qed.

Local Definition is_constant_head (head : Ast.term) : bool :=
  match head with Ast.tConst _ _ => true | _ => false end.

Local Lemma singleton_quot_rebuild_read size name instance args selected next :
  next = K.read size (K.close size next) ->
  K.encode (Ast.tApp (Ast.tConst name instance)
    (firstn selected (map (K.map_free (K.name_index size) 0) args) ++
      K.syntax next :: skipn (S selected) (map (K.map_free (K.name_index size) 0) args))) =
  K.read size (Ast.tApp (Ast.tConst name instance)
    (firstn selected args ++ K.close size next :: skipn (S selected) args)).
Proof.
  intros encoded. rewrite encoded at 1.
  unfold K.read, K.read_at, K.map_free_shared, syntax_equal.
  cbn [K.map_free K.map_free_step K.syntax].
  now rewrite map_app, firstn_map, skipn_map.
Qed.

Local Definition is_fixpoint (head : Ast.term) : bool :=
  match head with Ast.tFix _ _ => true | _ => false end.

Local Lemma singleton_function_application_read declarations universes compare Γ fn args :
  is_fixpoint fn = false -> is_constant_head fn = false ->
  contract_singleton_in_head declarations universes compare (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (Ast.tApp fn args)) =
  match args with
  | [] => p_ret None
  | _ :: _ =>
      if singleton_function fn then
        p_bind (contract_singleton_in_head declarations universes compare (K.read_context (trans_local Γ))
          Relevant (K.read (length Γ) fn))
          (fun next => p_ret (option_map (fun next => K.encode (Ast.mkApps (K.syntax next)
            (map (K.map_free (K.name_index (length Γ)) 0) args))) next))
      else p_ret None
  end.
Proof. destruct fn, args; discriminate || reflexivity. Qed.

Local Lemma singleton_receiver_reaches declarations universes compare Γ :
  template_environment_view Σ declarations ->
  (forall Δ X Y s,
    typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
    compare (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)) ↦ Some true ->
    ∥ convSpec0 typing Σ Δ X Y (tSort s) ∥) ->
  forall raw source result, trans source = raw -> typed_relevant (Σ := Σ) Γ source ->
  contract_singleton_in_head declarations universes compare (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) raw) ↦ Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros view comparison. fix IH 1.
  intros raw source result erased typed observed.
  destruct raw as [index|var|ev es|s|subject kind A|na A B|na A body|na v A body
    |fn args|kn u|ind u|ind k u|ci p c brs|pr receiver|defs index|defs index|w|f|string|u vals def A|ind n|? ? ?].
  14: {
    cbn [contract_singleton_in_head K.read K.read_at K.map_free_shared syntax_equal
      K.map_free K.map_free_step K.syntax contract_singleton_receiver] in observed.
    apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in observed as [next [stepped returned]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
    destruct next as [next|]; [|discriminate].
    injection returned as <-.
    destruct (encoded_projection_receiver_reaches Γ source pr receiver next typed erased)
      as [encoded reached].
    { intros child child_typed shape. exact (IH receiver child next shape child_typed stepped). }
    assert (read_projection : K.encode (Ast.tProj pr (K.syntax next)) =
      K.read (length Γ) (Ast.tProj pr (K.close (length Γ) next))).
    { rewrite encoded at 1. reflexivity. }
    rewrite read_projection, K.close_read. exact (conj eq_refl reached). }
  9: {
    destruct (is_fixpoint fn) eqn:is_fix.
    { destruct fn as [v|v|ev es|s|subject kind ty|na ty B|na ty body|na v ty body
        |fn args'|kn u|ind u|ind k u|ci p c brs|pr receiver|defs index|defs index|w|f|string|u vals def ty|ind n|? ? ?];
        try discriminate is_fix.
      assert (child_certificate : forall n child_raw, nth_error args n = Some child_raw ->
        forall child next, trans child = child_raw -> typed_relevant (Σ := Σ) Γ child ->
        contract_singleton_in_head declarations universes compare (K.read_context (trans_local Γ))
          Relevant (K.read (length Γ) child_raw) ↦ Some next ->
        next = K.read (length Γ) (K.close (length Γ) next) /\
        reaches (Σ := Σ) Γ child (K.close (length Γ) next)).
      { clear observed erased.
        induction args as [|a tail cover]; intros [|n] child_raw found; cbn in found;
          try discriminate.
        - injection found as <-. exact (IH a).
        - exact (cover n child_raw found). }
      rewrite singleton_fix_argument_read in observed.
      destruct (fix_argument_index defs index) as [selected|] eqn:chosen;
        [destruct (nth_error args selected) as [argument|] eqn:found|];
        try solve [now apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed].
      apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in observed as [next [stepped returned]].
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
      destruct next as [next|]; [|discriminate].
      injection returned as <-.
      destruct (relevant_fix_argument Γ source defs index args selected argument typed erased chosen found)
        as [[child [shape child_typed]]].
      assert (encoded : next = K.read (length Γ) (K.close (length Γ) next)).
      { exact (proj1 (child_certificate selected argument found child next shape child_typed stepped)). }
      rewrite singleton_fix_rebuild_read by exact encoded. rewrite K.close_read.
      split; [reflexivity|].
      destruct typed as (carrier & r & assigned & sorted & marked).
      assert (carrier_relevant : is_relevant typing Σ Γ carrier).
      { exists r. split; [exact sorted|constructor].
        destruct r; cbn in *; first [reflexivity | discriminate]. }
      assert (decomposed :
        AstUtils.decompose_app (trans source) = (Ast.tFix defs index, args)) by now rewrite erased.
      destruct (fix_argument_result Γ source carrier defs index args selected argument
        (K.close (length Γ) next) assigned carrier_relevant decomposed chosen found)
        as [[target [target_erased [checked converted]]]].
      { intros child' relevant' same. exact (proj2 (child_certificate selected argument found child' next same relevant' stepped)). }
      intros T original. constructor. exists target. split.
      - now injection target_erased.
      - exact (PCUICNormalSound.conversion_retype wfΣ converted original). }
    destruct (is_constant_head fn) eqn:is_constant.
    { destruct fn as [v|v|ev es|s|subject kind ty|na ty B|na ty body|na v ty body
        |fn args'|kn u|ind u|ind k u|ci p c brs|pr receiver|defs index|defs index|w|f|string|u vals def ty|ind n|? ? ?];
        try discriminate is_constant.
      assert (child_certificate : forall n child_raw, nth_error args n = Some child_raw ->
        forall child next, trans child = child_raw -> typed_relevant (Σ := Σ) Γ child ->
        contract_singleton_in_head declarations universes compare (K.read_context (trans_local Γ))
          Relevant (K.read (length Γ) child_raw) ↦ Some next ->
        next = K.read (length Γ) (K.close (length Γ) next) /\
        reaches (Σ := Σ) Γ child (K.close (length Γ) next)).
      { clear observed erased.
        induction args as [|a tail cover]; intros [|n] child_raw found; cbn in found;
          try discriminate.
        - injection found as <-. exact (IH a).
        - exact (cover n child_raw found). }
      rewrite singleton_quot_argument_read in observed.
      destruct (quotient_eliminator declarations universes kn u) as [selected|] eqn:chosen;
        [destruct (nth_error args selected) as [argument|] eqn:found|];
        try solve [now apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed].
      apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in observed as [next [stepped returned]].
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
      destruct next as [next|]; [|discriminate].
      injection returned as <-.
      destruct (relevant_quot_argument declarations universes Γ source kn u args selected argument view typed erased chosen found)
        as [[child [shape child_typed]]].
      assert (encoded : next = K.read (length Γ) (K.close (length Γ) next)).
      { exact (proj1 (child_certificate selected argument found child next shape child_typed stepped)). }
      rewrite singleton_quot_rebuild_read by exact encoded. rewrite K.close_read.
      split; [reflexivity|].
      destruct typed as (carrier & r & assigned & sorted & marked).
      assert (carrier_relevant : is_relevant typing Σ Γ carrier).
      { exists r. split; [exact sorted|constructor].
        destruct r; cbn in *; first [reflexivity | discriminate]. }
      destruct (quotient_argument_result declarations universes Γ source carrier kn u args selected argument
        (K.close (length Γ) next) (template_view_constant Σ declarations view) assigned carrier_relevant erased chosen found)
        as [[target [target_erased [checked converted]]]].
      { intros child' relevant' same. exact (proj2 (child_certificate selected argument found child' next same relevant' stepped)). }
      intros T original. constructor. exists target. split.
      - now injection target_erased.
      - exact (PCUICNormalSound.conversion_retype wfΣ converted original). }
    rewrite singleton_function_application_read in observed by assumption.
    destruct args as [|arg args].
    { now apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. }
    destruct (singleton_function fn) eqn:chosen.
    2:{ now apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. }
    apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in observed as [next [stepped returned]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
    destruct next as [next|]; [|discriminate].
    injection returned as <-.
    eapply encoded_spine_reaches; try eassumption; try reflexivity.
    - now destruct fn.
    - now destruct fn.
    - intros child child_typed shape. exact (IH fn child next shape child_typed stepped). }
  all: try solve [
    lazymatch type of erased with trans ?t = ?raw =>
      change (contract_singleton declarations compare (K.read_context (trans_local Γ))
        Relevant (K.read (length Γ) raw) ↦ Some result) in observed;
      rewrite <- erased in observed;
      exact (contract_singleton_reaches declarations compare Γ source result view comparison typed observed)
    end].
  cbn [contract_singleton_in_head K.read K.read_at K.map_free_shared syntax_equal
    K.map_free K.map_free_step K.syntax contract_singleton_receiver] in observed.
  destruct (relevant_case declarations ci) eqn:relevant.
  2:{ change (contract_singleton declarations compare (K.read_context (trans_local Γ))
        Relevant (K.read (length Γ) (Ast.tCase ci p c brs)) ↦ Some result) in observed.
      rewrite <- erased in observed.
      exact (contract_singleton_reaches declarations compare Γ source result view comparison typed observed). }
  apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in observed as [next [stepped returned]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
  destruct next as [next|]; [|discriminate].
  injection returned as <-.
  destruct (encoded_case_receiver_reaches declarations Γ source ci p c brs next
    view typed erased relevant) as [encoded reached].
  { intros receiver receiver_typed shape. exact (IH c receiver next shape receiver_typed stepped). }
  assert (read_case :
    K.encode (Ast.tCase ci
      (Ast.map_predicate_k id (K.map_free (K.name_index (length Γ))) 0 p)
      (K.syntax next) (Ast.map_branches_k (K.map_free (K.name_index (length Γ))) 0 brs)) =
    K.read (length Γ) (Ast.tCase ci p (K.close (length Γ) next) brs)).
  { rewrite encoded at 1. reflexivity. }
  rewrite read_case, K.close_read. exact (conj eq_refl reached).
Qed.

Theorem contract_singleton_in_head_reaches declarations universes compare Γ source result :
  template_environment_view Σ declarations ->
  (forall Δ X Y s,
    typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
    compare (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)) ↦ Some true ->
    ∥ convSpec0 typing Σ Δ X Y (tSort s) ∥) ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_singleton_in_head declarations universes compare (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans source)) ↦ Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros view comparison typed.
  exact (singleton_receiver_reaches declarations universes compare Γ view comparison
    (trans source) source result eq_refl typed).
Qed.

(** The request extracted from a typed head has two typed comparison operands,
    including when the singleton case sits inside a receiver frame. *)
Theorem contract_singleton_in_head_defined_under_proof_fields declarations universes compare Γ source :
  template_environment_view Σ declarations -> typed_relevant (Σ := Σ) Γ source ->
  (forall extension X Y s, PCUICIrrelevantFields.assumptions_prop extension ->
    typing Σ (extension ++ Γ) X (tSort s) -> typing Σ (extension ++ Γ) Y (tSort s) ->
    defined (compare (K.read_context (trans_local (extension ++ Γ)))
      (K.read (length (extension ++ Γ)) (trans X)) (K.read (length (extension ++ Γ)) (trans Y)))) ->
  defined (contract_singleton_in_head declarations universes compare (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans source))).
Proof.
  intros view typed compares.
  assert (defined_raw : forall raw t, typed_relevant (Σ := Σ) Γ t -> trans t = raw ->
    defined (contract_singleton_in_head declarations universes compare (K.read_context (trans_local Γ))
      Relevant (K.read (length Γ) raw))).
  { fix IH 1. intros raw t relevant_subject same.
    destruct raw as [index|var|ev es|s|subject kind ty|na ty B|na ty body|na v ty body
      |fn args|kn u|ind u|ind k u|ci p c brs|pr receiver|defs index|defs index|w|f|string|u vals def ty|ind n|? ? ?].
    14: {
      destruct (relevant_projection_receiver Γ t pr receiver relevant_subject same)
        as [[child [shape child_typed]]].
      cbn [contract_singleton_in_head K.read K.read_at K.map_free_shared syntax_equal
        K.map_free K.map_free_step K.syntax contract_singleton_receiver p_bind].
      exists (IH receiver child child_typed shape). constructor. }
    9: {
      destruct (is_fixpoint fn) eqn:is_fix.
      { destruct fn as [v|v|ev es|s|subject kind ty|na ty B|na ty body|na v ty body
          |fn args'|kn u|ind u|ind k u|ci p c brs|pr receiver|defs index|defs index|w|f|string|u vals def ty|ind n|? ? ?];
          try discriminate is_fix.
        assert (child_defined : forall n child_raw, nth_error args n = Some child_raw ->
          forall child, typed_relevant (Σ := Σ) Γ child -> trans child = child_raw ->
          defined (contract_singleton_in_head declarations universes compare (K.read_context (trans_local Γ))
            Relevant (K.read (length Γ) child_raw))).
        { clear same.
          induction args as [|a tail cover]; intros [|n] child_raw found; cbn in found;
            try discriminate.
          - injection found as <-. exact (IH a).
          - exact (cover n child_raw found). }
        rewrite singleton_fix_argument_read.
        destruct (fix_argument_index defs index) as [selected|] eqn:chosen;
          [destruct (nth_error args selected) as [argument|] eqn:found|]; try constructor.
        destruct (relevant_fix_argument Γ t defs index args selected argument relevant_subject same chosen found)
          as [[child [shape child_typed]]].
        cbn [p_bind]. exists (child_defined selected argument found child child_typed shape). constructor. }
      destruct (is_constant_head fn) eqn:is_constant.
      { destruct fn as [v|v|ev es|s|subject kind ty|na ty B|na ty body|na v ty body
          |fn args'|kn u|ind u|ind k u|ci p c brs|pr receiver|defs index|defs index|w|f|string|u vals def ty|ind n|? ? ?];
          try discriminate is_constant.
        assert (child_defined : forall n child_raw, nth_error args n = Some child_raw ->
          forall child, typed_relevant (Σ := Σ) Γ child -> trans child = child_raw ->
          defined (contract_singleton_in_head declarations universes compare (K.read_context (trans_local Γ))
            Relevant (K.read (length Γ) child_raw))).
        { clear same.
          induction args as [|a tail cover]; intros [|n] child_raw found; cbn in found;
            try discriminate.
          - injection found as <-. exact (IH a).
          - exact (cover n child_raw found). }
        rewrite singleton_quot_argument_read.
        destruct (quotient_eliminator declarations universes kn u) as [selected|] eqn:chosen;
          [destruct (nth_error args selected) as [argument|] eqn:found|]; try constructor.
        destruct (relevant_quot_argument declarations universes Γ t kn u args selected argument view relevant_subject same chosen found)
          as [[child [shape child_typed]]].
        cbn [p_bind]. exists (child_defined selected argument found child child_typed shape). constructor. }
      rewrite singleton_function_application_read by assumption.
      destruct args as [|arg args]; [constructor|].
      destruct (singleton_function fn) eqn:chosen; [|constructor].
      assert (atomic : Ast.isApp fn = false) by now destruct fn.
      assert (spine : trans t = Ast.mkApps fn (arg :: args)).
      { now rewrite atom_mkApps by (assumption || discriminate). }
      destruct (spine_source wfΣ hInj hNorm Γ fn atomic t (arg :: args) relevant_subject spine)
        as [rigid|[[child [child_typed shape]]]].
      { now destruct fn. }
      cbn [p_bind]. exists (IH fn child child_typed shape). constructor. }
    all: destruct relevant_subject as (A & subject_sort & checked & sorted & marked).
    all: try solve [
      lazymatch type of same with trans ?t = ?raw =>
        change (defined (contract_singleton declarations compare (K.read_context (trans_local Γ))
          Relevant (K.read (length Γ) raw)));
        rewrite <- same;
        exact (contract_singleton_defined_under_proof_fields declarations compare Γ t A view checked compares)
      end].
    cbn [contract_singleton_in_head K.read K.read_at K.map_free_shared syntax_equal
      K.map_free K.map_free_step K.syntax contract_singleton_receiver].
    destruct (relevant_case declarations ci) eqn:relevant.
    - destruct (relevant_case_receiver declarations Γ t A ci p c brs view checked same relevant)
        as [[receiver [shape receiver_typed]]].
      cbn [p_bind]. exists (IH c receiver receiver_typed shape). constructor.
    - change (defined (contract_singleton declarations compare (K.read_context (trans_local Γ))
        Relevant (K.read (length Γ) (Ast.tCase ci p c brs)))).
      pose proof (contract_singleton_defined_under_proof_fields declarations compare Γ t A view checked compares) as ready.
      now rewrite same in ready. }
  exact (defined_raw (trans source) source typed eq_refl).
Qed.

(** A prepared guard extends the original local context with proof
    assumptions, including when its case occurs inside a receiver frame. *)
Theorem prepare_singleton_request_proof_fields declarations universes Γ source plan :
  template_environment_view Σ declarations -> typed_relevant (Σ := Σ) Γ source ->
  prepare_singleton_request declarations universes (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans source)) = Some plan ->
  ∥ { extension : context & { left : term & { right : term & { s : sort &
    (plan.(singleton_locals) = K.read_context (trans_local (extension ++ Γ))) ×
    (plan.(singleton_left) = K.read (length (extension ++ Γ)) (trans left)) ×
    (plan.(singleton_right) = K.read (length (extension ++ Γ)) (trans right)) ×
    PCUICIrrelevantFields.assumptions_prop extension ×
    typing Σ (extension ++ Γ) left (tSort s) × typing Σ (extension ++ Γ) right (tSort s) } } } } ∥.
Proof.
  intros view typed planned.
  pose (readiness := fun locals lhs rhs =>
    ∥ { extension : context & { left : term & { right : term & { s : sort &
      (locals = K.read_context (trans_local (extension ++ Γ))) ×
      (lhs = K.read (length (extension ++ Γ)) (trans left)) ×
      (rhs = K.read (length (extension ++ Γ)) (trans right)) ×
      PCUICIrrelevantFields.assumptions_prop extension ×
      typing Σ (extension ++ Γ) left (tSort s) × typing Σ (extension ++ Γ) right (tSort s) } } } } ∥).
  pose (witness := fun locals lhs rhs =>
    @guarded (option bool) (mkprop (readiness locals lhs rhs)) (fun _ => Some false)).
  assert (supports : forall extension X Y s, PCUICIrrelevantFields.assumptions_prop extension ->
    typing Σ (extension ++ Γ) X (tSort s) -> typing Σ (extension ++ Γ) Y (tSort s) ->
    defined (witness (K.read_context (trans_local (extension ++ Γ)))
      (K.read (length (extension ++ Γ)) (trans X)) (K.read (length (extension ++ Γ)) (trans Y)))).
  { intros extension X Y s fields_proofs TX TY. constructor. exists extension, X, Y, s. now repeat split. }
  pose proof (ready := contract_singleton_in_head_defined_under_proof_fields declarations universes witness Γ source
    view typed supports).
  pose proof (conj ready (fun witness => unique_value _ witness ready)) as observed.
  apply prepare_singleton_request_observes in observed.
  rewrite planned in observed. cbn [execute_singleton_request] in observed.
  apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in observed as [? [[origin _] _]].
  exact origin.
Qed.

Theorem contract_singleton_in_head_defined_under declarations universes compare Γ source :
  template_environment_view Σ declarations -> typed_relevant (Σ := Σ) Γ source ->
  (forall extension X Y s, typing Σ (extension ++ Γ) X (tSort s) -> typing Σ (extension ++ Γ) Y (tSort s) ->
    defined (compare (K.read_context (trans_local (extension ++ Γ)))
      (K.read (length (extension ++ Γ)) (trans X)) (K.read (length (extension ++ Γ)) (trans Y)))) ->
  defined (contract_singleton_in_head declarations universes compare (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans source))).
Proof.
  intros view typed compares.
  apply (contract_singleton_in_head_defined_under_proof_fields declarations universes compare Γ source view typed).
  intros extension X Y s _ left right. exact (compares extension X Y s left right).
Qed.

Theorem prepare_singleton_request_typed_under declarations universes Γ source plan :
  template_environment_view Σ declarations -> typed_relevant (Σ := Σ) Γ source ->
  prepare_singleton_request declarations universes (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans source)) = Some plan ->
  ∥ { extension : context & { left : term & { right : term & { s : sort &
    (plan.(singleton_locals) = K.read_context (trans_local (extension ++ Γ))) ×
    (plan.(singleton_left) = K.read (length (extension ++ Γ)) (trans left)) ×
    (plan.(singleton_right) = K.read (length (extension ++ Γ)) (trans right)) ×
    typing Σ (extension ++ Γ) left (tSort s) × typing Σ (extension ++ Γ) right (tSort s) } } } } ∥.
Proof.
  intros view typed planned.
  destruct (prepare_singleton_request_proof_fields declarations universes Γ source plan view typed planned)
    as [(extension & left & right & s & locals & lhs & rhs & fields_proofs & left_typed & right_typed)].
  constructor. exists extension, left, right, s. now repeat split.
Qed.

Theorem contract_singleton_in_head_defined declarations universes compare Γ source :
  template_environment_view Σ declarations -> typed_relevant (Σ := Σ) Γ source ->
  (forall Δ X Y s, typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
    defined (compare (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)))) ->
  defined (contract_singleton_in_head declarations universes compare (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans source))).
Proof.
  intros view typed compares.
  exact (contract_singleton_in_head_defined_under declarations universes compare Γ source view typed
    (fun extension => compares (extension ++ Γ))).
Qed.

Theorem prepare_singleton_request_typed declarations universes Γ source plan :
  template_environment_view Σ declarations -> typed_relevant (Σ := Σ) Γ source ->
  prepare_singleton_request declarations universes (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans source)) = Some plan ->
  ∥ { Δ : context & { left : term & { right : term & { s : sort &
    (plan.(singleton_locals) = K.read_context (trans_local Δ)) ×
    (plan.(singleton_left) = K.read (length Δ) (trans left)) ×
    (plan.(singleton_right) = K.read (length Δ) (trans right)) ×
    typing Σ Δ left (tSort s) × typing Σ Δ right (tSort s) } } } } ∥.
Proof.
  intros view typed planned.
  destruct (prepare_singleton_request_typed_under declarations universes Γ source plan view typed planned)
    as [(extension & left & right & s & ready)].
  exact (sq ((extension ++ Γ); (left; (right; (s; ready))))).
Qed.

End Soundness.

(** Counted reference execution serves as a proof witness for termination.
    The head loop computes only with the encoded step function. *)
Section Work.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison)
  (backend : TemplateDeltaFreeWork.head_backend declarations universes)
  (raw_context : Ast.Env.context).

Local Abbreviation work := (@TemplateDeltaFreeFusion.head_work declarations universes backend raw_context).

Local Lemma head_call_decreases raw next residual cost :
  TemplatePartial.whnf_step declarations universes raw_context raw =
    TemplatePartial.call_whnf raw_context next ->
  work raw residual cost ->
  exists cost', work next residual cost' /\ cost' < cost.
Proof.
  intros same execution.
  apply TemplateDeltaFreeFusion.head_weighted in execution.
  rewrite same in execution.
  change (TemplateDeltaFreeWork.weighted
    (TemplateDeltaFreeWork.local_calls declarations universes backend)
    (@PFix.o_rec template_request template_response (option Ast.term)
      (request_whnf raw_context next) PFix.o_ret) (Some residual) cost) in execution.
  destruct (TemplateDeltaFreeWork.weighted_request _ (request_whnf raw_context next) (Some residual) cost execution) as [cost' [called total]].
  exists cost'. split; [exact called|lia].
Qed.

Local Lemma cast_work_decreases raw kind ty residual cost :
  work (Ast.tCast raw kind ty) residual cost ->
  exists cost', work raw residual cost' /\ cost' < cost.
Proof. apply head_call_decreases. reflexivity. Qed.

Local Lemma let_work_decreases na value ty body residual cost :
  work (Ast.tLetIn na value ty body) residual cost ->
  exists cost', work (shared_subst0 [value] body) residual cost' /\ cost' < cost.
Proof. apply head_call_decreases. reflexivity. Qed.

Local Lemma local_work_decreases index decl body residual cost :
  nth_error raw_context index = Some decl ->
  TemplateBasicAst.decl_body decl = Some body ->
  work (Ast.tRel index) residual cost ->
  exists cost', work (shared_lift (S index) 0 body) residual cost' /\ cost' < cost.
Proof.
  intros selected defined_body. apply head_call_decreases.
  change (match nth_error raw_context index with
    | Some d => match TemplateBasicAst.decl_body d with
      | Some value => TemplatePartial.call_whnf raw_context (shared_lift (S index) 0 value)
      | None => PFix.o_ret (Some (Ast.tRel index)) end
    | None => PFix.o_ret None end =
    TemplatePartial.call_whnf raw_context (shared_lift (S index) 0 body)).
  now rewrite selected, defined_body.
Qed.

Local Lemma nat_work_decreases ind value residual cost :
  work (Ast.tNat ind value) residual cost ->
  exists cost', work (Ast.native_nat_constructor ind value) residual cost' /\ cost' < cost.
Proof. apply head_call_decreases. reflexivity. Qed.

Local Lemma beta_work_decreases na domain body argument arguments residual cost :
  work (Ast.tApp (Ast.tLambda na domain body) (argument :: arguments)) residual cost ->
  exists cost', work (TemplateBetaSpine.beta_spine argument [] body arguments) residual cost' /\ cost' < cost.
Proof. apply TemplateDeltaFreeFusion.lambda_application_work. Qed.

Local Lemma application_work_decreases head next args residual cost :
  (forall value called, work head value called ->
    exists remaining, work next value remaining /\ remaining < called) ->
  work (Ast.tApp head args) residual cost ->
  exists cost', work (Ast.mkApps next args) residual cost' /\ cost' < cost.
Proof.
  intros replacement execution.
  destruct (TemplateDeltaStrictFocusProgress.application_frame declarations universes raw_context args)
    as [continue equation].
  destruct (TemplateDeltaStrictFocusProgress.frame_replay declarations universes backend raw_context
    (fun subject => Ast.tApp subject args) continue head next residual cost
    equation replacement execution) as [cost' [replayed decreased]].
  destruct (TemplateHeadStableComplete.retained_application_flatten declarations universes backend
    raw_context next args residual cost' replayed) as [cost'' [flattened bound]].
  exists cost''. split; [exact flattened|lia].
Qed.

Local Lemma projection_work_decreases pr receiver next residual cost :
  (forall value called, work receiver value called ->
    exists remaining, work next value remaining /\ remaining < called) ->
  work (Ast.tProj pr receiver) residual cost ->
  exists cost', work (Ast.tProj pr next) residual cost' /\ cost' < cost.
Proof.
  intros replacement execution.
  destruct (TemplateDeltaStrictFocusProgress.projection_frame declarations universes raw_context pr)
    as [continue equation].
  eapply (TemplateDeltaStrictFocusProgress.frame_replay declarations universes backend raw_context
    (Ast.tProj pr) continue); eassumption.
Qed.

Local Lemma constant_work_decreases kn u cb body residual cost :
  template_lookup declarations kn = Some (Ast.Env.ConstantDecl cb) ->
  Ast.Env.cst_body cb = Some body ->
  work (Ast.tConst kn u) residual cost ->
  exists cost', work (Ast.subst_instance_constr u body) residual cost' /\ cost' < cost.
Proof.
  intros found has_body. apply head_call_decreases.
  cbn [TemplatePartial.whnf_step]. rewrite found.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]. now rewrite has_body.
Qed.

Local Abbreviation local_work := (TemplateDeltaFreeWork.weighted
  (TemplateDeltaFreeWork.local_calls declarations universes backend)).

Local Lemma atomic_application_dispatch_work_bounded function args residual cost :
  Ast.isApp function = false ->
  (forall answer called, work function answer called -> called < cost -> answer = function) ->
  work (Ast.tApp function args) residual cost ->
  exists remaining, local_work
    (TemplatePartial.p_application_step declarations universes raw_context function args)
    (Some residual) remaining /\ remaining < cost.
Proof.
  intros atomic stable execution. apply TemplateDeltaFreeFusion.head_weighted in execution.
  cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind]
    in execution.
  depelim execution. destruct value as [exposed|]; [|now depelim execution].
  change (work function exposed called) in H.
  cbn [eq_rect] in execution. rewrite (stable exposed called H ltac:(lia)) in execution.
  rewrite (TemplateDeltaFreeFusion.atom_decompose _ atomic) in execution.
  cbn in execution. exists continued. split; [exact execution|lia].
Qed.

Local Lemma atomic_application_dispatch_work function args residual cost :
  Ast.isApp function = false ->
  (forall answer called, work function answer called -> answer = function) ->
  work (Ast.tApp function args) residual cost ->
  exists remaining, local_work
    (TemplatePartial.p_application_step declarations universes raw_context function args)
    (Some residual) remaining /\ remaining < cost.
Proof.
  intros atomic stable execution.
  eapply atomic_application_dispatch_work_bounded; [exact atomic| |exact execution].
  intros answer called observed _. exact (stable answer called observed).
Qed.

Local Lemma stable_decomposed_work_result subject head args result cost :
  AstUtils.decompose_app subject = (head, args) ->
  Ast.isApp head = false ->
  (forall answer called, work head answer called -> answer = head) ->
  TemplatePartial.p_application_step declarations universes raw_context head args =
    o_ret (Some (Ast.mkApps head args)) ->
  work subject result cost ->
  result = Ast.mkApps head args.
Proof.
  intros shape atomic stable dispatch execution.
  destruct subject; cbn [AstUtils.decompose_app] in shape; injection shape as <- <-;
    try solve [now apply (stable _ cost)].
  destruct (atomic_application_dispatch_work _ _ _ _ atomic stable execution)
    as [remaining [continued smaller]].
  rewrite dispatch in continued. now depelim continued.
Qed.

Local Lemma constructor_receiver_work_result subject ind index instance args result cost :
  AstUtils.decompose_app subject = (Ast.tConstruct ind index instance, args) ->
  work subject result cost -> result = Ast.mkApps (Ast.tConstruct ind index instance) args.
Proof.
  intros shape worked.
  eapply stable_decomposed_work_result; [exact shape|reflexivity| | |exact worked].
  - intros answer called execution. apply TemplateDeltaFreeFusion.head_weighted in execution.
    now depelim execution.
  - reflexivity.
Qed.

Local Lemma cofix_receiver_work_result subject defs index args result cost :
  AstUtils.decompose_app subject = (Ast.tCoFix defs index, args) ->
  work subject result cost -> result = Ast.mkApps (Ast.tCoFix defs index) args.
Proof.
  intros shape worked.
  eapply stable_decomposed_work_result; [exact shape|reflexivity| | |exact worked].
  - intros answer called execution. apply TemplateDeltaFreeFusion.head_weighted in execution.
    now depelim execution.
  - reflexivity.
Qed.

(** The counted reference observation is used to measure a successful encoded
    singleton step. The encoded guard need only agree where it accepts. *)
Lemma contract_singleton_work_decreases compare raw result :
  (forall fields X Y answer count,
    (exists fields' ci p receiver cd br,
      fields = fields' ++ raw_context /\
      raw_singleton_plan declarations raw = Some (fields', X, Y, ci, p, receiver, cd, br)) ->
    TemplateDeltaFreeWork.local_calls declarations universes backend
      (request_compare fields (Ast.tSort Sort.type0) (Sort.super Sort.type0) X Y)
      answer count ->
    compare (K.read_context fields) (K.read (length fields) X)
      (K.read (length fields) Y) ↦ Some true ->
    answer = Some true) ->
  contract_singleton declarations compare (K.read_context raw_context) Relevant
    (K.read (length raw_context) raw) ↦ Some result ->
  forall residual cost, work raw residual cost ->
  exists remaining, work (K.close (length raw_context) result) residual remaining /\ remaining < cost.
Proof.
  intros agrees observed.
  rewrite contract_singleton_read in observed.
  unfold raw_singleton_step, raw_singleton_plan, with_singleton in observed.
  destruct raw as [n|v|ev es|s|subject kind ty|na dom cod|na dom body|na value ty body|
    function args|name instance|ind instance|ind index instance|ci p receiver branches|
    pr receiver|defs index|defs index|int|float|string|u values default ty|ind number|? ? ?];
    try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct branches as [|br [|br' branches]];
    try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct (template_inductive declarations ci.(ci_ind)) as [[md body]|] eqn:found;
    try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct body.(Ast.Env.ind_relevance) eqn:marked;
    try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct body.(Ast.Env.ind_kelim) eqn:permitted;
    try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct body.(Ast.Env.ind_ctors) as [|cd [|cd' cds]] eqn:ctors;
    try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct (template_constructor_fields_are_proofs cd) eqn:proof_fields;
    try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct p.(Ast.pinvert) as [indices|] eqn:stored;
    try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct (template_motive_application ci md body p indices receiver) as [motive|] eqn:motive_eq;
    try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct (template_branch_application ci md body p cd 0 br.(Ast.bcontext))
    as [[fields target]|] eqn:branch_eq;
    try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  assert (planned : raw_singleton_plan declarations (Ast.tCase ci p receiver [br]) =
    Some (fields, shared_lift0 (length fields) motive, target, ci, p, receiver, cd, br)).
  { unfold raw_singleton_plan, with_singleton.
    rewrite found, marked, permitted, ctors, proof_fields, stored, motive_eq, branch_eq.
    reflexivity. }
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ observed)
    as [answer [guard finished]].
  destruct answer as [[|]|]; try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in finished; discriminate].
  cbn beta iota in finished.
  assert (field_lengths : length fields = length cd.(Ast.Env.cstr_args) /\
    length fields = length br.(Ast.bcontext)).
  { unfold template_branch_application in branch_eq.
    destruct (template_fields_context ci.(ci_ind) p.(Ast.puinst) md cd
      p.(Ast.pparams) br.(Ast.bcontext)) as [prepared|] eqn:prepared_fields; [|discriminate].
    destruct (template_parameter_values md p.(Ast.puinst) p.(Ast.pparams)); [|discriminate].
    destruct (template_motive ci md body p); [|discriminate].
    injection branch_eq as <- _.
    unfold template_fields_context in prepared_fields.
    destruct (template_parameter_values md p.(Ast.puinst) p.(Ast.pparams)); [|discriminate].
    destruct (context_names_length _ _ _ prepared_fields) as [names declarations_length].
    split; [|exact names].
    rewrite declarations_length.
    assert (forall values depth ctx, length (template_subst_context values depth ctx) = length ctx)
      as subst_length by (intros values depth ctx; induction ctx; cbn; congruence).
    rewrite !subst_length. apply length_map. }
  destruct field_lengths as [ctor_len branch_len].
  rewrite singleton_reduct_read in finished by assumption.
  destruct (template_context_values fields (List.rev (template_make_projections ci p receiver
      (map TemplateBasicAst.decl_name cd.(Ast.Env.cstr_args)) (length fields) fields)))
    as [values|] eqn:materialized; cbn [option_map] in finished;
    try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in finished; discriminate].
  destruct (eqb_template_term (K.syntax (K.read (length raw_context) (Ast.tCase ci p receiver [br])))
    (K.syntax (K.read (length raw_context) (Ast.subst0 values br.(Ast.bbody)))))
    eqn:different in finished;
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in finished; [discriminate|].
  injection finished as <-. rewrite K.close_read.
  intros residual cost execution. apply TemplateDeltaFreeFusion.head_weighted in execution.
  cbn [TemplatePartial.whnf_step] in execution.
  unfold TemplatePartial.p_case_step in execution.
  rewrite found in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
  rewrite marked, ctors, permitted, stored, motive_eq, branch_eq in execution.
  unfold TemplatePartial.p_compare_types, TemplatePartial.compare in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
  depelim execution.
  cbn [TemplateDeltaFreeWork.local_calls] in H.
  assert (accepted : value = Some true).
  { eapply agrees; [|exact H|exact guard].
    exists fields, ci, p, receiver, cd, br. split; [reflexivity|exact planned]. }
  subst value.
  cbn [eq_rect] in execution. cbn beta iota in execution.
  rewrite proof_fields in execution.
  cbn [andb] in execution.
  unfold TemplatePartial.p_singleton_finish in execution.
  lazymatch type of execution with
  | local_work ?tree ?answer ?count =>
    change (local_work
      (TemplatePartial.action_bind
        (TemplatePartial.lift_option (template_context_values fields
          (List.rev (template_make_projections ci p receiver
            (map TemplateBasicAst.decl_name cd.(Ast.Env.cstr_args)) (length fields) fields))))
        (fun values =>
          if eqb_template_term (shared_subst0 values br.(Ast.bbody)) (Ast.tCase ci p receiver [br])
          then TemplatePartial.lift_option (Some (Ast.tCase ci p receiver [br]))
          else TemplatePartial.call_whnf raw_context (shared_subst0 values br.(Ast.bbody))))
      answer count) in execution
  end.
  rewrite materialized in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
  assert (eqb_template_term (Ast.subst0 values br.(Ast.bbody)) (Ast.tCase ci p receiver [br]) = false)
    as changed.
  { destruct (eqb_template_term (Ast.subst0 values br.(Ast.bbody)) (Ast.tCase ci p receiver [br]))
      eqn:same; [|reflexivity].
    apply (ReflectEq.eqb_eq (H := template_term_reflect)) in same.
    rewrite same in different.
    assert (forall t : Ast.term, eqb_template_term t t = true) as refl
      by (intro t; exact (@ReflectEq.eqb_refl Ast.term template_term_reflect t)).
    now rewrite refl in different. }
  change (shared_subst0 values br.(Ast.bbody)) with (Ast.subst0 values br.(Ast.bbody)) in execution.
  rewrite changed in execution.
  destruct (TemplateDeltaFreeWork.weighted_request _
    (request_whnf raw_context (Ast.subst0 values br.(Ast.bbody))) (Some residual) _ execution)
    as [remaining [replayed reduced_cost]].
  exists remaining. split; [exact replayed|lia].
Qed.

Local Lemma receiver_terminal_decreases subject receiver exposed answer residual cost
  (continue : Ast.term -> TemplatePartial.action Ast.term) :
  TemplatePartial.whnf_step declarations universes raw_context subject =
    TemplatePartial.action_bind (TemplatePartial.call_whnf raw_context receiver) continue ->
  (forall result called, work receiver result called -> result = exposed) ->
  continue exposed = TemplatePartial.call_whnf raw_context answer ->
  work subject residual cost ->
  exists remaining, work answer residual remaining /\ remaining < cost.
Proof.
  intros shape stable continued execution.
  apply TemplateDeltaFreeFusion.head_weighted in execution.
  rewrite shape in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind] in execution.
  depelim execution. destruct value as [value|]; [|now depelim execution].
  cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind] in execution.
  pose proof (stable value called H) as same. subst value.
  cbn [eq_rect] in execution.
  rewrite continued in execution.
  destruct (TemplateDeltaFreeWork.weighted_request _ (request_whnf raw_context answer)
    (Some residual) _ execution) as [remaining [reduced cost_eq]].
  exists remaining. split; [exact reduced|lia].
Qed.

Local Lemma projection_constructor_work_decreases pr receiver ind instance args field residual cost :
  AstUtils.decompose_app receiver = (Ast.tConstruct ind 0 instance, args) ->
  (ReflectEq.eqb ind (proj_ind pr)) = true ->
  nth_error args (proj_npars pr + proj_arg pr) = Some field ->
  work (Ast.tProj pr receiver) residual cost ->
  exists remaining, work field residual remaining /\ remaining < cost.
Proof.
  intros shape family selected.
  eapply receiver_terminal_decreases
    with (receiver := receiver)
      (exposed := Ast.mkApps (Ast.tConstruct ind 0 instance) args)
      (continue := TemplatePartial.p_projection_step raw_context pr).
  - reflexivity.
  - intros answer called evaluated. exact (constructor_receiver_work_result _ _ _ _ _ _ _ shape evaluated).
  - unfold TemplatePartial.p_projection_step.
    rewrite AstUtils.decompose_app_mkApps by reflexivity.
    rewrite family. cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
    now rewrite selected.
Qed.

Local Lemma projection_cofix_work_decreases pr receiver defs index args rarg body residual cost :
  AstUtils.decompose_app receiver = (Ast.tCoFix defs index, args) ->
  template_unfold true defs index = Some (rarg, body) ->
  work (Ast.tProj pr receiver) residual cost ->
  exists remaining,
    work (Ast.tProj pr (Ast.mkApps body args)) residual remaining /\ remaining < cost.
Proof.
  intros shape unfolded.
  eapply receiver_terminal_decreases
    with (receiver := receiver)
      (exposed := Ast.mkApps (Ast.tCoFix defs index) args)
      (continue := TemplatePartial.p_projection_step raw_context pr).
  - reflexivity.
  - intros answer called evaluated. exact (cofix_receiver_work_result _ _ _ _ _ _ shape evaluated).
  - unfold TemplatePartial.p_projection_step.
    rewrite AstUtils.decompose_app_mkApps by reflexivity.
    now rewrite unfolded.
Qed.

Local Lemma case_constructor_work_decreases ci p branches receiver md id ctor ind index instance args br fields values residual cost :
  AstUtils.decompose_app receiver = (Ast.tConstruct ind index instance, args) ->
  template_inductive declarations (ci_ind ci) = Some (md, id) ->
  Ast.Env.ind_relevance id = Relevant ->
  ReflectEq.eqb ind (ci_ind ci) = true ->
  template_masked_compare universes ind instance (Ast.puinst p) = Some true ->
  nth_error branches index = Some br ->
  nth_error (Ast.Env.ind_ctors id) index = Some ctor ->
  template_fields_context (ci_ind ci) (Ast.puinst p) md ctor (Ast.pparams p) (Ast.bcontext br) = Some fields ->
  template_context_values fields (skipn (ci_npar ci) args) = Some values ->
  work (Ast.tCase ci p receiver branches) residual cost ->
  exists remaining, work (shared_subst0 values (Ast.bbody br)) residual remaining /\ remaining < cost.
Proof.
  intros shape found relevant family instances branch selected prepared materialized execution.
  apply TemplateDeltaFreeFusion.head_weighted in execution.
  cbn [TemplatePartial.whnf_step] in execution.
  unfold TemplatePartial.p_case_step in execution. rewrite found in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
  rewrite relevant in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind] in execution.
  depelim execution. destruct value as [value|]; [|now depelim execution].
  cbn [eq_rect] in execution.
  change (work receiver value called) in H.
  rewrite (constructor_receiver_work_result _ _ _ _ _ _ _ shape H) in execution.
  rewrite AstUtils.decompose_app_mkApps in execution by reflexivity.
  rewrite family, instances in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
  rewrite branch, selected, prepared, materialized in execution.
  destruct (TemplateDeltaFreeWork.weighted_request _
    (request_whnf raw_context (shared_subst0 values (Ast.bbody br)))
    (Some residual) _ execution) as [remaining [reduced cost_eq]].
  exists remaining. split; [exact reduced|lia].
Qed.



Local Lemma demanded_call_decreases argument answer residual cost
  (continue : Ast.term -> TemplatePartial.action Ast.term) :
  (forall result called, work argument result called -> result = argument) ->
  continue argument = TemplatePartial.call_whnf raw_context answer ->
  local_work (TemplatePartial.action_bind (TemplatePartial.call_whnf raw_context argument) continue)
    (Some residual) cost ->
  exists remaining, work answer residual remaining /\ remaining < cost.
Proof.
  intros stable terminal execution.
  cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind] in execution.
  depelim execution. destruct value as [value|]; [|now depelim execution].
  change (work argument value called) in H.
  cbn [eq_rect] in execution. rewrite (stable value called H), terminal in execution.
  destruct (TemplateDeltaFreeWork.weighted_request _ (request_whnf raw_context answer)
    (Some residual) _ execution) as [remaining [reduced cost_eq]].
  exists remaining. split; [exact reduced|lia].
Qed.

Local Lemma fix_constructor_work_decreases defs index def prefix suffix ind ctor u args residual cost :
  nth_error defs index = Some def ->
  TemplateBasicAst.rarg def = length prefix ->
  template_fix_relevance defs index = Some Relevant ->
  work (Ast.tApp (Ast.tFix defs index)
    (prefix ++ Ast.mkApps (Ast.tConstruct ind ctor u) args :: suffix)) residual cost ->
  exists remaining, work (Ast.mkApps
    (Ast.subst0 (template_recursive_subst false defs) (TemplateBasicAst.dbody def))
    (prefix ++ Ast.mkApps (Ast.tConstruct ind ctor u) args :: suffix))
    residual remaining /\ remaining < cost.
Proof.
  intros selected position relevant execution.
  destruct (atomic_application_dispatch_work (Ast.tFix defs index) (prefix ++ Ast.mkApps (Ast.tConstruct ind ctor u) args :: suffix) residual cost
    eq_refl) as [dispatched [continued smaller]].
  - intros answer called call. apply TemplateDeltaFreeFusion.head_weighted in call.
    now depelim call.
  - exact execution.
  - rewrite (TemplateDeltaStrictFocusProgress.fix_prefix declarations universes raw_context
      defs index def prefix suffix _ selected position relevant) in continued.
    destruct (demanded_call_decreases (Ast.mkApps (Ast.tConstruct ind ctor u) args) (Ast.mkApps (Ast.subst0 (template_recursive_subst false defs) (TemplateBasicAst.dbody def)) (prefix ++ Ast.mkApps (Ast.tConstruct ind ctor u) args :: suffix)) residual dispatched
      (TemplateDeltaStrictFocusProgress.fix_continue raw_context (Ast.tFix defs index)
        (Ast.subst0 (template_recursive_subst false defs) (TemplateBasicAst.dbody def))
        prefix suffix)) as [remaining [computed decreased]].
    + intros answer called evaluated.
      exact (constructor_receiver_work_result _ ind ctor u args answer called
        (AstUtils.decompose_app_mkApps (Ast.tConstruct ind ctor u) args eq_refl) evaluated).
    + unfold TemplateDeltaStrictFocusProgress.fix_continue.
      now rewrite AstUtils.decompose_app_mkApps by reflexivity.
    + exact continued.
    + exists remaining. split; [exact computed|lia].
Qed.

Local Lemma opaque_constant_work_result name u cb result cost :
  template_lookup declarations name = Some (Ast.Env.ConstantDecl cb) ->
  Ast.Env.cst_body cb = None ->
  work (Ast.tConst name u) result cost -> result = Ast.tConst name u.
Proof.
  intros found opaque execution.
  apply TemplateDeltaFreeFusion.head_weighted in execution.
  cbn [TemplatePartial.whnf_step] in execution. rewrite found in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
  rewrite opaque in execution. now depelim execution.
Qed.

Local Lemma stable_spine_work_result head args result cost :
  Ast.isApp head = false ->
  (forall answer called, work head answer called -> answer = head) ->
  TemplatePartial.p_application_step declarations universes raw_context head args =
    o_ret (Some (Ast.mkApps head args)) ->
  work (Ast.mkApps head args) result cost ->
  result = Ast.mkApps head args.
Proof.
  intros atomic stable stops execution.
  destruct args as [|arg args]; [now apply (stable _ cost)|].
  assert (rebuilt : Ast.mkApps head (arg :: args) = Ast.tApp head (arg :: args)).
  { destruct head; cbn in atomic; try discriminate; reflexivity. }
  rewrite rebuilt in execution.
  destruct (atomic_application_dispatch_work head _ result cost atomic stable execution)
    as [remaining [used smaller]].
  rewrite stops in used. now depelim used.
Qed.

Local Lemma quot_constructor_work_decreases name u cb matched prefix suffix
  mk mk_u mk_cb carrier rel payload handler residual cost :
  template_quot_registered universes name = true ->
  template_lookup declarations name = Some (Ast.Env.ConstantDecl cb) ->
  Ast.Env.cst_body cb = None ->
  (Ast.Env.cst_quot cb = Some QuotLift /\ matched = 5 \/
   Ast.Env.cst_quot cb = Some QuotInd /\ matched = 4) ->
  TemplatePartial.template_quot_relevance cb u matched = Some Relevant ->
  length prefix = matched ->
  template_lookup declarations mk = Some (Ast.Env.ConstantDecl mk_cb) ->
  Ast.Env.cst_body mk_cb = None ->
  Ast.Env.cst_quot mk_cb = Some QuotMk ->
  nth_error prefix 3 = Some handler ->
  work (Ast.tApp (Ast.tConst name u)
    (prefix ++ Ast.tApp (Ast.tConst mk mk_u) [carrier; rel; payload] :: suffix)) residual cost ->
  exists remaining, work (Ast.mkApps handler (payload :: suffix)) residual remaining /\ remaining < cost.
Proof.
  intros registered found opaque kind relevant position mk_found mk_opaque mk_tagged selected execution.
  set (receiver := Ast.tApp (Ast.tConst mk mk_u) [carrier; rel; payload]) in *.
  destruct (atomic_application_dispatch_work (Ast.tConst name u) (prefix ++ receiver :: suffix)
    residual cost eq_refl (fun answer called => opaque_constant_work_result name u cb answer called found opaque)
    execution) as [dispatched [continued smaller]].
  assert (selected_quot : TemplatePartial.p_application_step declarations universes raw_context
    (Ast.tConst name u) (prefix ++ receiver :: suffix) =
    TemplatePartial.p_quot_step declarations raw_context (Ast.tConst name u) cb u
      (prefix ++ receiver :: suffix) matched).
  { unfold TemplatePartial.p_application_step. rewrite registered, found.
    destruct kind as [[tag ->]|[tag ->]]; now rewrite tag. }
  assert (enough : 3 < length prefix).
  { destruct kind as [[_ ->]|[_ ->]]; lia. }
  rewrite selected_quot, <- position in continued.
  rewrite (TemplateDeltaStrictFocusProgress.quot_prefix declarations raw_context
    (Ast.tConst name u) cb u prefix suffix receiver ltac:(now rewrite position) enough) in continued.
  destruct (demanded_call_decreases receiver (Ast.mkApps handler (payload :: suffix)) residual dispatched
    (TemplateDeltaStrictFocusProgress.quot_continue declarations raw_context
      (Ast.tConst name u) prefix suffix)) as [remaining [computed decreased]].
  - intros answer called call.
    change (work (Ast.mkApps (Ast.tConst mk mk_u) [carrier; rel; payload]) answer called) in call.
    change (answer = Ast.mkApps (Ast.tConst mk mk_u) [carrier; rel; payload]).
    eapply stable_spine_work_result; [reflexivity| | |exact call].
    + intros. eapply opaque_constant_work_result; eassumption.
    + unfold TemplatePartial.p_application_step. destruct (template_quot_registered universes mk);
        [now rewrite mk_found, mk_tagged|reflexivity].
  - unfold TemplateDeltaStrictFocusProgress.quot_continue, TemplatePartial.p_quot_mk_spine, receiver.
    cbn [AstUtils.decompose_app]. now rewrite mk_found, mk_tagged, selected.
  - exact continued.
  - exists remaining. split; [exact computed|lia].
Qed.

Context (unfolds : kername -> bool).
Local Abbreviation locals := (K.read_context raw_context).
Local Abbreviation encode := (K.read (length raw_context)).
Local Abbreviation step := (head_step declarations universes unfolds locals Relevant).


Local Definition consumes_work raw next : Prop :=
  exists raw', next = encode raw' /\
    forall residual cost, work raw residual cost ->
      exists cost', work raw' residual cost' /\ cost' < cost.

Local Lemma read_application head args :
  encode (Ast.tApp head args) =
    K.encode (Ast.tApp (K.syntax (encode head)) (map (fun arg => K.syntax (encode arg)) args)).
Proof. reflexivity. Qed.

Local Lemma read_mkApps head args :
  encode (Ast.mkApps head args) =
    K.encode (Ast.mkApps (K.syntax (encode head)) (map (fun arg => K.syntax (encode arg)) args)).
Proof.
  unfold K.read, K.read_at, K.map_free_shared, syntax_equal. cbn [K.syntax].
  now rewrite map_free_mkApps.
Qed.

Local Lemma raw_delta_decreases raw next :
  unfold_constant_head (global_body declarations unfolds) raw = Some next ->
  forall residual cost, work raw residual cost ->
    exists cost', work next residual cost' /\ cost' < cost.
Proof.
  revert next. induction raw; intros next stepped residual cost execution;
    cbn [unfold_constant_head] in stepped; try discriminate.
  - destruct (unfold_constant_head (global_body declarations unfolds) raw) as [head|] eqn:exposed;
      [|discriminate].
    injection stepped as <-.
    eapply application_work_decreases; [|exact execution].
    exact (IHraw head eq_refl).
  - unfold global_body in stepped.
    destruct (unfolds c); [|discriminate].
    destruct (template_lookup declarations c) as [[cb|md]|] eqn:found; try discriminate.
    destruct (Ast.Env.cst_relevance cb); [|discriminate].
    destruct (Ast.Env.cst_body cb) as [body|] eqn:defined; [|discriminate].
    injection stepped as <-.
    eapply constant_work_decreases; eassumption.
Qed.

Local Lemma raw_head_decreases raw next :
  raw_head_contract raw = Some next ->
  forall residual cost, work raw residual cost ->
    exists cost', work next residual cost' /\ cost' < cost.
Proof.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci predicate receiver branches|p c|defs n|defs n|w|x|str|u values default A|ind n|? ? ?];
    intros stepped residual cost execution; try discriminate stepped.
  - injection stepped as <-. now eapply cast_work_decreases.
  - injection stepped as <-. now eapply let_work_decreases.
  - destruct head as [i|name|key xs|s|t kind A|na A B|na A b|na v A b|nested xs
      |kn u|ind u|ind n u|ci predicate receiver branches|projection receiver|mfix idx|mfix idx|w|x|str|u values default A|ind n|? ? ?]; try discriminate stepped.
    destruct args as [|arg args]; [discriminate|].
    injection stepped as <-. now eapply beta_work_decreases.
  - cbn [raw_head_contract] in stepped.
    unfold raw_projection_step in stepped.
    destruct (AstUtils.decompose_app c) as [head args] eqn:shape.
    unfold TemplateDeltaHeights.projection_field, raw_projection_cofix in stepped.
    rewrite shape in stepped.
    destruct head as [i|name|key xs|s|t kind A|na A B|na A b|na v A b|nested xs
      |kn u|ind u|ind n u|ci predicate receiver branches|projection receiver|mfix idx|mfix idx|w|x|str|u values default A|ind n|? ? ?]; try discriminate stepped.
    + destruct n; [|discriminate].
      destruct (ReflectEq.eqb ind (proj_ind p)) eqn:family; [|discriminate].
      destruct (nth_error args (proj_npars p + proj_arg p)) as [field|] eqn:selected;
        [|discriminate].
      injection stepped as <-.
      eapply projection_constructor_work_decreases; eassumption.
    + destruct (template_unfold true mfix idx) as [[rarg body]|] eqn:unfolded; [|discriminate].
      injection stepped as <-.
      eapply projection_cofix_work_decreases; eassumption.
  - injection stepped as <-. now eapply nat_work_decreases.
  - injection stepped as <-. eapply head_call_decreases; [|exact execution]. reflexivity.
Qed.

Local Lemma raw_case_decreases raw next :
  raw_case_contract declarations universes raw = Some next ->
  forall residual cost, work raw residual cost ->
    exists cost', work next residual cost' /\ cost' < cost.
Proof.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci predicate receiver branches|p c|defs n|defs n|w|x|str|u values default A|ind n|? ? ?];
    intros stepped residual cost execution; try discriminate stepped.
  cbn [raw_case_contract] in stepped. unfold with_constructor_branch in stepped.
  destruct (template_inductive declarations (ci_ind ci)) as [[md id]|] eqn:found; [|discriminate].
  destruct (AstUtils.decompose_app receiver) as [head args] eqn:shape.
  destruct head as [i|name|key xs|s|t kind A|na A B|na A b|na v A b|nested xs
    |kn u|ind u|ind n u|ci' predicate' receiver' branches'|p c|defs n|defs n|w|x|str|u values default A|ind n|? ? ?];
    try discriminate stepped.
  destruct (Ast.Env.ind_relevance id) eqn:relevant; [|discriminate].
  destruct (ReflectEq.eqb ind (ci_ind ci)) eqn:family; [|discriminate].
  destruct (template_masked_compare universes ind u (Ast.puinst predicate))
    as [[|]|] eqn:instance_eq; try discriminate.
  destruct (nth_error (Ast.Env.ind_ctors id) n) as [ctor|] eqn:ctor_eq;
    destruct (nth_error branches n) as [branch|] eqn:branch_eq; try discriminate.
  destruct (template_fields_context (ci_ind ci) (Ast.puinst predicate) md ctor
    (Ast.pparams predicate) (Ast.bcontext branch)) as [fields|] eqn:prepared; [|discriminate].
  destruct (template_context_values fields (skipn (ci_npar ci) args)) as [values|]
    eqn:materialized; [|discriminate].
  injection stepped as <-.
  rewrite <- shared_subst_exact.
  eapply case_constructor_work_decreases; eassumption.
Qed.

Local Lemma constructor_head_shape raw :
  constructor_head raw = true ->
  exists ind ctor u args, raw = Ast.mkApps (Ast.tConstruct ind ctor u) args.
Proof.
  unfold constructor_head.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default A|ind n|? ? ?];
    cbn [AstUtils.decompose_app Ast.isApp]; try discriminate.
  - destruct head; try discriminate. destruct args; [discriminate|].
    intros _. eexists _, _, _, (_ :: _). reflexivity.
  - intros _. exists ind, n, u, []. reflexivity.
Qed.

Local Lemma raw_fix_decreases defs index args next :
  fix_contraction defs index args = Some next ->
  forall residual cost, work (Ast.tApp (Ast.tFix defs index) args) residual cost ->
    exists cost', work next residual cost' /\ cost' < cost.
Proof.
  unfold fix_contraction.
  destruct (template_fix_relevance defs index) as [[|]|] eqn:marked; try discriminate.
  destruct (nth_error defs index) as [def|] eqn:selected; [|discriminate].
  destruct (nth_error args (TemplateBasicAst.rarg def)) as [arg|] eqn:position; [|discriminate].
  destruct (constructor_head arg) eqn:constructed; [|discriminate].
  unfold unfold_recursive, template_unfold. rewrite selected.
  cbn [option_map K.syntax]. intros equal residual cost evaluated. injection equal as <-.
  destruct (constructor_head_shape arg constructed) as [ind [ctor [u [fields ->]]]].
  set (prefix := firstn (TemplateBasicAst.rarg def) args).
  set (suffix := skipn (S (TemplateBasicAst.rarg def)) args).
  assert (arity : TemplateBasicAst.rarg def = length prefix).
  { unfold prefix. rewrite length_firstn. symmetry. apply Nat.min_l.
    assert (TemplateBasicAst.rarg def < length args) by (apply nth_error_Some; congruence).
    lia. }
  pose proof (template_spine_selected_split args _ _ position) as split_args.
  fold prefix suffix in split_args. rewrite split_args in evaluated |- *.
  rewrite shared_subst_exact.
  exact (fix_constructor_work_decreases defs index def prefix suffix ind ctor u fields
    residual cost selected arity marked evaluated).
Qed.

Local Lemma local_contraction_selected raw next :
  contract_local locals Relevant (encode raw) = Some next ->
  exists index declaration body,
    raw = Ast.tRel index /\ nth_error raw_context index = Some declaration /\
    TemplateBasicAst.decl_body declaration = Some body /\
    (TemplateBasicAst.decl_name declaration).(binder_relevance) = Relevant.
Proof.
  destruct raw; try solve [cbn [contract_local K.read K.read_at K.map_free_shared
    K.map_free K.map_free_step K.syntax] ; discriminate].
  rewrite K.read_rel. cbn [contract_local K.syntax].
  rewrite K.lookup_read_context.
  destruct (nth_error raw_context n) as [declaration|] eqn:found; [|discriminate].
  cbn [option_map TemplateBasicAst.map_decl TemplateBasicAst.decl_name TemplateBasicAst.decl_body].
  destruct (TemplateBasicAst.decl_name declaration).(binder_relevance) eqn:marked; [|discriminate].
  destruct (TemplateBasicAst.decl_body declaration) as [body|] eqn:defined; [|discriminate].
  intros _. now exists n, declaration, body.
Qed.

Context (scoped_bodies : forall index declaration body, nth_error raw_context index = Some declaration ->
  TemplateBasicAst.decl_body declaration = Some body ->
  Ast.closedn (length raw_context - S index) body = true).

Local Lemma root_decreases raw next :
  contract_root declarations unfolds locals Relevant (encode raw) = Some next ->
  consumes_work raw next.
Proof.
  unfold contract_root. rewrite contract_head_read.
  destruct (raw_head_contract raw) as [head|] eqn:stepped.
  - cbn [option_map]. intros observed. injection observed as <-.
    exists head. split; [reflexivity|now apply raw_head_decreases].
  - cbn [option_map].
    destruct (contract_local locals Relevant (encode raw)) as [local|] eqn:local_step.
    + intros observed. injection observed as <-.
      destruct (local_contraction_selected raw local local_step)
        as [index [declaration [body [-> [selected [defined marked]]]]]].
      rewrite (contract_local_read raw_context index declaration body selected defined marked
        (scoped_bodies index declaration body selected defined)) in local_step.
      injection local_step as local_eq. subst local.
      exists (Ast.lift (S index) 0 body). split; [reflexivity|].
      rewrite <- shared_lift_exact. intros residual cost.
      exact (local_work_decreases index declaration body residual cost selected defined).
    + rewrite K.read_context_length, contract_global_read.
      destruct (unfold_constant_head (global_body declarations unfolds) raw) as [head|] eqn:delta;
        [|discriminate].
      cbn [option_map]. intros observed. injection observed as <-.
      exists head. split; [reflexivity|now apply raw_delta_decreases].
Qed.

Context (quotients_opaque : TemplateDeltaFreeTotality.quotient_bodies_opaque declarations).

Local Lemma quot_eliminator_selected name instance matched :
  quotient_eliminator declarations universes name instance = Some matched ->
  template_quot_registered universes name = true /\
  exists cb, template_lookup declarations name = Some (Ast.Env.ConstantDecl cb) /\
    Ast.Env.cst_body cb = None /\
    (Ast.Env.cst_quot cb = Some QuotLift /\ matched = 5 \/
     Ast.Env.cst_quot cb = Some QuotInd /\ matched = 4) /\
    TemplatePartial.template_quot_relevance cb instance matched = Some Relevant.
Proof.
  unfold quotient_eliminator.
  destruct (template_quot_registered universes name) eqn:registered; [|discriminate].
  destruct (template_lookup declarations name) as [[cb|md]|] eqn:found; try discriminate.
  destruct (Ast.Env.cst_quot cb) as [kind|] eqn:tagged; [|discriminate].
  destruct kind; try discriminate.
  all: lazymatch goal with
    | |- context [TemplatePartial.template_quot_relevance ?cb ?u ?index] =>
        destruct (TemplatePartial.template_quot_relevance cb u index)
          as [[|]|] eqn:relevant; try discriminate
    end.
  all: intros observed; injection observed as <-.
  all: split; [reflexivity|exists cb].
  all: split; [reflexivity|].
  all: split; [exact (quotients_opaque _ _ _ found tagged)|].
  all: split; [first [now left | now right]|exact relevant].
Qed.

Local Lemma raw_quot_decreases kn instance args matched next :
  quotient_eliminator declarations universes kn instance = Some matched ->
  quotient_contraction declarations matched args = Some next ->
  forall residual cost, work (Ast.tApp (Ast.tConst kn instance) args) residual cost ->
    exists cost', work next residual cost' /\ cost' < cost.
Proof.
  intros chose stepped residual cost evaluated.
  destruct (quot_eliminator_selected _ _ _ chose)
    as [registered [cb [found [opaque [tag relevant]]]]].
  unfold quotient_contraction in stepped.
  destruct (nth_error args matched) as [arg|] eqn:position; [|discriminate].
  unfold TemplatePartial.p_quot_mk_spine in stepped.
  destruct arg as [i|name|key xs|s|t kind A|na A B|na A b|na v A b|head xs
    |name u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default A|ind n|? ? ?];
    cbn [AstUtils.decompose_app] in stepped; try discriminate.
  destruct head as [i|name|key hs|s|t cast_kind A|na A B|na A b|na v A b|nested hs
    |k u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u vals default A|ind n|? ? ?];
    try discriminate.
  destruct xs as [|carrier [|rel [|payload [|extra xs]]]]; try discriminate.
  destruct (template_lookup declarations k) as [[mk|md]|] eqn:mk_found; try discriminate.
  destruct (Ast.Env.cst_quot mk) as [kind|] eqn:mk_tagged; [|discriminate].
  destruct kind; try discriminate.
  destruct (nth_error args 3) as [handler|] eqn:chosen; [|discriminate].
  injection stepped as <-.
  set (prefix := firstn matched args).
  assert (arity : length prefix = matched).
  { unfold prefix. rewrite length_firstn. apply Nat.min_l.
    assert (matched < length args) by (apply nth_error_Some; congruence). lia. }
  assert (handler_in_prefix : nth_error prefix 3 = Some handler).
  { unfold prefix. rewrite nth_error_firstn. rewrite chosen.
    destruct tag as [[_ ->]|[_ ->]]; reflexivity. }
  set (suffix := skipn (S matched) args).
  pose proof (template_spine_selected_split args _ _ position) as split_args.
  fold prefix suffix in split_args. rewrite split_args in evaluated.
  exact (quot_constructor_work_decreases kn instance cb matched prefix suffix
    k u mk carrier rel payload handler residual cost registered found opaque tag relevant
    arity mk_found (quotients_opaque _ _ _ mk_found mk_tagged) mk_tagged handler_in_prefix evaluated).
Qed.

Local Lemma spine_decreases step head args next :
  (forall raw reduct, step (K.syntax (encode raw)) = Some reduct -> consumes_work raw reduct) ->
  step_spine step (K.syntax (encode head)) (map (fun arg => K.syntax (encode arg)) args) = Some next ->
  consumes_work (Ast.tApp head args) next.
Proof.
  intros decreases observed. unfold step_spine in observed.
  destruct args as [|arg args]; [discriminate|].
  cbn [map] in observed.
  destruct (Ast.isApp (K.syntax (encode head))); [discriminate|].
  destruct (step (K.syntax (encode head))) as [reduct|] eqn:stepped; [|discriminate].
  destruct (decreases head reduct stepped) as [head' [-> smaller]].
  cbn [option_map] in observed. injection observed as <-.
  exists (Ast.mkApps head' (arg :: args)). split.
  - now rewrite read_mkApps.
  - intros residual cost. now apply application_work_decreases.
Qed.

Local Lemma selected_argument_decreases step head args selected next :
  (forall raw reduct, step (K.syntax (encode raw)) = Some reduct -> consumes_work raw reduct) ->
  (forall prefix, length prefix = selected ->
    TemplateDeltaStrictFocus.argument_demanded declarations universes head prefix = true) ->
  step_selected_argument step (K.syntax (encode head)) (map (fun arg => K.syntax (encode arg)) args)
    (Some selected) = Some next ->
  consumes_work (Ast.tApp head args) next.
Proof.
  intros decreases demanded observed.
  unfold step_selected_argument in observed.
  rewrite step_argument_lookup, nth_error_map in observed.
  destruct (nth_error args selected) as [argument|] eqn:position; [|discriminate].
  cbn [option_map] in observed.
  destruct (step (K.syntax (encode argument))) as [reduct|] eqn:stepped; [|discriminate].
  destruct (decreases argument reduct stepped) as [argument' [-> smaller]].
  cbn [option_map] in observed. injection observed as <-.
  set (prefix := firstn selected args) in *.
  set (suffix := skipn (S selected) args) in *.
  exists (Ast.tApp head (prefix ++ argument' :: suffix)). split.
  - rewrite read_application. rewrite map_app, firstn_map, skipn_map. reflexivity.
  - intros residual cost.
    pose proof (template_spine_selected_split args _ _ position) as split_args.
    fold prefix suffix in split_args. rewrite split_args.
    assert (arity : length prefix = selected).
    { unfold prefix. rewrite length_firstn. apply Nat.min_l.
      assert (selected < length args) by (apply nth_error_Some; congruence). lia. }
    pose proof (demanded prefix arity) as demand.
    assert (atomic : Ast.isApp head = false).
    { now destruct (TemplateDeltaStrictFocusProgress.demanded_argument_equation
        declarations universes backend raw_context head prefix demand) as [atomic _]. }
    rewrite <- (TemplateDeltaStrictFocusProgress.selected_mkApps head prefix argument' suffix atomic).
    now apply TemplateDeltaStrictFocusProgress.demanded_argument_replay.
Qed.

Local Lemma application_decreases raw next :
  contract_application declarations unfolds locals Relevant (encode raw) = Some next ->
  consumes_work raw next.
Proof.
  unfold contract_application.
  destruct (contract_root declarations unfolds locals Relevant (encode raw)) as [root|] eqn:made.
  - intros observed. injection observed as <-. now apply root_decreases.
  - destruct raw; try discriminate.
    rewrite read_application. unfold contract_spine. cbn [K.syntax].
    apply spine_decreases. intros term reduct stepped. now apply root_decreases.
Qed.

Local Lemma head_redex_decreases raw next :
  contract_redex declarations universes unfolds locals Relevant (encode raw) = Some next ->
  consumes_work raw next.
Proof.
  unfold contract_redex.
  destruct (contract_application declarations unfolds locals Relevant (encode raw)) eqn:applied.
  { intros observed. injection observed as <-. now apply application_decreases. }
  rewrite contract_fix_read.
  destruct (contract_fix Relevant (K.encode raw)) as [fixed|] eqn:contracted.
  { cbn [option_map]. intros observed. injection observed as <-.
    exists (K.syntax fixed). split; [reflexivity|].
    destruct raw; try discriminate contracted.
    destruct raw; try discriminate contracted.
    cbn [contract_fix K.syntax] in contracted.
    destruct (fix_contraction mfix idx args) as [raw'|] eqn:reduced; [|discriminate].
    cbn [option_map] in contracted. injection contracted as <-.
    now apply raw_fix_decreases. }
  cbn [option_map]. rewrite contract_quot_read.
  destruct (raw_quot_contract declarations universes raw) as [quotient|] eqn:contracted_quotient.
  { cbn [option_map]. intros observed. injection observed as <-.
    exists quotient. split; [reflexivity|].
    destruct raw; try discriminate contracted_quotient.
    destruct raw as [i|name|key hs|s|t cast_kind A|na A B|na A b|na v A b|nested hs
      |k u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u vals default A|ind n|? ? ?];
      try discriminate contracted_quotient.
    cbn [raw_quot_contract] in contracted_quotient.
    destruct (quotient_eliminator declarations universes k u) as [selected|] eqn:chosen;
      [|discriminate].
    now apply (raw_quot_decreases k u args selected). }
  cbn [option_map]. rewrite K.read_context_length, contract_case_read.
  destruct (raw_case_contract declarations universes raw) as [branch|] eqn:case_result;
    [|discriminate].
  cbn [option_map]. intros observed. injection observed as <-.
  exists branch. split; [reflexivity|now apply raw_case_decreases].
Qed.

Local Lemma fix_selection_demands defs idx selected prefix :
  fix_argument_index defs idx = Some selected ->
  length prefix = selected ->
  TemplateDeltaStrictFocus.argument_demanded declarations universes (Ast.tFix defs idx) prefix = true.
Proof.
  unfold fix_argument_index, TemplateDeltaStrictFocus.argument_demanded.
  destruct (nth_error defs idx); destruct (template_fix_relevance defs idx) as [[|]|];
    try discriminate.
  intros chosen arity. injection chosen as <-. now rewrite arity, Nat.eqb_refl.
Qed.

Local Lemma quot_selection_demands kn u selected prefix :
  quotient_eliminator declarations universes kn u = Some selected ->
  length prefix = selected ->
  TemplateDeltaStrictFocus.argument_demanded declarations universes (Ast.tConst kn u) prefix = true.
Proof.
  intros chose arity.
  destruct (quot_eliminator_selected _ _ _ chose)
    as [registered [cb [found [opaque [tag relevant]]]]].
  unfold TemplateDeltaStrictFocus.argument_demanded. rewrite registered, found, opaque.
  destruct tag as [[tag ->]|[tag ->]];
    now rewrite arity, tag, relevant, Nat.eqb_refl.
Qed.

Local Lemma read_fix_syntax defs idx :
  K.syntax (encode (Ast.tFix defs idx)) = Ast.tFix (read_block (length raw_context) defs) idx.
Proof.
  unfold K.read, K.read_at, K.map_free_shared, syntax_equal.
  cbn [K.syntax K.map_free K.map_free_step]. now rewrite Nat.add_0_r.
Qed.

Local Lemma contract_step_decreases depth raw next :
  contract_step declarations universes unfolds locals depth Relevant (encode raw) = Some next ->
  consumes_work raw next.
Proof.
  revert raw next. induction depth as [|depth IH]; intros raw next observed;
    cbn [contract_step] in observed;
    destruct (contract_redex declarations universes unfolds locals Relevant (encode raw)) eqn:redex.
  1,3: injection observed as <-; now apply head_redex_decreases.
  1: discriminate.
  set (step_child := fun term => contract_step declarations universes unfolds locals depth Relevant (K.encode term))
    in observed.
  assert (decreases : forall term reduct,
    step_child (K.syntax (encode term)) = Some reduct -> consumes_work term reduct).
  { exact IH. }
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci predicate receiver branches|p receiver|defs n|defs n|w|x|str|u values default A|ind n|? ? ?];
    try discriminate observed.
  - rewrite read_application in observed. cbn [K.syntax] in observed.
    destruct head as [i|name|key xs|s|t kind A|na A B|na A b|na v A b|nested xs
      |kn u|ind u|ind n u|ci predicate receiver branches|p receiver|defs n|defs n|w|x|str|u values default A|ind n|? ? ?];
      try solve [eapply spine_decreases; [exact decreases|exact observed]].
    + change (step_quot_argument declarations universes step_child kn u
        (map (fun arg => K.syntax (encode arg)) args) = Some next) in observed.
      unfold step_quot_argument in observed.
      destruct (quotient_eliminator declarations universes kn u) as [selected|] eqn:chosen;
        [|discriminate].
      eapply selected_argument_decreases; [exact decreases| |exact observed].
      intros prefix arity. now apply (quot_selection_demands _ _ _ _ chosen).
    + rewrite read_fix_syntax in observed.
      change (step_fix_argument step_child (read_block (length raw_context) defs) n
        (map (fun arg => K.syntax (encode arg)) args) = Some next) in observed.
      unfold step_fix_argument in observed. rewrite fix_argument_read in observed.
      destruct (fix_argument_index defs n) as [selected|] eqn:chosen; [|discriminate].
      eapply selected_argument_decreases; [exact decreases| |].
      * intros prefix arity. now apply (fix_selection_demands _ _ _ _ chosen).
      * now rewrite read_fix_syntax.
  - change ((if relevant_case declarations ci then
      option_map (fun next => K.encode (Ast.tCase ci
        (Ast.map_predicate_k id (K.map_free (K.name_index (length raw_context))) 0 predicate)
        (K.syntax next) (Ast.map_branches_k (K.map_free (K.name_index (length raw_context))) 0 branches)))
        (step_child (K.syntax (encode receiver)))
      else None) = Some next) in observed.
    unfold relevant_case in observed.
    destruct (template_inductive declarations (ci_ind ci)) as [[md decl]|] eqn:found;
      [|discriminate].
    destruct (Ast.Env.ind_relevance decl) eqn:marked; [|discriminate].
    destruct (step_child (K.syntax (encode receiver))) as [reduct|] eqn:stepped;
      [|discriminate].
    destruct (decreases receiver reduct stepped) as [receiver' [-> smaller]].
    injection observed as <-.
    exists (Ast.tCase ci predicate receiver' branches). split; [reflexivity|].
    intros residual cost execution.
    destruct (TemplateDeltaStrictFocusProgress.relevant_case_frame declarations universes
      raw_context ci predicate branches md decl found marked) as [continue equation].
    exact (TemplateDeltaStrictFocusProgress.frame_replay declarations universes backend raw_context
      (fun subject => Ast.tCase ci predicate subject branches) continue receiver receiver'
      residual cost equation smaller execution).
  - change (option_map (fun next => K.encode (Ast.tProj p (K.syntax next)))
      (step_child (K.syntax (encode receiver))) = Some next) in observed.
    destruct (step_child (K.syntax (encode receiver))) as [reduct|] eqn:stepped;
      [|discriminate].
    destruct (decreases receiver reduct stepped) as [receiver' [-> smaller]].
    injection observed as <-.
    exists (Ast.tProj p receiver'). split; [reflexivity|].
    intros residual cost. now apply projection_work_decreases.
Qed.

Local Lemma head_step_decreases raw next :
  step (encode raw) = Some next -> consumes_work raw next.
Proof.
  unfold head_step. rewrite (step_receivers_agrees declarations universes unfolds locals
    (K.syntax (encode raw)) _ (Nat.le_refl _)).
  now apply contract_step_decreases.
Qed.

(** Replaying the retained execution through the encoded steps preserves its
    result. The terminal encoded term may still require rules absent from the
    encoded reducer. *)
Local Lemma head_execution_replays subject result :
  head_execution declarations universes unfolds locals Relevant subject result ->
  forall raw residual cost, subject = encode raw -> work raw residual cost ->
    exists raw' remaining, result = encode raw' /\
      work raw' residual remaining /\ remaining <= cost.
Proof.
  induction 1 as [subject stable|subject next result advanced finished IH].
  - intros raw residual cost read_source execution.
    exists raw, cost. now repeat split.
  - intros raw residual cost read_source execution. subst subject.
    destruct (head_step_decreases raw next advanced)
      as [next_raw [read_next decreases]].
    destruct (decreases residual cost execution) as [next_cost [replayed smaller]].
    destruct (IH next_raw residual next_cost read_next replayed)
      as [raw' [remaining [read_result [continued bounded]]]].
    exists raw', remaining. repeat split; try assumption. lia.
Qed.

Local Lemma encoded_head_accessible_from_work
  (decreases : forall raw next residual cost, step (encode raw) = Some next ->
    work raw residual cost ->
    exists raw' cost', next = encode raw' /\ work raw' residual cost' /\ cost' < cost)
  raw residual cost :
  work raw residual cost -> Acc (fun next current => step current = Some next) (encode raw).
Proof.
  revert raw residual. induction cost as [cost IH] using lt_wf_ind.
  intros raw residual execution. constructor. intros next stepped.
  destruct (decreases raw next residual cost stepped execution) as [raw' [cost' [-> [run smaller]]]].
  exact (IH cost' smaller raw' residual run).
Qed.

Local Lemma encoded_head_defined_from_work
  (decreases : forall raw next residual cost, step (encode raw) = Some next ->
    work raw residual cost ->
    exists raw' cost', next = encode raw' /\ work raw' residual cost' /\ cost' < cost)
  raw residual cost :
  work raw residual cost ->
  defined (reduce_head declarations universes unfolds locals Relevant (encode raw)).
Proof.
  intro execution. apply reduce_head_defined.
  exact (encoded_head_accessible_from_work decreases raw residual cost execution).
Qed.

(** For a term without a pending elimination, stability of the encoded
    step suffices to identify the retained head. *)
Local Lemma atomic_head_stopping_agrees raw residual cost :
  (match raw with Ast.tApp _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _ => False | _ => True end) ->
  Untyped.template_relevance declarations raw_context raw = Some Relevant ->
  head_step declarations universes (fun _ => true) (K.read_context raw_context) Relevant
    (K.read (length raw_context) raw) = None ->
  work raw residual cost -> raw = residual.
Proof.
  intros atomic relevant stable execution.
  assert (root_stable : contract_root declarations (fun _ => true) (K.read_context raw_context) Relevant
    (K.read (length raw_context) raw) = None).
  { destruct (K.read (length raw_context) raw) as [encoded] in stable |- *.
    destruct encoded; cbn [head_step step_receivers K.syntax] in stable;
      unfold contract_redex, contract_application in stable;
      destruct (contract_root _ _ _ _ _) eqn:root in stable |- *.
    all: try reflexivity; discriminate. }
  assert (returned : TemplatePartial.whnf_step declarations universes raw_context raw = o_ret (Some raw)).
  { destruct raw as [index|name|key args|s|subject kind ty|na ty body|na ty body|na v ty body
      |fn args|kn inst|ind inst|ind index inst|ci p c brs|proj recv|defs index|defs index
      |i|f|string|u values def ty|ind number|? ? ?];
      try contradiction; try reflexivity.
    - cbn [Untyped.template_relevance] in relevant.
      destruct (nth_error raw_context index) as [decl|] eqn:lookup; cbn [option_map] in relevant; [|discriminate].
      injection relevant as mark.
      destruct (TemplateBasicAst.decl_body decl) as [body|] eqn:defined_body.
      + unfold contract_root in root_stable.
        rewrite contract_head_read in root_stable.
        cbn [raw_head_contract option_map] in root_stable.
        rewrite (contract_local_read _ _ _ _ lookup defined_body mark (scoped_bodies _ _ _ lookup defined_body)) in root_stable.
        discriminate.
      + change ((match nth_error raw_context index with
          | Some d => match TemplateBasicAst.decl_body d with
            | Some value => TemplatePartial.call_whnf raw_context (shared_lift (S index) 0 value)
            | None => o_ret (Some (Ast.tRel index)) end
          | None => o_ret None end) = o_ret (Some (Ast.tRel index))).
        now rewrite lookup, defined_body.
    - unfold contract_root in root_stable; discriminate root_stable.
    - unfold contract_root in root_stable; discriminate root_stable.
    - cbn [Untyped.template_relevance] in relevant.
      destruct (template_lookup declarations kn) as [[cb|]|] eqn:lookup; try discriminate.
      injection relevant as mark.
      destruct cb.(Ast.Env.cst_body) as [body|] eqn:defined_body.
      + unfold contract_root in root_stable.
        rewrite contract_head_read in root_stable. cbn [raw_head_contract option_map] in root_stable.
        change (contract_global declarations (fun _ => true)
          (length (K.read_context raw_context)) Relevant (K.read (length raw_context) (Ast.tConst kn inst))
          = None) in root_stable.
        rewrite K.read_context_length, contract_global_read in root_stable.
        cbn [unfold_constant_head global_body] in root_stable. rewrite lookup, mark, defined_body in root_stable.
        discriminate.
      + cbn [TemplatePartial.whnf_step TemplatePartial.lift_option TemplatePartial.action_bind orec_bind].
        now rewrite ?lookup, ?defined_body.
    - unfold contract_root in root_stable; discriminate root_stable.
    - unfold contract_root in root_stable; discriminate root_stable. }
  apply TemplateDeltaFreeFusion.head_weighted in execution.
  rewrite returned in execution.
  depelim execution. reflexivity.
Qed.

Local Lemma projection_head_stopping_agrees projection receiver residual cost :
  (forall ind index inst args, AstUtils.decompose_app receiver = (Ast.tConstruct ind index inst, args) ->
    ReflectEq.eqb ind (proj_ind projection) = true -> index = 0) ->
  raw_projection_step projection receiver = None ->
  (forall exposed used, work receiver exposed used -> used < cost -> exposed = receiver) ->
  work (Ast.tProj projection receiver) residual cost ->
  Ast.tProj projection receiver = residual.
Proof.
  intros constructor_zero stopped receiver_stable execution.
  apply TemplateDeltaFreeFusion.head_weighted in execution.
  cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind]
    in execution.
  depelim execution. destruct value as [exposed|]; [|now depelim execution].
  change (work receiver exposed called) in H.
  cbn [eq_rect] in execution.
  rewrite (receiver_stable exposed called H ltac:(lia)) in execution.
  unfold raw_projection_step, TemplateDeltaHeights.projection_field,
    raw_projection_cofix in stopped.
  unfold TemplatePartial.p_projection_step in execution.
  destruct (AstUtils.decompose_app receiver) as [head args].
  destruct head as [i|x|key argv|s|t kind A|na A B|na A b|na v A b|f argv
    |kn u|ind u|ind n u|ci p c brs|pr c|mfix idx|mfix idx|i|f|string|u vals def A|ind n|? ? ?];
    try solve [depelim execution; reflexivity].
  - destruct (ReflectEq.eqb ind (proj_ind projection)) eqn:family; [|now depelim execution].
    specialize (constructor_zero ind n u args eq_refl family). subst n.
    destruct (nth_error args (proj_npars projection + proj_arg projection));
      [discriminate stopped|now depelim execution].
  - destruct (template_unfold true mfix idx) as [[argument body]|];
      [discriminate stopped|now depelim execution].
Qed.

Local Lemma relevant_case_head_stopping_agrees ci predicate receiver branches residual cost :
  relevant_case declarations ci = true ->
  raw_case_contract declarations universes (Ast.tCase ci predicate receiver branches) = None ->
  (forall exposed used, work receiver exposed used -> used < cost -> exposed = receiver) ->
  work (Ast.tCase ci predicate receiver branches) residual cost ->
  Ast.tCase ci predicate receiver branches = residual.
Proof.
  intros relevant stopped receiver_stable execution.
  unfold relevant_case in relevant.
  destruct (template_inductive declarations ci.(ci_ind)) as [[md id]|] eqn:lookup; [|discriminate].
  destruct id.(Ast.Env.ind_relevance) eqn:mark; [|discriminate].
  apply TemplateDeltaFreeFusion.head_weighted in execution.
  cbn [TemplatePartial.whnf_step] in execution.
  unfold TemplatePartial.p_case_step in execution. rewrite lookup in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
  rewrite mark in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind] in execution.
  depelim execution. destruct value as [exposed|]; [|now depelim execution].
  change (work receiver exposed called) in H.
  cbn [eq_rect] in execution.
  rewrite (receiver_stable exposed called H ltac:(lia)) in execution.
  cbn [raw_case_contract] in stopped.
  unfold with_constructor_branch in stopped. rewrite lookup, mark in stopped.
  destruct (AstUtils.decompose_app receiver) as [head args].
  destruct head as [i|x|key argv|s|t kind A|na A B|na A b|na v A b|f argv
    |kn u|ind u|ind n u|ci' p c brs|pr c|defs idx|defs idx|i|f|string|u vals def A|ind n|? ? ?];
    try solve [depelim execution; reflexivity]; try now depelim execution.
  destruct (ReflectEq.eqb ind ci.(ci_ind)); [|now depelim execution].
  destruct (template_masked_compare universes ind u predicate.(Ast.puinst)) as [[|]|];
    try (now depelim execution).
  destruct (nth_error branches n) as [br|] eqn:branch; [|now depelim execution].
  destruct (nth_error id.(Ast.Env.ind_ctors) n) as [ctor|] eqn:constructor_at; [|now depelim execution].
  destruct (template_fields_context ci.(ci_ind) predicate.(Ast.puinst) md ctor
    predicate.(Ast.pparams) br.(Ast.bcontext)) as [fields|]; [|now depelim execution].
  destruct (template_context_values fields (skipn ci.(ci_npar) args));
    [discriminate stopped|now depelim execution].
Qed.

Local Definition ordinary_application_head head : Prop :=
  match head with
  | Ast.tApp _ _ | Ast.tLambda _ _ _ | Ast.tConst _ _ | Ast.tFix _ _ => False
  | _ => True
  end.

Local Lemma ordinary_application_stopping_agrees head arg args residual cost :
  ordinary_application_head head ->
  (forall exposed used, work head exposed used -> used < cost -> exposed = head) ->
  work (Ast.tApp head (arg :: args)) residual cost ->
  Ast.tApp head (arg :: args) = residual.
Proof.
  intros ordinary head_stable execution.
  assert (atomic : Ast.isApp head = false) by (destruct head; cbn in *; tauto).
  destruct (atomic_application_dispatch_work_bounded _ _ _ _ atomic head_stable execution) as [used [dispatch _]].
  destruct head; cbn [ordinary_application_head] in ordinary; try contradiction;
    cbn [TemplatePartial.p_application_step TemplatePartial.lift_option Ast.mkApps] in dispatch;
    now depelim dispatch.
Qed.


Local Lemma fix_application_stopping_agrees defs index arg args residual cost :
  (forall n selected ind ctor u fields,
    fix_argument_index defs index = Some n ->
    nth_error (arg :: args) n = Some selected ->
    AstUtils.decompose_app selected = (Ast.tConstruct ind ctor u, fields) ->
    constructor_head selected = true) ->
  fix_contraction defs index (arg :: args) = None ->
  (forall n selected exposed used,
    fix_argument_index defs index = Some n ->
    nth_error (arg :: args) n = Some selected ->
    work selected exposed used -> used < cost -> exposed = selected) ->
  work (Ast.tApp (Ast.tFix defs index) (arg :: args)) residual cost ->
  Ast.tApp (Ast.tFix defs index) (arg :: args) = residual.
Proof.
  intros canonical stopped selected_stable execution.
  destruct (atomic_application_dispatch_work_bounded (Ast.tFix defs index) (arg :: args)
    residual cost eq_refl) as [used [dispatch dispatch_bound]].
  - intros answer called call _. apply TemplateDeltaFreeFusion.head_weighted in call.
    now depelim call.
  - exact execution.
  - unfold fix_contraction, fix_argument_index in *.
    unfold TemplatePartial.p_application_step in dispatch.
    destruct (nth_error defs index) as [definition|] eqn:definition_at.
    2:{ unfold template_unfold in dispatch. rewrite definition_at in dispatch. now depelim dispatch. }
    destruct (nth_error (arg :: args) definition.(TemplateBasicAst.rarg)) as [selected|]
      eqn:argument_at.
    2:{ unfold template_unfold in dispatch. rewrite definition_at in dispatch.
        cbn [option_map TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in dispatch.
        rewrite argument_at in dispatch. now depelim dispatch. }
    destruct (template_fix_relevance defs index) as [[|]|] eqn:relevance_at.
    2,3: unfold template_unfold in dispatch; rewrite definition_at in dispatch;
      cbn [option_map TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in dispatch;
      rewrite ?argument_at, ?relevance_at in dispatch; now depelim dispatch.
    rewrite ?definition_at, ?argument_at in stopped.
    destruct (constructor_head selected) eqn:not_constructor.
    { unfold unfold_recursive, template_unfold in stopped. rewrite definition_at in stopped. discriminate. }
    unfold template_unfold in dispatch. rewrite definition_at in dispatch.
    cbn [option_map TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in dispatch.
    rewrite ?argument_at, ?relevance_at in dispatch.
    cbn [TemplatePartial.action_bind TemplatePartial.call_whnf TemplatePartial.lift_option orec_bind]
      in dispatch.
    depelim dispatch. destruct value as [exposed|]; [|now depelim dispatch].
    change (work selected exposed called) in H.
    cbn [eq_rect] in dispatch.
    rewrite (selected_stable _ _ _ _ eq_refl argument_at H ltac:(lia)) in dispatch.
    assert (rebuilt : Ast.mkApps (Ast.tFix defs index)
      (firstn (TemplateBasicAst.rarg definition) (arg :: args) ++
        selected :: skipn (S (TemplateBasicAst.rarg definition)) (arg :: args)) =
      Ast.tApp (Ast.tFix defs index) (arg :: args)).
    { rewrite <- (template_spine_selected_split _ _ _ argument_at). reflexivity. }
    destruct (AstUtils.decompose_app selected) as [hd spine_args] eqn:shape.
    destruct hd as [i|x|key argv|s|t kind A|na A B|na A b|na v A b|f argv
      |kn u|ind u|ind ctor u|ci p c brs|pr c|mfix idx|mfix idx|i|f|string|u vals default A|ind n|? ? ?].
    all: try solve [
      change (local_work (o_ret (Some (Ast.mkApps (Ast.tFix defs index)
        (firstn (TemplateBasicAst.rarg definition) (arg :: args) ++
          selected :: skipn (S (TemplateBasicAst.rarg definition)) (arg :: args)))))
        (Some residual) continued) in dispatch;
      rewrite rebuilt in dispatch; now depelim dispatch].
    pose proof (canonical _ _ _ _ _ _ eq_refl argument_at shape) as constructed. congruence.
Qed.

Local Lemma quotient_application_stopping_agrees name instance arg args matched selected residual cost :
  quotient_eliminator declarations universes name instance = Some matched ->
  nth_error (arg :: args) matched = Some selected ->
  quotient_contraction declarations matched (arg :: args) = None ->
  (forall exposed used, work selected exposed used -> used < cost -> exposed = selected) ->
  work (Ast.tApp (Ast.tConst name instance) (arg :: args)) residual cost ->
  Ast.tApp (Ast.tConst name instance) (arg :: args) = residual.
Proof.
  intros chose at_index stopped selected_stable execution.
  destruct (quot_eliminator_selected _ _ _ chose)
    as [registered [cb [found [opaque [tag relevant]]]]].
  destruct (atomic_application_dispatch_work_bounded (Ast.tConst name instance) (arg :: args)
    residual cost eq_refl) as [used [dispatch dispatch_bound]].
  - intros answer called call _. eapply opaque_constant_work_result; eassumption.
  - exact execution.
  - set (prefix := firstn matched (arg :: args)).
    set (suffix := skipn (S matched) (arg :: args)).
    pose proof (template_spine_selected_split (arg :: args) _ _ at_index) as original.
    fold prefix suffix in original.
    assert (arity : length prefix = matched).
    { unfold prefix. rewrite length_firstn. apply Nat.min_l.
      assert (matched < length (arg :: args)) by (apply nth_error_Some; congruence). lia. }
    assert (bound : 3 < length prefix).
    { rewrite arity. destruct tag as [[_ ->]|[_ ->]]; lia. }
    assert (continued :
      local_work (TemplatePartial.p_quot_step declarations raw_context
         (Ast.tConst name instance) cb instance (prefix ++ selected :: suffix) (length prefix))
        (Some residual) used).
    { unfold TemplatePartial.p_application_step in dispatch.
      rewrite registered, found in dispatch.
      rewrite <- original. rewrite arity.
      destruct tag as [[kind ->]|[kind ->]]; now rewrite kind in dispatch. }
    rewrite (TemplateDeltaStrictFocusProgress.quot_prefix declarations raw_context
      (Ast.tConst name instance) cb instance prefix suffix selected
      (eq_ind_r (fun n => TemplatePartial.template_quot_relevance cb instance n = Some Relevant)
        relevant arity) bound) in continued.
    cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind] in continued.
    depelim continued. destruct value as [exposed|]; [|now depelim continued].
    change (work selected exposed called) in H.
    pose proof (selected_stable _ _ H ltac:(lia)) as unchanged. subst exposed.
    cbn [eq_rect] in continued0.
    unfold TemplateDeltaStrictFocusProgress.quot_continue in continued0.
    unfold quotient_contraction in stopped. rewrite at_index in stopped.
    assert (same_handler : nth_error prefix 3 = nth_error (arg :: args) 3).
    { unfold prefix. rewrite nth_error_firstn.
      destruct tag as [[_ ->]|[_ ->]]; reflexivity. }
    assert (rebuilt : Ast.mkApps (Ast.tConst name instance)
      (prefix ++ selected :: suffix) = Ast.tApp (Ast.tConst name instance) (arg :: args)).
    { rewrite <- original. reflexivity. }
    rewrite same_handler in continued0.
    destruct (TemplatePartial.p_quot_mk_spine declarations selected),
      (nth_error (arg :: args) 3); try discriminate stopped;
      rewrite rebuilt in continued0; now depelim continued0.
Qed.

Local Lemma stopped_fix_without_argument defs index arg args residual cost :
  (forall n, fix_argument_index defs index = Some n -> nth_error (arg :: args) n = None) ->
  work (Ast.tApp (Ast.tFix defs index) (arg :: args)) residual cost ->
  Ast.tApp (Ast.tFix defs index) (arg :: args) = residual.
Proof.
  intros insufficient execution.
  destruct (atomic_application_dispatch_work (Ast.tFix defs index) (arg :: args)
    residual cost eq_refl) as [used [dispatch _]].
  - intros answer called call. apply TemplateDeltaFreeFusion.head_weighted in call.
    now depelim call.
  - exact execution.
  - unfold TemplatePartial.p_application_step, template_unfold in dispatch.
    unfold fix_argument_index in insufficient.
    destruct (nth_error defs index) as [definition|] eqn:definition_at;
      cbn [option_map TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in dispatch;
      [|now depelim dispatch].
    destruct (nth_error (arg :: args) definition.(TemplateBasicAst.rarg)) as [selected|]
      eqn:argument_at; [|now depelim dispatch].
    destruct (template_fix_relevance defs index) as [[|]|] eqn:relevance_at.
    + specialize (insufficient _ eq_refl). congruence.
    + now depelim dispatch.
    + now depelim dispatch.
Qed.

Local Lemma stopped_constant_without_argument name instance cb arg args residual cost :
  template_lookup declarations name = Some (Ast.Env.ConstantDecl cb) ->
  Ast.Env.cst_body cb = None ->
  (forall n, quotient_eliminator declarations universes name instance = Some n ->
    nth_error (arg :: args) n = None) ->
  work (Ast.tApp (Ast.tConst name instance) (arg :: args)) residual cost ->
  Ast.tApp (Ast.tConst name instance) (arg :: args) = residual.
Proof.
  intros found opaque insufficient execution.
  destruct (atomic_application_dispatch_work (Ast.tConst name instance) (arg :: args)
    residual cost eq_refl) as [used [dispatch _]].
  - intros answer called call. eapply opaque_constant_work_result; eassumption.
  - exact execution.
  - unfold TemplatePartial.p_application_step in dispatch.
    unfold quotient_eliminator in insufficient.
    destruct (template_quot_registered universes name) eqn:registered;
      [|now depelim dispatch].
    rewrite found in dispatch, insufficient.
    destruct cb.(Ast.Env.cst_quot) as [[]|] eqn:kind;
      try solve [depelim dispatch; reflexivity].
    all: unfold TemplatePartial.p_quot_step in dispatch.
    all: lazymatch type of dispatch with
      | local_work (match nth_error _ ?n with _ => _ end) _ _ =>
        destruct (nth_error (arg :: args) n) as [selected|] eqn:argument_at;
        [destruct (TemplatePartial.template_quot_relevance cb instance n) as [[|]|] eqn:mark;
          [specialize (insufficient n eq_refl); congruence|now depelim dispatch|now depelim dispatch]
        |now depelim dispatch]
      end.
Qed.
Local Lemma stopped_redex subject :
  head_step declarations universes (fun _ => true) locals Relevant subject = None ->
  contract_redex declarations universes (fun _ => true) locals Relevant subject = None.
Proof.
  destruct subject as [term].
  destruct term; cbn [head_step step_receivers K.syntax]; intros stopped;
    destruct (contract_redex _ _ _ _ _) in stopped |- *.
  all: try reflexivity; discriminate.
Qed.

Local Lemma selected_argument_stable head args n selected :
  nth_error args n = Some selected ->
  step_selected_argument (step_receivers declarations universes (fun _ => true) locals)
    head (map (fun arg => K.syntax (encode arg)) args) (Some n) = None ->
  head_step declarations universes (fun _ => true) locals Relevant (encode selected) = None.
Proof.
  intros found stopped.
  cbn [step_selected_argument] in stopped.
  rewrite step_argument_lookup, nth_error_map, found in stopped.
  cbn [option_map] in stopped.
  unfold head_step. destruct (step_receivers declarations universes (fun _ => true) locals
    (K.syntax (encode selected))); [discriminate stopped|reflexivity].
Qed.

(** Covered weak-head shapes. Each constructor records the information needed
    to recover the retained request tree from a stopped encoded term. *)
(** The leaf rule admits other stable heads, for example a checked singleton
    at the bottom of a demanded receiver frame. *)
Inductive receiver_frames (leaf : Ast.term -> Prop) : Ast.term -> Prop :=
| receiver_leaf raw : leaf raw -> receiver_frames leaf raw
| receiver_atom raw :
    (match raw with Ast.tApp _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _ => False | _ => True end) ->
    Untyped.template_relevance declarations raw_context raw = Some Relevant ->
    receiver_frames leaf raw
| receiver_application head arg args :
    receiver_frames leaf head ->
    ordinary_application_head head ->
    receiver_frames leaf (Ast.tApp head (arg :: args))
| receiver_fix defs index arg args n selected :
    fix_argument_index defs index = Some n ->
    nth_error (arg :: args) n = Some selected ->
    receiver_frames leaf selected ->
    (forall ind ctor u fields,
      AstUtils.decompose_app selected = (Ast.tConstruct ind ctor u, fields) ->
      constructor_head selected = true) ->
    receiver_frames leaf (Ast.tApp (Ast.tFix defs index) (arg :: args))
| receiver_quot name instance arg args n selected :
    quotient_eliminator declarations universes name instance = Some n ->
    nth_error (arg :: args) n = Some selected ->
    receiver_frames leaf selected ->
    receiver_frames leaf (Ast.tApp (Ast.tConst name instance) (arg :: args))
| receiver_fix_without_argument defs index arg args :
    (forall n, fix_argument_index defs index = Some n -> nth_error (arg :: args) n = None) ->
    receiver_frames leaf (Ast.tApp (Ast.tFix defs index) (arg :: args))
| receiver_opaque_constant name instance cb arg args :
    template_lookup declarations name = Some (Ast.Env.ConstantDecl cb) ->
    Ast.Env.cst_body cb = None ->
    (forall n, quotient_eliminator declarations universes name instance = Some n ->
      nth_error (arg :: args) n = None) ->
    receiver_frames leaf (Ast.tApp (Ast.tConst name instance) (arg :: args))
| receiver_projection projection receiver :
    receiver_frames leaf receiver ->
    (forall ind index inst args, AstUtils.decompose_app receiver = (Ast.tConstruct ind index inst, args) ->
      ReflectEq.eqb ind (proj_ind projection) = true -> index = 0) ->
    receiver_frames leaf (Ast.tProj projection receiver)
| receiver_case ci predicate receiver branches :
    receiver_frames leaf receiver ->
    relevant_case declarations ci = true ->
    receiver_frames leaf (Ast.tCase ci predicate receiver branches).

Definition receiver_head := receiver_frames (fun _ => False).

Local Lemma stopped_application_child fn arg args :
  ordinary_application_head fn ->
  head_step declarations universes (fun _ => true) locals Relevant (encode (Ast.tApp fn (arg :: args))) = None ->
  head_step declarations universes (fun _ => true) locals Relevant (encode (fn)) = None.
Proof.
  intros ordinary stable.
    change (step_receivers declarations universes (fun _ => true) locals
      (Ast.tApp (K.syntax (encode fn)) (map (fun arg => K.syntax (encode arg)) (arg :: args))) =
      None) in stable.
    cbn [step_receivers] in stable.
    destruct (contract_redex declarations universes (fun _ => true) locals Relevant
      (K.encode (Ast.tApp (K.syntax (encode fn))
        (map (fun arg => K.syntax (encode arg)) (arg :: args))))) eqn:root in stable; [discriminate|].
    destruct fn; cbn [ordinary_application_head] in ordinary; try contradiction ordinary;
      cbn [K.read K.read_at K.map_free_shared TemplateSyntaxSharing.syntax_equal
        K.map_free K.map_free_step K.syntax] in stable;
      cbn [map step_spine Ast.isApp] in stable;
      cbn [head_step K.syntax];
      lazymatch goal with
      | H : option_map _ ?step = None |- _ =>
          destruct step eqn:child in H; [discriminate H|exact child]
      end.
Qed.

Local Lemma stopped_fix_child defs idx arg args n selected :
  fix_argument_index defs idx = Some n -> nth_error (arg :: args) n = Some selected ->
  head_step declarations universes (fun _ => true) locals Relevant (encode (Ast.tApp (Ast.tFix defs idx) (arg :: args))) = None ->
  head_step declarations universes (fun _ => true) locals Relevant (encode (selected)) = None.
Proof.
  intros chosen found stable.
    set (raw := Ast.tApp (Ast.tFix defs idx) (arg :: args)) in *.
    assert (redex : contract_redex declarations universes (fun _ => true) locals Relevant (encode raw)
      = None).
    { now apply stopped_redex. }
  apply (selected_argument_stable (Ast.tFix (read_block (length raw_context) defs) idx)
        (arg :: args) n selected found).
      change (step_receivers declarations universes (fun _ => true) locals (K.syntax (encode raw))
        = None) in stable.
      unfold raw in stable. rewrite (read_application (Ast.tFix defs idx) (arg :: args)) in stable.
      cbn [K.syntax step_receivers] in stable.
      rewrite <- (read_application (Ast.tFix defs idx) (arg :: args)) in stable.
      fold raw in stable. rewrite redex, read_fix_syntax in stable.
      unfold step_fix_argument in stable.
      now rewrite fix_argument_read, chosen in stable.
Qed.

Local Lemma stopped_quotient_child name instance arg args n selected :
  quotient_eliminator declarations universes name instance = Some n -> nth_error (arg :: args) n = Some selected ->
  head_step declarations universes (fun _ => true) locals Relevant (encode (Ast.tApp (Ast.tConst name instance) (arg :: args))) = None ->
  head_step declarations universes (fun _ => true) locals Relevant (encode (selected)) = None.
Proof.
  intros chosen found stable.
    set (raw := Ast.tApp (Ast.tConst name instance) (arg :: args)) in *.
    assert (redex : contract_redex declarations universes (fun _ => true) locals Relevant (encode raw)
      = None).
    { now apply stopped_redex. }
  apply (selected_argument_stable (Ast.tConst name instance) (arg :: args) n selected found).
      change (match contract_redex declarations universes (fun _ => true) locals Relevant (encode raw)
      with
      | Some next => Some next
      | None => step_quot_argument declarations universes
          (step_receivers declarations universes (fun _ => true) locals) name instance
          (map (fun arg => K.syntax (encode arg)) (arg :: args))
      end = None) in stable.
      rewrite redex in stable. unfold step_quot_argument in stable.
      now rewrite chosen in stable.
Qed.

Local Lemma stopped_projection_frame pr recv :
  head_step declarations universes (fun _ => true) locals Relevant (encode (Ast.tProj pr recv)) = None ->
  head_step declarations universes (fun _ => true) locals Relevant (encode (recv)) = None.
Proof.
  intros stable.
    change (match contract_redex declarations universes (fun _ => true) locals Relevant
      (encode (Ast.tProj pr recv)) with
    | Some next => Some next
    | None => option_map (fun next => K.encode (Ast.tProj pr (K.syntax next)))
        (head_step declarations universes (fun _ => true) locals Relevant (encode recv))
    end = None) in stable.
    destruct (contract_redex declarations universes (fun _ => true) locals Relevant
      (encode (Ast.tProj pr recv))) eqn:root in stable; [discriminate|].
    destruct (head_step declarations universes (fun _ => true) locals Relevant (encode recv))
      eqn:child in stable; [discriminate|exact child].
Qed.

Local Lemma stopped_case_frame ci predicate recv branches :
  relevant_case declarations ci = true ->
  head_step declarations universes (fun _ => true) locals Relevant (encode (Ast.tCase ci predicate recv branches)) = None ->
  head_step declarations universes (fun _ => true) locals Relevant (encode (recv)) = None.
Proof.
  intros relevant stable.
    change (match contract_redex declarations universes (fun _ => true) locals Relevant
      (encode (Ast.tCase ci predicate recv branches)) with
    | Some next => Some next
    | None => if relevant_case declarations ci then
        option_map (fun next => K.encode (Ast.tCase ci
          (Ast.map_predicate_k id (K.map_free (K.name_index (length raw_context))) 0 predicate)
          (K.syntax next) (Ast.map_branches_k (K.map_free (K.name_index (length raw_context))) 0 branches)))
          (head_step declarations universes (fun _ => true) locals Relevant (encode recv))
      else None
    end = None) in stable.
    destruct (contract_redex declarations universes (fun _ => true) locals Relevant
      (encode (Ast.tCase ci predicate recv branches))) eqn:root in stable; [discriminate|].
    rewrite relevant in stable.
    destruct (head_step declarations universes (fun _ => true) locals Relevant (encode recv))
      eqn:child in stable; [discriminate|exact child].
Qed.

Local Lemma receiver_frames_stopping_bounded (leaf : Ast.term -> Prop) raw residual cost limit :
  (forall raw residual cost, leaf raw -> work raw residual cost -> cost <= limit -> raw = residual) ->
  receiver_frames leaf raw ->
  head_step declarations universes (fun _ => true) locals Relevant (encode raw) = None ->
  work raw residual cost -> cost <= limit -> raw = residual.
Proof.
  intros leaf_agrees shape. revert residual cost.
  induction shape as [raw checked|raw atomic relevant|fn arg args shape IH ordinary|defs idx arg args n selected chosen found shape IH canonical
    |name instance arg args n selected chosen found shape IH
    |defs idx arg args insufficient|name instance cb arg args found opaque insufficient
    |pr recv shape IH zero|ci predicate recv branches shape IH relevant];
    intros residual cost stable execution bounded.
  - eapply leaf_agrees; eassumption.
  - eapply atomic_head_stopping_agrees; eassumption.
  - apply (ordinary_application_stopping_agrees fn arg args residual cost ordinary); [|exact execution].
    intros exposed used head_execution smaller. symmetry. eapply IH; [|exact head_execution|lia].
    now apply (stopped_application_child fn arg args).
  - set (raw := Ast.tApp (Ast.tFix defs idx) (arg :: args)) in *.
    assert (redex : contract_redex declarations universes (fun _ => true) locals Relevant (encode raw)
      = None).
    { now apply stopped_redex. }
    assert (stopped : fix_contraction defs idx (arg :: args) = None).
    { unfold contract_redex in redex.
      destruct (contract_application declarations (fun _ => true) locals Relevant (encode raw));
        [discriminate|].
      unfold raw in redex. rewrite contract_fix_read in redex.
      cbn [contract_fix K.syntax] in redex.
      destruct (fix_contraction defs idx (arg :: args)); cbn [option_map] in redex;
        [discriminate|reflexivity]. }
    assert (child : head_step declarations universes (fun _ => true) locals Relevant (encode selected) = None).
    { now apply (stopped_fix_child defs idx arg args n selected). }
    eapply fix_application_stopping_agrees; [|exact stopped| |exact execution].
    + intros n' selected' ind ctor u fields chosen' at_index shape'.
      rewrite chosen in chosen'. injection chosen' as <-.
      rewrite found in at_index. injection at_index as <-. now apply (canonical _ _ _ _ shape').
    + intros n' selected' exposed used chosen' found' evaluated smaller.
      rewrite chosen in chosen'. injection chosen' as <-.
      rewrite found in found'. injection found' as <-.
      symmetry. eapply IH; [eassumption|eassumption|lia].
  - set (raw := Ast.tApp (Ast.tConst name instance) (arg :: args)) in *.
    assert (redex : contract_redex declarations universes (fun _ => true) locals Relevant (encode raw)
      = None).
    { now apply stopped_redex. }
    assert (stopped : quotient_contraction declarations n (arg :: args) = None).
    { unfold contract_redex in redex.
      destruct (contract_application declarations (fun _ => true) locals Relevant (encode raw));
        [discriminate|].
      change (match contract_quot declarations universes Relevant (encode raw) with
        | Some next => Some next
        | None => contract_case declarations universes (length locals) Relevant (encode raw)
        end = None) in redex.
      unfold raw in redex. rewrite contract_quot_read in redex.
      cbn [raw_quot_contract] in redex. rewrite chosen in redex.
      destruct (quotient_contraction declarations n (arg :: args)); [discriminate|reflexivity]. }
    assert (child : head_step declarations universes (fun _ => true) locals Relevant (encode selected) = None).
    { now apply (stopped_quotient_child name instance arg args n selected). }
    eapply quotient_application_stopping_agrees; [exact chosen|exact found|exact stopped| |exact execution].
    intros exposed used observed smaller; symmetry; eapply IH; [eassumption|exact observed|lia].
  - now eapply stopped_fix_without_argument.
  - eapply stopped_constant_without_argument; eassumption.
  - change (match contract_redex declarations universes (fun _ => true) locals Relevant
      (encode (Ast.tProj pr recv)) with
    | Some next => Some next
    | None => option_map (fun next => K.encode (Ast.tProj pr (K.syntax next)))
        (head_step declarations universes (fun _ => true) locals Relevant (encode recv))
    end = None) in stable.
    destruct (contract_redex declarations universes (fun _ => true) locals Relevant
      (encode (Ast.tProj pr recv))) eqn:root in stable; [discriminate|].
    destruct (head_step declarations universes (fun _ => true) locals Relevant (encode recv))
      eqn:child in stable; [discriminate|].
    eapply (projection_head_stopping_agrees pr recv residual cost); [exact zero| |intros exposed used observed smaller; symmetry; eapply IH; [eassumption|exact observed|lia]|exact execution].
    unfold contract_redex, contract_application, contract_root in root.
    rewrite contract_head_read in root.
    cbn [raw_head_contract] in root.
    destruct (raw_projection_step pr recv); [discriminate|reflexivity].
  - change (match contract_redex declarations universes (fun _ => true) locals Relevant
      (encode (Ast.tCase ci predicate recv branches)) with
    | Some next => Some next
    | None => if relevant_case declarations ci then
        option_map (fun next => K.encode (Ast.tCase ci
          (Ast.map_predicate_k id (K.map_free (K.name_index (length raw_context))) 0 predicate)
          (K.syntax next) (Ast.map_branches_k (K.map_free (K.name_index (length raw_context))) 0 branches)))
          (head_step declarations universes (fun _ => true) locals Relevant (encode recv))
      else None
    end = None) in stable.
    destruct (contract_redex declarations universes (fun _ => true) locals Relevant
      (encode (Ast.tCase ci predicate recv branches))) eqn:root in stable; [discriminate|].
    rewrite relevant in stable.
    destruct (head_step declarations universes (fun _ => true) locals Relevant (encode recv))
      eqn:child in stable; [discriminate|].
    eapply (relevant_case_head_stopping_agrees ci predicate recv branches residual cost); [exact relevant| |intros exposed used observed smaller; symmetry; eapply IH; [eassumption|exact observed|lia]|exact execution].
    unfold contract_redex in root.
    change (contract_case declarations universes (length locals) Relevant
      (encode (Ast.tCase ci predicate recv branches)) = None) in root.
    rewrite K.read_context_length, contract_case_read in root.
    destruct (raw_case_contract declarations universes (Ast.tCase ci predicate recv branches));
      [discriminate|reflexivity].
Qed.

Theorem receiver_frames_stopping_agrees (leaf : Ast.term -> Prop) raw residual cost :
  (forall raw residual cost, leaf raw -> work raw residual cost -> raw = residual) ->
  receiver_frames leaf raw ->
  head_step declarations universes (fun _ => true) locals Relevant (encode raw) = None ->
  work raw residual cost -> raw = residual.
Proof.
  intros agrees frame stable execution.
  eapply receiver_frames_stopping_bounded; [|exact frame|exact stable|exact execution|apply Nat.le_refl].
  intros raw' residual' cost' checked retained _.
  exact (agrees raw' residual' cost' checked retained).
Qed.

Theorem receiver_head_stopping_agrees raw residual cost :
  receiver_head raw ->
  head_step declarations universes (fun _ => true) locals Relevant (encode raw) = None ->
  work raw residual cost -> raw = residual.
Proof.
  eapply (receiver_frames_stopping_agrees (fun _ => False)).
  intros raw' residual' cost' impossible. contradiction.
Qed.

Lemma singleton_plan_stopping_agrees compare raw residual cost :
  (exists fields X Y ci p receiver cd br,
    raw_singleton_plan declarations raw = Some (fields, X, Y, ci, p, receiver, cd, br)) ->
  (forall fields X Y count,
    (exists fields' ci p receiver cd br, fields = fields' ++ raw_context /\
      raw_singleton_plan declarations raw = Some (fields', X, Y, ci, p, receiver, cd, br)) ->
    TemplateDeltaFreeWork.local_calls declarations universes backend
      (request_compare fields (Ast.tSort Sort.type0) (Sort.super Sort.type0) X Y)
      (Some true) count -> count < cost ->
    compare (K.read_context fields) (K.read (length fields) X)
      (K.read (length fields) Y) ↦ Some true) ->
  contract_singleton declarations compare (K.read_context raw_context) Relevant
    (K.read (length raw_context) raw) ↦ None ->
  work raw residual cost -> raw = residual.
Proof.
  intros [fields' [X [Y [ci' [p' [receiver' [cd' [br' plan]]]]]]]] agrees stopped execution.
  rewrite contract_singleton_read in stopped.
  unfold raw_singleton_plan, with_singleton in plan.
  destruct raw as [n|v|ev es|s|subject kind ty|na dom cod|na dom body|na value ty body|
    function args|name instance|ind instance|ind index instance|ci p receiver branches|
    pr receiver|defs index|defs index|int|float|string|u values default ty|ind number|? ? ?];
    try discriminate plan.
  destruct branches as [|br [|br'' branches]]; try discriminate plan.
  destruct (template_inductive declarations ci.(ci_ind)) as [[md body]|] eqn:found;
    try discriminate plan.
  destruct body.(Ast.Env.ind_relevance) eqn:marked; try discriminate plan.
  destruct body.(Ast.Env.ind_kelim) eqn:permitted; try discriminate plan.
  destruct body.(Ast.Env.ind_ctors) as [|cd [|cd'' cds]] eqn:ctors; try discriminate plan.
  destruct (template_constructor_fields_are_proofs cd) eqn:proof_fields; try discriminate plan.
  destruct p.(Ast.pinvert) as [indices|] eqn:stored; try discriminate plan.
  destruct (template_motive_application ci md body p indices receiver) as [motive|] eqn:motive_eq;
    try discriminate plan.
  destruct (template_branch_application ci md body p cd 0 br.(Ast.bcontext))
    as [[fields target]|] eqn:branch_eq; try discriminate plan.
  assert (planned : raw_singleton_plan declarations (Ast.tCase ci p receiver [br]) =
    Some (fields, shared_lift0 (length fields) motive, target, ci, p, receiver, cd, br)).
  { unfold raw_singleton_plan, with_singleton.
    rewrite found, marked, permitted, ctors, proof_fields, stored, motive_eq, branch_eq.
    reflexivity. }
  apply TemplateDeltaFreeFusion.head_weighted in execution.
  cbn [TemplatePartial.whnf_step] in execution.
  unfold TemplatePartial.p_case_step in execution.
  rewrite found in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
  rewrite marked, ctors, permitted, stored, motive_eq, branch_eq in execution.
  unfold TemplatePartial.p_compare_types, TemplatePartial.compare in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
  depelim execution.
  cbn [eq_rect] in execution. cbn beta iota in execution.
  rewrite proof_fields in execution.
  destruct value as [[|]|]; cbn [andb] in execution.
  2-3: depelim execution; reflexivity.
  cbn [TemplateDeltaFreeWork.local_calls] in H.
  assert (guard : compare (K.read_context (fields ++ raw_context))
    (K.read (length (fields ++ raw_context)) (shared_lift0 (length fields) motive))
    (K.read (length (fields ++ raw_context)) target) ↦ Some true).
  { eapply agrees; [|exact H|lia].
    exists fields, ci, p, receiver, cd, br. split; [reflexivity|exact planned]. }
  unfold raw_singleton_step in stopped. rewrite planned in stopped.
  apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in stopped as [answer [checked stopped]].
  pose proof (Partial.unique_value _ (proj1 checked) (proj1 guard)) as agree_answer.
  rewrite (proj2 checked), (proj2 guard) in agree_answer. subst answer.
  cbn beta iota in stopped.
  assert (field_lengths : length fields = length cd.(Ast.Env.cstr_args) /\
    length fields = length br.(Ast.bcontext)).
  { unfold template_branch_application in branch_eq.
    destruct (template_fields_context ci.(ci_ind) p.(Ast.puinst) md cd
      p.(Ast.pparams) br.(Ast.bcontext)) as [prepared|] eqn:prepared_fields; [|discriminate].
    destruct (template_parameter_values md p.(Ast.puinst) p.(Ast.pparams)); [|discriminate].
    destruct (template_motive ci md body p); [|discriminate].
    injection branch_eq as <- _.
    unfold template_fields_context in prepared_fields.
    destruct (template_parameter_values md p.(Ast.puinst) p.(Ast.pparams)); [|discriminate].
    destruct (context_names_length _ _ _ prepared_fields) as [names declarations_length].
    split; [|exact names].
    rewrite declarations_length.
    assert (forall values depth ctx, length (template_subst_context values depth ctx) = length ctx)
      as subst_length by (intros values depth ctx; induction ctx; cbn; congruence).
    rewrite !subst_length. apply length_map. }
  destruct field_lengths as [ctor_len branch_len].
  rewrite singleton_reduct_read in stopped by assumption.
  unfold TemplatePartial.p_singleton_finish in execution.
  lazymatch type of execution with
  | local_work ?tree ?answer ?count =>
    change (local_work
      (TemplatePartial.action_bind
        (TemplatePartial.lift_option (template_context_values fields
          (List.rev (template_make_projections ci p receiver
            (map TemplateBasicAst.decl_name cd.(Ast.Env.cstr_args)) (length fields) fields))))
        (fun values =>
          if eqb_template_term (shared_subst0 values br.(Ast.bbody)) (Ast.tCase ci p receiver [br])
          then TemplatePartial.lift_option (Some (Ast.tCase ci p receiver [br]))
          else TemplatePartial.call_whnf raw_context (shared_subst0 values br.(Ast.bbody))))
      answer count) in execution
  end.
  destruct (template_context_values fields (List.rev (template_make_projections ci p receiver
      (map TemplateBasicAst.decl_name cd.(Ast.Env.cstr_args)) (length fields) fields)))
    as [values|] eqn:materialized;
    cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution;
    [|now depelim execution].
  cbn [option_map] in stopped.
  destruct (eqb_template_term (K.syntax (K.read (length raw_context) (Ast.tCase ci p receiver [br])))
    (K.syntax (K.read (length raw_context) (Ast.subst0 values br.(Ast.bbody)))))
    eqn:same in stopped;
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in stopped; [|discriminate].
  apply (ReflectEq.eqb_eq (H := template_term_reflect)) in same.
  apply (f_equal K.encode) in same.
  apply (f_equal (K.close (length raw_context))) in same.
  change (K.close (length raw_context) (K.read (length raw_context) (Ast.tCase ci p receiver [br])) =
    K.close (length raw_context) (K.read (length raw_context) (Ast.subst0 values br.(Ast.bbody)))) in same.
  rewrite !K.close_read in same.
  change (shared_subst0 values br.(Ast.bbody)) with (Ast.subst0 values br.(Ast.bbody)) in execution.
  rewrite <- same, (@ReflectEq.eqb_refl Ast.term template_term_reflect) in execution.
  now depelim execution.
Qed.

Lemma singleton_no_plan_stopping_agrees ci p receiver branches body md residual cost :
  template_inductive declarations ci.(ci_ind) = Some (md, body) ->
  body.(Ast.Env.ind_relevance) = Irrelevant ->
  raw_singleton_plan declarations (Ast.tCase ci p receiver branches) = None ->
  work (Ast.tCase ci p receiver branches) residual cost ->
  Ast.tCase ci p receiver branches = residual.
Proof.
  intros found marked absent execution.
  unfold raw_singleton_plan, with_singleton in absent.
  apply TemplateDeltaFreeFusion.head_weighted in execution.
  cbn [TemplatePartial.whnf_step] in execution.
  unfold TemplatePartial.p_case_step in execution.
  rewrite found in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
  rewrite marked in execution.
  destruct branches as [|br [|br' branches]];
    destruct body.(Ast.Env.ind_ctors) as [|cd [|cd' tail]] eqn:ctors;
    destruct body.(Ast.Env.ind_kelim) eqn:kelim;
    try solve [depelim execution; reflexivity].
  rewrite found, marked, ctors, kelim in absent.
  destruct p.(Ast.pinvert) as [indices|] eqn:stored;
    cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution;
    [|now depelim execution].
  destruct (template_motive_application ci md body p indices receiver) as [motive|] eqn:motive_eq;
    cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution;
    [|now depelim execution].
  destruct (template_branch_application ci md body p cd 0 br.(Ast.bcontext))
    as [[fields target]|] eqn:branch_eq;
    cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution;
    [|now depelim execution].
  destruct (template_constructor_fields_are_proofs cd) eqn:proof_fields; [discriminate absent|].
  unfold TemplatePartial.p_compare_types, TemplatePartial.compare in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
  depelim execution. cbn [eq_rect] in execution. cbn beta iota in execution.
  destruct value as [answer|]; [|now depelim execution].
  cbn [andb] in execution.
  now depelim execution.
Qed.

End Work.

Section TypedWork.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations).
Local Abbreviation completed := (template_completed_backend declarations (template_universes Σ)).

Lemma typed_head_has_work Γ t A s :
  typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
  Sort.is_sprop s = false ->
  exists residual cost, @TemplateDeltaFreeFusion.head_work
    declarations (template_universes Σ) completed (trans_local Γ) (trans t) residual cost.
Proof.
  intros typed sorted relevant.
  destruct (template_split_value_head_total wfΣ hInj hHeads hNorm hComparison
    (declarations := declarations) translated Γ t A s typed sorted relevant) as [head [[conversion normal] execution]].
  set (query := split_local (request_whnf (trans_local Γ) (trans t))) in *.
  change (graph (@template_split_body declarations (template_universes Σ) completed) query
    (Some (trans head))) in execution.
  apply TemplateDeltaFreeTotality.finite_graph_has_work in execution as [cost measured].
  exists (trans head), cost. exact measured.
Qed.

Local Lemma translated_local_bodies_scoped Γ (wfΓ : wf_local Σ Γ) :
  forall index declaration body, nth_error (trans_local Γ) index = Some declaration ->
  TemplateBasicAst.decl_body declaration = Some body ->
  Ast.closedn (length (trans_local Γ) - S index) body = true.
Proof.
  pose proof (scoped_bodies_from_context Γ (closed_wf_local wfΣ wfΓ)) as scoped.
  unfold trans_local. rewrite length_map.
  intros index declaration body selected defined_body. rewrite nth_error_map in selected.
  destruct (nth_error Γ index) as [decl|] eqn:found; [|discriminate].
  cbn [option_map] in selected. injection selected as <-.
  cbn [trans_decl TemplateBasicAst.map_decl TemplateBasicAst.decl_body] in defined_body.
  destruct (decl_body decl) as [raw_body|] eqn:present; [|discriminate].
  cbn [option_map] in defined_body. injection defined_body as <-.
  exact (scoped index decl raw_body found present).
Qed.

Theorem reduce_head_typed_defined unfolds Γ t A s :
  typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
  Sort.is_sprop s = false ->
  defined (reduce_head declarations (template_universes Σ) unfolds
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans t))).
Proof.
  intros typed sorted relevant.
  destruct (typed_head_has_work Γ t A s typed sorted relevant) as [residual [cost execution]].
  pose proof (translated_local_bodies_scoped Γ (typing_wf_local typed)) as raw_scoped.
  pose proof (TemplateDeltaFreeTotality.translated_quotient_bodies_opaque wfΣ
    (template_constants_of_translation wfΣ translated)) as opaque.
  replace (length Γ) with (length (trans_local Γ))
    by (unfold trans_local; apply length_map).
  eapply encoded_head_defined_from_work; [|exact execution].
  intros raw next answer measured advanced worked.
  destruct (head_step_decreases declarations (template_universes Σ) completed
    (trans_local Γ) unfolds raw_scoped opaque raw next advanced)
    as [raw' [-> decreases]].
  destruct (decreases answer measured worked) as [cost' [reduced smaller]].
  now exists raw', cost'.
Qed.

Theorem reduce_head_typed_replays unfolds Γ t A result residual cost :
  typing Σ Γ t A ->
  @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) completed
    (trans_local Γ) (trans t) residual cost ->
  reduce_head declarations (template_universes Σ) unfolds
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans t)) ↦ result ->
  exists remaining,
    @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) completed
      (trans_local Γ) (K.close (length Γ) result) residual remaining /\ remaining <= cost.
Proof.
  intros typed execution observed.
  apply reduce_head_execution in observed.
  rewrite <- (trans_local_length Γ) in observed.
  pose proof (translated_local_bodies_scoped Γ (typing_wf_local typed)) as scoped.
  pose proof (TemplateDeltaFreeTotality.translated_quotient_bodies_opaque wfΣ
    (template_constants_of_translation wfΣ translated)) as opaque.
  destruct (head_execution_replays declarations (template_universes Σ) completed
    (trans_local Γ) unfolds scoped opaque _ _ observed (trans t) residual cost eq_refl execution)
    as [raw [remaining [-> [replayed bounded]]]].
  rewrite <- (trans_local_length Γ), K.close_read.
  now exists remaining.
Qed.

(** The encoded residual retains the same annotated head witness. This
    observation leaves the completeness of the encoded stopping cases as
    a separate obligation. *)
Theorem reduce_head_typed_normal_witness unfolds Γ t A s result :
  typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
  Sort.is_sprop s = false ->
  reduce_head declarations (template_universes Σ) unfolds
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans t)) ↦ result ->
  ∥ {head : term & {cost : nat &
      (convSpec0 typing Σ Γ t head A *
       TypingCertificates.whnf Σ Γ head *
       @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) completed
         (trans_local Γ) (K.close (length Γ) result) (trans head) cost)%type}} ∥.
Proof.
  intros typed sorted relevant observed.
  destruct (template_split_value_head_total wfΣ hInj hHeads hNorm hComparison
    (declarations := declarations) translated Γ t A s typed sorted relevant)
    as [head [[converted normal] execution]].
  change (graph (@template_split_body declarations (template_universes Σ) completed)
    (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans head))) in execution.
  apply TemplateDeltaFreeTotality.finite_graph_has_work in execution as [cost measured].
  destruct (reduce_head_typed_replays unfolds Γ t A result (trans head) cost typed measured observed)
    as [remaining [replayed bounded]].
  constructor. exists head, remaining. exact (converted, normal, replayed).
Qed.

(** The counted reference guard is only a proof witness for the two sorted
    operands. Its request carries a dummy sort, so identify its result through
    the typed origin before using the verdict. *)
Theorem typed_counted_split_type_verdict Γ Δ left right s r answer count :
  typing Σ Γ left (tSort s) -> typing Σ Δ right (tSort r) ->
  ∥ PCUICSafeConversionElChains.ctx_moves (Σ := Σ) Γ Δ ∥ ->
  TemplateDeltaFreeWork.split_calls declarations (template_universes Σ) completed
    (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
      (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
      (trans left) (trans right)) answer count ->
  exists decision, answer = Some decision /\ (decision = true <-> ∥ Chain Σ Γ left right ∥).
Proof.
  intros lhs_typed rhs_typed contexts execution.
  pose proof (template_completed_environment_view wfΣ declarations translated) as view.
  pose (problem := {| types_left := template_type_self wfΣ Γ left s (sq lhs_typed);
    types_right := template_type_self wfΣ Δ right r (sq rhs_typed);
    types_left_sort := s; types_right_sort := r;
    types_left_kind := eq_refl; types_right_kind := eq_refl;
    types_left_shape := eq_refl; types_right_shape := eq_refl;
    types_contexts := contexts |}).
  pose (head_rule := TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress.template_partial_head_body
    wfΣ hInj hHeads hNorm hComparison translated
    (model := TemplateConversionSplitTypes.TemplateConversionTwoContextsLocalModel.template_split_local_model
      declarations (template_universes Σ))
    (TemplateConversionFoundations.TemplateConversionEnvironment.template_universes_quot_complete Σ declarations translated)).
  destruct (template_backend_types_total wfΣ hInj hHeads hNorm hComparison
    (backend := completed)
    (source_reader := template_completed_source_reader wfΣ declarations translated (template_universes Σ))
    view head_rule problem) as [decision [reference verdict]].
  unfold TemplateDeltaFreeWork.split_calls in execution.
  apply TemplateDeltaFreeTotality.execution_work_graph in execution.
  set (q := split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
    (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0) (trans left) (trans right)).
  pose proof (graph_functional (@template_split_body declarations (template_universes Σ) completed)
    q answer (Some decision) execution reference) as agreed.
  exists decision. exact (conj agreed verdict).
Qed.

(** The counted reference guard is only a proof witness for the two sorted
    operands. Its request carries a dummy sort, so identify its result through
    the typed origin before using the verdict. *)
Theorem typed_counted_guard_verdict Δ left right s r answer count :
  typing Σ Δ left (tSort s) -> typing Σ Δ right (tSort r) ->
  TemplateDeltaFreeWork.local_calls declarations (template_universes Σ) completed
    (request_compare (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
      (trans left) (trans right)) answer count ->
  exists decision, answer = Some decision /\ (decision = true <-> ∥ Chain Σ Δ left right ∥).
Proof.
  intros typedL typedR measured.
  exact (typed_counted_split_type_verdict Δ Δ left right s r answer count typedL typedR
    (sq (PCUICSafeConversionElChains.ctx_moves_refl (typing_wf_local typedL))) measured).
Qed.

Local Lemma singleton_work_guard_verdict Γ source T fields X Y ci p receiver cd br answer count :
  typing Σ Γ source T ->
  raw_singleton_plan declarations (trans source) = Some (fields, X, Y, ci, p, receiver, cd, br) ->
  TemplateDeltaFreeWork.local_calls declarations (template_universes Σ) completed
    (request_compare (fields ++ trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0) X Y)
    answer count ->
  ∥ {Δ : context & {left : term & {right : term & {s : sort &
    (fields ++ trans_local Γ = trans_local Δ) × (X = trans left) × (Y = trans right) ×
    typing Σ Δ left (tSort s) × typing Σ Δ right (tSort s) ×
    (answer = Some true <-> ∥ Chain Σ Δ left right ∥)}}}} ∥.
Proof.
  intros typed planned execution.
  pose proof (template_completed_environment_view wfΣ declarations translated) as view.
  destruct (raw_singleton_plan_typed wfΣ declarations Γ source T fields X Y ci p receiver cd br
    view typed planned) as [[Δ [left [right [s [ctx [-> [-> [lhs_typed rhs_typed]]]]]]]]].
  rewrite ctx in execution.
  destruct (typed_counted_guard_verdict Δ left right s s answer count lhs_typed rhs_typed execution)
    as [decision [agreed verdict]].
  constructor. exists Δ, left, right, s.
  split; [exact ctx|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact lhs_typed|]. split; [exact rhs_typed|].
  rewrite agreed. split.
  - intros equal. injection equal as equal. now apply (proj1 verdict).
  - intros chain. now rewrite (proj2 verdict chain).
Qed.

Theorem singleton_plan_typed_stopping_agrees compare Γ source T residual cost :
  typing Σ Γ source T ->
  (exists fields X Y ci p receiver cd br,
    raw_singleton_plan declarations (trans source) = Some (fields, X, Y, ci, p, receiver, cd, br)) ->
  (forall Δ X Y s,
    typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) -> ∥ Chain Σ Δ X Y ∥ ->
    compare (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)) ↦ Some true) ->
  contract_singleton declarations compare (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans source)) ↦ None ->
  @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) completed
    (trans_local Γ) (trans source) residual cost ->
  trans source = residual.
Proof.
  intros typed planned comparison observed worked.
  rewrite <- trans_local_length in observed.
  eapply singleton_plan_stopping_agrees; [exact planned| |exact observed|exact worked].
  intros raw X Y count [fields [ci [p [receiver [cd [br [-> plan]]]]]]] execution _.
  destruct (singleton_work_guard_verdict Γ source T fields X Y ci p receiver cd br (Some true)
    count typed plan execution) as [[Δ [left [right [s [ctx [-> [-> [lhs [rhs verdict]]]]]]]]]].
  rewrite ctx, trans_local_length.
  apply (comparison Δ left right s lhs rhs). now apply (proj1 verdict).
Qed.

Theorem singleton_case_typed_stopping_agrees compare Γ source T ci p receiver branches md body residual cost :
  typing Σ Γ source T ->
  trans source = Ast.tCase ci p receiver branches ->
  template_inductive declarations ci.(ci_ind) = Some (md, body) ->
  body.(Ast.Env.ind_relevance) = Irrelevant ->
  (forall Δ X Y s,
    typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) -> ∥ Chain Σ Δ X Y ∥ ->
    compare (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)) ↦ Some true) ->
  contract_singleton declarations compare (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans source)) ↦ None ->
  @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) completed
    (trans_local Γ) (trans source) residual cost ->
  trans source = residual.
Proof.
  intros typed erased found marked comparison stopped execution.
  destruct (raw_singleton_plan declarations (trans source)) as [plan|] eqn:planned.
  - destruct plan as [[[[[[[fields X] Y] ci'] p'] receiver'] cd] br].
    eapply singleton_plan_typed_stopping_agrees; [exact typed| |exact comparison|exact stopped|exact execution].
    now exists fields, X, Y, ci', p', receiver', cd, br.
  - rewrite erased in planned, execution |- *.
    eapply singleton_no_plan_stopping_agrees; eassumption.
Qed.

Theorem contract_singleton_typed_work_decreases compare Γ source T result residual cost :
  typing Σ Γ source T ->
  (forall Δ X Y s,
    typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
    compare (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)) ↦ Some true ->
    ∥ Chain Σ Δ X Y ∥) ->
  contract_singleton declarations compare (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans source)) ↦ Some result ->
  @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) completed
    (trans_local Γ) (trans source) residual cost ->
  exists remaining, @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ)
    completed (trans_local Γ) (K.close (length Γ) result) residual remaining /\ remaining < cost.
Proof.
  intros typed comparison observed worked.
  rewrite <- trans_local_length in observed |- *.
  eapply contract_singleton_work_decreases; [|exact observed|exact worked].
  intros raw X Y answer count [fields [ci [p [receiver [cd [br [-> planned]]]]]]] execution accepted.
  destruct (singleton_work_guard_verdict Γ source T fields X Y ci p receiver cd br answer
    count typed planned execution) as [[Δ [left [right [s [ctx [-> [-> [lhs [rhs verdict]]]]]]]]]].
  rewrite ctx, trans_local_length in accepted.
  now apply (proj2 verdict), (comparison Δ left right s lhs rhs).
Qed.

Theorem compare_head_residuals_typed_defined unfolds Γ lhs rhs A s :
  typing Σ Γ lhs A -> typing Σ Γ rhs A -> typing Σ Γ A (tSort s) ->
  defined (compare_head_residuals declarations (template_universes Σ) unfolds
    (K.read_context (trans_local Γ)) s
    (K.read (length Γ) (trans lhs)) (K.read (length Γ) (trans rhs))).
Proof.
  intros left right sorted. unfold compare_head_residuals.
  destruct (Sort.is_sprop s) eqn:proof_sort; [constructor|].
  destruct (eqb_template_term (K.syntax (K.read (length Γ) (trans lhs)))
    (K.syntax (K.read (length Γ) (trans rhs)))); [constructor|].
  cbn [p_bind].
  exists (reduce_head_typed_defined unfolds Γ lhs A s left sorted proof_sort).
  exists (reduce_head_typed_defined unfolds Γ rhs A s right sorted proof_sort).
  constructor.
Qed.


Theorem contract_singleton_in_head_typed_work_decreases compare Γ source result residual cost :
  typed_relevant (Σ := Σ) Γ source ->
  (forall Δ X Y s,
    typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
    compare (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)) ↦ Some true ->
    ∥ Chain Σ Δ X Y ∥) ->
  contract_singleton_in_head declarations (template_universes Σ) compare (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans source)) ↦ Some result ->
  @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) completed
    (trans_local Γ) (trans source) residual cost ->
  exists remaining, @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ)
    completed (trans_local Γ) (K.close (length Γ) result) residual remaining /\ remaining < cost.
Proof.
  intros typed comparison observed worked.
  pose proof (template_completed_environment_view wfΣ declarations translated) as view.
  pose (work := @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ)
    completed (trans_local Γ)).
    assert (guard_sound : forall Δ X Y s,
        typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
        compare (K.read_context (trans_local Δ))
          (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)) ↦ Some true ->
        ∥ convSpec0 typing Σ Δ X Y (tSort s) ∥).
    { intros Δ X Y r X_typed Y_typed accepted.
      destruct (comparison Δ X Y r X_typed Y_typed accepted) as [chain].
      constructor. eapply (chain_conversion_at_sort wfΣ hNorm hInj hComparison);
        eauto using PCUICNormalForms.normal_sort_eqb_refl. }
  assert (decreases : forall raw t target,
    typed_relevant (Σ := Σ) Γ t -> trans t = raw ->
    contract_singleton_in_head declarations (template_universes Σ) compare (K.read_context (trans_local Γ))
      Relevant (K.read (length Γ) raw) ↦ Some target ->
    forall residual cost, work raw residual cost ->
    exists remaining, work (K.close (length Γ) target) residual remaining /\ remaining < cost).
  { fix IH 1. intros raw t target subject_typed same stepped output count execution.
    destruct raw as [index|var|ev es|s|subject kind ty|na ty B|na ty body|na v ty body
      |fn args|kn u|ind u|ind k u|ci p c brs|pr receiver|defs index|defs index|w|f|string|u vals def ty|ind n|? ? ?].
    14: {
      cbn [contract_singleton_in_head K.read K.read_at K.map_free_shared syntax_equal
        K.map_free K.map_free_step K.syntax contract_singleton_receiver] in stepped.
      apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in stepped as [next [receiver_step returned]].
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
      destruct next as [next|]; [|discriminate].
      injection returned as <-.
      destruct (relevant_projection_receiver wfΣ hInj hNorm Γ t pr receiver subject_typed same)
        as [[child [shape child_typed]]].
      pose proof (proj1 (singleton_receiver_reaches wfΣ hInj hNorm declarations (template_universes Σ) compare Γ
        view guard_sound receiver child next shape child_typed receiver_step)) as encoded.
      assert (read_projection : K.encode (Ast.tProj pr (K.syntax next)) =
        K.read (length Γ) (Ast.tProj pr (K.close (length Γ) next))).
      { rewrite encoded at 1. reflexivity. }
      rewrite read_projection, K.close_read.
      exact (projection_work_decreases declarations (template_universes Σ) completed
        (trans_local Γ) pr receiver (K.close (length Γ) next) output count
        (IH receiver child next child_typed shape receiver_step) execution). }
    9: {
      destruct (is_fixpoint fn) eqn:is_fix.
      { destruct fn as [v|v|ev es|s|subject kind ty|na ty B|na ty body|na v ty body
          |fn args'|kn u|ind u|ind k u|ci p c brs|pr receiver|defs index|defs index|w|f|string|u vals def ty|ind n|? ? ?];
          try discriminate is_fix.
        assert (child_decreases : forall n child_raw, nth_error args n = Some child_raw ->
          forall child next, typed_relevant (Σ := Σ) Γ child -> trans child = child_raw ->
          contract_singleton_in_head declarations (template_universes Σ) compare (K.read_context (trans_local Γ))
            Relevant (K.read (length Γ) child_raw) ↦ Some next ->
          forall residual used, work child_raw residual used ->
          exists remaining, work (K.close (length Γ) next) residual remaining /\ remaining < used).
        { clear stepped execution same.
          induction args as [|a tail cover]; intros [|n] child_raw found; cbn in found;
            try discriminate.
          - injection found as <-. exact (IH a).
          - exact (cover n child_raw found). }
        rewrite singleton_fix_argument_read in stepped.
        destruct (fix_argument_index defs index) as [selected|] eqn:chosen;
          [destruct (nth_error args selected) as [argument|] eqn:found|];
          try solve [now apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in stepped].
        apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in stepped as [next [child_step returned]].
        apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
        destruct next as [next|]; [|discriminate].
        injection returned as <-.
        destruct (relevant_fix_argument wfΣ hInj hNorm Γ t defs index args selected argument
          subject_typed same chosen found) as [[child [shape child_typed]]].
        pose proof (proj1 (singleton_receiver_reaches wfΣ hInj hNorm declarations (template_universes Σ) compare Γ
          view guard_sound argument child next shape child_typed child_step)) as encoded.
        change (exists remaining, work (K.close (length Γ) (K.encode
          (Ast.tApp (Ast.tFix (read_block (length Γ) defs) index)
            (firstn selected (map (K.map_free (K.name_index (length Γ)) 0) args) ++
              K.syntax next :: skipn (S selected)
                (map (K.map_free (K.name_index (length Γ)) 0) args)))))
          output remaining /\ remaining < count).
        rewrite singleton_fix_rebuild_read by exact encoded. rewrite K.close_read.
        pose proof (template_spine_selected_split args selected argument found) as split_args.
        assert (prefix_arity : length (firstn selected args) = selected).
        { rewrite length_firstn. apply Nat.min_l. apply Nat.lt_le_incl.
          apply nth_error_Some. now rewrite found. }
        pose proof (fix_selection_demands declarations (template_universes Σ) defs index selected
          (firstn selected args) chosen prefix_arity) as demanded.
        rewrite split_args in execution.
        destruct (TemplateDeltaStrictFocusProgress.demanded_argument_replay declarations
          (template_universes Σ) completed (trans_local Γ) (Ast.tFix defs index)
          (firstn selected args) (skipn (S selected) args) argument
          (K.close (length Γ) next) output count demanded
          (child_decreases selected argument found child next child_typed shape child_step) execution) as [remaining [replayed smaller]].
        exists remaining. split; [|exact smaller].
        rewrite TemplateDeltaStrictFocusProgress.selected_mkApps in replayed by reflexivity.
        exact replayed. }
      destruct (is_constant_head fn) eqn:is_constant.
      { destruct fn as [v|v|ev es|s|subject kind ty|na ty B|na ty body|na v ty body
          |fn args'|kn u|ind u|ind k u|ci p c brs|pr receiver|defs index|defs index|w|f|string|u vals def ty|ind n|? ? ?];
          try discriminate is_constant.
        assert (child_decreases : forall n child_raw, nth_error args n = Some child_raw ->
          forall child next, typed_relevant (Σ := Σ) Γ child -> trans child = child_raw ->
          contract_singleton_in_head declarations (template_universes Σ) compare (K.read_context (trans_local Γ))
            Relevant (K.read (length Γ) child_raw) ↦ Some next ->
          forall residual used, work child_raw residual used ->
          exists remaining, work (K.close (length Γ) next) residual remaining /\ remaining < used).
        { clear stepped execution same.
          induction args as [|a tail cover]; intros [|n] child_raw found; cbn in found;
            try discriminate.
          - injection found as <-. exact (IH a).
          - exact (cover n child_raw found). }
        rewrite singleton_quot_argument_read in stepped.
        destruct (quotient_eliminator declarations (template_universes Σ) kn u) as [selected|] eqn:chosen;
          [destruct (nth_error args selected) as [argument|] eqn:found|];
          try solve [now apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in stepped].
        apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in stepped as [next [child_step returned]].
        apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
        destruct next as [next|]; [|discriminate].
        injection returned as <-.
        destruct (relevant_quot_argument wfΣ hInj hNorm declarations (template_universes Σ) Γ t kn u args selected argument
          view subject_typed same chosen found) as [[child [shape child_typed]]].
        pose proof (proj1 (singleton_receiver_reaches wfΣ hInj hNorm declarations (template_universes Σ) compare Γ
          view guard_sound argument child next shape child_typed child_step)) as encoded.
        change (exists remaining, work (K.close (length Γ) (K.encode
          (Ast.tApp (Ast.tConst kn u)
            (firstn selected (map (K.map_free (K.name_index (length Γ)) 0) args) ++
              K.syntax next :: skipn (S selected)
                (map (K.map_free (K.name_index (length Γ)) 0) args)))))
          output remaining /\ remaining < count).
        rewrite singleton_quot_rebuild_read by exact encoded. rewrite K.close_read.
        pose proof (template_spine_selected_split args selected argument found) as split_args.
        assert (prefix_arity : length (firstn selected args) = selected).
        { rewrite length_firstn. apply Nat.min_l. apply Nat.lt_le_incl.
          apply nth_error_Some. now rewrite found. }
        pose proof (quot_selection_demands declarations (template_universes Σ)
          (TemplateDeltaFreeTotality.translated_quotient_bodies_opaque wfΣ
            (template_constants_of_translation wfΣ translated)) kn u selected
          (firstn selected args) chosen prefix_arity) as demanded.
        rewrite split_args in execution.
        destruct (TemplateDeltaStrictFocusProgress.demanded_argument_replay declarations
          (template_universes Σ) completed (trans_local Γ) (Ast.tConst kn u)
          (firstn selected args) (skipn (S selected) args) argument
          (K.close (length Γ) next) output count demanded
          (child_decreases selected argument found child next child_typed shape child_step) execution) as [remaining [replayed smaller]].
        exists remaining. split; [|exact smaller].
        rewrite TemplateDeltaStrictFocusProgress.selected_mkApps in replayed by reflexivity.
        exact replayed. }
      rewrite singleton_function_application_read in stepped by assumption.
      destruct args as [|arg args].
      { now apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in stepped. }
      destruct (singleton_function fn) eqn:chosen.
      2:{ now apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in stepped. }
      apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in stepped as [next [head_step returned]].
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
      destruct next as [next|]; [|discriminate].
      injection returned as <-.
      assert (atomic : Ast.isApp fn = false) by now destruct fn.
      assert (spine : trans t = Ast.mkApps fn (arg :: args)).
      { now rewrite atom_mkApps by (assumption || discriminate). }
      destruct (spine_source wfΣ hInj hNorm Γ fn atomic t (arg :: args) subject_typed spine)
        as [rigid|[[child [child_typed shape]]]].
      { now destruct fn. }
      pose proof (proj1 (singleton_receiver_reaches wfΣ hInj hNorm declarations (template_universes Σ) compare Γ
        view guard_sound fn child next shape child_typed head_step)) as encoded.
      assert (read_spine : K.encode (Ast.mkApps (K.syntax next)
        (map (K.map_free (K.name_index (length Γ)) 0) (arg :: args))) =
        K.read (length Γ) (Ast.mkApps (K.close (length Γ) next) (arg :: args))).
      { rewrite encoded at 1.
        unfold K.read, K.read_at, K.map_free_shared, syntax_equal.
        cbn [K.syntax]. now rewrite map_free_mkApps. }
      change (exists remaining, work
        (K.close (length Γ) (K.encode (Ast.mkApps (K.syntax next)
          (map (K.map_free (K.name_index (length Γ)) 0) (arg :: args)))))
        output remaining /\ remaining < count).
      rewrite read_spine, K.close_read.
      exact (application_work_decreases declarations (template_universes Σ) completed
        (trans_local Γ) fn (K.close (length Γ) next) (arg :: args) output count
        (IH fn child next child_typed shape head_step) execution). }
    all: destruct subject_typed as (A & subject_sort & checked & sorted & marked).
    all: try solve [
      lazymatch type of same with trans ?t = ?raw =>
        change (contract_singleton declarations compare (K.read_context (trans_local Γ))
          Relevant (K.read (length Γ) raw) ↦ Some target) in stepped;
        rewrite <- same in stepped, execution;
        exact (contract_singleton_typed_work_decreases compare Γ t A target output count
          checked comparison stepped execution)
      end].
    cbn [contract_singleton_in_head K.read K.read_at K.map_free_shared syntax_equal
      K.map_free K.map_free_step K.syntax contract_singleton_receiver] in stepped.
    destruct (relevant_case declarations ci) eqn:relevant.
    2:{ change (contract_singleton declarations compare (K.read_context (trans_local Γ))
          Relevant (K.read (length Γ) (Ast.tCase ci p c brs)) ↦ Some target) in stepped.
        rewrite <- same in stepped, execution.
        exact (contract_singleton_typed_work_decreases compare Γ t A target output count
          checked comparison stepped execution). }
    apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in stepped as [next [receiver_step returned]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
    destruct next as [next|]; [|discriminate].
    injection returned as <-.
    destruct (relevant_case_receiver wfΣ hInj hNorm declarations Γ t A ci p c brs
      view checked same relevant) as [[receiver [shape receiver_typed]]].
    pose proof (proj1 (singleton_receiver_reaches wfΣ hInj hNorm declarations (template_universes Σ) compare Γ
      view guard_sound c receiver next shape receiver_typed receiver_step)) as encoded.
    assert (read_case :
      K.encode (Ast.tCase ci
        (Ast.map_predicate_k id (K.map_free (K.name_index (length Γ))) 0 p)
        (K.syntax next) (Ast.map_branches_k (K.map_free (K.name_index (length Γ))) 0 brs)) =
      K.read (length Γ) (Ast.tCase ci p (K.close (length Γ) next) brs)).
    { rewrite encoded at 1. reflexivity. }
    rewrite read_case, K.close_read.
    unfold relevant_case in relevant.
    destruct (template_inductive declarations ci.(ci_ind)) as [[md decl]|] eqn:found;
      [|discriminate].
    apply ReflectEq.eqb_eq in relevant.
    destruct (TemplateDeltaStrictFocusProgress.relevant_case_frame declarations (template_universes Σ)
      (trans_local Γ) ci p brs md decl found relevant) as [continue equation].
    exact (TemplateDeltaStrictFocusProgress.frame_replay declarations (template_universes Σ)
      completed (trans_local Γ) (fun subject => Ast.tCase ci p subject brs) continue
      c (K.close (length Γ) next) output count equation
      (IH c receiver next receiver_typed shape receiver_step) execution). }
  exact (decreases (trans source) source result typed eq_refl observed residual cost worked).
Qed.

(** Typed singleton leaves can occur beneath any supported receiver frame.
    Their guard certificates are used only in the proof of stopping agreement. *)
Definition stopped_singleton_leaf compare Γ raw : Prop :=
  exists source T ci p receiver branches md body,
    ∥ typing Σ Γ source T ∥ /\ trans source = raw /\ raw = Ast.tCase ci p receiver branches /\
    template_inductive declarations ci.(ci_ind) = Some (md, body) /\
    body.(Ast.Env.ind_relevance) = Irrelevant /\
    contract_singleton declarations compare (K.read_context (trans_local Γ))
      Relevant (K.read (length Γ) raw) ↦ None.

(** Only accept the guard that the retained trace actually reached at a
    singleton leaf. No comparison outside this trace is needed to prove stopping. *)
Definition stopped_guard_acceptance compare Γ : Prop :=
  forall source T raw X Y count,
    typing Σ Γ source T ->
    (exists fields ci p receiver cd br, raw = fields ++ trans_local Γ /\
      raw_singleton_plan declarations (trans source) = Some (fields, X, Y, ci, p, receiver, cd, br)) ->
    TemplateDeltaFreeWork.local_calls declarations (template_universes Σ) completed
      (request_compare raw (Ast.tSort Sort.type0) (Sort.super Sort.type0) X Y) (Some true) count ->
    compare (K.read_context raw) (K.read (length raw) X) (K.read (length raw) Y) ↦ Some true.

Lemma stopped_guard_acceptance_disabled compare Γ :
  no_singleton_guards declarations -> stopped_guard_acceptance compare Γ.
Proof.
  intros disabled source T raw X Y count typed
    (fields & ci & p & receiver & cd & br & _ & planned) observed.
  unfold raw_singleton_plan in planned.
  now rewrite with_singleton_disabled in planned.
Qed.

Lemma stopped_guard_acceptance_from_chains compare Γ :
  (forall Δ X Y s,
    typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) -> ∥ Chain Σ Δ X Y ∥ ->
    compare (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)) ↦ Some true) ->
  stopped_guard_acceptance compare Γ.
Proof.
  intros comparison source T raw X Y count typed
    (fields & ci & p & receiver & cd & br & -> & plan) execution.
  destruct (singleton_work_guard_verdict Γ source T fields X Y ci p receiver cd br (Some true)
    count typed plan execution) as [[Δ [left [right [s [ctx [-> [-> [lhs [rhs verdict]]]]]]]]]].
  rewrite ctx, trans_local_length.
  apply (comparison Δ left right s lhs rhs). now apply (proj1 verdict).
Qed.

Lemma stopped_guard_acceptance_from_counted_calls compare Γ :
  (forall Δ X Y s answer count,
    typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
    TemplateDeltaFreeWork.local_calls declarations (template_universes Σ) completed
      (request_compare (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
        (trans X) (trans Y)) answer count ->
    compare (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)) ↦ answer) ->
  stopped_guard_acceptance compare Γ.
Proof.
  intros observes source T raw X Y count typed
    (fields & ci & p & receiver & cd & br & -> & plan) counted.
  destruct (raw_singleton_plan_typed wfΣ declarations Γ source T fields X Y ci p receiver cd br
    (template_completed_environment_view wfΣ declarations translated) typed plan)
    as [(Δ & left & right & s & ctx & -> & -> & lhs & rhs)].
  rewrite ctx in counted |- *. rewrite trans_local_length.
  exact (observes Δ left right s (Some true) count lhs rhs counted).
Qed.

Local Definition stopped_guard_acceptance_below compare Γ limit : Prop :=
  forall source T raw X Y count,
    typing Σ Γ source T ->
    (exists fields ci p receiver cd br, raw = fields ++ trans_local Γ /\
      raw_singleton_plan declarations (trans source) = Some (fields, X, Y, ci, p, receiver, cd, br)) ->
    TemplateDeltaFreeWork.local_calls declarations (template_universes Σ) completed
      (request_compare raw (Ast.tSort Sort.type0) (Sort.super Sort.type0) X Y) (Some true) count ->
    count < limit ->
    compare (K.read_context raw) (K.read (length raw) X) (K.read (length raw) Y) ↦ Some true.

Local Lemma typed_receiver_frames_stopping_below compare Γ raw residual cost :
  wf_local Σ Γ ->
  receiver_frames declarations (template_universes Σ) (trans_local Γ)
    (stopped_singleton_leaf compare Γ) raw ->
  stopped_guard_acceptance_below compare Γ cost ->
  head_step declarations (template_universes Σ) (fun _ => true)
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) raw) = None ->
  @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) completed
    (trans_local Γ) raw residual cost ->
  raw = residual.
Proof.
  intros wfΓ frame comparison ordinary execution.
  rewrite <- trans_local_length in ordinary.
  eapply (receiver_frames_stopping_bounded declarations (template_universes Σ) completed
    (trans_local Γ) (fun _ => true)); [ | | |exact frame|exact ordinary|exact execution|apply Nat.le_refl].
  - exact (translated_local_bodies_scoped Γ wfΓ).
  - exact (TemplateDeltaFreeTotality.translated_quotient_bodies_opaque wfΣ
      (template_constants_of_translation wfΣ translated)).
  - intros leaf answer used
      (source & T & ci & p & receiver & branches & md & body & typed & erased & shape & found & marked & stopped)
      retained bound.
    destruct typed as [typed].
    rewrite <- erased in *.
    destruct (raw_singleton_plan declarations (trans source)) as [plan|] eqn:planned.
    + destruct plan as [[[[[[[fields X] Y] ci'] p'] receiver'] cd] br].
      rewrite <- trans_local_length in stopped.
      eapply singleton_plan_stopping_agrees; [| |exact stopped|exact retained].
      * now exists fields, X, Y, ci', p', receiver', cd, br.
      * intros guard_context X' Y' count described seen smaller.
        exact (comparison source T guard_context X' Y' count typed described seen ltac:(lia)).
    + rewrite shape in planned, retained |- *.
      eapply singleton_no_plan_stopping_agrees; eassumption.
Qed.

Local Lemma typed_receiver_frames_stopping_with_guards compare Γ raw residual cost :
  wf_local Σ Γ ->
  receiver_frames declarations (template_universes Σ) (trans_local Γ)
    (stopped_singleton_leaf compare Γ) raw ->
  stopped_guard_acceptance compare Γ ->
  head_step declarations (template_universes Σ) (fun _ => true)
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) raw) = None ->
  @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) completed
    (trans_local Γ) raw residual cost ->
  raw = residual.
Proof.
  intros formed frame accepts ordinary execution.
  eapply typed_receiver_frames_stopping_below;
    [exact formed|exact frame| |exact ordinary|exact execution].
  intros source T guard_context X Y count typed plan observed _.
  exact (accepts source T guard_context X Y count typed plan observed).
Qed.

Theorem typed_receiver_frames_stopping_agrees compare Γ raw residual cost :
  wf_local Σ Γ ->
  receiver_frames declarations (template_universes Σ) (trans_local Γ)
    (stopped_singleton_leaf compare Γ) raw ->
  (forall Δ X Y s,
    typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) -> ∥ Chain Σ Δ X Y ∥ ->
    compare (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)) ↦ Some true) ->
  head_step declarations (template_universes Σ) (fun _ => true)
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) raw) = None ->
  @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) completed
    (trans_local Γ) raw residual cost ->
  raw = residual.
Proof.
  intros wfΓ frame comparison ordinary execution.
  eapply typed_receiver_frames_stopping_with_guards; try eassumption.
  exact (stopped_guard_acceptance_from_chains compare Γ comparison).
Qed.

Definition typed_singleton_leaf Γ raw : Prop :=
  exists source T ci p receiver branches md body,
    ∥ typing Σ Γ source T ∥ /\ trans source = raw /\ raw = Ast.tCase ci p receiver branches /\
    template_inductive declarations ci.(ci_ind) = Some (md, body) /\
    body.(Ast.Env.ind_relevance) = Irrelevant.

Local Lemma singleton_bind_none (child : partial (option K.term)) (rebuild : K.term -> K.term) :
  p_bind child (fun next => p_ret (option_map rebuild next)) ↦ None ->
  child ↦ None.
Proof.
  intros stopped.
  apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in stopped as [next [observed returned]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
  destruct next; [discriminate|exact observed].
Qed.

Local Abbreviation singleton_compare Γ compare raw :=
  (contract_singleton_in_head declarations (template_universes Σ) compare
    (K.read_context (trans_local Γ%list)) Relevant (K.read (length Γ%list) raw)).

Local Lemma stopped_singleton_frames compare Γ raw :
  receiver_frames declarations (template_universes Σ) (trans_local Γ)
    (typed_singleton_leaf Γ) raw ->
  singleton_compare Γ compare raw ↦ None ->
  receiver_frames declarations (template_universes Σ) (trans_local Γ)
    (stopped_singleton_leaf compare Γ) raw.
Proof.
  intros frame.
  induction frame as [raw leaf|raw atomic relevant|head arg args frame IH ordinary
    |defs index arg args n selected chosen lookup frame IH canonical
    |name instance arg args n selected chosen lookup frame IH
    |defs index arg args insufficient|name instance cb arg args found opaque insufficient
    |pr receiver frame IH zero|ci predicate receiver branches frame IH relevant]; intros stopped.
  - destruct leaf as (source & T & ci & p & receiver & branches & md & body &
      typed & erased & shape & found & marked).
    apply receiver_leaf. exists source, T, ci, p, receiver, branches, md, body.
    assert (inactive : relevant_case declarations ci = false).
    { unfold relevant_case. now rewrite found, marked. }
    rewrite shape in stopped.
    cbn [contract_singleton_in_head K.read K.read_at K.map_free_shared syntax_equal
      K.map_free K.map_free_step K.syntax contract_singleton_receiver] in stopped.
    rewrite inactive in stopped.
    refine (conj typed (conj erased (conj shape (conj found (conj marked _))))).
    now rewrite shape.
  - now apply receiver_atom.
  - apply receiver_application; [apply IH|exact ordinary].
    assert (not_fix : is_fixpoint head = false)
      by (destruct head; cbn [is_fixpoint ordinary_application_head] in *; tauto).
    assert (not_const : is_constant_head head = false)
      by (destruct head; cbn [is_constant_head ordinary_application_head] in *; tauto).
    rewrite (singleton_function_application_read declarations (template_universes Σ)
      compare Γ head (arg :: args) not_fix not_const) in stopped.
    destruct (singleton_function head) eqn:capable.
    + eapply singleton_bind_none; exact stopped.
    + destruct head; cbn [singleton_function ordinary_application_head] in capable, ordinary;
        try discriminate capable; try contradiction ordinary; apply hasdef_ret.
  - eapply receiver_fix; [exact chosen|exact lookup|apply IH|exact canonical].
    rewrite singleton_fix_argument_read, chosen, lookup in stopped.
    eapply singleton_bind_none; exact stopped.
  - eapply receiver_quot; [exact chosen|exact lookup|apply IH].
    rewrite singleton_quot_argument_read, chosen, lookup in stopped.
    eapply singleton_bind_none; exact stopped.
  - now apply receiver_fix_without_argument.
  - eapply receiver_opaque_constant; eassumption.
  - apply receiver_projection; [apply IH|exact zero].
    cbn [contract_singleton_in_head K.read K.read_at K.map_free_shared syntax_equal
      K.map_free K.map_free_step K.syntax contract_singleton_receiver] in stopped.
    eapply singleton_bind_none; exact stopped.
  - apply receiver_case; [apply IH|exact relevant].
    cbn [contract_singleton_in_head K.read K.read_at K.map_free_shared syntax_equal
      K.map_free K.map_free_step K.syntax contract_singleton_receiver] in stopped.
    rewrite relevant in stopped.
    eapply singleton_bind_none; exact stopped.
Qed.

Local Lemma typed_receiver_head_stopping_with_guards compare Γ raw residual cost :
  wf_local Σ Γ ->
  receiver_frames declarations (template_universes Σ) (trans_local Γ)
    (typed_singleton_leaf Γ) raw ->
  stopped_guard_acceptance compare Γ ->
  head_step declarations (template_universes Σ) (fun _ => true)
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) raw) = None ->
  singleton_compare Γ compare raw ↦ None ->
  @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) completed
    (trans_local Γ) raw residual cost ->
  raw = residual.
Proof.
  intros wfΓ frame comparison ordinary singleton execution.
  eapply typed_receiver_frames_stopping_with_guards; [exact wfΓ| |exact comparison|exact ordinary|exact execution].
  exact (stopped_singleton_frames compare Γ raw frame singleton).
Qed.

Theorem typed_receiver_head_stopping_agrees compare Γ raw residual cost :
  wf_local Σ Γ ->
  receiver_frames declarations (template_universes Σ) (trans_local Γ)
    (typed_singleton_leaf Γ) raw ->
  (forall Δ X Y s,
    typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) -> ∥ Chain Σ Δ X Y ∥ ->
    compare (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)) ↦ Some true) ->
  head_step declarations (template_universes Σ) (fun _ => true)
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) raw) = None ->
  singleton_compare Γ compare raw ↦ None ->
  @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) completed
    (trans_local Γ) raw residual cost ->
  raw = residual.
Proof.
  intros wfΓ frame comparison ordinary singleton execution.
  eapply typed_receiver_frames_stopping_agrees; [exact wfΓ| |exact comparison|exact ordinary|exact execution].
  exact (stopped_singleton_frames compare Γ raw frame singleton).
Qed.

Local Lemma translated_constructor_head source ind index instance args :
  AstUtils.decompose_app (trans source) = (Ast.tConstruct ind index instance, args) ->
  constructor_head (trans source) = true.
Proof.
  intros shape. unfold constructor_head.
  destruct (trans source) as [i|x|key argv|s|t kind A|na A B|na A b|na v A b|f argv
    |kn u|ind' u|ind' ctor u|ci p c brs|pr c|mfix idx|mfix idx|i|f|string|u vals default A|ind' n|? ? ?]
    eqn:erased; try discriminate shape; try reflexivity.
  destruct argv; [exfalso; exact (OracleWhnfApp.trans_not_empty_app source _ erased)|].
  cbn [AstUtils.decompose_app] in shape. injection shape as head _.
  now rewrite head.
Qed.

Local Lemma plain_projection_constructor_zero Γ core T p receiver ind index instance args :
  unlifted core ->
  typing Σ Γ core T ->
  trans core = Ast.tProj p receiver ->
  AstUtils.decompose_app receiver = (Ast.tConstruct ind index instance, args) ->
  ind = p.(proj_ind) ->
  index = 0.
Proof.
  intros plain core_typed core_erased shape family. subst ind.
  destruct core as [i|x|key argv|s|s r A|na s r C D|na s r C D body|na s v C body D
    |na s r C D f a|kn u|ind u argv|ind k u argv|ci pred c brs
    |pr u params s c|defs idx|defs idx|prim|A r f|ind n|? ? ?]; try contradiction plain;
    try solve [cbn in core_erased; discriminate core_erased].
  all: try solve [cbn in core_erased; destruct (trans f); discriminate core_erased].
  all: try solve [cbn in core_erased; destruct (map trans argv); discriminate core_erased].
  all: try solve [match goal with primitive : prim_val |- _ =>
      destruct primitive as [? []]; cbn in core_erased; discriminate core_erased end].
  injection core_erased as projection_eq receiver_eq. subst pr receiver.
  destruct (annotated_projection_inversion core_typed)
    as [md [id [cd [pd [decl [instance_ok [receiver_typed rest]]]]]]].
  destruct (TemplateConversionSimulation.template_trans_constructor_inv
    wfΣ hInj hNorm receiver_typed shape) as [source_args [source_eq argument_erasure]].
  subst c. destruct (PCUICBranchInstantiation.inversion_tConstruct_decl receiver_typed)
    as [md0 [id0 [cd0 [constructor consistent]]]].
  assert (same : md0 = md /\ id0 = id).
  { pose proof (proj1 constructor) as left. pose proof (proj1 (proj1 decl)) as right.
    unshelve eapply declared_inductive_to_gen in left; try eassumption.
    unshelve eapply declared_inductive_to_gen in right; try eassumption.
    exact (PCUICGlobalEnv.declared_inductive_inj right left). }
  destruct same as [-> ->].
  destruct (PCUICWeakeningEnvTyp.on_declared_projection decl) as [[constructors onind] rest'].
  destruct constructor as [actual at_index]. rewrite constructors in at_index.
  destruct index as [|[|index]]; [reflexivity|discriminate|discriminate].
Qed.


Local Lemma typed_projection_constructor_zero Γ source T p receiver ind index instance args :
  typing Σ Γ source T ->
  trans source = Ast.tProj p receiver ->
  AstUtils.decompose_app receiver = (Ast.tConstruct ind index instance, args) ->
  ind = p.(proj_ind) ->
  index = 0.
Proof.
  intros typed erased shape family.
  destruct (UntypedSpineNormal.strip_lifts_typing typed) as [B core_typed].
  eapply plain_projection_constructor_zero;
    [exact (TemplateConversionPartialSoundness.strip_lifts_unlifted source)
    |exact core_typed|exact (eq_trans (trans_strip_lifts source) erased)|exact shape|exact family].
Qed.

Local Lemma plain_case_declared Γ source T ci p c brs :
  unlifted source -> typing Σ Γ source T ->
  trans source = Ast.tCase ci p c brs ->
  exists md body, template_inductive declarations ci.(ci_ind) = Some (md, body).
Proof.
  intros plain typed_core erased.
  destruct source as [index|var|ev es|s|s s' A|na sa sb C D|na sa sb C D body|na sb v C body D
    |na sa sb C D f a|kn u|ind u args|ind k u args|info pred receiver branches
    |pr u params sort receiver|defs index|defs index|prim|A s' f|ind n|? ? ?];
    try contradiction plain; try solve [cbn in erased; discriminate erased].
  all: try solve [cbn in erased; destruct (trans f); discriminate erased].
  all: try solve [cbn in erased; destruct (map trans args); discriminate erased].
  all: try solve [destruct prim as [? []]; discriminate erased].
  injection erased as info_eq pred_eq receiver_eq branches_eq. subst info.
  destruct (ComputationalSoundness.annotated_case_parts typed_core)
    as [ps [md [idecl [declared [returned [scrutinee [side checked_branches]]]]]]].
  pose proof (template_completed_environment_view wfΣ declarations translated) as view.
  destruct (template_view_eliminable _ _ view ci.(ci_ind) md idecl declared
    (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed_core declared))
    as [rawmd [rawid [[block metadata] lookup]]].
  now exists rawmd, rawid.
Qed.

Local Lemma typed_case_declared Γ source T ci p c brs :
  typing Σ Γ source T ->
  trans source = Ast.tCase ci p c brs ->
  exists md body, template_inductive declarations ci.(ci_ind) = Some (md, body).
Proof.
  intros typed erased.
  destruct (UntypedSpineNormal.strip_lifts_typing typed) as [A core_typed].
  eapply plain_case_declared;
    [exact (TemplateConversionPartialSoundness.strip_lifts_unlifted source)
    |exact core_typed|exact (eq_trans (trans_strip_lifts source) erased)].
Qed.

Local Abbreviation global_steps Γ raw :=
  (head_step declarations (template_universes Σ) (fun _ => true)
    (K.read_context (trans_local Γ)) Relevant (K.read (List.length (trans_local Γ)) raw)).

Local Lemma stopped_constant_opaque Γ name instance cb arg args :
  template_lookup declarations name = Some (Ast.Env.ConstantDecl cb) ->
  cb.(Ast.Env.cst_relevance) = Relevant ->
  global_steps Γ (Ast.tApp (Ast.tConst name instance) (arg :: args)) = None ->
  cb.(Ast.Env.cst_body) = None.
Proof.
  intros found marked stopped.
  pose proof (stopped_redex _ _ _ _ stopped) as redex.
  unfold contract_redex, contract_application, contract_root in redex.
  rewrite contract_head_read in redex.
  cbn [raw_head_contract option_map] in redex.
  assert (local : contract_local (K.read_context (trans_local Γ)) Relevant
    (K.read (length (trans_local Γ)) (Ast.tApp (Ast.tConst name instance) (arg :: args))) =
    None) by reflexivity.
  rewrite local in redex.
  assert (delta : contract_global declarations (fun _ => true)
    (length (K.read_context (trans_local Γ))) Relevant
    (K.read (length (trans_local Γ)) (Ast.tApp (Ast.tConst name instance) (arg :: args))) =
    None).
  { destruct (contract_global declarations (fun _ => true)
      (length (K.read_context (trans_local Γ))) Relevant
      (K.read (length (trans_local Γ)) (Ast.tApp (Ast.tConst name instance) (arg :: args))));
      [discriminate redex|reflexivity]. }
  clear redex. rename delta into redex.
  rewrite K.read_context_length, contract_global_read in redex.
  cbn [unfold_constant_head global_body] in redex. rewrite found, marked in redex.
  destruct cb.(Ast.Env.cst_body); [discriminate|reflexivity].
Qed.

Local Lemma typed_relevance_in_raw Γ source :
  typed_relevant (Σ := Σ) Γ source ->
  Untyped.template_relevance declarations (trans_local Γ) (trans source) = Some Relevant.
Proof.
  intros (A & s & assigned & sorted & marked).
  pose proof (term_relevance_typed wfΣ hInj hNorm declarations Γ source A s
     (template_completed_environment_view wfΣ declarations translated) assigned sorted) as rel.
  rewrite <- term_relevance_read, trans_local_length.
  replace (relevance_of_sort s) with Relevant in rel by
    (destruct s; cbn [relevance_of_sort relevance_of_family Sort.to_family Sort.is_sprop] in *; congruence).
  exact rel.
Qed.

Local Lemma typed_stopping_frame Γ :
  forall raw source, typed_relevant (Σ := Σ) Γ source -> trans source = raw ->
  global_steps Γ raw = None ->
  receiver_frames declarations (template_universes Σ) (trans_local Γ) (typed_singleton_leaf Γ) raw.
Proof.
  fix IH 1.
  intros raw source typed erased stopped.
  destruct raw as [i|x|key argv|s|t kind A|na A B|na A b|na v A b|fn args
    |kn u|ind u|ind idx u|ci p c brs|pr c|mfix idx|mfix idx|i|f|string|u vals default A|ind n|? ? ?].
  all: try solve [apply receiver_atom; [exact I|rewrite <- erased; now apply typed_relevance_in_raw]].
  2: {
    destruct typed as (T & r & assigned & sorted & relevant).
    destruct (typed_case_declared Γ source T ci p c brs assigned erased) as (md & body & lookup).
    destruct body.(Ast.Env.ind_relevance) eqn:mark.
    - assert (relevant_case declarations ci = true) as marked.
      { unfold relevant_case. now rewrite lookup, mark. }
      apply receiver_case; [|exact marked].
      destruct (relevant_case_receiver wfΣ hInj hNorm declarations Γ source T ci p c brs
        (template_completed_environment_view wfΣ declarations translated) assigned erased marked)
        as [[child [same child_typed]]].
      apply (IH c child child_typed same).
      now apply (stopped_case_frame declarations (template_universes Σ) (trans_local Γ) ci p c brs).
    - apply receiver_leaf. exists source, T, ci, p, c, brs, md, body.
      split; [now constructor|]. repeat split; assumption || reflexivity. }
  2: {
    destruct (relevant_projection_receiver wfΣ hInj hNorm Γ source pr c typed erased)
      as [[child [same child_typed]]].
    apply receiver_projection.
    - apply (IH c child child_typed same).
      now apply (stopped_projection_frame declarations (template_universes Σ) (trans_local Γ) pr c).
    - intros ind index inst args shape family. apply ReflectEq.eqb_eq in family.
      destruct typed as (T & r & assigned & _).
      eapply typed_projection_constructor_zero; eassumption. }
  destruct args as [|arg args].
  { exfalso. exact (OracleWhnfApp.trans_not_empty_app source fn erased). }
  assert (atomic := OracleWhnfApp.trans_app_atom source fn (arg :: args) erased).
  assert (spine : trans source = Ast.mkApps fn (arg :: args)).
  { rewrite erased. symmetry. apply OracleWhnfApp.atom_mkApps; [exact atomic|discriminate]. }
  destruct (OracleWhnfApp.spine_source wfΣ hInj hNorm Γ fn atomic source (arg :: args) typed spine)
    as [rigid|[[head [head_typed head_erased]]]].
  { pose proof (typed_relevance_in_raw Γ source typed) as relevant.
    rewrite erased in relevant.
    change (Untyped.template_relevance declarations (trans_local Γ) fn = Some Relevant) in relevant.
    destruct fn; try contradiction rigid; apply receiver_application; try exact I.
    all: (apply receiver_atom; [exact I|exact relevant]). }
  assert (selected_frame : forall n selected, nth_error (arg :: args) n = Some selected ->
    forall child, typed_relevant (Σ := Σ) Γ child -> trans child = selected ->
    global_steps Γ selected = None ->
    receiver_frames declarations (template_universes Σ) (trans_local Γ) (typed_singleton_leaf Γ) selected).
  { intros [|n] selected lookup child child_typed same stable.
    - cbn in lookup. injection lookup as <-. exact (IH arg child child_typed same stable).
    - cbn in lookup. clear erased spine stopped.
      induction args as [|a rest cover] in n, selected, lookup, child, child_typed, same, stable |- *;
        [destruct n; discriminate|].
      destruct n; cbn in lookup.
      + injection lookup as <-. exact (IH a child child_typed same stable).
      + exact (cover n selected lookup child child_typed same stable). }
  pose proof (IH fn head head_typed head_erased) as head_cover.
  destruct fn as [i|x|key argv|s|t kind A|na A B|na A b|na v A b|fn argv
    |kn inst|ind inst|ind index inst|ci p c brs|pr c|defs idx|defs idx|i|f|string|u vals default A|ind n|? ? ?];
    try discriminate atomic.
  all: lazymatch goal with
    | |- receiver_frames _ _ _ _ (Ast.tApp (Ast.tLambda _ _ _) _) => idtac
    | |- receiver_frames _ _ _ _ (Ast.tApp (Ast.tConst _ _) _) => idtac
    | |- receiver_frames _ _ _ _ (Ast.tApp (Ast.tFix _ _) _) => idtac
    | |- receiver_frames _ _ _ _ (Ast.tApp ?raw _) =>
      apply receiver_application; [|exact I];
      apply head_cover;
      exact (stopped_application_child declarations (template_universes Σ)
        (trans_local Γ) raw arg args I stopped)
    end.
  - exfalso. pose proof (stopped_redex _ _ _ _ stopped) as no_beta.
    unfold contract_redex, contract_application, contract_root in no_beta.
    rewrite contract_head_read in no_beta. cbn [raw_head_contract option_map] in no_beta.
    discriminate no_beta.
  - pose proof (typed_relevance_in_raw Γ head head_typed) as metadata.
    rewrite head_erased in metadata. cbn [Untyped.template_relevance] in metadata.
    destruct (template_lookup declarations kn) as [[cb|]|] eqn:found; try discriminate metadata.
    injection metadata as marked.
    pose proof (stopped_constant_opaque Γ kn inst cb arg args found marked stopped) as opaque.
    destruct (quotient_eliminator declarations (template_universes Σ) kn inst) as [n|] eqn:chosen.
    2: { eapply receiver_opaque_constant; [exact found|exact opaque|congruence]. }
    destruct (nth_error (arg :: args) n) as [selected|] eqn:lookup.
    2: { eapply receiver_opaque_constant; [exact found|exact opaque|congruence]. }
    destruct (relevant_quot_argument wfΣ hInj hNorm declarations (template_universes Σ) Γ
      source kn inst (arg :: args) n selected
      (template_completed_environment_view wfΣ declarations translated) typed erased chosen lookup)
      as [[child [same child_typed]]].
    eapply receiver_quot; [exact chosen|exact lookup|].
    apply (selected_frame n selected lookup child child_typed same).
    eapply stopped_quotient_child; eassumption.
  - destruct (fix_argument_index defs idx) as [n|] eqn:chosen.
    2: { apply receiver_fix_without_argument. congruence. }
    destruct (nth_error (arg :: args) n) as [selected|] eqn:lookup.
    2: { apply receiver_fix_without_argument. congruence. }
    destruct (relevant_fix_argument wfΣ hInj hNorm Γ source defs idx (arg :: args) n selected
      typed erased chosen lookup) as [[child [same child_typed]]].
    eapply receiver_fix; [exact chosen|exact lookup| |].
    + apply (selected_frame n selected lookup child child_typed same).
      eapply stopped_fix_child; eassumption.
    + rewrite <- same. apply translated_constructor_head.
Qed.

Theorem typed_head_stopping_with_guards compare Γ source residual cost :
  typed_relevant (Σ := Σ) Γ source ->
  stopped_guard_acceptance compare Γ ->
  head_step declarations (template_universes Σ) (fun _ => true)
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans source)) = None ->
  singleton_compare Γ compare (trans source) ↦ None ->
  @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) completed
    (trans_local Γ) (trans source) residual cost ->
  trans source = residual.
Proof.
  intros relevant comparison ordinary singleton execution.
  eapply typed_receiver_head_stopping_with_guards;
    [| |exact comparison|exact ordinary|exact singleton|exact execution].
  - destruct relevant as (? & ? & assigned & _).
    exact (typing_wf_local assigned).
  - apply (typed_stopping_frame Γ (trans source) source relevant eq_refl).
    now rewrite trans_local_length.
Qed.

Theorem typed_head_stopping_from_counted_calls compare Γ source residual cost :
  (forall Δ X Y s answer count, count < cost ->
    typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
    TemplateDeltaFreeWork.local_calls declarations (template_universes Σ) completed
      (request_compare (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
        (trans X) (trans Y)) answer count ->
    compare (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)) ↦ answer) ->
  typed_relevant (Σ := Σ) Γ source ->
  head_step declarations (template_universes Σ) (fun _ => true)
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans source)) = None ->
  singleton_compare Γ compare (trans source) ↦ None ->
  @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) completed
    (trans_local Γ) (trans source) residual cost ->
  trans source = residual.
Proof.
  intros observes relevant ordinary singleton execution.
  eapply typed_receiver_frames_stopping_below;
    [| | |exact ordinary|exact execution].
  - destruct relevant as (? & ? & assigned & _).
    exact (typing_wf_local assigned).
  - apply (stopped_singleton_frames compare Γ (trans source)); [|exact singleton].
    apply (typed_stopping_frame Γ (trans source) source relevant eq_refl).
    now rewrite trans_local_length.
  - intros leaf T raw X Y count typed
      (fields & ci & p & receiver & cd & br & -> & plan) counted smaller.
    destruct (raw_singleton_plan_typed wfΣ declarations Γ leaf T fields X Y ci p receiver cd br
      (template_completed_environment_view wfΣ declarations translated) typed plan)
      as [(Δ & left & right & s & ctx & -> & -> & lhs & rhs)].
    rewrite ctx in counted |- *. rewrite trans_local_length.
    exact (observes Δ left right s (Some true) count smaller lhs rhs counted).
Qed.

Theorem typed_head_stopping_agrees compare Γ source residual cost :
  typed_relevant (Σ := Σ) Γ source ->
  (forall Δ X Y s,
    typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) -> ∥ Chain Σ Δ X Y ∥ ->
    compare (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)) ↦ Some true) ->
  head_step declarations (template_universes Σ) (fun _ => true)
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans source)) = None ->
  singleton_compare Γ compare (trans source) ↦ None ->
  @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) completed
    (trans_local Γ) (trans source) residual cost ->
  trans source = residual.
Proof.
  intros relevant comparison ordinary singleton execution.
  eapply typed_head_stopping_with_guards; try eassumption.
  exact (stopped_guard_acceptance_from_chains compare Γ comparison).
Qed.

Section ObservedGuards.
Context (trace_backend : TemplateDeltaFreeWork.head_backend declarations (template_universes Σ)).
Local Abbreviation trace Γ := (@TemplateDeltaFreeFusion.head_work declarations (template_universes Σ)
  trace_backend (trans_local Γ)).
Section DefinedGuards.
Context (limit : nat) (compare : K.context -> K.term -> K.term -> partial (option bool)).
Hypothesis trace_guard_defined : forall raw X Y answer count, count < limit ->
  TemplateDeltaFreeWork.local_calls declarations (template_universes Σ) trace_backend
    (request_compare raw (Ast.tSort Sort.type0) (Sort.super Sort.type0) X Y) answer count ->
  defined (compare (K.read_context raw) (K.read (length raw) X) (K.read (length raw) Y)).

Local Lemma singleton_root_trace_defined Γ raw residual cost :
  trace Γ raw residual cost -> cost <= limit ->
  defined (contract_singleton declarations compare (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) raw)).
Proof.
  intros execution bounded. rewrite <- trans_local_length, contract_singleton_read.
  unfold raw_singleton_step.
  destruct (raw_singleton_plan declarations raw)
    as [[[[[[[[fields X] Y] ci'] p'] receiver'] cd'] br']|] eqn:plan; [|constructor].
  unfold raw_singleton_plan, with_singleton in plan.
  destruct raw as [n|v|ev es|s|subject kind ty|na dom cod|na dom body|na value ty body|
    function args|name instance|ind instance|ind index instance|ci p receiver branches|
    pr receiver|defs index|defs index|int|float|string|u values default ty|ind number|? ? ?];
    try discriminate plan.
  destruct branches as [|br [|br'' branches]]; try discriminate plan.
  destruct (template_inductive declarations ci.(ci_ind)) as [[md body]|] eqn:found;
    try discriminate plan.
  destruct body.(Ast.Env.ind_relevance) eqn:marked; try discriminate plan.
  destruct body.(Ast.Env.ind_kelim) eqn:permitted; try discriminate plan.
  destruct body.(Ast.Env.ind_ctors) as [|cd [|cd'' cds]] eqn:ctors; try discriminate plan.
  destruct (template_constructor_fields_are_proofs cd) eqn:proof_fields; try discriminate plan.
  destruct p.(Ast.pinvert) as [indices|] eqn:stored; try discriminate plan.
  destruct (template_motive_application ci md body p indices receiver) as [motive|] eqn:motive_eq;
    try discriminate plan.
  destruct (template_branch_application ci md body p cd 0 br.(Ast.bcontext))
    as [[branch_fields target]|] eqn:branch_eq; try discriminate plan.
  injection plan as <- <- <- <- <- <- <- <-.
  apply TemplateDeltaFreeFusion.head_weighted in execution.
  cbn [TemplatePartial.whnf_step] in execution.
  unfold TemplatePartial.p_case_step in execution.
  rewrite found in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
  rewrite marked, ctors, permitted, stored, motive_eq, branch_eq in execution.
  unfold TemplatePartial.p_compare_types, TemplatePartial.compare in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
  depelim execution.
  assert (smaller : called < limit) by lia.
  exists (trace_guard_defined _ _ _ _ _ smaller H). constructor.
Qed.

Local Lemma singleton_bind_defined (child : partial (option K.term)) (k : option K.term -> option K.term) :
  defined child -> defined (p_bind child (fun next => p_ret (k next))).
Proof. intro ready. exists ready. constructor. Qed.

Local Lemma singleton_trace_frames_defined Γ raw :
  receiver_frames declarations (template_universes Σ) (trans_local Γ)
    (typed_singleton_leaf Γ) raw ->
  forall residual cost, trace Γ raw residual cost -> cost <= limit ->
  defined (singleton_compare Γ compare raw).
Proof.
  intros frame.
  induction frame as [raw leaf|raw atomic relevant|head arg args frame IH ordinary
    |defs index arg args n selected chosen lookup frame IH canonical
    |name instance arg args n selected chosen lookup frame IH
    |defs index arg args insufficient|name instance cb arg args found opaque insufficient
    |pr receiver frame IH zero|ci predicate receiver branches frame IH relevant]; intros residual cost worked bounded.
  - destruct leaf as (source & T & ci & p & receiver & branches & md & body &
      typed & erased & shape & found & marked).
    pose proof (root := singleton_root_trace_defined Γ raw residual cost worked bounded).
    assert (inactive : relevant_case declarations ci = false).
    { unfold relevant_case. now rewrite found, marked. }
    rewrite shape in *.
    cbn [contract_singleton_in_head K.read K.read_at K.map_free_shared syntax_equal
      K.map_free K.map_free_step K.syntax contract_singleton_receiver].
    now rewrite inactive.
  - destruct raw; cbn [contract_singleton_in_head K.read K.read_at K.map_free_shared syntax_equal
      K.map_free K.map_free_step K.syntax contract_singleton_receiver] in *; try contradiction atomic;
      constructor.
  - assert (not_fix : is_fixpoint head = false)
      by (destruct head; cbn [is_fixpoint ordinary_application_head] in *; tauto).
    assert (not_const : is_constant_head head = false)
      by (destruct head; cbn [is_constant_head ordinary_application_head] in *; tauto).
    rewrite (singleton_function_application_read declarations (template_universes Σ)
      compare Γ head (arg :: args) not_fix not_const).
    destruct (singleton_function head) eqn:capable; [apply singleton_bind_defined|constructor].
    destruct (TemplateDeltaStrictFocusProgress.application_frame declarations (template_universes Σ)
      (trans_local Γ) (arg :: args)) as [continue equation].
    destruct (TemplateDeltaStrictFocusProgress.frame_child_work declarations (template_universes Σ)
      trace_backend (trans_local Γ) (fun head => Ast.tApp head (arg :: args))
      continue head residual cost (equation head) worked) as [answer [called [child smaller]]].
    exact (IH answer called child ltac:(lia)).
  - rewrite singleton_fix_argument_read, chosen, lookup. apply singleton_bind_defined.
    pose proof (template_spine_selected_split (arg :: args) n selected lookup) as split_args.
    assert (prefix_arity : length (firstn n (arg :: args)) = n).
    { rewrite length_firstn. apply Nat.min_l. apply Nat.lt_le_incl.
      apply nth_error_Some. now rewrite lookup. }
    pose proof (fix_selection_demands declarations (template_universes Σ) defs index n
      (firstn n (arg :: args)) chosen prefix_arity) as demanded.
    rewrite split_args in worked at 1.
    destruct (TemplateDeltaStrictFocusProgress.demanded_argument_child_work declarations
      (template_universes Σ) trace_backend (trans_local Γ) (Ast.tFix defs index)
      (firstn n (arg :: args)) (skipn (S n) (arg :: args)) selected residual cost demanded worked)
      as [answer [called [child smaller]]].
    exact (IH answer called child ltac:(lia)).
  - rewrite singleton_quot_argument_read, chosen, lookup. apply singleton_bind_defined.
    pose proof (template_spine_selected_split (arg :: args) n selected lookup) as split_args.
    assert (prefix_arity : length (firstn n (arg :: args)) = n).
    { rewrite length_firstn. apply Nat.min_l. apply Nat.lt_le_incl.
      apply nth_error_Some. now rewrite lookup. }
    pose proof (quot_selection_demands declarations (template_universes Σ)
      (TemplateDeltaFreeTotality.translated_quotient_bodies_opaque wfΣ
        (template_constants_of_translation wfΣ translated)) name instance n
      (firstn n (arg :: args)) chosen prefix_arity) as demanded.
    rewrite split_args in worked at 1.
    destruct (TemplateDeltaStrictFocusProgress.demanded_argument_child_work declarations
      (template_universes Σ) trace_backend (trans_local Γ) (Ast.tConst name instance)
      (firstn n (arg :: args)) (skipn (S n) (arg :: args)) selected residual cost demanded worked)
      as [answer [called [child smaller]]].
    exact (IH answer called child ltac:(lia)).
  - rewrite singleton_fix_argument_read.
    destruct (fix_argument_index defs index) as [n|] eqn:chosen; [rewrite (insufficient n eq_refl)|];
      constructor.
  - rewrite singleton_quot_argument_read.
    destruct (quotient_eliminator declarations (template_universes Σ) name instance) as [n|] eqn:chosen;
      [rewrite (insufficient n eq_refl)|]; constructor.
  - cbn [contract_singleton_in_head K.read K.read_at K.map_free_shared syntax_equal
      K.map_free K.map_free_step K.syntax contract_singleton_receiver].
    apply singleton_bind_defined.
    destruct (TemplateDeltaStrictFocusProgress.projection_frame declarations (template_universes Σ)
      (trans_local Γ) pr) as [continue equation].
    destruct (TemplateDeltaStrictFocusProgress.frame_child_work declarations (template_universes Σ)
      trace_backend (trans_local Γ) (Ast.tProj pr) continue receiver residual cost (equation receiver) worked)
      as [answer [called [child smaller]]].
    exact (IH answer called child ltac:(lia)).
  - cbn [contract_singleton_in_head K.read K.read_at K.map_free_shared syntax_equal
      K.map_free K.map_free_step K.syntax contract_singleton_receiver].
    rewrite relevant. apply singleton_bind_defined.
    unfold relevant_case in relevant.
    destruct (template_inductive declarations ci.(ci_ind)) as [[md body]|] eqn:found;
      [|discriminate].
    apply ReflectEq.eqb_eq in relevant.
    destruct (TemplateDeltaStrictFocusProgress.relevant_case_frame declarations (template_universes Σ)
      (trans_local Γ) ci predicate branches md body found relevant) as [continue equation].
    destruct (TemplateDeltaStrictFocusProgress.frame_child_work declarations (template_universes Σ)
      trace_backend (trans_local Γ) (fun t => Ast.tCase ci predicate t branches)
      continue receiver residual cost (equation receiver) worked) as [answer [called [child smaller]]].
    exact (IH answer called child ltac:(lia)).
Qed.

Local Lemma singleton_trace_defined_with Γ source residual cost :
  typed_relevant (Σ := Σ) Γ source ->
  head_step declarations (template_universes Σ) (fun _ => true)
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans source)) = None ->
  trace Γ (trans source) residual cost -> cost <= limit ->
  defined (singleton_compare Γ compare (trans source)).
Proof.
  intros relevant stable worked bounded.
  refine (singleton_trace_frames_defined Γ (trans source) _ residual cost worked bounded).
  apply (typed_stopping_frame Γ (trans source) source relevant eq_refl).
  now rewrite trans_local_length.
Qed.

End DefinedGuards.

Theorem prepared_singleton_trace_call_bounded Γ source residual cost request :
  typed_relevant (Σ := Σ) Γ source ->
  head_step declarations (template_universes Σ) (fun _ => true)
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans source)) = None ->
  prepare_singleton_request declarations (template_universes Σ)
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans source)) = Some request ->
  trace Γ (trans source) residual cost ->
  exists raw X Y answer count,
    request.(singleton_locals) = K.read_context raw /\
    request.(singleton_left) = K.read (length raw) X /\
    request.(singleton_right) = K.read (length raw) Y /\
    count < cost /\
    TemplateDeltaFreeWork.local_calls declarations (template_universes Σ) trace_backend
      (request_compare raw (Ast.tSort Sort.type0) (Sort.super Sort.type0) X Y) answer count.
Proof.
  intros typed stable planned worked.
  pose (readiness := fun locals lhs rhs =>
    exists raw X Y answer count,
      locals = K.read_context raw /\ lhs = K.read (length raw) X /\ rhs = K.read (length raw) Y /\
      count < cost /\
      TemplateDeltaFreeWork.local_calls declarations (template_universes Σ) trace_backend
        (request_compare raw (Ast.tSort Sort.type0) (Sort.super Sort.type0) X Y) answer count).
  pose (witness := fun locals lhs rhs =>
    @guarded (option bool) (mkprop (readiness locals lhs rhs)) (fun _ => Some false)).
  assert (supports : forall raw X Y answer count, count < cost ->
    TemplateDeltaFreeWork.local_calls declarations (template_universes Σ) trace_backend
      (request_compare raw (Ast.tSort Sort.type0) (Sort.super Sort.type0) X Y) answer count ->
    defined (witness (K.read_context raw) (K.read (length raw) X) (K.read (length raw) Y))).
  { intros raw X Y answer count smaller counted. exists raw, X, Y, answer, count. now repeat split. }
  pose proof (ready := singleton_trace_defined_with cost witness supports Γ source residual cost
    typed stable worked (Nat.le_refl _)).
  pose proof (conj ready (fun evidence => unique_value _ evidence ready)) as observed.
  apply prepare_singleton_request_observes in observed.
  rewrite planned in observed. cbn [execute_singleton_request] in observed.
  apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in observed as [? [[origin _] _]].
  exact origin.
Qed.

Theorem prepared_singleton_trace_call Γ source residual cost request :
  typed_relevant (Σ := Σ) Γ source ->
  head_step declarations (template_universes Σ) (fun _ => true)
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans source)) = None ->
  prepare_singleton_request declarations (template_universes Σ)
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans source)) = Some request ->
  trace Γ (trans source) residual cost ->
  exists raw X Y answer count,
    request.(singleton_locals) = K.read_context raw /\
    request.(singleton_left) = K.read (length raw) X /\
    request.(singleton_right) = K.read (length raw) Y /\
    TemplateDeltaFreeWork.local_calls declarations (template_universes Σ) trace_backend
      (request_compare raw (Ast.tSort Sort.type0) (Sort.super Sort.type0) X Y) answer count.
Proof.
  intros typed stable planned worked.
  destruct (prepared_singleton_trace_call_bounded Γ source residual cost request typed stable planned worked)
    as (raw & X & Y & answer & count & locals & lhs & rhs & _ & called).
  exists raw, X, Y, answer, count. now repeat split.
Qed.

Context (compare : K.context -> K.term -> K.term -> partial (option bool)).
Hypothesis trace_guard_observes : forall raw X Y answer count,
  TemplateDeltaFreeWork.local_calls declarations (template_universes Σ) trace_backend
    (request_compare raw (Ast.tSort Sort.type0) (Sort.super Sort.type0) X Y) answer count ->
  compare (K.read_context raw) (K.read (length raw) X) (K.read (length raw) Y) ↦ answer.

Theorem singleton_trace_defined Γ source residual cost :
  typed_relevant (Σ := Σ) Γ source ->
  head_step declarations (template_universes Σ) (fun _ => true)
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans source)) = None ->
  trace Γ (trans source) residual cost ->
  defined (singleton_compare Γ compare (trans source)).
Proof.
  intros typed stable worked.
  refine (singleton_trace_defined_with cost compare _ Γ source residual cost
    typed stable worked (Nat.le_refl _)).
  intros raw X Y answer count _ called.
  exact (proj1 (trace_guard_observes raw X Y answer count called)).
Qed.

Lemma reduce_head_trace_defined unfolds Γ t A residual cost :
  typing Σ Γ t A ->
  trace Γ (trans t) residual cost ->
  defined (reduce_head declarations (template_universes Σ) unfolds
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans t))).
Proof.
  intros typed execution. rewrite <- trans_local_length.
  pose proof (translated_local_bodies_scoped Γ (typing_wf_local typed)) as scoped.
  pose proof (TemplateDeltaFreeTotality.translated_quotient_bodies_opaque wfΣ
    (template_constants_of_translation wfΣ translated)) as opaque.
  eapply encoded_head_defined_from_work; [|exact execution].
  intros raw next answer measured advanced worked.
  destruct (head_step_decreases declarations (template_universes Σ) trace_backend
    (trans_local Γ) unfolds scoped opaque raw next advanced)
    as [raw' [-> decreases]].
  destruct (decreases answer measured worked) as [cost' [reduced smaller]].
  now exists raw', cost'.
Qed.

Theorem reduce_head_trace_replays unfolds Γ t A result residual cost :
  typing Σ Γ t A ->
  @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) trace_backend
    (trans_local Γ) (trans t) residual cost ->
  reduce_head declarations (template_universes Σ) unfolds
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans t)) ↦ result ->
  exists remaining,
    @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) trace_backend
      (trans_local Γ) (K.close (length Γ) result) residual remaining /\ remaining <= cost.
Proof.
  intros typed execution observed.
  apply reduce_head_execution in observed.
  rewrite <- (trans_local_length Γ) in observed.
  pose proof (translated_local_bodies_scoped Γ (typing_wf_local typed)) as scoped.
  pose proof (TemplateDeltaFreeTotality.translated_quotient_bodies_opaque wfΣ
    (template_constants_of_translation wfΣ translated)) as opaque.
  destruct (head_execution_replays declarations (template_universes Σ) trace_backend
    (trans_local Γ) unfolds scoped opaque _ _ observed (trans t) residual cost eq_refl execution)
    as [raw [remaining [-> [replayed bounded]]]].
  rewrite <- (trans_local_length Γ), K.close_read.
  now exists remaining.
Qed.


Hypothesis trace_guard_sound : (forall Δ X Y s,
    typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
    compare (K.read_context (trans_local Δ))
      (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)) ↦ Some true ->
    ∥ Chain Σ Δ X Y ∥).



Local Lemma contract_singleton_trace_step Γ t result residual cost :
  contract_singleton declarations compare (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans t)) ↦ Some result ->
  trace Γ (trans t) residual cost ->
  exists remaining, trace Γ (K.close (length Γ) result) residual remaining /\ remaining < cost.
Proof.
  intros observed worked. rewrite <- trans_local_length in observed |- *.
  eapply contract_singleton_work_decreases; [|exact observed|exact worked].
  intros raw X Y answer count _ retained accepted.
  pose proof (seen := trace_guard_observes _ _ _ _ _ retained).
  pose proof (Partial.unique_value _ (proj1 seen) (proj1 accepted)) as same.
  now rewrite (proj2 seen), (proj2 accepted) in same.
Qed.

Theorem contract_singleton_in_head_trace_decreases Γ source result residual cost :
  typed_relevant (Σ := Σ) Γ source ->
  contract_singleton_in_head declarations (template_universes Σ) compare (K.read_context (trans_local Γ))
    Relevant (K.read (length Γ) (trans source)) ↦ Some result ->
  @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) trace_backend
    (trans_local Γ) (trans source) residual cost ->
  exists remaining, @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ)
    trace_backend (trans_local Γ) (K.close (length Γ) result) residual remaining /\ remaining < cost.
Proof.
  intros typed observed worked.
  pose proof (comparison := trace_guard_sound).
  pose proof (template_completed_environment_view wfΣ declarations translated) as view.
  pose (work := @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ)
    trace_backend (trans_local Γ)).
    assert (guard_sound : forall Δ X Y s,
        typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
        compare (K.read_context (trans_local Δ))
          (K.read (length Δ) (trans X)) (K.read (length Δ) (trans Y)) ↦ Some true ->
        ∥ convSpec0 typing Σ Δ X Y (tSort s) ∥).
    { intros Δ X Y r X_typed Y_typed accepted.
      destruct (comparison Δ X Y r X_typed Y_typed accepted) as [chain].
      constructor. eapply (chain_conversion_at_sort wfΣ hNorm hInj hComparison);
        eauto using PCUICNormalForms.normal_sort_eqb_refl. }
  assert (decreases : forall raw t target,
    typed_relevant (Σ := Σ) Γ t -> trans t = raw ->
    contract_singleton_in_head declarations (template_universes Σ) compare (K.read_context (trans_local Γ))
      Relevant (K.read (length Γ) raw) ↦ Some target ->
    forall residual cost, work raw residual cost ->
    exists remaining, work (K.close (length Γ) target) residual remaining /\ remaining < cost).
  { fix IH 1. intros raw t target subject_typed same stepped output count execution.
    destruct raw as [index|var|ev es|s|subject kind ty|na ty B|na ty body|na v ty body
      |fn args|kn u|ind u|ind k u|ci p c brs|pr receiver|defs index|defs index|w|f|string|u vals def ty|ind n|? ? ?].
    14: {
      cbn [contract_singleton_in_head K.read K.read_at K.map_free_shared syntax_equal
        K.map_free K.map_free_step K.syntax contract_singleton_receiver] in stepped.
      apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in stepped as [next [receiver_step returned]].
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
      destruct next as [next|]; [|discriminate].
      injection returned as <-.
      destruct (relevant_projection_receiver wfΣ hInj hNorm Γ t pr receiver subject_typed same)
        as [[child [shape child_typed]]].
      pose proof (proj1 (singleton_receiver_reaches wfΣ hInj hNorm declarations (template_universes Σ) compare Γ
        view guard_sound receiver child next shape child_typed receiver_step)) as encoded.
      assert (read_projection : K.encode (Ast.tProj pr (K.syntax next)) =
        K.read (length Γ) (Ast.tProj pr (K.close (length Γ) next))).
      { rewrite encoded at 1. reflexivity. }
      rewrite read_projection, K.close_read.
      exact (projection_work_decreases declarations (template_universes Σ) trace_backend
        (trans_local Γ) pr receiver (K.close (length Γ) next) output count
        (IH receiver child next child_typed shape receiver_step) execution). }
    9: {
      destruct (is_fixpoint fn) eqn:is_fix.
      { destruct fn as [v|v|ev es|s|subject kind ty|na ty B|na ty body|na v ty body
          |fn args'|kn u|ind u|ind k u|ci p c brs|pr receiver|defs index|defs index|w|f|string|u vals def ty|ind n|? ? ?];
          try discriminate is_fix.
        assert (child_decreases : forall n child_raw, nth_error args n = Some child_raw ->
          forall child next, typed_relevant (Σ := Σ) Γ child -> trans child = child_raw ->
          contract_singleton_in_head declarations (template_universes Σ) compare (K.read_context (trans_local Γ))
            Relevant (K.read (length Γ) child_raw) ↦ Some next ->
          forall residual used, work child_raw residual used ->
          exists remaining, work (K.close (length Γ) next) residual remaining /\ remaining < used).
        { clear stepped execution same.
          induction args as [|a tail cover]; intros [|n] child_raw found; cbn in found;
            try discriminate.
          - injection found as <-. exact (IH a).
          - exact (cover n child_raw found). }
        rewrite singleton_fix_argument_read in stepped.
        destruct (fix_argument_index defs index) as [selected|] eqn:chosen;
          [destruct (nth_error args selected) as [argument|] eqn:found|];
          try solve [now apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in stepped].
        apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in stepped as [next [child_step returned]].
        apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
        destruct next as [next|]; [|discriminate].
        injection returned as <-.
        destruct (relevant_fix_argument wfΣ hInj hNorm Γ t defs index args selected argument
          subject_typed same chosen found) as [[child [shape child_typed]]].
        pose proof (proj1 (singleton_receiver_reaches wfΣ hInj hNorm declarations (template_universes Σ) compare Γ
          view guard_sound argument child next shape child_typed child_step)) as encoded.
        change (exists remaining, work (K.close (length Γ) (K.encode
          (Ast.tApp (Ast.tFix (read_block (length Γ) defs) index)
            (firstn selected (map (K.map_free (K.name_index (length Γ)) 0) args) ++
              K.syntax next :: skipn (S selected)
                (map (K.map_free (K.name_index (length Γ)) 0) args)))))
          output remaining /\ remaining < count).
        rewrite singleton_fix_rebuild_read by exact encoded. rewrite K.close_read.
        pose proof (template_spine_selected_split args selected argument found) as split_args.
        assert (prefix_arity : length (firstn selected args) = selected).
        { rewrite length_firstn. apply Nat.min_l. apply Nat.lt_le_incl.
          apply nth_error_Some. now rewrite found. }
        pose proof (fix_selection_demands declarations (template_universes Σ) defs index selected
          (firstn selected args) chosen prefix_arity) as demanded.
        rewrite split_args in execution.
        destruct (TemplateDeltaStrictFocusProgress.demanded_argument_replay declarations
          (template_universes Σ) trace_backend (trans_local Γ) (Ast.tFix defs index)
          (firstn selected args) (skipn (S selected) args) argument
          (K.close (length Γ) next) output count demanded
          (child_decreases selected argument found child next child_typed shape child_step) execution) as [remaining [replayed smaller]].
        exists remaining. split; [|exact smaller].
        rewrite TemplateDeltaStrictFocusProgress.selected_mkApps in replayed by reflexivity.
        exact replayed. }
      destruct (is_constant_head fn) eqn:is_constant.
      { destruct fn as [v|v|ev es|s|subject kind ty|na ty B|na ty body|na v ty body
          |fn args'|kn u|ind u|ind k u|ci p c brs|pr receiver|defs index|defs index|w|f|string|u vals def ty|ind n|? ? ?];
          try discriminate is_constant.
        assert (child_decreases : forall n child_raw, nth_error args n = Some child_raw ->
          forall child next, typed_relevant (Σ := Σ) Γ child -> trans child = child_raw ->
          contract_singleton_in_head declarations (template_universes Σ) compare (K.read_context (trans_local Γ))
            Relevant (K.read (length Γ) child_raw) ↦ Some next ->
          forall residual used, work child_raw residual used ->
          exists remaining, work (K.close (length Γ) next) residual remaining /\ remaining < used).
        { clear stepped execution same.
          induction args as [|a tail cover]; intros [|n] child_raw found; cbn in found;
            try discriminate.
          - injection found as <-. exact (IH a).
          - exact (cover n child_raw found). }
        rewrite singleton_quot_argument_read in stepped.
        destruct (quotient_eliminator declarations (template_universes Σ) kn u) as [selected|] eqn:chosen;
          [destruct (nth_error args selected) as [argument|] eqn:found|];
          try solve [now apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in stepped].
        apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in stepped as [next [child_step returned]].
        apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
        destruct next as [next|]; [|discriminate].
        injection returned as <-.
        destruct (relevant_quot_argument wfΣ hInj hNorm declarations (template_universes Σ) Γ t kn u args selected argument
          view subject_typed same chosen found) as [[child [shape child_typed]]].
        pose proof (proj1 (singleton_receiver_reaches wfΣ hInj hNorm declarations (template_universes Σ) compare Γ
          view guard_sound argument child next shape child_typed child_step)) as encoded.
        change (exists remaining, work (K.close (length Γ) (K.encode
          (Ast.tApp (Ast.tConst kn u)
            (firstn selected (map (K.map_free (K.name_index (length Γ)) 0) args) ++
              K.syntax next :: skipn (S selected)
                (map (K.map_free (K.name_index (length Γ)) 0) args)))))
          output remaining /\ remaining < count).
        rewrite singleton_quot_rebuild_read by exact encoded. rewrite K.close_read.
        pose proof (template_spine_selected_split args selected argument found) as split_args.
        assert (prefix_arity : length (firstn selected args) = selected).
        { rewrite length_firstn. apply Nat.min_l. apply Nat.lt_le_incl.
          apply nth_error_Some. now rewrite found. }
        pose proof (quot_selection_demands declarations (template_universes Σ)
          (TemplateDeltaFreeTotality.translated_quotient_bodies_opaque wfΣ
            (template_constants_of_translation wfΣ translated)) kn u selected
          (firstn selected args) chosen prefix_arity) as demanded.
        rewrite split_args in execution.
        destruct (TemplateDeltaStrictFocusProgress.demanded_argument_replay declarations
          (template_universes Σ) trace_backend (trans_local Γ) (Ast.tConst kn u)
          (firstn selected args) (skipn (S selected) args) argument
          (K.close (length Γ) next) output count demanded
          (child_decreases selected argument found child next child_typed shape child_step) execution) as [remaining [replayed smaller]].
        exists remaining. split; [|exact smaller].
        rewrite TemplateDeltaStrictFocusProgress.selected_mkApps in replayed by reflexivity.
        exact replayed. }
      rewrite singleton_function_application_read in stepped by assumption.
      destruct args as [|arg args].
      { now apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in stepped. }
      destruct (singleton_function fn) eqn:chosen.
      2:{ now apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in stepped. }
      apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in stepped as [next [head_step returned]].
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
      destruct next as [next|]; [|discriminate].
      injection returned as <-.
      assert (atomic : Ast.isApp fn = false) by now destruct fn.
      assert (spine : trans t = Ast.mkApps fn (arg :: args)).
      { now rewrite atom_mkApps by (assumption || discriminate). }
      destruct (spine_source wfΣ hInj hNorm Γ fn atomic t (arg :: args) subject_typed spine)
        as [rigid|[[child [child_typed shape]]]].
      { now destruct fn. }
      pose proof (proj1 (singleton_receiver_reaches wfΣ hInj hNorm declarations (template_universes Σ) compare Γ
        view guard_sound fn child next shape child_typed head_step)) as encoded.
      assert (read_spine : K.encode (Ast.mkApps (K.syntax next)
        (map (K.map_free (K.name_index (length Γ)) 0) (arg :: args))) =
        K.read (length Γ) (Ast.mkApps (K.close (length Γ) next) (arg :: args))).
      { rewrite encoded at 1.
        unfold K.read, K.read_at, K.map_free_shared, syntax_equal.
        cbn [K.syntax]. now rewrite map_free_mkApps. }
      change (exists remaining, work
        (K.close (length Γ) (K.encode (Ast.mkApps (K.syntax next)
          (map (K.map_free (K.name_index (length Γ)) 0) (arg :: args)))))
        output remaining /\ remaining < count).
      rewrite read_spine, K.close_read.
      exact (application_work_decreases declarations (template_universes Σ) trace_backend
        (trans_local Γ) fn (K.close (length Γ) next) (arg :: args) output count
        (IH fn child next child_typed shape head_step) execution). }
    all: destruct subject_typed as (A & subject_sort & checked & sorted & marked).
    all: try solve [
      lazymatch type of same with trans ?t = ?raw =>
        change (contract_singleton declarations compare (K.read_context (trans_local Γ))
          Relevant (K.read (length Γ) raw) ↦ Some target) in stepped;
        rewrite <- same in stepped, execution;
        exact (contract_singleton_trace_step Γ t target output count stepped execution)
      end].
    cbn [contract_singleton_in_head K.read K.read_at K.map_free_shared syntax_equal
      K.map_free K.map_free_step K.syntax contract_singleton_receiver] in stepped.
    destruct (relevant_case declarations ci) eqn:relevant.
    2:{ change (contract_singleton declarations compare (K.read_context (trans_local Γ))
          Relevant (K.read (length Γ) (Ast.tCase ci p c brs)) ↦ Some target) in stepped.
        rewrite <- same in stepped, execution.
        exact (contract_singleton_trace_step Γ t target output count stepped execution). }
    apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in stepped as [next [receiver_step returned]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
    destruct next as [next|]; [|discriminate].
    injection returned as <-.
    destruct (relevant_case_receiver wfΣ hInj hNorm declarations Γ t A ci p c brs
      view checked same relevant) as [[receiver [shape receiver_typed]]].
    pose proof (proj1 (singleton_receiver_reaches wfΣ hInj hNorm declarations (template_universes Σ) compare Γ
      view guard_sound c receiver next shape receiver_typed receiver_step)) as encoded.
    assert (read_case :
      K.encode (Ast.tCase ci
        (Ast.map_predicate_k id (K.map_free (K.name_index (length Γ))) 0 p)
        (K.syntax next) (Ast.map_branches_k (K.map_free (K.name_index (length Γ))) 0 brs)) =
      K.read (length Γ) (Ast.tCase ci p (K.close (length Γ) next) brs)).
    { rewrite encoded at 1. reflexivity. }
    rewrite read_case, K.close_read.
    unfold relevant_case in relevant.
    destruct (template_inductive declarations ci.(ci_ind)) as [[md decl]|] eqn:found;
      [|discriminate].
    apply ReflectEq.eqb_eq in relevant.
    destruct (TemplateDeltaStrictFocusProgress.relevant_case_frame declarations (template_universes Σ)
      (trans_local Γ) ci p brs md decl found relevant) as [continue equation].
    exact (TemplateDeltaStrictFocusProgress.frame_replay declarations (template_universes Σ)
      trace_backend (trans_local Γ) (fun subject => Ast.tCase ci p subject brs) continue
      c (K.close (length Γ) next) output count equation
      (IH c receiver next receiver_typed shape receiver_step) execution). }
  exact (decreases (trans source) source result typed eq_refl observed residual cost worked).
Qed.


Local Lemma typed_receiver_frames_trace_stopping Γ raw residual cost :
  wf_local Σ Γ ->
  receiver_frames declarations (template_universes Σ) (trans_local Γ)
    (stopped_singleton_leaf compare Γ) raw ->
  head_step declarations (template_universes Σ) (fun _ => true)
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) raw) = None ->
  @TemplateDeltaFreeFusion.head_work declarations (template_universes Σ) trace_backend
    (trans_local Γ) raw residual cost ->
  raw = residual.
Proof.
  intros wfΓ frame ordinary execution.
  rewrite <- trans_local_length in ordinary.
  eapply (receiver_frames_stopping_agrees declarations (template_universes Σ) trace_backend
    (trans_local Γ) (fun _ => true)); [ | | |exact frame|exact ordinary|exact execution].
  - exact (translated_local_bodies_scoped Γ wfΓ).
  - exact (TemplateDeltaFreeTotality.translated_quotient_bodies_opaque wfΣ
      (template_constants_of_translation wfΣ translated)).
  - intros leaf answer used
      (source & T & ci & p & receiver & branches & md & body & typed & erased & shape & found & marked & stopped)
      retained.
    destruct typed as [typed].
    rewrite <- erased in *.
    destruct (raw_singleton_plan declarations (trans source)) as [plan|] eqn:planned.
    + destruct plan as [[[[[[[fields X] Y] ci'] p'] receiver'] cd] br].
      rewrite <- trans_local_length in stopped.
      eapply singleton_plan_stopping_agrees; [| |exact stopped|exact retained].
      * now exists fields, X, Y, ci', p', receiver', cd, br.
      * intros guard_context X' Y' count described seen _.
        exact (trace_guard_observes _ _ _ _ _ seen).
    + rewrite shape in planned, retained |- *.
      eapply singleton_no_plan_stopping_agrees; eassumption.
Qed.



Theorem typed_head_trace_stopping Γ source residual cost :
  typed_relevant (Σ := Σ) Γ source ->
  head_step declarations (template_universes Σ) (fun _ => true)
    (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans source)) = None ->
  singleton_compare Γ compare (trans source) ↦ None ->
  trace Γ (trans source) residual cost ->
  trans source = residual.
Proof.
  intros relevant stable stopped worked.
  eapply typed_receiver_frames_trace_stopping; [| |exact stable|exact worked].
  - destruct relevant as (? & ? & checked & _). exact (typing_wf_local checked).
  - apply (stopped_singleton_frames compare Γ (trans source)); [|exact stopped].
    apply (typed_stopping_frame Γ (trans source) source relevant eq_refl).
    now rewrite trans_local_length.
Qed.
End ObservedGuards.
End TypedWork.
(** Types and binder names are unused by ordinary head exposure. *)
Local Definition head_declaration (d : TemplateBasicAst.context_decl K.term) :=
  ((TemplateBasicAst.decl_name d).(binder_relevance), TemplateBasicAst.decl_body d).

Definition head_context (locals : K.context) := map head_declaration locals.

Local Lemma head_context_length source target :
  head_context source = head_context target -> length source = length target.
Proof.
  intro same. apply (f_equal (@length _)) in same.
  now unfold head_context in same; rewrite !length_map in same.
Qed.

Local Lemma head_context_lookup source target name :
  head_context source = head_context target ->
  option_map head_declaration (K.lookup source name) =
  option_map head_declaration (K.lookup target name).
Proof.
  intro same. pose proof (lengths := head_context_length source target same).
  unfold K.lookup. rewrite lengths.
  destruct (andb (0 <? name) (name <=? length target)); [|reflexivity].
  rewrite <- !nth_error_map. exact (f_equal (fun ctx => nth_error ctx (length target - name)) same).
Qed.

Local Lemma contract_local_head_context source target r subject :
  head_context source = head_context target ->
  contract_local source r subject = contract_local target r subject.
Proof.
  intro same.
  unfold contract_local. destruct r; [|reflexivity].
  destruct (K.syntax subject); try reflexivity.
  pose proof (lookup := head_context_lookup source target n same).
  destruct (K.lookup source n) as [[a b A]|], (K.lookup target n) as [[c d B]|];
    cbn [option_map head_declaration TemplateBasicAst.decl_name TemplateBasicAst.decl_body] in *;
    try discriminate lookup; try reflexivity.
  injection lookup as relevance body.
  now rewrite relevance, body.
Qed.

Local Lemma contract_root_head_context declarations unfolds source target r subject :
  head_context source = head_context target ->
  contract_root declarations unfolds source r subject =
  contract_root declarations unfolds target r subject.
Proof.
  intro same. unfold contract_root.
  now rewrite (contract_local_head_context source target r subject same),
    (head_context_length source target same).
Qed.

Local Lemma contract_redex_head_context declarations universes unfolds source target r subject :
  head_context source = head_context target ->
  contract_redex declarations universes unfolds source r subject =
  contract_redex declarations universes unfolds target r subject.
Proof.
  intro same. unfold contract_redex, contract_application, contract_spine.
  rewrite (contract_root_head_context declarations unfolds source target r subject same),
    (head_context_length source target same).
  destruct r; [|reflexivity].
  destruct (K.syntax subject) as [| | | | | | | |head args| | | | | | | | | | | | |];
    try reflexivity.
  unfold step_spine.
  destruct args; [reflexivity|].
  now rewrite (contract_root_head_context declarations unfolds source target
    Relevant (K.encode head) same).
Qed.

Lemma head_step_head_context declarations universes unfolds source target r subject :
  head_context source = head_context target ->
  head_step declarations universes unfolds source r subject =
  head_step declarations universes unfolds target r subject.
Proof.
  intro same. unfold head_step. destruct r; [|reflexivity].
  generalize (K.syntax subject). fix IH 1. intro raw.
  destruct raw as [| | | | | | | |head args| | | |ci p receiver branches|pr receiver| | | | | | | |];
    cbn [step_receivers];
    rewrite (contract_redex_head_context declarations universes unfolds source target Relevant _ same);
    try reflexivity.
  - pose proof (IH head) as head_agrees. destruct head;
      try solve [
        destruct (contract_redex declarations universes unfolds target Relevant (K.encode (Ast.tApp _ args)));
          [reflexivity|];
        unfold step_spine; destruct args; cbn [Ast.isApp]; try rewrite head_agrees; reflexivity].
    all: destruct (contract_redex declarations universes unfolds target Relevant (K.encode (Ast.tApp _ args)));
      [reflexivity|].
    all: unfold step_fix_argument, step_quot_argument, step_selected_argument.
    all: lazymatch goal with
    | |- context [match ?selected with Some _ => _ | None => _ end] =>
      destruct selected as [index|]; [|reflexivity]
    end.
    all: apply f_equal; revert index; induction args as [|arg args tail]; intros [|index];
      cbn [step_argument]; try reflexivity; now rewrite ?IH, ?tail.
  - destruct (contract_redex declarations universes unfolds target Relevant
      (K.encode (Ast.tCase ci p receiver branches))); [reflexivity|].
    destruct (relevant_case declarations ci); [now rewrite IH|reflexivity].
  - destruct (contract_redex declarations universes unfolds target Relevant
      (K.encode (Ast.tProj pr receiver))); [reflexivity|].
    now rewrite IH.
Qed.

Lemma reduce_head_head_context declarations universes unfolds source target r subject residual :
  head_context source = head_context target ->
  reduce_head declarations universes unfolds source r subject ↦ residual ->
  reduce_head declarations universes unfolds target r subject ↦ residual.
Proof.
  intros same observed.
  apply reduce_head_execution in observed. apply reduce_head_execution.
  induction observed as [subject stopped|subject next residual advanced observed IH].
  - constructor. now rewrite <- (head_step_head_context declarations universes unfolds source target r subject same).
  - eapply head_advance; [|exact IH].
    now rewrite <- (head_step_head_context declarations universes unfolds source target r subject same).
Qed.

(** Preparing a singleton request reads the context length and extends the
    supplied context with a telescope computed from the subject. *)
Inductive singleton_request_in_contexts (source target : K.context) :
    option singleton_request -> option singleton_request -> Prop :=
| singleton_request_absent : singleton_request_in_contexts source target None None
| singleton_request_present fields lhs rhs finish :
    singleton_request_in_contexts source target
      (Some {| singleton_locals := fields ++ source;
               singleton_left := lhs; singleton_right := rhs; singleton_finish := finish |})
      (Some {| singleton_locals := fields ++ target;
               singleton_left := lhs; singleton_right := rhs; singleton_finish := finish |}).

Local Lemma singleton_request_rebuild_contexts source target rebuild first second :
  singleton_request_in_contexts source target first second ->
  singleton_request_in_contexts source target
    (option_map (rebuild_singleton_request rebuild) first)
    (option_map (rebuild_singleton_request rebuild) second).
Proof. destruct 1; constructor. Qed.

Local Lemma extend_telescope_prefix size fields locals :
  extend_telescope size fields locals = extend_telescope size fields [] ++ locals.
Proof. induction fields; cbn [extend_telescope app]; [reflexivity|now rewrite IHfields at 1]. Qed.

Local Lemma singleton_root_request_contexts declarations source target subject :
  length source = length target ->
  singleton_request_in_contexts source target
    (singleton_root_request declarations source subject)
    (singleton_root_request declarations target subject).
Proof.
  intro lengths.
  unfold singleton_root_request, with_singleton.
  destruct (K.syntax subject) as [| | | | | | | | | | | |ci p receiver branches| | | | | | | | |];
    try constructor.
  destruct branches as [|br [|br' branches]]; try constructor.
  destruct (template_inductive declarations ci.(ci_ind)) as [[md body]|]; try constructor.
  destruct (Ast.Env.ind_relevance body), (Ast.Env.ind_kelim body),
    (Ast.Env.ind_ctors body) as [|cd [|cd' constructors]]; try constructor.
  destruct (template_constructor_fields_are_proofs cd); [|constructor].
  rewrite lengths.
  destruct (singleton_guard (length target) ci md body p receiver cd br)
    as [[[fields lhs] rhs]|]; [|constructor].
  cbn [option_map]. rewrite (extend_telescope_prefix (length target) fields source), (extend_telescope_prefix (length target) fields target). constructor.
Qed.

Local Lemma selected_request_contexts source target planS planT args index :
  (forall arg, In arg args -> singleton_request_in_contexts source target (planS arg) (planT arg)) ->
  singleton_request_in_contexts source target
    (selected_request planS args index) (selected_request planT args index).
Proof.
  revert index. induction args as [|arg args IH]; intros [|index] plans; cbn [selected_request].
  - constructor.
  - constructor.
  - apply plans. now left.
  - apply IH. intros child member. apply plans. now right.
Qed.

Local Lemma singleton_argument_request_contexts source target planS planT head args selected :
  (forall arg, In arg args -> singleton_request_in_contexts source target (planS arg) (planT arg)) ->
  singleton_request_in_contexts source target
    (singleton_argument_request planS head args selected) (singleton_argument_request planT head args selected).
Proof.
  intro plans. destruct selected as [index|]; [|constructor].
  apply singleton_request_rebuild_contexts, selected_request_contexts. exact plans.
Qed.

Lemma prepare_singleton_request_contexts declarations universes source target r subject :
  length source = length target ->
  singleton_request_in_contexts source target
    (prepare_singleton_request declarations universes source r subject)
    (prepare_singleton_request declarations universes target r subject).
Proof.
  intro lengths. unfold prepare_singleton_request. destruct r; [|constructor].
  generalize (K.syntax subject).
  intro raw. induction raw as
    [n|i|n xs xs_IH|s|x IHx k A IHA|na A IHA B IHB|na A IHA b IHb
     |na v IHv A IHA b IHb|f IHf args IHargs|kn u|ind u|ind n u
     |ci p IHp c IHc bs IHbs|pr c IHc|defs n IHdefs|defs n IHdefs
     |i|f|string|u xs IHxs d IHd A IHA|ind n|names payload x IHx]
    using term_forall_list_rect;
    cbn [singleton_receiver_request];
    try solve [apply singleton_root_request_contexts; exact lengths].
  - assert (arg_plans : forall arg, In arg args ->
        singleton_request_in_contexts source target
          (singleton_receiver_request declarations universes source arg)
          (singleton_receiver_request declarations universes target arg)).
    { induction IHargs; intros member found; [contradiction|].
      destruct found as [<-|found]; auto. }
    destruct args as [|arg args]; destruct f;
      cbn [singleton_receiver_request];
      try solve [apply singleton_root_request_contexts; exact lengths];
      try solve [apply singleton_argument_request_contexts; exact arg_plans];
      try constructor;
      try solve [
        destruct (singleton_function _);
        [apply singleton_request_rebuild_contexts; exact IHf|constructor]].
  - destruct (relevant_case declarations ci).
    + now apply singleton_request_rebuild_contexts.
    + now apply singleton_root_request_contexts.
  - now apply singleton_request_rebuild_contexts.
Qed.

Lemma contract_singleton_in_head_rebase declarations universes compare source target rel subject result :
  length source = length target ->
  (forall fields X Y answer,
    (exists plan,
      prepare_singleton_request declarations universes source rel subject = Some plan /\
      plan.(singleton_locals) = fields ++ source /\
      plan.(singleton_left) = X /\ plan.(singleton_right) = Y) ->
    compare (fields ++ source) X Y ↦ answer ->
    compare (fields ++ target) X Y ↦ answer) ->
  contract_singleton_in_head declarations universes compare source rel subject ↦ result ->
  contract_singleton_in_head declarations universes compare target rel subject ↦ result.
Proof.
  intros lengths guards observed.
  apply prepare_singleton_request_observes in observed.
  apply prepare_singleton_request_observes.
  pose proof (plans := prepare_singleton_request_contexts declarations universes source target rel subject lengths).
  destruct plans as [|fields lhs rhs finish]; [exact observed|].
  cbn [execute_singleton_request] in observed |- *.
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ observed)
    as [answer [guard_observed returned]].
  eapply hasdef_bind; [|exact returned].
  apply guards; [|exact guard_observed].
  eexists. repeat split; reflexivity.
Qed.

(** * Instantiating a spine of read arguments at once

    Arguments read from kernel terms are stable values, so the
    instantiations of a spine compose into one parallel instantiation
    ([TemplateLNSpineSubstitution.subst_cons]). *)
Lemma read_stable size a b :
  TemplateLNSpineSubstitution.TemplateLNSpineSubstitution.stable_under
    (K.syntax (K.read size (trans a))) (K.syntax (K.read size (trans b))).
Proof.
  intro k. unfold K.read, K.read_at. cbn [K.syntax]. unfold K.map_free_shared, syntax_equal.
  rewrite <- (map_free_lift (K.name_index size) (S k) (trans b) 0), Nat.add_0_r.
  rewrite <- (map_free_lift (K.name_index size) k (trans b) 0), Nat.add_0_r.
  rewrite <- !trans_lift.
  pose proof (map_free_subst (K.name_index size) [trans a] (trans (lift0 (S k) b)) k) as moved.
  cbn [map length Nat.add] in moved. rewrite <- moved.
  change [trans a] with (map trans [a]). rewrite <- trans_subst.
  pose proof (PCUICLiftSubst.simpl_subst [a] b k k (le_n k)) as cancelled.
  cbn [length Nat.add] in cancelled. now rewrite cancelled.
Qed.

Lemma instantiate_cons size a values body :
  Forall (fun value => exists b, value = K.read size (trans b)) values ->
  instantiate (K.read size (trans a) :: values) body =
  instantiate [K.read size (trans a)] (instantiate_at 1 values body).
Proof.
  intro read. unfold instantiate, instantiate_at. cbn [K.syntax map]. f_equal.
  rewrite !shared_subst_exact.
  apply TemplateLNSpineSubstitution.TemplateLNSpineSubstitution.subst_cons.
  induction read as [|value values [b ->] _ IH]; cbn [map]; constructor; [|exact IH].
  apply read_stable.
Qed.

Local Open Scope bool_scope.

Local Definition map_block f defs :=
  map (TemplateBasicAst.map_def (K.map_free f 0) (K.map_free f (length defs))) defs.

Local Lemma recursive_subst_map_free f is_cofix defs :
  template_recursive_subst is_cofix (map_block f defs) =
  map (K.map_free f 0) (template_recursive_subst is_cofix defs).
Proof.
  unfold template_recursive_subst. assert (size_defs : length (map_block f defs) = length defs)
    by (unfold map_block; apply length_map).
  rewrite size_defs. generalize (length defs) at 1 2. intro count.
  induction count as [|count IH]; [reflexivity|].
  cbn [map]. rewrite <- IH. destruct is_cofix;
    cbn [K.map_free K.map_free_step]; now rewrite Nat.add_0_r.
Qed.

Lemma unfold_recursive_map_free f is_cofix defs index :
  unfold_recursive is_cofix (map_block f defs) index =
  option_map (fun '(rarg, body) => (rarg, K.encode (K.map_free f 0 body)))
    (template_unfold is_cofix defs index).
Proof.
  unfold unfold_recursive, template_unfold.
  assert (nth : nth_error (map_block f defs) index =
    option_map (TemplateBasicAst.map_def (K.map_free f 0)
      (K.map_free f (length defs))) (nth_error defs index)).
  { unfold map_block. apply nth_error_map. }
  rewrite nth.
  destruct (nth_error defs index) as [def|]; [|reflexivity].
  cbn [option_map TemplateBasicAst.map_def TemplateBasicAst.rarg TemplateBasicAst.dbody].
  rewrite recursive_subst_map_free.
  pose proof (map_free_subst f
    (template_recursive_subst is_cofix defs) (TemplateBasicAst.dbody def) 0) as subst_agrees.
  rewrite Nat.add_0_r, recursive_subst_length in subst_agrees.
  change (option_map (fun '(rarg, body) => (rarg, K.encode body))
    (Some (TemplateBasicAst.rarg def, Ast.subst0
      (map (K.map_free f 0) (template_recursive_subst is_cofix defs))
      (K.map_free f (length defs) (TemplateBasicAst.dbody def)))) =
    Some (TemplateBasicAst.rarg def, K.encode (K.map_free f 0
      (Ast.subst0 (template_recursive_subst is_cofix defs) (TemplateBasicAst.dbody def))))).
  now rewrite subst_agrees.
Qed.

Local Lemma projection_cofix_map_free f projection receiver :
  projection_cofix projection (K.map_free f 0 receiver) =
  option_map (K.map_free f 0) (projection_cofix projection receiver).
Proof.
  unfold projection_cofix. rewrite map_free_decompose.
  destruct (AstUtils.decompose_app receiver) as [head args].
  destruct head; try reflexivity.
  cbn [K.map_free K.map_free_step]. rewrite Nat.add_0_r.
  change (option_map (fun '(_, body) => Ast.tProj projection
    (Ast.mkApps (K.syntax body) (map (K.map_free f 0) args)))
    (unfold_recursive true (map_block f mfix) idx) =
    option_map (K.map_free f 0)
      (option_map (fun '(_, body) => Ast.tProj projection (Ast.mkApps (K.syntax body) args))
        (unfold_recursive true mfix idx))).
  rewrite unfold_recursive_map_free.
  unfold unfold_recursive.
  destruct (template_unfold true mfix idx) as [[rarg body]|]; [|reflexivity].
  cbn [option_map K.syntax K.map_free K.map_free_step].
  now rewrite map_free_mkApps.
Qed.

Local Definition map_names f subject := K.encode (K.map_free f 0 (K.syntax subject)).

Lemma contract_head_map_free f r raw :
  contract_head r (map_names f (K.encode raw)) =
  option_map (map_names f) (contract_head r (K.encode raw)).
Proof.
  destruct r; [|reflexivity].
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default A
    |ind n|names payload body]; try reflexivity.
  - unfold map_names.
    cbn [contract_head K.syntax K.map_free K.map_free_step option_map map].
    unfold instantiate, instantiate_at. cbn [map K.syntax].
    change (Some (K.encode (shared_subst [K.map_free f 0 v] 0 (K.map_free f 1 b))) =
      Some (K.encode (K.map_free f 0 (shared_subst [v] 0 b)))).
    rewrite !shared_subst_exact.
    exact (f_equal (fun raw => Some (K.encode raw))
      (eq_sym (map_free_subst f [v] b 0))).
  - destruct head; try reflexivity. destruct args as [|arg rest]; [reflexivity|].
    cbn [map_names contract_head K.syntax K.map_free K.map_free_step option_map map].
    change (Some (K.encode (TemplateBetaSpine.beta_spine
      (K.map_free f 0 arg) [] (K.map_free f 1 head2) (map (K.map_free f 0) rest))) =
      Some (K.encode (K.map_free f 0 (TemplateBetaSpine.beta_spine arg [] head2 rest)))).
    exact (f_equal (fun raw => Some (K.encode raw))
      (eq_sym (map_free_beta_spine f rest arg [] head2))).
  - cbn [map_names contract_head K.syntax K.map_free K.map_free_step].
    unfold projection_step. rewrite projection_field_map_free.
    destruct (TemplateDeltaHeights.projection_field p c) as [field|]; [reflexivity|].
    rewrite projection_cofix_map_free. now destruct (projection_cofix p c).
  - unfold map_names. cbn [contract_head K.syntax K.map_free K.map_free_step option_map].
    unfold Ast.native_nat_constructor. now destruct (NatLit.pred_view n).
Qed.

Local Lemma unfold_constant_head_ext first second raw :
  (forall kn u, first kn u = second kn u) ->
  unfold_constant_head first raw = unfold_constant_head second raw.
Proof.
  intro agree. induction raw;
    cbn [unfold_constant_head]; try reflexivity.
  - now rewrite IHraw.
  - apply agree.
Qed.

Local Lemma contract_global_map_free declarations unfolds f smaller larger rel raw :
  (forall kn u body, global_body declarations unfolds kn u = Some body ->
    Ast.closedn 0 body = true) ->
  contract_global declarations unfolds larger rel (map_names f (K.encode raw)) =
  option_map (map_names f)
    (contract_global declarations unfolds smaller rel (K.encode raw)).
Proof.
  intros closed. destruct rel; [|reflexivity].
  assert (unchanged : forall size kn u,
    option_map (fun t => K.syntax (K.read size t)) (global_body declarations unfolds kn u) =
    global_body declarations unfolds kn u).
  { intros size kn u.
    destruct (global_body declarations unfolds kn u) as [body|] eqn:found;
      [|reflexivity].
    cbn [option_map K.read K.read_at K.syntax]. unfold K.map_free_shared, syntax_equal.
    now rewrite (K.map_free_closed _ _ _ (closed kn u body found)). }
  assert (independent : forall kn u,
    global_body declarations unfolds kn u =
    option_map (K.map_free f 0) (global_body declarations unfolds kn u)).
  { intros kn u.
    destruct (global_body declarations unfolds kn u) as [body|] eqn:found;
      [|reflexivity].
    cbn [option_map]. now rewrite (K.map_free_closed _ _ _ (closed kn u body found)). }
  unfold contract_global, map_names. cbn [K.syntax].
  rewrite (unfold_constant_head_ext _ _ _ (unchanged larger)).
  rewrite (unfold_constant_head_ext _ _ _ (unchanged smaller)).
  rewrite (unfold_constant_head_ext _ _ (K.map_free f 0 raw) independent).
  rewrite unfold_constant_head_read.
  now destruct (unfold_constant_head (global_body declarations unfolds) raw).
Qed.

Local Lemma fix_relevance_map_free f defs index :
  template_fix_relevance (map_block f defs) index = template_fix_relevance defs index.
Proof.
  unfold template_fix_relevance, map_block.
  rewrite nth_error_map. destruct (nth_error defs index) as [[na ty body arg]|]; try reflexivity.
  change (option_map binder_relevance
    (template_telescope_binder arg (K.map_free f 0 ty)) =
    option_map binder_relevance (template_telescope_binder arg ty)).
  now rewrite telescope_binder_map_free.
Qed.

Local Lemma fix_contraction_map_free f defs index args :
  fix_contraction (map_block f defs) index (map (K.map_free f 0) args) =
  option_map (K.map_free f 0) (fix_contraction defs index args).
Proof.
  unfold fix_contraction. rewrite fix_relevance_map_free.
  unfold map_block at 1. rewrite nth_error_map.
  destruct (template_fix_relevance defs index) as [[|]|], (nth_error defs index) as [[na ty body arg]|];
    try reflexivity.
  cbn [option_map TemplateBasicAst.map_def TemplateBasicAst.rarg]. rewrite nth_error_map.
  destruct (nth_error args arg) as [argument|]; [|reflexivity].
  cbn [option_map]. rewrite constructor_head_map_free.
  destruct (constructor_head argument); [|reflexivity].
  rewrite unfold_recursive_map_free.
  unfold unfold_recursive.
  destruct (template_unfold false defs index) as [[rarg reduced]|]; [|reflexivity].
  cbn [option_map K.syntax]. now rewrite map_free_mkApps.
Qed.

Theorem contract_fix_map_free f r raw :
  contract_fix r (map_names f (K.encode raw)) =
  option_map (map_names f) (contract_fix r (K.encode raw)).
Proof.
  destruct r; [|reflexivity].
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default A|ind n|? ? ?];
    try reflexivity.
  destruct head as [i|name|key xs|s|t kind A|na A B|na A b|na v A b|fn xs
    |kn u|ind u|ind n u|ci p c branches|p c|defs index|defs index|w|x|str|u values default A|ind n|? ? ?];
    try reflexivity.
  assert (encoded_block :
    K.map_free f 0 (Ast.tFix defs index) =
    Ast.tFix (map_block f defs) index).
  { cbn [K.map_free K.map_free_step]. now rewrite Nat.add_0_r. }
  change (contract_fix Relevant
    (K.encode (Ast.tApp (K.map_free f 0 (Ast.tFix defs index))
      (map (K.map_free f 0) args))) =
    option_map (map_names f) (contract_fix Relevant
      (K.encode (Ast.tApp (Ast.tFix defs index) args)))).
  rewrite encoded_block. cbn [contract_fix K.syntax].
  rewrite fix_contraction_map_free. destruct (fix_contraction defs index args); reflexivity.
Qed.

Lemma contract_quot_map_free declarations universes f r raw :
  contract_quot declarations universes r (map_names f (K.encode raw)) =
  match r with
  | Relevant => option_map (fun term => K.encode (K.map_free f 0 term)) (raw_quot_contract declarations universes raw)
  | Irrelevant => None
  end.
Proof.
  destruct r; [|reflexivity].
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci predicate receiver branches|p c|defs n|defs n|w|x|str|u array default A|ind n|? ? ?];
    try reflexivity.
  destruct head as [i|name|key xs|s|t kind A|na A B|na A b|na v A b|nested xs
    |kn inst|ind inst|ind n inst|ci predicate receiver branches|p c|defs n|defs n|w|x|str|u array default A|ind n|? ? ?];
    try reflexivity.
  unfold map_names.
  cbn [contract_quot raw_quot_contract K.syntax K.map_free K.map_free_step].
  destruct (quotient_eliminator declarations universes kn inst) as [matched|]; [|reflexivity].
  unfold quotient_contraction. rewrite !nth_error_map.
  destruct (nth_error args matched) as [receiver|]; [|reflexivity].
  cbn [option_map]. rewrite quotient_payload_map_free.
  destruct (TemplatePartial.p_quot_mk_spine declarations receiver) as [payload|]; [|reflexivity].
  destruct (nth_error args 3) as [handler|]; [|reflexivity].
  cbn [option_map]. rewrite skipn_map. cbn [map_names K.syntax].
  rewrite map_free_mkApps. reflexivity.
Qed.

Lemma instantiate_map_free f values body :
  instantiate (map (fun raw => K.encode (K.map_free f 0 raw)) values)
    (K.encode (K.map_free f (length values) body)) =
  map_names f (instantiate (map K.encode values) (K.encode body)).
Proof.
  unfold instantiate, instantiate_at, map_names.
  cbn [K.syntax]. rewrite !map_map.
  change (map (fun raw : Ast.term => K.syntax (K.encode raw)) values)
    with (map (fun raw : Ast.term => raw) values).
  rewrite map_id.
  change (K.encode (shared_subst (map (K.map_free f 0) values) 0
    (K.map_free f (length values) body)) =
    K.encode (K.map_free f 0 (shared_subst values 0 body))).
  rewrite !shared_subst_exact.
  pose proof (map_free_subst f values body 0) as same.
  rewrite Nat.add_0_r in same.
  exact (f_equal K.encode (eq_sym same)).
Qed.

Local Fixpoint map_fields f depth (fields : Ast.Env.context) : Ast.Env.context :=
  match fields with
  | [] => []
  | declaration :: tail =>
      TemplateBasicAst.map_decl (K.map_free f depth) declaration ::
      map_fields f (S depth) tail
  end.

Local Lemma context_values_outer_map_free f fields values args :
  template_context_values_outer (map_fields f (length values) fields)
    (map (K.map_free f 0) values)
    (map (K.map_free f 0) args) =
  option_map (fun '(values, args) =>
    (map (K.map_free f 0) values,
     map (K.map_free f 0) args))
    (template_context_values_outer fields values args).
Proof.
  revert values args. induction fields as [|[name value ty] fields IH]; intros values args;
    cbn [map_fields template_context_values_outer TemplateBasicAst.map_decl
      TemplateBasicAst.decl_body option_map K.syntax]; [reflexivity|].
  destruct value as [value|]; cbn [option_map].
  - pose proof (map_free_subst f values value 0) as subst_agrees.
    rewrite Nat.add_0_r in subst_agrees.
    change (template_context_values_outer (map_fields f (S (length values)) fields)
      (Ast.subst0 (map (K.map_free f 0) values)
        (K.map_free f (length values) value) ::
          map (K.map_free f 0) values)
      (map (K.map_free f 0) args) =
      option_map (fun '(computed, rest) =>
        (map (K.map_free f 0) computed,
         map (K.map_free f 0) rest))
        (template_context_values_outer fields
          (TemplateSyntaxSharing.shared_subst0 values value :: values) args)).
    rewrite <- subst_agrees.
    exact (IH (TemplateSyntaxSharing.shared_subst0 values value :: values) args).
  - destruct args as [|arg args]; [reflexivity|].
    exact (IH (arg :: values) args).
Qed.

Fixpoint map_telescope f outer (fields : Ast.Env.context) : Ast.Env.context :=
  match fields with
  | [] => []
  | declaration :: tail =>
      TemplateBasicAst.map_decl
        (K.map_free f (length tail + outer)) declaration ::
      map_telescope f outer tail
  end.

Local Lemma map_fields_append f depth left right :
  map_fields f depth (left ++ right) =
  map_fields f depth left ++ map_fields f (length left + depth) right.
Proof.
  revert depth. induction left as [|head tail IH]; intros depth; [reflexivity|].
  cbn [length map_fields app]. rewrite IH.
  now replace (length tail + S depth) with (S (length tail) + depth) by lia.
Qed.

Local Lemma map_telescope_reverse f depth fields :
  rev (map_telescope f depth fields) = map_fields f depth (rev fields).
Proof.
  induction fields as [|head tail IH]; [reflexivity|].
  cbn [map_telescope rev]. rewrite map_fields_append, IH, length_rev. reflexivity.
Qed.

Local Lemma context_values_map_free f fields args :
  template_context_values (map_telescope f 0 fields)
    (map (K.map_free f 0) args) =
  option_map (map (K.map_free f 0)) (template_context_values fields args).
Proof.
  unfold template_context_values. rewrite map_telescope_reverse.
  pose proof (context_values_outer_map_free f (rev fields) [] args) as same.
  cbn [length map] in same. rewrite same.
  now destruct (template_context_values_outer (rev fields) [] args) as [[values [|head tail]]|].
Qed.

Local Lemma map_telescope_length f depth fields :
  length (map_telescope f depth fields) = length fields.
Proof. induction fields; cbn [map_telescope length]; congruence. Qed.

Local Lemma map_telescope_subst f values fields :
  template_subst_context (map (K.map_free f 0) values) 0
    (map_telescope f (length values) fields) =
  map_telescope f 0 (template_subst_context values 0 fields).
Proof.
  induction fields as [|[na body ty] fields IH]; [reflexivity|].
  cbn [template_subst_context map_telescope]. rewrite IH.
  rewrite map_telescope_length.
  assert (length_fields : length (template_subst_context values 0 fields) = length fields).
  { clear IH. induction fields; cbn [template_subst_context length]; congruence. }
  rewrite length_fields. f_equal.
  assert (rename : forall raw,
    shared_subst (map (K.map_free f 0) values) (length fields + 0)
      (K.map_free f (length fields + length values) raw) =
    K.map_free f (length fields + 0) (shared_subst values (length fields + 0) raw)).
  { intro raw.
    pose proof (map_free_subst f values raw (length fields + 0)) as same.
    rewrite Nat.add_0_r in same |- *.
    replace (length values + length fields) with (length fields + length values) in same by lia.
    exact (eq_sym same). }
  set (encoded_subst := shared_subst (map (K.map_free f 0) values)
    (length fields + 0)).
  set (encode_source := fun raw => K.map_free f (length fields + length values) raw).
  set (encode_target := fun raw => K.map_free f (length fields + 0) raw).
  set (raw_subst := shared_subst values (length fields + 0)).
  change (TemplateBasicAst.mkdecl na (option_map encoded_subst (option_map encode_source body))
    (encoded_subst (encode_source ty)) =
    TemplateBasicAst.mkdecl na (option_map encode_target (option_map raw_subst body))
      (encode_target (raw_subst ty))).
  unfold encoded_subst, encode_source, encode_target, raw_subst.
  destruct body; cbn [option_map]; now rewrite !rename.
Qed.

Local Lemma map_telescope_names f depth names fields :
  template_context_names names (map_telescope f depth fields) =
  option_map (map_telescope f depth) (template_context_names names fields).
Proof.
  revert names. induction fields as [|[na body ty] fields IH]; intros [|name names];
    cbn [map_telescope template_context_names option_map]; try reflexivity.
  rewrite IH. destruct (template_context_names names fields) as [renamed|] eqn:computed;
    [|reflexivity].
  pose proof (proj2 (context_names_length _ _ _ computed)) as same.
  cbn [option_map map_telescope TemplateBasicAst.map_decl TemplateBasicAst.decl_body
    TemplateBasicAst.decl_type]. now rewrite same.
Qed.

Local Lemma case_fields_map_free f smaller larger ind inst md cd params names :
  let parameters := TemplateBasicAst.map_context (subst_instance inst) md.(Ast.Env.ind_params) in
  let fields := template_subst_context (template_inductive_subst ind inst md)
    (length md.(Ast.Env.ind_params))
    (TemplateBasicAst.map_context (subst_instance inst) cd.(Ast.Env.cstr_args)) in
  read_telescope larger 0 parameters = map_telescope f 0 (read_telescope smaller 0 parameters) ->
  read_telescope larger (length parameters) fields =
    map_telescope f (length parameters) (read_telescope smaller (length parameters) fields) ->
  case_fields larger ind inst md cd (map (K.map_free f 0) params) names =
    option_map (map_telescope f 0) (case_fields smaller ind inst md cd params names).
Proof.
  cbv zeta. intros parameter_metadata field_metadata.
  unfold case_fields. rewrite parameter_metadata, context_values_map_free.
  destruct (template_context_values _ params) as [values|] eqn:computed; [|reflexivity].
  pose proof (context_values_length _ _ _ computed) as count.
  unfold TemplateBasicAst.map_context in count, field_metadata |- *.
  rewrite read_telescope_length, length_map in count.
  rewrite length_map in field_metadata.
  set (fields := template_subst_context (template_inductive_subst ind inst md)
    (length md.(Ast.Env.ind_params))
    (map (TemplateBasicAst.map_decl (subst_instance inst)) cd.(Ast.Env.cstr_args))) in field_metadata |- *.
  rewrite <- count in field_metadata.
  cbn [option_map]. rewrite length_map, field_metadata.
  rewrite map_telescope_subst, map_telescope_names. reflexivity.
Qed.

Local Lemma case_branch_map_free f smaller larger ind inst md cd params args
    (branch : Ast.branch Ast.term) :
  case_fields larger ind inst md cd (map (K.map_free f 0) params) branch.(Ast.bcontext) =
    option_map (map_telescope f 0)
      (case_fields smaller ind inst md cd params branch.(Ast.bcontext)) ->
  case_branch larger ind inst md cd (map (K.map_free f 0) params) (map (K.map_free f 0) args)
    (Ast.map_branch (K.map_free f (length branch.(Ast.bcontext))) branch) =
  option_map (map_names f) (case_branch smaller ind inst md cd params args branch).
Proof.
  destruct branch as [names body]. cbn [Ast.map_branch Ast.bcontext Ast.bbody].
  intro fields_agree. unfold case_branch. cbn [Ast.map_branch Ast.bcontext Ast.bbody].
  rewrite fields_agree.
  destruct (case_fields smaller ind inst md cd params names) as [fields|] eqn:prepared; [|reflexivity].
  cbn [option_map]. rewrite context_values_map_free.
  destruct (template_context_values fields args) as [values|] eqn:computed; [|reflexivity].
  cbn [option_map]. rewrite map_map.
  pose proof (context_values_length _ _ _ computed) as count.
  assert (names_count : length fields = length names).
  { unfold case_fields in prepared.
    destruct (template_context_values _ _) as [parameters|]; [|discriminate].
    exact (proj1 (context_names_length _ _ _ prepared)). }
  rewrite <- names_count, <- count.
  exact (f_equal Some (instantiate_map_free f values body)).
Qed.

Lemma contract_case_map_free declarations universes f smaller larger r raw :
  (forall ind inst md idecl index cd,
    template_inductive declarations ind = Some (md, idecl) ->
    nth_error idecl.(Ast.Env.ind_ctors) index = Some cd ->
    let parameters := TemplateBasicAst.map_context (subst_instance inst) md.(Ast.Env.ind_params) in
    let fields := template_subst_context (template_inductive_subst ind inst md)
      (length md.(Ast.Env.ind_params))
      (TemplateBasicAst.map_context (subst_instance inst) cd.(Ast.Env.cstr_args)) in
    read_telescope larger 0 parameters = map_telescope f 0 (read_telescope smaller 0 parameters) /\
    read_telescope larger (length parameters) fields =
      map_telescope f (length parameters) (read_telescope smaller (length parameters) fields)) ->
  contract_case declarations universes larger r (map_names f (K.encode raw)) =
  option_map (map_names f) (contract_case declarations universes smaller r (K.encode raw)).
Proof.
  intro telescope_metadata. destruct r; [|reflexivity].
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci predicate receiver branches|p c|defs n|defs n|w|x|str|u array default A|ind n|? ? ?];
    try reflexivity.
  unfold map_names at 1.
  cbn [contract_case K.syntax K.map_free K.map_free_step].
  unfold Ast.map_predicate_k. cbn [Ast.puinst Ast.pparams id].
  unfold with_constructor_branch.
  change (id (Ast.puinst predicate)) with (Ast.puinst predicate).
  rewrite map_free_decompose.
  destruct (template_inductive declarations (ci_ind ci)) as [[md idecl]|] eqn:declared; [|reflexivity].
  destruct (AstUtils.decompose_app receiver) as [head arguments].
  destruct head as [i|name|key xs|s|t kind A|na A B|na A b|na v A b|nested xs
    |kn u|ind u|ind n u|info p c brs|p c|defs n|defs n|w|x|str|u array default A|ind n|? ? ?];
    try reflexivity.
  cbn [K.map_free K.map_free_step].
  destruct (Ast.Env.ind_relevance idecl); [|reflexivity].
  destruct (ReflectEq.eqb ind (ci_ind ci)); [|reflexivity].
  destruct (template_masked_compare universes ind u (Ast.puinst predicate))
    as [[|]|]; try reflexivity.
  rewrite nth_error_map.
  destruct (nth_error (Ast.Env.ind_ctors idecl) n) as [ctor|] eqn:found;
    destruct (nth_error branches n) as [branch|]; try reflexivity.
  cbn [option_map]. rewrite skipn_map, Nat.add_0_r.
  destruct (telescope_metadata (ci_ind ci) (Ast.puinst predicate) md idecl n ctor declared found)
    as [parameters fields].
  apply case_branch_map_free.
  now apply case_fields_map_free.
Qed.

Lemma extend_telescope_insert prefix extra opened fields :
  let before := opened ++ prefix in
  let shift := K.weaken (length prefix) (length extra) in
  let after := map (TemplateBasicAst.map_decl shift) opened ++ extra ++ prefix in
  extend_telescope (length after)
    (map_telescope (K.weaken_name (length prefix) (length extra)) 0 fields) after =
  map (TemplateBasicAst.map_decl shift)
      (extend_telescope (length before) fields opened) ++ extra ++ prefix.
Proof.
  cbv zeta.
  assert (runtime_length : length (map (TemplateBasicAst.map_decl
      (K.weaken (length prefix) (length extra))) opened ++ extra ++ prefix) =
    length extra + length (opened ++ prefix)).
  { rewrite !length_app, length_map. lia. }
  assert (prefix_length : length prefix <= length (opened ++ prefix))
    by (rewrite length_app; lia).
  rewrite runtime_length.
  induction fields as [|[name [body|] ty] fields IH]; [reflexivity| |].
  all: cbn [map_telescope extend_telescope map TemplateBasicAst.map_decl
    TemplateBasicAst.decl_name TemplateBasicAst.decl_body TemplateBasicAst.decl_type
    option_map app K.syntax].
  all: rewrite map_telescope_length, Nat.add_0_r, IH.
  all: unfold TemplateBasicAst.map_decl;
    cbn [TemplateBasicAst.decl_name TemplateBasicAst.decl_body
      TemplateBasicAst.decl_type option_map].
  all: f_equal.
  all: assert (opens : forall raw,
    K.open_binders (length extra + length (opened ++ prefix)) (length fields)
      (K.encode (K.map_free (K.weaken_name (length prefix) (length extra))
        (length fields) raw)) =
    K.weaken (length prefix) (length extra)
      (K.open_binders (length (opened ++ prefix)) (length fields) (K.encode raw)))
    by (intro raw; symmetry; exact (K.weaken_open_binders _ _ _ _ (K.encode raw) prefix_length)).
  all: now rewrite !opens.
Qed.

Inductive singleton_request_insertion
    (context_insert : K.context -> K.context) (rename : K.term -> K.term) :
    option singleton_request -> option singleton_request -> Prop :=
| singleton_request_insert_none :
    singleton_request_insertion context_insert rename None None
| singleton_request_insert_some locals lhs rhs finish :
    singleton_request_insertion context_insert rename
      (Some {| singleton_locals := locals; singleton_left := lhs;
               singleton_right := rhs; singleton_finish := finish |})
      (Some {| singleton_locals := context_insert locals;
               singleton_left := rename lhs; singleton_right := rename rhs;
               singleton_finish := fun _ => option_map rename (finish tt) |}).

Lemma singleton_request_insertion_rebuild context_insert rename source_build target_build before after :
  (forall term, target_build (rename term) = rename (source_build term)) ->
  singleton_request_insertion context_insert rename before after ->
  singleton_request_insertion context_insert rename
    (option_map (rebuild_singleton_request source_build) before)
    (option_map (rebuild_singleton_request target_build) after).
Proof.
  intros builds requests. destruct requests as [|locals lhs rhs finish]; [constructor|].
  cbn [option_map]. unfold rebuild_singleton_request.
  cbn [singleton_locals singleton_left singleton_right singleton_finish].
  destruct (finish tt) as [endpoint|]; cbn [option_map].
  - rewrite builds. constructor.
  - constructor.
Qed.

Local Ltac relate_prepared_request :=
  lazymatch goal with
  | |- singleton_request_insertion ?insert ?rename
      (Some {| singleton_locals := ?locals; singleton_left := ?lhs;
               singleton_right := ?rhs; singleton_finish := ?finish |}) _ =>
    exact (@singleton_request_insert_some insert rename locals lhs rhs finish)
  end.

Local Lemma extend_telescope_append size fields opened prefix :
  extend_telescope size fields (opened ++ prefix) =
  extend_telescope size fields opened ++ prefix.
Proof. induction fields; cbn [extend_telescope app]; congruence. Qed.

Local Lemma singleton_equality_insert cutoff amount lhs rhs :
  eqb_template_term (K.syntax (K.weaken cutoff amount lhs)) (K.syntax (K.weaken cutoff amount rhs)) =
  eqb_template_term (K.syntax lhs) (K.syntax rhs).
Proof.
  destruct lhs as [lhs], rhs as [rhs].
  unfold K.weaken, K.map_free_shared, syntax_equal. cbn [K.syntax].
  destruct (eqb_template_term_spec lhs rhs) as [->|different].
  - now apply eqb_template_term_physical.
  - destruct (eqb_template_term_spec (K.map_free (K.weaken_name cutoff amount) 0 lhs)
      (K.map_free (K.weaken_name cutoff amount) 0 rhs)) as [moved|]; [|reflexivity].
    exfalso. apply different.
    assert (inverse : forall n, (fun name => if name <=? cutoff then name else name - amount)
      (K.weaken_name cutoff amount n) = n).
    { intro n. unfold K.weaken_name. destruct (n <=? cutoff) eqn:in_scope.
      - now rewrite in_scope.
      - apply Nat.leb_gt in in_scope.
        rewrite (proj2 (Nat.leb_gt (amount + n) cutoff) ltac:(lia)). lia. }
    apply (f_equal (K.map_free (fun name => if name <=? cutoff then name else name - amount) 0)) in moved.
    now rewrite !K.map_free_cancel in moved by exact inverse.
Qed.

Lemma singleton_root_request_insert declarations prefix extra opened raw :
  let before := opened ++ prefix in
  let cutoff := length prefix in
  let amount := length extra in
  let shift := K.weaken cutoff amount in
  let insert := fun locals => map (TemplateBasicAst.map_decl shift)
      (firstn (length locals - cutoff) locals) ++ extra ++ skipn (length locals - cutoff) locals in
  let after := map (TemplateBasicAst.map_decl shift) opened ++ extra ++ prefix in
  let rename := K.map_free (K.weaken_name cutoff amount) in
  let predicate := Ast.map_predicate_k id rename 0 in
  let branch := fun br => Ast.map_branch (rename (length br.(Ast.bcontext))) br in
  (forall ci p receiver md idecl cd br,
    template_inductive declarations ci.(ci_ind) = Some (md, idecl) ->
    idecl.(Ast.Env.ind_ctors) = [cd] ->
    singleton_guard (length after) ci md idecl (predicate p)
      (rename 0 receiver) cd (branch br) =
    option_map (fun '(fields, lhs, rhs) =>
       (map_telescope (K.weaken_name cutoff amount) 0 fields,
        rename (length fields) lhs, rename (length fields) rhs))
      (singleton_guard (length before) ci md idecl p receiver cd br)) ->
  (forall ci p receiver md idecl cd br fields lhs rhs,
    singleton_guard (length before) ci md idecl p receiver cd br = Some (fields, lhs, rhs) ->
    singleton_reduct ci (predicate p) (rename 0 receiver) cd (branch br)
      (map_telescope (K.weaken_name cutoff amount) 0 fields) =
    option_map shift (singleton_reduct ci p receiver cd br fields)) ->
  singleton_request_insertion insert shift
    (singleton_root_request declarations before (K.encode raw))
    (singleton_root_request declarations after (shift (K.encode raw))).
Proof.
  cbv zeta.
  intros guard_moves reduct_moves.
  assert (runtime_length : length (map (TemplateBasicAst.map_decl
      (K.weaken (length prefix) (length extra))) opened ++ extra ++ prefix) =
    length extra + length (opened ++ prefix)).
  { rewrite !length_app, length_map. lia. }
  assert (prefix_length : length prefix <= length (opened ++ prefix))
    by (rewrite length_app; lia).
  unfold singleton_root_request.
  destruct raw as [| | | | | | | | | | | |ci p receiver branches| | | | | | | | |]; try constructor.
  destruct branches as [|br [|br' branches]]; try constructor.
  unfold with_singleton.
  change (K.syntax (K.weaken (length prefix) (length extra)
    (K.encode (Ast.tCase ci p receiver [br])))) with
    (K.map_free (K.weaken_name (length prefix) (length extra)) 0
      (Ast.tCase ci p receiver [br])).
  cbn [K.syntax K.map_free K.map_free_step map].
  destruct (template_inductive declarations ci.(ci_ind)) as [[md idecl]|] eqn:declared; try constructor.
  destruct (Ast.Env.ind_relevance idecl), (Ast.Env.ind_kelim idecl),
    (Ast.Env.ind_ctors idecl) as [|cd [|cd' constructors]] eqn:constructors_list; try constructor.
  destruct (template_constructor_fields_are_proofs cd); [|constructor].
  rewrite ?Nat.add_0_r.
  rewrite (guard_moves ci p receiver md idecl cd br declared constructors_list).
  destruct (singleton_guard (length (opened ++ prefix)) ci md idecl p receiver cd br)
    as [[[fields lhs] rhs]|] eqn:prepared; [|constructor].
  cbn [option_map]. rewrite map_telescope_length.
  rewrite (extend_telescope_insert prefix extra opened fields), runtime_length.
  assert (opens : forall raw,
    K.open_binders (length extra + length (opened ++ prefix)) (length fields)
      (K.encode (K.map_free (K.weaken_name (length prefix) (length extra)) (length fields) raw)) =
    K.weaken (length prefix) (length extra)
      (K.open_binders (length (opened ++ prefix)) (length fields) (K.encode raw)))
    by (intro raw; symmetry; exact (K.weaken_open_binders _ _ _ _ (K.encode raw) prefix_length)).
  rewrite !opens.
  rewrite (reduct_moves ci p receiver md idecl cd br fields lhs rhs prepared).
  assert (inserted_context :
    (fun locals => map (TemplateBasicAst.map_decl (K.weaken (length prefix) (length extra)))
      (firstn (length locals - length prefix) locals) ++ extra ++
      skipn (length locals - length prefix) locals)
      (extend_telescope (length (opened ++ prefix)) fields (opened ++ prefix)) =
    map (TemplateBasicAst.map_decl (K.weaken (length prefix) (length extra)))
      (extend_telescope (length (opened ++ prefix)) fields opened) ++ extra ++ prefix).
  { cbv beta.
    rewrite (extend_telescope_append (length (opened ++ prefix)) fields opened prefix), length_app.
    replace (length (extend_telescope (length (opened ++ prefix)) fields opened)
      + length prefix - length prefix)
      with (length (extend_telescope (length (opened ++ prefix)) fields opened)) by lia.
    rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn app].
    rewrite skipn_app, skipn_all, Nat.sub_diag, app_nil_r. reflexivity. }
  rewrite <- inserted_context.
  destruct (singleton_reduct ci p receiver cd br fields) as [target|]; cbn [option_map].
  - assert (same : eqb_template_term
      (K.syntax (K.weaken (length prefix) (length extra) (K.encode (Ast.tCase ci p receiver [br]))))
      (K.syntax (K.weaken (length prefix) (length extra) target)) =
      eqb_template_term (Ast.tCase ci p receiver [br]) (K.syntax target))
      by apply singleton_equality_insert.
    unfold K.weaken, K.map_free_shared, syntax_equal in same |- *.
    cbn [K.syntax K.map_free K.map_free_step map] in same |- *.
    rewrite Nat.add_0_r in same.
    rewrite same.
    destruct (eqb_template_term (Ast.tCase ci p receiver [br]) (K.syntax target));
      relate_prepared_request.
  - relate_prepared_request.
Qed.

Local Lemma map_names_mkApps f head args :
  K.encode (Ast.mkApps (K.map_free f 0 head) (map (K.map_free f 0) args)) =
  map_names f (K.encode (Ast.mkApps head args)).
Proof. unfold map_names. cbn [K.syntax]. now rewrite map_free_mkApps. Qed.

Local Lemma fix_argument_index_map_free f defs index :
  fix_argument_index (map_block f defs) index = fix_argument_index defs index.
Proof.
  unfold fix_argument_index. rewrite fix_relevance_map_free.
  unfold map_block.
  rewrite nth_error_map. now destruct (nth_error defs index).
Qed.

Lemma fix_argument_index_map_at f depth defs index :
  fix_argument_index
    (map (TemplateBasicAst.map_def (K.map_free f depth)
      (K.map_free f (length defs + depth))) defs) index =
  fix_argument_index defs index.
Proof.
  unfold fix_argument_index, template_fix_relevance.
  rewrite nth_error_map.
  destruct (nth_error defs index) as [[na ty body arg]|]; cbn [option_map]; [|reflexivity].
  cbn [TemplateBasicAst.map_def TemplateBasicAst.dtype TemplateBasicAst.rarg].
  now rewrite telescope_binder_map_free.
Qed.


Local Lemma selected_request_insert context_insert f before after args index :
  (forall raw, In raw args -> singleton_request_insertion context_insert (map_names f)
    (before raw) (after (K.map_free f 0 raw))) ->
  singleton_request_insertion context_insert (map_names f)
    (selected_request before args index)
    (selected_request after (map (K.map_free f 0) args) index).
Proof.
  induction args as [|raw tail IH] in index |- *; intro moves;
    destruct index; cbn [selected_request map]; try constructor.
  - apply moves. now left.
  - apply IH. intros; apply moves; now right.
Qed.

Local Lemma singleton_argument_request_insert context_insert f before after head args selected :
  (forall raw, In raw args -> singleton_request_insertion context_insert (map_names f)
    (before raw) (after (K.map_free f 0 raw))) ->
  singleton_request_insertion context_insert (map_names f)
    (singleton_argument_request before head args selected)
    (singleton_argument_request after (K.map_free f 0 head) (map (K.map_free f 0) args) selected).
Proof.
  intros moves. unfold singleton_argument_request.
  destruct selected as [index|]; [|constructor].
  apply singleton_request_insertion_rebuild.
  - intro next. unfold map_names. cbn [K.syntax K.map_free K.map_free_step].
    now rewrite map_app, firstn_map, skipn_map.
  - now apply selected_request_insert.
Qed.

Lemma singleton_receiver_request_insert declarations universes context_insert f before after raw :
  (forall raw, singleton_request_insertion context_insert (map_names f)
    (singleton_root_request declarations before (K.encode raw))
    (singleton_root_request declarations after (map_names f (K.encode raw)))) ->
  singleton_request_insertion context_insert (map_names f)
    (singleton_receiver_request declarations universes before raw)
    (singleton_receiver_request declarations universes after (K.map_free f 0 raw)).
Proof.
  intro root. revert raw. fix IH 1. intro raw.
  destruct raw as [| | | | | | | |head args| | | |ci p receiver branches|pr receiver| | | | | | | |];
    cbn [K.map_free K.map_free_step singleton_receiver_request];
    try solve [apply root].
  - assert (arg_moves : forall raw, In raw args -> singleton_request_insertion context_insert
        (map_names f) (singleton_receiver_request declarations universes before raw)
        (singleton_receiver_request declarations universes after (K.map_free f 0 raw))).
    { induction args as [|arg tail tail_IH]; intros child member; [contradiction|].
      destruct member as [<-|member]; [apply IH|now apply tail_IH]. }
    pose proof (IH head) as head_moves.
    destruct head; cbn [K.map_free K.map_free_step];
      try solve [apply singleton_argument_request_insert; exact arg_moves].
    all: try lazymatch goal with
    | |- singleton_request_insertion _ _
        (singleton_argument_request _ (Ast.tFix ?defs ?index) ?args (fix_argument_index _ _)) _ =>
      assert (selector : fix_argument_index
        (map (TemplateBasicAst.map_def (K.map_free f 0)
          (K.map_free f (length defs + 0))) defs) index = fix_argument_index defs index)
        by (rewrite Nat.add_0_r; exact (fix_argument_index_map_free f defs index));
      rewrite selector;
      exact (singleton_argument_request_insert context_insert f
        (singleton_receiver_request declarations universes before)
        (singleton_receiver_request declarations universes after)
        (Ast.tFix defs index) args (fix_argument_index defs index) arg_moves)
    end.
    all: destruct args as [|arg args]; [apply root|].
    all: cbn [singleton_function]; try constructor.
    all: cbn [K.map_free K.map_free_step] in head_moves.
    all: apply singleton_request_insertion_rebuild; [|exact head_moves].
    all: intros next; apply map_names_mkApps.
  - destruct (relevant_case declarations ci); [|apply root].
    apply singleton_request_insertion_rebuild; [|apply IH].
    intro next. unfold map_names. cbn [K.syntax K.map_free K.map_free_step].
    now rewrite ?Nat.add_0_r.
  - apply singleton_request_insertion_rebuild; [|apply IH].
    reflexivity.
Qed.

Lemma prepare_singleton_request_insert declarations universes context_insert f before after rel raw :
  (forall raw, singleton_request_insertion context_insert (map_names f)
    (singleton_root_request declarations before (K.encode raw))
    (singleton_root_request declarations after (map_names f (K.encode raw)))) ->
  prepare_singleton_request declarations universes after rel (map_names f (K.encode raw)) =
    option_map (fun plan =>
      {| singleton_locals := context_insert plan.(singleton_locals);
         singleton_left := map_names f plan.(singleton_left);
         singleton_right := map_names f plan.(singleton_right);
         singleton_finish := fun _ => option_map (map_names f) (plan.(singleton_finish) tt) |})
      (prepare_singleton_request declarations universes before rel (K.encode raw)).
Proof.
  intro root. destruct rel; [|reflexivity].
  unfold prepare_singleton_request. cbn [map_names K.syntax].
  now destruct (singleton_receiver_request_insert declarations universes
    context_insert f before after raw root).
Qed.

Local Fixpoint scoped_telescope depth (fields : Ast.Env.context) : Prop :=
  match fields with
  | [] => True
  | declaration :: tail =>
    Ast.closedn (length tail + depth) declaration.(TemplateBasicAst.decl_type) = true /\
    (forall body, declaration.(TemplateBasicAst.decl_body) = Some body ->
      Ast.closedn (length tail + depth) body = true) /\
    scoped_telescope depth tail
  end.

Local Lemma map_closed_telescope f depth fields :
  scoped_telescope depth fields ->
  map_telescope f depth fields = fields.
Proof.
  induction fields as [|[name [body|] ty] fields IH]; [reflexivity| |].
  all: cbn [map_telescope scoped_telescope TemplateBasicAst.map_decl
    TemplateBasicAst.decl_type TemplateBasicAst.decl_body TemplateBasicAst.decl_name option_map].
  all: intros [ty_closed [body_closed tail]]; rewrite (IH tail).
  - change (TemplateBasicAst.mkdecl name
      (Some (K.map_free f (length fields + depth) body))
      (K.map_free f (length fields + depth) ty) :: fields =
      TemplateBasicAst.mkdecl name (Some body) ty :: fields).
    now rewrite (K.map_free_closed f _ _ ty_closed),
      (K.map_free_closed f _ _ (body_closed body eq_refl)).
  - change (TemplateBasicAst.mkdecl name None
      (K.map_free f (length fields + depth) ty) :: fields =
      TemplateBasicAst.mkdecl name None ty :: fields).
    now rewrite (K.map_free_closed f _ _ ty_closed).
Qed.

Lemma read_closed_telescope before after f depth fields :
  scoped_telescope depth fields ->
  read_telescope after depth fields = map_telescope f depth (read_telescope before depth fields).
Proof.
  intro scoped.
  assert (unchanged : forall size, read_telescope size depth fields = fields).
  { intro size. induction fields as [|[name [body|] ty] fields IH]; [reflexivity| |].
    all: cbn [read_telescope scoped_telescope TemplateBasicAst.map_decl
      TemplateBasicAst.decl_type TemplateBasicAst.decl_body TemplateBasicAst.decl_name option_map] in *.
    all: destruct scoped as [ty_closed [body_closed tail]]; rewrite (IH tail).
    all: unfold K.read_at, K.map_free_shared, syntax_equal; cbn [K.syntax].
    - change (TemplateBasicAst.mkdecl name
        (Some (K.map_free (K.name_index size) (length fields + depth) body))
        (K.map_free (K.name_index size) (length fields + depth) ty) :: fields =
        TemplateBasicAst.mkdecl name (Some body) ty :: fields).
      now rewrite (K.map_free_closed (K.name_index size) _ _ ty_closed),
        (K.map_free_closed (K.name_index size) _ _ (body_closed body eq_refl)).
    - change (TemplateBasicAst.mkdecl name None
        (K.map_free (K.name_index size) (length fields + depth) ty) :: fields =
        TemplateBasicAst.mkdecl name None ty :: fields).
      now rewrite (K.map_free_closed (K.name_index size) _ _ ty_closed). }
  rewrite !unchanged. symmetry. now apply map_closed_telescope.
Qed.

Local Lemma case_indices_map_free f before after md idecl inst params :
  let parameters := TemplateBasicAst.map_context (subst_instance inst) md.(Ast.Env.ind_params) in
  let indices := TemplateBasicAst.map_context (subst_instance inst) idecl.(Ast.Env.ind_indices) in
  read_telescope after 0 parameters = map_telescope f 0 (read_telescope before 0 parameters) ->
  read_telescope after (length parameters) indices =
    map_telescope f (length parameters) (read_telescope before (length parameters) indices) ->
  case_indices after md idecl inst (map (K.map_free f 0) params) =
    option_map (map_telescope f 0) (case_indices before md idecl inst params).
Proof.
  cbv zeta. intros parameter_metadata index_metadata.
  unfold case_indices. rewrite parameter_metadata, context_values_map_free.
  destruct (template_context_values _ params) as [values|] eqn:computed; [|reflexivity].
  pose proof (context_values_length _ _ _ computed) as count.
  rewrite read_telescope_length in count.
  change (length values = length (TemplateBasicAst.map_context (subst_instance inst)
    (Ast.Env.ind_params md))) in count.
  change (read_telescope after (length (TemplateBasicAst.map_context (subst_instance inst)
    (Ast.Env.ind_params md))) (TemplateBasicAst.map_context (subst_instance inst) (Ast.Env.ind_indices idecl)) =
    map_telescope f (length (TemplateBasicAst.map_context (subst_instance inst) (Ast.Env.ind_params md)))
      (read_telescope before (length (TemplateBasicAst.map_context (subst_instance inst)
        (Ast.Env.ind_params md))) (TemplateBasicAst.map_context (subst_instance inst) (Ast.Env.ind_indices idecl))))
    in index_metadata.
  rewrite <- count in index_metadata.
  cbn [option_map]. rewrite length_map, index_metadata.
  now rewrite map_telescope_subst.
Qed.

Local Lemma map_telescope_arguments f fields index depth :
  length fields + index <= depth ->
  template_context_arguments (map_telescope f 0 fields) index =
  map (K.map_free f depth) (template_context_arguments fields index).
Proof.
  induction fields as [|[name [body|] ty] fields IH] in index |- *;
    cbn [map_telescope map template_context_arguments TemplateBasicAst.map_decl
      TemplateBasicAst.decl_body]; intro scoped; try reflexivity.
  - apply IH. cbn [length] in scoped. lia.
  - rewrite map_app, <- IH by (cbn [length] in scoped; lia).
    cbn [map K.map_free K.map_free_step].
    rewrite (proj2 (Nat.ltb_lt index depth)) by (cbn [length] in scoped; lia).
    reflexivity.
Qed.

Local Lemma case_predicate_map_free f before after ci md idecl p :
  case_indices after md idecl p.(Ast.puinst) (map (K.map_free f 0) p.(Ast.pparams)) =
    option_map (map_telescope f 0) (case_indices before md idecl p.(Ast.puinst) p.(Ast.pparams)) ->
  case_predicate after ci md idecl (Ast.map_predicate_k id (K.map_free f) 0 p) =
    option_map (map_telescope f 0) (case_predicate before ci md idecl p).
Proof.
  intro indices. destruct p as [inst params names returns inversion].
  unfold case_predicate, Ast.map_predicate_k.
  cbn [Ast.puinst Ast.pparams Ast.pcontext] in indices |- *; unfold id.
  rewrite indices.
  destruct (case_indices before md idecl inst params) as [fields|]; [|reflexivity].
  destruct names as [|self names]; [reflexivity|].
  cbn [option_map]. rewrite map_telescope_names.
  destruct (template_context_names names fields) as [named|]; [|reflexivity].
  cbn [option_map map_telescope]. rewrite map_telescope_length, Nat.add_0_r.
  apply f_equal. apply f_equal2; [|reflexivity].
  change (Ast.Env.vass self (Ast.mkApps (Ast.tInd ci inst)
    (map (shared_lift0 (length named)) (map (K.map_free f 0) params) ++
      template_context_arguments (map_telescope f 0 named) 0)) =
    Ast.Env.vass self (K.map_free f (length named)
      (Ast.mkApps (Ast.tInd ci inst) (map (shared_lift0 (length named)) params ++
        template_context_arguments named 0)))).
  f_equal. rewrite map_free_mkApps, map_app.
  rewrite (map_telescope_arguments f named 0 (length named)) by lia.
  f_equal. rewrite !map_map. apply f_equal2; [|reflexivity].
  apply map_ext. intro raw.
  pose proof (map_free_lift f (length named) raw 0) as lifted.
  rewrite Nat.add_0_r in lifted. exact (eq_sym lifted).
Qed.

Local Lemma map_telescope_abstract f depth fields t :
  template_abstract (map_telescope f depth fields)
    (K.map_free f (length fields + depth) t) =
  K.map_free f depth (template_abstract fields t).
Proof.
  induction fields as [|[name [body|] ty] fields IH] in depth, t |- *; [reflexivity| |].
  all: cbn [map_telescope template_abstract TemplateBasicAst.map_decl
    TemplateBasicAst.decl_body TemplateBasicAst.decl_name TemplateBasicAst.decl_type option_map length].
  - exact (IH depth (Ast.tLetIn name body ty t)).
  - exact (IH depth (Ast.tLambda name ty t)).
Qed.

Local Lemma case_motive_map_free f before after ci md idecl p :
  case_predicate after ci md idecl (Ast.map_predicate_k id (K.map_free f) 0 p) =
    option_map (map_telescope f 0) (case_predicate before ci md idecl p) ->
  case_motive after ci md idecl (Ast.map_predicate_k id (K.map_free f) 0 p) =
    option_map (K.map_free f 0) (case_motive before ci md idecl p).
Proof.
  intro predicate_moves. unfold case_motive. rewrite predicate_moves.
  destruct (case_predicate before ci md idecl p) as [fields|] eqn:prepared;
    cbn [option_map Ast.map_predicate_k Ast.preturn]; [|reflexivity].
  unfold id.
  assert (count : length fields = length (Ast.pcontext p)).
  { unfold case_predicate in prepared.
    destruct (case_indices before md idecl (Ast.puinst p) (Ast.pparams p)); [|discriminate].
    destruct (Ast.pcontext p) as [|self names]; [discriminate|].
    destruct (template_context_names names c) as [indices|] eqn:named; [|discriminate].
    injection prepared as <-. cbn [length].
    now rewrite (proj1 (context_names_length _ _ _ named)). }
  rewrite <- count.
  pose proof (map_telescope_abstract f 0 fields (Ast.preturn p)) as moves.
  rewrite Nat.add_0_r in moves |- *.
  exact (f_equal Some moves).
Qed.

Local Lemma case_motive_application_map_free f before after ci md idecl p indices receiver :
  case_motive after ci md idecl (Ast.map_predicate_k id (K.map_free f) 0 p) =
    option_map (K.map_free f 0) (case_motive before ci md idecl p) ->
  case_motive_application after ci md idecl
    (Ast.map_predicate_k id (K.map_free f) 0 p)
    (map (K.map_free f 0) indices) (K.map_free f 0 receiver) =
  option_map (K.map_free f 0) (case_motive_application before ci md idecl p indices receiver).
Proof.
  intro motive. unfold case_motive_application. rewrite motive.
  destruct (case_motive before ci md idecl p); cbn [option_map]; [|reflexivity].
  now rewrite map_free_mkApps, map_app.
Qed.

Local Lemma case_branch_type_map_free f before after ci md idecl p cd index names :
  let inst := p.(Ast.puinst) in
  let params := p.(Ast.pparams) in
  let parameters := TemplateBasicAst.map_context (subst_instance inst) md.(Ast.Env.ind_params) in
  case_fields after ci.(ci_ind) inst md cd (map (K.map_free f 0) params) names =
    option_map (map_telescope f 0) (case_fields before ci.(ci_ind) inst md cd params names) ->
  read_telescope after 0 parameters = map_telescope f 0 (read_telescope before 0 parameters) ->
  case_motive after ci md idecl (Ast.map_predicate_k id (K.map_free f) 0 p) =
    option_map (K.map_free f 0) (case_motive before ci md idecl p) ->
  (forall value_count field_count raw, In raw cd.(Ast.Env.cstr_indices) ->
    (value_count = length parameters /\ field_count = length cd.(Ast.Env.cstr_args)) ->
    let index_term := shared_subst (template_inductive_subst ci.(ci_ind) inst md)
      (length md.(Ast.Env.ind_params) + field_count) (subst_instance inst raw) in
    K.map_free_shared (K.name_index after) (value_count + field_count) index_term =
    K.map_free f (value_count + field_count)
      (K.map_free_shared (K.name_index before) (value_count + field_count) index_term)) ->
  case_branch_type after ci md idecl (Ast.map_predicate_k id (K.map_free f) 0 p) cd index names =
    option_map (fun '(fields, ty) => (map_telescope f 0 fields, K.map_free f (length fields) ty))
      (case_branch_type before ci md idecl p cd index names).
Proof.
  cbv zeta.
  intros fields_move parameter_metadata motive_move index_metadata.
  unfold case_branch_type. rewrite motive_move.
  cbn [Ast.map_predicate_k Ast.puinst Ast.pparams]. unfold id.
  rewrite fields_move, parameter_metadata, context_values_map_free.
  destruct (case_fields before ci.(ci_ind) (Ast.puinst p) md cd (Ast.pparams p) names) as [fields|] eqn:computed_fields; [|reflexivity].
  destruct (template_context_values _ (Ast.pparams p)) as [values|] eqn:computed_values; [|reflexivity].
  destruct (case_motive before ci md idecl p) as [motive|]; [|reflexivity].
  cbn [option_map]. rewrite map_telescope_length, length_map.
  repeat rewrite map_free_mkApps.
  rewrite map_app. cbn [map].
  replace (K.map_free f (length fields) (shared_lift (length fields) 0 motive))
    with (shared_lift (length fields) 0 (K.map_free f 0 motive)).
  2: { pose proof (map_free_lift f (length fields) motive 0) as same.
       now rewrite Nat.add_0_r in same. }
  f_equal. f_equal.
  apply f_equal2.
  - reflexivity.
  - apply f_equal2.
    + rewrite ?map_map. apply map_ext_in. intros raw member.
      assert (values_count : length values = length (TemplateBasicAst.map_context (subst_instance (Ast.puinst p)) (Ast.Env.ind_params md))).
      { pose proof (context_values_length _ _ _ computed_values) as count.
        now rewrite read_telescope_length in count. }
      assert (fields_count : length fields = length (Ast.Env.cstr_args cd)).
      { unfold case_fields in computed_fields. rewrite computed_values in computed_fields.
        apply context_names_length in computed_fields as [_ count].
        assert (length_substituted : forall vs depth (ctx : Ast.Env.context),
          length (template_subst_context vs depth ctx) = length ctx).
        { intros vs depth ctx. induction ctx; cbn [template_subst_context length]; congruence. }
        rewrite count, length_substituted, read_telescope_length, length_substituted.
        apply length_map. }
      rewrite index_metadata by (first [exact member | now split]).
      unfold shared_subst, syntax_equal. symmetry. apply map_free_subst.
    + f_equal. rewrite map_free_mkApps, map_app.
      rewrite (map_telescope_arguments f fields 0 (length fields)) by lia.
      f_equal. rewrite !map_map. apply f_equal2; [|reflexivity].
      apply map_ext. intro raw.
      pose proof (map_free_lift f (length fields) raw 0) as same.
      rewrite Nat.add_0_r in same. exact (eq_sym same).
Qed.

Local Lemma singleton_guard_map_free f before after ci md idecl p receiver cd br :
  (forall indices, case_motive_application after ci md idecl
    (Ast.map_predicate_k id (K.map_free f) 0 p)
    (map (K.map_free f 0) indices) (K.map_free f 0 receiver) =
    option_map (K.map_free f 0) (case_motive_application before ci md idecl p indices receiver)) ->
  case_branch_type after ci md idecl (Ast.map_predicate_k id (K.map_free f) 0 p) cd 0 (Ast.bcontext br) =
    option_map (fun '(fields, ty) => (map_telescope f 0 fields, K.map_free f (length fields) ty))
      (case_branch_type before ci md idecl p cd 0 (Ast.bcontext br)) ->
  singleton_guard after ci md idecl (Ast.map_predicate_k id (K.map_free f) 0 p)
    (K.map_free f 0 receiver) cd (Ast.map_branch (K.map_free f (length (Ast.bcontext br))) br) =
  option_map (fun '(fields, lhs, rhs) =>
    (map_telescope f 0 fields,
      K.map_free f (length fields) lhs, K.map_free f (length fields) rhs))
    (singleton_guard before ci md idecl p receiver cd br).
Proof.
  intros motive branch.
  unfold singleton_guard.
  change (Ast.pinvert (Ast.map_predicate_k id (K.map_free f) 0 p))
    with (option_map (map (K.map_free f 0)) (Ast.pinvert p)).
  destruct (Ast.pinvert p) as [indices|]; [|reflexivity].
  cbn [option_map Ast.map_branch Ast.bcontext].
  rewrite motive, branch.
  destruct (case_motive_application before ci md idecl p indices receiver) as [result|]; [|reflexivity].
  destruct (case_branch_type before ci md idecl p cd 0 (Ast.bcontext br)) as [[fields ty]|]; [|reflexivity].
  cbn [option_map]. rewrite map_telescope_length.
  pose proof (map_free_lift f (length fields) result 0) as same.
  rewrite Nat.add_0_r in same.
  unfold shared_lift0, shared_lift, syntax_equal. now rewrite same.
Qed.

Local Lemma map_telescope_assumptions f depth fields :
  template_assumptions (map_telescope f depth fields) = template_assumptions fields.
Proof.
  induction fields as [|[na [value|] ty] fields IH];
    cbn [map_telescope template_assumptions TemplateBasicAst.map_decl
      TemplateBasicAst.decl_body option_map]; now rewrite ?IH.
Qed.

Local Lemma map_extended_subst f fields index :
  template_extended_subst (map_telescope f 0 fields) index =
  map (K.map_free f (template_assumptions fields + index))
    (template_extended_subst fields index).
Proof.
  induction fields as [|[na [value|] ty] fields IH] in index |- *; [reflexivity| |].
  all: cbn [map_telescope template_extended_subst map template_assumptions
    TemplateBasicAst.map_decl TemplateBasicAst.decl_body option_map].
  - rewrite IH, length_map, extended_subst_length, map_telescope_assumptions.
    f_equal.
    unfold shared_subst0, shared_subst, shared_lift, K.read_at, K.map_free_shared, syntax_equal.
    cbn [K.syntax].
    pose proof (map_free_subst_under f
      (template_extended_subst fields index)
      (Ast.lift (template_assumptions fields + index) (length fields) value)
      (template_assumptions fields + index) 0) as substitution.
    cbn [Nat.add] in substitution.
    rewrite extended_subst_length in substitution.
    replace (length fields + (template_assumptions fields + index))
      with ((template_assumptions fields + index) + length fields)
      in substitution by lia.
    rewrite map_free_lift in substitution.
    now rewrite Nat.add_0_r.
  - rewrite IH. cbn [K.map_free K.map_free_step].
    rewrite (proj2 (Nat.ltb_lt index (S (template_assumptions fields) + index))) by lia.
    f_equal. replace (template_assumptions fields + S index)
      with (S (template_assumptions fields) + index) by lia.
    reflexivity.
Qed.

Local Lemma map_expand_lets f fields raw :
  template_expand_lets (map_telescope f 0 fields)
    (K.map_free f (length fields) raw) =
  K.map_free f (template_assumptions fields)
    (template_expand_lets fields raw).
Proof.
  unfold template_expand_lets.
  rewrite map_extended_subst, map_telescope_length, map_telescope_assumptions, Nat.add_0_r.
  unfold shared_subst0, shared_subst, shared_lift, syntax_equal.
  pose proof (map_free_subst_under f (template_extended_subst fields 0)
    (Ast.lift (template_assumptions fields) (length fields) raw)
    (template_assumptions fields) 0) as substitution.
  cbn [Nat.add] in substitution. rewrite extended_subst_length in substitution.
  rewrite (Nat.add_comm (length fields)) in substitution.
  now rewrite map_free_lift in substitution.
Qed.

Local Lemma map_make_projections f ci p receiver names count fields :
  count = length names -> length fields <= count ->
  template_make_projections ci (Ast.map_predicate_k id (K.map_free f) 0 p)
    (K.map_free f 0 receiver) names count (map_telescope f 0 fields) =
  map (K.map_free f 0) (template_make_projections ci p receiver names count fields).
Proof.
  intros names_count fits.
  induction fields as [|[na [value|] ty] fields IH]; [reflexivity| |].
  all: cbn [map_telescope template_make_projections TemplateBasicAst.map_decl
    TemplateBasicAst.decl_body TemplateBasicAst.decl_type option_map] in *.
  all: rewrite ?map_telescope_length, ?Nat.add_0_r, IH by (cbn [length] in fits; lia).
  - reflexivity.
  - rewrite map_expand_lets.
    cbn [map K.map_free K.map_free_step].
    unfold Ast.map_predicate_k, Ast.map_predicate, Ast.map_branch, id.
    cbn [Ast.pcontext Ast.pparams Ast.puinst Ast.preturn Ast.pinvert Ast.bcontext Ast.bbody
      K.map_free K.map_free_step].
    cbn [length].
    match goal with
    | |- context [Nat.ltb ?selected ?depth] =>
      rewrite (proj2 (Nat.ltb_lt selected depth) ltac:(cbn [length] in fits; lia))
    end.
    f_equal. f_equal. f_equal.
    unfold shared_lift0, shared_lift, shared_subst0, shared_subst, syntax_equal.
    pose proof (map_free_lift f (length (Ast.pcontext p))
      (Ast.subst0 (template_make_projections ci p receiver names count fields)
        (template_expand_lets fields ty)) 0) as lift.
    rewrite Nat.add_0_r in lift.
    rewrite Nat.add_0_r, lift.
    f_equal.
    symmetry.
    rewrite map_free_subst.
    now rewrite make_projections_length, Nat.add_0_r.
Qed.

Local Lemma singleton_reduct_map_free f ci p receiver cd br fields :
  length fields = length (Ast.bcontext br) ->
  length fields = length cd.(Ast.Env.cstr_args) ->
  singleton_reduct ci (Ast.map_predicate_k id (K.map_free f) 0 p)
    (K.map_free f 0 receiver) cd
    (Ast.map_branch (K.map_free f (length (Ast.bcontext br))) br)
    (map_telescope f 0 fields) =
  option_map (map_names f) (singleton_reduct ci p receiver cd br fields).
Proof.
  intros branch_count ctor_count; unfold singleton_reduct.
  rewrite map_telescope_length.
  rewrite (map_make_projections f ci p receiver
    (map TemplateBasicAst.decl_name cd.(Ast.Env.cstr_args)) (length fields) fields).
  2: now rewrite length_map.
  2: reflexivity.
  rewrite <- map_rev, context_values_map_free.
  destruct (template_context_values fields _) as [values|] eqn:computed; [|reflexivity].
  cbn [option_map Ast.map_branch Ast.bbody]. rewrite map_map.
  pose proof (context_values_length _ _ _ computed) as count.
  rewrite <- branch_count, <- count.
  exact (f_equal Some (instantiate_map_free f values (Ast.bbody br))).
Qed.

Local Lemma singleton_guard_field_count size ci md body p receiver cd br fields lhs rhs :
  singleton_guard size ci md body p receiver cd br = Some (fields, lhs, rhs) ->
  length fields = length (Ast.bcontext br) /\
  length fields = length (Ast.Env.cstr_args cd).
Proof.
  unfold singleton_guard. destruct (Ast.pinvert p) as [indices|]; [|discriminate].
  destruct (case_motive_application size ci md body p indices receiver); [|discriminate].
  unfold case_branch_type.
  destruct (case_fields size ci.(ci_ind) p.(Ast.puinst) md cd p.(Ast.pparams) br.(Ast.bcontext))
    as [picked|] eqn:declared; [|discriminate].
  destruct (template_context_values _ p.(Ast.pparams)); [|discriminate].
  destruct (case_motive size ci md body p); [|discriminate].
  intros same. injection same as <- _ _.
  unfold case_fields in declared.
  destruct (template_context_values _ p.(Ast.pparams)); [|discriminate].
  apply context_names_length in declared as [names types].
  split; [exact names|].
  assert (length_substituted : forall values depth (ctx : Ast.Env.context),
    length (template_subst_context values depth ctx) = length ctx).
  { intros values depth ctx. induction ctx; cbn [template_subst_context length]; congruence. }
  rewrite types, length_substituted, read_telescope_length, length_substituted.
  apply length_map.
Qed.

Definition singleton_metadata_scoped declarations : Prop :=
  forall ind md idecl cd inst,
    template_inductive declarations ind = Some (md, idecl) ->
    idecl.(Ast.Env.ind_ctors) = [cd] ->
    let parameters := TemplateBasicAst.map_context (subst_instance inst) md.(Ast.Env.ind_params) in
    let indices := TemplateBasicAst.map_context (subst_instance inst) idecl.(Ast.Env.ind_indices) in
    let fields := template_subst_context (template_inductive_subst ind inst md)
      (length md.(Ast.Env.ind_params))
      (TemplateBasicAst.map_context (subst_instance inst) cd.(Ast.Env.cstr_args)) in
    scoped_telescope 0 parameters /\
    scoped_telescope (length parameters) indices /\
    scoped_telescope (length parameters) fields /\
    (forall raw, In raw cd.(Ast.Env.cstr_indices) ->
      Ast.closedn (length parameters + length cd.(Ast.Env.cstr_args))
        (shared_subst (template_inductive_subst ind inst md)
          (length md.(Ast.Env.ind_params) + length cd.(Ast.Env.cstr_args))
          (subst_instance inst raw)) = true).

Local Lemma scoped_singleton_guard_insert declarations before after f ci md idecl p receiver cd br :
  singleton_metadata_scoped declarations ->
  template_inductive declarations ci.(ci_ind) = Some (md, idecl) ->
  idecl.(Ast.Env.ind_ctors) = [cd] ->
  singleton_guard after ci md idecl (Ast.map_predicate_k id (K.map_free f) 0 p)
    (K.map_free f 0 receiver) cd (Ast.map_branch (K.map_free f (length (Ast.bcontext br))) br) =
  option_map (fun '(fields, lhs, rhs) =>
    (map_telescope f 0 fields, K.map_free f (length fields) lhs, K.map_free f (length fields) rhs))
    (singleton_guard before ci md idecl p receiver cd br).
Proof.
  intros scoped declared only.
  destruct (scoped _ _ _ _ p.(Ast.puinst) declared only) as
    [parameters [indices [fields constructor_indices]]].
  assert (motive : case_motive after ci md idecl (Ast.map_predicate_k id (K.map_free f) 0 p) =
    option_map (K.map_free f 0) (case_motive before ci md idecl p)).
  { apply case_motive_map_free, case_predicate_map_free, case_indices_map_free;
      now apply read_closed_telescope. }
  apply singleton_guard_map_free.
  - intros index_terms. now apply case_motive_application_map_free.
  - apply case_branch_type_map_free.
    + apply case_fields_map_free; now apply read_closed_telescope.
    + now apply read_closed_telescope.
    + exact motive.
    + intros value_count field_count raw member counts.
      cbv zeta.
      destruct counts as [values_count fields_count].
      rewrite values_count, fields_count.
      unfold K.map_free_shared, syntax_equal.
      rewrite (K.map_free_closed (K.name_index before) _ _ (constructor_indices raw member)).
      rewrite (K.map_free_closed (K.name_index after) _ _ (constructor_indices raw member)).
      symmetry. exact (K.map_free_closed f _ _ (constructor_indices raw member)).
Qed.

Lemma prepare_scoped_singleton_insert declarations universes prefix extra opened rel raw :
  let before := opened ++ prefix in
  let cutoff := length prefix in
  let amount := length extra in
  let shift := K.weaken cutoff amount in
  let insert := fun locals => map (TemplateBasicAst.map_decl shift)
      (firstn (length locals - cutoff) locals) ++ extra ++ skipn (length locals - cutoff) locals in
  let after := map (TemplateBasicAst.map_decl shift) opened ++ extra ++ prefix in
  singleton_metadata_scoped declarations ->
  prepare_singleton_request declarations universes after rel (shift (K.encode raw)) =
    option_map (fun plan =>
      {| singleton_locals := insert plan.(singleton_locals);
         singleton_left := shift plan.(singleton_left);
         singleton_right := shift plan.(singleton_right);
         singleton_finish := fun _ => option_map shift (plan.(singleton_finish) tt) |})
      (prepare_singleton_request declarations universes before rel (K.encode raw)).
Proof.
  cbv zeta. intros scoped.
  apply (prepare_singleton_request_insert declarations universes _
    (K.weaken_name (length prefix) (length extra))).
  intro subject. apply singleton_root_request_insert.
  - intros. now apply (scoped_singleton_guard_insert declarations).
  - intros ci p receiver md idecl cd br fields lhs rhs prepared.
    apply singleton_guard_field_count in prepared as [branches constructor].
    now apply singleton_reduct_map_free.
Qed.

Local Lemma scoped_trans_local depth (fields : context) :
  closedn_ctx depth fields = true ->
  scoped_telescope depth (trans_local fields).
Proof.
  induction fields as [|[name [body|] s ty] fields IH]; [exact (fun _ => I)| |].
  all: rewrite PCUICClosed.closedn_ctx_cons; intro scoped.
  all: apply Bool.andb_true_iff in scoped as [tail head].
  all: cbn [trans_local map trans_decl scoped_telescope TemplateBasicAst.decl_type
    TemplateBasicAst.decl_body option_map].
  all: rewrite trans_local_length.
  all: cbn [closed_decl test_decl decl_type decl_body] in head.
  - apply Bool.andb_true_iff in head as [body_scope ty_scope].
    split; [apply nested_trans_closed; now rewrite Nat.add_comm|].
    split; [intros raw [= <-]; apply nested_trans_closed; now rewrite Nat.add_comm|now apply IH].
  - split; [apply nested_trans_closed; now rewrite Nat.add_comm|].
    split; [intros raw impossible; discriminate|now apply IH].
Qed.

Lemma inductive_translated_lookup source declarations ind rawmd rawid :
  trans_global_decls source = Some declarations ->
  template_inductive declarations ind = Some (rawmd, rawid) ->
  {md : mutual_inductive_body & {idecl : one_inductive_body &
    lookup_global source ind.(inductive_mind) = Some (InductiveDecl md) /\
    nth_error md.(ind_bodies) ind.(inductive_ind) = Some idecl /\
    trans_minductive_body ind.(inductive_mind) md = Some rawmd /\
    trans_one_ind_body ind.(inductive_mind) (length md.(ind_bodies))
      (length md.(ind_params)) (Instance.of_level_instance (abstract_instance md.(ind_universes)))
      idecl = Some rawid}}.
Proof.
  intros translated looked.
  unfold template_inductive in looked.
  rewrite (template_lookup_translated _ _ _ translated) in looked.
  destruct (lookup_global source (inductive_mind ind)) as [[constant|md]|] eqn:block_lookup;
    try discriminate.
  cbn [trans_global_decl option_map] in looked.
  destruct (trans_minductive_body (inductive_mind ind) md) as [block|] eqn:block_translation;
    [|discriminate].
  cbn [option_map] in looked.
  destruct (nth_error (Ast.Env.ind_bodies block) (inductive_ind ind)) as [body|] eqn:body_lookup;
    [|discriminate].
  injection looked as <- <-.
  assert (translated_bodies : map_option_out (map
    (trans_one_ind_body (inductive_mind ind) (length md.(ind_bodies))
      (length md.(ind_params)) (Instance.of_level_instance (abstract_instance md.(ind_universes))))
    md.(ind_bodies)) = Some block.(Ast.Env.ind_bodies)).
  { unfold trans_minductive_body in block_translation.
    destruct (map_option_out _) as [bodies|]; [|discriminate].
    now inversion block_translation. }
  assert (body_index : inductive_ind ind < length md.(ind_bodies)).
  { rewrite <- (template_translated_block_length _ _ _ block_translation).
    apply (proj1 (nth_error_Some _ _)). congruence. }
  destruct (nth_error md.(ind_bodies) (inductive_ind ind)) as [idecl|] eqn:found;
    [|apply nth_error_None in found; lia].
  destruct (template_translated_nth _ _ _ _ _ translated_bodies found)
    as [erased [erased_lookup erase]].
  rewrite body_lookup in erased_lookup. injection erased_lookup as <-.
  exists md, idecl. repeat split; assumption.
Qed.

Lemma constructor_translated_lookup source declarations ind rawmd rawid k rawcd :
  trans_global_decls source = Some declarations ->
  template_inductive declarations ind = Some (rawmd, rawid) ->
  nth_error rawid.(Ast.Env.ind_ctors) k = Some rawcd ->
  {md : mutual_inductive_body & {idecl : one_inductive_body & {cd : constructor_body &
    lookup_global source ind.(inductive_mind) = Some (InductiveDecl md) /\
    nth_error md.(ind_bodies) ind.(inductive_ind) = Some idecl /\
    nth_error idecl.(ind_ctors) k = Some cd /\
    trans_minductive_body ind.(inductive_mind) md = Some rawmd /\
    trans_one_ind_body ind.(inductive_mind) (length md.(ind_bodies))
      (length md.(ind_params)) (Instance.of_level_instance (abstract_instance md.(ind_universes)))
      idecl = Some rawid /\
    rawcd = trans_constructor_body ind.(inductive_mind) (length md.(ind_bodies))
      (length md.(ind_params)) (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd}}}.
Proof.
  intros translated looked ctors.
  destruct (inductive_translated_lookup _ _ _ _ _ translated looked)
    as (md & idecl & block_lookup & found & block_translation & erase).
  pose proof (template_translated_inductive_constructors _ _ _ _ _ _ erase) as constructors.
  rewrite constructors, nth_error_map in ctors.
  destruct (nth_error idecl.(ind_ctors) k) as [cd|] eqn:constructor_lookup; [|discriminate].
  cbn [option_map] in ctors. injection ctors as erased_constructor. subst rawcd.
  exists md, idecl, cd. repeat split; assumption || reflexivity.
Qed.

Local Lemma singleton_translated_lookup source declarations ind rawmd rawid rawcd :
  trans_global_decls source = Some declarations ->
  template_inductive declarations ind = Some (rawmd, rawid) ->
  rawid.(Ast.Env.ind_ctors) = [rawcd] ->
  {md : mutual_inductive_body & {idecl : one_inductive_body & {cd : constructor_body &
    lookup_global source ind.(inductive_mind) = Some (InductiveDecl md) /\
    nth_error md.(ind_bodies) ind.(inductive_ind) = Some idecl /\
    nth_error idecl.(ind_ctors) 0 = Some cd /\
    trans_minductive_body ind.(inductive_mind) md = Some rawmd /\
    trans_one_ind_body ind.(inductive_mind) (length md.(ind_bodies))
      (length md.(ind_params)) (Instance.of_level_instance (abstract_instance md.(ind_universes)))
      idecl = Some rawid /\
    rawcd = trans_constructor_body ind.(inductive_mind) (length md.(ind_bodies))
      (length md.(ind_params)) (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd}}}.
Proof.
  intros translated looked ctors.
  apply (constructor_translated_lookup source declarations ind rawmd rawid 0 rawcd translated looked).
  now rewrite ctors.
Qed.

Local Lemma retained_forallb_eq {A : Type} (f g : A -> bool) values :
  All (fun value => f value = g value) values ->
  forallb f values = forallb g values.
Proof.
  intro values_eq. induction values_eq; cbn [forallb]; congruence.
Qed.

Local Lemma closed_named_map_eq {A : Type} (f g : A -> Ast.term) depth values :
  All (fun value => Ast.closedn depth (f value) = Ast.closedn depth (g value)) values ->
  forallb (Ast.closedn depth) (map f values) = forallb (Ast.closedn depth) (map g values).
Proof.
  rewrite !forallb_map. apply retained_forallb_eq.
Qed.

Local Lemma closed_mkapps depth h args :
  Ast.closedn depth (Ast.mkApps h args) =
  (Ast.closedn depth h && forallb (Ast.closedn depth) args).
Proof.
  destruct args as [|a args].
  - cbn [Ast.mkApps forallb]. now rewrite andb_true_r.
  - destruct h; cbn [Ast.mkApps Ast.closedn]; try reflexivity.
    now rewrite forallb_app, andb_assoc.
Qed.

Local Lemma closed_named_block_instance kn count depth check u1 u2 raw :
  Ast.closedn check (TemplateIndCheck.name_inductive_block kn count depth u1 raw) =
  Ast.closedn check (TemplateIndCheck.name_inductive_block kn count depth u2 raw).
Proof.
  induction raw in depth, check |- * using TemplateSyntaxEquality.term_forall_list_rect;
    cbn [TemplateIndCheck.name_inductive_block Ast.closedn]; try reflexivity.
  - now destruct (n <? depth), (n <? depth + count).
  - apply closed_named_map_eq. eapply All_impl; [eassumption|]. intros x hx. apply hx.
  - rewrite IHraw1, IHraw2. reflexivity.
  - rewrite IHraw1, IHraw2. reflexivity.
  - rewrite IHraw1, IHraw2. reflexivity.
  - rewrite IHraw1, IHraw2, IHraw3. reflexivity.
  - rewrite !closed_mkapps, IHraw. f_equal.
    apply closed_named_map_eq. eapply All_impl; [eassumption|]. intros x hx. apply hx.
  - unfold Ast.tCasePredProp in *.
    match goal with
    | H : prod _ _ |- _ => destruct H as [params [body indices]]
    end.
    unfold Ast.test_predicate, Ast.test_branches_k, Ast.test_branch.
    cbn [Ast.pcontext Ast.pparams Ast.preturn Ast.pinvert Ast.puinst Ast.bcontext Ast.bbody].
    fold @List.forallb. rewrite body, IHraw.
    cbn [andb].
    set (begin1 := TemplateIndCheck.name_inductive_block kn count depth u1) in *.
    set (begin2 := TemplateIndCheck.name_inductive_block kn count depth u2) in *.
    set (motive := Ast.closedn (length (Ast.pcontext p0) + check)
      (TemplateIndCheck.name_inductive_block kn count (length (Ast.pcontext p0) + depth) u2 (Ast.preturn p0))) in *.
    set (scrutinee := Ast.closedn check (begin2 raw)) in *.
    set (branch1 := fun br : Ast.branch Ast.term => Ast.mk_branch (Ast.bcontext br)
      (TemplateIndCheck.name_inductive_block kn count (length (Ast.bcontext br) + depth) u1 (Ast.bbody br))) in *.
    set (branch2 := fun br : Ast.branch Ast.term => Ast.mk_branch (Ast.bcontext br)
      (TemplateIndCheck.name_inductive_block kn count (length (Ast.bcontext br) + depth) u2 (Ast.bbody br))) in *.
    set (closed_branch := fun br : Ast.branch Ast.term =>
      Ast.closedn (length (Ast.bcontext br) + check) (Ast.bbody br)).
    change (
      (List.forallb (Ast.closedn check) (map begin1 (Ast.pparams p0)) && motive &&
       option_default (List.forallb (Ast.closedn check)) (option_map (map begin1) (Ast.pinvert p0)) true) &&
      scrutinee && List.forallb closed_branch (map branch1 l) =
      (List.forallb (Ast.closedn check) (map begin2 (Ast.pparams p0)) && motive &&
       option_default (List.forallb (Ast.closedn check)) (option_map (map begin2) (Ast.pinvert p0)) true) &&
      scrutinee && List.forallb closed_branch (map branch2 l)).
    assert (params_eq : List.forallb (Ast.closedn check) (map begin1 (Ast.pparams p0)) =
      List.forallb (Ast.closedn check) (map begin2 (Ast.pparams p0))).
    { apply closed_named_map_eq. eapply All_impl; [exact params|]. intros x hx. apply hx. }
    rewrite params_eq.
    assert (indices_eq : option_default (List.forallb (Ast.closedn check))
      (option_map (map begin1) (Ast.pinvert p0)) true =
      option_default (List.forallb (Ast.closedn check))
        (option_map (map begin2) (Ast.pinvert p0)) true).
    { destruct (Ast.pinvert p0); cbn [option_map option_default] in *; [|reflexivity].
      apply closed_named_map_eq. eapply All_impl; [exact indices|]. intros x hx. apply hx. }
    rewrite indices_eq. f_equal.
    rewrite !forallb_map. apply retained_forallb_eq. unfold TemplateSyntaxEquality.tCaseBrsType in *.
    eapply All_impl; [eassumption|]. intros br IH. apply IH.
  - apply IHraw.
  - rewrite !length_map, !forallb_map.
    apply retained_forallb_eq.
    unfold TemplateSyntaxEquality.tFixType in *.
    eapply All_impl; [eassumption|]. intros d [domain body].
    destruct d; cbn [TemplateBasicAst.map_def TB.test_def TB.dtype TB.dbody] in *.
    change (
      (Ast.closedn check (TemplateIndCheck.name_inductive_block kn count depth u1 dtype) &&
       Ast.closedn (length m + check)
         (TemplateIndCheck.name_inductive_block kn count (length m + depth) u1 dbody)) =
      (Ast.closedn check (TemplateIndCheck.name_inductive_block kn count depth u2 dtype) &&
       Ast.closedn (length m + check)
         (TemplateIndCheck.name_inductive_block kn count (length m + depth) u2 dbody))).
    now rewrite domain, body.
  - rewrite !length_map, !forallb_map.
    apply retained_forallb_eq.
    unfold TemplateSyntaxEquality.tFixType in *.
    eapply All_impl; [eassumption|]. intros d [domain body].
    destruct d; cbn [TemplateBasicAst.map_def TB.test_def TB.dtype TB.dbody] in *.
    change (
      (Ast.closedn check (TemplateIndCheck.name_inductive_block kn count depth u1 dtype) &&
       Ast.closedn (length m + check)
         (TemplateIndCheck.name_inductive_block kn count (length m + depth) u1 dbody)) =
      (Ast.closedn check (TemplateIndCheck.name_inductive_block kn count depth u2 dtype) &&
       Ast.closedn (length m + check)
         (TemplateIndCheck.name_inductive_block kn count (length m + depth) u2 dbody))).
    now rewrite domain, body.
  - rewrite IHraw1, IHraw2. do 2 f_equal.
    apply closed_named_map_eq. eapply All_impl; [eassumption|]. intros x hx. apply hx.
  - apply IHraw.
Qed.

Local Lemma name_block_cons kn count base inst decl fields :
  TemplateIndCheck.name_block_context kn count base inst (decl :: fields) =
    TemplateBasicAst.map_decl
      (TemplateIndCheck.name_inductive_block kn count (base + length fields) inst) decl ::
    TemplateIndCheck.name_block_context kn count base inst fields.
Proof.
  unfold TemplateIndCheck.name_block_context.
  rewrite MRList.mapi_cons. cbn [length Nat.pred Nat.sub].
  f_equal.
  - now rewrite Nat.sub_0_r.
  - apply MRList.mapi_ext. intros i d. f_equal. f_equal. lia.
Qed.

Local Lemma named_block_length kn count base inst fields :
  length (TemplateIndCheck.name_block_context kn count base inst fields) = length fields.
Proof.
  unfold TemplateIndCheck.name_block_context. apply MRList.mapi_length.
Qed.

Local Lemma named_telescope_scope kn count base depth u1 u2 fields :
  scoped_telescope depth (TemplateIndCheck.name_block_context kn count base u1 fields) ->
  scoped_telescope depth (TemplateIndCheck.name_block_context kn count base u2 fields).
Proof.
  induction fields as [|[name [body|] ty] fields IH]; [exact (fun _ => I)| |].
  all: rewrite !name_block_cons.
  all: cbn [scoped_telescope TemplateBasicAst.map_decl TemplateBasicAst.decl_type
    TemplateBasicAst.decl_body option_map].
  all: rewrite !named_block_length.
  all: intros [ty_scope [body_scope tail]].
  all: split; [now rewrite <- (closed_named_block_instance kn count _ _ u1 u2 ty)|].
  all: split; [|now apply IH].
  - intros field [= <-].
    rewrite <- (closed_named_block_instance kn count _ _ u1 u2 body). now apply body_scope.
  - intros field impossible. discriminate.
Qed.

Lemma restored_constructor_index_scope ind inst md rawmd depth check term :
  trans_minductive_body ind.(inductive_mind) md = Some rawmd ->
  Ast.closedn check (trans (subst_instance inst term)) = true ->
  Ast.closedn check
  (shared_subst (template_inductive_subst ind inst rawmd) depth
    (subst_instance inst (abstract_inductive_block ind.(inductive_mind)
      (length md.(ind_bodies)) depth
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) (trans term)))) = true.
Proof.
  intros translated scoped.
  unfold shared_subst, syntax_equal, template_inductive_subst.
  fold (template_block_values ind.(inductive_mind) inst rawmd.(Ast.Env.ind_bodies)).
  rewrite template_subst_block, (template_translated_block_length _ _ _ translated).
  rewrite (closed_named_block_instance _ _ _ _ inst
    (subst_instance inst (Instance.of_level_instance (abstract_instance md.(ind_universes))))).
  rewrite <- template_name_block_instance, name_abstract_trans, <- trans_subst_instance.
  exact scoped.
Qed.

Lemma scoped_translated_constructor_metadata
  {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  ind k md idecl cd rawmd rawid inst
  (declared : declared_constructor Σ (ind, k) md idecl cd)
  (block : trans_minductive_body ind.(inductive_mind) md = Some rawmd)
  (translated : trans_one_ind_body ind.(inductive_mind) (length md.(ind_bodies))
    (length md.(ind_params)) (Instance.of_level_instance (abstract_instance md.(ind_universes))) idecl =
    Some rawid) :
  let rawcd := trans_constructor_body ind.(inductive_mind) (length md.(ind_bodies))
    (length md.(ind_params)) (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd in
  let parameters := TemplateBasicAst.map_context (subst_instance inst) rawmd.(Ast.Env.ind_params) in
  let indices := TemplateBasicAst.map_context (subst_instance inst) rawid.(Ast.Env.ind_indices) in
  let fields := template_subst_context (template_inductive_subst ind inst rawmd)
    (length rawmd.(Ast.Env.ind_params))
    (TemplateBasicAst.map_context (subst_instance inst) rawcd.(Ast.Env.cstr_args)) in
  scoped_telescope 0 parameters /\
  scoped_telescope (length parameters) indices /\
  scoped_telescope (length parameters) fields /\
  (forall raw, In raw rawcd.(Ast.Env.cstr_indices) ->
    Ast.closedn (length parameters + length rawcd.(Ast.Env.cstr_args))
      (shared_subst (template_inductive_subst ind inst rawmd)
        (length rawmd.(Ast.Env.ind_params) + length rawcd.(Ast.Env.cstr_args))
        (subst_instance inst raw)) = true).
Proof.
  cbv zeta.
  pose proof (template_translated_parameters _ _ _ block) as params.
  pose proof (template_translated_indices _ _ _ _ _ _ translated) as indices.
  assert (params_length : length (Ast.Env.ind_params rawmd) = length md.(ind_params))
    by now rewrite params, trans_local_length.
  assert (params_inst_length :
    length (TemplateBasicAst.map_context (subst_instance inst) (Ast.Env.ind_params rawmd)) =
    length md.(ind_params)) by (unfold TemplateBasicAst.map_context; now rewrite length_map).
  rewrite !params_inst_length, !params_length.
  pose proof (declared_inductive_closed_pars_indices (proj1 declared)) as telescope.
  rewrite PCUICClosed.closedn_ctx_app in telescope.
  apply Bool.andb_true_iff in telescope as [params_scope indices_scope].
  split.
  - rewrite params, <- trans_local_subst_instance.
    apply scoped_trans_local. now rewrite PCUICClosed.closedn_subst_instance_context.
  - split.
    + rewrite indices, <- trans_local_subst_instance.
      apply scoped_trans_local. rewrite PCUICClosed.closedn_subst_instance_context.
      exact indices_scope.
    + split.
      * unfold template_inductive_subst.
        fold (template_block_values ind.(inductive_mind) inst rawmd.(Ast.Env.ind_bodies)).
        rewrite template_subst_block_context, (template_translated_block_length _ _ _ block).
        eapply named_telescope_scope with
          (u1 := subst_instance inst (Instance.of_level_instance (abstract_instance md.(ind_universes)))).
        rewrite <- template_name_block_context_instance.
        destruct (translated_constructor_naming ind.(inductive_mind) (length md.(ind_bodies))
          (length md.(ind_params)) (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
          as [named _].
        rewrite named, <- trans_local_subst_instance.
        apply scoped_trans_local. rewrite PCUICClosed.closedn_subst_instance_context.
        exact (declared_constructor_closed_args declared).
      * intros raw member.
        cbn [trans_constructor_body Ast.Env.cstr_args Ast.Env.cstr_indices] in member |- *.
        unfold abstract_block_context. rewrite MRList.mapi_length, trans_local_length.
        apply in_map_iff in member as [source [<- member]].
        apply (restored_constructor_index_scope ind inst md rawmd _ _ source block).
        apply nested_trans_closed. rewrite PCUICClosed.closedn_subst_instance.
        pose proof (declared_constructor_closed_indices declared) as scoped.
        now apply forallb_forall with (x := source) in scoped.
Qed.

Lemma translated_singleton_metadata_scoped
  {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} (wfΣ : wf Σ) declarations :
  trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations ->
  singleton_metadata_scoped declarations.
Proof.
  intros global ind rawmd rawid rawcd inst found only.
  destruct (singleton_translated_lookup Σ.1.(PCUICEnvironment.declarations) declarations
    ind rawmd rawid rawcd global found only)
    as (md & idecl & cd & lookup & body_lookup & constructor & block & body & erased_constructor).
  subst rawcd.
  assert (declared : declared_constructor Σ (ind, 0) md idecl cd).
  { split; [split|].
    - apply lookup_global_Some_if_In. exact lookup.
    - exact body_lookup.
    - exact constructor. }
  exact (scoped_translated_constructor_metadata wfΣ
    ind 0 md idecl cd rawmd rawid inst declared block body).
Qed.

Lemma translated_case_metadata_scoped
  {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} (wfΣ : wf Σ) declarations :
  trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations ->
  forall f smaller larger ind inst md idecl index cd,
    template_inductive declarations ind = Some (md, idecl) ->
    nth_error idecl.(Ast.Env.ind_ctors) index = Some cd ->
    let parameters := TemplateBasicAst.map_context (subst_instance inst) md.(Ast.Env.ind_params) in
    let fields := template_subst_context (template_inductive_subst ind inst md)
      (length md.(Ast.Env.ind_params))
      (TemplateBasicAst.map_context (subst_instance inst) cd.(Ast.Env.cstr_args)) in
    read_telescope larger 0 parameters = map_telescope f 0 (read_telescope smaller 0 parameters) /\
    read_telescope larger (length parameters) fields =
      map_telescope f (length parameters) (read_telescope smaller (length parameters) fields).
Proof.
  intros global f smaller larger ind inst rawmd rawid k rawcd found only.
  destruct (constructor_translated_lookup Σ.1.(PCUICEnvironment.declarations) declarations
    ind rawmd rawid k rawcd global found only)
    as (md & idecl & cd & lookup & body_lookup & constructor & block & body & erased_constructor).
  subst rawcd.
  assert (declared : declared_constructor Σ (ind, k) md idecl cd).
  { split; [split|].
    - apply lookup_global_Some_if_In. exact lookup.
    - exact body_lookup.
    - exact constructor. }
  destruct (scoped_translated_constructor_metadata wfΣ
    ind k md idecl cd rawmd rawid inst declared block body)
    as (parameters_scope & _ & fields_scope & _).
  split; now apply read_closed_telescope.
Qed.

Local Lemma map_free_isApp f depth term :
  Ast.isApp (K.map_free f depth term) = Ast.isApp term.
Proof. destruct term; reflexivity. Qed.

Local Lemma step_spine_map_free f before after head args :
  after (K.map_free f 0 head) = option_map (map_names f) (before head) ->
  step_spine after (K.map_free f 0 head) (map (K.map_free f 0) args) =
  option_map (map_names f) (step_spine before head args).
Proof.
  intro step. destruct args as [|arg args]; [reflexivity|].
  unfold step_spine. cbn [map]. rewrite map_free_isApp.
  destruct (Ast.isApp head); [reflexivity|].
  rewrite step. destruct (before head) as [[result]|]; cbn [option_map map_names K.syntax];
    [|reflexivity].
  now rewrite <- map_names_mkApps.
Qed.

Local Lemma contract_root_map_free declarations unfolds before after f r raw :
  (forall kn u body, global_body declarations unfolds kn u = Some body ->
    Ast.closedn 0 body = true) ->
  (forall subject, contract_local after r (map_names f subject) =
    option_map (map_names f) (contract_local before r subject)) ->
  contract_root declarations unfolds after r (map_names f (K.encode raw)) =
    option_map (map_names f) (contract_root declarations unfolds before r (K.encode raw)).
Proof.
  intros closed local. unfold contract_root.
  rewrite contract_head_map_free, local.
  rewrite (contract_global_map_free declarations unfolds f (length before) (length after) r raw closed).
  destruct (contract_head r (K.encode raw)), (contract_local before r (K.encode raw)); reflexivity.
Qed.

Local Lemma head_step_map_free declarations universes unfolds before after f r raw :
  (forall subject, contract_redex declarations universes unfolds after Relevant (map_names f subject) =
    option_map (map_names f) (contract_redex declarations universes unfolds before Relevant subject)) ->
  head_step declarations universes unfolds after r (map_names f (K.encode raw)) =
    option_map (map_names f) (head_step declarations universes unfolds before r (K.encode raw)).
Proof.
  intro root. destruct r; [|reflexivity]. unfold head_step.
  change (step_receivers declarations universes unfolds after (K.map_free f 0 raw) =
    option_map (map_names f) (step_receivers declarations universes unfolds before raw)).
  assert (at_root : forall raw,
    contract_redex declarations universes unfolds after Relevant (K.encode (K.map_free f 0 raw)) =
    option_map (map_names f)
      (contract_redex declarations universes unfolds before Relevant (K.encode raw))).
  { exact (fun raw => root (K.encode raw)). }
  revert raw. fix IH 1. intro raw.
  destruct raw as [| | | | | | | |head args| | | |ci p receiver branches|pr receiver| | | | | | | |];
    cbn [K.map_free K.map_free_step step_receivers];
    lazymatch goal with
    | |- context [contract_redex _ _ _ before _ (K.encode ?subject)] =>
      let mapped := fresh "mapped" in
      pose proof (at_root subject) as mapped;
      cbn [K.map_free K.map_free_step] in mapped;
      rewrite mapped; clear mapped;
      destruct (contract_redex declarations universes unfolds before Relevant (K.encode subject))
    end; cbn [option_map]; try reflexivity.
  - pose proof (IH head) as head_step.
    destruct head; try (apply step_spine_map_free; exact head_step).
    all: cbn [K.map_free K.map_free_step].
    all: unfold step_fix_argument, step_quot_argument, step_selected_argument.
    all: rewrite ?Nat.add_0_r.
    all: try match goal with
    | |- context [fix_argument_index _ ?idx] =>
        match goal with
        | head_step : context [Ast.tFix ?defs idx] |- _ =>
            fold (map_block f defs); rewrite fix_argument_index_map_free
        end
    end.
    all: lazymatch goal with
      | |- context [match ?selected with Some _ => _ | None => _ end] =>
        destruct selected as [index|]; [|reflexivity]
      end.
    all: assert (selected_agrees :
      step_argument (step_receivers declarations universes unfolds after)
        (map (K.map_free f 0) args) index =
      option_map (map (K.map_free f 0))
        (step_argument (step_receivers declarations universes unfolds before) args index))
      by (revert index; induction args as [|arg args tail]; intros [|index];
          cbn [map step_argument option_map]; try reflexivity;
          [rewrite IH; destruct (step_receivers declarations universes unfolds before arg)
          |rewrite tail; destruct (step_argument _ _ index)]; reflexivity).
    all: rewrite selected_agrees;
      destruct (step_argument (step_receivers declarations universes unfolds before) args index);
      unfold map_names; cbn [option_map K.syntax K.map_free K.map_free_step];
      rewrite ?Nat.add_0_r; reflexivity.
  - destruct (relevant_case declarations ci); [|reflexivity].
    rewrite IH. destruct (step_receivers declarations universes unfolds before receiver);
      unfold map_names; reflexivity.
  - rewrite IH. destruct (step_receivers declarations universes unfolds before receiver);
      unfold map_names; reflexivity.
Qed.

Local Lemma contract_spine_map_free declarations unfolds before after f r raw :
  (forall raw, contract_root declarations unfolds after r (map_names f (K.encode raw)) =
    option_map (map_names f) (contract_root declarations unfolds before r (K.encode raw))) ->
  contract_spine declarations unfolds after r (map_names f (K.encode raw)) =
  option_map (map_names f) (contract_spine declarations unfolds before r (K.encode raw)).
Proof.
  intro root. destruct r; [|reflexivity].
  destruct raw as [| | | | | | | |head args| | | | | | | | | | | | |]; try reflexivity.
  change (step_spine (fun raw => contract_root declarations unfolds after Relevant (K.encode raw))
    (K.map_free f 0 head) (map (K.map_free f 0) args) =
    option_map (map_names f)
      (step_spine (fun raw => contract_root declarations unfolds before Relevant (K.encode raw))
        head args)).
  now apply step_spine_map_free.
Qed.

Local Lemma contract_quot_renames declarations universes f r raw :
  contract_quot declarations universes r (map_names f (K.encode raw)) =
  option_map (map_names f) (contract_quot declarations universes r (K.encode raw)).
Proof.
  rewrite contract_quot_map_free. destruct r; [|reflexivity].
  change (option_map (fun term => K.encode (K.map_free f 0 term))
    (raw_quot_contract declarations universes raw) =
    option_map (map_names f) (option_map K.encode (raw_quot_contract declarations universes raw))).
  now destruct (raw_quot_contract declarations universes raw).
Qed.

Local Lemma contract_redex_map_free declarations universes unfolds before after f r raw :
  (forall raw, contract_root declarations unfolds after r (map_names f (K.encode raw)) =
    option_map (map_names f) (contract_root declarations unfolds before r (K.encode raw))) ->
  (forall raw, contract_case declarations universes (length after) r
    (map_names f (K.encode raw)) = option_map (map_names f)
      (contract_case declarations universes (length before) r (K.encode raw))) ->
  contract_redex declarations universes unfolds after r (map_names f (K.encode raw)) =
  option_map (map_names f)
    (contract_redex declarations universes unfolds before r (K.encode raw)).
Proof.
  intros root cases. unfold contract_redex, contract_application.
  rewrite root, (contract_spine_map_free _ _ _ _ _ _ _ root),
    contract_fix_map_free, contract_quot_renames, cases.
  destruct (contract_root declarations unfolds before r (K.encode raw)),
    (contract_spine declarations unfolds before r (K.encode raw)),
    (contract_fix r (K.encode raw)),
    (contract_quot declarations universes r (K.encode raw)); reflexivity.
Qed.

Lemma reduce_head_map_free declarations universes unfolds before after f r subject endpoint :
  (forall subject, contract_redex declarations universes unfolds after Relevant (map_names f subject) =
    option_map (map_names f) (contract_redex declarations universes unfolds before Relevant subject)) ->
  reduce_head declarations universes unfolds before r subject ↦ endpoint ->
  reduce_head declarations universes unfolds after r (map_names f subject) ↦ map_names f endpoint.
Proof.
  intros root observed.
  pose proof (fun raw => head_step_map_free declarations universes unfolds before after f r raw root) as renamed.
  apply reduce_head_execution in observed. apply reduce_head_execution.
  induction observed as [[subject] stable|[subject] next endpoint advanced observed IH].
  - constructor. now rewrite renamed, stable.
  - eapply head_advance; [|exact IH]. now rewrite renamed, advanced.
Qed.

Lemma translated_constant_scope
  {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} (wfΣ : wf Σ) declarations kn rawcb inst :
  trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations ->
  template_lookup declarations kn = Some (Ast.Env.ConstantDecl rawcb) ->
  Ast.closedn 0 (subst_instance inst rawcb.(Ast.Env.cst_type)) = true /\
  (forall body, rawcb.(Ast.Env.cst_body) = Some body ->
    Ast.closedn 0 (subst_instance inst body) = true).
Proof.
  intros translated lookup.
  rewrite (template_lookup_translated _ _ _ translated) in lookup.
  destruct (lookup_global Σ.1.(PCUICEnvironment.declarations) kn) as [[cb|md]|] eqn:found;
    try discriminate.
  2: { cbn [trans_global_decl option_map] in lookup.
       destruct (trans_minductive_body kn md); discriminate. }
  cbn [trans_global_decl option_map] in lookup. injection lookup as <-.
  assert (declared : declared_constant Σ kn cb) by now apply lookup_global_Some_if_In.
  split.
  - change (Ast.closedn 0 (subst_instance inst (trans cb.(cst_type))) = true).
    rewrite <- trans_subst_instance. apply nested_trans_closed.
    rewrite PCUICClosed.closedn_subst_instance.
    exact (declared_constant_closed_type (wfΣ := wfΣ) declared).
  - intros body visible.
    change (option_map trans cb.(cst_body) = Some body) in visible.
    destruct cb.(cst_body) as [source|] eqn:defined; [|discriminate].
    cbn [option_map] in visible. injection visible as <-.
    rewrite <- trans_subst_instance. apply nested_trans_closed.
    rewrite PCUICClosed.closedn_subst_instance.
    exact (declared_constant_closed_body _ _ _ _ wfΣ declared defined).
Qed.


Section InsertionReplay.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (declarations : Ast.Env.global_declarations)
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (universes : template_universe_comparison) (unfolds : kername -> bool)
  (original : Ast.Env.context) (extra opened : K.context).

Local Abbreviation prefix := (K.read_context original).
Local Abbreviation shift := (K.weaken_name (length prefix) (length extra)).
Local Abbreviation insert := (K.insert_context prefix extra opened).
Local Abbreviation move := (map_names shift).

Hypothesis scoped : forall i d, nth_error original i = Some d ->
  Ast.closedn (length original - S i) (TemplateBasicAst.decl_type d) = true /\
  (forall b, TemplateBasicAst.decl_body d = Some b ->
    Ast.closedn (length original - S i) b = true).


Local Lemma inserted_redex subject :
  contract_redex declarations universes unfolds insert Relevant (move subject) =
  option_map move (contract_redex declarations universes unfolds (opened ++ prefix) Relevant subject).
Proof.
  destruct subject as [raw]. apply contract_redex_map_free.
  - intro subject_raw. apply contract_root_map_free.
    + intros kn inst body found.
      unfold global_body in found.
      destruct (unfolds kn); [|discriminate].
      destruct (template_lookup declarations kn) as [[decl|]|] eqn:lookup; try discriminate.
      destruct (Ast.Env.cst_relevance decl); try discriminate.
      destruct (Ast.Env.cst_body decl) as [source|] eqn:body_eq; try discriminate.
      cbn [option_map] in found. injection found as <-.
      destruct (translated_constant_scope wfΣ declarations kn decl inst translated lookup) as [_ bodies].
      exact (bodies source body_eq).
    + intros [term]. destruct term; try reflexivity.
      unfold map_names. cbn [K.syntax K.map_free K.map_free_step].
      match goal with
      | |- context [(?name <? 0)%nat] =>
        assert (test : (name <? 0) = false) by (apply Nat.ltb_ge; lia);
        rewrite test, Nat.sub_0_r;
        exact (contract_inserted_local
          original extra opened scoped name Relevant)
      end.
  - intro subject_raw. apply contract_case_map_free.
    exact (translated_case_metadata_scoped wfΣ declarations translated shift
      (length (opened ++ prefix)) (length insert)).
Qed.

Lemma reduce_head_under_insertion rel subject endpoint :
  reduce_head declarations universes unfolds (opened ++ prefix) rel subject ↦ endpoint ->
  reduce_head declarations universes unfolds insert rel (move subject) ↦ move endpoint.
Proof. exact (reduce_head_map_free _ _ _ _ _ _ _ _ _ inserted_redex). Qed.

Lemma reduce_head_reflect_insertion rel subject endpoint :
  reduce_head declarations universes unfolds insert rel (move subject) ↦ endpoint ->
  exists original_endpoint,
    reduce_head declarations universes unfolds (opened ++ prefix) rel subject ↦ original_endpoint /\
    move original_endpoint = endpoint.
Proof.
  rewrite reduce_head_execution.
  remember (move subject) as current eqn:current_eq. intro observed.
  induction observed as [current stopped|current next result advanced tail IH] in subject, current_eq |- *.
  - subst current. destruct subject as [raw].
    rewrite (head_step_map_free _ _ _ _ _ _ _ raw inserted_redex) in stopped.
    destruct (head_step declarations universes unfolds (opened ++ prefix) rel (K.encode raw))
      eqn:contracted; [discriminate|].
    exists (K.encode raw). split; [apply reduce_head_execution; now constructor|reflexivity].
  - subst current. destruct subject as [raw].
    rewrite (head_step_map_free _ _ _ _ _ _ _ raw inserted_redex) in advanced.
    destruct (head_step declarations universes unfolds (opened ++ prefix) rel (K.encode raw))
      as [child|] eqn:contracted; [|discriminate].
    injection advanced as <-. destruct (IH child eq_refl) as [last [seen same]].
    exists last. split; [|exact same].
    apply reduce_head_execution. eapply head_advance; [exact contracted|].
    now apply reduce_head_execution.
Qed.

Lemma prepare_singleton_under_insertion rel subject :
  let insert_at := fun locals => map (TemplateBasicAst.map_decl
      (K.weaken (length prefix) (length extra)))
      (firstn (length locals - length prefix) locals) ++
      extra ++ skipn (length locals - length prefix) locals in
  prepare_singleton_request declarations universes insert rel
    (K.weaken (length prefix) (length extra) subject) =
    option_map (fun plan =>
      {| singleton_locals := insert_at plan.(singleton_locals);
         singleton_left := K.weaken (length prefix) (length extra) plan.(singleton_left);
         singleton_right := K.weaken (length prefix) (length extra) plan.(singleton_right);
         singleton_finish := fun _ => option_map (K.weaken (length prefix) (length extra))
           (plan.(singleton_finish) tt) |})
      (prepare_singleton_request declarations universes (opened ++ prefix) rel subject).
Proof.
  destruct subject as [raw].
  apply prepare_scoped_singleton_insert.
  exact (translated_singleton_metadata_scoped wfΣ declarations translated).
Qed.

End InsertionReplay.


Section CaseMetadataTransport.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (declarations : Ast.Env.global_declarations)
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma scoped_translated_case_context ind inst rawmd rawid :
  template_inductive declarations ind = Some (rawmd, rawid) ->
  let parameters := TemplateBasicAst.map_context (subst_instance inst) rawmd.(Ast.Env.ind_params) in
  scoped_telescope 0 parameters /\
  scoped_telescope (length parameters)
    (TemplateBasicAst.map_context (subst_instance inst) rawid.(Ast.Env.ind_indices)).
Proof.
  intro found. cbv zeta.
  destruct (inductive_translated_lookup _ _ _ _ _ translated found)
    as (md & idecl & lookup & source_body & block & body).
  assert (declared : declared_inductive Σ ind md idecl).
  { split; [now apply lookup_global_Some_if_In|exact source_body]. }
  pose proof (declared_inductive_closed_pars_indices declared) as scopes.
  rewrite PCUICClosed.closedn_ctx_app in scopes.
  apply Bool.andb_true_iff in scopes as [parameters indices].
  rewrite (template_translated_parameters _ _ _ block),
    (template_translated_indices _ _ _ _ _ _ body), <- !trans_local_subst_instance,
    trans_local_length.
  split; apply scoped_trans_local; rewrite PCUICClosed.closedn_subst_instance_context.
  - exact parameters.
  - now rewrite PCUICEnvironment.subst_instance_length.
Qed.


Lemma translated_case_predicate_moves f before after ci md idecl p :
  template_inductive declarations ci.(ci_ind) = Some (md, idecl) ->
  case_predicate after ci md idecl (Ast.map_predicate_k id (K.map_free f) 0 p) =
  option_map (map_telescope f 0) (case_predicate before ci md idecl p).
Proof.
  intro found. apply case_predicate_map_free.
  destruct (scoped_translated_case_context ci.(ci_ind) p.(Ast.puinst) md idecl found) as [parameters types].
  apply case_indices_map_free; now apply read_closed_telescope.
Qed.

Lemma translated_case_fields_moves f before after ind inst md idecl index cd params names :
  template_inductive declarations ind = Some (md, idecl) ->
  nth_error idecl.(Ast.Env.ind_ctors) index = Some cd ->
  case_fields after ind inst md cd (map (K.map_free f 0) params) names =
  option_map (map_telescope f 0) (case_fields before ind inst md cd params names).
Proof.
  intros found lookup. apply case_fields_map_free.
  all: apply (translated_case_metadata_scoped wfΣ declarations translated f before after
    ind inst md idecl index cd found lookup).
Qed.

Lemma translated_case_motive_application_moves f before after ci md idecl p indices receiver :
  template_inductive declarations ci.(ci_ind) = Some (md, idecl) ->
  case_motive_application after ci md idecl
    (Ast.map_predicate_k id (K.map_free f) 0 p)
    (map (K.map_free f 0) indices) (K.map_free f 0 receiver) =
  option_map (K.map_free f 0) (case_motive_application before ci md idecl p indices receiver).
Proof.
  intro found.
  apply case_motive_application_map_free, case_motive_map_free.
  now apply translated_case_predicate_moves.
Qed.
End CaseMetadataTransport.


Lemma eta_body_map_free f raw :
  eta_body (K.encode (K.map_free f 0 raw)) = K.map_free f 1 (eta_body (K.encode raw)).
Proof.
  unfold eta_body. cbn [K.syntax].
  rewrite map_free_mkApps, !shared_lift_exact.
  pose proof (map_free_lift f 1 raw 0) as lifted.
  rewrite Nat.add_0_r in lifted.
  change (Ast.mkApps (Ast.lift 1 0 (K.map_free f 0 raw)) [Ast.tRel 0] =
          Ast.mkApps (K.map_free f 1 (Ast.lift 1 0 raw)) [Ast.tRel 0]).
  now rewrite lifted.
Qed.

Lemma subst_abstract_instance_of_length (inst : Instance.t) universes :
  length inst = length (abstract_instance universes) ->
  (Instance.of_level_instance (abstract_instance universes))@[inst] = inst.
Proof.
  destruct universes as [|[levels constraints]].
  - destruct inst; cbn; [reflexivity|discriminate].
  - cbn.
    unfold Instance.of_level_instance. rewrite List.map_map, MRList.map_mapi. simpl.
    intro size. rewrite mapi_length in size.
    rewrite mapi_unfold.
    set (f := fun i : nat => _).
    apply unfold_eq. split; [exact size|].
    intros i bounded. subst f. cbn.
    rewrite subst_instance_level_expr_make. simpl.
    destruct (nth_error inst i) eqn:found; [now rewrite plus_0|].
    apply nth_error_None in found. lia.
Qed.

Section ConstructorFields.
Import ssreflect.

Theorem restore_constructor_fields_with_instance_length
  ind inst md raw cd
  (translated : trans_minductive_body ind.(inductive_mind) md = Some raw)
  (consistent : List.length inst = List.length (abstract_instance md.(ind_universes))) :
  template_subst_context (template_inductive_subst ind inst raw) #|md.(ind_params)|
    (TemplateBasicAst.map_context (subst_instance inst)
      (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd).(Ast.Env.cstr_args)) =
  trans_local cd.(cstr_args)@[inst].
Proof.
  unfold template_inductive_subst.
  fold (template_block_values ind.(inductive_mind) inst raw.(Ast.Env.ind_bodies)).
  rw template_subst_block_context (template_translated_block_length _ _ _ translated).
  pose proof (identity := subst_abstract_instance_of_length inst md.(ind_universes) consistent).
  rw -{1}identity -template_name_block_context_instance.
  destruct (translated_constructor_naming ind.(inductive_mind) #|md.(ind_bodies)|
    #|md.(ind_params)| (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) as [fields rest].
  rw fields.
  now rw trans_local_subst_instance.
Qed.


Lemma template_constructor_telescope_with_instance_length ind md cd rawmd inst
 (block : trans_minductive_body ind.(inductive_mind) md = Some rawmd)
 (consistent : List.length inst = List.length (abstract_instance md.(ind_universes))) :
 template_constructor_telescope ind inst rawmd
   (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
     (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) =
 trans_local (List.rev (cstr_telescope ind md cd inst)).
Proof.
 unfold template_constructor_telescope.
 pose proof (parameters := template_translated_parameters _ _ _ block).
 assert (count : List.length rawmd.(Ast.Env.ind_params) = #|md.(ind_params)|).
 { now rw parameters trans_local_length. }
 rw count (restore_constructor_fields_with_instance_length ind inst md rawmd cd block consistent).
 rw parameters -trans_local_subst_instance.
 unfold cstr_telescope, app_context, trans_local. now rw map_rev map_app.
Qed.


End ConstructorFields.
Local Lemma restore_constructor_index_with_instance_length
    {cf : checker_flags} {Σ : global_env_ext} ind inst md rawmd depth term :
  trans_minductive_body ind.(inductive_mind) md = Some rawmd ->
  List.length inst = List.length (abstract_instance md.(ind_universes)) ->
  shared_subst (template_inductive_subst ind inst rawmd) depth
    (subst_instance inst (abstract_inductive_block ind.(inductive_mind)
      (length md.(ind_bodies)) depth
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) (trans term))) =
  trans (subst_instance inst term).
Proof.
  intros translated consistent.
  unfold shared_subst, syntax_equal, template_inductive_subst.
  fold (template_block_values ind.(inductive_mind) inst rawmd.(Ast.Env.ind_bodies)).
  rewrite template_subst_block, (template_translated_block_length _ _ _ translated).
  pose proof (subst_abstract_instance_of_length inst md.(ind_universes) consistent) as same.
  rewrite <- same at 1.
  rewrite <- template_name_block_instance, name_abstract_trans, trans_subst_instance.
  reflexivity.
Qed.
Section ConstructorIndexScope.
Context
  {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma scoped_constructor_carrier_index ind index md idecl cd rawmd inst count :
  declared_constructor Σ (ind, index) md idecl cd ->
  trans_minductive_body ind.(inductive_mind) md = Some rawmd ->
  List.length inst = List.length (abstract_instance md.(ind_universes)) ->
  count = context_assumptions (cstr_telescope ind md cd inst) ->
  let rawcd := trans_constructor_body ind.(inductive_mind) (length md.(ind_bodies))
    (length md.(ind_params)) (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd in
  forall raw, In raw rawcd.(Ast.Env.cstr_indices) ->
  Ast.closedn count
    (template_expand_lets (List.rev (template_constructor_telescope ind inst rawmd rawcd))
      (shared_subst (template_inductive_subst ind inst rawmd)
        (length rawmd.(Ast.Env.ind_params) + length rawcd.(Ast.Env.cstr_args))
        (subst_instance inst raw))) = true.
Proof.
  cbv zeta.
  intros declared block consistent count_eq raw member.
  rewrite (template_constructor_telescope_with_instance_length ind md cd rawmd inst block consistent).
  rewrite TemplateDirectCheck.direct_telescope_trans.
  rewrite (template_translated_parameters _ _ _ block), trans_local_length.
  cbn [trans_constructor_body Ast.Env.cstr_args Ast.Env.cstr_indices] in member |- *.
  unfold abstract_block_context. rewrite MRList.mapi_length, trans_local_length.
  apply in_map_iff in member as [source [<- member]].
  rewrite (restore_constructor_index_with_instance_length (cf := cf) (Σ := Σ) ind inst md rawmd _ source block consistent).
  rewrite <- trans_expand_lets. apply nested_trans_closed.
  pose proof (declared_inductive_closed_pars_indices (proj1 declared)) as telescope.
  rewrite PCUICClosed.closedn_ctx_app in telescope.
  apply Bool.andb_true_iff in telescope as [params_scope _].
  pose proof (declared_constructor_closed_args declared) as fields_scope.
  assert (tel_scope : PCUICAst.closed_ctx (cstr_telescope ind md cd inst) = true).
  { unfold cstr_telescope, PCUICAst.closed_ctx.
    change (PCUICAst.closedn_ctx 0 (subst_instance inst md.(ind_params) ,,, subst_instance inst cd.(cstr_args)) = true).
    rewrite PCUICClosed.closedn_ctx_app.
    apply Bool.andb_true_iff. split.
    - now rewrite PCUICClosed.closedn_subst_instance_context.
    - rewrite PCUICClosed.closedn_subst_instance_context.
      change (PCUICAst.closedn_ctx (length md.(ind_params)@[inst]) cd.(cstr_args) = true).
      now rewrite PCUICEnvironment.subst_instance_length. }
  subst count.
  pose proof (PCUICClosed.closedn_expand_lets_eq 0 (cstr_telescope ind md cd inst) 0
    (subst_instance inst source) tel_scope) as expanded.
  change (PCUICAst.closedn (context_assumptions (cstr_telescope ind md cd inst))
    (expand_lets_k (cstr_telescope ind md cd inst) 0 (subst_instance inst source)) = true).
  etransitivity; [exact expanded|].
  rewrite PCUICClosed.closedn_subst_instance.
  pose proof (declared_constructor_closed_indices declared) as scoped.
  apply forallb_forall with (x := source) in scoped; [|exact member].
  unfold cstr_telescope, app_context.
  rewrite List.length_app, !PCUICEnvironment.subst_instance_length.
  match goal with
  | |- PCUICAst.closedn ?depth source = true =>
    replace depth with (length md.(ind_params) + length cd.(cstr_args)) by lia
  end.
  exact scoped.
Qed.
End ConstructorIndexScope.

Section RuntimeConstructorScope.
Context
  {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma declared_constructor_telescope_count ind k md id cd inst :
  declared_constructor Σ (ind, k) md id cd ->
  context_assumptions (cstr_telescope ind md cd inst) = md.(ind_npars) + cd.(cstr_arity).
Proof.
  intro declared.
  destruct (PCUICWeakeningEnvTyp.on_declared_constructor (wfΣ := wfΣ) declared) as [[block body] [sorts [shape constructor]]].
  unfold cstr_telescope, app_context.
  rewrite context_assumptions_app, !context_assumptions_subst_instance,
    (cstr_args_length constructor), (PCUICGlobalEnv.declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 (proj1 declared))).
  apply Nat.add_comm.
Qed.

Lemma scoped_translated_constructor_carrier_index declarations ind k md cd inst count :
  trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations ->
  template_constructor declarations ind k = Some (md, cd) ->
  length inst = length (abstract_instance md.(Ast.Env.ind_universes)) ->
  count = md.(Ast.Env.ind_npars) + cd.(Ast.Env.cstr_arity) ->
  forall raw, In raw cd.(Ast.Env.cstr_indices) ->
  Ast.closedn count
    (template_expand_lets (List.rev (template_constructor_telescope ind inst md cd))
       (shared_subst (template_inductive_subst ind inst md)
          (length md.(Ast.Env.ind_params) + length cd.(Ast.Env.cstr_args))
          (subst_instance inst raw))) = true.
Proof.
  intros translated selected instance_length arity raw contained.
  unfold template_constructor in selected.
  destruct (template_inductive declarations ind) as [[rawmd rawid]|] eqn:looked; [|discriminate].
  destruct (nth_error rawid.(Ast.Env.ind_ctors) k) as [rawcd|] eqn:found; [|discriminate].
  injection selected as <- <-.
  destruct (constructor_translated_lookup Σ.1.(PCUICEnvironment.declarations) declarations
    ind rawmd rawid k rawcd translated looked found)
    as (source_md & source_id & source_cd & lookup & source_body & constructor & block & body & erased).
  subst rawcd.
  assert (declared : declared_constructor Σ (ind, k) source_md source_id source_cd).
  { split; [split|].
    - apply lookup_global_Some_if_In. exact lookup.
    - exact source_body.
    - exact constructor. }
  assert (univs : rawmd.(Ast.Env.ind_universes) = source_md.(ind_universes)).
  { unfold trans_minductive_body in block.
    destruct (map_option_out _) as [bodies|]; [|discriminate].
    now inversion block. }
  rewrite univs in instance_length.
  rewrite (template_translated_npars _ _ _ block) in arity.
  cbn [Ast.Env.cstr_arity] in arity.
  apply (scoped_constructor_carrier_index wfΣ ind k source_md source_id source_cd rawmd inst count
    declared block instance_length).
  - rewrite (declared_constructor_telescope_count ind k source_md source_id source_cd inst declared).
    exact arity.
  - exact contained.
Qed.
End RuntimeConstructorScope.
End TemplateLNKernelSubstitution.
