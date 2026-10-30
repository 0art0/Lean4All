(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard PCUICWfUniverses PCUICCases.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Import Loader Ast AstUtils.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingReification
  PCUICNativeTypingAnnotationOracle.

(** Annotation production is deliberately untrusted Ltac. It asks the native
    kernel for caches and may fail; it neither postulates typing facts nor uses
    a numerical execution bound. Unsupported syntax fails explicitly. *)
Fixpoint annotation_native_binders (t : NT.term) : list NT.Env.context_decl :=
 match t with
 | NT.tProd na a b => TemplateBasicAst.mkdecl na None a :: annotation_native_binders b
 | NT.tLetIn na b a t => TemplateBasicAst.mkdecl na (Some b) a :: annotation_native_binders t
 | _ => []
 end.
Definition annotation_native_apps f args := match args with [] => f | _ => NT.tApp f args end.
Fixpoint annotation_native_saturate (ds : list NT.Env.context_decl)
    (rho pending built : list NT.term) (f : NT.term) : NT.term :=
 match ds with
 | [] => annotation_native_apps (annotation_native_apps f built) pending
 | d :: ds =>
   match d.(TemplateBasicAst.decl_body) with
   | Some b => annotation_native_saturate ds (NT.subst rho 0 b :: rho) pending built f
   | None => match pending with
     | a :: rest => annotation_native_saturate ds (a :: rho) rest (built ++ [a]) f
     | [] => NT.tLambda d.(TemplateBasicAst.decl_name)
         (NT.subst rho 0 d.(TemplateBasicAst.decl_type))
         (annotation_native_saturate ds (NT.tRel 0 :: map (NT.lift 1 0) rho) []
           (map (NT.lift 1 0) built ++ [NT.tRel 0]) (NT.lift 1 0 f))
     end
   end
 end.

Definition annotation_native_constructor_type i c u : option NT.term :=
 match native_lookup native_env.(NT.Env.declarations) i.(inductive_mind) with
 | Some (NT.Env.InductiveDecl md) =>
   match nth_error md.(NT.Env.ind_bodies) i.(inductive_ind) with
   | Some body => match nth_error body.(NT.Env.ind_ctors) c with
     | Some cd =>
       let named := native_name_constructor i.(inductive_mind)
         #|md.(NT.Env.ind_bodies)| md.(NT.Env.ind_npars)
         (Instance.of_level_instance (abstract_instance md.(NT.Env.ind_universes))) cd in
       Some (subst_instance u named.(NT.Env.cstr_type))
     | None => None end
   | None => None end
 | _ => None end.

Ltac native_annotation_map annotate Γ xs finish :=
 lazymatch xs with
 | [] => finish (@nil NP.term)
 | ?x :: ?xs => annotate Γ x ltac:(fun a =>
     native_annotation_map annotate Γ xs ltac:(fun rest => finish (a :: rest)))
 end.
Ltac native_annotation_synthesize Γ t finish := fail "annotation producer not initialized".
Ltac native_annotation_context base Γ finish :=
 lazymatch Γ with
 | [] => finish (@nil NEP.context_decl)
 | ?d :: ?tail =>
   let current := eval vm_compute in (tail ++ base) in
   let a := eval vm_compute in (d.(TemplateBasicAst.decl_type)) in
   let na := eval vm_compute in (d.(TemplateBasicAst.decl_name)) in
   native_annotation_context base tail ltac:(fun annotated_tail =>
   native_annotation_sort current a ltac:(fun s =>
   native_annotation_synthesize current a ltac:(fun aa =>
     let b := eval vm_compute in (d.(TemplateBasicAst.decl_body)) in
     lazymatch b with
     | None => finish (BasicAst.mkdecl na None aa s :: annotated_tail)
     | Some ?body => native_annotation_synthesize current body ltac:(fun value =>
         finish (BasicAst.mkdecl na (Some value) aa s :: annotated_tail))
     end)))
 end.
Definition annotation_native_erase_context (Γ : NEP.context) : NT.Env.context :=
 map (fun d => TemplateBasicAst.mkdecl d.(BasicAst.decl_name)
   (option_map PCUICToTemplate.trans d.(BasicAst.decl_body))
   (PCUICToTemplate.trans d.(BasicAst.decl_type))) Γ.
Fixpoint annotation_native_name_context (names : list aname) (Γ : NT.Env.context) :=
 match names, Γ with
 | [], [] => Some []
 | na :: names, d :: Γ =>
   option_map (fun rest => TemplateBasicAst.mkdecl na d.(TemplateBasicAst.decl_body)
     d.(TemplateBasicAst.decl_type) :: rest) (annotation_native_name_context names Γ)
 | _, _ => None end.
Ltac native_annotation_cached_context base names raw finish :=
 let source := eval vm_compute in
   (annotation_native_name_context names (annotation_native_erase_context raw)) in
 lazymatch source with
 | Some ?declarations => native_annotation_context base declarations finish
 | None => fail 1 "native case context has the wrong number of binders"
 end.
Ltac native_annotation_branches Γ base ind md params u constructors branches finish :=
 lazymatch constructors with
 | [] => lazymatch branches with [] => finish (@nil (NP.branch NP.term)) end
 | ?cd :: ?constructors => lazymatch branches with ?br :: ?branches =>
   let names := eval vm_compute in br.(NT.bcontext) in
   let raw := eval lazy in (PCUICCases.cstr_branch_context ind md cd) in
   native_annotation_cached_context base names raw ltac:(fun cache =>
   let current := eval vm_compute in
     (annotation_native_erase_context (PCUICCases.inst_case_context params u cache) ++ Γ) in
   let body := eval vm_compute in br.(NT.bbody) in
   native_annotation_synthesize current body ltac:(fun result =>
   native_annotation_branches Γ base ind md params u constructors branches ltac:(fun rest =>
     finish ({| NP.bcontext := cache; NP.bbody := result |} :: rest)))) end
 end.
Ltac native_annotation_case Γ ci p discr branches finish :=
 let ind := eval vm_compute in ci.(ci_ind) in
 let declaration := eval lazy in (NP.lookup_inductive typing_sigma.1 ind) in
 lazymatch declaration with
 | Some (?md, ?body) =>
   let base := eval vm_compute in
     (annotation_native_erase_context (NEP.smash_context [] md.(NEP.ind_params))) in
   let raw := eval lazy in (PCUICCases.ind_predicate_context ind md body) in
   let names := eval vm_compute in p.(NT.pcontext) in
   let pu := eval vm_compute in p.(NT.puinst) in
   let pparams := eval vm_compute in p.(NT.pparams) in
   native_annotation_map native_annotation_synthesize Γ pparams ltac:(fun params =>
   native_annotation_cached_context base names raw ltac:(fun cache =>
   let current := eval vm_compute in
     (annotation_native_erase_context (PCUICCases.inst_case_context params pu cache) ++ Γ) in
   let returns := eval vm_compute in p.(NT.preturn) in
   native_annotation_sort current returns ltac:(fun sort =>
   native_annotation_synthesize current returns ltac:(fun result =>
   native_annotation_synthesize Γ discr ltac:(fun value =>
   native_annotation_type Γ discr ltac:(fun inferred =>
   native_annotation_normal_type Γ inferred ltac:(fun normal =>
     let args := lazymatch normal with
       | NT.tInd _ _ => constr:(@nil NT.term)
       | NT.tApp (NT.tInd _ _) ?args => args
       | _ => fail 1 "native case scrutinee has no inductive type"
       end in
     let indices := eval vm_compute in (skipn md.(NEP.ind_npars) args) in
     let constructors := eval lazy in body.(NEP.ind_ctors) in
     native_annotation_map native_annotation_synthesize Γ indices ltac:(fun indices =>
     native_annotation_branches Γ base ind md params pu constructors branches ltac:(fun fields =>
       finish (NP.tCase ci {| NP.puinst := pu; NP.pparams := params;
         NP.pcontext := cache; NP.preturn := result;
         NP.pindices := indices; NP.psort := sort |} value fields))))))))))
 | None => fail 1 "native case declaration is outside the quoted prefix"
 end.
(** The native mutual-recursion context uses one lifted type per preceding
    recursive binder, and stores the last function nearest to the body. *)
Definition annotation_native_fix_context (ds : TemplateBasicAst.mfixpoint NT.term) :=
 List.rev (mapi (fun n d => TemplateBasicAst.mkdecl
   d.(TemplateBasicAst.dname) None (NT.lift n 0 d.(TemplateBasicAst.dtype))) ds).
Ltac native_annotation_mfix Γ recursive_context ds finish :=
 lazymatch ds with
 | [] => finish (@nil (BasicAst.def Sort.t NP.term))
 | ?d :: ?ds =>
   let na := eval vm_compute in d.(TemplateBasicAst.dname) in
   let ty := eval vm_compute in d.(TemplateBasicAst.dtype) in
   let body := eval vm_compute in d.(TemplateBasicAst.dbody) in
   let argument := eval vm_compute in d.(TemplateBasicAst.rarg) in
   native_annotation_sort Γ ty ltac:(fun sort =>
   native_annotation_synthesize Γ ty ltac:(fun annotated_type =>
   native_annotation_synthesize recursive_context body ltac:(fun annotated_body =>
   native_annotation_mfix Γ recursive_context ds ltac:(fun rest =>
     finish ({| BasicAst.dname := na; BasicAst.dtype := annotated_type;
       BasicAst.dsort := sort; BasicAst.dbody := annotated_body;
       BasicAst.rarg := argument |} :: rest)))))
 end.
Ltac native_annotation_application Γ source pending value finish :=
 lazymatch pending with
 | [] => finish value
 | ?a :: ?rest =>
   native_annotation_type Γ source ltac:(fun inferred =>
     native_annotation_normal_type Γ inferred ltac:(fun normal =>
       lazymatch normal with
       | NT.tProd ?na ?a_type ?b_type =>
         let extended := constr:(TemplateBasicAst.mkdecl na None a_type :: Γ) in
         native_annotation_sort Γ a_type ltac:(fun sa =>
         native_annotation_sort extended b_type ltac:(fun sb =>
         native_annotation_synthesize Γ a_type ltac:(fun aa =>
         native_annotation_synthesize extended b_type ltac:(fun bb =>
         native_annotation_synthesize Γ a ltac:(fun av =>
           let next := constr:(NP.tApp na sa sb aa bb value av) in
           let next_source := eval vm_compute in (NT.mkApps source [a]) in
           native_annotation_application Γ next_source rest next finish)))))
       | _ => fail 1 "native application did not infer a product"
       end))
 end.
Ltac native_annotation_inductive Γ i u args finish :=
 let arity := eval lazy in (subst_instance u (native_ind_type i)) in
 let ds := eval vm_compute in (annotation_native_binders arity) in
 let count := eval vm_compute in
   (List.length (filter (fun d => match d.(TemplateBasicAst.decl_body) with None => true | _ => false end) ds)) in
 let supplied := eval vm_compute in (List.length args) in
 let saturated :=  eval vm_compute in (Nat.eqb count supplied) in
 lazymatch saturated with
 | true => native_annotation_map native_annotation_synthesize Γ args
     ltac:(fun values => finish (NP.tInd i u values))
 | false =>
   let expanded := eval vm_compute in
     (annotation_native_saturate ds [] args [] (NT.tInd i u)) in
   native_annotation_synthesize Γ expanded finish
 end.
Ltac native_annotation_constructor Γ i c u args finish :=
 let arity := eval lazy in (annotation_native_constructor_type i c u) in
 lazymatch arity with
 | Some ?ty =>
   let ds := eval vm_compute in (annotation_native_binders ty) in
   let count := eval vm_compute in
     (List.length (filter (fun d => match d.(TemplateBasicAst.decl_body) with None => true | _ => false end) ds)) in
   let supplied := eval vm_compute in (List.length args) in
   let saturated := eval vm_compute in (Nat.eqb count supplied) in
   lazymatch saturated with
   | true => native_annotation_map native_annotation_synthesize Γ args
       ltac:(fun values => finish (NP.tConstruct i c u values))
   | false =>
     let expanded := eval vm_compute in
       (annotation_native_saturate ds [] args [] (NT.tConstruct i c u)) in
     native_annotation_synthesize Γ expanded finish
   end
 | None => fail 1 "native annotation constructor declaration missing"
 end.
Ltac native_annotation_synthesize Γ t finish ::=
 let raw := eval vm_compute in t in
 lazymatch raw with
 | NT.tRel ?n => finish (NP.tRel n)
 | NT.tVar ?x => finish (NP.tVar x)
 | NT.tSort ?s => finish (NP.tSort s)
 | NT.tConst ?kn ?u => finish (NP.tConst kn u)
 | NT.tInd ?i ?u => native_annotation_inductive Γ i u (@nil NT.term) finish
 | NT.tApp (NT.tInd ?i ?u) ?args => native_annotation_inductive Γ i u args finish
 | NT.tConstruct ?i ?c ?u => native_annotation_constructor Γ i c u (@nil NT.term) finish
 | NT.tApp (NT.tConstruct ?i ?c ?u) ?args => native_annotation_constructor Γ i c u args finish
 | NT.tProd ?na ?a ?b =>
   let extended := constr:(TemplateBasicAst.mkdecl na None a :: Γ) in
   native_annotation_sort Γ a ltac:(fun sa =>
   native_annotation_sort extended b ltac:(fun sb =>
   native_annotation_synthesize Γ a ltac:(fun aa =>
   native_annotation_synthesize extended b ltac:(fun bb =>
     finish (NP.tProd na sa sb aa bb)))))
 | NT.tLambda ?na ?a ?body =>
   let extended := constr:(TemplateBasicAst.mkdecl na None a :: Γ) in
   native_annotation_type extended body ltac:(fun b =>
   native_annotation_sort Γ a ltac:(fun sa =>
   native_annotation_sort extended b ltac:(fun sb =>
   native_annotation_synthesize Γ a ltac:(fun aa =>
   native_annotation_synthesize extended b ltac:(fun bb =>
   native_annotation_synthesize extended body ltac:(fun term =>
     finish (NP.tLambda na sa sb aa bb term)))))))
 | NT.tLetIn ?na ?body ?a ?term =>
   let extended := constr:(TemplateBasicAst.mkdecl na (Some body) a :: Γ) in
   native_annotation_type extended term ltac:(fun b =>
   native_annotation_sort Γ a ltac:(fun sa =>
   native_annotation_sort extended b ltac:(fun sb =>
   native_annotation_synthesize Γ a ltac:(fun aa =>
   native_annotation_synthesize extended b ltac:(fun bb =>
   native_annotation_synthesize Γ body ltac:(fun value =>
   native_annotation_synthesize extended term ltac:(fun result =>
     finish (NP.tLetIn na sa value aa result bb))))))))
 | NT.tApp ?f ?args => native_annotation_synthesize Γ f ltac:(fun value =>
     native_annotation_application Γ f args value finish)
 | NT.tProj ?p ?scrutinee =>
   native_annotation_type Γ scrutinee ltac:(fun scrutinee_type =>
   native_annotation_normal_type Γ scrutinee_type ltac:(fun normal =>
     let record_info :=
       lazymatch normal with
       | NT.tInd ?i ?u => constr:((u, @nil NT.term))
       | NT.tApp (NT.tInd ?i ?u) ?params => constr:((u, params))
       end in
     lazymatch record_info with (?u, ?params) =>
     native_annotation_type Γ raw ltac:(fun result_type =>
     native_annotation_sort Γ result_type ltac:(fun s =>
     native_annotation_synthesize Γ scrutinee ltac:(fun value =>
     native_annotation_map native_annotation_synthesize Γ params ltac:(fun actual =>
       finish (NP.tProj p u actual s value))))) end))
 | NT.tCase ?ci ?p ?scrutinee ?branches =>
   native_annotation_case Γ ci p scrutinee branches finish
 | NT.tFix ?ds ?i =>
   let recursive_context := eval vm_compute in (annotation_native_fix_context ds ++ Γ) in
   native_annotation_mfix Γ recursive_context ds ltac:(fun definitions =>
     finish (NP.tFix definitions i))
 | NT.tCoFix ?ds ?i =>
   let recursive_context := eval vm_compute in (annotation_native_fix_context ds ++ Γ) in
   native_annotation_mfix Γ recursive_context ds ltac:(fun definitions =>
     finish (NP.tCoFix definitions i))
 | NT.tInt ?n => finish (NP.tPrim (primInt; primIntModel n))
 | NT.tFloat ?n => finish (NP.tPrim (primFloat; primFloatModel n))
 | NT.tString ?n => finish (NP.tPrim (primString; primStringModel n))
 | NT.tArray ?u ?values ?default ?ty =>
   native_annotation_map native_annotation_synthesize Γ values ltac:(fun annotated_values =>
   native_annotation_synthesize Γ default ltac:(fun annotated_default =>
   native_annotation_synthesize Γ ty ltac:(fun annotated_type =>
     finish (NP.tPrim (primArray; primArrayModel
       {| array_universe := u; array_value := annotated_values;
          array_default := annotated_default; array_type := annotated_type |})))))
 | NT.tCast ?body _ _ => native_annotation_synthesize Γ body finish
 | _ => fail 1 "native annotation producer: unsupported syntax" raw
 end.

Definition annotation_product_example : NP.term :=
 ltac:(native_annotation_synthesize (@nil NT.Env.context_decl)
   (NT.tProd annotation_query_name (NT.tSort Sort.type0) (NT.tSort Sort.type0))
   ltac:(fun term => exact term)).
Example annotation_product_uses_actual_sorts :
 annotation_product_example =
 NP.tProd annotation_query_name (Sort.super Sort.type0) (Sort.super Sort.type0)
   (NP.tSort Sort.type0) (NP.tSort Sort.type0) := eq_refl.

Section ProductCertificate.
Context `{cf : checker_flags} {gc : GuardChecker} (Σ : NEP.global_env_ext).
Lemma annotation_product_example_typed :
 Σ ;;; [] |- annotation_product_example :
   NP.tSort (Sort.sort_of_product (Sort.super Sort.type0) (Sort.super Sort.type0)).
Proof.
 assert (domain : lift_typing typing Σ []
   (j_vass_s annotation_query_name (NP.tSort Sort.type0) (Sort.super Sort.type0))).
 { split; [exact tt|]. exists (Sort.super Sort.type0). split.
   - apply type_Sort; [constructor|apply wf_sort_type0].
   - constructor; split; reflexivity. }
 change (Σ ;;; [] |- NP.tProd annotation_query_name
   (Sort.super Sort.type0) (Sort.super Sort.type0)
   (NP.tSort Sort.type0) (NP.tSort Sort.type0) :
   NP.tSort (Sort.sort_of_product (Sort.super Sort.type0) (Sort.super Sort.type0))).
 apply type_Prod; [exact domain|].
 apply type_Sort; [constructor; [constructor|exact domain]|apply wf_sort_type0].
Qed.
End ProductCertificate.

Definition annotation_identity_source : NT.term :=
 NT.tLambda annotation_query_name (NT.tSort Sort.type0)
   (NT.tLambda annotation_query_name (NT.tRel 0) (NT.tRel 0)).
Definition annotation_identity : NP.term :=
 ltac:(native_annotation_synthesize (@nil NT.Env.context_decl)
   annotation_identity_source ltac:(fun term => exact term)).
Definition annotation_identity_readback : forall A : Set, A -> A :=
 ltac:(let source := eval vm_compute in (PCUICToTemplate.trans annotation_identity) in
   denote_term source ltac:(fun value => exact value)).

Section IdentityCertificate.
Context `{cf : checker_flags} {gc : GuardChecker} (Σ : NEP.global_env_ext).
Let na := annotation_query_name.
Let A := NP.tSort Sort.type0.
Let ΓA := [BasicAst.mkdecl na None A (Sort.super Sort.type0)].
Let Γx := BasicAst.mkdecl na None (NP.tRel 0) Sort.type0 :: ΓA.
Lemma annotation_identity_typed :
 Σ ;;; [] |- annotation_identity :
 NP.tProd na (Sort.super Sort.type0) (Sort.sort_of_product Sort.type0 Sort.type0) A
   (NP.tProd na Sort.type0 Sort.type0 (NP.tRel 0) (NP.tRel 1)).
Proof.
 assert (hA : lift_typing typing Σ [] (j_vass_s na A (Sort.super Sort.type0))).
 { split; [exact tt|]. exists (Sort.super Sort.type0). split.
   - apply type_Sort; [constructor|apply wf_sort_type0].
   - constructor; split; reflexivity. }
 assert (wfA : wf_local Σ ΓA) by (constructor; [constructor|exact hA]).
 assert (hRelA : Σ ;;; ΓA |- NP.tRel 0 : NP.tSort Sort.type0).
 { eapply type_Rel with (decl := BasicAst.mkdecl na None A (Sort.super Sort.type0)); [exact wfA|reflexivity]. }
 assert (hX : lift_typing typing Σ ΓA (j_vass_s na (NP.tRel 0) Sort.type0)).
 { split; [exact tt|]. exists Sort.type0. split; [exact hRelA|]. constructor; split; reflexivity. }
 assert (wfX : wf_local Σ Γx) by (constructor; [exact wfA|exact hX]).
 assert (hRelXA : Σ ;;; Γx |- NP.tRel 1 : NP.tSort Sort.type0).
 { eapply type_Rel with (decl := BasicAst.mkdecl na None A (Sort.super Sort.type0)); [exact wfX|reflexivity]. }
 assert (hRelX : Σ ;;; Γx |- NP.tRel 0 : NP.tRel 1).
 { eapply type_Rel with (decl := BasicAst.mkdecl na None (NP.tRel 0) Sort.type0); [exact wfX|reflexivity]. }
 change (Σ ;;; [] |- NP.tLambda na (Sort.super Sort.type0) (Sort.sort_of_product Sort.type0 Sort.type0) A
   (NP.tProd na Sort.type0 Sort.type0 (NP.tRel 0) (NP.tRel 1))
   (NP.tLambda na Sort.type0 Sort.type0 (NP.tRel 0) (NP.tRel 1) (NP.tRel 0)) :
 NP.tProd na (Sort.super Sort.type0) (Sort.sort_of_product Sort.type0 Sort.type0) A
 (NP.tProd na Sort.type0 Sort.type0 (NP.tRel 0) (NP.tRel 1))).
 apply type_Lambda; [exact hA| |].
 - change (Σ ;;; ΓA |- NP.tProd na Sort.type0 Sort.type0 (NP.tRel 0) (NP.tRel 1) : NP.tSort (Sort.sort_of_product Sort.type0 Sort.type0)).
   apply type_Prod; [exact hX|exact hRelXA].
 - apply type_Lambda; [exact hX|exact hRelXA|exact hRelX].
Qed.
End IdentityCertificate.


(** The let-node sort belongs to the bound type, not to the result cache. *)
Definition annotation_let_source : NT.term :=
 NT.tLetIn annotation_query_name (NT.tSort Sort.type0)
   (NT.tSort (Sort.super Sort.type0)) (NT.tSort (Sort.super Sort.type0)).
Definition annotation_let : NP.term :=
 ltac:(native_annotation_synthesize (@nil NT.Env.context_decl)
   annotation_let_source ltac:(fun term => exact term)).
Example annotation_let_bound_sort :
 annotation_let = NP.tLetIn annotation_query_name
   (Sort.super (Sort.super Sort.type0)) (NP.tSort Sort.type0)
   (NP.tSort (Sort.super Sort.type0)) (NP.tSort (Sort.super Sort.type0))
   (NP.tSort (Sort.super (Sort.super Sort.type0))) := eq_refl.
Section LetCertificate.
Context `{cf : checker_flags} {gc : GuardChecker} (Σ : NEP.global_env_ext).
Let s1 := Sort.super Sort.type0.
Let s2 := Sort.super s1.
Let s3 := Sort.super s2.
Let d := BasicAst.mkdecl annotation_query_name (Some (NP.tSort Sort.type0))
  (NP.tSort s1) s2.
Lemma annotation_let_typed : Σ ;;; [] |- annotation_let : NP.tSort s2.
Proof.
 assert (valid0 : wf_sort Σ Sort.type0) by apply wf_sort_type0.
 assert (valid1 : wf_sort Σ s1) by (apply wf_sort_super; exact valid0).
 assert (valid2 : wf_sort Σ s2) by (apply wf_sort_super; exact valid1).
 assert (bound : lift_typing typing Σ []
   (Judge (Some (NP.tSort Sort.type0)) (NP.tSort s1) (Some s2)
     (Some Relevant))).
 { split.
   - apply type_Sort; [constructor|exact valid0].
   - exists s2. split.
     + apply type_Sort; [constructor|exact valid1].
     + constructor; split; reflexivity. }
 assert (local : wf_local Σ [d]) by (constructor; [constructor|exact bound]).
 change (Σ ;;; [] |- NP.tLetIn annotation_query_name s2
   (NP.tSort Sort.type0) (NP.tSort s1) (NP.tSort s1) (NP.tSort s2)
   : NP.tSort s2).
 apply type_LetIn with (sA := s3); [exact bound| |].
 - apply type_Sort; [exact local|exact valid2].
 - apply type_Sort; [exact local|exact valid1].
Qed.
End LetCertificate.


Definition annotation_fix_identity_source : NT.term :=
 ltac:(quote_term (fix f (n : nat) : nat := n) ltac:(fun term => exact term)).
Definition annotation_fix_identity : NP.term :=
 ltac:(native_annotation_synthesize (@nil NT.Env.context_decl)
   annotation_fix_identity_source ltac:(fun term => exact term)).
Definition annotation_fix_identity_readback : nat -> nat :=
 ltac:(let erased := eval vm_compute in (PCUICToTemplate.trans annotation_fix_identity) in
   denote_term erased ltac:(fun term => exact term)).
Example annotation_fix_identity_preserved :
 annotation_fix_identity_readback = (fix f (n : nat) : nat := n) := eq_refl.


Definition annotation_predecessor_source : NT.term :=
 ltac:(quote_term (fun n : nat => match n with O => O | S p => p end)
   ltac:(fun term => exact term)).
Definition annotation_predecessor : NP.term :=
 ltac:(native_annotation_synthesize (@nil NT.Env.context_decl)
   annotation_predecessor_source ltac:(fun term => exact term)).
Definition annotation_predecessor_readback : nat -> nat :=
 ltac:(let erased := eval vm_compute in (PCUICToTemplate.trans annotation_predecessor) in
   denote_term erased ltac:(fun term => exact term)).
Example annotation_predecessor_preserved :
 annotation_predecessor_readback = (fun n : nat => match n with O => O | S p => p end)
 := eq_refl.

Definition annotation_equality_case_source : NT.term :=
 ltac:(quote_term (fun (A : Set) (x : A) (p : x = x) =>
   match p with eq_refl => x end) ltac:(fun term => exact term)).
Definition annotation_equality_case : NP.term :=
 ltac:(native_annotation_synthesize (@nil NT.Env.context_decl)
   annotation_equality_case_source ltac:(fun term => exact term)).
Definition annotation_equality_case_readback : forall (A : Set) (x : A), x = x -> A :=
 ltac:(let erased := eval vm_compute in (PCUICToTemplate.trans annotation_equality_case) in
   denote_term erased ltac:(fun term => exact term)).
Example annotation_equality_case_preserved :
 annotation_equality_case_readback = (fun (A : Set) (x : A) (p : x = x) =>
   match p with eq_refl => x end) := eq_refl.
