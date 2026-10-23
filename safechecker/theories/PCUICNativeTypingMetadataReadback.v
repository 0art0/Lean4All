(* Distributed under the terms of the MIT license. *)
(** Check that the constructor telescopes inspected by positivity describe the
    actual native constructors, not merely matching hand-written fixtures. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNestedPositivity.
From MetaRocq.Template Require Import Loader Ast TemplateMonad.Common TemplateMonad.Core.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingReification.
Import MRMonadNotation.

Definition native_container_readback label (source erased : NT.term) : TemplateMonad unit :=
 a <- tmUnquoteTyped Type source ;;
 b <- tmUnquoteTyped Type erased ;;
 p <- tmQuote (@eq_refl Type a) ;;
 checked <- tmUnquoteTyped (a = b) p ;;
 fresh <- tmFreshName label ;;
 tmDefinition fresh checked ;; tmReturn tt.

Definition native_readback_universes (md : NT.Env.mutual_inductive_body) :=
 map (fun _ => (Universe.make LevelExpr.set)) (Universes.abstract_instance md.(NT.Env.ind_universes)).

Definition native_container_constructor_readback kn md (body : NT.Env.one_inductive_body)
    (i : nat) (cd : NT.Env.constructor_body) : TemplateMonad unit :=
 let params := annotate_block kn md in
 let c := annotate_constructor kn #|md.(NT.Env.ind_bodies)| md.(NT.Env.ind_npars)
   (Instance.of_level_instance (Universes.abstract_instance md.(NT.Env.ind_universes))) cd in
 let u := native_readback_universes md in
 let reconstructed := NEP.it_mkProd_or_LetIn params.(NEP.ind_params) body.(NT.Env.ind_sort)
   (NEP.it_mkProd_or_LetIn c.(NEP.cstr_args) body.(NT.Env.ind_sort)
      (cstr_concl kn params i c)) in
 let source := native_name_block kn #|md.(NT.Env.ind_bodies)| 0
   (Instance.of_level_instance (Universes.abstract_instance md.(NT.Env.ind_universes))) cd.(NT.Env.cstr_type) in
 native_container_readback (String.append "native_container_" (String.append cd.(NT.Env.cstr_name) "_readback"))
   (subst_instance u source) (PCUICToTemplate.trans (subst_instance u reconstructed)).

Fixpoint native_readback_constructors kn md body i (cs : list NT.Env.constructor_body) : TemplateMonad unit :=
 match cs with
 | [] => tmReturn tt
 | c :: cs => native_container_constructor_readback kn md body i c ;;
              native_readback_constructors kn md body i cs
 end.
Fixpoint native_readback_bodies kn md i (bs : list NT.Env.one_inductive_body) : TemplateMonad unit :=
 match bs with
 | [] => tmReturn tt
 | b :: bs => native_readback_constructors kn md b i b.(NT.Env.ind_ctors) ;;
              native_readback_bodies kn md (S i) bs
 end.
Fixpoint native_readback_dependencies (ds : NT.Env.global_declarations) : TemplateMonad unit :=
 match ds with
 | [] => tmReturn tt
 | (kn, NT.Env.InductiveDecl md) :: ds =>
     native_readback_bodies kn md 0 md.(NT.Env.ind_bodies) ;; native_readback_dependencies ds
 | _ :: ds => native_readback_dependencies ds
 end.
MetaRocq Run (ds <- tmEval lazy
 (filter (fun d => existsb (eqb d.1.2) witness_cached_names) native_env.(NT.Env.declarations)) ;;
 native_readback_dependencies ds).
