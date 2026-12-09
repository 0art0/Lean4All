(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool MetaRocq.Utils.utils MetaRocq.Common.config.
Require MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Require MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICCumulativitySpec MetaRocq.PCUIC.PCUICWfUniverses.
Require MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.Typing.PCUICClosedTyp.
Require MetaRocq.PCUIC.PCUICAlphaAdmissible MetaRocq.PCUIC.PCUICGlobalEnv.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpConv.
Require MetaRocq.SetModel.Nested.NestedMvpConvTmpl.

(* ---- run 212: merged from NestedMvpConvPTmpl.v ---- *)
Module NestedMvpConvPTmpl.
(** * Run 132: template re-instantiation under a product (D131-1, re-check)
    The let field 16 of [conv_iota_irrel] (convSpec0) has a body of type
    [Π x : term. list@{970} [tUp 644 970 term]] and declares the type
    [Π x : term. list@{644} [term]]: the template comparison of [mvp_cv_tmpl]
    under a binder, with codomain sorts [970] and [644].  No conversion of
    products relates them ([conv_Prod] needs equal codomain sorts); the
    step goes through a lift of the whole product:
      t : Π x:A@s1,s2. C
        ~> t : Π x:A@s1,s2. tUp s2' s2 C'                     (conv_up_Ind under conv_Prod, type_Conv)
        ~> t : tUp (s1 ⊔ s2') s2 (Π x:A@s1,s2'. C')           (conv_up_Prod, type_Conv)
        ~> t : Π x:A@s1,s2'. C'                                (type_Lower)
    with [C = tInd i u args], [C' = tInd i w m] the middle instance of
    [mvp_cv_tmpl] ([m] the arguments with one lift stripped, checked by
    [mvp_up_shapeb]).  Only [s2' <= s2] and [s1 ⊔ s2' <= s2] are asked,
    answered by [mvp_upw].  Sound in the weak form [mvp_cv_sound]; no new
    typing rule, no hypothesis beyond [mvp_up_sound].  Not wired into the
    gate. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICCumulativitySpec MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.Typing.PCUICClosedTyp.
Import MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpConv MetaRocq.SetModel.Nested.NestedMvpConvTmpl.
Set Default Goal Selector "!".

Section PConv.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.

Definition mvp_cv_ptmpl (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match T, B with
  | tProd na s1 s2 A C, tProd na' s1' s2' A' C' =>
    let Γ' := Γ ,, vass na s1 A in
    (tProd na' s1' s2' A' C' == tProd na s1 s2' A C') && (relevance_of_sort s1 == binder_relevance na) &&
    mvp_check_app lk oki Γ A (tSort s1) &&
    match C, C' with
    | tInd i u args, tInd i' w m =>
      (i == i') &&
      match lk i.(inductive_mind) with
      | Some (InductiveDecl mdecl) =>
        match nth_error mdecl.(ind_bodies) i.(inductive_ind), mdecl.(ind_variance) with
        | Some idecl, Some v =>
          let cs := mvp_tups args in
          ind_movable i mdecl idecl && mvp_varb v w u && forallb2 mvp_up_shapeb m args &&
          (s2 == subst_instance_sort u idecl.(ind_sort)) && (s2' == subst_instance_sort w idecl.(ind_sort)) &&
          mvp_upw cs s2' s2 && mvp_upw cs (Sort.sort_of_product s1 s2') s2 &&
          mvp_check_app lk oki Γ' C (tSort s2) && mvp_check_app lk oki Γ' C' (tSort s2')
        | _, _ => false
        end
      | _ => false
      end
    | _, _ => false
    end
  | _, _ => false
  end.
End PConv.

Section PSound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Lemma mvp_cv_ptmpl_sound : mvp_cv_sound Σ (mvp_cv_ptmpl lk oki).
Proof.
  intros Γ s T B. rw /mvp_cv_ptmpl.
  destruct T as [| | | | |na s1 s2 A C| | | | | | | | | | | | | | ]; try discriminate.
  destruct B as [| | | | |na' s1' s2' A' C'| | | | | | | | | | | | | | ]; try discriminate.
  cbv zeta. move=> /andP [/andP [/andP [eB er] hcA] hm].
  apply eqb_eq in eB. injection eB as -> -> ->. apply eqb_eq in er.
  destruct C as [| | | | | | | | | |i u args| | | | | | | | | ]; try discriminate.
  destruct C' as [| | | | | | | | | |i' w m| | | | | | | | | ]; try discriminate.
  move/andP: hm => [ei h]. apply eqb_eq in ei. subst i'.
  destruct (lk (inductive_mind i)) as [[|mdecl]|] eqn:hl; try discriminate.
  destruct (nth_error (ind_bodies mdecl) (inductive_ind i)) as [idecl|] eqn:hbd; [|discriminate].
  destruct (ind_variance mdecl) as [v|] eqn:ev; [|discriminate].
  move: h => /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [hmov hv] hsh] e2] e2'] hl1] hl2] hcC] hcC'].
  apply eqb_eq in e2. apply eqb_eq in e2'.
  intros hw t tT tB.
  have decl : declared_inductive Σ i mdecl idecl.
  { split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind i); rw /lookup_env in e; rw -e; exact hl|exact hbd]. }
  pose proof (proj2 (andb_prop _ _ (typing_wf_universes wfΣ tT))) as huT.
  pose proof (proj1 (andb_prop _ _ (typing_wf_universes wfΣ tB))) as huB.
  move: huT => /and4P [_ _ huA huC]. move: huB => /and4P [_ _ _ huC'].
  have tA : Σ ;;; Γ |- A : tSort s1 := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ A _ hcA hw huA.
  have lA : lift_typing typing Σ Γ (j_vass_s na A s1).
  { split; [exact tt|]. exists s1. split; [exact tA|]. constructor. split; [reflexivity|exact er]. }
  have hw' : wf_local Σ (Γ ,, vass na s1 A) by (apply All_local_env_snoc; [exact hw|exact lA]).
  have tC := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) _ _ _ hcC hw' huC.
  have tC' := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) _ _ _ hcC' hw' huC'.
  pose proof (typing_wf_sort wfΣ tA) as hws1.
  pose proof (typing_wf_sort wfΣ tC) as hws2.
  pose proof (mvp_upw_sound _ (mvp_up_sound_ext Σ hup) _ _ _ hl1) as l1.
  pose proof (mvp_upw_sound _ (mvp_up_sound_ext Σ hup) _ _ _ hl2) as l2.
  destruct (PCUICAlphaAdmissible.inversion_tInd tC) as [m1 [i1 [_ [hd1 [hc1 hinst1]]]]].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd1) (declared_inductive_to_gen (wfΣ := wfΣ) decl)) as [<- <-].
  destruct (PCUICAlphaAdmissible.inversion_tInd tC') as [m2 [i2 [_ [hd2 [hc2 hinst2]]]]].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd2) (declared_inductive_to_gen (wfΣ := wfΣ) decl)) as [<- <-].
  subst s2'.
  have c1 := conv_up_Ind typing Σ (Γ ,, vass na s1 A) i w u m args mdecl idecl v s2 hw' decl ev hmov hc2 hc1
    (mvp_varb_sound Σ v w u hv) hinst2 hinst1 (mvp_up_shapeb_sound m args hsh) hws2 l1 ltac:(rw e2; reflexivity).
  have tUC' := type_Up _ _ _ _ _ tC' hws2 l1.
  have c2 := conv_Prod typing Σ Γ na na A A _ _ s1 s1 s2 s2 ltac:(reflexivity) ltac:(reflexivity) hws1
    ltac:(reflexivity) hws2 lA (conv_Refl typing Σ Γ _ _ tA) (conv_Sym _ _ _ _ _ _ c1).
  have tY := type_Prod _ _ _ _ _ _ _ lA tUC'.
  have t1 := type_Conv _ _ _ _ _ _ tT tY c2.
  have tX := type_Prod _ _ _ _ _ _ _ lA tC'.
  have c3 := conv_up_Prod typing Σ Γ na A _ s1 _ s2 lA tC' hws2 l2.
  have tUX := type_Up _ _ _ _ _ tX hws2 l2.
  have t2 := type_Conv _ _ _ _ _ _ t1 tUX (conv_Sym _ _ _ _ _ _ (c3 gc)).
  exact (type_Lower _ _ _ _ _ _ t2 tX hws2 l2).
Qed.
End PSound.
End NestedMvpConvPTmpl.

(* ---- run 212: host file NestedMvpNonUniformCheck2.v ---- *)
(** * Run 132 (D131-1 b): the extended re-check of the regrouped block (A3)

    Twin of [mvp_np_recheckb] / [mvp_np_checkb] (NestedMvpNonUniformCheck.v,
    not edited).  Three changes:
    - the inference is [mvp_infer_cvap] (NestedMvpInferAP.v): the
      name-tolerant inference with the projection case of run 119;
    - each declaration also checks the relevance of its sort (needed by
      [lift_typing]);
    - the conversion oracle is [mvp_cv_d11] (NestedMvpConvRup3.v, sound by
      [mvp_cv_d11_sound]), which extends [mvp_cv_d5] = [mvp_copy_dv5],
      or the template comparison under a product [mvp_cv_ptmpl]
      (NestedMvpConvPTmpl.v, the let field 16 of [conv_iota_irrel]).
    The check reads [md' := mvp_np_md md] only and builds no derivation of
    its own.  Nothing here is wired into the gate. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpConv NestedMvpInferA NestedMvpInferAP NestedMvpConvTmpl
  NestedMvpConvRup3 NestedMvpArgSOpen NestedMvpNonUniform.
Import NestedMvpNonUniformCheck2.NestedMvpConvPTmpl.

Section NpCheck2.
Context {orc : mvp_orc}.

(** The lookup and the conversion oracle of the arities environment of [m]. *)
Definition mvp_np_lk2 (D : global_declarations) (kn : kername) (m : mutual_inductive_body) :=
  lookup_global (mvp_src_decls D kn m).
Definition mvp_np_cv2 (D : global_declarations) (kn : kername) (m : mutual_inductive_body) :=
  fun Γ s T B => mvp_cv_d11 (lookup_global (mvp_src_decls D kn m)) mvp_poly_inst (mvp_src_decls D kn m) Γ s T B
    || mvp_cv_ptmpl (lookup_global (mvp_src_decls D kn m)) mvp_poly_inst Γ s T B.

Section Ctx.
Context (lk : kername -> option global_decl) (cv : context -> Sort.t -> term -> term -> bool).

Definition mvp_np_declb2 (Γ : context) (d : context_decl) : bool :=
  (relevance_of_sort d.(decl_sort) == binder_relevance d.(decl_name)) &&
  mvp_check_cviap lk mvp_poly_inst cv Γ (Sort.super d.(decl_sort)) d.(decl_type) (tSort d.(decl_sort)) &&
  match d.(decl_body) with
  | None => true
  | Some b => mvp_check_cviap lk mvp_poly_inst cv Γ d.(decl_sort) b d.(decl_type)
  end.

Fixpoint mvp_np_telb2 (Γ : context) (l : list context_decl) {struct l} : bool :=
  match l with
  | [] => true
  | d :: l' => mvp_np_declb2 Γ d && mvp_np_telb2 (Γ ,, d) l'
  end.

Definition mvp_np_ctorb2 (pars : context) (b : one_inductive_body) (c : constructor_body) : bool :=
  let Γ := pars ,,, c.(cstr_args) in
  let Δ := lift_context #|c.(cstr_args)| 0 b.(ind_indices) in
  mvp_np_telb2 pars (List.rev c.(cstr_args)) &&
  mvp_np_telb2 Γ (List.rev Δ) &&
  mvp_inst_loop (mvp_infer_cvap lk mvp_poly_inst cv Γ) (mvp_cmp_cv cv Γ) c.(cstr_indices) (List.rev Δ).
End Ctx.

Definition mvp_np_recheckb2 (D : global_declarations) (kn : kername) (m : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (mvp_np_ctorb2 (mvp_np_lk2 D kn m) (mvp_np_cv2 D kn m) m.(ind_params) b) b.(ind_ctors))
    m.(ind_bodies).

Definition mvp_np_checkb2 (D : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_np_recheckb2 D kn (mvp_np_md md).

End NpCheck2.
