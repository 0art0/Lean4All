(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool MetaRocq.Utils.utils MetaRocq.Common.config.
Require MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuard.
Require MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Mutual.Instance.SupportedSpec.
Require MetaRocq.SetModel.Mutual.Instance.SupportedDec MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.NestedMvpBodyCheck MetaRocq.SetModel.Nested.ModelNestedGenv.
Require MetaRocq.SetModel.Nested.ModelGenericBlocks.
Require MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect.

Module ModelNestedStep.
(** * The nested extension step (route (b), M6 option (B))

    Step B2 of the M6 plan of [NESTED_MODEL_HANDOFF.md]: for an MVP
    restricted nested block [kn] over [rest], the compiled target block
    [mt := mvp_compile rest kn tg md] at the fresh name
    [tg := mvp_target_name rest kn] extends any realized model [g] of [rest]
    to a realized model [block_step g tg mt] of [(tg, mt) :: rest]. This is
    the generic plain extension ([ModelGenericBlocks.G.realized_cons_block])
    fed with the target facts of [mvp_compiled_target_environment]. *)

Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICPositivityDefault.
Import MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuard.
Import MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Mutual.Instance.SupportedSpec MetaRocq.SetModel.Mutual.Instance.SupportedDec MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpBodyCheck MetaRocq.SetModel.Nested.ModelNestedGenv MetaRocq.SetModel.Nested.ModelGenericBlocks.
Import MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect.

Set Default Goal Selector "!".

Module ModelNestedStep (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelGenericBlocks.ModelGenericBlocks Z C.
Import L.
Section WithOrc1.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.

(** The decidable MVP checks of one nested block [kn] over [rest], with the
    canonical target name. *)
Definition mvp_block_checksb (rest : global_declarations) kn (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  mvp_source_okb md && mvp_block_okb md && forallb is_assumption md.(ind_params) &&
  mvp_fields_okb rest kn tg md && mvp_copies_validb rest kn tg md &&
  mvp_order_okb false rest kn tg md && mvp_copy_sorts_okb rest kn tg md && mvp_copy_okb rest kn tg md &&
  mvp_deps_okb rest kn tg md && mvp_indexed_okb rest kn tg md.

(** B2: the target step. *)
Theorem nested_target_step {cf : checker_flags} univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} :
  let Σ0 := mk_global_env univs rest retro in
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  NestedMvpIContainer.mvp_cx = false -> NestedMvpIContainer.mvp_ssw = false ->
  wf Σ0 -> realized_env_model Σ0 g -> on_udecl univs md.(ind_universes) ->
  fresh_global kn rest ->
  on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  mvp_block_checksb rest kn md ->
  wf (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) (block_step g tg mt).
Proof.
  intros Σ0 tg mt hcx hsw wfr IH hud fkn onI hck.
  unfold mvp_block_checksb in hck. fold tg in hck.
  move: hck => /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [hsrc hblk] hpa] hfo] hcv] hord] hsorts] hcopy] hdeps] hidx].
  have ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
  have ne : kn <> tg by (intros e; exact (mvp_target_name_neq rest kn (eq_sym e))).
  destruct (mvp_compiled_target_environment (gcc := structural_guard_checker_correct)
              univs retro rest kn tg md wfr hud fkn ftg ne onI hsrc hblk hpa (mvp_indexed_capb_of_okb _ _ _ _ hidx) hfo hcv (mvp_order_capb_of_closed _ _ _ _ hcopy hord) hsorts (mvp_copy_okb_capb _ _ _ _ hcx hcopy hdeps) hdeps (mvp_s2_keys_okb_off _ _ _ _ hsw))
    as [wft [onT [[hsup hpl] _]]].
  split; [exact wft|].
  exact (G.realized_cons_block univs retro tg mt rest g wfr ftg IH hud onT hsup hpl).
Qed.

End WithOrc1.
End ModelNestedStep.
End ModelNestedStep.

(* ---- run 212: host file ModelNestedIndexedRealization.v ---- *)
(** * Realization of indexed MVP blocks (milestone G5, phase 1)

    [ModelNestedBlockRealization.v] realizes the selected bodies of a block
    whose constructors have no indices and non-dependent telescopes, reading
    each non-recursive field in the parameter environment.  This file lifts
    both restrictions, which is what indexed containers ([vec], [All],
    [All_local_env], ...) need: a selected body may have indices, its
    constructors may have result indices, and a constructor field may mention
    the earlier fields (dependent assumption telescopes).  Parameters stay
    uniform: [#|ind_params| = ind_npars], all assumptions.

    The semantics of a selected body is a family indexed by the index values.
    [iblock_operator] works on [nested_pred (nat * (list ZFSet * ZFSet))]:
    (body, index values, value).  Fields are read in the real telescope
    environment (the parameter environment extended by the earlier field
    values), exactly as [ctor_fits] reads them.  A recursive field
    [tInd (kn,b) ui (params ++ idx)] asks the predicate at
    [(b, interp idx, value)].

    - [iblock_fixed_point]: at fitting parameters, a selected body at index
      values [Is] is the joint least fixed point of [iblock_operator]. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker.GuardChecker Require PCUICFixShape.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint NestedFiniteTarget SupportedNestedSpec.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedContainerRealization ModelNestedBlockRealization NestedMvpCompile.
Import ModelNestedIndexedRealization.ModelNestedStep.

(** ** Syntax *)

(** A recursive occurrence of a selected body at the block parameters
    (depth [depth]), followed by arbitrary index arguments. *)
Definition indexed_rec (kn : kername) (sel : nat -> bool) (uv : Instance.t) (n depth : nat) (t : term)
 : option (nat * list term) :=
 match t with
 | tInd ind ui args =>
   if (ind.(inductive_mind) == kn) && sel ind.(inductive_ind) && (ui == uv) &&
      rels_eqb (map (fun p => depth + (n - S p)) (seq 0 n)) (firstn n args)
   then Some (ind.(inductive_ind), skipn n args) else None
 | _ => None
 end.

Inductive ifield_kind :=
 | ik_rec (b : nat) (idx : list term)
 | ik_pi (na : aname) (s1 s2 : sort) (X : term) (b : nat) (idx : list term)
 | ik_fixed.
Definition classify_ifield (kn : kername) (sel : nat -> bool) (uv : Instance.t) (n depth : nat) (t : term) : ifield_kind :=
 match indexed_rec kn sel uv n depth t with
 | Some (b, idx) => ik_rec b idx
 | None =>
   match t with
   | tProd na s1 s2 X B =>
     if Sort.is_propositional s2 then ik_fixed else
     match indexed_rec kn sel uv n (S depth) B with
     | Some (b, idx) => ik_pi na s1 s2 X b idx
     | None => ik_fixed
     end
   | _ => ik_fixed
   end
 end.


Module ModelNestedIndexedRealization (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedStep.ModelNestedStep Z C.
Import L.
Set Default Goal Selector "!".

(** ** The decidable certificate for indexed copies

    The indexed analogue of [nested_copy_certb]: recursive and function
    fields go along [copies] with index arguments
    [it = subst (rev args) q (ic@[ui])]; function domains and fixed fields
    are specialized the same way; constructor result indices too. *)
Section ICertificate.
Context (kn : kername) (md : mutual_inductive_body) (selc : nat -> bool)
 (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool)
 (copies : list nat) (args : list term) (ui : Instance.t).

Definition nested_spec_term q (t : term) : term := subst (List.rev args) q (subst_instance ui t).
Definition nested_idx_certb q (ic it : list term) : bool :=
 forallb (wfm (fun _ => true) (q + md.(ind_npars))) ic && (it == map (nested_spec_term q) ic).
Definition nested_ifield_certb q (tc tt : term) : bool :=
 match classify_ifield kn selc (abstract_instance md.(ind_universes)) md.(ind_npars) q tc,
       classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) q tt with
 | ik_rec b ic, ik_rec j it => (nth_error copies b == Some j) && nested_idx_certb q ic it
 | ik_pi _ s1 s2 X b ic, ik_pi _ s1' s2' X' j it =>
   (nth_error copies b == Some j) && (subst_instance ui s1 == s1') && (subst_instance ui s2 == s2') &&
   wfm (fun _ => true) (q + md.(ind_npars)) X && (X' == nested_spec_term q X) && nested_idx_certb (S q) ic it
 | ik_fixed, ik_fixed =>
   (* G6 (A): [tt] may also be the recognised β-reduct of the specialised
      field ([mvp_beta]), when the redex argument is bound by the field's
      own products with the lambda's (closed) domain. *)
   wfm (fun _ => true) (q + md.(ind_npars)) tc &&
   ((tt == nested_spec_term q tc) ||
    (mvp_beta_okb (mvp_wf 0) (fun _ _ => false) [] (nested_spec_term q tc) &&
     (Some tt == mvp_beta kt (nested_spec_term q tc))))
 | _, _ => false
 end.
Fixpoint nested_ifields_certb q (Tc Tt : context) (ic it : list term) : bool :=
 match Tc, Tt with
 | [], [] => nested_idx_certb q ic it
 | c :: Tc, t :: Tt => nested_ifield_certb q c.(decl_type) t.(decl_type) && nested_ifields_certb (S q) Tc Tt ic it
 | _, _ => false
 end.
Fixpoint nested_ictors_certb (Cc Ct : list constructor_body) : bool :=
 match Cc, Ct with
 | [], [] => true
 | c :: Cc, t :: Ct =>
   nested_ifields_certb 0 (List.rev c.(cstr_args)) (List.rev t.(cstr_args)) c.(cstr_indices) t.(cstr_indices) &&
   nested_ictors_certb Cc Ct
 | _, _ => false
 end.
Definition nested_ibody_certb b j : bool :=
 selc b && selt j &&
 match nth_error md.(ind_bodies) b, nth_error mt.(ind_bodies) j with
 | Some bc, Some bt => nested_ictors_certb bc.(ind_ctors) bt.(ind_ctors)
 | _, _ => false
 end.
Fixpoint nested_icopies_certb b (cs : list nat) : bool :=
 match cs with
 | [] => true
 | j :: cs => nested_ibody_certb b j && nested_icopies_certb (S b) cs
 end.
Definition nested_icopy_certb : bool := nested_icopies_certb 0 copies.

Lemma nested_icopies_certb_nth b0 cs : nested_icopies_certb b0 cs = true ->
 forall k j, nth_error cs k = Some j -> nested_ibody_certb (b0 + k) j = true.
Proof.
 induction cs as [|j' cs IH] in b0 |- *; intros h [|k] j found; cbn in found; try discriminate.
 - injection found as <-. move: h => /= /andP [h _]. now rw Nat.add_0_r.
 - move: h => /= /andP [_ h]. rw -plus_n_Sm. exact (IH (S b0) h k j found).
Qed.
End ICertificate.


Lemma indexed_rec_spec kn sel uv n depth t b idx : indexed_rec kn sel uv n depth t = Some (b, idx) ->
 t = tInd (mkInd kn b) uv (container_args n depth ++ idx) /\ sel b = true.
Proof.
 intro h. destruct t; cbn in h; try discriminate. destruct ind as [mind i]. cbn in h.
 destruct (mind == kn) eqn:same; cbn in h; [|discriminate]. apply eqb_eq in same. subst mind.
 destruct (sel i) eqn:selected; cbn in h; [|discriminate].
 destruct (ui == uv) eqn:inst; cbn in h; [|discriminate]. apply eqb_eq in inst. subst ui.
 destruct (rels_eqb _ (firstn n args)) eqn:rels; [|discriminate]. inversion h; subst b idx.
 split; [|exact selected]. have e := rels_eqb_spec _ _ rels.
 rw -{1}(firstn_skipn n args) e. unfold container_args. now rw map_map.
Qed.
Lemma classify_irec_spec kn sel uv n depth t b idx : classify_ifield kn sel uv n depth t = ik_rec b idx ->
 t = tInd (mkInd kn b) uv (container_args n depth ++ idx) /\ sel b = true.
Proof.
 unfold classify_ifield. destruct (indexed_rec kn sel uv n depth t) as [[b' idx']|] eqn:rec.
 - intro e. inversion e; subst. exact (indexed_rec_spec _ _ _ _ _ _ _ _ rec).
 - intro h. destruct t; try discriminate.
   match type of h with context [Sort.is_propositional ?s] => destruct (Sort.is_propositional s) end; [discriminate|].
   match type of h with context [indexed_rec ?a ?b ?c ?d ?e ?f] => destruct (indexed_rec a b c d e f) as [[]|] end; discriminate.
Qed.
Lemma classify_ipi_spec kn sel uv n depth t na s1 s2 X b idx :
 classify_ifield kn sel uv n depth t = ik_pi na s1 s2 X b idx ->
 t = tProd na s1 s2 X (tInd (mkInd kn b) uv (container_args n (S depth) ++ idx)) /\
 Sort.is_propositional s2 = false /\ sel b = true.
Proof.
 unfold classify_ifield. intro h. destruct (indexed_rec kn sel uv n depth t) as [[]|]; [discriminate|].
 destruct t; try discriminate.
 match type of h with context [Sort.is_propositional ?s] => destruct (Sort.is_propositional s) eqn:prop end; [discriminate|].
 match type of h with context [indexed_rec ?a ?b ?c ?d ?e ?f] => destruct (indexed_rec a b c d e f) as [[b' idx']|] eqn:rec end; [|discriminate].
 inversion h; subst. destruct (indexed_rec_spec _ _ _ _ _ _ _ _ rec) as [-> selected].
 split; [reflexivity|split; [exact prop|exact selected]].
Qed.

(** ** Semantics *)

Definition iblock_field {cf : checker_flags} (g : genv) kn md sel u v
 (P : nested_pred (nat * (list ZFSet * ZFSet))) (q : nat) (E : nat -> ZFSet) (t : term) (a : ZFSet) : SProp :=
 match classify_ifield kn sel (abstract_instance md.(ind_universes)) md.(ind_npars) q t with
 | ik_rec b idx => P (b, (map (interp (g) (subst_instance_valuation u v) E) idx, a))
 | ik_pi _ s1 s2 X b idx =>
   a ∈ interp (g) (subst_instance_valuation u v) E X ⇒
       𝕍 (lvl (subst_instance_valuation u v) (Sort.sort_of_product s1 s2)) ∧
   (∀ d ∈ interp (g) (subst_instance_valuation u v) E X,
     P (b, (map (interp (g) (subst_instance_valuation u v) (scons d E)) idx,
       setAppArr (interp (g) (subst_instance_valuation u v) E X)
          (𝕍 (lvl (subst_instance_valuation u v) (Sort.sort_of_product s1 s2))) a d)))
 | ik_fixed => a ∈ interp (g) (subst_instance_valuation u v) E t
 end.
Fixpoint iblock_fields {cf : checker_flags} (g : genv) kn md sel u v P q (E : nat -> ZFSet)
 (T : context) (values : list ZFSet) : SProp :=
 match T, values with
 | [], [] => TrueS
 | d :: T, a :: values =>
   iblock_field g kn md sel u v P q E d.(decl_type) a ∧ iblock_fields g kn md sel u v P (S q) (scons a E) T values
 | _, _ => FalseS
 end.
Definition iblock_operator {cf : checker_flags} (g : genv) kn md sel u v As
 (P : nested_pred (nat * (list ZFSet * ZFSet))) (bx : nat * (list ZFSet * ZFSet)) : SProp :=
 if sel bx.1 then
   match nth_error md.(ind_bodies) bx.1 with
   | None => FalseS
   | Some body => exS nat (fun k => match nth_error body.(ind_ctors) k with
     | None => FalseS
     | Some cd => exS (list ZFSet) (fun values =>
        iblock_fields g kn md sel u v P 0
          (penv (g) (subst_instance_valuation u v) md As) (List.rev cd.(cstr_args)) values ∧
        (cindices (g) (subst_instance_valuation u v) md cd As values ≡ bx.2.1 ∧
         bx.2.2 ≡ ⟨tag k;enc values⟩))
     end)
   end
 else FalseS.
Definition iblock_original {cf : checker_flags} (g : genv) kn b u v As (Is : list ZFSet) :=
 (g).(g_ind) (mkInd kn b) u v (As ++ Is).

Lemma iblock_fields_mono {cf : checker_flags} g kn md sel u v P Q : nested_le P Q ->
 forall T q E values, iblock_fields g kn md sel u v P q E T values -> iblock_fields g kn md sel u v Q q E T values.
Proof.
 intros grow T. induction T as [|d T IH]; intros q E [|a values]; cbn; try (intro h; exact h).
 intros [h rest]. split; [|exact (IH _ _ _ rest)].
 unfold iblock_field in *. destruct (classify_ifield _ _ _ _ _ _).
 - exact (grow _ h).
 - destruct h as [harr hall]. split; [exact harr|]. intros e he. exact (grow _ (hall e he)).
 - exact h.
Qed.
Lemma iblock_operator_mono {cf : checker_flags} g kn md sel u v As : nested_mono (iblock_operator g kn md sel u v As).
Proof.
 intros P Q grow [b [I x]] step. unfold iblock_operator in *; cbn in *.
 destruct (sel b); [|exact step]. destruct (nth_error md.(ind_bodies) b) as [body|]; [|exact step].
 destruct step as [k step]. exists k. destruct (nth_error body.(ind_ctors) k) as [cd|]; [|exact step].
 destruct step as [values [fit rest]]. exists values. split; [|exact rest].
 exact (iblock_fields_mono g kn md sel u v P Q grow _ _ _ _ fit).
Qed.
Lemma iblock_fields_upgrade {cf : checker_flags} g kn md sel u v P Q T :
 Forall (fun d => d.(decl_body) = None) T -> forall q E values,
 iblock_fields g kn md sel u v P q E T values ->
 (forall q' d a, nth_error T q' = Some d -> nth_error values q' = Some a ->
   iblock_field g kn md sel u v P (q + q')
     (tenv (g) (subst_instance_valuation u v) (firstn q' T) E (firstn q' values)) d.(decl_type) a ->
   iblock_field g kn md sel u v Q (q + q')
     (tenv (g) (subst_instance_valuation u v) (firstn q' T) E (firstn q' values)) d.(decl_type) a) ->
 iblock_fields g kn md sel u v Q q E T values.
Proof.
 induction 1 as [|d T body _ IH]; intros q E [|a values]; cbn; try (intros h _; exact h).
 intros [h rest] upgrade. split.
 - have u0 := upgrade 0 d a eq_refl eq_refl. rw Nat.add_0_r in u0. exact (u0 h).
 - apply (IH (S q) (scons a E) values rest). intros q' d' a' found value.
   have h' := upgrade (S q') d' a' found value. rw -plus_n_Sm in h'. cbn in h'. rw body in h'.
   exact h'.
Qed.
Lemma iblock_fields_length {cf : checker_flags} g kn md sel u v P T : forall q E values,
 iblock_fields g kn md sel u v P q E T values -> #|values| ≡ #|T|.
Proof.
 induction T as [|d T IH]; intros q E [|a values]; cbn; intro h.
 - exact (eqS_refl _).
 - destruct h.
 - destruct h.
 - destruct h as [_ rest]. exact (fequal S (IH _ _ _ rest)).
Qed.

Lemma tenv_prefix g w (T : context) : Forall (fun d => d.(decl_body) = None) T ->
 forall γ values q', q' <= #|T| ->
 forall i, tenv g w T γ values (#|T| - q' + i) ≡ tenv g w (firstn q' T) γ (firstn q' values) i.
Proof.
 induction 1 as [|d T body _ IH]; intros γ values q' bound i.
 - cbn in bound |- *. replace q' with 0 by lia. reflexivity.
 - destruct q' as [|q'].
   + cbn [firstn]. replace (#|d :: T| - 0 + i) with (#|d :: T| + i) by lia. exact (tenv_shift g w _ γ values i).
   + cbn [List.length] in bound |- *. replace (S #|T| - S q' + i) with (#|T| - q' + i) by lia.
     destruct d as [na [bd|] ty]; cbn in body; [discriminate|].
     assert (le : q' <= #|T|) by lia.
     destruct values as [|a values]; cbn.
     * have IH' := IH (scons ∅ γ) [] q' le i. rw firstn_nil in IH'. exact IH'.
     * exact (IH (scons a γ) values q' le i).
Qed.

Lemma bodies_context_assumptions (T : context) : Forall (fun d => d.(decl_body) = None) T ->
 context_assumptions T = #|T|.
Proof. induction 1 as [|d T body _ IH]; [reflexivity|]. destruct d as [na [bd|] ty]; cbn in body |- *; [discriminate|lia]. Qed.
Lemma map_pointwise {A} (f f' : A -> ZFSet) l : (forall x, f x ≡ f' x) -> map f l ≡ map f' l.
Proof. intro h. induction l as [|x l IH]; cbn; [reflexivity|exact (fequal2 cons (h x) IH)]. Qed.
Lemma container_args_length n q : #|container_args n q| = n.
Proof. unfold container_args. now rw length_map length_seq. Qed.

(** The indexed block theory reads the container only through four facts:
    the environment is well formed, the instance has the abstract length,
    the selected bodies are their [ind_sem] (rm_ind) and the recursor of the
    block (rm_rec).  [container_model] (below, run 193) packs
    them; a declared block ([IBlock] below) and the zeta image of a declared
    let-in block both provide them. *)
(** Opaque to [lia], so that only the lemmas reading it depend on it. *)
Definition iblock_inst_len (md : mutual_inductive_body) (u : Instance.t) : Prop :=
 #|u| = #|abstract_instance md.(ind_universes)|.

Section IBlockG.
Context {cf : checker_flags} (g : genv) kn md sel (shape : iblock_shape md sel) u v
 (hok : genv_ok g) (hlen : iblock_inst_len md u)
 (hind : forall b body args, nth_error md.(ind_bodies) b = Some body -> ind_informative body ->
   pars_fit g md (subst_instance_valuation u v) args ->
   g.(g_ind) (mkInd kn b) u v args ≡ ind_sem g md body u v args)
 (hrec : forall P : nat -> list ZFSet -> ZFSet -> SProp, rec_step g kn md u v P ->
   forall j a x, x ∈ g.(g_ind) (mkInd kn j) u v a -> P j a x).
Let n := md.(ind_npars).
Let w := subst_instance_valuation u v.
Let ui : Instance.t := abstract_instance md.(ind_universes).
Let imembers As (bx : nat * (list ZFSet * ZFSet)) := bx.2.2 ∈ iblock_original g kn bx.1 u v As bx.2.1.

Lemma giblock_instance_stable ind l : g.(g_ind) ind ui w l ≡ g.(g_ind) ind u v l.
Proof. exact (abstract_ind_stable g ind _ u v l hok hlen). Qed.

Lemma giblock_penv As : #|As| = n -> forall p, p < n -> penv g w md As (n - S p) ≡ nth p As ∅.
Proof.
 intros length p bound. unfold penv,ptel.
 have count := ibs_count _ _ shape. fold n in count.
 refine (trans (tenv_assumption_context g w md.(ind_params) junk As
   (ibs_parameters _ _ shape) ltac:(lia) (n - S p) ltac:(lia)) _).
 rw rev_nth; [lia|]. now replace (#|As| - S (n - S p)) with p by lia.
Qed.
Lemma giblock_args_interp E As q : #|As| = n -> (forall i, E (q + i) ≡ penv g w md As i) ->
 map (interp g w E) (container_args n q) ≡ As.
Proof.
 intros length shift. unfold container_args. rw map_map. cbn.
 rw -length. apply map_seq_nth. rw length. intros p bound.
 exact (trans (shift (n - S p)) (giblock_penv As length p bound)).
Qed.
Lemma giblock_rec_interp E As q b idx : #|As| = n -> (forall i, E (q + i) ≡ penv g w md As i) ->
 g.(g_ind) (mkInd kn b) ui w (map (interp g w E) (container_args n q ++ idx)) ≡
 iblock_original g kn b u v As (map (interp g w E) idx).
Proof.
 intros length shift. rw map_app.
 refine (trans (fequal (fun l => g.(g_ind) (mkInd kn b) ui w (l ++ map (interp g w E) idx))
   (giblock_args_interp E As q length shift)) _).
 apply giblock_instance_stable.
Qed.
Lemma giblock_field_interp E As q t a : #|As| = n -> (forall i, E (q + i) ≡ penv g w md As i) ->
 a ∈ interp g w E t ↔ iblock_field g kn md sel u v (imembers As) q E t a.
Proof.
 intros length shift. unfold iblock_field. fold n. fold ui.
 destruct (classify_ifield kn sel ui n q t) as [b idx|na s1 s2 X b idx|] eqn:kind.
 - destruct (classify_irec_spec _ _ _ _ _ _ _ _ kind) as [-> _]. cbn [interp].
   have e := giblock_rec_interp E As q b idx length shift.
   split; intro h; [exact (transpS (fun X => a ∈ X) e h)|exact (transpS (fun X => a ∈ X) (sym e) h)].
 - destruct (classify_ipi_spec _ _ _ _ _ _ _ _ _ _ _ _ kind) as [-> [prop _]].
   cbn [interp]. rw prop.
   set (D := interp g w E X).
   set (m := lvl w (Sort.sort_of_product s1 s2)).
   assert (e : setPi m D (fun a' => interp g w (scons a' E) (tInd (mkInd kn b) ui (container_args n (S q) ++ idx)))
     ≡ setPi m D (fun a' => iblock_original g kn b u v As (map (interp g w (scons a' E)) idx))).
   { apply setPi_cong. intros a' _. cbn [interp].
     apply (giblock_rec_interp (scons a' E) As (S q) b idx length). intro i. exact (shift i). }
   split; intro h.
   + have h' := transpS (fun Z => a ∈ Z) e h. unfold setPi in h'. apply ZFincomp in h'. destruct h' as [harr hall].
     split; [exact harr|]. intros d hd. exact (hall d hd).
   + apply (transpS (fun Z => a ∈ Z) (sym e)). destruct h as [harr hall]. unfold setPi. apply ZFincomp.
     split; [exact harr|]. exact hall.
 - split; intro h; exact h.
Qed.
Lemma giblock_tsat As T : #|As| = n -> Forall (fun d => d.(decl_body) = None) T -> forall q γ values,
 (forall i, γ (q + i) ≡ penv g w md As i) ->
 (#|values| ≡ #|T| ∧ tsat g w T γ values) ↔ iblock_fields g kn md sel u v (imembers As) q γ T values.
Proof.
 intros length. induction 1 as [|d T body _ IH]; intros q γ values shift.
 - destruct values as [|a values].
   + split; intros _; [exact ttS|split; [exact (eqS_refl _)|exact ttS]].
   + split; [intros [size _]; destruct (eqS_S_0 _ size)|intro h; destruct h].
 - destruct d as [na [bd|] ty s]; cbn in body; [discriminate|]. cbn.
   destruct values as [|a values].
   + split; [intros [size _]; destruct (eqS_S_0 _ (sym size))|intro h; destruct h].
   + have field := giblock_field_interp γ As q ty a length shift.
     have tail := IH (S q) (scons a γ) values (fun i => shift i).
     split.
     * intros [size [inside fit]]. split; [exact (fstS field inside)|].
       exact (fstS tail (mkAndS (fequal Nat.pred size) fit)).
     * intros [hf ht]. destruct (sndS tail ht) as [size fit]. split; [exact (fequal S size)|].
       split; [exact (sndS field hf)|exact fit].
Qed.
Lemma giblock_lookup b body k cd : sel b = true -> nth_error md.(ind_bodies) b = Some body ->
 nth_error body.(ind_ctors) k = Some cd ->
 Sort.is_propositional body.(ind_sort) = false /\ Forall (fun d => d.(decl_body) = None) (List.rev cd.(cstr_args)).
Proof.
 intros selected bfound cfound. destruct (ibs_bodies _ _ shape b body bfound) as [informative ctors].
 exact (conj informative (ctors k cd cfound selected)).
Qed.
Lemma giblock_fits As b body k cd values indices : #|As| = n -> sel b = true ->
 nth_error md.(ind_bodies) b = Some body -> nth_error body.(ind_ctors) k = Some cd ->
 ctor_fits g w md body As indices k values ↔
 (iblock_fields g kn md sel u v (imembers As) 0 (penv g w md As) (List.rev cd.(cstr_args)) values ∧
  cindices g w md cd As values ≡ indices).
Proof.
 intros length selected bfound cfound.
 destruct (giblock_lookup b body k cd selected bfound cfound) as [_ nd].
 unfold ctor_fits. rw cfound. unfold ctel.
 rw -context_assumptions_rev (bodies_context_assumptions _ nd).
 have tsat_eq := giblock_tsat As (List.rev cd.(cstr_args)) length nd 0 (penv g w md As) values (fun i => eqS_refl _).
 split.
 - intros [size [fit result]]. split; [|exact result]. exact (fstS tsat_eq (mkAndS size fit)).
 - intros [fit result]. destruct (sndS tsat_eq fit) as [size tfit].
   split; [exact size|]. split; [exact tfit|exact result].
Qed.
Lemma giblock_closed As : #|As| = n -> pars_fit g md w As ->
 forall bx, iblock_operator g kn md sel u v As (imembers As) bx -> imembers As bx.
Proof.
 intros length parameters [b [Is x]] step. unfold iblock_operator in step; cbn in step |- *.
 destruct (sel b) eqn:selected; [|destruct step].
 destruct (nth_error md.(ind_bodies) b) as [body|] eqn:bfound; [|destruct step].
 destruct step as [k step]. destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:cfound; [|destruct step].
 destruct step as [values [fit [result code]]].
 destruct (giblock_lookup b body k cd selected bfound cfound) as [informative _].
 assert (inform : ind_informative body).
 { left. intro empty. rw empty nth_error_nil in cfound. discriminate. }
 assert (parameters' : pars_fit g md w (As ++ Is)).
 { apply pars_fit_intro; [exact length|]. destruct parameters as [_ p].
   change n with md.(ind_npars) in length. rw firstn_all2 in p; [lia|]. exact p. }
 have same := hind b body (As ++ Is) bfound inform parameters'.
 unfold iblock_original. apply (transpS (fun X => x ∈ X) (sym same)).
 assert (value : x ≡ ctor_sem md body k u v (As ++ values)).
 { unfold ctor_sem,ctor_val. fold n. rw skipn_all_app_eq; [lia|]. rw informative. exact code. }
 apply (transpS (fun x => x ∈ ind_sem g md body u v (As ++ Is)) (sym value)).
 exact (ind_sem_intro g md body k u v As Is values length
   (sndS (giblock_fits As b body k cd values Is length selected bfound cfound) (mkAndS fit result))).
Qed.

Let least_pred (j : nat) (args : list ZFSet) (x : ZFSet) : SProp :=
 sel j = true -> nested_lfp (iblock_operator g kn md sel u v (firstn n args)) (j, (skipn n args, x)).

Lemma gleast_pred_app j pv iv x : #|pv| = n ->
 least_pred j (pv ++ iv) x -> sel j = true -> nested_lfp (iblock_operator g kn md sel u v pv) (j, (iv, x)).
Proof.
 intros length h selected. have r := h selected.
 rw firstn_app_left in r; [lia|]. rw skipn_all_app_eq in r; [lia|]. exact r.
Qed.

Lemma giblock_recursion pv j idecl k cd values : #|pv| = n ->
 nth_error md.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cd -> sel j = true ->
 iblock_fields g kn md sel u v (imembers pv) 0 (penv g w md pv) (List.rev cd.(cstr_args)) values ->
 rec_ih g kn u v w least_pred cd (tenv g w (ctel cd) (penv g w md pv) values) ->
 iblock_fields g kn md sel u v (nested_lfp (iblock_operator g kn md sel u v pv)) 0 (penv g w md pv)
   (List.rev cd.(cstr_args)) values.
Proof.
 intros length bfound cfound selected fields ih.
 destruct (giblock_lookup j idecl k cd selected bfound cfound) as [_ nd].
 apply (iblock_fields_upgrade _ _ _ _ _ _ _ _ _ nd 0 _ values fields).
 intros q' d a found value field. cbn [Nat.add] in field |- *.
 set (T := List.rev cd.(cstr_args)) in *.
 assert (bound : q' < #|T|) by (apply nth_error_Some; rw found; discriminate).
 set (pos := #|T| - S q').
 assert (lookup : nth_error cd.(cstr_args) pos = Some d).
 { have e := nth_error_rev T q' bound. unfold T in e at 2. rw List.rev_involutive in e.
   rw -e. exact found. }
 assert (dbody : d.(decl_body) = None) by exact (proj1 (Forall_forall _ _) nd d (nth_error_In _ _ found)).
 pose (E := tenv g w (ctel cd) (penv g w md pv) values).
 set (Eq := tenv g w (firstn q' T) (penv g w md pv) (firstn q' values)) in *.
 assert (value_eq : E pos ≡ a) by exact (tenv_assumptions_nth g w T nd (penv g w md pv) values q' a value bound).
 set (F := fun i => E (S pos + i)).
 assert (envE : forall i, F i ≡ Eq i).
 { intro i. unfold F. replace (S pos + i) with (#|T| - q' + i) by (unfold pos; lia).
   exact (tenv_prefix g w T nd _ values q' ltac:(lia) i). }
 assert (shiftEq : forall i, Eq (q' + i) ≡ penv g w md pv i).
 { intro i. unfold Eq. replace (q' + i) with (#|firstn q' T| + i) by (rw length_firstn; lia).
   exact (tenv_shift g w _ _ _ i). }
 assert (shiftF : forall i, F (q' + i) ≡ penv g w md pv i) by (intro i; exact (trans (envE (q' + i)) (shiftEq i))).
 unfold iblock_field in field |- *. fold n in field |- *. fold ui in field |- *.
 destruct (classify_ifield kn sel ui n q' d.(decl_type)) as [b idx|na s1 s2 X b idx|] eqn:kind; [| |exact field].
 - destruct (classify_irec_spec _ _ _ _ _ _ _ _ kind) as [dtype selb].
   have argsF := giblock_args_interp F pv q' length shiftF.
   have idxF := map_pointwise _ _ idx (fun t => interp_ext g w t F Eq envE).
   have ihv := ih pos d [] (mkInd kn b) ui (container_args n q' ++ idx) sProp lookup dbody
     ltac:(rw dtype; reflexivity) eq_refl ∅ empty_in_oneS.
   cbn [uncn tenvn List.length] in ihv. fold F in ihv. rw map_app in ihv.
   assert (mem : E pos ∈ g.(g_ind) (mkInd kn b) u v
       (map (interp g w F) (container_args n q') ++ map (interp g w F) idx)).
   { apply (transpS (fun l => E pos ∈ g.(g_ind) (mkInd kn b) u v l) (sym (fequal2 (@List.app ZFSet) argsF idxF))).
     exact (transpS (fun y => y ∈ iblock_original g kn b u v pv (map (interp g w Eq) idx)) (sym value_eq) field). }
   have r := gleast_pred_app b (map (interp g w F) (container_args n q')) (map (interp g w F) idx) (E pos)
     ltac:(rw length_map container_args_length; reflexivity) (ihv mem) selb.
   apply (transpS (fun y => nested_lfp (iblock_operator g kn md sel u v pv) (b, (map (interp g w Eq) idx, y))) value_eq).
   apply (transpS (fun l => nested_lfp (iblock_operator g kn md sel u v pv) (b, (l, E pos))) idxF).
   apply (transpS (fun l => nested_lfp (iblock_operator g kn md sel u v l) (b, (map (interp g w F) idx, E pos))) argsF).
   exact r.
 - destruct (classify_ipi_spec _ _ _ _ _ _ _ _ _ _ _ _ kind) as [dtype [prop selb]].
   destruct field as [harr hall]. split; [exact harr|]. intros dd hd.
   set (D := interp g w Eq X) in *.
   set (m := lvl w (Sort.sort_of_product s1 s2)) in *.
   assert (he : ⟨ dd ; ∅ ⟩ ∈ dsetp g w 1 d.(decl_type) F).
   { rw dtype. apply (pair_in_dsetp g w 0 na s1 s2 X _ F dd ∅).
     - exact (transpS (fun Z => dd ∈ Z) (sym (interp_ext g w X F Eq envE)) hd).
     - exact empty_in_oneS. }
   have ihv := ih pos d [vass na s1 X] (mkInd kn b) ui (container_args n (S q') ++ idx) s2 lookup dbody
     ltac:(rw dtype; reflexivity) eq_refl ⟨ dd ; ∅ ⟩ he.
   rw dtype in ihv. cbn [uncn tenvn List.length] in ihv. fold F in ihv. rw map_app in ihv.
   set (G := scons (pfst ⟨ dd ; ∅ ⟩) F) in *.
   have argsG := giblock_args_interp G pv (S q') length shiftF.
   have idxG := map_pointwise _ _ idx (fun t => interp_ext g w t G (scons dd Eq) (scons_ext _ _ _ _ (pfst_pair dd ∅) envE)).
   assert (app_eq : app (E pos) (pfst ⟨ dd ; ∅ ⟩) ≡ setAppArr D (𝕍 m) a dd).
   { exact (trans (fequal2 app value_eq (pfst_pair dd ∅)) (app_graph D (𝕍 m) a dd harr hd)). }
   assert (mem : app (E pos) (pfst ⟨ dd ; ∅ ⟩) ∈ g.(g_ind) (mkInd kn b) u v
       (map (interp g w G) (container_args n (S q')) ++ map (interp g w G) idx)).
   { apply (transpS (fun l => app (E pos) (pfst ⟨ dd ; ∅ ⟩) ∈ g.(g_ind) (mkInd kn b) u v l)
       (sym (fequal2 (@List.app ZFSet) argsG idxG))).
     exact (transpS (fun y => y ∈ iblock_original g kn b u v pv (map (interp g w (scons dd Eq)) idx)) (sym app_eq) (hall dd hd)). }
   have r := gleast_pred_app b (map (interp g w G) (container_args n (S q'))) (map (interp g w G) idx)
     (app (E pos) (pfst ⟨ dd ; ∅ ⟩)) ltac:(rw length_map container_args_length; reflexivity) (ihv mem) selb.
   apply (transpS (fun y => nested_lfp (iblock_operator g kn md sel u v pv) (b, (map (interp g w (scons dd Eq)) idx, y))) app_eq).
   apply (transpS (fun l => nested_lfp (iblock_operator g kn md sel u v pv) (b, (l, app (E pos) (pfst ⟨ dd ; ∅ ⟩)))) idxG).
   apply (transpS (fun l => nested_lfp (iblock_operator g kn md sel u v l) (b, (map (interp g w G) idx, app (E pos) (pfst ⟨ dd ; ∅ ⟩)))) argsG).
   exact r.
Qed.

Theorem giblock_least As Is b x : #|As| = n -> sel b = true -> x ∈ iblock_original g kn b u v As Is ->
 nested_lfp (iblock_operator g kn md sel u v As) (b, (Is, x)).
Proof.
 assert (step : rec_step g kn md u v least_pred).
 { intros j idecl k cd pv iv values bfound cfound count parameters fit ih.
   unfold least_pred. rw firstn_app_left; [lia|]. rw skipn_all_app_eq; [lia|]. intro selected.
   destruct (fstS (giblock_fits pv j idecl k cd values iv count selected bfound cfound) fit) as [fields_fit result].
   destruct (giblock_lookup j idecl k cd selected bfound cfound) as [informative _].
   apply (nested_lfp_closed _ (iblock_operator_mono g kn md sel u v pv)).
   unfold iblock_operator; cbn. rw selected bfound. exists k. rw cfound. exists values. split; [|split].
   - exact (giblock_recursion pv j idecl k cd values count bfound cfound selected fields_fit ih).
   - exact result.
   - unfold ctor_val. rw informative. reflexivity. }
 intros length selected member.
 have result := hrec least_pred step b (As ++ Is) x member.
 exact (gleast_pred_app b As Is x length result selected).
Qed.

(** A selected body at fitting parameters, at index values [Is], is the
    least fixed point of the indexed constructor algebra. *)
Theorem giblock_fixed_point As Is b x : #|As| = n -> pars_fit g md w As -> sel b = true ->
 x ∈ iblock_original g kn b u v As Is ↔ nested_lfp (iblock_operator g kn md sel u v As) (b, (Is, x)).
Proof.
 intros length parameters selected. split; [exact (giblock_least As Is b x length selected)|].
 intro least. exact (least (imembers As) (giblock_closed As length parameters)).
Qed.
End IBlockG.

Section IBlock.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g)
 kn md sel (shape : iblock_shape md sel)
 (declared : declared_minductive Σ kn md)
 φ u (instance : consistent_instance_ext (Σ,φ) md.(ind_universes) u)
 v (valid : satisfies v (global_ext_constraints (Σ,φ))).
Let n := md.(ind_npars).
Let w := subst_instance_valuation u v.
Let ui : Instance.t := abstract_instance md.(ind_universes).
Let imembers As (bx : nat * (list ZFSet * ZFSet)) := bx.2.2 ∈ iblock_original g kn bx.1 u v As bx.2.1.

Lemma iblock_decl_ind b body args : nth_error md.(ind_bodies) b = Some body -> ind_informative body ->
 pars_fit g md w args -> g.(g_ind) (mkInd kn b) u v args ≡ ind_sem g md body u v args.
Proof.
 intros bfound inform parameters.
 destruct (rm_ind _ _ modeled φ (mkInd kn b) md body u v args (conj declared bfound) inform instance valid parameters) as [h].
 exact h.
Qed.
Lemma iblock_decl_rec (P : nat -> list ZFSet -> ZFSet -> SProp) : rec_step g kn md u v P ->
 forall j a x, x ∈ g.(g_ind) (mkInd kn j) u v a -> P j a x.
Proof.
 intros step j a x member.
 destruct (rm_rec _ _ modeled φ kn md u v P declared valid (consistent_instance_length instance) step j a x member) as [h].
 exact h.
Qed.
Lemma iblock_instance_stable ind l : g.(g_ind) ind ui w l ≡ g.(g_ind) ind u v l.
Proof. exact (giblock_instance_stable g md u v (rm_ok _ _ modeled) (consistent_instance_length instance) ind l). Qed.

Lemma iblock_penv As : #|As| = n -> forall p, p < n -> penv g w md As (n - S p) ≡ nth p As ∅.
Proof. exact (giblock_penv g kn md sel shape u v As). Qed.
Lemma iblock_args_interp E As q : #|As| = n -> (forall i, E (q + i) ≡ penv g w md As i) ->
 map (interp g w E) (container_args n q) ≡ As.
Proof. exact (giblock_args_interp g kn md sel shape u v E As q). Qed.
Lemma iblock_rec_interp E As q b idx : #|As| = n -> (forall i, E (q + i) ≡ penv g w md As i) ->
 g.(g_ind) (mkInd kn b) ui w (map (interp g w E) (container_args n q ++ idx)) ≡
 iblock_original g kn b u v As (map (interp g w E) idx).
Proof. exact (giblock_rec_interp g kn md sel shape u v (rm_ok _ _ modeled) (consistent_instance_length instance) E As q b idx). Qed.
Lemma iblock_field_interp E As q t a : #|As| = n -> (forall i, E (q + i) ≡ penv g w md As i) ->
 a ∈ interp g w E t ↔ iblock_field g kn md sel u v (imembers As) q E t a.
Proof. exact (giblock_field_interp g kn md sel shape u v (rm_ok _ _ modeled) (consistent_instance_length instance) E As q t a). Qed.
Lemma iblock_tsat As T : #|As| = n -> Forall (fun d => d.(decl_body) = None) T -> forall q γ values,
 (forall i, γ (q + i) ≡ penv g w md As i) ->
 (#|values| ≡ #|T| ∧ tsat g w T γ values) ↔ iblock_fields g kn md sel u v (imembers As) q γ T values.
Proof. exact (giblock_tsat g kn md sel shape u v (rm_ok _ _ modeled) (consistent_instance_length instance) As T). Qed.
Lemma iblock_lookup b body k cd : sel b = true -> nth_error md.(ind_bodies) b = Some body ->
 nth_error body.(ind_ctors) k = Some cd ->
 Sort.is_propositional body.(ind_sort) = false /\ Forall (fun d => d.(decl_body) = None) (List.rev cd.(cstr_args)).
Proof. exact (giblock_lookup md sel shape b body k cd). Qed.
Lemma iblock_fits As b body k cd values indices : #|As| = n -> sel b = true ->
 nth_error md.(ind_bodies) b = Some body -> nth_error body.(ind_ctors) k = Some cd ->
 ctor_fits g w md body As indices k values ↔
 (iblock_fields g kn md sel u v (imembers As) 0 (penv g w md As) (List.rev cd.(cstr_args)) values ∧
  cindices g w md cd As values ≡ indices).
Proof. exact (giblock_fits g kn md sel shape u v (rm_ok _ _ modeled) (consistent_instance_length instance) As b body k cd values indices). Qed.
Lemma iblock_closed As : #|As| = n -> pars_fit g md w As ->
 forall bx, iblock_operator g kn md sel u v As (imembers As) bx -> imembers As bx.
Proof. exact (giblock_closed g kn md sel shape u v (rm_ok _ _ modeled) (consistent_instance_length instance) iblock_decl_ind As). Qed.

Let least_pred (j : nat) (args : list ZFSet) (x : ZFSet) : SProp :=
 sel j = true -> nested_lfp (iblock_operator g kn md sel u v (firstn n args)) (j, (skipn n args, x)).

Lemma least_pred_app j pv iv x : #|pv| = n ->
 least_pred j (pv ++ iv) x -> sel j = true -> nested_lfp (iblock_operator g kn md sel u v pv) (j, (iv, x)).
Proof. exact (gleast_pred_app g kn md sel u v j pv iv x). Qed.

Lemma iblock_recursion pv j idecl k cd values : #|pv| = n ->
 nth_error md.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cd -> sel j = true ->
 iblock_fields g kn md sel u v (imembers pv) 0 (penv g w md pv) (List.rev cd.(cstr_args)) values ->
 rec_ih g kn u v w least_pred cd (tenv g w (ctel cd) (penv g w md pv) values) ->
 iblock_fields g kn md sel u v (nested_lfp (iblock_operator g kn md sel u v pv)) 0 (penv g w md pv)
   (List.rev cd.(cstr_args)) values.
Proof. exact (giblock_recursion g kn md sel shape u v pv j idecl k cd values). Qed.

Theorem iblock_least As Is b x : #|As| = n -> sel b = true -> x ∈ iblock_original g kn b u v As Is ->
 nested_lfp (iblock_operator g kn md sel u v As) (b, (Is, x)).
Proof. exact (giblock_least g kn md sel shape u v (rm_ok _ _ modeled) (consistent_instance_length instance) iblock_decl_rec As Is b x). Qed.

(** A selected body at fitting parameters, at index values [Is], is the
    least fixed point of the indexed constructor algebra. *)
Theorem iblock_fixed_point As Is b x : #|As| = n -> pars_fit g md w As -> sel b = true ->
 x ∈ iblock_original g kn b u v As Is ↔ nested_lfp (iblock_operator g kn md sel u v As) (b, (Is, x)).
Proof. exact (giblock_fixed_point g kn md sel shape u v (rm_ok _ _ modeled) (consistent_instance_length instance) iblock_decl_ind iblock_decl_rec As Is b x). Qed.
End IBlock.

(** ** Run 193: the container model of a block (moved from ModelNestedContainerModel.v, now removed)

    The indexed block theory ([IBlockG]) reads a container block only
    through [container_model]; [container_model_decl] is the declared
    instance, [container_model_zeta] (ModelNestedZetaBlock.v) the zeta
    image of a let-in block. *)
Record container_model (g : genv) (kn : kername) (md : mutual_inductive_body) (u : Instance.t) (v : valuation) : Prop := {
  cm_ok : genv_ok g;
  cm_len : iblock_inst_len md u;
  cm_ind : forall b body args, nth_error md.(ind_bodies) b = Some body -> ind_informative body ->
    pars_fit g md (subst_instance_valuation u v) args ->
    g.(g_ind) (mkInd kn b) u v args ≡ ind_sem g md body u v args;
  cm_rec : forall P : nat -> list ZFSet -> ZFSet -> SProp, rec_step g kn md u v P ->
    forall j a x, x ∈ g.(g_ind) (mkInd kn j) u v a -> P j a x }.

Lemma container_model_decl {cf : checker_flags} Σ g (modeled : realized_env_model Σ g) kn md
  (declared : declared_minductive Σ kn md) φ u (instance : consistent_instance_ext (Σ, φ) md.(ind_universes) u)
  v (valid : satisfies v (global_ext_constraints (Σ, φ))) : container_model g kn md u v.
Proof.
  split.
  - exact (rm_ok _ _ modeled).
  - exact (consistent_instance_length instance).
  - exact (iblock_decl_ind Σ g modeled kn md declared φ u instance v valid).
  - exact (iblock_decl_rec Σ g modeled kn md declared φ u instance v valid).
Qed.

(** ** The indexed block theory over a container model *)
Section CM.
Context {cf : checker_flags} (g : genv) kn md sel (shape : iblock_shape md sel) u v (cm : container_model g kn md u v).

Theorem cm_iblock_fixed_point As Is b x : #|As| = md.(ind_npars) ->
  pars_fit g md (subst_instance_valuation u v) As -> sel b = true ->
  x ∈ iblock_original g kn b u v As Is ↔ nested_lfp (iblock_operator g kn md sel u v As) (b, (Is, x)).
Proof. exact (giblock_fixed_point g kn md sel shape u v (cm_ok _ _ _ _ _ cm) (cm_len _ _ _ _ _ cm) (cm_ind _ _ _ _ _ cm) (cm_rec _ _ _ _ _ cm) As Is b x). Qed.

Theorem cm_iblock_least As Is b x : #|As| = md.(ind_npars) -> sel b = true -> x ∈ iblock_original g kn b u v As Is ->
  nested_lfp (iblock_operator g kn md sel u v As) (b, (Is, x)).
Proof. exact (giblock_least g kn md sel shape u v (cm_ok _ _ _ _ _ cm) (cm_len _ _ _ _ _ cm) (cm_rec _ _ _ _ _ cm) As Is b x). Qed.

Lemma cm_iblock_rec_interp E As q b idx : #|As| = md.(ind_npars) ->
  (forall i, E (q + i) ≡ penv g (subst_instance_valuation u v) md As i) ->
  g.(g_ind) (mkInd kn b) (abstract_instance md.(ind_universes)) (subst_instance_valuation u v)
    (map (interp g (subst_instance_valuation u v) E) (container_args md.(ind_npars) q ++ idx)) ≡
  iblock_original g kn b u v As (map (interp g (subst_instance_valuation u v) E) idx).
Proof. exact (giblock_rec_interp g kn md sel shape u v (cm_ok _ _ _ _ _ cm) (cm_len _ _ _ _ _ cm) E As q b idx). Qed.
Lemma cm_iblock_closed As : #|As| = md.(ind_npars) -> pars_fit g md (subst_instance_valuation u v) As ->
 forall bx, iblock_operator g kn md sel u v As (fun bx => bx.2.2 ∈ iblock_original g kn bx.1 u v As bx.2.1) bx ->
 bx.2.2 ∈ iblock_original g kn bx.1 u v As bx.2.1.
Proof. exact (giblock_closed g kn md sel shape u v (cm_ok _ _ _ _ _ cm) (cm_len _ _ _ _ _ cm) (cm_ind _ _ _ _ _ cm) As). Qed.
End CM.

Lemma ipi_field_transport (P Q : ZFSet -> ZFSet -> SProp) a D D' (m m' : nat) : D ≡ D' -> m ≡ m' ->
 (forall d y, P d y -> Q d y) ->
 (a ∈ D ⇒ 𝕍 m ∧ (∀ d ∈ D, P d (setAppArr D (𝕍 m) a d))) -> (a ∈ D' ⇒ 𝕍 m' ∧ (∀ d ∈ D', Q d (setAppArr D' (𝕍 m') a d))).
Proof.
 intros eD em step h. apply (transpS (fun D' => a ∈ D' ⇒ 𝕍 m' ∧ (∀ d ∈ D', Q d (setAppArr D' (𝕍 m') a d))) eD).
 apply (transpS (fun m' => a ∈ D ⇒ 𝕍 m' ∧ (∀ d ∈ D, Q d (setAppArr D (𝕍 m') a d))) em).
 destruct h as [harr hall]. split; [exact harr|]. intros d hd. exact (step _ _ (hall d hd)).
Qed.

(** ** Transport between an indexed container block and its copy *)
Section ITransport.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g)
 kn md selc (shc : iblock_shape md selc) (declared_c : declared_minductive Σ kn md)
 kt mt selt (sht : iblock_shape mt selt) (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 uc (instc : consistent_instance_ext (Σ,φ) md.(ind_universes) uc)
 ut (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (copies : list nat) (As Bs : list ZFSet).
Let wc := subst_instance_valuation uc v.
Let wt := subst_instance_valuation ut v.

Definition icopy_rel b j : SProp :=
 match nth_error copies b with Some j' => if Nat.eqb j j' then TrueS else FalseS | None => FalseS end.
Lemma icopy_rel_elim b j (Q : SProp) : icopy_rel b j -> (nth_error copies b = Some j -> Q) -> Q.
Proof.
 unfold icopy_rel. destruct (nth_error copies b) as [j'|]; [|intros []].
 destruct (Nat.eqb_spec j j'); [subst; intros _ h; exact (h eq_refl)|intros []].
Qed.

(** Field correspondence at depth [q] between the environments [Ec] and
    [Et]: recursive fields go along [copies] with equal index values;
    functions go to functions from the same domain and at the same level,
    with equal index values at every argument; fixed fields have equal
    semantics. *)
Definition ifield_corr q (Ec Et : nat -> ZFSet) (tc tt : term) : SProp :=
 match classify_ifield kn selc (abstract_instance md.(ind_universes)) md.(ind_npars) q tc,
       classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) q tt with
 | ik_rec b ic, ik_rec j it => icopy_rel b j ∧ map (interp g wc Ec) ic ≡ map (interp g wt Et) it
 | ik_pi _ s1 s2 X b ic, ik_pi _ s1' s2' X' j it =>
   icopy_rel b j ∧ (lvl wc (Sort.sort_of_product s1 s2) ≡ lvl wt (Sort.sort_of_product s1' s2')) ∧
   (interp g wc Ec X ≡ interp g wt Et X') ∧
   forall d, map (interp g wc (scons d Ec)) ic ≡ map (interp g wt (scons d Et)) it
 | ik_fixed, ik_fixed => interp g wc Ec tc ≡ interp g wt Et tt
 | _, _ => FalseS
 end.
(** Fields correspond at every value of the earlier fields; at the end the
    constructor indices agree. *)
Fixpoint ifields_corr q (Tc Tt : context) (ic it : list term) (Ec Et : nat -> ZFSet) : SProp :=
 match Tc, Tt with
 | [], [] => map (interp g wc Ec) ic ≡ map (interp g wt Et) it
 | c :: Tc, t :: Tt => ifield_corr q Ec Et c.(decl_type) t.(decl_type) ∧
    forall a, ifields_corr (S q) Tc Tt ic it (scons a Ec) (scons a Et)
 | _, _ => FalseS
 end.
Fixpoint ictors_corr (Cc Ct : list constructor_body) : SProp :=
 match Cc, Ct with
 | [], [] => TrueS
 | c :: Cc, t :: Ct =>
   ifields_corr 0 (List.rev c.(cstr_args)) (List.rev t.(cstr_args)) c.(cstr_indices) t.(cstr_indices)
     (penv g wc md As) (penv g wt mt Bs) ∧ ictors_corr Cc Ct
 | _, _ => FalseS
 end.
(** The correspondence certificate between an indexed container block and
    its copy. *)
Definition iblocks_corr : SProp := forall b j, nth_error copies b = Some j ->
 if selc b && selt j then
   match nth_error md.(ind_bodies) b, nth_error mt.(ind_bodies) j with
   | Some bc, Some bt => ictors_corr bc.(ind_ctors) bt.(ind_ctors)
   | _, _ => FalseS
   end
 else FalseS.

Lemma ictors_corr_left Cc Ct k cc : ictors_corr Cc Ct -> nth_error Cc k = Some cc ->
 match nth_error Ct k with
 | Some ct => ifields_corr 0 (List.rev cc.(cstr_args)) (List.rev ct.(cstr_args)) cc.(cstr_indices) ct.(cstr_indices)
     (penv g wc md As) (penv g wt mt Bs)
 | None => FalseS end.
Proof.
 induction Cc as [|c Cc IH] in Ct,k |- *; intros h found; [destruct k; discriminate|].
 destruct Ct as [|t Ct]; [destruct h|]. destruct h as [hf hr]. destruct k as [|k]; cbn in found |- *.
 - inversion found; subst cc. exact hf.
 - exact (IH Ct k hr found).
Qed.
Lemma ictors_corr_right Cc Ct k ct : ictors_corr Cc Ct -> nth_error Ct k = Some ct ->
 match nth_error Cc k with
 | Some cc => ifields_corr 0 (List.rev cc.(cstr_args)) (List.rev ct.(cstr_args)) cc.(cstr_indices) ct.(cstr_indices)
     (penv g wc md As) (penv g wt mt Bs)
 | None => FalseS end.
Proof.
 induction Ct as [|t Ct IH] in Cc,k |- *; intros h found; [destruct k; discriminate|].
 destruct Cc as [|c Cc]; [destruct h|]. destruct h as [hf hr]. destruct k as [|k]; cbn in found |- *.
 - inversion found; subst ct. exact hf.
 - exact (IH Cc k hr found).
Qed.

Lemma ifields_transport_fwd (Pc Pt : nested_pred (nat * (list ZFSet * ZFSet))) :
 (forall b Is a, Pc (b,(Is,a)) -> forall j, nth_error copies b = Some j -> Pt (j,(Is,a))) ->
 forall Tc Tt ic it q Ec Et values Is,
 Forall (fun d => d.(decl_body) = None) Tc -> Forall (fun d => d.(decl_body) = None) Tt ->
 ifields_corr q Tc Tt ic it Ec Et ->
 iblock_fields g kn md selc uc v Pc q Ec Tc values ->
 map (interp g wc (tenv g wc Tc Ec values)) ic ≡ Is ->
 iblock_fields g kt mt selt ut v Pt q Et Tt values ∧ map (interp g wt (tenv g wt Tt Et values)) it ≡ Is.
Proof.
 intros step Tc. induction Tc as [|d Tc IH]; intros [|e Tt] ic it q Ec Et values Is nc nt corr fields hi.
 - destruct values; [|destruct fields]. split; [exact fields|]. exact (trans (sym corr) hi).
 - destruct corr.
 - destruct corr.
 - destruct values as [|a values]; [destruct fields|].
   inversion nc as [|? ? bd nc']; subst. inversion nt as [|? ? be nt']; subst.
   cbn in hi |- *. rw bd in hi. rw be.
   destruct corr as [fc rest]. destruct fields as [ff fr].
   destruct (IH Tt ic it (S q) _ _ values Is nc' nt' (rest a) fr hi) as [fr' hi'].
   split; [split; [|exact fr']|exact hi'].
   unfold ifield_corr, iblock_field in *. fold wc wt in ff |- *.
   destruct (classify_ifield kn selc _ _ q _) as [b ic'|na s1 s2 X b ic'|];
     destruct (classify_ifield kt selt _ _ q _) as [j it'|na' s1' s2' X' j it'|]; try solve [destruct fc].
   + destruct fc as [cr ei].
     apply (transpS (fun Is => Pt (j, (Is, a))) ei).
     exact (icopy_rel_elim b j _ cr (fun e => step b _ a ff j e)).
   + destruct fc as [cr [em [eD ei]]].
     refine (ipi_field_transport (fun d y => Pc (b, (map (interp g wc (scons d Ec)) ic', y)))
       (fun d y => Pt (j, (map (interp g wt (scons d Et)) it', y))) a _ _ _ _ eD em _ ff).
     intros d0 y hy. apply (transpS (fun Is => Pt (j, (Is, y))) (ei d0)).
     exact (icopy_rel_elim b j _ cr (fun e => step b _ y hy j e)).
   + exact (transpS (fun X => a ∈ X) fc ff).
Qed.
Lemma ifields_transport_bwd (Pc Pt : nested_pred (nat * (list ZFSet * ZFSet))) :
 (forall j Is a, Pt (j,(Is,a)) -> forall b, nth_error copies b = Some j -> Pc (b,(Is,a))) ->
 forall Tc Tt ic it q Ec Et values Is,
 Forall (fun d => d.(decl_body) = None) Tc -> Forall (fun d => d.(decl_body) = None) Tt ->
 ifields_corr q Tc Tt ic it Ec Et ->
 iblock_fields g kt mt selt ut v Pt q Et Tt values ->
 map (interp g wt (tenv g wt Tt Et values)) it ≡ Is ->
 iblock_fields g kn md selc uc v Pc q Ec Tc values ∧ map (interp g wc (tenv g wc Tc Ec values)) ic ≡ Is.
Proof.
 intros step Tc. induction Tc as [|d Tc IH]; intros [|e Tt] ic it q Ec Et values Is nc nt corr fields hi.
 - destruct values; [|destruct fields]. split; [exact fields|]. exact (trans corr hi).
 - destruct corr.
 - destruct corr.
 - destruct values as [|a values]; [destruct fields|].
   inversion nc as [|? ? bd nc']; subst. inversion nt as [|? ? be nt']; subst.
   cbn in hi |- *. rw be in hi. rw bd.
   destruct corr as [fc rest]. destruct fields as [ff fr].
   destruct (IH Tt ic it (S q) _ _ values Is nc' nt' (rest a) fr hi) as [fr' hi'].
   split; [split; [|exact fr']|exact hi'].
   unfold ifield_corr, iblock_field in *. fold wc wt in ff |- *.
   destruct (classify_ifield kn selc _ _ q _) as [b ic'|na s1 s2 X b ic'|];
     destruct (classify_ifield kt selt _ _ q _) as [j it'|na' s1' s2' X' j it'|]; try solve [destruct fc].
   + destruct fc as [cr ei].
     apply (transpS (fun Is => Pc (b, (Is, a))) (sym ei)).
     exact (icopy_rel_elim b j _ cr (fun e => step j _ a ff b e)).
   + destruct fc as [cr [em [eD ei]]].
     refine (ipi_field_transport (fun d y => Pt (j, (map (interp g wt (scons d Et)) it', y)))
       (fun d y => Pc (b, (map (interp g wc (scons d Ec)) ic', y))) a _ _ _ _ (sym eD) (sym em) _ ff).
     intros d0 y hy. apply (transpS (fun Is => Pc (b, (Is, y))) (sym (ei d0))).
     exact (icopy_rel_elim b j _ cr (fun e => step j _ y hy b e)).
   + exact (transpS (fun X => a ∈ X) (sym fc) ff).
Qed.

Theorem iblock_transport_fwd : iblocks_corr -> forall b Is x,
 nested_lfp (iblock_operator g kn md selc uc v As) (b,(Is,x)) ->
 forall j, nth_error copies b = Some j -> nested_lfp (iblock_operator g kt mt selt ut v Bs) (j,(Is,x)).
Proof.
 intros corr b Is x least.
 refine (least (fun bx => forall j, nth_error copies bx.1 = Some j ->
   nested_lfp (iblock_operator g kt mt selt ut v Bs) (j,bx.2)) _).
 intros [b' [Is' x']] step j e. unfold iblock_operator in step; cbn in step |- *.
 have c := corr b' j e. revert c.
 destruct (selc b') eqn:sb; [|destruct step]. destruct (selt j) eqn:st; cbn; intro c; [|destruct c].
 destruct (nth_error md.(ind_bodies) b') as [bc|] eqn:fb; [|destruct step].
 destruct (nth_error mt.(ind_bodies) j) as [bt|] eqn:ft; [|destruct c].
 destruct step as [k step]. destruct (nth_error bc.(ind_ctors) k) as [cc|] eqn:fk; [|destruct step].
 destruct step as [values [fields [hi code]]].
 have c' := ictors_corr_left _ _ k cc c fk. revert c'.
 destruct (nth_error bt.(ind_ctors) k) as [ct|] eqn:tk; intro c'; [|destruct c'].
 have nc := proj2 (ibs_bodies _ _ shc b' bc fb) k cc fk sb.
 have nt := proj2 (ibs_bodies _ _ sht j bt ft) k ct tk st.
 destruct (ifields_transport_fwd (fun bx => forall j, nth_error copies bx.1 = Some j ->
     nested_lfp (iblock_operator g kt mt selt ut v Bs) (j,bx.2)) _ (fun b0 Is0 a h j0 e0 => h j0 e0) _ _ _ _ 0 _ _ values Is' nc nt c' fields hi)
   as [fields' hi'].
 apply (nested_lfp_closed _ (iblock_operator_mono g kt mt selt ut v Bs)).
 unfold iblock_operator; cbn. rw st ft. exists k. rw tk. exists values.
 split; [exact fields'|split; [exact hi'|exact code]].
Qed.
Theorem iblock_transport_bwd : iblocks_corr -> forall j Is x,
 nested_lfp (iblock_operator g kt mt selt ut v Bs) (j,(Is,x)) ->
 forall b, nth_error copies b = Some j -> nested_lfp (iblock_operator g kn md selc uc v As) (b,(Is,x)).
Proof.
 intros corr j Is x least.
 refine (least (fun jx => forall b, nth_error copies b = Some jx.1 ->
   nested_lfp (iblock_operator g kn md selc uc v As) (b,jx.2)) _).
 intros [j' [Is' x']] step b e. unfold iblock_operator in step; cbn in step |- *.
 have c := corr b j' e. revert c.
 destruct (selt j') eqn:st; [|destruct step]. destruct (selc b) eqn:sb; cbn; intro c; [|destruct c].
 destruct (nth_error mt.(ind_bodies) j') as [bt|] eqn:ft; [|destruct step].
 destruct (nth_error md.(ind_bodies) b) as [bc|] eqn:fb; [|destruct c].
 destruct step as [k step]. destruct (nth_error bt.(ind_ctors) k) as [ct|] eqn:tk; [|destruct step].
 destruct step as [values [fields [hi code]]].
 have c' := ictors_corr_right _ _ k ct c tk. revert c'.
 destruct (nth_error bc.(ind_ctors) k) as [cc|] eqn:fk; intro c'; [|destruct c'].
 have nc := proj2 (ibs_bodies _ _ shc b bc fb) k cc fk sb.
 have nt := proj2 (ibs_bodies _ _ sht j' bt ft) k ct tk st.
 destruct (ifields_transport_bwd _ (fun jx => forall b, nth_error copies b = Some jx.1 ->
     nested_lfp (iblock_operator g kn md selc uc v As) (b,jx.2)) (fun j0 Is0 a h b0 e0 => h b0 e0) _ _ _ _ 0 _ _ values Is' nc nt c' fields hi)
   as [fields' hi'].
 apply (nested_lfp_closed _ (iblock_operator_mono g kn md selc uc v As)).
 unfold iblock_operator; cbn. rw sb fb. exists k. rw fk. exists values.
 split; [exact fields'|split; [exact hi'|exact code]].
Qed.

(** Two corresponding indexed block shapes have equal semantics along
    [copies], at every index value, at any universe instances. *)
Theorem iblock_realization b j Is : iblocks_corr ->
 #|As| = md.(ind_npars) -> pars_fit g md wc As ->
 #|Bs| = mt.(ind_npars) -> pars_fit g mt wt Bs ->
 nth_error copies b = Some j ->
 iblock_original g kt j ut v Bs Is ≡ iblock_original g kn b uc v As Is.
Proof.
 intros corr lc pc lt pt e. have c := corr b j e. revert c.
 destruct (selc b) eqn:sb; [|intros []]. destruct (selt j) eqn:st; intro c; [|destruct c].
 have fc := iblock_fixed_point Σ g modeled kn md selc shc declared_c φ uc instc v valid As Is b.
 have ft := iblock_fixed_point Σ g modeled kt mt selt sht declared_t φ ut instt v valid Bs Is j.
 apply ZFext; intros x member.
 - apply (sndS (fc x lc pc sb)).
   exact (iblock_transport_bwd corr j Is x (fstS (ft x lt pt st) member) b e).
 - apply (sndS (ft x lt pt st)).
   exact (iblock_transport_fwd corr b Is x (fstS (fc x lc pc sb) member) j e).
Qed.
End ITransport.

End ModelNestedIndexedRealization.
