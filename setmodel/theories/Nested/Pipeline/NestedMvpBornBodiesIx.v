(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax.
Require MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpCompileIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.Typing.PCUICWeakeningTyp.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.SetModel.Nested.SupportedNestedSpec.
Require MetaRocq.SetModel.Nested.NestedStagedTyping MetaRocq.SetModel.Nested.NestedMvpCvLead.
Require MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpILead.
Require MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenD15.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornL11.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLevels MetaRocq.SetModel.Nested.NestedMvpBodyCheck.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinalStep.
Require MetaRocq.SetModel.Nested.NestedMvpCapT MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOrigBx.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorAsm MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFieldCkC MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN15.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLp MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN2Bridge.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLeadGx2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLx.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOld MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornTyping.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecksN3 MetaRocq.SetModel.Nested.NestedMvpLateG.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtor MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodyFinalU2.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCopiesG Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Require MetaRocq.PCUIC.PCUICWeakeningEnv MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.PCUIC.PCUICInductiveRenaming.
Require MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect MetaRocq.SetModel.Nested.NestedMvpConv.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxC MetaRocq.SetModel.Nested.NestedMvpShareChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxAll MetaRocq.SetModel.Nested.NestedMvpBetaChain.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornSortEq MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornUp.
Require MetaRocq.SetModel.Nested.NestedMvpArgsMt MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgUp.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpen MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN5 MetaRocq.SetModel.Nested.Pipeline.NestedMvpRechainD.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpRechainTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ11.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ12 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN12.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ13 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN14.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ14 MetaRocq.SetModel.Nested.Pipeline.NestedMvpConvRup.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIdx.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornKeyS MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLeadGx.
Require MetaRocq.SetModel.Nested.NestedMvpInferP MetaRocq.SetModel.Nested.Pipeline.NestedMvpConvRup2.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornL10 MetaRocq.SetModel.Nested.NestedMvpBetaMt.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornMt MetaRocq.SetModel.Nested.Pipeline.NestedMvpConvD10.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFields MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornMtB.
Require MetaRocq.SetModel.Nested.NestedSupportedTarget MetaRocq.SetModel.Nested.ModelNestedBlockRealization.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBody MetaRocq.SetModel.Nested.ModelNestedGenv.
Require MetaRocq.SetModel.Mutual.NestedInductiveRenaming MetaRocq.SetModel.Nested.NestedMvpTyping.
Require MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpNormPass.
Require MetaRocq.SetModel.Nested.NestedMvpNctConv MetaRocq.SetModel.Nested.NestedMvpXOracle.
Require MetaRocq.SetModel.Nested.NestedMvpBetaX MetaRocq.SetModel.Nested.Pipeline.NestedMvpXOracleS.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornL12 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornL15.
Require MetaRocq.Common.UniversesDec MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuard.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniform MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniformCheck2.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniformCheck2Sound MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpOnInd.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpIndSortsB MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinalStepIx.

Module NestedMvpBodyCheckAr.
(** * Run 134 (T1, D133-1 (c), layer 2b): body checks only see the arities
    of the declared block

    [nested_body_check Σ source target md ...] reads the declared block [md]
    through [arities_env Σ target md], its universes, its finiteness and the
    validity of the fields; validity only looks up bodies for their
    [ind_realargs].  All of these are functions of [arities_decl md].  So a
    body check transfers between two blocks with the same arities; with
    [mvp_bshare_ix_arities] (NestedMvpBornArIx.v) every body check proved
    over the block of the OLD originals and the G2 copies holds over the G2
    block, which differs only in the constructors of its originals.
    Additive. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking.
Set Default Goal Selector "!".

Section ArTransfer.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}.
Context (md1 md2 : mutual_inductive_body) (h : arities_decl md1 = arities_decl md2).

Lemma ar_universes : md1.(ind_universes) = md2.(ind_universes).
Proof. exact (f_equal ind_universes h). Qed.

Lemma ar_finite : md1.(ind_finite) = md2.(ind_finite).
Proof. exact (f_equal ind_finite h). Qed.

Lemma ar_abstract_instance : abstract_ind_instance md1 = abstract_ind_instance md2.
Proof. unfold abstract_ind_instance. now rewrite ar_universes. Qed.

Lemma ar_env (Σ : global_env_ext) target : arities_env Σ target md1 = arities_env Σ target md2.
Proof. unfold arities_env. now rewrite h. Qed.

Lemma ar_nth i : option_map arities_body (nth_error md1.(ind_bodies) i) =
  option_map arities_body (nth_error md2.(ind_bodies) i).
Proof. rewrite <- !nth_error_map. exact (f_equal (fun l => nth_error l i) (f_equal ind_bodies h)). Qed.

Lemma ar_nth_some i b1 : nth_error md1.(ind_bodies) i = Some b1 ->
  ∑ b2, nth_error md2.(ind_bodies) i = Some b2 × ind_realargs b2 = ind_realargs b1.
Proof.
  intros e. pose proof (ar_nth i) as hn. rewrite e in hn.
  destruct (nth_error md2.(ind_bodies) i) as [b2|]; [|discriminate].
  exists b2. split; [reflexivity|].
  cbn in hn. assert (hb : ind_type b1 = ind_type b2) by (injection hn; intros; congruence).
  unfold ind_realargs. now rewrite hb.
Qed.

Lemma ar_field_valid source target o Γ v :
  nested_field_valid source target md1 o Γ v -> nested_field_valid source target md2 o Γ v.
Proof.
  induction 1 as [Γ t ht | Γ i args body hi lookup len args_ok |
   Γ ind v parameters captures indices copy body foreign lookup len args_ok |
   Γ na sA sB A body hA valid IH].
  - now constructor.
  - destruct (ar_nth_some _ _ lookup) as [b2 [e2 er]].
    econstructor; [exact hi|exact e2|now rewrite er|exact args_ok].
  - destruct (ar_nth_some _ _ lookup) as [b2 [e2 er]].
    econstructor; [exact foreign|exact e2|now rewrite er|exact args_ok].
  - now constructor.
Qed.

Lemma ar_constructor_valid source target o Γ v :
  nested_constructor_valid source target md1 o Γ v -> nested_constructor_valid source target md2 o Γ v.
Proof.
  induction 1 as [Γ args hargs | Γ na sA sB field rest hf hr IH].
  - now constructor.
  - constructor; [now apply ar_field_valid|]. rewrite <- ar_abstract_instance. exact IH.
Qed.

Lemma ar_constructor_check Σ source target o params result view ctor :
  nested_constructor_check Σ source target md1 o params result view ctor ->
  nested_constructor_check Σ source target md2 o params result view ctor.
Proof.
  intros [cv cu ct ci]. constructor.
  - now apply ar_constructor_valid.
  - rewrite <- ar_abstract_instance. exact cu.
  - rewrite <- ar_abstract_instance, <- ar_env. exact ct.
  - rewrite <- ar_abstract_instance, <- ar_env. exact ci.
Qed.

Theorem ar_body_check Σ source target o params result view :
  nested_body_check Σ source target md1 o params result view ->
  nested_body_check Σ source target md2 o params result view.
Proof.
  intros [ba bc bs br]. constructor.
  - rewrite <- ar_abstract_instance. exact ba.
  - eapply All_impl; [exact bc|]. intros ctor. apply ar_constructor_check.
  - rewrite <- ar_abstract_instance, <- ar_finite. exact bs.
  - exact br.
Qed.

Theorem ar_body_checks Σ source target o params l k :
  Alli (nested_body_check Σ source target md1 o params) k l ->
  Alli (nested_body_check Σ source target md2 o params) k l.
Proof.
  intros ha. eapply Alli_impl; [exact ha|]. intros n x. apply ar_body_check.
Qed.

End ArTransfer.
End NestedMvpBodyCheckAr.

Module NestedMvpBornArIx.
(** * Run 134 (T1, D133-1 (c), layer 2a): the G2 block has the arities of
    the old originals over the G2 copies

    The G2 share [mvp_share_ix] differs from the old one in its keys (hence
    its copies) and in the constructors of its originals; the originals
    themselves have the old name, captures, indices, sort, elimination and
    relevance.  So the declaration block of the G2 share has the same
    [arities_decl] (hence the same [arities_env]) and the same source block
    [mvp_src_block] as the block of the OLD originals over the G2 copies.
    This is the part of the per-field hybrid that transfers the arity level
    (the typing environment [Σt] of every old copy/original lemma) for free.
    Additive. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Import MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpCompileIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu.
Set Default Goal Selector "!".

(** The arity projection of a body view. *)
Definition nbv_arity (v : nested_body_view) :=
  (v.(nbv_name), v.(nbv_captures), v.(nbv_indices), v.(nbv_sort), v.(nbv_elimination), v.(nbv_relevance)).

Section Generic.
Context (target : kername) (univs : universes_decl) (params : list nested_binder).

Lemma nested_declaration_body_arities u n r v1 v2 : nbv_arity v1 = nbv_arity v2 ->
  arities_body (nested_declaration_body target u n params r v1) =
  arities_body (nested_declaration_body target u n params r v2).
Proof.
  destruct v1, v2; cbn. intros h. injection h as -> -> -> -> -> ->. reflexivity.
Qed.

Lemma mapi_rec_arities_eq u n (o1 o2 : list nested_body_view) k :
  map nbv_arity o1 = map nbv_arity o2 ->
  map arities_body (mapi_rec (nested_declaration_body target u n params) o1 k) =
  map arities_body (mapi_rec (nested_declaration_body target u n params) o2 k).
Proof.
  induction o1 as [|v1 o1 IH] in o2, k |- *; destruct o2 as [|v2 o2]; cbn; try discriminate; [reflexivity|].
  intros h. cbn in h. assert (h1 : nbv_arity v1 = nbv_arity v2) by congruence. assert (h2 : map nbv_arity o1 = map nbv_arity o2) by congruence.
  rewrite (nested_declaration_body_arities _ _ k v1 v2 h1). rewrite (IH _ _ h2). reflexivity.
Qed.

Lemma nested_declaration_block_arities (o1 o2 cps : list nested_body_view) :
  map nbv_arity o1 = map nbv_arity o2 ->
  arities_decl (nested_declaration_block target univs params o1 cps) =
  arities_decl (nested_declaration_block target univs params o2 cps).
Proof.
  intros h.
  assert (hl : #|o1| = #|o2|) by (rewrite <- (length_map nbv_arity o1), h, length_map; reflexivity).
  unfold arities_decl, nested_declaration_block, mapi; cbn. rewrite hl.
  f_equal. rewrite !mapi_rec_app, !map_app. f_equal.
  - now apply mapi_rec_arities_eq.
  - rewrite hl. reflexivity.
Qed.

(** The copy bodies of the two blocks are syntactically equal. *)
Lemma nested_declaration_block_skipn (o1 o2 cps : list nested_body_view) : #|o1| = #|o2| ->
  skipn #|o1| (nested_declaration_block target univs params o1 cps).(ind_bodies) =
  skipn #|o2| (nested_declaration_block target univs params o2 cps).(ind_bodies).
Proof.
  intros hl. unfold nested_declaration_block, mapi; cbn. rewrite !mapi_rec_app.
  rewrite !skipn_all_app_eq; [|now rewrite mapi_rec_length..]. rewrite hl. reflexivity.
Qed.

End Generic.

(** ** The G2 instance *)
Section Ix.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (sb : bool) (D : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Lemma mvp_originals_sh_ix_arity ik keys tbl :
  map nbv_arity (mvp_originals_sh_ix D kn target md ik keys tbl) = map nbv_arity (mvp_originals D kn target md).
Proof.
  unfold mvp_originals_sh_ix, mvp_originals. rewrite !map_map. apply map_ext. intros b. reflexivity.
Qed.

Lemma mvp_originals_sh_ix_length ik keys tbl :
  #|mvp_originals_sh_ix D kn target md ik keys tbl| = #|mvp_originals D kn target md|.
Proof. unfold mvp_originals_sh_ix, mvp_originals. now rewrite !length_map. Qed.

Let b := mvp_bshare_bixk_n3_ix sb D kn target md.
(** The block of the OLD originals over the G2 copies. *)
Definition mvp_bix_mt_old : mutual_inductive_body :=
  nested_declaration_block target md.(ind_universes) (mvp_params md) (mvp_originals D kn target md) b.(bsh_cps).

Lemma mvp_bshare_ix_origs_length : #|b.(bsh_sh).(msh_origs)| = #|mvp_originals D kn target md|.
Proof. apply mvp_originals_sh_ix_length. Qed.

Theorem mvp_bshare_ix_arities : arities_decl b.(bsh_mt) = arities_decl mvp_bix_mt_old.
Proof. apply nested_declaration_block_arities, mvp_originals_sh_ix_arity. Qed.

Theorem mvp_bshare_ix_arities_env (Σ : global_env_ext) :
  arities_env Σ target b.(bsh_mt) = arities_env Σ target mvp_bix_mt_old.
Proof. unfold arities_env. now rewrite mvp_bshare_ix_arities. Qed.

Theorem mvp_bshare_ix_src_block :
  mvp_src_block kn target md b.(bsh_mt) = mvp_src_block kn target md mvp_bix_mt_old.
Proof.
  assert (ho : #|mvp_originals D kn target md| = #|md.(ind_bodies)|) by (unfold mvp_originals; now rewrite length_map).
  unfold mvp_src_block. f_equal. f_equal. f_equal.
  rewrite <- ho. rewrite <- mvp_bshare_ix_origs_length at 1.
  apply nested_declaration_block_skipn, mvp_bshare_ix_origs_length.
Qed.

(** The G2 block and the old-originals block have the same bodies at every
    copy position. *)
Theorem mvp_bshare_ix_nth_copy i : #|md.(ind_bodies)| <= i ->
  nth_error b.(bsh_mt).(ind_bodies) i = nth_error mvp_bix_mt_old.(ind_bodies) i.
Proof.
  intros hi.
  assert (ho : #|mvp_originals D kn target md| = #|md.(ind_bodies)|) by (unfold mvp_originals; now rewrite length_map).
  pose proof (nested_declaration_block_skipn target md.(ind_universes) (mvp_params md) _ _ b.(bsh_cps)
    mvp_bshare_ix_origs_length) as hs.
  rewrite mvp_bshare_ix_origs_length, ho in hs.
  assert (e1 : b.(bsh_mt) = nested_declaration_block target md.(ind_universes) (mvp_params md)
    b.(bsh_sh).(msh_origs) b.(bsh_cps)) by reflexivity.
  rewrite e1. unfold mvp_bix_mt_old.
  replace i with (#|md.(ind_bodies)| + (i - #|md.(ind_bodies)|)) by lia.
  rewrite <- !(nth_error_skipn _ _ (_ - _)). now rewrite hs.
Qed.

(** At the arity level the two blocks agree everywhere. *)
Theorem mvp_bshare_ix_nth_arity i :
  option_map arities_body (nth_error b.(bsh_mt).(ind_bodies) i) =
  option_map arities_body (nth_error mvp_bix_mt_old.(ind_bodies) i).
Proof.
  rewrite <- !nth_error_map.
  exact (f_equal (fun l => nth_error l i) (f_equal ind_bodies mvp_bshare_ix_arities)).
Qed.

End Ix.
End NestedMvpBornArIx.

Module NestedMvpBornCopiesIx.
(** * Run 135 (G2, layer 2d): the copies of the G2 share over the G2 block

    Composition of [mvp_born_g_copies_bodies] (NestedMvpBornCopiesG.v), at
    the G2 share whose declared block is replaced by the block of the OLD
    originals [mvp_bix_mt_old], with the arity transfer [ar_body_checks]
    (NestedMvpBodyCheckAr.v) along [mvp_bshare_ix_arities]
    (NestedMvpBornArIx.v): every G2 copy passes [nested_body_check] over
    the G2 block itself.  Additive. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.Typing.PCUICWeakeningTyp MetaRocq.PCUIC.PCUICPositivityDefault.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedStagedTyping MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpILead MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenD15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornL11 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLevels MetaRocq.SetModel.Nested.NestedMvpBodyCheck MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinalStep MetaRocq.SetModel.Nested.NestedMvpCapT MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOrigBx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorAsm MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFieldCkC MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLp MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN2Bridge MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLeadGx2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOld MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecksN3 MetaRocq.SetModel.Nested.NestedMvpLateG MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtor MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodyFinalU2.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornKey MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornArityN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornArityFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornValidN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornBodyFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornTyckAll MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN15.NestedMvpUeMono MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpEnvLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN2Bridge.NestedMvpFixLeq MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.NestedMvpFixN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.NestedMvpBornLeadN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodyFinalU2.NestedMvpFixLeq2.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpCompileIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx NestedMvpBornBodiesIx.NestedMvpBornArIx NestedMvpBornBodiesIx.NestedMvpBodyCheckAr MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCopiesG.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section CopiesIx.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}
  {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Abbreviation D := Σ0.(declarations).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t).

(** The G2 share and its twin with the block of the old originals. *)
Let bx := mvp_bshare_bixk_n3_ix sb D kn target md.
Definition mvp_bshare_ix_old : mvp_bshared :=
  {| bsh_sh := bx.(bsh_sh) ; bsh_T := bx.(bsh_T) ; bsh_cps := bx.(bsh_cps) ;
     bsh_mt := mvp_bix_mt_old sb D kn target md |}.

Context (hcs0 : mvp_born_consb_t D md [] bx.(bsh_T)).
Context {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf}.
Context (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (acc : accepts_production_positivity pc).
Context (hud : on_udecl Σ0.(universes) md.(ind_universes))
  (fkn : fresh_global kn D) (ftg : fresh_global target D)
  (onI : on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb D kn target md)
  (hue : mvp_ue_ok (Some (Lf bx.(bsh_T))) (global_ext_levels (Σ0, md.(ind_universes))))
  (hok : mvp_born_okb_final sb D kn target md Lf mvp_bshare_ix_old)
  (hc0 : mvp_born_cps0b md bx.(bsh_cps))
  (hic : NestedMvpBornBodiesFinalU2.mvp_born_keys_icontb D mvp_bshare_ix_old)
  (hk2 : NestedMvpBornBodiesFinalU2.mvp_born_keys_chkb2 sb D target md mvp_bshare_ix_old)
  (hty : mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md bx.(bsh_T)) mvp_bshare_ix_old).

(** Every G2 copy passes [nested_body_check] over the G2 block. *)
Theorem mvp_born_ix_copies_bodies :
  Alli (nested_body_check (Σ0, md.(ind_universes)) kn target bx.(bsh_mt) #|bx.(bsh_sh).(msh_origs)| (mvp_params md))
    #|bx.(bsh_sh).(msh_origs)| bx.(bsh_cps).
Proof.
  rw (mvp_bshare_ix_origs_length sb D kn target md).
  apply (ar_body_checks (mvp_bix_mt_old sb D kn target md) bx.(bsh_mt)
    (eq_sym (mvp_bshare_ix_arities sb D kn target md))).
  exact (mvp_born_g_copies_bodies (pst := pst) (gcc := gcc) Σ0 kn target md sb Lf mvp_bshare_ix_old
    eq_refl eq_refl (mvp_bshare_ix_origs_length sb D kn target md) hcs0 (hup := hup) wfp acc hud fkn ftg onI
    hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hue hok hc0 hic hk2 hty).
Qed.

End CopiesIx.
End NestedMvpBornCopiesIx.

Module NestedMvpBornFinalStepNp.
(** * Run 135 (A5): the born target step of the regrouped block

    [nested_target_step_born_final_np]: the G2 born step of
    [nested_target_step_born_final_ix] at the regrouped block
    [mvp_np_md md], with its [on_inductive] premise discharged from that of
    the source block by [np_on_inductive_b] (the sound re-check
    [mvp_np_checkb2], the universe check [mvp_np_wfub] and the side check
    [mvp_np_sideb]) and its parameters premise from [mvp_np_okbw]. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.PCUICWeakeningEnv MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.PCUIC.PCUICInductiveRenaming.
Import MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.NestedMvpConv MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxC MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.NestedMvpShareChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecksN3 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxAll MetaRocq.SetModel.Nested.NestedMvpBetaChain MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornSortEq MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornUp MetaRocq.SetModel.Nested.NestedMvpArgsMt MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgUp MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpen MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN5 MetaRocq.SetModel.Nested.Pipeline.NestedMvpRechainD MetaRocq.SetModel.Nested.Pipeline.NestedMvpRechainTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ11 MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ12 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN12 MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ13 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN14 MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ14 MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenD15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS MetaRocq.SetModel.Nested.Pipeline.NestedMvpConvRup MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGx MetaRocq.SetModel.Nested.NestedMvpILead MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIdx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtor MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOld MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornKeyS MetaRocq.SetModel.Nested.NestedMvpLateG MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLeadGx MetaRocq.SetModel.Nested.NestedMvpInferP MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLp MetaRocq.SetModel.Nested.Pipeline.NestedMvpConvRup2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornL10 MetaRocq.SetModel.Nested.NestedMvpBetaMt MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornMt MetaRocq.SetModel.Nested.Pipeline.NestedMvpConvD10 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornL11 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFields MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornMtB MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLeadGx2.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN14.NestedMvpBornN13 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornMtB.NestedMvpBornCtorB.
Import MetaRocq.SetModel.Nested.NestedMvpBodyCheck MetaRocq.SetModel.Nested.NestedSupportedTarget MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBody MetaRocq.SetModel.Nested.ModelNestedGenv.
Import MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedStagedTyping MetaRocq.SetModel.Mutual.NestedInductiveRenaming MetaRocq.SetModel.Nested.NestedMvpTyping MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpNormPass MetaRocq.SetModel.Nested.NestedMvpNctConv MetaRocq.SetModel.Nested.NestedMvpXOracle MetaRocq.SetModel.Nested.NestedMvpBetaX MetaRocq.SetModel.Nested.Pipeline.NestedMvpXOracleS MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornL12 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornL15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpXOracleS.NestedMvpXOracleSTyp.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinalStep MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.
Set Default Goal Selector "!".
Import MetaRocq.Common.UniversesDec.
Import MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuard.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniform MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniformCheck2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniformCheck2Sound MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpOnInd MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpIndSortsB MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinalStepIx.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpIndSortsB.NestedMvpNpIndSorts.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Lemma mvp_np_md_assumptions md : mvp_np_okbw md = true -> forallb is_assumption (mvp_np_md md).(ind_params).
Proof.
  intros h. rw (mvp_np_md_params_w md h) /mvp_np_params.
  move: h; rw /mvp_np_okbw => /andP [_ ha].
  rw -(firstn_skipn (mvp_np_k md) (ind_params md)) forallb_app in ha.
  by move/andP: ha => [_ hb].
Qed.

Section StepNp.
Context (orc0 : mvp_orc).
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}
  {pst : PositivityStable}.

Theorem nested_target_step_born_final_np
  (sb : bool) (Lf : mvp_btab -> LevelSet.t) univs retro rest kn md :
  let Σ0 := mk_global_env univs rest retro in
  let md' := mvp_np_md md in
  let tg := mvp_target_name rest kn in
  let b := mvp_bshare_bixk_n3_ix (orc := orc0) sb rest kn tg md' in
  let mt := b.(bsh_mt) in
  mvp_np_okbw md = true ->
  mvp_up_sound (global_constraints Σ0) ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  on_udecl univs md.(ind_universes) ->
  fresh_global kn rest ->
  on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  mvp_np_checkb2 rest kn md ->
  mvp_np_wfub (arities_env (Σ0, md.(ind_universes)) kn md') md' ->
  mvp_np_sideb (global_ext_constraints (Σ0, md.(ind_universes))) md ->
  mvp_born_origs_itargetb_g tg md' b.(bsh_sh).(msh_origs) ->
  mvp_born_okb_final sb rest kn tg md' Lf b ->
  mvp_born_final_bodies_g Σ0 kn tg md' b.(bsh_sh).(msh_origs) b.(bsh_cps) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) tg mt ×
   (supported_decl tg mt /\ plain_decl tg mt) ×
   (forall sel, iblock_shape mt sel)).
Proof.
  intros Σ0 md' tg b mt hok hup wfΣ0 hud fkn onI hchk hwu hside hit hfin hbod.
  have onI' := np_on_inductive_b (orc := orc) (cf := cf) (gc := structural_guard_checker) (pc := pcuic_positivity_criterion) (pst := pst) (hnpos := mvp_np_pos_pcuic) (gcc := structural_guard_checker_correct) Σ0 kn md hok (hup := hup) wfΣ0 hud fkn onI hchk hwu hside.
  have e := mvp_np_md_universes md.
  have := nested_target_step_born_final_ix orc0 (pc := pcuic_positivity_criterion) sb Lf univs retro rest kn md'
    wfΣ0 (fun _ _ _ h => h) ltac:(rw /md' e; exact hud) fkn ltac:(rw /md' e; exact onI')
    (mvp_np_md_assumptions md hok) hit hfin hbod.
  rw /md' e. exact.
Qed.
End StepNp.
End NestedMvpBornFinalStepNp.

(* ---- run 212: host file NestedMvpBornBodiesIx.v ---- *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.Typing.PCUICWeakeningTyp.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.SetModel.Nested.SupportedNestedSpec.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax.
Require MetaRocq.SetModel.Nested.NestedMutualChecking.
Require MetaRocq.SetModel.Nested.NestedStagedTyping MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpILead MetaRocq.SetModel.Nested.NestedMvpCtorTyping.
Require MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenD15.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornL11.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLevels.
Require MetaRocq.SetModel.Nested.NestedMvpBodyCheck MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinalStep MetaRocq.SetModel.Nested.NestedMvpCapT.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOrigBx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorAsm MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFieldCkC.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN15.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLp MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN2Bridge MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLeadGx2.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN2Bridge.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOld MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornTyping.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecksN3 MetaRocq.SetModel.Nested.NestedMvpLateG.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtor MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodyFinalU2.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpCompileIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCopiesG.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.
Require MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect.
Require MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuard.
Require MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.ModelNestedGenv.
Require MetaRocq.SetModel.Nested.NestedSupportedTarget MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniform.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniformCheck2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpOnInd.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpIndSortsB.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinalStepIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpOrigIxChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpOrigIxChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOrigIx.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOrigCv.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinalU2 Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
(** * Run 135 (D134-1, G2 layer 2d at the late oracle mvp_late_cv3)
    Twin of [mvp_born_ix_copies_bodies] (NestedMvpBornCopiesIx.v) whose
    indexed premise is [mvp_indexed_capb3] (NestedMvpIndexed3.v), true on
    convSpec0 under A', instead of [mvp_indexed_capb] (false there).  It
    goes through the copy tower (indexed hypothesis weakened in place, run 136).
    Additive. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICWeakeningTyp PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualChecking NestedStagedTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornNu
  NestedMvpArgSOpenD15 NestedMvpBornBeta2 NestedMvpBornGxS NestedMvpBornL11
  NestedMvpBornFinal NestedMvpBornArity NestedMvpBornLevels
  NestedMvpBodyCheck NestedMvpBornCtorN2 NestedMvpBornFinalStep
  NestedMvpCapT NestedMvpBornOrigBx NestedMvpBornCtorAsm NestedMvpBornBodiesFinal NestedMvpBornFieldCkC NestedMvpBornCtorN15
  NestedMvpBornLp NestedMvpBornN2Bridge NestedMvpBornLeadGx2 NestedMvpBornLx NestedMvpBornOld NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpLateG NestedMvpBornCtor NestedMvpBornBodyFinalU2.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornKey MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornArityN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornArityFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornValidN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornBodyFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornTyckAll MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN15.NestedMvpUeMono MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpEnvLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN2Bridge.NestedMvpFixLeq MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.NestedMvpFixN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.NestedMvpBornLeadN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodyFinalU2.NestedMvpFixLeq2.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpShareIx NestedMvpBornCopiesG.
Import NestedMvpBornBodiesIx.NestedMvpBornArIx NestedMvpBornBodiesIx.NestedMvpBodyCheckAr NestedMvpBornBodiesIx.NestedMvpBornCopiesIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpIndexed3.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section CopiesIx3.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}
  {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Abbreviation D := Σ0.(declarations).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t).

Let bx := mvp_bshare_bixk_n3_ix sb D kn target md.
Context (hcs0 : mvp_born_consb_t D md [] bx.(bsh_T)).
Context {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf}.
Context (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (acc : accepts_production_positivity pc).
Context (hud : on_udecl Σ0.(universes) md.(ind_universes))
  (fkn : fresh_global kn D) (ftg : fresh_global target D)
  (onI : on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb3 D kn target md)
  (hue : mvp_ue_ok (Some (Lf bx.(bsh_T))) (global_ext_levels (Σ0, md.(ind_universes))))
  (hok : mvp_born_okb_final sb D kn target md Lf (mvp_bshare_ix_old Σ0 kn target md sb))
  (hc0 : mvp_born_cps0b md bx.(bsh_cps))
  (hic : NestedMvpBornBodiesFinalU2.mvp_born_keys_icontb D (mvp_bshare_ix_old Σ0 kn target md sb))
  (hk2 : NestedMvpBornBodiesFinalU2.mvp_born_keys_chkb2 sb D target md (mvp_bshare_ix_old Σ0 kn target md sb))
  (hty : mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md bx.(bsh_T)) (mvp_bshare_ix_old Σ0 kn target md sb)).

(** Every G2 copy passes [nested_body_check] over the G2 block. *)
Theorem mvp_born_ix_copies_bodies3 :
  Alli (nested_body_check (Σ0, md.(ind_universes)) kn target bx.(bsh_mt) #|bx.(bsh_sh).(msh_origs)| (mvp_params md))
    #|bx.(bsh_sh).(msh_origs)| bx.(bsh_cps).
Proof.
  rw (mvp_bshare_ix_origs_length sb D kn target md).
  apply (ar_body_checks (mvp_bix_mt_old sb D kn target md) bx.(bsh_mt)
    (eq_sym (mvp_bshare_ix_arities sb D kn target md))).
  exact (NestedMvpBornCopiesG.mvp_born_g_copies_bodies (pst := pst) (gcc := gcc) Σ0 kn target md sb Lf (mvp_bshare_ix_old Σ0 kn target md sb)
    eq_refl eq_refl (mvp_bshare_ix_origs_length sb D kn target md) hcs0 (hup := hup) wfp acc hud fkn ftg onI
    hblk hpa (mvp_indexed_capb3_asmb _ _ _ _ hidx) hue hok hc0 hic hk2 hty).
Qed.

End CopiesIx3.

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICWeakeningTyp PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualChecking NestedStagedTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornNu
  NestedMvpArgSOpenD15 NestedMvpBornBeta2 NestedMvpBornGxS NestedMvpBornL11
  NestedMvpBornFinal NestedMvpBornArity NestedMvpBornLevels
  NestedMvpBodyCheck NestedMvpBornCtorN2 NestedMvpBornFinalStep
  NestedMvpCapT NestedMvpBornOrigBx NestedMvpBornCtorAsm NestedMvpBornBodiesFinal NestedMvpBornFieldCkC NestedMvpBornCtorN15
  NestedMvpBornLp NestedMvpBornN2Bridge NestedMvpBornLeadGx2 NestedMvpBornLx NestedMvpBornOld NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpLateG NestedMvpBornCtor NestedMvpBornBodyFinalU2.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornKey MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornArityN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornArityFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornValidN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornBodyFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornTyckAll MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN15.NestedMvpUeMono MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpEnvLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN2Bridge.NestedMvpFixLeq MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.NestedMvpFixN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.NestedMvpBornLeadN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodyFinalU2.NestedMvpFixLeq2.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpShareIx NestedMvpBornCopiesG.
Import NestedMvpBornBodiesIx.NestedMvpBornArIx NestedMvpBornBodiesIx.NestedMvpBodyCheckAr NestedMvpBornBodiesIx.NestedMvpBornCopiesIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpIndexed3.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpOrigIxChecks NestedMvpCtorTypingIx NestedMvpBornOrigIx NestedMvpShareIx NestedMvpBodyCheck NestedMvpBornFinal NestedMvpConvRup3.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpOrigIxChecks.NestedMvpOrigIxChecks2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornValidN2.
From MetaRocq.PCUIC Require Import PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import NestedMvpBornOrigCv NestedMvpCompileIx NestedMvpShareIx NestedMvpBornCopiesG NestedMvpBornFinalStepIx.
Import NestedMvpBornBodiesIx.NestedMvpBornArIx NestedMvpBornBodiesIx.NestedMvpBodyCheckAr NestedMvpBornBodiesIx.NestedMvpBornCopiesIx.
From Stdlib Require Import Lia.
Set Default Goal Selector "!".
Import PCUICEnvironment.

(** * Run 136 (G2 originals, field-24 arm): the body checks of the G2 (ix)
    originals over the G2 block, and [mvp_born_final_bodies_g] for the G2
    share.  The originals are typed over the block of the old originals
    with the G2 copies ([mvp_bix_mt_old]), then transferred to the G2 block
    by [ar_body_check] (same arities).  Additive. *)

Section UnivIx.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (D : global_declarations) (kn target : kername) (md : mutual_inductive_body) (ik keys : list mvp_key) (tbl : mvp_ctab).

Lemma mvp_orig_sorts_sh_ix_nth g q T0 i d : nth_error (mvp_orig_sorts_sh_ix D kn target md ik tbl g q T0) i = Some d ->
  { d0 : context_decl | nth_error T0 i = Some d0 /\
    d = mvp_set_sort (mvp_orig_sort_sh_ix D kn target md ik tbl g (q + i) d0) d0 }.
Proof.
  induction T0 as [|d0 T0 IH] in q, i |- *; [destruct i; discriminate|]. destruct i as [|i]; cbn.
  - intros [= <-]. exists d0. now rw Nat.add_0_r.
  - intros h. destruct (IH _ _ h) as [d1 [h1 ->]]. exists d1. split; [exact h1|]. now rw -Nat.add_succ_comm.
Qed.

Lemma mvp_original_universes_smaller_ix {cf : checker_flags} φ b c l :
  mvp_caps_ok_ix D kn target md ik ->
  (forall k cmd, In k (mvp_keys_k_ix D kn target md ik) -> mvp_container D k = Some cmd ->
     mvp_caps_of D kn target md tbl k = mvp_key_caps_k_ix D kn target md ik k) ->
  In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  Forall (fun a => constructor_arg_smaller φ a (sType l)) (map decl_sort c.(cstr_args)) ->
  Forall (fun a => constructor_arg_smaller φ a (sType l))
    (nested_constructor_universes (mvp_original_constructor_sh_ix D kn target md ik keys tbl c).2).
Proof.
  intros hcaps htbl hb hc hs.
  have hsrc : forall d, In d (List.rev c.(cstr_args)) -> constructor_arg_smaller φ d.(decl_sort) (sType l).
  { intros d hd. apply in_rev in hd. exact (proj1 (Forall_forall _ _) hs _ (in_map decl_sort _ _ hd)). }
  rw /mvp_original_constructor_sh_ix. cbn [snd]. rw mvp_fields_universes.
  apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [d [<- hd]].
  apply In_nth_error in hd as [i hi].
  destruct (mvp_orig_sorts_sh_ix_nth _ _ _ _ _ hi) as [d0 [hd0 ->]]. cbn [mvp_set_sort decl_sort Nat.add].
  have hin0 := nth_error_In _ _ hd0.
  rw /mvp_orig_sort_sh_ix. destruct (mvp_occurrence_k_ix _ _ _ _ _ _ _ _) as [[ind k]|] eqn:ho; [|exact (hsrc _ hin0)].
  destruct (mvp_container D k) as [cmd|] eqn:hcm; [|exact (hsrc _ hin0)].
  rw (htbl k cmd (mvp_keys_k_ix_complete D kn target md ik b c i d0 ind k hb hc hd0 ho) hcm).
  rw /mvp_cap_sort. destruct (mvp_cap_sorts_okb _ _ _); [exact (hsrc _ hin0)|].
  apply mvp_arg_smaller_lift_lub; [exact (hsrc _ hin0)|].
  apply (mvp_binders_sim_Forall_sort (fun s => constructor_arg_smaller φ s (sType l)) _ _
    (mvp_caps_ok_ix_spec D kn target md ik b c i d0 ind k hcaps hb hc hd0 ho)).
  rw /mvp_cap_binders /mapi. apply Forall_mapi_rec. intros p x.
  destruct (nth_error (List.rev c.(cstr_args)) (i - 1 - x)) as [d'|] eqn:hn; cbn.
  - exact (hsrc _ (nth_error_In _ _ hn)).
  - right. cbn. intros v _. change (0 <= val v l)%nat. apply Nat.le_0_l.
Qed.

Lemma mvp_originals_sh_ix_parameters :
  All (fun view => All (fun ctor => nested_constructor_parameters target (mvp_instance md)
      #|mvp_originals D kn target md| (mvp_params md) ctor.2) view.(nbv_constructors))
    (mvp_originals_sh_ix D kn target md ik keys tbl).
Proof.
  have hpl : #|mvp_params md| = mvp_npars md by rw /mvp_params List.length_rev length_map.
  rw /mvp_originals_sh_ix. apply All_map, All_of_In. intros b _.
  cbn. apply All_map, All_of_In. intros c _. cbn.
  apply (mvp_fields_parameters _ _ _ _ _ _ _ (fun _ => map (nested_map_names (mvp_rename kn target)) (cstr_indices c))).
  intros q. now rw hpl.
Qed.
End UnivIx.

Section BodiesIx.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}
  {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Local Abbreviation D := Σ0.(declarations).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t).

Let bx := mvp_bshare_bixk_n3_ix sb D kn target md.
Let bo := mvp_bshare_ix_old Σ0 kn target md sb.
Let T := bx.(bsh_T).
Let ik := mvp_inner_keys_ix D kn target md.
Let keys := mvp_keys_k_ix D kn target md ik.
Let tbl := mvp_caps_tbl_k_ix D kn target md ik keys.
Let cps := mvp_copies_T_bixk_n2 sb D target md ik keys T.
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let o := #|mvp_originals D kn target md|.
Let Σt := arities_env Σ target mt.

Context (hcs0 : mvp_born_consb_t D md [] bx.(bsh_T)).
Context {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf}.
Context (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (acc : accepts_production_positivity pc).
Let wfΣ0 : wf Σ0 := wf_production_transfer acc Σ0 wfp.
Context (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn D) (ftg : fresh_global target D) (ne : kn <> target)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb3 D kn target md)
  (hue : mvp_ue_ok (Some (Lf bx.(bsh_T))) (global_ext_levels Σ))
  (hok : mvp_born_okb_final sb D kn target md Lf bo)
  (hc0 : mvp_born_cps0b md bx.(bsh_cps)).
Context {wd : bool}
  (hlate : mvp_late_okb_ix D kn target md ik mvp_dx (mvp_late_cv3 D kn md))
  (hlead : mvp_orig_lead_ix D kn target md ik (mvp_late_cv3 D kn md))
  (hsorts : mvp_copy_sorts_ix D kn target md ik)
  (hccl : mvp_caps_closed_ix D kn target md ik)
  (hcaps : mvp_caps_ok_ix D kn target md ik) (hdeps : mvp_deps_gokb_ix D kn target md ik wd)
  (hidxi : mvp_indexed_cvb_ix D kn target md (mvp_late_cv3 D kn md))
  (hokk : mvp_born_oldkeyb_ix D kn target md T).

Let hcps0 := mvp_born_cps0b_spec md cps hc0.
Let wfΣt : wf Σt.1 := NestedMvpBornCopiesG.mvp_born_g_target_arities_wf_pc (pst := pst) (gcc := gcc)
  Σ0 kn target md sb Lf bo (mvp_bshare_ix_origs_length sb D kn target md) hcs0 (hup := hup) wfp acc hud fkn ftg onI hpa (mvp_indexed_capb3_asmb _ _ _ _ hidx) hue hok.

Lemma mvp_born_ix_hkx k cmd : In k keys -> mvp_container D k = Some cmd ->
  {ue : option LevelSet.t & mvp_ue_ok ue (global_ext_levels Σ) /\
     mvp_cap_tel_wb ue D mvp_wx (mvp_bcaps T k) = true /\
     mvp_copy_indices_wb mvp_wx (mvp_copy_cv10 D) ue D k cmd = true} *
  [/\ In k (mvp_bkeys T), mvp_base_in D keys k = mvp_base_in D (mvp_bkeys T) k,
      mvp_key_caps_k_ix D kn target md ik k = mvp_bcaps T k,
      mvp_cap_sorts_okb_t mvp_cap_sort_okb_u (mvp_bcaps T k) k.1.2 cmd &
      forallb (fun bc => negb (Sort.is_propositional bc.(ind_sort)@[k.1.2])) cmd.(ind_bodies)].
Proof.
  intros hk hcm. have hx := mvp_born_oldkeyb_ix_at D kn target md T k cmd hokk hk hcm.
  split; [|exact hx]. destruct hx as [hkb _ _ _ _].
  destruct (mvp_born_okb_final_entry sb D kn target md Lf bo (k, mvp_bcaps T k) cmd hok (mvp_bcaps_in T k hkb) hcm)
    as [ue [hue' [[_ hargs _ _] [_ hix _]]]].
  exists ue. split; [destruct hue' as [->| ->]; [exact I|exact hue]|split].
  - exact (mvp_args_capb_n15_telescope ue D kn target md _ _ _ _ hargs).
  - exact (mvp_copy_indices_xb_or D _ ue k cmd hix).
Qed.

Let htbl k cmd (hk : In k keys) (hcm : mvp_container D k = Some cmd) :=
  mvp_caps_of_tbl_k_ix D kn target md ik keys k cmd hk hcm.

Lemma mvp_born_ix_originals_valid :
  All (fun bv => All (fun c => nested_constructor_valid kn target mt o (nested_binders_context (mvp_params md)) c.2)
    bv.(nbv_constructors)) (mvp_originals_sh_ix D kn target md ik keys tbl).
Proof.
  have [_ [_ _ hc]] := mvp_born_okb_final_inv sb D kn target md Lf bo hok.
  move: hc. rw /mvp_origs_validb_bsh. cbn [bo mvp_bshare_ix_old bsh_mt bsh_sh].
  rw (mvp_bshare_ix_origs_length sb D kn target md). intros hc.
  apply All_of_In. intros bv hbv. apply All_of_In. intros c hc'.
  apply nested_constructor_validb_spec. rw mvp_params_context_length.
  move: hc => /forallb_forall /(_ bv hbv) /forallb_forall /(_ c hc'). exact.
Qed.

Lemma mvp_born_ix_original_body_check i bv : nth_error md.(ind_bodies) i = Some bv ->
  nested_body_check Σ kn target mt o (mvp_params md) i (mvp_original_body_sh_ix D kn target md ik keys tbl bv).
Proof.
  intros hb.
  have hor : nth_error (mvp_originals_sh_ix D kn target md ik keys tbl) i = Some (mvp_original_body_sh_ix D kn target md ik keys tbl bv).
  { rw /mvp_originals_sh_ix nth_error_map hb. reflexivity. }
  have hlo : #|mvp_originals_sh_ix D kn target md ik keys tbl| = o by apply mvp_originals_sh_ix_length.
  have hnd : forallb (fun c => forallb is_assumption (List.rev c.(cstr_args))) bv.(ind_ctors).
  { move: (proj1 (forallb_forall _ _) hsrc bv (nth_error_In _ _ hb)) => /andP [_ h].
    apply forallb_forall. intros c hc. move: (proj1 (forallb_forall _ _) h c hc) => /andP [? _]. done. }
  have hnp : Sort.is_propositional bv.(ind_sort) = false.
  { move: (proj1 (forallb_forall _ _) hsrc bv (nth_error_In _ _ hb)) => /andP [h _].
    destruct (Sort.is_propositional _); [discriminate|reflexivity]. }
  have ob := mvp_source_body Σ0 kn md onI i bv hb.
  have har : nested_arity_check Σ target mt o (mvp_params md) i (mvp_original_body D kn target md bv)
    := NestedMvpBodyCheck.mvp_original_arity_check (ft := ft) (mvp_pst := pst) (gcc := gcc) Σ0 kn target md wfp acc fkn onI hpa (mvp_indexed_capb3_asmb _ _ _ _ hidx) i bv hb.
  (* the block of the old originals, seen with the ix originals: same arities *)
  set mt2 := nested_declaration_block target univs (mvp_params md) (mvp_originals_sh_ix D kn target md ik keys tbl) cps.
  have har2 : arities_decl mt = arities_decl mt2.
  { symmetry. apply nested_declaration_block_arities, mvp_originals_sh_ix_arity. }
  have hr : nth_error (mvp_originals_sh_ix D kn target md ik keys tbl ++ cps) i = Some (mvp_original_body_sh_ix D kn target md ik keys tbl bv).
  { rw nth_error_app_lt; [rw hlo /o mvp_originals_length; now apply nth_error_Some_length in hb|]. exact hor. }
  apply (ar_body_check mt2 mt (eq_sym har2)).
  rw -hlo.
  apply (nested_mvp_body_check_of Σ kn target univs (mvp_params md) _ _ i _ hr).
  - rw hlo. exact (fst har).
  - rw hlo. eapply All_impl; [exact (All_nth_error _ _ _ _ _ mvp_born_ix_originals_valid hor)|].
    intros c. apply (ar_constructor_valid mt mt2 har2).
  - rw hlo. exact (All_nth_error _ _ _ _ _ (mvp_originals_sh_ix_parameters D kn target md ik keys tbl) hor).
  - rw hlo -(ar_env mt mt2 har2) -(ar_abstract_instance mt mt2 har2).
    apply forall_nth_error_All. intros j c hj. cbn in hj. rw nth_error_map in hj.
    destruct (nth_error bv.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (mvp_original_ncc_typed_ix (pst := pst) (gcc := gcc) sb Σ0 kn target md ik keys T
      (hup := hup) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0) wfΣ0 hud fkn ftg ne onI hsrc hblk hpa hidx hcps0
      tbl wfΣt hlate hlead hsorts hccl mvp_born_ix_hkx htbl hcaps hdeps hidxi i bv j c' hb hc).
  - cbn [mvp_original_body_sh_ix nbv_constructors nbv_sort nbv_elimination].
    apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ _ _ hnp hnp (ind_sorts ob)).
    have hsm : Forall (Forall (fun a => constructor_arg_smaller (PCUICLookup.global_ext_constraints Σ) a bv.(ind_sort)))
      (ind_cunivs ob).
    { destruct (ind_sorts ob) as [_ [hs]]. move: hs hnp. destruct (ind_sort bv); try discriminate. intros hs _. exact hs. }
    rw (on_ind_body_cunivs _ _ _ _ _ ob hnd) in hsm.
    move: hsm hnp. destruct (ind_sort bv) as [| |l]; try discriminate. intros hsm _.
    rw map_map. apply Forall_map. apply Forall_forall. intros c hc.
    apply (mvp_original_universes_smaller_ix D kn target md ik keys tbl _ bv c l hcaps htbl (nth_error_In _ _ hb) hc).
    exact (proj1 (Forall_forall _ _) hsm _ (in_map (fun c => map decl_sort (cstr_args c)) _ _ hc)).
  - exact (snd har).
  - rw hlo -(ar_env mt mt2 har2) -(ar_abstract_instance mt mt2 har2).
    apply forall_nth_error_All. intros j c hj. cbn in hj. rw nth_error_map in hj.
    destruct (nth_error bv.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    have hpl : #|mvp_params md| = #|md.(ind_params)| by rw /mvp_params List.length_rev length_map.
    change (nested_body_indices (mvp_original_body_sh_ix D kn target md ik keys tbl bv)) with
      (nested_body_indices (mvp_original_body D kn target md bv)).
    rw (NestedMvpCtorTyping.mvp_original_body_indices Σ0 kn target md wfΣ0 fkn onI (mvp_indexed_capb3_asmb _ _ _ _ hidx) i bv hb) (mvp_params_context md hpa) hpl.
    exact (mvp_original_ncc_indices_ix (pst := pst) (gcc := gcc) sb Σ0 kn target md ik keys T
      (hup := hup) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0) wfΣ0 hud fkn ftg ne onI hsrc hblk hpa hidx hcps0
      tbl wfΣt hlate hlead hsorts hccl mvp_born_ix_hkx htbl hcaps hdeps hidxi i bv j c' hb hc).
Qed.

End BodiesIx.

(** ** [mvp_born_final_bodies_g] for the G2 share *)
Section FinalIx.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}
  {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Abbreviation D := Σ0.(declarations).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t).
Let bx := mvp_bshare_bixk_n3_ix sb D kn target md.
Let bo := mvp_bshare_ix_old Σ0 kn target md sb.
Let ik := mvp_inner_keys_ix D kn target md.
Context (hcs0 : mvp_born_consb_t D md [] bx.(bsh_T)).
Context {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf}.
Context (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (acc : accepts_production_positivity pc).
Context (hud : on_udecl Σ0.(universes) md.(ind_universes))
  (fkn : fresh_global kn D) (ftg : fresh_global target D) (ne : kn <> target)
  (onI : on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb3 D kn target md)
  (hue : mvp_ue_ok (Some (Lf bx.(bsh_T))) (global_ext_levels (Σ0, md.(ind_universes))))
  (hok : mvp_born_okb_final sb D kn target md Lf bo)
  (hc0 : mvp_born_cps0b md bx.(bsh_cps))
  (hic : NestedMvpBornBodiesFinalU2.mvp_born_keys_icontb D bo)
  (hk2 : NestedMvpBornBodiesFinalU2.mvp_born_keys_chkb2 sb D target md bo)
  (hty : mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md bx.(bsh_T)) bo).
Context {wd : bool}
  (hlate : mvp_late_okb_ix D kn target md ik mvp_dx (mvp_late_cv3 D kn md))
  (hlead : mvp_orig_lead_ix D kn target md ik (mvp_late_cv3 D kn md))
  (hsorts : mvp_copy_sorts_ix D kn target md ik)
  (hccl : mvp_caps_closed_ix D kn target md ik)
  (hcaps : mvp_caps_ok_ix D kn target md ik) (hdeps : mvp_deps_gokb_ix D kn target md ik wd)
  (hidxi : mvp_indexed_cvb_ix D kn target md (mvp_late_cv3 D kn md))
  (hokk : mvp_born_oldkeyb_ix D kn target md bx.(bsh_T)).

Theorem mvp_born_ix_final_bodies_g :
  mvp_born_final_bodies_g Σ0 kn target md bx.(bsh_sh).(msh_origs) bx.(bsh_cps).
Proof.
  rw /mvp_born_final_bodies_g.
  apply Alli_app_inv.
  - apply forall_nth_error_Alli. intros r view hr.
    change (msh_origs (bsh_sh bx)) with (mvp_originals_sh_ix D kn target md ik (mvp_keys_k_ix D kn target md ik)
      (mvp_caps_tbl_k_ix D kn target md ik (mvp_keys_k_ix D kn target md ik))) in hr.
    rw /mvp_originals_sh_ix nth_error_map in hr.
    destruct (nth_error md.(ind_bodies) r) as [bv|] eqn:hb; [|discriminate]. injection hr as <-.
    rw Nat.add_0_l.
    apply (ar_body_check (mvp_bix_mt_old sb D kn target md) bx.(bsh_mt) (eq_sym (mvp_bshare_ix_arities sb D kn target md))).
    rw (mvp_bshare_ix_origs_length sb D kn target md).
    exact (mvp_born_ix_original_body_check (pst := pst) (gcc := gcc) Σ0 kn target md sb Lf hcs0 (hup := hup)
      wfp acc hud fkn ftg ne onI hsrc hblk hpa hidx hue hok hc0 hlate hlead hsorts hccl hcaps hdeps hidxi hokk r bv hb).
  - rw Nat.add_0_l.
    exact (mvp_born_ix_copies_bodies3 (pst := pst) (gcc := gcc) Σ0 kn target md sb Lf hcs0 (hup := hup) (hpxs := hpxs)
      wfp acc hud fkn ftg onI hblk hpa hidx hue hok hc0 hic hk2 hty).
Qed.
End FinalIx.

Module NestedMvpBornFinalStepNpIx.
(** * Run 136: the born target step of the regrouped block, bodies discharged

    [nested_target_step_born_final_np_ix]: [nested_target_step_born_final_np]
    (NestedMvpBornFinalStepNp.v) at one oracle, with its premise
    [mvp_born_final_bodies_g] discharged by [mvp_born_ix_final_bodies_g]
    (NestedMvpBornBodiesIx.v): the bodies of the G2 block at [mvp_np_md md]
    follow from the decidable checks of that theorem (the ix order/side
    checks of the originals, [mvp_born_oldkeyb_ix], the run-135 copy checks
    on [mvp_bshare_ix_old], [mvp_indexed_capb3]).  [on_inductive] at the
    regrouped block comes from [np_on_inductive_b]. Additive. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.Typing.PCUICWeakeningTyp MetaRocq.PCUIC.PCUICPositivityDefault.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.NestedStagedTyping MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpILead MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenD15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornKey MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornL11 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornArityN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornArityFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLevels MetaRocq.SetModel.Nested.NestedMvpBodyCheck MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinalStep MetaRocq.SetModel.Nested.NestedMvpCapT MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOrigBx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornValidN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorAsm MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornBodyFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornTyckAll MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFieldCkC MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN15.NestedMvpUeMono MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLp MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpEnvLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN2Bridge MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN2Bridge.NestedMvpFixLeq MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.NestedMvpFixN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.NestedMvpBornLeadN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLeadGx2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOld MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecksN3 MetaRocq.SetModel.Nested.NestedMvpLateG MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtor MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodyFinalU2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodyFinalU2.NestedMvpFixLeq2.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpCompileIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx NestedMvpBornBodiesIx.NestedMvpBornArIx NestedMvpBornBodiesIx.NestedMvpBodyCheckAr MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCopiesG NestedMvpBornBodiesIx.NestedMvpBornCopiesIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpIndexed3.
Import MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuard.
Import MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.ModelNestedGenv MetaRocq.SetModel.Nested.NestedSupportedTarget MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniform MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniformCheck2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpOnInd MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpIndSortsB NestedMvpBornBodiesIx.NestedMvpBornFinalStepNp MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinalStepIx.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpOrigIxChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpOrigIxChecks.NestedMvpOrigIxChecks2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOrigIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpIndexed3 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOrigCv NestedMvpBornBodiesIx.NestedMvpBornCopiesIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinalU2.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section StepNpIx.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}
  {pst : PositivityStable} {hpxs : mvp_px_sound hxf}.

Theorem nested_target_step_born_final_np_ix
  (sb : bool) (Lf : mvp_btab -> LevelSet.t) univs retro rest kn md (wd : bool) :
  let Σ0 := mk_global_env univs rest retro in
  let md' := mvp_np_md md in
  let tg := mvp_target_name rest kn in
  let b := mvp_bshare_bixk_n3_ix sb rest kn tg md' in
  let bo := mvp_bshare_ix_old Σ0 kn tg md' sb in
  let ik := mvp_inner_keys_ix rest kn tg md' in
  let mt := b.(bsh_mt) in
  mvp_np_okbw md = true ->
  mvp_up_sound (global_constraints Σ0) ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  on_udecl univs md.(ind_universes) ->
  fresh_global kn rest ->
  on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  mvp_np_checkb2 rest kn md ->
  mvp_np_wfub (arities_env (Σ0, md.(ind_universes)) kn md') md' ->
  mvp_np_sideb (global_ext_constraints (Σ0, md.(ind_universes))) md ->
  mvp_born_origs_itargetb_g tg md' b.(bsh_sh).(msh_origs) ->
  mvp_born_okb_final sb rest kn tg md' Lf b ->
  (* the bodies checks *)
  mvp_source_okb md' -> mvp_block_okb md' -> mvp_indexed_capb3 rest kn tg md' ->
  mvp_ue_ok (Some (Lf b.(bsh_T))) (global_ext_levels (Σ0, md'.(ind_universes))) ->
  mvp_born_consb_t rest md' [] b.(bsh_T) ->
  mvp_born_okb_final sb rest kn tg md' Lf bo ->
  mvp_born_cps0b md' b.(bsh_cps) ->
  NestedMvpBornBodiesFinalU2.mvp_born_keys_icontb rest bo ->
  NestedMvpBornBodiesFinalU2.mvp_born_keys_chkb2 sb rest tg md' bo ->
  mvp_born_tyck_allb sb rest tg md' (mvp_tab_levels_e rest md' md' b.(bsh_T)) bo ->
  mvp_late_okb_ix rest kn tg md' ik mvp_dx (mvp_late_cv3 rest kn md') ->
  mvp_orig_lead_ix rest kn tg md' ik (mvp_late_cv3 rest kn md') ->
  mvp_copy_sorts_ix rest kn tg md' ik ->
  mvp_caps_closed_ix rest kn tg md' ik ->
  mvp_caps_ok_ix rest kn tg md' ik -> mvp_deps_gokb_ix rest kn tg md' ik wd ->
  mvp_indexed_cvb_ix rest kn tg md' (mvp_late_cv3 rest kn md') ->
  mvp_born_oldkeyb_ix rest kn tg md' b.(bsh_T) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) tg mt ×
   (supported_decl tg mt /\ plain_decl tg mt) ×
   (forall sel, iblock_shape mt sel)).
Proof.
  intros Σ0 md' tg b bo ik mt hok hup wfΣ0 hud fkn onI hchk hwu hside hit hfin
    hsrc hblk hidx hue hcs0 hokb hc0 hic hk2 hty hlate hlead hsorts hccl hcaps hdeps hidxi hokk.
  have onI' := np_on_inductive_b (orc := orc) (cf := cf) (gc := structural_guard_checker) (pc := pcuic_positivity_criterion) (pst := pst) (hnpos := mvp_np_pos_pcuic) (gcc := structural_guard_checker_correct) Σ0 kn md hok (hup := hup) wfΣ0 hud fkn onI hchk hwu hside.
  have e := mvp_np_md_universes md.
  have hud' : on_udecl univs md'.(ind_universes) by rw /md' e.
  have onI2 : on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md'.(ind_universes)) kn md'
    by rw /md' e; exact onI'.
  have hbod := @mvp_born_ix_final_bodies_g orc hxf ft ft2 cf structural_guard_checker pcuic_positivity_criterion pst
    structural_guard_checker_correct Σ0 kn tg md' sb Lf hcs0 hup hpxs wfΣ0 (fun _ _ _ h => h) hud' fkn
    (mvp_target_name_fresh rest kn) (fun h => mvp_target_name_neq rest kn (eq_sym h)) onI2 hsrc hblk
    (mvp_np_md_assumptions md hok) hidx hue hokb hc0 hic hk2 hty wd hlate hlead hsorts hccl hcaps hdeps hidxi hokk.
  exact (@nested_target_step_born_final_np orc cf orc ft ft2 hxf pst sb Lf univs retro rest kn md
    hok hup wfΣ0 hud fkn onI hchk hwu hside hit hfin hbod).
Qed.
End StepNpIx.
End NestedMvpBornFinalStepNpIx.
