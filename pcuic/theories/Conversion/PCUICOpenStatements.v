(* Distributed under the terms of the MIT license. *)
(** * The open statements of the conversion development, in one place.

    Every hypothesis the development still parks is named here, once, and the
    files that are not closed take the ones they use as a [Context] each.  The
    point of the exercise is that the SURFACE is readable: this file is the
    whole of what the conversion results rest on, beyond [guard_checking] and
    [guard_checking_correct], which are inherited from upstream.

    Nothing here is proved and nothing here is admitted: these are [Type]s.  A
    file that assumes one of them proves a CONDITIONAL theorem, which is what
    a section [Context] compiles to once the section closes.

    ** How to read the table

    Each statement is classified as exactly one of six kinds.

    - [RESTATEMENT]: proved elsewhere in the tree, assumed here only because
      the [Require] graph runs the wrong way, or to avoid inheriting another
      file's whole context.  Not debt.  The note at the statement says where
      it is proved.
    - [DISCHARGED]: no file assumes it.  Each consumer applies the theorem
      that proves it, paying that theorem's own hypotheses instead.  The
      statement is kept because the discharging [Let] still names it, so the
      type the consumer obtains is visibly the one this file states.  These
      count for nothing in the open surface.
    - [REDUCTION]: genuinely open, and strictly smaller than what it serves.
      This is the honest debt, and each one carries on the spot the refutation
      that was tried against it.
    - [PLACEHOLDER]: its conclusion IS the served goal restricted to a case,
      so it reduces nothing.  There are exactly two, [CaseTransStatement] and
      [CaseNeutralStatement].
    - [REFUTED]: not assumed by anything that is used; kept because a machine
      checked refutation is attached to it.  There is exactly one,
      [NoBlockStatement].
    - [INJECTIVITY]: PROVED in PCUICInjectivity.v from [TypeCtorInjStatement],
      the injectivity and no-confusion of the TYPE CONSTRUCTORS, which is
      Property 1 of Meven Lennon-Bertrand's "What Does It Take to Certify a
      Conversion Checker?" (FSCD 2025).  These are not debt of their own any
      more: they are one debt, named once, and the row for
      [TypeCtorInjStatement] in the second table below lists them.  They stay
      [Context]s in their consumers only because PCUICInjectivity.v is
      downstream of all of them.

    ** What is NOT here, and why

    Statements already carried by a named [Definition] elsewhere are left
    where they are, since they are already references rather than inline
    blocks: the nine of PCUICOpenStatementsCore.v, which is the upstream half
    of this file and holds what the TYPING layer assumes, [IndParamsStatement] and
    [validity_global] (PCUICValidityFull.v, PCUICValidity.v), the five
    progress residues of Conversion/PCUICNoBlock.v, [whred1_subject_reduction]
    (Conversion/PCUICWhnfProgress.v), [no_sort_at_sProp]
    (Conversion/PCUICSortRelevance.v), [relevance_exclusive]
    (Conversion/PCUICNormalLegacy.v), [beta_obligation],
    [relevance_indices_independent], [iota_irrel_indices_independent],
    [ind_spine_inversion], [record_eta_typing] and [record_eta_ctor_spine]
    (Conversion/PCUICAlgoConvSound.v), [ctor_param_telescope] and
    [record_proj_telescope] (PCUICRecordEta.v), [telescope_chain_app]
    (PCUICIndSpine.v), [ind_telescope_chain_ind] (PCUICConstructSpine.v), the
    three [_stmt]s of PCUICIotaTyping.v, [TypeCtorInjStatement]
    (PCUICInjectivity.v), and the (O1) to (O15) statements of
    Conversion/PCUICAlgoConv.v.

    [TypeCtorInjStatement] is also in the second category below, its text
    mentioning [type_ctor_agree] of the file that states it; and no file
    assumes it yet, so it counts for nothing in the open surface as it stands.
    It is listed because it SUBSUMES one entry of the table:
    [whnf_type_shape_of_inj] of PCUICInjectivity.v derives
    [WhnfTypeShapeStatement] from it, and because
    [no_prod_chain_to_sort_of_inj] of the same file PROVES
    [no_prod_chain_to_sort], the lambda residue, from it together with (O2),
    [WhnfOfStatement], [SpecTypedStatement] and [relevance_exclusive], and
    [arity_reach_not_sort_of_inj] PROVES [arity_reach_not_sort], the other
    residue, from the same inputs with [cumul_typing_gaps] in place of
    [SpecTypedStatement] and WITHOUT [telescope_chain_app].  A third,
    [telescope_chain_app_of_inj], PROVES
    [PCUICIndSpine.telescope_chain_app] itself, from those inputs alone: so
    without (O8) at a sort index, without (O3) at either checking layer,
    without [no_sort_at_sProp] and without [letin_sort_inv], which
    [telescope_sorted] replaces for the telescopes this statement is about.
    Through [PCUICValidityFull.ind_params_of_telescope_chain] that also gives
    [IndParamsStatement].  A fourth, [sort_chain_leq_of_inj], PROVES
    [sort_chain_leq], and a fifth, [ind_telescope_chain_ind_of_inj], PROVES
    [PCUICConstructSpine.ind_telescope_chain_ind], the third member of the
    family the first two belong to.  Section 13 adds
    [chain_rigid_not_tProd] and [chain_tProd_inj] of PCUICTelescopeChain.v,
    which Conversion/PCUICChainProdInj.v proves from (O8), (O3) at both
    checking layers and [no_sort_at_sProp], and which cost none of those here.
    PCUICRelevanceUnique.v adds two more, [chain_sorts_statement] of
    Conversion/PCUICSortRelevance.v and [chain_sorts_unique] of
    Conversion/PCUICTypeShape.v, both from [sort_chain_leq_of_inj] and
    nothing else; with UNIQUENESS OF TYPES on top, which the deep layer
    already assumes as [PCUICNormalComplete.DeepTypeAgree], the same file
    PROVES [RelSortUniqueStatement] below and [relevance_exclusive] of
    Conversion/PCUICNormalLegacy.v, so neither of those is an independent
    assumption any more.

    Section 11 of that file adds four more: [no_type_former_at_prod] and
    [no_sort_at_sProp] (the [hSort] of five files) are PROVED,
    the PAIR [ind_arity_upto_not_sort] and [ind_arity_upto_tProd_inv] of
    Conversion/PCUICTypeShape.v is proved (the first at once from
    [arity_reach_not_sort], the second from [telescope_chain_app] through
    [PCUICRecordEta.ind_arity_upto_tProd_inv_of_telescope]), so the route that
    file takes to (O4)'s [hConstr] is closed as well as the [arity_reach] one,
    and three of the four instances of
    [no_junk_at_ind] that Conversion/PCUICNoBlock.v uses are proved, and the
    fourth in section 8b of that file, so the REPAIRED statement
    [no_junk_at_whnf_ind] is proved outright.  [no_junk_at_ind] as written is
    FALSE, its guard reading the HEAD of the subject and so holding of a beta
    redex; section 11d of PCUICInjectivity.v records the refutation and the
    one-premise repair, [whnf Σ Γ t].

    It does NOT give [SpecImpliesAlgoTypeStatement], and the reason is
    recorded at section 10 of that file: Property 1 is the head dispatch of
    the [conv_whnf] step and nothing else, and the three branches it dispatches
    to need three further things, a termination measure for [cd_Prod], (O8)
    for TERMS at [cd_Ind]'s argument spine, and completeness of neutral
    comparison at [cd_ne_type].  The [cd_Sort] branch is closed there, as
    [cd_Sort_of_inj].

    Nine more could not be moved here, because their TEXT mentions a
    definition local to the file that assumes them, so lifting the statement
    would mean lifting that definition too, which is a change to the file
    structure and not a refactoring of statements.  They are named where they
    stand instead, and the table lists them with the rest:

      - [CaseSpineStatement], in PCUICValidityCase.v, over that file's own
        local copy of [spine_subst];
      - [ProjTypeStatement] and [IndParamsStatement], in PCUICValidityProj.v,
        over [projection_context_gen] of that file;
      - [CaseRightScrutLeftStatement], [CaseRightPreturnStatement],
        [CaseRightScrutStatement], [CaseRightSideStatement],
        [CaseRightBranchesStatement] and [CaseRightCumulStatement], in
        PCUICCongrRight.v, over [case_right_premises] of that file.

    ** Where this file sits

    After Conversion/PCUICAlgoConv.v, whose four judgements most of these
    statements are phrased over, and after PCUICCumulTyping.v and
    PCUICValidity.v, whose records two of them mention.  It requires no file
    that assumes anything, so every consumer can require it. *)

(* ========================================================================== *)
(** * The table                                                               *)
(* ========================================================================== *)

(*  statement                      kind         consumers                     *)
(*  ------------------------------ ------------ ----------------------------- *)
(*  AlgoTypeConversionAtStatement  DISCHARGED   none; AlgoConvComplete,       *)
(*                                              AlgoConvSym, AlgoConvSymFix   *)
(*                                              and AlgoConvEta each apply    *)
(*                                              [conv_type_conv]              *)
(*  WhnfOfStatement                DISCHARGED   none; AlgoConvComplete and    *)
(*                                              AlgoConvEta derive it from    *)
(*                                              the five progress residues    *)
(*  SpecTypedStatement             DISCHARGED   none; AlgoConvComplete        *)
(*                                              derives it from [gaps]        *)
(*  ValidSortStatement             DISCHARGED   none; AlgoConvComplete and    *)
(*                                              AlgoConvEta derive it from    *)
(*                                              [gv]                          *)
(*  NeutralAtProdStatement         DISCHARGED   none; AlgoConvEta PROVES it   *)
(*                                              and AlgoConvComplete applies  *)
(*                                              it                            *)
(*                                                                            *)
(*  ConvCheckSymAtStatement        DISCHARGED   none; the three lemmas that   *)
(*                                              assumed it moved into         *)
(*                                              AlgoConvSym, after            *)
(*                                              [conv_check_sym]              *)
(*  ConvWhnfTransStatement         DISCHARGED   none; the two lemmas that     *)
(*                                              assumed it moved into         *)
(*                                              AlgoConvTrans, after          *)
(*                                              [conv_whnf_trans]             *)
(*  CoFixTyStatement               DISCHARGED   none; the five files that     *)
(*                                              assumed it take               *)
(*                                              [arity_reach_not_sort]        *)
(*                                              instead                       *)
(*  ReflTyStatement                DISCHARGED   none; the audit lemmas that   *)
(*                                              assumed it moved into         *)
(*                                              AlgoConvSym, after            *)
(*                                              [algo_refl]                   *)
(*  NoCtorAtSortStatement          DISCHARGED   none; the five files that     *)
(*                                              assumed it take               *)
(*                                              [arity_reach_not_sort]        *)
(*                                              instead                       *)
(*  AlgoImpliesSpecCheckStatement  DISCHARGED   none; the six files           *)
(*                                              that assumed it apply         *)
(*                                              [algo_impl_spec_check_of] of  *)
(*                                              Conversion/PCUICSoundnessOf.v *)
(*  AlgoImpliesSpecWhnfStatement   DISCHARGED   none; the six files           *)
(*                                              that assumed it apply         *)
(*                                              [algo_impl_spec_whnf_of] of   *)
(*                                              the same file                 *)
(*                                                                            *)
(*  WhnfTypeShapeStatement         DISCHARGED    none; derived as a Let in    *)
(*                                              AlgoConvComplete and in       *)
(*                                              AlgoConvEta, from             *)
(*                                              arity_reach_not_sort and      *)
(*                                              no_prod_chain_to_sort         *)
(*                                                                            *)
(*  AlgoReflStatement              REDUCTION    AlgoConvComplete (hRefl),     *)
(*                                              AlgoConvSym (hRefl)           *)
(*  ConvCheckSubstLetStatement     REDUCTION    AlgoConvComplete (hLetSubst)  *)
(*  ConstBodyInstanceStatement     REDUCTION    AlgoConvComplete (hInst)      *)
(*  EtaRecordConverseStatement     REDUCTION    AlgoConvComplete (hEtaRec)    *)
(*  NeutralIndTypeStatement        REDUCTION    AlgoConvComplete (hNeInd)     *)
(*  ProjIrrelevantStatement        REDUCTION    AlgoConvComplete (hProjIrrel) *)
(*  ProjTypeRedStatement           REDUCTION    AlgoConvComplete (hProjTyRed) *)
(*  ProjStepStatement              REDUCTION    AlgoConvComplete (hProjStep)  *)
(*  CaseStepStatement              REDUCTION    AlgoConvComplete (hCaseStep)  *)
(*  CaseMixedStatement             REDUCTION    AlgoConvComplete (hCaseMix)   *)
(*  SpecImpliesAlgoTypeStatement   REDUCTION    AlgoConvSubst (hO8Ty),        *)
(*                                              AlgoConvSym (hO8Ty)           *)
(*  SpecImpliesAlgoAtStatement     REDUCTION    AlgoConvSubst (hO8)           *)
(*  CompleteAStatement             REDUCTION    PCUICSymAudit (hCompleteA)    *)
(*  CoFixSymReindexStatement       REDUCTION    AlgoConvSym                   *)
(*                                              (hCoFixSymReindex)            *)
(*  SymProjTyStatement             REDUCTION    AlgoConvSym (hProjTy)         *)
(*  ConstSymStatement              REDUCTION    AlgoConvSym (hConstSym)       *)
(*  CaseTyStatement                REDUCTION    AlgoConvSym (hCaseTy)         *)
(*  CaseCtxStatement               REDUCTION    AlgoConvSym (hCaseCtx)        *)
(*  IndSpineSwapStatement          REDUCTION    AlgoConvSym (hIndSpineSwap)   *)
(*  CtorSpineSwapStatement         REDUCTION    AlgoConvSym (hCtorSpineSwap)  *)
(*  ProdTransStatement             REDUCTION    AlgoConvTrans (hProdTrans)    *)
(*  IndSpineTransStatement         REDUCTION    AlgoConvTrans                 *)
(*                                              (hIndSpineTrans)              *)
(*  CtorSpineTransStatement        REDUCTION    AlgoConvTrans                 *)
(*                                              (hCtorSpineTrans)             *)
(*  ConstructMidStatement          REDUCTION    AlgoConvTrans (hConstructMid) *)
(*  CoFixMidStatement              REDUCTION    AlgoConvTrans (hCoFixMid)     *)
(*  EtaProjsMoveStatement          REDUCTION    AlgoConvTrans (hEtaProjsMove) *)
(*  NeEtaRecordStatement           REDUCTION    AlgoConvTrans (hNeEtaRecord)  *)
(*  AppArgStatement                REDUCTION    AlgoConvTrans (hAppArg)       *)
(*  MfixSortAlignStatement         REDUCTION    AlgoConvTrans                 *)
(*                                              (hMfixSortAlign)              *)
(*  MfixBodyAlignStatement         REDUCTION    AlgoConvTrans                 *)
(*                                              (hMfixBodyAlign)              *)
(*  RelSortUniqueStatement         REDUCTION    AlgoConvComplete (hRelUniq),  *)
(*                                              AlgoConvEta (hRelUniq),       *)
(*                                              AlgoConvSym (hRelUniq),       *)
(*                                              AlgoConvSymFix (hRelUniq),    *)
(*                                              AlgoConvType (hRelUniq)       *)
(*  ConstructReindexStatement      REDUCTION    (hConstructReindex) in        *)
(*                                              AlgoConvComplete,             *)
(*                                              AlgoConvEta, AlgoConvSym,     *)
(*                                              AlgoConvSymFix, AlgoConvType  *)
(*  CoFixReindexStatement          REDUCTION    (hCoFixReindex) in            *)
(*                                              AlgoConvComplete,             *)
(*                                              AlgoConvEta, AlgoConvSym,     *)
(*                                              AlgoConvSymFix, AlgoConvType  *)
(*  ProjIndicesStatement           REDUCTION    (hProjIndices) in             *)
(*                                              AlgoConvComplete,             *)
(*                                              AlgoConvEta, AlgoConvSym,     *)
(*                                              AlgoConvSymFix, AlgoConvType  *)
(*  IrrelFiresStatement            REDUCTION    PCUICConstructSpine           *)
(*                                              (hIrrelFires)                 *)
(*  (IndParamsEnvStatement is defined in PCUICValidityProj.v, beside the      *)
(*   statement it lifts, since PCUICValidityFull.v needs it upstream of this  *)
(*   file; PCUICConvAssembly takes it as [vgp].)                              *)
(*  ConstructReindexEnvStatement   REDUCTION    PCUICConvAssembly             *)
(*                                              (hConstructReindex)           *)
(*  CoFixReindexEnvStatement       REDUCTION    PCUICConvAssembly             *)
(*                                              (hCoFixReindex)               *)
(*  RelSortUniqueEnvStatement      REDUCTION    PCUICConvAssembly (hRelUniq)  *)
(*  ProjIndicesEnvStatement        REDUCTION    PCUICConvAssembly             *)
(*                                              (hProjIndices)                *)
(*                                                                            *)
(*                                                                            *)
(*  CaseNeutralStatement           PLACEHOLDER  AlgoConvComplete (hCaseNe)    *)
(*  CaseTransStatement             PLACEHOLDER  AlgoConvTrans (hCaseTrans)    *)
(*                                                                            *)
(*                                                                            *)
(*  NoBlockStatement               REFUTED      PCUICNoBlock (hNoBlock)       *)
(*                                                                            *)
(*                                                                            *)
(*  Kinds of the fifty six statements held here: 40 REDUCTION, 2              *)
(*  PLACEHOLDER, 1 REFUTED and 13 DISCHARGED, the last of which are assumed   *)
(*  by nothing and count for nothing.  Nine more are stated in the file that  *)
(*  assumes them and are listed just below.                                   *)
(*                                                                            *)
(*  Stated in the file that assumes them, for the reason given above.  The    *)
(*  first is not assumed by anything in this development; it is the ONE       *)
(*  assumption the twelve [INJECTIVITY] entries below it rest on, and it is   *)
(*  listed first because it is where their debt now sits.                     *)
(*                                                                            *)
(*  TypeCtorInjStatement           ASSUMPTION   PCUICInjectivity.v.  Property *)
(*                                              1 of Meven Lennon-Bertrand's  *)
(*                                              "What Does It Take to Certify *)
(*                                              a Conversion Checker?" (FSCD  *)
(*                                              2025), transported to a typed *)
(*                                              and oriented conversion and   *)
(*                                              to general inductive types:   *)
(*                                              two weak head normal TYPES    *)
(*                                              related at a sort index agree *)
(*                                              on their head, in one of the  *)
(*                                              four ways                     *)
(*                                              [WhnfTypeShapeStatement]      *)
(*                                              allows.  Assumed by nothing   *)
(*                                              yet.  PROVED from it there:   *)
(*                                              [WhnfTypeShapeStatement],     *)
(*                                              [no_prod_chain_to_sort],      *)
(*                                              [no_lambda_at_sort],          *)
(*                                              [arity_reach_not_sort] (hence *)
(*                                              [no_ctor_spine_type_at_sort], *)
(*                                              (O4)'s [hConstr],             *)
(*                                              [no_cofix_at_sort]),          *)
(*                                              [telescope_chain_app] and     *)
(*                                              [IndParamsStatement],         *)
(*                                              [ind_arity_upto_not_sort] and *)
(*                                              [ind_arity_upto_tProd_inv],   *)
(*                                              [ind_telescope_chain_ind],    *)
(*                                              [chain_rigid_not_tProd] and   *)
(*                                              [chain_tProd_inj],            *)
(*                                              [sort_chain_leq],             *)
(*                                              [no_sort_at_sProp],           *)
(*                                              [no_type_former_at_prod], and *)
(*                                              the REPAIR of                 *)
(*                                              [no_junk_at_ind], which is    *)
(*                                              false as stated.  It does NOT *)
(*                                              give (O8) at types; section   *)
(*                                              10 of that file names the     *)
(*                                              three things that needs       *)
(*                                              beside it.                    *)
(*                                                                            *)
(*  CaseSpineStatement             DISCHARGED   PCUICValidityCase,            *)
(*                                              PCUICValidityFull; PROVED as  *)
(*                                              [case_predicate_spine_subst]  *)
(*                                              of PCUICCasePredicate.v       *)
(*  ProjTypeStatement              DISCHARGED   PCUICValidityProj,            *)
(*                                              PCUICValidityFull; PROVED as  *)
(*                                              [projection_type_valid] of    *)
(*                                              PCUICProjTypeValid.v          *)
(*  ValidityProjStatement         DISCHARGED   PCUICRecordEta; PROVED as      *)
(*                                              [validity_proj_of_telescopes],*)
(*                                              from the two telescope facts  *)
(*                                              (O10) already assumes.  It    *)
(*                                              was assumed by eight files of *)
(*                                              Conversion/ and is assumed by *)
(*                                              none.                         *)
(*  IndParamsStatement             PCUICValidityProj.v; the parameter subslet,*)
(*                                 which Conversion/PCUICAlgoConvSym.v needs  *)
(*                                 at [cd_eta_record], and NOTHING else now   *)
(*  telescope_chain_app            PCUICIndSpine.v; what validity costs, and  *)
(*                                 the same fact as                           *)
(*                                 [ind_arity_upto_tProd_inv] and             *)
(*                                 [ind_telescope_chain_ind] at other         *)
(*                                 codomains.  REDUCED, in                    *)
(*                                 PCUICTelescopeChain.v, to three facts      *)
(*                                 about the conversion relation alone:       *)
(*                                 [chain_tProd_inj],                         *)
(*                                 [chain_rigid_not_tProd] and                *)
(*                                 [letin_sort_inv] (the last PROVED there    *)
(*                                 as [letin_sort_inv_of]).  PROVED in        *)
(*                                 PCUICInjectivity.v as                      *)
(*                                 [telescope_chain_app_of_inj], by a route   *)
(*                                 that uses none of those three; and the     *)
(*                                 first two are themselves PROVED there,     *)
(*                                 sections 13, without (O8) or (O3)          *)
(*                                              PCUICValidityFull; validity   *)
(*                                              itself is a THEOREM now       *)
(*  CaseRightScrutLeftStatement    REDUCTION    PCUICCongrRight               *)
(*  CaseRightPreturnStatement      REDUCTION    PCUICCongrRight               *)
(*  CaseRightScrutStatement        REDUCTION    PCUICCongrRight               *)
(*  CaseRightSideStatement         REDUCTION    PCUICCongrRight               *)
(*  CaseRightBranchesStatement     REDUCTION    PCUICCongrRight               *)
(*  CaseRightCumulStatement        REDUCTION    PCUICCongrRight               *)
(*                                                                            *)

From Stdlib Require Import ssreflect.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp
     PCUICSubslet PCUICWfUniverses PCUICCumulTyping PCUICValidity
     PCUICValidityProj
     PCUICNormalLegacy PCUICSortRelevance PCUICGlobalEnv
     PCUICAlgoConv PCUICAlgoConvProps PCUICAlgoConvCtx PCUICWhnfProgress.

Implicit Types (cf : checker_flags).
Local Open Scope type_scope.

(* ========================================================================== *)
(*  PART TWO OF THE CENSUS: assumptions that live in OTHER files              *)
(*                                                                            *)
(*  The table above lists the statements this file HOLDS.  It is not the whole*)
(*  census, and reading it as one would understate the assumption set by      *)
(*  twenty one entries.  Those twenty one are already single-sourced, each    *)
(*  being a named [Definition] or [Record] in the file that introduces it; but*)
(*  they ARE assumed, by a [Context] somewhere, and a census that omits them  *)
(*  is misleading.  They are listed here with where they are defined, so that *)
(*  this file answers the question "what does the development assume"         *)
(*  completely.                                                               *)
(*                                                                            *)
(*  The ten statements of PCUICOpenStatementsCore.v dominate the list.  That  *)
(*  file exists only because build order forbids PCUICCumulTyping.v from      *)
(*  requiring THIS one: it sits in the Conversion/ layer and mentions the     *)
(*  four judgements, so it is far downstream of the typing files.  The three  *)
(*  records [cumul_typing_gaps] (eight fields), [whred_sr_gaps] (eleven) and *)
(*  [IndParamsStatement] (three) are bundles of named statements and state nothing *)
(*  of their own; there are exactly three such records and a grep for top-    *)
(*  level [Record] finds them all.  Nor does any theorem state one: every     *)
(*  [*EnvStatement] below is the LIFT of its at-one-environment counterpart,  *)
(*  and the theorems that prove or consume one take it by NAME.               *)
(*                                                                            *)
(*  statement                      defined in                                 *)
(*  ------------------------------ ------------------------------------------ *)
(*  FixRhsStatement                PCUICOpenStatementsCore.v       (G2b)      *)
(*  CoFixCaseRhsStatement          PCUICOpenStatementsCore.v       (G2c)      *)
(*  CoFixProjRhsStatement          PCUICOpenStatementsCore.v       (G2d)      *)
(*  (G2a), (G2a') and (G2e), that is IotaRhsStatement,                        *)
(*  IotaIrrelRhsStatement and ProjRhsStatement, are assumed by NOTHING:       *)
(*  PCUICIotaTyping.v proves them from the three constructor spine facts      *)
(*  below, which is what [cumul_typing_gaps] carries instead.                 *)
(*  (G4), ConvSubst0Statement, is assumed by NOTHING: it is a THEOREM,       *)
(*  [conv_subst0_statement] of Typing/PCUICSubstCongr.v, the substitution at  *)
(*  one hole being a beta redex.                                             *)
(*  ConvSubstProjStatement         PCUICOpenStatementsCore.v       (G5);      *)
(*                                 REDUCED to IndParamsStatement alone by     *)
(*                                 [conv_subst_proj_of_ind_params] of         *)
(*                                 Typing/PCUICSubstCongr.v, so it adds no    *)
(*                                 open statement of its own.                 *)
(*  CaseRightStatement             PCUICOpenStatementsCore.v       (G8)       *)
(*  BetaRhsStatement               PCUICOpenStatementsCore.v       (G9)       *)
(*  ValidityProjStatement is assumed by NOTHING: it is a THEOREM,             *)
(*  [PCUICRecordEta.validity_proj_of_telescopes], from the two telescope       *)
(*  facts (O10) already assumes.                                              *)
(*  IndParamsStatement             PCUICValidityProj.v; the parameter subslet, *)
(*                                 for [cd_eta_record] alone                  *)
(*  Whred1CumulSpecAtStatement     Conversion/PCUICAlgoConv.v   (O2 at one Σ) *)
(*  relevance_exclusive            Conversion/PCUICNormalLegacy.v; PROVED in  *)
(*                                 PCUICRelevanceUnique.v as                  *)
(*                                 [relevance_exclusive_of_agree], from       *)
(*                                 uniqueness of types                        *)
(*                                 ([PCUICNormalComplete.DeepTypeAgree])      *)
(*                                 and [TypeCtorInjStatement]                 *)
(*  whred1_subject_reduction       Conversion/PCUICWhnfProgress.v  (= O1);    *)
(*                                 DERIVED, not assumed, in AlgoConvComplete, *)
(*                                 AlgoConvEta and AlgoConvSym, by            *)
(*                                 [whred1_sr_from_named_debt] from the four  *)
(*                                 hypotheses those files already take.  Only *)
(*                                 PCUICNoBlock.v still assumes it, and there *)
(*                                 deriving it would mean adding four         *)
(*                                 hypotheses to remove one.                  *)
(*  Whred1CumulSpecStatement       Conversion/PCUICAlgoConv.v      (= O2)     *)
(*  NeTypeEqStatement              Conversion/PCUICAlgoConv.v      (= O14)    *)
(*  ConvTypeIndependenceStatement  Conversion/PCUICAlgoConv.v                 *)
(*  NeTypeEqAlgoStatement          Conversion/PCUICAlgoConvEta.v              *)
(*  no_type_former_at_prod         Conversion/PCUICNoBlock.v; PROVED in       *)
(*                                 PCUICInjectivity.v as                      *)
(*                                 [no_type_former_at_prod_of_inj]            *)
(*  no_sort_at_sProp               Conversion/PCUICSortRelevance.v; PROVED in *)
(*                                 PCUICInjectivity.v as                      *)
(*                                 [no_sort_at_sProp_of_inj]                  *)
(*  arity_reach_not_sort           PCUICRecordEta.v; PROVED in                *)
(*                                 PCUICInjectivity.v as                      *)
(*                                 [arity_reach_not_sort_of_inj], from        *)
(*                                 [TypeCtorInjStatement], (O2),              *)
(*                                 [WhnfOfStatement], [relevance_exclusive]   *)
(*                                 and [cumul_typing_gaps], and WITHOUT       *)
(*                                 [telescope_chain_app]                      *)
(*  ctor_param_telescope           PCUICRecordEta.v                           *)
(*  beta_obligation                Conversion/PCUICAlgoConvSound.v            *)
(*  ind_spine_inversion            Conversion/PCUICAlgoConvSound.v            *)
(*  record_eta_ctor_spine          Conversion/PCUICAlgoConvSound.v            *)
(*  telescope_chain_app            PCUICIndSpine.v                            *)
(*  ind_telescope_chain_ind        PCUICConstructSpine.v; PROVED in           *)
(*                                 PCUICInjectivity.v as                      *)
(*                                 [ind_telescope_chain_ind_of_inj], not      *)
(*                                 through [telescope_chain_app] but as       *)
(*                                 section 11's shape propagation carrying    *)
(*                                 the inductive's name and the spine length  *)
(*  branch_spine_subst_stmt        PCUICIotaTyping.v; fields of               *)
(*  iota_irrel_rhs_stmt            PCUICIotaTyping.v; [cumul_typing_gaps],    *)
(*  proj_arg_typing_stmt           PCUICIotaTyping.v; which applies the three *)
(*                                 lemmas that turn them into (G2a), (G2a')   *)
(*                                 and (G2e).  The record carries the SPINE   *)
(*                                 facts, so each is paid for once.           *)
(*  no_prod_chain_to_sort          Conversion/PCUICWhnfTypeShape.v (the one   *)
(*                                 residue [whnf_type_shape] still rests on); *)
(*                                 PROVED in PCUICInjectivity.v as            *)
(*                                 [no_prod_chain_to_sort_of_inj], from       *)
(*                                 [TypeCtorInjStatement], (O2),              *)
(*                                 [WhnfOfStatement], [SpecTypedStatement]    *)
(*                                 and [relevance_exclusive]                  *)
(*  AlgoReflNeStatement            HELD HERE, assumed by nothing; taken as an *)
(*                                 explicit parameter by the [cn_App],        *)
(*                                 [cn_Case] and [cn_Proj] branch lemmas of   *)
(*                                 AlgoConvComplete                           *)
(*  sort_chain_leq                 Conversion/PCUICWhnfTypeShape.v (the whole *)
(*                                 cost of reflexivity's [cd_Sort] AND        *)
(*                                 [cd_Prod] branches, consumed by            *)
(*                                 AlgoConvComplete as [hSortChain]).         *)
(*                                 PROVED in PCUICInjectivity.v as            *)
(*                                 [sort_chain_leq_of_inj], from              *)
(*                                 [TypeCtorInjStatement], (O2),              *)
(*                                 [WhnfOfStatement], [relevance_exclusive]   *)
(*                                 and [cumul_typing_gaps]                    *)
(*                                                                            *)
(*  How this list was produced, so it can be reproduced rather than trusted:  *)
(*  every name bound by a [Context] anywhere in pcuic/theories was collected  *)
(*  mechanically, and those not appearing in the table above were looked up.  *)
(*  Do the same after changing anything, since the table above is maintained  *)
(*  by hand.  Watch in particular for a consumer that assumes a statement     *)
(*  INLINE, in unfolded form, rather than by name: such a one is invisible to *)
(*  a search for the statement's name.                                        *)
(* ========================================================================== *)


(* ========================================================================== *)
(** * RESTATEMENT: proved elsewhere; not debt *)
(* ========================================================================== *)

(** (O3), which is where the [cumulSpec0] derivations come from, at the two
    checking layers.  Both are projections of [algo_impl_spec_all]. *)
(** [DISCHARGED]. Assumed by nothing.  Conversion/PCUICConvAssembly.v proves
    it, as [assembled_O3A], but cannot serve it: it requires
    Conversion/PCUICAlgoConvType.v and hence Conversion/PCUICAlgoConvSubst.v.
    Conversion/PCUICSoundnessOf.v exists for that reason and sits before all
    six consumers, none of which is in its [Require] closure, so each applies
    [algo_impl_spec_check_of] and takes that definition's eight hypotheses
    instead. *)
(** Proved as [algo_impl_spec_check_of] of Conversion/PCUICSoundnessOf.v,
    which reads the first projection off [algo_impl_spec_all] of
    Conversion/PCUICAlgoConvSound.v (O3). *)
Definition AlgoImpliesSpecCheckStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t u A,
    Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A.

(** (O3) at the whnf layer, a projection of [algo_impl_spec_all].  Same input
    as (O4)'s [hO3D], and used for the same thing. *)
(** [DISCHARGED]. Assumed by nothing.  The six files that assumed it apply
    [algo_impl_spec_whnf_of] of Conversion/PCUICSoundnessOf.v, for the reason
    given at the checking layer just above: the two are the first and second
    projection of one induction and are discharged together, at the same
    price. *)
(** Proved as [algo_impl_spec_whnf_of] of Conversion/PCUICSoundnessOf.v,
    which reads the second projection off [algo_impl_spec_all] of
    Conversion/PCUICAlgoConvSound.v (O3). *)
Definition AlgoImpliesSpecWhnfStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t u A,
    Σ ;;; Γ ⊢ t ≤D[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A.

(** (O4), proved in Conversion/PCUICAlgoConvType.v. *)
(** [DISCHARGED]. Assumed by nothing.  Conversion/PCUICAlgoConvType.v comes
    before all four consumers, and none of them is in its [Require] closure,
    so each applies [conv_type_conv] and takes that theorem's eleven
    hypotheses instead. *)
(** Proved as [conv_type_conv] of Conversion/PCUICAlgoConvType.v at a fixed
    environment, and as [algo_type_conversion] uniformly in it (O4). *)
Definition AlgoTypeConversionAtStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t u A B s,
    Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ |- B : tSort s ->
    Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s -> Σ ;;; Γ ⊢ t ≤A[pb] u : B.

(** Weak head normalisation, in the form [cc_red] consumes.  NOT a gap: it is
    [red_typed_to_whnf_whnf] of Conversion/PCUICNoBlock.v, proved there from
    [NormalizationIn] and that file's five progress residues, and [whnf_of] of
    Conversion/PCUICAlgoConvSym.v is one line over the same five. *)
(** [DISCHARGED]. Assumed by nothing.  Conversion/PCUICAlgoConvComplete.v
    takes the five progress residues and applies [red_typed_to_whnf_whnf]
    itself. *)
(** Proved as [red_typed_to_whnf_whnf] of Conversion/PCUICNoBlock.v, and as
    [whnf_of] of Conversion/PCUICAlgoConvSym.v. *)
Definition WhnfOfStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
    forall Γ A t,
    Σ ;;; Γ |- t : A -> ∑ u, red_typed typing Σ Γ A t u × whnf Σ Γ u.

(** Well-typedness of both sides of a specification conversion.  NOT a gap:
    this is [cumulSpec0_typing] of PCUICCumulTyping.v, which is proved and
    ends in [Qed], modulo the [cumul_typing_gaps] record its clients supply.
    Restated here so that this file does not take that record. *)
(** [DISCHARGED]. Assumed by nothing.  Conversion/PCUICAlgoConvComplete.v
    takes [cumul_typing_gaps] and applies [cumulSpec0_typing] itself. *)
(** Proved as [cumulSpec0_typing] of PCUICCumulTyping.v, modulo
    [cumul_typing_gaps]. *)
Definition SpecTypedStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t u A,
    Σ ;;; Γ ⊢ t ≤S[pb] u : A ->
    (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A).

(** Validity.  A THEOREM of this branch. *)
(** [DISCHARGED]. Assumed by nothing.  Conversion/PCUICAlgoConvComplete.v
    applies [validity_sort_full] of PCUICValidityFull.v itself. *)
(** Proved as [validity_full] of PCUICValidityFull.v, under no hypothesis. *)
Definition ValidSortStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ t T, Σ ;;; Γ |- t : T -> ∑ s, Σ ;;; Γ |- T : tSort s.

(** The one hypothesis that is NOT a section hypothesis of
    Conversion/PCUICAlgoConvSym.v: symmetry at the checking layer, which is
    that file's own conclusion [conv_check_sym].

    It is here only because the two motives below are stated on the bare
    derivation, with the induction hypothesis of the mutual induction
    discarded.  That induction hypothesis is precisely the [All2] that
    [cumul_mfixpoint_swap] consumes, so a [cn_Fix] case kept inside the
    induction of PCUICAlgoConvSym.v needs no such assumption; see the header. *)
(** [DISCHARGED]. Assumed by nothing.  Conversion/PCUICAlgoConvSym.v proves
    it and requires Conversion/PCUICAlgoConvSymFix.v, so the edge cannot be
    reversed; it did not have to be.  The three lemmas that assumed it in
    SymFix, [fix_swap_data_of_sym], [hFixSym] and [hCoFixSym], were used by
    NOTHING, in that file or out of it, so they moved into Sym after
    [conv_check_sym] and take the theorem in place of the hypothesis. *)
(** Proved as [conv_check_sym] of Conversion/PCUICAlgoConvSym.v (O5). *)
Definition ConvCheckSymAtStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ t u A,
    Σ ;;; Γ ⊢ t ≤A[Conv] u : A -> Σ ;;; Γ ⊢ u ≤A[Conv] t : A.

(** [DISCHARGED]. Assumed by nothing.  Conversion/PCUICAlgoConvTrans.v proves
    it and requires Conversion/PCUICAlgoConvComplete.v, so the edge cannot be
    reversed and does not have to be: [conv_check_trans] and [complete_Trans]
    live in Trans, after [conv_whnf_trans], and goal 1 of (O8),
    [cumul_Trans], is CLOSED there rather than conditionally closed. *)
(** Proved as [conv_whnf_trans] of Conversion/PCUICAlgoConvTrans.v. *)
Definition ConvWhnfTransStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t u v A,
    whnf Σ Γ A -> whnf Σ Γ t -> whnf Σ Γ u -> whnf Σ Γ v ->
    Σ ;;; Γ ⊢ t ≤D[pb] u : A -> Σ ;;; Γ ⊢ u ≤D[pb] v : A ->
    Σ ;;; Γ ⊢ t ≤D[pb] v : A.

(** The four shapes of a weak head normal TYPE.  [whnf] has eight rules; the
    four this rules out ([tLambda], a constructor spine, a cofixpoint spine
    and a primitive) are not types, so the statement is inversion of typing at
    a sort and nothing about conversion.  It is the same species as
    [no_type_former_at_prod] and [no_junk_at_ind], which this development
    already parks. *)
(** [DISCHARGED]. Assumed by nothing.  AlgoConvComplete and AlgoConvEta bind
    [hShape] as a [Let], from [arity_reach_not_sort] and
    [no_prod_chain_to_sort]. *)
(** Proved as [whnf_type_shape] of Conversion/PCUICWhnfTypeShape.v, down to
    the lambda residue. *)
Definition WhnfTypeShapeStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ A s,
    whnf Σ Γ A -> Σ ;;; Γ |- A : tSort s ->
    ((∑ s0, A = tSort s0) + (∑ na A0 B0, A = tProd na A0 B0))
    + ((∑ i univ args, A = mkApps (tInd i univ) args) + whne Σ Γ A).

(** The COFIXPOINT analogue of [hConstr]: a bare cofixpoint is not a type.
    It rules out [cd_CoFix] as an explanation of a comparison whose type index
    is a sort, exactly as [hConstr] rules out [cd_Construct].

    NOT a new global assumption: PCUICRecordEta.v derives it from
    [arity_reach_not_sort], the single residue [hConstr] already reduces to,
    and Conversion/PCUICConvAssembly.v supplies both from that one hypothesis.
    It is a [Context] here only because the derivation lives in a file that
    depends on this one.  The argument is short: only [type_CoFix] and
    [type_Cumul] can conclude at a bare [tCoFix], so the type is [dtype decl]
    up to a chain of sort-indexed conversions, and [wf_cofixpoint] forces
    [dtype decl] to be a telescope over an applied inductive, which is
    [arity_reach].

    Refutation attempted and failed, as it must: a witness would be a
    cofixpoint whose type is a sort, and [wf_cofixpoint] pins that type's
    conclusion to a coinductive spine. *)
(** [DISCHARGED]. Assumed by nothing.  PCUICRecordEta.v proves it as
    [no_cofix_at_sort_from_reach] and depends on none of its five consumers,
    so each of them requires that file and takes [arity_reach_not_sort], the
    ONE residue, in place of this statement and of [NoCtorAtSortStatement]
    together. *)
(** Derived in PCUICRecordEta.v from [arity_reach_not_sort]; also assembled in
    Conversion/PCUICConvAssembly.v. *)
Definition CoFixTyStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
    forall Γ mfix idx S,
    Σ ;;; Γ |- tCoFix mfix idx : tSort S -> False.

(** Reflexivity of the checking layer at a type, [algo_refl] of
    Conversion/PCUICAlgoConvSym.v, taken as data here so that this file does
    not inherit that file's [hNoBlock], which is refutable.  It is not
    symmetry. *)
(** [DISCHARGED]. Assumed by nothing.  Conversion/PCUICAlgoConvSym.v proves
    it as [algo_refl] and requires Conversion/PCUICSymAudit.v, so the edge
    cannot be reversed and does not have to be: the monomorphic audit lemmas
    live in Sym, after [algo_refl].  What that audit rests on is [hRefl] and
    [vg], and nothing else. *)
(** Proved as [algo_refl] of Conversion/PCUICAlgoConvSym.v, at a type. *)
Definition ReflTyStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
    forall Γ A s,
    Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ ⊢ A ≤A[Conv] A : tSort s.

(** The product shape, which is eta.  PROVED, in
    Conversion/PCUICAlgoConvEta.v; what follows is what that proof costs.  Eta
    expanding a neutral at a function type produces a comparison at the
    codomain whose subjects are one application longer, and the recursion
    terminates on the remaining arity of the type rather than on either
    derivation, so it needs a measure this file does not have.  Every piece of
    the conclusion is tied to a premise (the
    two subjects to their typings and their neutrality, the type to both
    typings), so the shape of refutation that caught [hProjTy] and
    [hProjTypes], a variable quantified but occurring only in the conclusion,
    does not apply: the only such variable is the inferred type [M], and it
    occurs in the [~W] premise.

    ** Where the measure comes from

    [NormalizationIn] on this branch is [Acc (cored Σ Γ)] on well typed terms,
    that is STRONG normalisation of [red1], so a measure exists in principle:
    the number of products in a normal form of the type.  What is missing is a
    way to speak of THE normal form.  The development has a deterministic WEAK
    HEAD strategy and deliberately no confluence, so a term has one weak head
    normal form but no canonical full normal form, and the natural measure is
    not definable without either confluence or a deterministic full reduction.
    This appears to be the only place in the development where one of those
    two is actually needed; everywhere else, [whred1_det] and [whnf_unique]
    are enough, transitivity included.  Note the contrast with the [cumul_Ind]
    case at a product type, where the number of eta steps is the remaining
    arity of the inductive, a natural number read off the declaration, so no
    such measure is needed there. *)
(** [DISCHARGED]. Assumed by nothing.  Conversion/PCUICAlgoConvEta.v PROVES
    it as [neutral_at_prod], and Conversion/PCUICAlgoConvComplete.v comes
    AFTER that file and applies the theorem.  The three lemmas Eta needs from
    Complete live in Conversion/PCUICAlgoConvProps.v, so that this edge can
    run this way. *)
(** PROVED as [neutral_at_prod] of Conversion/PCUICAlgoConvEta.v. *)
Definition NeutralAtProdStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t u na A0 B0 M,
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ |- t : tProd na A0 B0 ->
    Σ ;;; Γ |- u : tProd na A0 B0 ->
    Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M ->
    Σ ;;; Γ ⊢ t ≤D[pb] u : tProd na A0 B0.

(** The two facts that say a SORT and a CONSTRUCTOR SPINE cannot both be the
    type index of a comparison of two types.  Each rules out one rule of
    [conv_whnf] as an explanation of [A ≤D[Cumul] B : tSort S]. *)
(** [DISCHARGED]. Assumed by nothing.  PCUICRecordEta.v proves it as
    [no_constructor_at_sort_from_reach] from [arity_reach_not_sort], which is
    what its five consumers take instead. *)
(** Obtained in PCUICRecordEta.v from [arity_reach_not_sort], and also
    assembled in Conversion/PCUICConvAssembly.v. *)
Definition NoCtorAtSortStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ i k u args S,
    Σ ;;; Γ |- mkApps (tConstruct i k u) args : tSort S -> False.

(* ========================================================================== *)
(** * REDUCTION: genuinely open, strictly smaller than what it serves *)
(* ========================================================================== *)

(** Reflexivity of the checking layer.  This is the shape the owner asked for,
    and it is the ONE hypothesis this file parks in place of the removed rule.

    ** The recursion it stands for, and its measure

    Given [Σ ;;; Γ |- t : A]: normalise [A] to a weak head normal form [B]
    with [hWhnfOf], retype [t] at [B] with [retype_along_red], normalise [t]
    to a weak head normal form [t'], and case on the shapes of [B] and [t'].
    Every branch that closes does so by a rule of [conv_whnf] whose premises
    compare STRICT SUBTERMS of [t'] (and, at [cd_Prod], [cd_eta_fun] and
    [cd_CoFix], in an EXTENDED context), recursively at the checking layer.

    So the recursion is not structural in [t]: the subterms are subterms of
    [t'], the weak head normal form, and [t'] is not a subterm of [t].  The
    measure is the LEXICOGRAPHIC pair

        (the ordinal height of [Acc (cored Σ Γ) t],  size t)

    ordered lexicographically, which is well founded because

      - the first component exists on every well typed term: that is exactly
        [normΣ : NormalizationIn Σ], which on this branch is
        [Acc (cored Σ Γ) t] for well typed [t];
      - normalising [t] to [t'] either leaves [t] alone or takes at least one
        [whred1] step, and [whred1_red1] makes that a [red1] step, hence a
        [cored] step, so the first component strictly decreases and the second
        may do anything;
      - passing from [t'] to a strict subterm [s] leaves the first component
        no larger, since [red1] is a congruence, so a reduction sequence out
        of [s] lifts to one out of [t'] of the same length, and it makes the
        second component strictly smaller;
      - extending the context is harmless for the same reason: [red1] under a
        binder is a [red1] of the whole term, so the height of a subterm in
        [Γ ,, d] is bounded by the height of the term in [Γ].

    Nothing in the argument needs confluence, and nothing needs a canonical
    FULL normal form; contrast [NeutralAtProdStatement] of section 5, whose
    natural measure is the number of products in a normal form of the TYPE,
    which this development cannot speak of.

    ** Why it is parked here rather than proved

    Not for want of the measure: for want of INVERSION OF TYPING at a weak
    head normal form.  Every branch of the case analysis has to read the
    premises of its rule off the typing derivation of [t'] at [B], and this
    branch has no inversion principles beyond [inversion_Sort_wf] and
    [inversion_Prod_codom] of PCUICValidity.v.  Concretely:

      - [B] a sort, [t'] an applied inductive: [cd_Ind] wants
        [declared_inductive], [consistent_instance_ext] and a TYPE FOR EVERY
        ARGUMENT, which is inversion at an inductive spine, i.e. a
        [typing_spine] this build does not have (PCUICSpine.v is not in
        pcuic/_RocqProject.in);
      - [B] an applied inductive, [t'] a constructor spine: [cd_Construct],
        the same at [declared_constructor];
      - [t'] a cofixpoint: [cd_CoFix] wants the guard, the two [All]s and
        [wf_cofixpoint], which is inversion at [tCoFix];
      - [t'] NEUTRAL: the [cd_ne] family, which wants reflexivity of the
        NEUTRAL judgement, [AlgoReflNeStatement] below, a second mutual
        induction structural on the [whne] derivation.  FIVE of its seven
        cases are discharged in Conversion/PCUICAlgoConvComplete.v:
        [refl_at_tRel] ([cn_Rel]), [refl_ne_const], [refl_ne_fix],
        [refl_ne_cofix] and [refl_ne_proj].  Two are not, and each wants one
        specific thing beyond the recursion:

          - [cn_Case] wants the scrutinee's [~W] premise in BOTH directions
            and reflexivity of [cumul_predicate] and [cumul_branches], so it
            is the largest of the seven and not blocked on anything the others
            are not.

    Five branches are NOT of that species and they are settled below.

      - [B] a sort, [t'] a SORT: [refl_at_sort], whose whole cost is
        [sort_chain_leq] of Conversion/PCUICWhnfTypeShape.v.  The four side
        conditions of [cd_Sort] come from the typing derivation
        ([typing_wf_local], [typing_sort_wf] twice and [typing_wf_sort]), the
        [Conv] comparison is [compare_sort_refl], and the universe bound is
        the chain statement applied to [typing_sort_type].
      - [B] a sort, [t'] a PRODUCT: [refl_at_prod], and it costs NOTHING the
        sort branch did not.  [cd_Prod] mirrors [type_Prod] premise for
        premise, so [prod_type] carries them at the base of its chain and
        [prod_type_chain] hands them back together with a [sort_chain] from
        [Sort.sort_of_product s1 s2]; the bound is [sort_chain_leq] again, at a
        different base sort, which is why that statement is stated over an
        arbitrary sort rather than over [Sort.super].  The two comparison
        premises are the recursion at the domain and at the codomain.
      - [t'] a VARIABLE, at ANY type: [refl_at_tRel], free, [cn_Rel] taking
        its inferred type from a typing premise.
      - [B] a product, [t'] a LAMBDA is FREE: [refl_eta_lambda].
      - [B] a product, [t'] NOT a lambda is the residue, and it is NOT
        [NeutralAtProdStatement] alone; see [refl_at_prod_neutral] and the
        note above it.  Its NEUTRAL half is now unconditional, since
        [NeutralAtProdStatement] is discharged: what is left of that branch is
        a weak head normal form of function type that is an applied inductive,
        an applied constructor or an applied cofixpoint with a spine short of
        its declared arity.

    ** Refutation attempted

    Every variable of the statement occurs in the premise [Σ ;;; Γ |- t : A],
    so the shape that refuted [hProjTy], [hProjTypes] and five other
    statements of this development, a variable universally quantified that
    occurs only in the conclusion, does not apply: there is no such
    variable.  Nor is the statement vacuous or too strong: it
    is [cumul_Refl] of [cumulSpec0] read algorithmically, it is provable in
    logrel-mltt (Properties.agda's [refl~], [reflConv↑] and [reflConv↓], by
    exactly the recursion described above), and the branch lemmas below
    exhibit five of its cases discharged. *)
(** [REDUCTION]. Consumed by AlgoConvComplete (hRefl), AlgoConvSym (hRefl).   *)
(** Reflexivity of the checking layer; eleven cases of (O8) go through it. *)
Definition AlgoReflStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ t A, Σ ;;; Γ |- t : A -> Σ ;;; Γ ⊢ t ≤A[Conv] t : A.

(** The NEUTRAL half of the same mutual induction.  The inferred type is
    EXISTENTIAL, because the neutral judgement computes it rather than
    receiving it, and the caller relates it to whatever type it has in hand
    by (O14).

    Not assumed anywhere.  It is taken as an explicit parameter by the
    [cn_App], [cn_Case] and [cn_Proj] branch lemmas of
    Conversion/PCUICAlgoConvComplete.v, which is what makes those branches
    exhibitable before the mutual induction that discharges both halves at
    once is written.  It is named here rather than written out at each of
    those lemmas so that the three cannot drift apart. *)
Definition AlgoReflNeStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ t A, whne Σ Γ t -> Σ ;;; Γ |- t : A ->
    ∑ B, Σ ;;; Γ ⊢ t ~N[Conv] t ▹ B.

(** The substitution congruence at a LET binding, and the ONE thing goal 12 is
    missing.  Everything else about [cumul_LetIn] is discharged below: both
    subjects zeta step and so does the conclusion type, and the two lemmas
    above absorb all three steps.  What is left is that the induction
    hypothesis compares [u] and [u'] in [Γ ,, vdef na t ty] while the goal
    compares [u {0 := t}] with [u' {0 := t'}] in [Γ].

    NOT proved, and not provable by induction on the algorithmic derivation.
    Conversion/PCUICAlgoConvSubst.v settles that in its header: weak head
    normal forms are not stable under substitution, so every rule of
    [conv_whnf] carrying a normal form premise is unreplayable, and the two
    neutral judgements are not even stable AS STATEMENTS.  That file obtains
    the algorithmic congruence only by routing through the declarative one and
    back, and the way back is (O8), which is what this file is proving.  Its
    declarative counterpart, [cumulSpec0_subst0], is proved there outright, so
    this statement is a consequence of (O9) and not an independent axiom.

    Tied to the rule's data, as rule 2 of this development demands: each of
    [Γ], [na], [t], [t'], [ty], [codom], [u] and [u'] occurs in a premise, so
    the refutation that caught [hProjTy] and [hProjTypes], a variable
    universally quantified but occurring only in the conclusion, has nothing
    to attack.  Two instantiations were tried against it and neither refutes
    it: at [t' := t] and [u' := u] the conclusion is reflexivity at
    [u {0 := t}], which [complete_Refl] proves; at [u := tRel 0],
    [u' := tRel 0] and [codom := lift0 1 ty] the conclusion is the premise
    [Σ ;;; Γ ⊢ t ≤A[Conv] t' : ty] back again.  The conclusion is also well
    typed on the right, which is the other way a statement of this shape goes
    wrong: [u'] is typed at [codom] in [Γ ,, vdef na t ty] and [t'] is only
    CONVERTIBLE to [t], but conversion of contexts types [u'] in
    [Γ ,, vdef na t' ty] as well, so [u' {0 := t'}] is typed at
    [codom {0 := t'}], which is convertible to the index above. *)
(** [REDUCTION]. Consumed by AlgoConvComplete (hLetSubst). *)
(** The substitution congruence at a [vdef] binder; goal 12. *)
Definition ConvCheckSubstLetStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ na t t' ty codom u u',
    Σ ;;; Γ |- t : ty -> Σ ;;; Γ |- t' : ty ->
    Σ ;;; Γ ,, vdef na t ty |- u : codom ->
    Σ ;;; Γ ,, vdef na t ty |- u' : codom ->
    Σ ;;; Γ ⊢ t ≤A[Conv] t' : ty ->
    Σ ;;; Γ ,, vdef na t ty ⊢ u ≤A[Conv] u' : codom ->
    Σ ;;; Γ ⊢ u {0 := t} ≤A[Conv] u' {0 := t'} : codom {0 := t}.

(** The residue of the TRANSPARENT half of [cumul_Const]: two instantiations
    of the same constant body are convertible when the two instances are
    positionwise equal.  This is congruence of the algorithm under universe
    instance substitution, and it is not derivable from the rules here: the
    two bodies are arbitrary terms differing only in their instances, and no
    rule of [conv_whnf] relates two such terms without descending into them.

    Every variable of the conclusion is pinned by a premise: [body] by
    [cst_body], [decl] and [c] by [declared_constant], both instances by their
    consistency premises and by [cmp_universe_instance], and the type by the
    typing premise.  The refutation shape that caught [hProjTy] and
    [hProjTypes], a variable quantified but occurring only in the conclusion,
    therefore has nothing to attack.  At [u' := u] it degenerates to
    reflexivity at [body@[u]], which [complete_Refl] proves. *)
(** [REDUCTION]. Consumed by AlgoConvComplete (hConstBody). *)
(** Congruence under universe instance substitution; goal 8, transparent
    half. *)
Definition ConstBodyInstanceStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ c decl u u' body,
    declared_constant Σ c decl ->
    decl.(cst_body) = Some body ->
    consistent_instance_ext Σ decl.(cst_universes) u ->
    consistent_instance_ext Σ decl.(cst_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    Σ ;;; Γ |- tConst c u : decl.(cst_type)@[u] ->
    Σ ;;; Γ ⊢ body@[u] ≤A[Conv] body@[u'] : decl.(cst_type)@[u].

(** ** 5c. Record eta, goal 29

    The residue here is the CONVERSE of (O10).  (O10) says the pairwise
    comparison of projections implies the specification's single comparison of
    two rebuilt records, and its comment in PCUICAlgoConv.v says in as many
    words: "Stated in the direction the easy direction needs; the converse is
    what the hard direction will need."  This is the hard direction, so what is
    needed is the converse, and it is stated here rather than assumed silently.

    It carries the normalisation, and it has to.  [cd_eta_record] demands both
    subjects be weak head normal forms, and the peeling of section 5b does not
    help: the two rebuilt records are CONSTRUCTOR SPINES, which are already
    weak head normal and never step, so no strategy step relates the record
    built over [t] to the one built over the normal form of [t].  Moving
    between them is a congruence, not a reduction, which is why the statement
    takes the two reductions as premises and returns the [Alli] at the normal
    forms.

    Every variable of the conclusion is pinned by a premise: [args] and [univ]
    by the two typings, [idecl] and [mdecl] by [declared_projection], and [t']
    and [u'] by the two [red_typed] premises.  The refutation shape that caught
    [hProjTy] and [hProjTypes] therefore has nothing to attack.  The length
    equation is returned rather than assumed because it is not available at
    this rule: [cumul_η_record] does not carry it, while [cd_eta_record] needs
    it, and it is a fact about the inductive's arity, not about conversion. *)
(** [REDUCTION]. Consumed by AlgoConvComplete (hEtaRec). *)
(** The converse of (O10); goal 29. *)
Definition EtaRecordConverseStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ t u t' u' p mdecl idecl cdecl pdecl univ args,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    Σ ;;; Γ |- t : mkApps (tInd p.(proj_ind) univ) args ->
    Σ ;;; Γ |- u : mkApps (tInd p.(proj_ind) univ) args ->
    red_typed typing Σ Γ (mkApps (tInd p.(proj_ind) univ) args) t t' ->
    whnf Σ Γ t' ->
    red_typed typing Σ Γ (mkApps (tInd p.(proj_ind) univ) args) u u' ->
    whnf Σ Γ u' ->
    Σ ;;; Γ ⊢ mkApps (tConstruct p.(proj_ind) 0 univ)
                (args ++ mapi (fun i _ =>
                   tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) t)
                   idecl.(ind_projs))
         ≤A[Conv] mkApps (tConstruct p.(proj_ind) 0 univ)
                (args ++ mapi (fun i _ =>
                   tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) u)
                   idecl.(ind_projs))
         : mkApps (tInd p.(proj_ind) univ) args ->
    (#|args| = mdecl.(ind_npars))
    × Alli (fun i pd =>
              Σ ;;; Γ ⊢ tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) t'
                   ≤A[Conv] tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) u'
                   : subst0 (t' :: List.rev args) pd.(proj_type)@[univ])
           0 idecl.(ind_projs).

(** The inferred type of a neutral comparison whose left subject has an
    applied inductive type is again an applied inductive of the SAME
    inductive, with a spine of the same length, and is itself a type of that
    subject.  This is what [cd_ne_ind] does not say: it leaves [M]
    existential, and (O14), [NeTypeEqStatement] of
    Conversion/PCUICAlgoConv.v, is the principle it belongs to.

    ** The refutation this shape dodges

    The statement one would rather have is the RETARGETING,
    [t ~W[Conv] u ▹ M -> Σ ;;; Γ |- t : mkApps (tInd i univ) args ->
     t ~W[Conv] u ▹ mkApps (tInd i univ) args], and that one is FALSE.  Take a
    record [R] with one parameter and a fixpoint [mfix] whose [dtype] is
    [R (2+2)], at an index [idx] with [nth_error mfix idx = Some decl]; a bare
    fixpoint is neutral, [whne_tFix_bare], and [tFix mfix idx] has type [R 4]
    by [type_Cumul].  [cn_Fix] PINS the inferred type to [decl.(dtype)], and
    [cnw_red] can only weak head reduce it, while [R (2+2)] is an applied
    inductive and so already a normal form: no reduction takes it to [R 4].
    So every premise of the retargeting holds and its conclusion is
    underivable.  Keeping the inferred type EXISTENTIAL and asking only for
    its shape is what survives that counterexample, which satisfies this
    statement with [M := R (2+2)]: same inductive, same spine length, and a
    type of the subject.

    Every variable of the conclusion is pinned by a premise ([M] by the [~W]
    premise, [i], [univ] and [args] by the typing premise), so the shape that
    caught [hProjTy] and [hProjTypes], a variable quantified but occurring
    only in the conclusion, has nothing to attack either. *)
(** [REDUCTION]. Consumed by AlgoConvComplete. *)
(** From [cumul_Proj], goal 14. *)
Definition NeutralIndTypeStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ t u i univ args M,
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ |- t : mkApps (tInd i univ) args ->
    Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M ->
    ∑ univ' args',
      (M = mkApps (tInd i univ') args') × (#|args'| = #|args|)
      × (Σ ;;; Γ |- t : M).

(** The type of a projection out of an IRRELEVANT record is itself
    irrelevant.  This is the [cd_PI] branch, and it is the one branch of the
    case that is not about conversion at all: nothing in
    [declared_projection] constrains the sort of a field relative to the sort
    of the record, so this is a property of the well formedness of the
    inductive DECLARATION, and it is parked as such rather than derived.  It
    holds in the theory this development targets, where a structure in an
    irrelevant sort eliminates only into irrelevant sorts, so a record with a
    relevant field admits no projection; PCUIC's [declared_projection] does
    not record that restriction.

    Nothing about conversion appears in it, so the irrelevance refutation
    that killed "two neutrals are related only by a neutral comparison" has
    no purchase, and every variable of the conclusion is pinned by a premise:
    [c] by its typing, [mdecl], [idecl] and [pdecl] by [declared_projection],
    [u] and [args] by the typing of [c].  With [complete_PI] it closes the
    branch outright. *)
(** [REDUCTION]. Consumed by AlgoConvComplete. *)
(** From [cumul_Proj], goal 14; about the declaration only. *)
Definition ProjIrrelevantStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ p mdecl idecl cdecl pdecl u args c,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = ind_npars mdecl ->
    Σ ;;; Γ |- c : mkApps (tInd p.(proj_ind) u) args ->
    is_irrelevant typing Σ Γ (mkApps (tInd p.(proj_ind) u) args) ->
    is_irrelevant typing Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]).

(** The type of a projection is stable, up to [Cumul], under weak head
    reduction of the SCRUTINEE.  Three of the six branches need it, because
    the conclusion type of [cumul_Proj] is built from the scrutinee [c] while
    every rule of [conv_whnf] that applies speaks of its normal form [cn].

    This is NOT the refutable "a comparison may be taken at any type index":
    the two types here are tied to each other by the reduction [c ⇝w* cn]
    that is a premise, and are not two types that happen to share a subject.
    (That refutation, for the record, is at [Cumul]:
    [tSort Type0 ≤A[Cumul] tSort Type1 : tSort Type2] holds by [cd_Sort],
    whose bound is [super Type1 <= Type2], while the same comparison at
    [tSort Type1] would need [super Type1 <= Type1].)  At [cn = c] it
    degenerates to reflexivity at the projection type, which [complete_Refl]
    proves from the sort typing premise.

    It is parked rather than proved for the reason
    Conversion/PCUICAlgoConvSubst.v records at [ConvCheckSubstLetStatement]:
    it is a substitution congruence, here along a reduction of one of the
    substituted terms, and the algorithmic relation admits none, weak head
    normal forms not being stable under substitution.  [hO2] and
    [red_typed_cumulSpec0] give the corresponding SPECIFICATION comparison at
    once; turning that into an algorithmic one is (O8), which is what this
    file is proving. *)
(** [REDUCTION]. Consumed by AlgoConvComplete. *)
(** From [cumul_Proj], goal 14. *)
Definition ProjTypeRedStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ p mdecl idecl cdecl pdecl u args c cn s,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = ind_npars mdecl ->
    Σ ;;; Γ |- c : mkApps (tInd p.(proj_ind) u) args ->
    red_typed typing Σ Γ (mkApps (tInd p.(proj_ind) u) args) c cn ->
    Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s ->
    Σ ;;; Γ ⊢ subst0 (cn :: List.rev args) pdecl.(proj_type)@[u]
         ≤A[Conv] subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s.

(** When the two normal forms make both projections REDEXES, the two
    contracta are comparable at the projection's type.  This is the
    [cd_Construct] and [cd_CoFix] branches at once: those are the only two
    shapes a weak head normal scrutinee can have that let [tProj] step, by
    [wh_proj] and by [wh_cofix_proj] respectively, [wh_proj_c] being ruled
    out by the scrutinee being normal.

    Neither branch is free.  At [cd_Construct] the two contracta are the two
    projected FIELDS, and the rule's [All3] compares the two spines at a list
    [typs] that the rule constrains in no way at all, so nothing ties the
    field comparison to the projection's type; recovering it means knowing
    that a well typed constructor spine has its arguments at the
    constructor's own argument types, which is the constructor spine analysis
    of PCUICConstructSpine.v and not conversion.  At [cd_CoFix] the two
    contracta are [tProj p (mkApps fn args)] for the two unfoldings, so the
    branch is a CORECURSIVE step: it reduces the case to itself at a larger
    term, and closing it needs the guarded coinduction this file does not
    have.

    The conclusion is pinned to the projection's OWN type and not asked at an
    arbitrary common type of the two contracta, which is what keeps the
    irrelevance refutation away: at an arbitrary type the statement would say
    that a comparison holding at one type holds at any other the two subjects
    have, and [cd_PI] refutes that.  Every variable of the conclusion is
    pinned by a premise: [arg] and [arg'] by the two step premises, [cn] and
    [cn'] by the [conv_whnf] premise and their typings, [u] and [args] by
    those typings, [pdecl] by [declared_projection]. *)
(** [REDUCTION]. Consumed by AlgoConvComplete. *)
(** From [cumul_Proj], goal 14. *)
Definition ProjStepStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ p mdecl idecl cdecl pdecl u args cn cn' arg arg',
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = ind_npars mdecl ->
    whnf Σ Γ cn -> whnf Σ Γ cn' ->
    Σ ;;; Γ |- cn : mkApps (tInd p.(proj_ind) u) args ->
    Σ ;;; Γ |- cn' : mkApps (tInd p.(proj_ind) u) args ->
    Σ ;;; Γ ⊢ cn ≤D[Conv] cn' : mkApps (tInd p.(proj_ind) u) args ->
    Σ ;;; Γ |- tProj p cn ⇝w arg -> Σ ;;; Γ |- tProj p cn' ⇝w arg' ->
    Σ ;;; Γ ⊢ arg ≤A[Conv] arg'
         : subst0 (cn :: List.rev args) pdecl.(proj_type)@[u].

(** Both case terms are redexes.  A weak head normal scrutinee that is not
    neutral leaves [wh_case] blocked, so the step is [wh_iota], [wh_iota_irrel]
    or [wh_cofix_case], and the statement says the two contracta are
    comparable at the case's own type.

    Neither of the two ways it arises is free.  At [wh_iota] the contracta are
    the two [iota_red]s, and relating them means relating the branch bodies at
    the branch type, which [cumul_branches] gives at the type list [typs] that
    the rule constrains in no way at all, and instantiating the branch context
    with the constructor's arguments, which is the constructor spine analysis
    of PCUICConstructSpine.v and not conversion.  At [wh_cofix_case] the
    contracta are two case terms again, on the two unfoldings, so the branch
    is a CORECURSIVE step and closing it needs the guarded coinduction this
    file does not have.  [wh_iota_irrel] is goal 21's own rule, which section
    6 already records as the one reduction rule that is not a strategy step.

    Every variable of the conclusion is pinned: [v] and [v'] by the two step
    premises, and the type by the same premises that pin it in
    [CaseNeutralStatement]. *)
(** [REDUCTION]. Consumed by AlgoConvComplete. *)
(** From [cumul_Case], goal 15. *)
Definition CaseStepStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ ci p p' pty ps c cn cn' brs brs' typs indices mdecl idecl v v',
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl
                         idecl indices predctx ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                       ptm brs ->
    cumul_predicate (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A)
                    (compare_universe Σ Conv) Γ p p' pty ps ->
    cumul_branches (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ p brs brs'
                   typs ->
    whnf Σ Γ cn -> whnf Σ Γ cn' ->
    Σ ;;; Γ |- cn : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    Σ ;;; Γ |- cn' : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    Σ ;;; Γ ⊢ cn ≤D[Conv] cn'
         : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    Σ ;;; Γ |- tCase ci p cn brs : mkApps ptm (indices ++ [c]) ->
    Σ ;;; Γ |- tCase ci p' cn' brs' : mkApps ptm (indices ++ [c]) ->
    Σ ;;; Γ |- tCase ci p cn brs ⇝w v ->
    Σ ;;; Γ |- tCase ci p' cn' brs' ⇝w v' ->
    Σ ;;; Γ ⊢ v ≤A[Conv] v' : mkApps ptm (indices ++ [c]).

(** One case term is normal and the other steps.  [conv_whnf_ind_mixed] above
    confines this to two rules, and its conclusion is a premise here so that
    whoever discharges the statement starts from that confinement rather than
    re-deriving it.

    Under [cd_PI] the scrutinee type is irrelevant, one scrutinee is neutral
    and the other is a constructor or cofixpoint spine, and this is goal 21's
    obstruction in another guise: [wh_iota_irrel] fires on the spine and
    nothing fires on the neutral, so the two sides are related only if the
    case's own type is irrelevant too, which does not follow (a record in an
    irrelevant sort may still eliminate into a relevant one).  Under
    [cd_eta_record] the scrutinee type is a record, the two scrutinees are
    related projectionwise, and again one side reduces while the other does
    not.

    Every variable of the conclusion is pinned by a premise, exactly as in
    [CaseNeutralStatement], and the conclusion is at the specification rule's
    own type for the same reason. *)
(** [REDUCTION]. Consumed by AlgoConvComplete. *)
(** From [cumul_Case], goal 15; confined to proof irrelevance and record
    eta. *)
Definition CaseMixedStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb ci p p' pty ps c cn cn' brs brs' typs indices mdecl idecl,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl
                         idecl indices predctx ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                       ptm brs ->
    cumul_predicate (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A)
                    (compare_universe Σ Conv) Γ p p' pty ps ->
    cumul_branches (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ p brs brs'
                   typs ->
    whnf Σ Γ cn -> whnf Σ Γ cn' ->
    Σ ;;; Γ |- cn : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    Σ ;;; Γ |- cn' : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    Σ ;;; Γ ⊢ cn ≤D[Conv] cn'
         : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    ((whne Σ Γ cn × (whne Σ Γ cn' -> False))
     + ((whne Σ Γ cn -> False) × whne Σ Γ cn')) ->
    (is_irrelevant typing Σ Γ
       (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices))
     + (∑ pr mdecl0 idecl0 cdecl0 pdecl0,
          declared_projection Σ pr mdecl0 idecl0 cdecl0 pdecl0
          × (pr.(proj_ind) = ci.(ci_ind)))) ->
    Σ ;;; Γ |- tCase ci p cn brs : mkApps ptm (indices ++ [c]) ->
    Σ ;;; Γ |- tCase ci p' cn' brs' : mkApps ptm (indices ++ [c]) ->
    Σ ;;; Γ ⊢ tCase ci p cn brs ≤A[pb] tCase ci p' cn' brs'
         : mkApps ptm (indices ++ [c]).

(** (O8), the hard direction, [SpecImpliesAlgoStatement] of PCUICAlgoConv.v at
    this [Σ].  It is NOT discharged anywhere on this branch and is explicitly
    out of scope there; it is assumed here because, as the header argues, no
    weaker bridge can do the job.  Every algorithmic statement below rests on
    it, and nothing above does.

    Split in two on purpose.  [hO8Ty] is (O8) restricted to comparisons of two
    TYPES, at a sort.  That restricted form is all the clients need, since what
    they have to move is a type index, and it is the only form
    [conv_check_subst0_sort] below uses; the unrestricted [hO8] is used only
    where the conclusion sits at an arbitrary type.  Keeping them apart says
    precisely how much of the hard direction each result costs. *)
(** [REDUCTION]. Consumed by AlgoConvSubst (hO8Ty), AlgoConvSym (hO8Ty). *)
(** (O8) restricted to two types compared at a sort. *)
Definition SpecImpliesAlgoTypeStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb A B s,
    wf_local Σ Γ -> Σ ;;; Γ ⊢ A ≤S[pb] B : tSort s ->
    Σ ;;; Γ ⊢ A ≤A[pb] B : tSort s.

(** [REDUCTION]. Consumed by AlgoConvSubst (hO8). *)
(** (O8) at one environment, unrestricted. *)
Definition SpecImpliesAlgoAtStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t u A,
    wf_local Σ Γ -> Σ ;;; Γ ⊢ t ≤S[pb] u : A -> Σ ;;; Γ ⊢ t ≤A[pb] u : A.

(** ** And in general, modulo COMPLETENESS

    The congruence is already proved for the SPECIFICATION, in the empty
    context and at the constant's own universes, by
    [typing_univ_instance_congr_decl] of Typing/PCUICUnivInstanceCongr.v.  The
    constant's type is closed, so weakening the algorithmic comparison from
    the empty context to [Γ] is [weakening_conv_check_0] of
    Conversion/PCUICAlgoConvRename.v followed by [lift_closed].  What is left
    between the two is the CONVERSE of (O3), completeness of the checking
    layer at a type comparison.  It is not symmetry, and it is not a
    consequence of anything assumed in Conversion/PCUICAlgoConvSym.v, so this
    settles the shape of the debt [hConstSym] really carries. *)
(** [REDUCTION]. Consumed by PCUICSymAudit (hCompleteA). *)
(** Completeness of the checking layer at a type comparison. *)
Definition CompleteAStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ A B s,
    Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort s -> Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s.

(** The [cd_CoFix] residue of (O5), and it is the SAME transitivity that
    [hCoFixReindex] of Conversion/PCUICAlgoConvType.v is, composed on the
    other side.

    [cd_CoFix] concludes at an arbitrary [A] and carries its own re-indexing,
    [dtype decl ≤A[Cumul] A], where [decl] is the declaration at [idx] in the
    LEFT mfixpoint.  Swapping the two sides makes the left mfixpoint [mfix']
    and the declaration [d'], so the swapped rule wants
    [dtype d' ≤A[Cumul] A], and what the induction supplies is the backward
    comparison [dtype d' ≤A[Conv] dtype decl] carried by [cumul_mfixpoint].
    Composing the two is transitivity, at two different sort indices.

    Nothing else in the rule has to move: every other premise is carried
    twice, once at [mfix] and once at [mfix'], and [cumul_mfixpoint] is
    swapped by [cumul_mfixpoint_swap] of Conversion/PCUICAlgoConvSymFix.v,
    which [cn_CoFix] already uses.

    Refutation attempted: every variable occurs in a premise, [d'] and [sx]
    included, and the conclusion is at the rule's own [tSort s] rather than at
    an existential sort, so there is no variable free to vary in the
    conclusion alone.  The pattern that refuted [hProjTypes] does not apply. *)
(** [REDUCTION]. Consumed by AlgoConvSym (hCoFixSymReindex). *)
(** The [cd_CoFix] residue of (O5). *)
Definition CoFixSymReindexStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ mfix mfix' idx decl d' A s sx,
    nth_error mfix idx = Some decl ->
    nth_error mfix' idx = Some d' ->
    wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
    Σ ;;; Γ ⊢ d'.(dtype) ≤A[Conv] decl.(dtype) : tSort sx ->
    Σ ;;; Γ ⊢ decl.(dtype) ≤A[Conv] A : tSort s ->
    Σ ;;; Γ ⊢ d'.(dtype) ≤A[Conv] A : tSort s.

(** The residual at [cn_Proj], which infers a [subst0] over the scrutinee and
    the parameters while its swap infers one over the other scrutinee and the
    other parameters.

    [declared_projection] is what TIES the projection body to the
    environment, and that premise is what keeps the statement standing.
    Leaving the body universally quantified instead, occurring in the
    conclusion alone, is REFUTABLE, by [proj_ty_refutes] of
    Conversion/PCUICSubstAudit.v: choosing [pd.(proj_type)] to be a de Bruijn
    index past the head of the substitution makes the conclusion compare a
    term that is not closed in its own context, which [cc_red]'s typing
    premise contradicts through [subject_closed], and
    [proj_ty_refutes_from_data] shows the two premises of that weaker shape
    are jointly satisfiable at [cn_Proj], so the refutation is not vacuous.
    With [declared_projection] in hand the projection type is not the
    auditor's to choose: [on_projection] places it in the projection context,
    so it is closed there, and the de Bruijn index the refutation needs does
    not exist.

    What is left is [ProjTySafeStatement] of Conversion/PCUICSubstAudit.v, and
    [proj_ty_safe_of_O15] shows THAT is (O15) of
    Conversion/PCUICAlgoConvSubst.v followed by [hO8Ty] and nothing else.  Two
    things separate the two statements: the passage from the two spine
    comparisons to the two
    [subslet]s, which is [projection_subslet] of PCUICValidityProj.v over
    [IndParamsStatement]; and the two universe instances, which
    [ProjTySafeStatement] deliberately keeps equal and whose general case is
    Typing/PCUICUnivInstanceCongr.v, the second of the two gaps the (O15) note
    lists. *)
(** [REDUCTION]. Consumed by AlgoConvSym (hProjTy). *)
(** The [cn_Proj] residue of (O5).  It also produces the SWAPPED projection
    type at that sort, because [cn_Proj] carries the typing of its inferred
    type and the swap is at a new scrutinee, a new parameter spine and a new
    universe instance.  That is not extra debt: it is what validity gives once
    the substitution is known to be one. *)
Definition SymProjTyStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ (i : inductive) mdecl idecl cdecl pdecl
    (pr : projection) univ univ' args args' c c' T S,
    declared_projection Σ pr mdecl idecl cdecl pdecl ->
    pr.(proj_ind) = i ->
    #|args| = mdecl.(ind_npars) ->
    #|args'| = mdecl.(ind_npars) ->
    Σ ;;; Γ ⊢ c ~W[Conv] c' ▹ T ->
    Σ ;;; Γ ⊢ mkApps (tInd i univ) args
         ≤A[Conv] mkApps (tInd i univ') args' : tSort S ->
    ∑ s', (Σ ;;; Γ |- subst0 (c' :: List.rev args') pdecl.(proj_type)@[univ']
                 : tSort s')
          × (Σ ;;; Γ ⊢ subst0 (c :: List.rev args) pdecl.(proj_type)@[univ]
               ≤A[Conv] subst0 (c' :: List.rev args') pdecl.(proj_type)@[univ']
               : tSort s').

(** One inference rule whose swap is parked whole, stated as exactly the motive
    at that head former.  [cn_Const] infers [decl.(cst_type)@[u]] and its swap
    infers [decl.(cst_type)@[u']], so the residual is a UNIVERSE INSTANCE
    congruence for the ALGORITHMIC relation.  Typing/PCUICUnivInstanceCongr.v
    has it for the specification only, and lifting it means building a
    [cc_red], hence normalising [cst_type@[u]].

    Parking it at the motive is sound HERE and nowhere else on this list:
    [cn_Const] has no conversion premise, so its case binds no induction
    hypothesis and none is discarded.  [cn_Const_swap] of
    Conversion/PCUICSymAudit.v proves the [~N] half unconditionally, and
    [hConstSym] is proved EQUIVALENT there to [const_univ_congr], a statement
    mentioning no symmetry; so the real debt at this rule is completeness of
    the checking layer, not symmetry.

    [cn_Fix], [cn_CoFix] and [cn_Case] must NOT be parked here in the same
    way: stating them at the motive on the bare derivation discards the
    induction hypothesis, so discharging them at that type would prove
    symmetry from symmetry.  They are closed inside the induction instead, by
    [cn_Fix_sym] and [cn_CoFix_sym] of Conversion/PCUICAlgoConvSymFix.v and by
    [cn_Case_sym] of Conversion/PCUICSymAudit.v, none of which assumes any
    symmetry. *)
(** [REDUCTION]. Consumed by AlgoConvSym (hConstSym), PCUICSymAudit. *)
(** The [cn_Const] residue of (O5). *)
Definition ConstSymStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb c u u' A,
    Σ ;;; Γ ⊢ tConst c u ~N[pb] tConst c u' ▹ A ->
    ∑ B s, (Σ ;;; Γ ⊢ tConst c u' ~N[Conv] tConst c u ▹ B)
           × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s).

(** The two residues of the [cn_Case] case, both stated over a [cn_Case]
    DERIVATION so that every piece of the conclusion is tied to the rule's own
    data, and neither mentioning symmetry.

    Parking a single [hCaseSym] here, at the motive, would be circular:
    [hCaseSym_entails_predicate_swap], [hCaseSym_entails_branches_swap] and
    [hCaseSym_entails_scrutinee_swap] of Conversion/PCUICSymAudit.v derive the
    three swapped sub-comparisons from such a hypothesis and a [cn_Case]
    derivation alone, while the call site has [IHp], [IHc] and [IHbrs] in hand
    and would be dropping all three.

    What is left once the case is closed from those three induction hypotheses
    by [cn_Case_sym] is:

    - [hCaseTy], the comparison of the two INFERRED types, which is the same
      kind of residual as at [cn_App] and [cn_Proj]: the inferred type mentions
      the left predicate, the indices and the scrutinee, and the swap infers
      the primed one;
    - [hCaseCtx], the two context moves, which are congruence of
      [inst_case_context] under the predicate's own parameter and instance
      comparisons, transported to the relation (O12) consumes.  Both are
      structural and neither is about symmetry. *)
(** [REDUCTION]. Consumed by AlgoConvSym (hCaseTy). *)
(** The first [cn_Case] residue of (O5). *)
Definition CaseTyStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
    forall Γ pb ci p p' c c' brs brs' (indices indices' : list term)
    mdecl idecl,
    Σ ;;; Γ ⊢ tCase ci p c brs ~N[pb] tCase ci p' c' brs'
         ▹ mkApps (it_mkLambda_or_LetIn
                     (case_predicate_context ci.(ci_ind) mdecl idecl p)
                     p.(preturn))
                  (indices ++ [c]) ->
    ∑ s, Σ ;;; Γ
           ⊢ mkApps (it_mkLambda_or_LetIn
                       (case_predicate_context ci.(ci_ind) mdecl idecl p)
                       p.(preturn))
                    (indices ++ [c])
           ≤A[Conv] mkApps (it_mkLambda_or_LetIn
                       (case_predicate_context ci.(ci_ind) mdecl idecl p')
                       p'.(preturn))
                    (indices' ++ [c'])
           : tSort s.

(** [REDUCTION]. Consumed by AlgoConvSym (hCaseCtx). *)
(** The second [cn_Case] residue of (O5), the two context moves. *)
Definition CaseCtxStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
    forall Γ pb ci p p' c c' brs brs' (typs indices : list term)
    mdecl idecl,
    Σ ;;; Γ ⊢ tCase ci p c brs ~N[pb] tCase ci p' c' brs'
         ▹ mkApps (it_mkLambda_or_LetIn
                     (case_predicate_context ci.(ci_ind) mdecl idecl p)
                     p.(preturn))
                  (indices ++ [c]) ->
    @ctx_change cf Σ (Γ ,,, inst_case_predicate_context p')
                     (Γ ,,, inst_case_predicate_context p)
    × All3 (fun br br' (_ : term) =>
              @ctx_change cf Σ (Γ ,,, inst_case_branch_context p' br')
                               (Γ ,,, inst_case_branch_context p br))
           brs brs' typs.

(** ** Swapping the spine of [cd_Ind] and of [cd_Construct]

    These two are the price of tying the spine's argument types to the head's
    telescope.  A rule whose two sides merely shared a list of argument types
    [typs] that no premise related to the declaration could swap that list in
    one line with [All3_swap], and that line was free only because the list was
    free.  With the types read off the telescope, reading a spine backwards is
    not a syntactic operation:

      - [cs_cons] substitutes the LEFT argument into the codomain, so the
        swapped spine walks the telescope substituted with [args'] instead of
        with [args], and every intermediate domain moves;
      - the head type itself moves, from [idecl.(ind_type)@[u]] to
        [idecl.(ind_type)@[u']].

    Both moves are conversions, so what is really needed is stability of
    [conv_spine] under conversion of the type it is read against, which is
    (O4) for the spine plus injectivity of [tProd].  Neither can be used here:
    Conversion/PCUICAlgoConvType.v, where (O4) lives, depends on this file.
    This is the same obstruction the NEUTRAL layers meet, which is why (O5) is
    stated existentially there; see the design note in
    Conversion/PCUICAlgoConv.v, section 7.

    Both are given the per-argument swapped comparisons as DATA, in the
    [conv_spine_all] shape the induction actually produces, exactly as
    [fix_swap_data] and [case_swap_data] take theirs.  So neither of them
    assumes symmetry: they assume only that a spine whose arguments are known
    to compare both ways can be read backwards.

    Refutation attempted.  The shape refuted seven times in this development
    is a variable quantified universally and occurring only in the conclusion.
    There is none here: both conclusions are EXISTENTIAL in the type the
    swapped spine ends at, and every universally quantified variable occurs in
    a premise.  Asking instead for the swapped spine to end at the SAME type
    is refutable outright, since the end type of a spine is computed from the
    head's type and the arguments substituted into it, so it differs as soon
    as the telescope is dependent. *)
(** [REDUCTION]. Consumed by AlgoConvSym (hIndSpineSwap). *)
(** Reading [cd_Ind]'s spine backwards. *)
Definition IndSpineSwapStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ (i : inductive) mdecl idecl u u' args args' s S
    (sp : conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤A[Conv] v : A)
            (typing Σ) Γ (idecl.(ind_type)@[u]) args args' (tSort s)),
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    conv_spine_all _ (fun Δ t v A (_ : Σ ;;; Δ ⊢ t ≤A[Conv] v : A) =>
                        Σ ;;; Δ ⊢ v ≤A[Conv] t : A)
      (typing Σ) (fun _ _ _ _ => unit)
      Γ (idecl.(ind_type)@[u]) args args' (tSort s) sp ->
    wf_sort Σ s -> wf_sort Σ S -> compare_sort Σ Conv s S ->
    ∑ s', (conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤A[Conv] v : A)
             (typing Σ) Γ (idecl.(ind_type)@[u']) args' args (tSort s'))
          × wf_sort Σ s' × compare_sort Σ Conv s' S.

(** [REDUCTION]. Consumed by AlgoConvSym (hCtorSpineSwap). *)
(** Reading [cd_Construct]'s spine backwards. *)
Definition CtorSpineSwapStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ (i : inductive) k mdecl idecl cdecl u u'
    args args' T A s
    (sp : conv_spine (fun Δ t v A0 => Σ ;;; Δ ⊢ t ≤A[Conv] v : A0)
            (typing Σ) Γ (type_of_constructor mdecl cdecl (i, k) u)
            args args' T),
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    conv_spine_all _ (fun Δ t v A0 (_ : Σ ;;; Δ ⊢ t ≤A[Conv] v : A0) =>
                        Σ ;;; Δ ⊢ v ≤A[Conv] t : A0)
      (typing Σ) (fun _ _ _ _ => unit)
      Γ (type_of_constructor mdecl cdecl (i, k) u) args args' T sp ->
    Σ ;;; Γ |- A : tSort s ->
    Σ ;;; Γ ⊢ T ≤A[Conv] A : tSort s ->
    ∑ T', (conv_spine (fun Δ t v A0 => Σ ;;; Δ ⊢ t ≤A[Conv] v : A0)
             (typing Σ) Γ (type_of_constructor mdecl cdecl (i, k) u')
             args' args T')
          × (Σ ;;; Γ ⊢ T' ≤A[Conv] A : tSort s).

(** [cd_Prod] against [cd_Prod].  The two derivations agree on the type index
    [tSort S] and on the middle product, and nothing else: the left one takes
    its domain comparison at [tSort s1] and its codomain comparison in
    [Γ ,, vass na a] at [tSort s2], the right one at its own [tSort s1'] and
    in [Γ ,, vass na' a'] at [tSort s2'].  Composing them therefore needs
    (O12), [ContextConversionStatement] of PCUICAlgoConv.v, to move the right
    codomain comparison to the left binder, and a re-indexing of both
    comparisons at the left derivation's sorts.

    That re-indexing is NOT the general principle "a comparison can be taken
    at any type index", which is REFUTABLE: with [pb = Cumul],
    [tSort Type0 ≤A[Cumul] tSort Type1 : tSort Type2] holds by [cd_Sort],
    whose bound is [Sort.super Type1 ≤ Type2], while the same comparison at
    [tSort Type1] would need [Sort.super Type1 ≤ Type1], and no other rule
    produces it ([cd_PI] needs [tSort Type1] irrelevant, [cd_ne_type] needs
    [tSort Type0] neutral).  What is
    true, and what this hypothesis asserts, is the re-indexing along the sorts
    the OTHER derivation's own premises make the middle product's domain and
    codomain inhabit; that is why the statement is over the two derivations
    rather than over one comparison and a free sort. *)
(** [REDUCTION]. Consumed by AlgoConvTrans (hProdTrans). *)
(** [cd_Prod] against [cd_Prod]. *)
Definition ProdTransStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb na na' na'' a a' a'' b b' b'' S,
    Σ ;;; Γ ⊢ tProd na a b ≤D[pb] tProd na' a' b' : tSort S ->
    Σ ;;; Γ ⊢ tProd na' a' b' ≤D[pb] tProd na'' a'' b'' : tSort S ->
    Σ ;;; Γ ⊢ tProd na a b ≤D[pb] tProd na'' a'' b'' : tSort S.

(** [cd_Ind] against [cd_Ind], and [cd_Construct] against [cd_Construct].

    The spine is a [conv_spine] walking the head's own type, so there is no
    free list of argument types to align, and what these two statements ask is
    sharper than such an alignment: the two spines are read against
    [idecl.(ind_type)@[u]] and [idecl.(ind_type)@[u']], and the second one
    substitutes [args'] where the first substitutes [args], so their
    intermediate domains differ by exactly the conversions the two derivations
    themselves establish.  Re-reading the second at the first's types is
    therefore stability of [conv_spine] under conversion of the type it walks,
    which is (O4) for the spine plus injectivity of [tProd]; neither is
    available here, since Conversion/PCUICAlgoConvType.v depends on this file
    through Conversion/PCUICAlgoConvComplete.v.  So these are not provable
    here; they say what is actually missing instead of hiding it behind a free
    list of types.

    Both take the per-argument induction hypotheses as DATA, in the
    [conv_spine_all] shape the induction produces, so neither assumes
    transitivity of the argument comparisons: those compose by themselves.

    Refutation tried, the pattern being a variable quantified universally and
    occurring only in the conclusion.  There is none: every variable of either
    statement occurs in a premise, and the conclusion is at the FIRST spine's
    end type rather than at a fresh one, which is the whole content.  The
    [Cumul] mismatch of two sort indices that refutes re-indexing in general
    does not apply either: every comparison here is at [Conv], both rules
    comparing their instances and their arguments at [Conv] because inductive
    cumulativity is out of scope for this development. *)
(** [REDUCTION]. Consumed by AlgoConvTrans (hIndSpineTrans). *)
(** [cd_Ind] against [cd_Ind]. *)
Definition IndSpineTransStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ (i : inductive) mdecl idecl u u' u''
    args args' args'' s s'
    (sp : conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C)
            (typing Σ) Γ (idecl.(ind_type)@[u]) args args' (tSort s)),
    declared_inductive Σ i mdecl idecl ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    cmp_universe_instance (compare_universe Σ Conv) u' u'' ->
    conv_spine_all _
      (fun Δ x y C (_ : Σ ;;; Δ ⊢ x ≤A[Conv] y : C) => forall z,
         Σ ;;; Δ ⊢ y ≤A[Conv] z : C -> Σ ;;; Δ ⊢ x ≤A[Conv] z : C)
      (typing Σ) (fun _ _ _ _ => unit)
      Γ (idecl.(ind_type)@[u]) args args' (tSort s) sp ->
    conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C) (typing Σ)
      Γ (idecl.(ind_type)@[u']) args' args'' (tSort s') ->
    conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C) (typing Σ)
      Γ (idecl.(ind_type)@[u]) args args'' (tSort s).

(** [REDUCTION]. Consumed by AlgoConvTrans (hCtorSpineTrans). *)
(** [cd_Construct] against [cd_Construct]. *)
Definition CtorSpineTransStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ (i : inductive) k mdecl idecl cdecl
    u u' u'' args args' args'' T T'
    (sp : conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C)
            (typing Σ) Γ (type_of_constructor mdecl cdecl (i, k) u)
            args args' T),
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    cmp_universe_instance (compare_universe Σ Conv) u' u'' ->
    conv_spine_all _
      (fun Δ x y C (_ : Σ ;;; Δ ⊢ x ≤A[Conv] y : C) => forall z,
         Σ ;;; Δ ⊢ y ≤A[Conv] z : C -> Σ ;;; Δ ⊢ x ≤A[Conv] z : C)
      (typing Σ) (fun _ _ _ _ => unit)
      Γ (type_of_constructor mdecl cdecl (i, k) u) args args' T sp ->
    conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C) (typing Σ)
      Γ (type_of_constructor mdecl cdecl (i, k) u') args' args'' T' ->
    conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C) (typing Σ)
      Γ (type_of_constructor mdecl cdecl (i, k) u) args args'' T.

(** The four pairs [cd_Construct]'s unrestricted type index creates:
    [cd_eta_fun] against [cd_Construct] and [cd_eta_record] against
    [cd_Construct], in both orders.  In all four the MIDDLE term is a
    constructor spine, at a product type or at a record type, and the
    composite has to be built by the eta rule, whose premises the constructor
    rule does not carry: at a product it needs the two eta expansions
    compared, at a record it needs the projections compared.

    This is transitivity restricted to a constructor spine in the middle.  It
    does NOT entail the theorem, which needs every other pair as well, and it
    is not assumed anywhere else in this file.  The alternative repair,
    restricting [cd_Construct]'s type index to an applied inductive, is
    REFUTED: a partially applied constructor such as [@cons nat] is a weak
    head normal form of product type, so [cd_Construct] at a [tProd] index has
    both its typing premises and the restricted rule would lose those
    comparisons.  Partially applied spines are reached through [cd_eta_fun]
    instead, which is exactly why this overlap exists. *)
(** [REDUCTION]. Consumed by AlgoConvTrans (hConstructMid). *)
(** Transitivity restricted to a constructor spine in the middle. *)
Definition ConstructMidStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t v A i k univ args,
    Σ ;;; Γ ⊢ t ≤D[pb] mkApps (tConstruct i k univ) args : A ->
    Σ ;;; Γ ⊢ mkApps (tConstruct i k univ) args ≤D[pb] v : A ->
    Σ ;;; Γ ⊢ t ≤D[pb] v : A.

(** The same four pairs for [cd_CoFix], and for the same reason: that rule too
    concludes at an ARBITRARY type index, read off its two re-indexing
    premises, so it overlaps [cd_eta_fun] at a product type and
    [cd_eta_record] at a record type, in both orders.  The middle term is a
    bare cofixpoint, and the composite has to be built by the eta rule, whose
    premises [cd_CoFix] does not carry.

    Restricting the index is not an option here either, and less so than at
    [cd_Construct]: [cumul_CoFix] in the specification concludes at
    [dtype decl], which is an arbitrary type, and pinning the algorithmic rule
    to it is what refutes (O4); see the design note at [cd_CoFix].

    This is transitivity restricted to a bare cofixpoint in the middle.  It
    does NOT entail the theorem, and it is not assumed anywhere else in this
    file.  [cd_CoFix] against [cd_CoFix] does NOT use it: that pair composes
    by [cumul_mfixpoint_compose] and the LEFT rule's own re-indexing premise,
    with no residue.

    Refutation attempted: every variable occurs in a premise, and the middle
    term is pinned to a [tCoFix], so this is not transitivity in disguise. *)
(** [REDUCTION]. Consumed by AlgoConvTrans (hCoFixMid). *)
(** Transitivity restricted to a bare cofixpoint in the middle. *)
Definition CoFixMidStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t v A mfix idx,
    Σ ;;; Γ ⊢ t ≤D[pb] tCoFix mfix idx : A ->
    Σ ;;; Γ ⊢ tCoFix mfix idx ≤D[pb] v : A ->
    Σ ;;; Γ ⊢ t ≤D[pb] v : A.

(** [cd_eta_record] on the LEFT, against anything.  Its [Alli] premise
    compares the projections of [t] and [u] at the type index
    [subst0 (t :: List.rev args) ...], which mentions the LEFT term, so the
    induction hypotheses it carries can only consume a comparison of the
    projections of [u] with those of [v] AT THAT SAME INDEX.  This hypothesis
    supplies it, from the two derivations and the typing of [t].

    Two things it is not.  It is not the refutable shape with a FREE
    projection body: the body is tied to the environment by
    [declared_projection], so the de Bruijn index reading past the head of the
    substitution, which refutes that shape, does not exist ([on_projection]
    places the body in the projection context).  And it is not transitivity:
    it asserts nothing about [t], whose projections are then related to [v]'s
    by the rule's own induction hypotheses. *)
(** [REDUCTION]. Consumed by AlgoConvTrans (hEtaProjsMove). *)
(** [cd_eta_record] on the left, against anything. *)
Definition EtaProjsMoveStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t u v p mdecl idecl cdecl pdecl univ args,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = ind_npars mdecl ->
    Σ ;;; Γ |- t : mkApps (tInd (proj_ind p) univ) args ->
    Σ ;;; Γ ⊢ t ≤D[pb] u : mkApps (tInd (proj_ind p) univ) args ->
    Σ ;;; Γ ⊢ u ≤D[pb] v : mkApps (tInd (proj_ind p) univ) args ->
    Alli (fun n pd =>
            Σ ;;; Γ ⊢ tProj (mkProjection (proj_ind p) (ind_npars mdecl) n) u
                 ≤A[Conv] tProj (mkProjection (proj_ind p) (ind_npars mdecl) n) v
                 : subst0 (t :: List.rev args) (proj_type pd)@[univ])
         0 (ind_projs idecl).

(** [cd_ne_ind] against [cd_eta_record]: two neutrals compared at a record
    type, then an eta expansion.  The composite can only be [cd_eta_record],
    since [v] need not be neutral, so it needs the projections of [t] compared
    with those of [v]; and the LEFT derivation's only premise is the neutral
    comparison [t ~W u], whose induction hypothesis lives at the neutral layer
    and says nothing about projections.  So there is no induction hypothesis
    to discard here, which is what separates this from a hypothesis stated at
    the motive of a rule that does bind some.

    The refutation tried is a scoping one, as at [hEtaProjsMove]: choose a
    projection body reading past the head of the substitution.  It does not
    apply, for the same reason, [declared_projection] being a premise. *)
(** [REDUCTION]. Consumed by AlgoConvTrans (hNeEtaRecord). *)
(** [cd_ne_ind] against [cd_eta_record]. *)
Definition NeEtaRecordStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb t u v i univ args M,
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M ->
    Σ ;;; Γ |- t : mkApps (tInd i univ) args ->
    Σ ;;; Γ |- u : mkApps (tInd i univ) args ->
    Σ ;;; Γ ⊢ u ≤D[pb] v : mkApps (tInd i univ) args ->
    Σ ;;; Γ ⊢ t ≤D[pb] v : mkApps (tInd i univ) args.

(** [cn_App] against [cn_App].  The induction hypothesis at the head delivers
    the composite head comparison at the LEFT product [tProd na A B], so the
    rule can be rebuilt as soon as the right derivation's argument comparison,
    which is taken at ITS domain [A1], is read at [A].  Both products are
    inferred types of the same middle head [t'], which is what ties [A] to
    [A1]: PCUIC's subtyping is INVARIANT in the domain of a product, so two
    types of one neutral that are both products have convertible domains, and
    that is (O14), [NeTypeEqStatement] of PCUICAlgoConv.v, in the form this
    rule meets it.

    The refutation tried is the [Cumul] one recorded at [hProdTrans]: it does
    not apply, both comparisons being at [Conv] ([cn_App] compares its
    arguments at [Conv] and nothing else), and the free-variable pattern does
    not occur, [A] and [A1] both being pinned by the two head premises. *)
(** [REDUCTION]. Consumed by AlgoConvTrans (hAppArg). *)
(** [cn_App] against [cn_App]. *)
Definition AppArgStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
    forall Γ t t' t'' a' a'' na A B na1 A1 B1,
    Σ ;;; Γ ⊢ t ~W[Conv] t' ▹ tProd na A B ->
    Σ ;;; Γ ⊢ t' ~W[Conv] t'' ▹ tProd na1 A1 B1 ->
    Σ ;;; Γ ⊢ a' ≤A[Conv] a'' : A1 ->
    Σ ;;; Γ ⊢ a' ≤A[Conv] a'' : A.

(** The [dtype] alignment.  The right derivation's comparison of the two
    types is read at the sort the LEFT derivation's own existential picked.
    Stated over the two comparisons, so [Γ], [B], [C] and [s] are all pinned
    by a premise and only [A] and [s'] are not, each of them occurring in a
    premise alone.

    The refutation tried is the [Cumul] one recorded at [hProdTrans], a
    comparison of two sorts whose bound holds at one index and fails at
    another.  It does not apply: both [cumul_mfixpoint] clauses are at [Conv],
    where [cd_Sort] forces the two sorts equal and the index only has to bound
    their successor, and the first premise already types [B] at [tSort s].
    The free-variable pattern does not occur either, [s] being pinned by the
    first premise rather than universally quantified. *)
(** [REDUCTION]. Consumed by AlgoConvTrans (hMfixSortAlign). *)
(** The [dtype] alignment of [cn_Fix] and [cn_CoFix]. *)
Definition MfixSortAlignStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ A B C s s',
    Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s ->
    Σ ;;; Γ ⊢ B ≤A[Conv] C : tSort s' ->
    Σ ;;; Γ ⊢ B ≤A[Conv] C : tSort s.

(** The [dbody] alignment: the right derivation's body comparison is read in
    the LEFT fixpoint context at the LEFT type.  Both moves are the ones
    Conversion/PCUICAlgoConvSymFix.v performs in the other direction, in
    [conv_check_move_body]: the context move is (O12), fed with the
    [cumul_ctx] that [cumul_ctx_fix_context] builds out of the WHOLE
    [cumul_mfixpoint] premise, and the type move is (O4) at the weakened
    [dtype] comparison, both fixpoint contexts having the same length.  The
    first premise is that whole premise, and it is what makes the context move
    stateable at all: one pair of declarations does not relate the two
    contexts.

    The refutation tried is again the [Cumul] one of [hProdTrans].  It does
    not apply, every comparison here being at [Conv].  Every variable of the
    conclusion occurs in a premise: [Γ], [mfix], [d] and [d'] in the third,
    [d''] in the fourth; [mfix'] and [s] occur in premises alone. *)
(** [REDUCTION]. Consumed by AlgoConvTrans (hMfixBodyAlign). *)
(** The [dbody] alignment of [cn_Fix] and [cn_CoFix]. *)
Definition MfixBodyAlignStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ mfix mfix' d d' d'' s,
    cumul_mfixpoint (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ mfix mfix' ->
    Σ ;;; Γ ⊢ d.(dtype) ≤A[Conv] d'.(dtype) : tSort s ->
    Σ ;;; Γ ,,, fix_context mfix ⊢ d.(dbody) ≤A[Conv] d'.(dbody)
      : lift0 #|fix_context mfix| d.(dtype) ->
    Σ ;;; Γ ,,, fix_context mfix' ⊢ d'.(dbody) ≤A[Conv] d''.(dbody)
      : lift0 #|fix_context mfix'| d'.(dtype) ->
    Σ ;;; Γ ,,, fix_context mfix ⊢ d'.(dbody) ≤A[Conv] d''.(dbody)
      : lift0 #|fix_context mfix| d.(dtype).

(** [REDUCTION]. Consumed by AlgoConvType (hRelUniq). *)
(** The relevance of the sort a type inhabits does not depend on the
    derivation.  PROVED in PCUICRelevanceUnique.v as
    [rel_sort_unique_of_agree], from uniqueness of types
    ([PCUICNormalComplete.DeepTypeAgree]) and [TypeCtorInjStatement]. *)
Definition RelSortUniqueStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ A s s',
    Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ |- A : tSort s' ->
    isSortRel s Irrelevant -> isSortRel s' Irrelevant.

(** The [cd_Construct] residue of (O4), and it is the SAME statement as
    [hCoFixReindex] just below, at the other rule that carries its own
    re-indexing.

    [cd_Construct] walks its spine against [type_of_constructor] with
    [conv_spine], which
    ends at a type [T] the telescope computes rather than at the conclusion
    type; pinning the conclusion to [T] would make the rule incomplete for the
    reason recorded at [cd_Ind] in Conversion/PCUICAlgoConv.v, so the rule
    carries [T ≤A[Cumul] A] instead, exactly as [cd_CoFix] carries
    [dtype decl ≤A[Cumul] A].  (O4) then has to compose that premise with the
    type comparison it is given, and composing two conversions IS transitivity
    of the algorithmic relation at a sort index.

    Same status as [hCoFixReindex]: proved at the whnf layer as
    [conv_whnf_trans] of Conversion/PCUICAlgoConvTrans.v, which cannot be
    imported here without closing a cycle through
    Conversion/PCUICAlgoConvComplete.v.

    Refutation attempted, the pattern being a variable quantified in the
    conclusion only.  There is none: [T] occurs in the second premise, [A] in
    all three, [s] in the first two, [B] and [S] in the third, and the
    conclusion is stated at [tSort S] rather than at an existential sort so
    that the typing of [B] the case needs is the one the last premise already
    supplies through [conv_whnf_type_typed]. *)
(** [REDUCTION]. Consumed by AlgoConvType (hConstructReindex). *)
(** The [cd_Construct] residue of (O4). *)
Definition ConstructReindexStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ T A B s S,
    Σ ;;; Γ |- A : tSort s ->
    Σ ;;; Γ ⊢ T ≤A[Conv] A : tSort s ->
    Σ ;;; Γ ⊢ A ≤D[Conv] B : tSort S ->
    Σ ;;; Γ ⊢ T ≤A[Conv] B : tSort S.

(** The [cd_CoFix] residue of (O4), and it is TRANSITIVITY of the type
    comparison, restricted to the one place the rule needs it.

    [cd_CoFix] carries its own re-indexing, [dtype decl ≤A[Cumul] A], the way
    [cd_Sort] carries [compare_sort Σ Cumul (Sort.super s') S]; see the design
    note at that rule.  (O4) has to rebuild the rule at [B], so it has to
    compose that premise with the type comparison [A ≤D[Cumul] B] it is given.
    At [cd_Sort] and [cd_Prod] the same step is [etransitivity] on
    [compare_sort] and costs nothing.  Here the re-indexing is a full
    conversion, so composing it IS transitivity of the algorithmic relation at
    a sort index.

    That statement is proved, at the whnf layer, as [conv_whnf_trans] of
    Conversion/PCUICAlgoConvTrans.v.  It cannot be imported here:
    PCUICAlgoConvTrans.v goes through Conversion/PCUICAlgoConvComplete.v,
    which needs (O4), so importing it would close a cycle.  So it is parked,
    in the shape the case meets, and every variable it quantifies over occurs
    in one of its premises.

    Refutation attempted: the pattern that killed [hProjTypes], a variable
    universally quantified but occurring only in the conclusion, does not
    occur.  The only candidate is [S], and it occurs in the last premise; the
    conclusion is at [tSort S] rather than at an existential sort precisely so
    that the typing of [B] the case needs is the one the last premise already
    gives, through [conv_whnf_type_typed]. *)
(** [REDUCTION]. Consumed by AlgoConvType (hCoFixReindex). *)
(** The [cd_CoFix] residue of (O4). *)
Definition CoFixReindexStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ mfix idx decl A B s S,
    nth_error mfix idx = Some decl ->
    wf_cofixpoint Σ mfix ->
    Σ ;;; Γ |- A : tSort s ->
    Σ ;;; Γ ⊢ decl.(dtype) ≤A[Conv] A : tSort s ->
    Σ ;;; Γ ⊢ A ≤D[Conv] B : tSort S ->
    Σ ;;; Γ ⊢ decl.(dtype) ≤A[Conv] B : tSort S.

(** The [cd_eta_record] residue, and it is a comparison of two TYPE INDICES
    and nothing about projections.

    The shape to avoid here moves a projection comparison from
    [subst0 (t :: rev args) pd.(proj_type)@[univ]] to the same with [args'] and
    [univ'] with NOTHING relating the two spines or the two instances.  That
    shape is REFUTABLE, by [proj_types_refutes] of
    Conversion/PCUICSubstAudit.v: with [pd.(proj_type)] chosen as a de Bruijn
    index reading past the head of the substitution, the conclusion compares a
    term that is not closed in its own context, which [cc_red]'s typing
    premise contradicts through [subject_closed].  It is also too weak to be
    worth having, since applied to the RAW [Alli] premise it drops [IHa].

    What is assumed instead is the residue that is left once the case is
    closed from [IHa] by [alli_proj_types_move] of that file: for the two
    spines and the two instances that [cd_Ind] ACTUALLY relates, the projection
    types substituted over them compare.  Every piece of the conclusion is
    tied to a premise: [args] to [args'] by the [All3], [univ] to [univ'] by
    [cmp_universe_instance], the projection bodies to the declaration, and [t]
    by its typing.  So the [subject_closed] test does not apply.

    This is (O15), [SubstListCongruenceStatement] of
    Conversion/PCUICAlgoConvSubst.v, followed by (O8) restricted to types, at
    the substitution [t :: List.rev args] over the projection context, whose
    [subslet] is what [declared_projection] and the spine typing supply.  It is
    stated here in the shape the case meets rather than derived, because the
    passage from the spine typing to that [subslet] is the parameter subslet
    of PCUICIndSpine.v, which is carried separately. *)
(** [REDUCTION]. Consumed by AlgoConvType (hProjIndices). *)
(** The [cd_eta_record] residue of (O4). *)
Definition ProjIndicesStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ (i : inductive) mdecl idecl univ univ'
    args args' s S t,
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) univ ->
    consistent_instance_ext Σ mdecl.(ind_universes) univ' ->
    cmp_universe_instance (compare_universe Σ Conv) univ univ' ->
    conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C) (typing Σ)
      Γ (idecl.(ind_type)@[univ]) args args' (tSort s) ->
    Σ ;;; Γ |- mkApps (tInd i univ) args : tSort S ->
    Σ ;;; Γ |- mkApps (tInd i univ') args' : tSort S ->
    Σ ;;; Γ |- t : mkApps (tInd i univ) args ->
    Alli (fun _ pd => ∑ S',
            Σ ;;; Γ ⊢ subst0 (t :: List.rev args) pd.(proj_type)@[univ]
                 ≤A[Conv] subst0 (t :: List.rev args') pd.(proj_type)@[univ']
                 : tSort S')
         0 idecl.(ind_projs).

(** The irrelevant half of [case_ctor_fires], named rather than proved: the
    step is [wh_iota_irrel], whose conversion premise between the lifted case
    type and the branch type is not supplied by [inversion_Case].  It is the
    same content as [gaps_iota_irrel_rhs] of PCUICCumulTyping.v seen from the
    reduction side. *)
(** [REDUCTION]. Consumed by PCUICConstructSpine (hIrrelFires). *)
(** The irrelevant half of [case_ctor_fires]. *)
Definition IrrelFiresStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ ci p ind k u args brs indices mdecl idecl,
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    Σ ;;; Γ |- mkApps (tConstruct ind k u) args
             : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    is_irrelevant typing Σ Γ
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    ∑ v, Σ ;;; Γ |- tCase ci p (mkApps (tConstruct ind k u) args) brs ⇝w v.

(** Validity's residue, now a SINGLE fact, about the parameters of an applied
    inductive.  Two of the three fields of [IndParamsStatement] are proved: the case
    predicate's spine by [case_predicate_spine_subst] (PCUICCasePredicate.v),
    and the projection's stored type by [projection_type_valid]
    (PCUICProjTypeValid.v), which needs nothing beyond [wf Σ].  So only this
    one travels. *)
(** [REDUCTION]. Consumed by PCUICConvAssembly (vgp). *)
(** The [cd_Construct] residue of (O4), [hConstructReindex] of
    Conversion/PCUICAlgoConvType.v.  Same content and same reason as
    [hCoFixReindex] just below: [cd_Construct] now walks its spine against
    [type_of_constructor] and carries the re-indexing from the type the spine
    ends at to its conclusion type, so (O4) has to compose that premise with
    the type comparison it is handed. *)
(** [REDUCTION]. Consumed by PCUICConvAssembly (hConstructReindex). *)
(** The environment-quantified [ConstructReindexStatement]. *)
Definition ConstructReindexEnvStatement {cf : checker_flags} : Type :=
    forall Σ : global_env_ext, wf Σ -> @ConstructReindexStatement cf Σ.

(** The [cd_CoFix] residue of (O4), [hCoFixReindex] of
    Conversion/PCUICAlgoConvType.v.  It is transitivity of the algorithmic
    type comparison at the one place [cd_CoFix]'s re-indexing premise needs
    it, and it is parked rather than assembled because the file that proves
    transitivity, Conversion/PCUICAlgoConvTrans.v, goes through (O4) itself.
    See the comment at the hypothesis. *)
(** [REDUCTION]. Consumed by PCUICConvAssembly (hCoFixReindex). *)
(** The environment-quantified [CoFixReindexStatement]. *)
Definition CoFixReindexEnvStatement {cf : checker_flags} : Type :=
    forall Σ : global_env_ext, wf Σ -> @CoFixReindexStatement cf Σ.

(** (O4)'s side conditions other than (O3) and the retyping bundle.

    - [relevance_exclusive] (Conversion/PCUICNormalLegacy.v): a term is not both
      relevant and irrelevant.  PROVED in PCUICRelevanceUnique.v, from
      uniqueness of types and injectivity of the type constructors;
    - [no_sort_at_sProp] (Conversion/PCUICSortRelevance.v): a sort is never
      typed at [sProp];
    - [arity_reach_not_sort] (PCUICRecordEta.v, section 4): the one residue
      that "a constructor spine is not a type" reduces to.  (O4)'s [hConstr]
      is obtained from it by [no_constructor_at_sort_from_reach], so [hConstr]
      is not assumed;
    - [hRelUniq]: the relevance of the sort a type is typed at does not depend
      on which sorting derivation is used;
    - [hProjIndices]: the [cd_eta_record] residue of (O4), a comparison of the
      two TYPE INDICES, for the two parameter spines and the two universe
      instances that [cd_Ind] relates.  The looser shape that moves a
      projection comparison with nothing relating the two spines is refutable,
      in Conversion/PCUICSubstAudit.v. *)
(** [REDUCTION]. Consumed by PCUICConvAssembly (hRelUniq). *)
(** The environment-quantified [RelSortUniqueStatement]. *)
Definition RelSortUniqueEnvStatement {cf : checker_flags} : Type :=
    forall Σ : global_env_ext, wf Σ -> @RelSortUniqueStatement cf Σ.

(** [REDUCTION]. Consumed by PCUICConvAssembly (hProjIndices). *)
(** The environment-quantified [ProjIndicesStatement]. *)
Definition ProjIndicesEnvStatement {cf : checker_flags} : Type :=
    forall Σ : global_env_ext, wf Σ -> @ProjIndicesStatement cf Σ.

(* ========================================================================== *)
(** * PLACEHOLDER: its conclusion IS the served goal restricted to a case *)
(* ========================================================================== *)

(** The branch [cn_Case] was written for: two NEUTRAL scrutinees, comparable
    at the scrutinee type, make the two case terms comparable.  It is parked
    whole, because [cn_Case] wants five things this case does not have, and
    each of the five is a known open item rather than a step of the argument.

    - The FOUR MIRROR premises, the return type judgement, the side
      conditions and the branch typing at the right hand predicate [p'].
      [cumul_Case] carries them only at [p].  They are inversion of the
      typing of [tCase ci p' c' brs'], which this file has (from
      [hSpecTyped]) but at the LEFT hand type [mkApps ptm (indices ++ [c])],
      so the inversion has to peel a [type_Cumul] first; the design note at
      [cn_Case] in Conversion/PCUICAlgoConv.v records why the rule carries
      them.
    - The SWAPPED scrutinee premise, [c' ~W[Conv] c] at the [p'] spine.  This
      is the fourth mirror, and it is exactly what
      [hCaseSym_entails_scrutinee_swap] of Conversion/PCUICSymAudit.v derives
      from a [cn_Case] hypothesis stated at the motive.  It is symmetry, (O5),
      and not something the induction hypothesis at the scrutinee supplies.
    - The forward scrutinee premise at the RIGHT type.  The induction
      hypothesis gives a checking comparison, and the neutral one it yields
      through [cd_ne_ind] infers a type of its own that the rule leaves
      existential; [cn_Case] pins the type to [p]'s own instance and
      parameters.  This is the same obstruction [NeutralIndTypeStatement] of
      section 5d isolates, and the same refutation applies to the naive
      repair of retargeting a neutral comparison to another type.

    Every variable of the conclusion is pinned by a premise: [cn] and [cn']
    by their typings and by the [conv_whnf] premise, [c] by the two typings
    of the case terms, [p'], [brs'] and [typs] by [cumul_predicate] and
    [cumul_branches], [indices] by the side conditions.  The conclusion is at
    the specification rule's OWN type and not at an arbitrary common type of
    the two case terms, which is what keeps the irrelevance refutation away:
    at an arbitrary type the statement would say that a comparison holding at
    one type holds at any other the two subjects have, and [cd_PI] refutes
    that. *)
(** [PLACEHOLDER]. Consumed by AlgoConvComplete. *)
(** Its conclusion IS goal 15's neutral branch; it reduces nothing. *)
Definition CaseNeutralStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb ci p p' pty ps c cn cn' brs brs' typs indices mdecl idecl,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl
                         idecl indices predctx ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                       ptm brs ->
    cumul_predicate (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A)
                    (compare_universe Σ Conv) Γ p p' pty ps ->
    cumul_branches (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ p brs brs'
                   typs ->
    Σ ;;; Γ |- cn : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    Σ ;;; Γ |- cn' : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    whne Σ Γ cn -> whne Σ Γ cn' ->
    Σ ;;; Γ ⊢ cn ≤D[Conv] cn'
         : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    Σ ;;; Γ |- tCase ci p cn brs : mkApps ptm (indices ++ [c]) ->
    Σ ;;; Γ |- tCase ci p' cn' brs' : mkApps ptm (indices ++ [c]) ->
    Σ ;;; Γ ⊢ tCase ci p cn brs ≤A[pb] tCase ci p' cn' brs'
         : mkApps ptm (indices ++ [c]).

(** [cn_Case] against [cn_Case].  The rule carries seven typing premises at
    two predicates, a [cumul_predicate], a [cumul_branches] and TWO scrutinee
    comparisons, the forward one and the mirror one.  Composing two of them
    needs the predicate's return comparison
    moved between [Γ ,,, inst_case_predicate_context p] and the primed
    context, each branch body moved between its two branch contexts, and the
    mirror scrutinee premise rebuilt in the composite orientation, which is
    the one direction the induction hypotheses do not run in: the left
    derivation's mirror premise composes on the WRONG side.  That is the same
    obstruction (O5) meets at this rule, where it is [cn_Case_sym] of
    Conversion/PCUICSymAudit.v plus [hCaseTy] and [hCaseCtx].

    Parked over the two DERIVATIONS, so that every piece of the conclusion is
    tied to the rule's own data, and with the right-hand side left as an
    arbitrary [v] so that no shape has to be guessed at the call site.

    ** Why this one is NOT replaceable by alignments, unlike [hMfixSortAlign]
       and [hMfixBodyAlign]

    The attempt was made and it fails.  The rule has eleven premises, and the
    composite needs all eleven, with the third predicate [p''] and the third
    branch list [brs''] read off the right derivation.  Seven of them cost
    nothing new:

    - [declared_inductive] is the left derivation's, the right one's being the
      same declaration by [decl_ind_inj];
    - the three typing premises at [p] and [brs] are the left derivation's,
      taken verbatim, which is why the composite is built at the LEFT sort
      [ps];
    - [cumul_predicate] and [cumul_branches] are composed by [IHp] and
      [IHbrs], which do carry the right hypotheses per element, after three
      ALIGNMENTS of exactly the species this section already parks: the
      [hArgsAlign] move between the two lists of parameter types, the move of
      the return comparison from [Γ ,,, inst_case_predicate_context p'] at
      [tSort ps'] to [Γ ,,, inst_case_predicate_context p] at [tSort ps], and
      the move of each branch body between the two branch contexts;
    - the FORWARD scrutinee premise needs no alignment at all, the motive at
      the [~W] layer accepting an arbitrary [pb'] and an arbitrary inferred
      type on the right: [IHc], of type
      [forall v pb' B, Σ ;;; Γ ⊢ c' ~W[pb'] v ▹ B ->
       Σ ;;; Γ ⊢ c ~W[Conv] v ▹ mkApps (tInd ci p.(puinst)) (p.(pparams) ++ indices)],
      consumes the right derivation's forward premise verbatim.

    Four do not, and the last of them is what makes this hypothesis different
    in kind from [hMfixSortAlign] and [hMfixBodyAlign].

    The three typing premises at [p''] and [brs''] are the right derivation's,
    and the right derivation states them at ITS sort [ps'], while the
    composite, built at [ps], wants them at [ps].  Nothing forces [ps = ps']:
    the conclusion [mkApps ptm (indices ++ [c])] does not mention the sort, so
    the two derivations pick it independently, and building at [ps'] instead
    only moves the same problem to the LEFT triple.  Re-indexing a TYPING at
    another sort of the same term is not a re-indexing of a comparison; it is
    uniqueness of types, which this branch does not have.

    The fourth is the MIRROR scrutinee premise, and it is not an alignment of
    anything.  The composite must
    supply [Σ ;;; Γ ⊢ c'' ~↓[Conv] c ▹ mkApps (tInd ci p''.(puinst))
      (p''.(pparams) ++ indices'')].  In hand are the RIGHT derivation's
    mirror premise, which relates [c''] to [c'] at exactly that type, and the
    LEFT derivation's mirror premise, which relates [c'] to [c].  Composing
    them means composing on the LEFT of [c'], and the induction runs the other
    way: [IHc2] has type
    [forall v pb' B, Σ ;;; Γ ⊢ c ~W[pb'] v ▹ B ->
     Σ ;;; Γ ⊢ c' ~W[Conv] v ▹ mkApps (tInd ci p'.(puinst)) (p'.(pparams) ++ indices')],
    so it extends [c'] past [c] on the RIGHT and says nothing about [c''], and
    no induction hypothesis is attached to the right derivation's premises at
    all, [conv_mutrect] running on the left derivation alone.

    So closing that premise is composing two [~↓] derivations neither of which
    is a subderivation of the left one, which is the theorem itself and not a
    re-indexing.  Stating it would be transitivity at the [~↓] layer under
    another name, and trading this one hypothesis for that plus five others
    would be a worse bargain, not a better one.  It is therefore left as it
    is, with the account above of which premises it is really carrying. *)
(** [PLACEHOLDER]. Consumed by AlgoConvTrans (hCaseTrans). *)
(** The only hypothesis of the development that still assumes what is being
    proved. *)
Definition CaseTransStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
    forall Γ pb pb' ci p p' c c' brs brs' v T T',
    Σ ;;; Γ ⊢ tCase ci p c brs ~N[pb] tCase ci p' c' brs' ▹ T ->
    Σ ;;; Γ ⊢ tCase ci p' c' brs' ~N[pb'] v ▹ T' ->
    Σ ;;; Γ ⊢ tCase ci p c brs ~N[Conv] v ▹ T.

(* ========================================================================== *)
(** * REFUTED: kept only because a machine checked refutation is attached to it*)
(* ========================================================================== *)

(** [REFUTED]. Consumed by PCUICNoBlock (hNoBlock). *)
(** REFUTABLE: see section 7 of Conversion/PCUICNoBlock.v, which derives
    False from it at any environment with an inductive type. *)
Definition NoBlockStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
    forall Γ t A,
    Σ ;;; Γ |- t : A -> whblocked (Σ := Σ) Γ t -> False.
