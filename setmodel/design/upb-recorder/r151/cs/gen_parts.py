import sys
hdr='''(* Distributed under the terms of the MIT license. *)
(** * Long test of the run 151 wrapper gate on [(convSpec0, md) :: rest0]: part %s

    NOT part of the default build ([make long-test-cs]).  %s
    Kernel-checked: [vm_cast_no_check] defers the whole check to [Qed]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import SetTheory NestedMvpInfer NestedMvpTarget NestedMvpOrcTab NestedMvpIContainer.
From MetaRocq.SetModel Require Import ModelNestedBornFold.
Require Import TypingAcceptanceDefs TypingAcceptanceDefs3 ConvSpecDefs.
Local Open Scope bs_scope.

Module Part (Import Z : IZFU) (Import C : ChoiceOp Z) (F : FoldT Z C).
Import F F.FX F.FX.BX F.FX.BX.BF F.FX.BX.BF.KE F.FX.BX.BF.KE.KM F.FX.BX.BF.KE.KM.E F.FX.BX.BF.KE.KM.E.L.
#[local] Existing Instance orc421 | 0.
#[local] Existing Instance config.prop_checker_flags | 0.
Definition hf : mvp_hxf := mvp_hkcusxwnoplcitbdergyaf_on.
#[local] Existing Instance hf | 0.
'''
RE='Retroknowledge.empty'
parts={
'A':('Old step on the 593 declarations of [cs_rest0] above [term].',
 [('la',f'mvp_env_okb_nbf_seg [] cs_U {RE} cs_tpos cs_rest0')]),
'B':('The fold on [t_rest], the declarations below [term] (old step).',
 [('lb',f'mvp_env_okb_nbf_d [] cs_U {RE} t_rest')]),
'T':('The born step (f tables) on [term] over [t_rest].',
 [('lt_s',f'born_scopeb cs_U {RE} t_rest t_kn t_md'),
  ('lt_k',f'mvp_kkbx_born_okb (orc := orc421) (hxf := hf) (cf := config.prop_checker_flags) true true born_ftf born_ft2f born_Lff cs_U {RE} t_rest t_kn t_md'),
  ('lt_c',f'born_arm_certb (orc := orc421) (hxf := hf) (cf := config.prop_checker_flags) true born_ftf born_ft2f born_Lff born_tu cs_U {RE} t_rest t_kn t_md')]),
'C1':('The born gate half (r tables) on convSpec0 over [cs_rest0].',
 [('lc_k',f'mvp_kkbx_born_okb (orc := orc421) (hxf := hf) (cf := config.prop_checker_flags) true true born_ftf born_ft2r born_Lff cs_U {RE} cs_rest0 cs_kn cs_md')]),
'C2':('The born certificate (r tables) on convSpec0 over [cs_rest0] (about 3 h).',
 [('lc_c',f'born_arm_certb (orc := orc421) (hxf := hf) (cf := config.prop_checker_flags) true born_ftf born_ft2r born_Lff born_tur cs_U {RE} cs_rest0 cs_kn cs_md')]),
'C3':('The scope check on convSpec0 and the run 150 universe pairs.',
 [('lc_s',f'born_scopeb cs_U {RE} cs_rest0 cs_kn cs_md')]),
}
for p,(doc,ls) in parts.items():
  s=hdr%(p,doc)
  for n,st in ls:
    s+=f'Lemma {n} : {st} = true.\nProof. vm_cast_no_check (@eq_refl bool true). Qed.\n'
  s+='End Part.\n'
  if p=='T':
    s+='\nLemma lt_e : skipn cs_tpos cs_rest0 = (t_kn, InductiveDecl t_md) :: t_rest.\nProof. vm_compute. reflexivity. Qed.\n'
  if p=='C3':
    s+='\nLemma P150_certb : mvp_tab_certb cs_U.2 P150 = true.\nProof. vm_cast_no_check (@eq_refl bool true). Qed.\n'
  open(f'ConvSpec{p}.v','w').write(s)
