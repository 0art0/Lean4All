src=open('NestedMvpBornN14.v').read()
i=src.index('From MetaRocq.Utils')
body=src[i:]
j=body.index('Section GE.')
imp=body[:j]; rest=body[j:]
old='NestedMvpBornN13 NestedMvpArgSOpenZ14.'
assert old in imp
imp=imp.replace(old,'NestedMvpBornN13 NestedMvpArgSOpenZ14 NestedMvpBornN14 NestedMvpArgSOpenD15.')
body=imp+rest.replace('n14','n15').replace('n13','n14')
doc='''(* Distributed under the terms of the MIT license. *)
(** * Run 116 (D115-3): the born acceptance twin with the n15 argument check

    [mvp_acb_n15]: [mvp_args_capb_n15] (NestedMvpArgSOpenD15.v: n14, or the
    dependent pass with the conversion-aware parameter-type and safety
    tests) on the raw key arguments.  Old-implies-new:
    [mvp_born_okb_gue_n15_of_n14].  Soundness per entry
    ([copy_subslet_tgt_gue_n15], [_ok]): the statements of
    [copy_subslet_tgt_gue_n14].  Not wired. *)
'''
open('NestedMvpBornN15.v','w').write(doc+body)
