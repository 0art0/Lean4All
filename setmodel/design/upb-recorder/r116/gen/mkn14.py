src=open('NestedMvpBornN13.v').read()
i=src.index('From MetaRocq.Utils')
body=src[i:]
body=body.replace('n13','n14').replace('n12','n13')
old='NestedMvpBornN12 NestedMvpArgSOpenZ13.'
assert old in body
body=body.replace(old,'NestedMvpBornN12 NestedMvpArgSOpenZ13 NestedMvpBornN13 NestedMvpArgSOpenZ14.')
doc='''(* Distributed under the terms of the MIT license. *)
(** * Run 116 (D115-2): the born acceptance twin with the n14 argument check

    [mvp_acb_n14]: [mvp_args_capb_n14] (NestedMvpArgSOpenZ14.v: n13 or the
    sopen arm over the oracle [mvp_cv_d8], NestedMvpConvRup.v) on the raw
    key arguments.  Old-implies-new: [mvp_born_okb_gue_n14_of_n13].
    Soundness per entry ([copy_subslet_tgt_gue_n14], [_ok]): the statements
    of [copy_subslet_tgt_gue_n13].  Not wired. *)
'''
open('NestedMvpBornN14.v','w').write(doc+body)
