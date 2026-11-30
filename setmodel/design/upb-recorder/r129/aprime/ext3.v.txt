Definition prepfk (kb : bool) := @prep orc_f kb tt.
Definition argdgu (P : PT) (only : list nat) (u : sort -> sort -> bool) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @argdg (orcu u) d' kn tg md2 md' b only.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlChar ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
Extract Inductive bytestring.String.t => "Byte_string.t"
  [ "Byte_string.empty" "Byte_string.cons" ] "Byte_string.case".
Extract Constant bytestring.String.append => "Byte_string.append".
Extract Constant bytestring.String.eqb => "Byte_string.eqb".
Extract Constant bytestring.String.compare =>
  "(fun a b -> match Byte_string.compare a b with 0 -> Eq | n -> if n < 0 then Lt else Gt)".
Extract Constant cflag => "(match Sys.getenv_opt ""TOPC"" with Some ""1"" -> true | _ -> false)".
Extract Constant aflag => "(match Sys.getenv_opt ""APR"" with Some ""1"" -> true | _ -> false)".
Extract Constant zflag => "(match Sys.getenv_opt ""ZETA"" with Some ""1"" -> true | _ -> false)".
Set Extraction Output Directory "/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r129/rec/ext".
Separate Extraction cso33u fx32u srt31u prepfk chku argdgu cvdg fvdg argtu fvtu cffu keysu defmov ntab srt seqb t2u occu occ0 t4u capfxu cffxu keytu kffu keyfu kfsu ldeu alku clku ld8u al8u cfflu capflu kys8u keyshu gul8su lde8u asku lfsu ordu bk8u bc16u bldu kys17u kys17bu keyshxu vdiffu vdetu cffl9u capfl9u ct9u ctx9u kys9u kys9bu keyshgu gul9u ld9u lf9u or9u bk9u bkbu ix9u vs9u al10u capfl10u cffl10u ct10u kys10u kys10bu entsu pj9u ru9u inv10u invsum10u bargu inv11u invsum11u kkcu al11u capfl11u cffl11u ct11u kys11u kys11bu ents11u ct12u ct12xu kys12u kys12bu bf12bu inv14u invsum14u topi tbku ovku old29u itg29u l3b29u smm29u fin29u same30 prepuk aflag apr_md.
