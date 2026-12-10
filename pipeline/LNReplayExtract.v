(* Distributed under the terms of the MIT license. *)
From MetaRocq.Pipeline Require Import LNReplayPolicy.
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZInt.
Extract Inlined Constant PeanoNat.Nat.max => "Stdlib.max".
Extract Inlined Constant BinInt.Z.ltb => "( < )".
Extract Inlined Constant BinInt.Z.eqb => "( = )".
Set Extraction Output Directory "extracted_recent".
Extraction "ln_replay_policy.ml" replay retain at_capacity last_lookup matches registration_matches word_cutoff cover chain.
