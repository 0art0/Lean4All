From Stdlib Require Import List. Import ListNotations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMvpElab NestedMvpElabTests.
From Old Require OldElab.
Definition old_rest := OldElab.mvp_elab_env el_rest0.
Definition pd := map (fun p => (fst (fst p)).2) (filter (fun p => negb (eqb (snd (fst p)) (snd (snd p)))) (combine el_rest old_rest)).
Definition pd_len := (List.length el_rest, List.length old_rest, List.length pd).
Time Eval vm_compute in pd_len.
Time Eval vm_compute in pd.
Definition pinb := mvp_pin_envb el_rest old_rest.
Time Eval vm_compute in pinb.
Definition tb := (mvp_pin_blockb (mvp_elab_block (lookup_global el_rest) el_kn typing_block) (OldElab.mvp_elab_block (lookup_global old_rest) el_kn typing_block), eqb (mvp_elab_block (lookup_global el_rest) el_kn typing_block) (OldElab.mvp_elab_block (lookup_global old_rest) el_kn typing_block)).
Time Eval vm_compute in tb.
