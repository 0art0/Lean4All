(* Distributed under the terms of the MIT license. *)
(** Pointwise operator correspondence transports the nested fixed points.
    No equality of predicate functions or extensionality axiom is needed. *)
From MetaRocq.SetModel Require Import SetLogic NestedFixedPoint.
Set Default Goal Selector "!".

Lemma nested_lfp_correspondence {I : Set}
 (F G : nested_pred I -> nested_pred I)
 (same : forall P i, F P i ↔ G P i) i :
 nested_lfp F i ↔ nested_lfp G i.
Proof.
 split; intros h P closed; apply h; intros j hj; apply closed.
 - exact (fstS (same P j) hj).
 - exact (sndS (same P j) hj).
Qed.

Section NestedCorrespondence.
Context {I J : Set}
 (F F' : nested_pred I -> nested_pred J -> nested_pred I)
 (G G' : nested_pred I -> nested_pred J -> nested_pred J)
 (sameF : forall X Y i, F X Y i ↔ F' X Y i)
 (sameG : forall X Y j, G X Y j ↔ G' X Y j)
 (monoF' : forall X X' Y Y', nested_le X X' -> nested_le Y Y' ->
   nested_le (F' X Y) (F' X' Y')).

Lemma nested_container_correspondence X j :
 nested_container G X j ↔ nested_container G' X j.
Proof. apply nested_lfp_correspondence. exact (sameG X). Qed.

Lemma nested_operator_correspondence X i :
 nested_operator F G X i ↔ nested_operator F' G' X i.
Proof.
 split; intro h.
 - apply (monoF' X X (nested_container G X) (nested_container G' X));
     [intros k hk; exact hk|intros j hj; exact (fstS (nested_container_correspondence X j) hj)|].
   exact (fstS (sameF _ _ _) h).
 - apply (sndS (sameF _ _ _)).
   apply (monoF' X X (nested_container G' X) (nested_container G X));
     [intros k hk; exact hk|intros j hj; exact (sndS (nested_container_correspondence X j) hj)|exact h].
Qed.

Theorem nested_main_correspondence i :
 nested_main F G i ↔ nested_main F' G' i.
Proof. apply nested_lfp_correspondence. exact nested_operator_correspondence. Qed.

(** A set model can use its existing membership predicates unchanged. The
    container equation is transported at those actual main values. *)
Theorem nested_realization_correspondence (Main : nested_pred I) (Container : nested_pred J) :
 (forall i, Main i ↔ nested_main F' G' i) ->
 (forall j, Container j ↔ nested_container G' Main j) ->
 (forall i, Main i ↔ nested_main F G i) ∧
 (forall j, Container j ↔ nested_container G Main j).
Proof.
 intros main container. split.
 - intro i. split; intro h.
   + exact (sndS (nested_main_correspondence i) (fstS (main i) h)).
   + exact (sndS (main i) (fstS (nested_main_correspondence i) h)).
 - intro j. split; intro h.
   + exact (sndS (nested_container_correspondence Main j) (fstS (container j) h)).
   + exact (sndS (container j) (fstS (nested_container_correspondence Main j) h)).
Qed.

Theorem specialized_container_correspondence
 (monoG' : forall X X' Y Y', nested_le X X' -> nested_le Y Y' ->
   nested_le (G' X Y) (G' X' Y')) j :
 specialized_container F G j ↔ specialized_container F' G' j.
Proof.
 split; intro h.
 - apply (nested_container_mono G' monoG' (nested_main F G) (nested_main F' G'));
     [intros i hi; exact (fstS (nested_main_correspondence i) hi)|].
   exact (fstS (nested_container_correspondence _ j) h).
 - apply (sndS (nested_container_correspondence _ j)).
   apply (nested_container_mono G' monoG' (nested_main F' G') (nested_main F G));
     [intros i hi; exact (sndS (nested_main_correspondence i) hi)|exact h].
Qed.
End NestedCorrespondence.
