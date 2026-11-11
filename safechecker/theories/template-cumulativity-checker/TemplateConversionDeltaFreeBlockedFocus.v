(* Distributed under the terms of the MIT license. *)
(** Every precise opaque obstruction contains a demanded transparent constant. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Environment.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionDeltaHeights TemplateConversionDeltaFocus TemplateConversionDeltaFocusStrict
 TemplateConversionDeltaFreeTotality.
From Stdlib Require Import Lia.
Module TemplateDeltaFreeBlockedFocus.
Import ListNotations TemplateDeltaFocus TemplateDeltaStrictFocus TemplateDeltaFreeTotality.
Section Blockers.
Context (declarations : Env.global_declarations) (universes : template_universe_comparison).

Lemma selected_focus fn arguments matched argument constant inside :
 nth_error arguments matched = Some argument ->
 TemplateDeltaFocus.focus declarations argument = Some (constant,inside) ->
 forall prefix, select_focus declarations fn matched prefix arguments =
 Some (constant,dc_argument fn (prefix++firstn matched arguments) inside (skipn (S matched) arguments)).
Proof.
 intros selected focused. revert matched selected.
 induction arguments as [|first arguments IH];intros matched selected prefix;
 destruct matched;cbn [nth_error select_focus] in *;try discriminate.
 - injection selected as <-. rewrite focused. cbn. now rewrite app_nil_r.
 - rewrite (IH _ selected (prefix++[first])). cbn.
   now rewrite <- app_assoc.
Qed.

Lemma selected_prefix_length {X} (arguments : list X) matched argument :
 nth_error arguments matched = Some argument -> length (firstn matched arguments)=matched.
Proof.
 intro selected. rewrite length_firstn, Nat.min_l;[reflexivity|].
 apply Nat.lt_le_incl. apply nth_error_Some. rewrite selected. discriminate.
Qed.

Lemma selected_focus_ready fn arguments matched argument constant inside :
 selected_index declarations fn=Some matched ->
 nth_error arguments matched=Some argument ->
 TemplateDeltaFocus.focus declarations argument=Some (constant,inside) ->
 argument_demanded declarations universes fn (firstn matched arguments)=true ->
 demanded declarations universes inside=true ->
 TemplateDeltaFocus.focus declarations (tApp fn arguments)=
  Some (constant,dc_argument fn (firstn matched arguments) inside (skipn (S matched) arguments)) /\
 demanded declarations universes
  (dc_argument fn (firstn matched arguments) inside (skipn (S matched) arguments))=true.
Proof.
 intros index selected focused wanted ready. split.
 - cbn [mkApps]. rewrite focus_application,index,(selected_focus fn arguments matched argument constant inside selected focused []). reflexivity.
 - cbn [demanded]. now rewrite wanted,ready.
Qed.

Definition exposed subject := exists name instance cb body inside,
 TemplateDeltaFocus.focus declarations subject=Some (tConst name instance,inside) /\
 demanded declarations universes inside=true /\
 template_lookup declarations name=Some (Env.ConstantDecl cb) /\ cb.(Env.cst_body)=Some body.

Lemma blocker_exposed subject : blocked declarations universes subject -> exposed subject.
Proof.
 intro stopped. induction stopped as
 [name instance cb body arguments found transparent
 |definitions index arguments matched body argument unfolded selected relevant stopped ih
 |projection subject arguments stopped ih
 |info predicate subject branches arguments md id found relevant stopped ih
 |name instance cb kind arguments matched argument found opaque tagged registered kind_selected selected relevant stopped ih].
 - destruct arguments as [|first arguments].
   + exists name,instance,cb,body,dc_hole. repeat split;try assumption;reflexivity.
   + exists name,instance,cb,body,(dc_application dc_hole (first::arguments)).
     repeat split;try assumption.
     cbn [mkApps]. rewrite focus_application. cbn [selected_index]. rewrite found,transparent. reflexivity.
 - destruct ih as [name [instance [cb [constant_body [inside [focused [wanted [found transparent]]]]]]]].
   unfold template_unfold in unfolded.
   destruct (nth_error definitions index) as [definition|] eqn:definition_found;cbn in unfolded;[|discriminate].
   injection unfolded as rarg_equal body_equal. subst matched.
   assert (index_ready : selected_index declarations (tFix definitions index)=Some definition.(rarg)).
   { cbn [selected_index]. now rewrite definition_found. }
   assert (argument_ready : argument_demanded declarations universes (tFix definitions index)
       (firstn definition.(rarg) arguments)=true).
   { cbn [argument_demanded]. rewrite definition_found,relevant.
     rewrite (selected_prefix_length arguments _ argument selected),Nat.eqb_refl. reflexivity. }
   destruct (selected_focus_ready _ _ _ _ _ _ index_ready selected focused argument_ready wanted) as [selected_focus demanded].
   destruct arguments as [|first arguments];[destruct definition.(rarg);discriminate selected|].
   exists name,instance,cb,constant_body,
     (dc_argument (tFix definitions index) (firstn definition.(rarg) (first::arguments)) inside
       (skipn (S definition.(rarg)) (first::arguments))).
   repeat split;assumption.
 - destruct ih as [name [instance [cb [body [inside [focused [wanted [found transparent]]]]]]]].
   destruct arguments as [|first arguments].
   + exists name,instance,cb,body,(dc_projection projection inside).
     repeat split;try assumption. cbn [mkApps TemplateDeltaFocus.focus];now rewrite focused.
   + exists name,instance,cb,body,(dc_application (dc_projection projection inside) (first::arguments)).
     repeat split;try assumption.
     cbn [mkApps]. rewrite focus_application. cbn [selected_index TemplateDeltaFocus.focus]. now rewrite focused.
 - destruct ih as [name [instance [cb [body [inside [focused [wanted [constant_found transparent]]]]]]]].
   destruct arguments as [|first arguments].
   + exists name,instance,cb,body,(dc_case info predicate inside branches).
     repeat split;try assumption.
     * cbn [mkApps TemplateDeltaFocus.focus]. now rewrite focused.
     * cbn [demanded]. now rewrite found,relevant,wanted.
   + exists name,instance,cb,body,(dc_application (dc_case info predicate inside branches) (first::arguments)).
     repeat split;try assumption.
     * cbn [mkApps]. rewrite focus_application. cbn [selected_index TemplateDeltaFocus.focus]. now rewrite focused.
     * cbn [demanded]. now rewrite found,relevant,wanted.
 - destruct ih as [constant_name [constant_instance [constant_cb [body [inside [focused [wanted [constant_found transparent]]]]]]]].
   assert (argument_ready : argument_demanded declarations universes (tConst name instance)
       (firstn matched arguments)=true).
   { cbn [argument_demanded]. rewrite registered,found,opaque,tagged.
     destruct kind;cbn in kind_selected;try contradiction;subst matched;rewrite relevant;
       rewrite (selected_prefix_length arguments _ argument selected),Nat.eqb_refl;reflexivity. }
   assert (index_ready : selected_index declarations (tConst name instance)=Some matched).
   { cbn [selected_index]. rewrite found,opaque,tagged.
     destruct kind;cbn in kind_selected;try contradiction;now subst matched. }
   destruct (selected_focus_ready _ _ _ _ _ _ index_ready selected focused argument_ready wanted) as [selected_focus demanded].
   destruct arguments as [|first arguments];[destruct matched;discriminate selected|].
   exists constant_name,constant_instance,constant_cb,body,
     (dc_argument (tConst name instance) (firstn matched (first::arguments)) inside
       (skipn (S matched) (first::arguments))). repeat split;assumption.
Qed.

Theorem blocker_unfold subject : blocked declarations universes subject ->
 exists unfolded, TemplateDeltaStrictFocus.unfold declarations universes subject=Some unfolded.
Proof.
 intro stopped. destruct (blocker_exposed subject stopped)
  as [name [instance [cb [body [inside [focused [wanted [found transparent]]]]]]]].
 exists (plug inside (subst_instance instance body)).
 unfold TemplateDeltaStrictFocus.unfold,TemplateDeltaStrictFocus.focus.
 rewrite focused,wanted. cbn [TemplateDeltaHeights.unfold_head]. now rewrite found,transparent.
Qed.
End Blockers.
End TemplateDeltaFreeBlockedFocus.
