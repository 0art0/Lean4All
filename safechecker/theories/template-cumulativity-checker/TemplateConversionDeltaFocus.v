(* Distributed under the terms of the MIT license. *)
(** Constant focus below blocked eliminations. The context reconstructs the
    original term, so scheduling unfolds exactly the selected occurrence. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionDeltaHeights TemplateConversionLazyDelta.
From Partial Require Import Partial.
From Stdlib Require Import Wf_nat.
From MetaRocq.Common Require Import Kernames.
Module TemplateDeltaFocus.
Import ListNotations.
Inductive delta_context :=
| dc_hole
| dc_application (inside : delta_context) (arguments : list term)
| dc_argument (function : term) (prefix : list term) (inside : delta_context) (suffix : list term)
| dc_projection (projection : projection) (inside : delta_context)
| dc_case (info : case_info) (predicate : predicate term) (inside : delta_context) (branches : list (branch term)).
Fixpoint fill (inside : delta_context) (subject : term) : term :=
 match inside with
 | dc_hole => subject
 | dc_application inside args => tApp (fill inside subject) args
 | dc_argument fn pre inside post => tApp fn (pre ++ fill inside subject :: post)
 | dc_projection p inside => tProj p (fill inside subject)
 | dc_case ci p inside brs => tCase ci p (fill inside subject) brs
 end.
(** Unfolding may introduce an application spine; rebuilding uses [mkApps]
    to retain the canonical flattened representation produced by translation. *)
Fixpoint plug (inside : delta_context) (subject : term) : term :=
 match inside with
 | dc_hole => subject
 | dc_application inside args => mkApps (plug inside subject) args
 | dc_argument fn pre inside post => mkApps fn (pre ++ plug inside subject :: post)
 | dc_projection p inside => tProj p (plug inside subject)
 | dc_case ci p inside brs => tCase ci p (plug inside subject) brs
 end.


(** Match the computational argument selected by a fixpoint or a quotient
    eliminator. Global bodies remain opaque at this stage. *)
Definition selected_index declarations f :=
 match f with
 | tFix ds idx => option_map rarg (nth_error ds idx)
 | tConst kn _ => match template_lookup declarations kn with
   | Some (Env.ConstantDecl cb) => match cb.(Env.cst_body) with
     | Some _ => None
     | None => match cb.(Env.cst_quot) with
       | Some MetaRocq.Common.Environment.QuotLift => Some 5
       | Some MetaRocq.Common.Environment.QuotInd => Some 4
       | _ => None end
     end
   | _ => None end
 | _ => None end.
Lemma selected_index_nonapp declarations f n :
 selected_index declarations f = Some n -> isApp f = false.
Proof. destruct f; cbn [selected_index]; intro selected; try discriminate; reflexivity. Qed.

Section Focus.
Context (declarations : Env.global_declarations).
Fixpoint focus (t : term) : option (term * delta_context) :=
 match t with
 | tConst _ _ => Some (t, dc_hole)
 | tApp f args =>
   match selected_index declarations f with
   | Some n =>
       (fix select (n : nat) (pre : list term) (rest : list term) {struct rest} : option (term * delta_context) :=
         match n,rest with
         | 0,a::post => option_map (fun '(constant,inside) =>
               (constant,dc_argument f pre inside post)) (focus a)
         | S n,a::post => select n (pre ++ [a]) post
         | _,_ => None
         end) n [] args
   | None => option_map (fun '(constant,inside) => (constant,dc_application inside args)) (focus f)
   end
 | tProj p c => option_map (fun '(constant,inside) => (constant,dc_projection p inside)) (focus c)
 | tCase ci p c brs => option_map (fun '(constant,inside) => (constant,dc_case ci p inside brs)) (focus c)
 | _ => None
 end.

(** A named view of the structurally nested argument selection, used to
    reason about flattening a source application's final argument. *)
Definition select_focus (fn : term) :=
 fix select (n : nat) (pre rest : list term) {struct rest} : option (term * delta_context) :=
 match n,rest with
 | 0,a::post => option_map (fun '(constant,inside) =>
     (constant,dc_argument fn pre inside post)) (focus a)
 | S n,a::post => select n (pre ++ [a]) post
 | _,_ => None
 end.
Lemma select_focus_append fn rest a : forall n pre constant inside,
 select_focus fn n pre (rest ++ [a]) = Some (constant,inside) ->
 ({original : delta_context &
   (select_focus fn n pre rest = Some (constant,original)) *
   (forall raw, plug inside raw = mkApps (plug original raw) [a])}) +
 ({argument : delta_context &
   (focus a = Some (constant,argument)) *
   (forall raw, plug inside raw =
     mkApps (mkApps fn (pre ++ rest)) [plug argument raw])}).
Proof.
 induction rest as [|first rest IH]; intros n pre constant inside computed;
   destruct n; cbn [select_focus app] in computed.
 - destruct (focus a) as [[head context]|] eqn:found; cbn in computed; [|discriminate].
   injection computed as <- <-. right. exists context. split; [first [exact found|reflexivity]|].
   intro raw. cbn [plug]. rewrite AstUtils.mkApps_app, app_nil_r. reflexivity.
 - destruct n; discriminate.
 - destruct (focus first) as [[head context]|] eqn:found; cbn in computed; [|discriminate].
   injection computed as <- <-. left.
   exists (dc_argument fn pre context rest). split.
   + cbn [select_focus]. now rewrite found.
   + intro raw. cbn [plug]. rewrite AstUtils.mkApps_app.
     now rewrite <- app_assoc.
 - destruct (IH _ _ _ _ computed) as [[original [old compatible]]|[argument [found compatible]]].
   + left. exists original. exact (old,compatible).
   + right. exists argument. split; [first [exact found|reflexivity]|]. intro raw.
     rewrite compatible. now rewrite <- app_assoc.
Qed.


Lemma focus_application f args :
 focus (tApp f args) =
 match selected_index declarations f with
 | Some n => select_focus f n [] args
 | None => option_map (fun '(constant,inside) =>
     (constant,dc_application inside args)) (focus f)
 end.
Proof. reflexivity. Qed.
Lemma focus_single_inv f a constant inside :
 focus (tApp f [a]) = Some (constant,inside) ->
 ({original : delta_context &
   (focus f = Some (constant,original)) *
   (forall raw, plug inside raw = mkApps (plug original raw) [a])}) +
 ({argument : delta_context &
   (focus a = Some (constant,argument)) *
   (forall raw, plug inside raw = mkApps f [plug argument raw])}).
Proof.
 rewrite focus_application. destruct (selected_index declarations f) as [n|].
 - destruct n as [|n]; [|destruct n; discriminate]. cbn [select_focus].
   destruct (focus a) as [[head context]|] eqn:found; cbn; [|discriminate].
   intro computed. injection computed as <- <-. right. exists context.
   split; [reflexivity|reflexivity].
 - destruct (focus f) as [[head context]|] eqn:found; cbn; [|discriminate].
   intro computed. injection computed as <- <-. left. exists context.
   split; reflexivity.
Qed.
Lemma focus_application_inv f a constant inside :
 focus (mkApps f [a]) = Some (constant,inside) ->
 ({original : delta_context &
   (focus f = Some (constant,original)) *
   (forall raw, plug inside raw = mkApps (plug original raw) [a])}) +
 ({argument : delta_context &
   (focus a = Some (constant,argument)) *
   (forall raw, plug inside raw = mkApps f [plug argument raw])}).
Proof.
 intro computed. destruct f; cbn [mkApps] in computed;
   try exact (focus_single_inv _ _ _ _ computed).
 rewrite focus_application in computed.
 destruct (selected_index declarations f) as [n|] eqn:selected.
 - destruct (select_focus_append _ _ _ _ _ _ _ computed)
     as [[original [old compatible]]|[argument [found compatible]]].
   + left. exists original. split; [|exact compatible].
     rewrite focus_application, selected. exact old.
   + right. exists argument. split; [exact found|]. intro raw.
     rewrite compatible. cbn. pose proof (selected_index_nonapp _ _ _ selected) as nonapp.
     destruct f; try discriminate nonapp; destruct args; reflexivity.
 - destruct (focus f) as [[head context]|] eqn:found; cbn in computed; [|discriminate].
   injection computed as <- <-. left. exists (dc_application context args).
   split; [rewrite focus_application, selected, found; reflexivity|].
   intro raw. cbn [plug]. now rewrite AstUtils.mkApps_app.
Qed.

Lemma focus_reconstructs t : forall constant inside,
 focus t = Some (constant,inside) -> fill inside constant = t.
Proof.
 revert t. fix IH 1.
 intro t. destruct t; intros constant inside computed;
   try discriminate computed.

 - rewrite focus_application in computed.
   destruct (selected_index declarations t) as [index|].
   + assert (selected : forall rest n pre constant inside,
       select_focus t n pre rest = Some (constant,inside) ->
       fill inside constant = tApp t (pre ++ rest)).
     { intro rest. induction rest as [|a post before];
         intros n pre head context found; destruct n; try discriminate.
       - cbn [select_focus] in found.
         destruct (focus a) as [[leaf path]|] eqn:exposed; [|discriminate].
         injection found as <- <-. cbn [fill].
         now rewrite (IH _ _ _ exposed).
       - cbn [select_focus] in found. specialize (before _ _ _ _ found).
         rewrite <- app_assoc in before. exact before. }
     exact (selected args index [] _ _ computed).
   + destruct (focus t) as [[head context]|] eqn:found; cbn in computed; [|discriminate].
     injection computed as <- <-. cbn [fill]. now rewrite (IH _ _ _ found).

 - cbn [focus] in computed. injection computed as <- <-. reflexivity.
 - cbn [focus] in computed.
   destruct (focus t) as [[head context]|] eqn:found; cbn in computed; [|discriminate].
   injection computed as <- <-. cbn [fill]. now rewrite (IH _ _ _ found).
 - cbn [focus] in computed.
   destruct (focus t) as [[head context]|] eqn:found; cbn in computed; [|discriminate].
   injection computed as <- <-. cbn [fill]. now rewrite (IH _ _ _ found).
Qed.

Definition is_constant t := match t with tConst _ _ => true | _ => false end.
Lemma focus_is_constant t : forall constant inside,
 focus t = Some (constant,inside) -> is_constant constant = true.
Proof.
 revert t. fix IH 1.
 intro t. destruct t; intros constant inside computed;
   try discriminate computed.

 - rewrite focus_application in computed.
   destruct (selected_index declarations t) as [index|].
   + assert (selected : forall rest n pre constant inside,
       select_focus t n pre rest = Some (constant,inside) -> is_constant constant = true).
     { intro rest. induction rest as [|a post before];
         intros n pre head context found; destruct n; try discriminate.
       - cbn [select_focus] in found.
         destruct (focus a) as [[leaf path]|] eqn:exposed; [|discriminate].
         injection found as <- <-. exact (IH _ _ _ exposed).
       - exact (before _ _ _ _ found). }
     exact (selected args index [] _ _ computed).
   + destruct (focus t) as [[head context]|] eqn:found; cbn in computed; [|discriminate].
     injection computed as <- <-. exact (IH _ _ _ found).

 - cbn [focus] in computed. injection computed as <- <-. reflexivity.
 - cbn [focus] in computed.
   destruct (focus t) as [[head context]|] eqn:found; cbn in computed; [|discriminate].
   injection computed as <- <-. exact (IH _ _ _ found).
 - cbn [focus] in computed.
   destruct (focus t) as [[head context]|] eqn:found; cbn in computed; [|discriminate].
   injection computed as <- <-. exact (IH _ _ _ found).
Qed.

End Focus.
Definition focused_constant declarations t :=
 match focus declarations t with
 | Some (tConst kn _,_) => Some kn
 | _ => None
 end.
Definition unfold_focus declarations t :=
 match focus declarations t with
 | Some (constant,inside) =>
   option_map (plug inside) (TemplateDeltaHeights.unfold_head declarations constant)
 | None => None
 end.
Definition height declarations t :=
 match focused_constant declarations t with
 | Some kn => match template_lookup declarations kn with
   | Some (Env.ConstantDecl cb) => cb.(Env.cst_height)
   | _ => 0 end
 | None => 0 end.
Definition next declarations :=
 TemplateDeltaHeights.next_with (focused_constant declarations) (height declarations)
   (unfold_focus declarations).
Lemma next_preserves {P Q : term -> Type} declarations t u :
 P t -> Q u ->
 (forall body, unfold_focus declarations t = Some body ->
   P (TemplateDeltaHeights.prepare_head body)) ->
 (forall body, unfold_focus declarations u = Some body ->
   Q (TemplateDeltaHeights.prepare_head body)) ->
 forall q, next declarations (t,u) = Some q -> P q.1 × Q q.2.
Proof. apply TemplateDeltaHeights.next_with_preserves. Qed.

Definition rank declarations (p : term * term) := height declarations p.1 + height declarations p.2.
Definition order declarations (x y : term * term) := rank declarations x < rank declarations y.
Definition order_wf declarations : well_founded (order declarations) :=
  well_founded_ltof _ (rank declarations).
Definition schedule_body declarations (p : term * term)
    (rec : forall q, order declarations q p -> option (term * term)) : option (term * term) :=
  match next declarations p with
  | None => None
  | Some q =>
    match lt_dec (rank declarations q) (rank declarations p) with
    | left decrease => match rec q decrease with None => Some q | Some last => Some last end
    | right _ => Some q
    end
  end.
Definition schedule_delta declarations :=
  Fix (Acc_intro_generator 1000 (order_wf declarations)) (fun _ => option (term * term))
      (schedule_body declarations).
Lemma schedule_body_ext declarations p f g :
  (forall q h, f q h = g q h) -> schedule_body declarations p f = schedule_body declarations p g.
Proof.
  intro same. unfold schedule_body. destruct (next declarations p) as [q|]; [|reflexivity].
  destruct (lt_dec _ _) as [decrease|]; [now rewrite (same q decrease)|reflexivity].
Qed.
Lemma schedule_eq declarations p :
  schedule_delta declarations p = schedule_body declarations p (fun q _ => schedule_delta declarations q).
Proof.
  exact (@Init.Wf.Fix_eq (term * term) (order declarations)
    (Acc_intro_generator 1000 (order_wf declarations))
    (fun _ => option (term * term)) (schedule_body declarations)
    (schedule_body_ext declarations) p).
Qed.
Definition schedule declarations (p : term * term) : option (term * term) :=
 let prepared := (TemplateDeltaHeights.prepare_head p.1, TemplateDeltaHeights.prepare_head p.2) in
 match schedule_delta declarations prepared with
 | Some q => Some q
 | None => if TemplateDeltaHeights.head_needs_preparation p.1 || TemplateDeltaHeights.head_needs_preparation p.2 then Some prepared else None
 end.
Inductive steps declarations : term * term -> term * term -> Type :=
| steps_refl p : steps declarations p p
| steps_one p q : next declarations p = Some q -> steps declarations p q
| steps_cons p r q : next declarations p = Some r -> steps declarations r q -> steps declarations p q.
Lemma schedule_delta_steps declarations p q : schedule_delta declarations p = Some q -> steps declarations p q.
Proof.
  revert q. induction p as [p IH] using (well_founded_induction_type (order_wf declarations)).
  intros q computed. rewrite schedule_eq in computed. unfold schedule_body in computed.
  destruct (next declarations p) as [r|] eqn:step; [|discriminate].
  destruct (lt_dec _ _) as [decrease|].
  - destruct (schedule_delta declarations r) as [last|] eqn:rest.
    + injection computed as <-. eapply steps_cons; [exact step|now apply (IH r decrease)].
    + injection computed as <-. now apply steps_one.
  - injection computed as <-. now apply steps_one.
Qed.
Lemma schedule_steps declarations p q : schedule declarations p = Some q ->
 steps declarations (TemplateDeltaHeights.prepare_head p.1, TemplateDeltaHeights.prepare_head p.2) q.
Proof.
 unfold schedule. destruct (schedule_delta declarations _) as [last|] eqn:computed.
 - intro same. injection same as <-. now apply schedule_delta_steps.
 - destruct (TemplateDeltaHeights.head_needs_preparation p.1 || TemplateDeltaHeights.head_needs_preparation p.2); [|discriminate].
   intro same. injection same as <-. apply steps_refl.
Qed.
(** Successful probes avoid unfolding the other side; failed/unknown probes
    resume the original comparator on the original operands. *)
Definition compare (reference : Env.context -> term -> term -> partial (option bool))
    declarations Γ t u : partial (option bool) :=
  match schedule declarations (t,u) with
  | None => reference Γ t u
  | Some q => TemplateLazyDelta.positive_or_else (reference Γ q.1 q.2) (fun _ => reference Γ t u)
  end.
End TemplateDeltaFocus.
