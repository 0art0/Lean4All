(* Distributed under the terms of the MIT license. *)
(** The two-context experiment selects argument certificates independently.
    Its remaining reader requirement is stated explicitly: the inferred type
    must have a retained trace to the head certificate's assigned type. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete PCUICConversionCongruence
 PCUICCertifiedComparisonOrder TemplateConversionRank TemplateConversionApplicationProgress
 TemplateConversionOriginProgress TemplateConversionTypeOrigins.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Readers.
Context {cf : checker_flags} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_principal_reader_trace Γ f T : Prop :=
 forall n A s (cert : C.deep_neutral Σ Γ f n A s),
 exists trace : C.whred Σ Γ T A, csize trace < csize cert.

Lemma template_declared_principal_trace (wfΣ : wf Σ) Γ f T
 (atomic : template_declared_head f)
 (principal : template_declared_head_type (Σ := Σ) Γ f T) :
 template_principal_reader_trace Γ f T.
Proof.
 intros n A s cert.
 destruct (template_declared_head_trace _ cert atomic)
   as [T' [trace [[declared sorted] smaller]]].
 pose proof (same := template_declared_head_type_unique wfΣ Γ f T' T declared principal).
 subst T'. exists trace. exact smaller.
Qed.

(** Conversion to a cached let cannot supply this reader trace when the
    principal type is already a sort. This obstruction is independent of
    which context the comparator uses. *)
Lemma template_principal_sort_cannot_trace_to_let Γ f n na sa value A body B s r
 (cached : C.deep_neutral Σ Γ f n (tLetIn na sa value A body B) s) :
 ~ template_principal_reader_trace Γ f (tSort r).
Proof.
 intro principal. destruct (principal _ _ _ cached) as [trace smaller].
 pose proof (impossible := red_from_sort trace). discriminate impossible.
Qed.

Lemma template_principal_product_requires_exact_cache Γ f n na sa sb A B
 nb sc sd D E s
 (cached : C.deep_neutral Σ Γ f n (tProd nb sc sd D E) s)
 (different : tProd nb sc sd D E <> tProd na sa sb A B) :
 ~ template_principal_reader_trace Γ f (tProd na sa sb A B).
Proof.
 intro principal. destruct (principal _ _ _ cached) as [trace smaller].
 apply different. exact (red_from_value_former Γ (tProd na sa sb A B) _ eq_refl trace).
Qed.

Definition template_retained_application_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_neutral Γ t _ _ _ => fun cert => forall na sa sb A B f a,
     t = tApp na sa sb A B f a -> C.isFixApp f = false ->
     {view : template_application_certificates (Σ := Σ) Γ f a &
       csize view.(app_certificate_head) + csize view.(app_certificate_argument) < csize cert}
 | _ => fun _ => unit
 end cert.

(** This selection also covers a projection, a match or an application as
    the function. It does not restrict the function to a declaration head. *)
Lemma template_retained_nonfix_application j (cert : C.certified_derivation Σ j) :
 template_retained_application_statement j cert.
Proof.
 induction cert; cbn [template_retained_application_statement] in *; try exact tt.
 all: intros na0 sa0 sb0 dom cod f0 arg0 same nonfix; try discriminate same.
 - noconf same.
   pose (view := ({| app_certificate_head := cert2;
     app_certificate_argument := cert7; app_certificate_product := cert6 |} :
     template_application_certificates (Σ := Σ) Γ f a)).
   exists view. change (csize cert2 + csize cert7 <
     Datatypes.S (csize cert1 + csize cert2 + csize cert3 + csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia.
 - exfalso. pose proof (heads := f_equal head same).
   change (head (mkApps (tFix mfix idx) args) =
     head (mkApp (mk_app_annot na0 sa0 sb0 dom cod arg0) f0)) in heads.
   rw head_mkApps head_tapp in heads.
   unfold C.isFixApp in nonfix. rw -heads in nonfix. discriminate nonfix.
 - destruct (IHcert1 na0 sa0 sb0 dom cod f0 arg0 same nonfix) as [view smaller].
   exists view. change (csize view.(app_certificate_head) + csize view.(app_certificate_argument) <
     Datatypes.S (csize cert1 + csize cert2)). lia.
Qed.
End Readers.

Section Descent.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).

Lemma template_split_inferred_argument_lower (parent : view_problem (Σ := Σ))
 na sa sb dom cod f arg T name sd sc domain codomain
 (neutral : parent.(problem_kind) = CompareNeutral)
 (shape : parent.(problem_left) = tApp na sa sb dom cod f arg)
 (nonfix : C.isFixApp f = false)
 (principal : template_principal_reader_trace (Σ := Σ) parent.(problem_context) f T)
 (expose : C.whred Σ parent.(problem_context) T (tProd name sd sc domain codomain))
 (supported : view_problem_supported parent) q
 (component : (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type), q.(problem_sort)) =
   (CompareValue, parent.(problem_context), arg, domain, sd)) :
 view_problem_retained_lt q parent.
Proof.
 destruct parent as [Γ t u U sr kind ht hu hs]. cbn in *. subst kind t.
 split; [exact supported|]. intros certificate represented.
 change (exists n A s (normal : C.deep_neutral Σ Γ (tApp na sa sb dom cod f arg) n A s),
   certificate = pack_comparison_certificate normal) in represented.
 destruct represented as [n [A [s [normal ->]]]].
 destruct (template_retained_nonfix_application _ normal na sa sb dom cod f arg eq_refl nonfix)
   as [view smaller].
 destruct view as [name' sd' sc' domain' codomain' sort' head_form arg_form domain_form product_form
   head_cert argument_cert product_cert].
 cbn [app_certificate_head app_certificate_argument] in smaller.
 destruct (principal _ _ _ head_cert) as [trace trace_size].
 pose proof (same := whnf_reduct_unique wfΣ hNorm hInj trace
   (C.dn_whnf_prod Σ Γ name' sd' sc' domain' codomain') expose
   (C.dn_whnf_prod Σ Γ name sd sc domain codomain)).
 injection same as names domainsorts codomainsorts domains codomains.
 subst name' sd' sc' domain' codomain'.
 destruct q as [qΓ qt qu qA qs qkind qht qhu qhs]. cbn in component. noconf component.
 exists (pack_comparison_certificate argument_cert). split.
 - left. exists sd, arg_form, domain_form, argument_cert. split; reflexivity.
 - change (certified_derivation_size _ argument_cert < certified_derivation_size _ normal).
   eapply Nat.le_lt_trans; [apply Nat.le_add_l|exact smaller].
Qed.

(** Each trace and product exposure belongs to its own context. No new
    normalization certificate is requested after converting the contexts. *)
Lemma template_split_arguments_select (parent : origin_view_problem (Σ := Σ))
 na sa sb dom cod f arg nb sa' sb' dom' cod' g arg'
 TL TR nl sl cl DL CL nr sr cr DR CR q (origin : view_problem_origin q)
 (neutral : parent.(origin_request).(problem_kind) = CompareNeutral)
 (left_shape : parent.(origin_request).(problem_left) = tApp na sa sb dom cod f arg)
 (right_shape : parent.(origin_request).(problem_right) = tApp nb sa' sb' dom' cod' g arg')
 (nonfixL : C.isFixApp f = false) (nonfixR : C.isFixApp g = false)
 (traceL : template_principal_reader_trace (Σ := Σ) parent.(origin_request).(problem_context) f TL)
 (traceR : template_principal_reader_trace (Σ := Σ) parent.(request_origin).(origin_context) g TR)
 (exposeL : C.whred Σ parent.(origin_request).(problem_context) TL (tProd nl sl cl DL CL))
 (exposeR : C.whred Σ parent.(request_origin).(origin_context) TR (tProd nr sr cr DR CR))
 (supported : origin_forest_supported parent)
 (left : (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type), q.(problem_sort)) =
   (CompareValue, parent.(origin_request).(problem_context), arg, DL, sl))
 (right : (origin_problem origin).(problem_kind) = CompareValue /\
   origin.(origin_context) = parent.(request_origin).(origin_context) /\ q.(problem_right) = arg' /\
   origin.(origin_type) = DR /\ origin.(origin_sort) = sr) :
 origin_forest_lt {| origin_request := q; request_origin := origin |} parent.
Proof.
 destruct supported as [[forest [lc [rc [same [representedL representedR]]]]]].
 assert (supportedL : view_problem_supported parent.(origin_request)).
 { exact (sq (existT _ lc representedL)). }
 assert (supportedR : view_problem_supported (origin_problem parent.(request_origin))).
 { exact (sq (existT _ rc representedR)). }
 apply origin_forest_components_lower.
 - exact (sq (existT _ forest (ex_intro _ lc (ex_intro _ rc (conj same (conj representedL representedR)))))).
 - eapply template_split_inferred_argument_lower; eassumption.
 - eapply template_split_inferred_argument_lower with (parent := origin_problem parent.(request_origin)).
   + exact neutral.
   + exact right_shape.
   + exact nonfixR.
   + exact traceR.
   + exact exposeR.
   + exact supportedR.
   + destruct right as [kind [contexts [source [ty sort]]]].
     change (q.(problem_kind) = CompareValue) in kind.
     change ((q.(problem_kind), origin.(origin_context), q.(problem_right),
       origin.(origin_type), origin.(origin_sort)) =
       (CompareValue, parent.(request_origin).(origin_context), arg', DR, sr)).
     rw kind contexts source ty sort. reflexivity.
Qed.
End Descent.
