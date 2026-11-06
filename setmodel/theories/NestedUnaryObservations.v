(* Distributed under the terms of the MIT license. *)
(** Compute a structural observation descriptor from source metadata. This
    recognizes unary informative containers, not an acceptance restriction.
    Candidate independence and bounds are separate from this structural view. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
Record unary_observation_view (body : one_inductive_body) := {
 uov_constructor : constructor_body;
 uov_name : aname;
 uov_sort : sort;
 uov_type : term;
 uov_constructors : body.(ind_ctors) = [uov_constructor];
 uov_arguments : uov_constructor.(cstr_args) = [vass uov_name uov_sort uov_type];
 uov_indices : uov_constructor.(cstr_indices) = [];
 uov_informative : Sort.is_propositional body.(ind_sort) = false
}.
Definition unary_observation_extract body : option (unary_observation_view body).
Proof.
 destruct body.(ind_ctors) as [|cd cds] eqn:constructors; [exact None|].
 destruct cds; [|exact None].
 destruct cd.(cstr_args) as [|d ds] eqn:arguments; [exact None|].
 destruct ds; [|exact None].
 destruct d as [na [b|] A s]; [exact None|].
 destruct cd.(cstr_indices) as [|i indices] eqn:indexed; [|exact None].
 destruct (Sort.is_propositional body.(ind_sort)) eqn:informative; [exact None|].
 exact (Some {| uov_constructor := cd; uov_name := na; uov_sort := s;
   uov_type := A; uov_constructors := constructors; uov_arguments := arguments;
   uov_indices := indexed; uov_informative := informative |}).
Defined.

(** A record-like source may carry an observed type followed by arbitrary
    payload fields. This view computes its first type observation and retains
    enough metadata to derive the observation's bound from membership. *)
Record first_sort_observation_view (body : one_inductive_body) := {
 fsov_constructor : constructor_body;
 fsov_name : aname;
 fsov_cache : sort;
 fsov_sort : sort;
 fsov_tail : context;
 fsov_constructors : body.(ind_ctors) = [fsov_constructor];
 fsov_arguments : List.rev fsov_constructor.(cstr_args) =
   vass fsov_name fsov_cache (tSort fsov_sort) :: fsov_tail;
 fsov_nonempty : 0 < context_assumptions fsov_constructor.(cstr_args);
 fsov_informative : Sort.is_propositional body.(ind_sort) = false
}.
Definition first_sort_observation_extract body : option (first_sort_observation_view body).
Proof.
 destruct body.(ind_ctors) as [|cd cds] eqn:constructors; [exact None|].
 destruct cds; [|exact None].
 destruct (List.rev cd.(cstr_args)) as [|d ds] eqn:arguments; [exact None|].
 destruct d as [na [b|] A cache]; [exact None|].
 refine (match A as ty return A = ty -> option (first_sort_observation_view body) with
 | tSort s => fun typed => _
 | _ => fun _ => None
 end eq_refl).
 subst A.
 destruct (Nat.ltb 0 (context_assumptions cd.(cstr_args))) eqn:nonempty; [|exact None].
 destruct (Sort.is_propositional body.(ind_sort)) eqn:informative; [exact None|].
 apply Nat.ltb_lt in nonempty.
 exact (Some {| fsov_constructor := cd; fsov_name := na; fsov_cache := cache;
   fsov_sort := s; fsov_tail := ds; fsov_constructors := constructors;
   fsov_arguments := arguments; fsov_nonempty := nonempty;
   fsov_informative := informative |}).
Defined.
