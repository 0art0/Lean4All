(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils monad_utils.
From MetaRocq.PCUIC Require Import PCUICAst.

Import MRMonadNotation.
Local Set Universe Polymorphism.
Local Unset Universe Minimization ToSet.

Section with_monad.
  Context {T} {M : Monad T}.

  (** The monadic maps mirror [map_predicate] and [map_branch] of
      [PCUICAst]: the two spines of a predicate are lists of ANNOTATED
      arguments, so they are mapped by a function on annotations rather than
      on terms, the predicate's own sort is mapped too, and a declaration
      carries a sort. *)
  Section map_predicate.
    Context {term term' : Type}.
    Context (uf : Instance.t -> T Instance.t).
    Context (sortf : sort -> T sort).
    Context (annotf : app_annot_ term -> T (app_annot_ term')).
    Context (preturnf : term -> T term').
    Context (pcontextf : list (BasicAst.context_decl sort term) ->
                         T (list (BasicAst.context_decl sort term'))).

    Definition monad_map_predicate (p : predicate term) :=
      pparams <- monad_map annotf p.(pparams);;
      pindices <- monad_map annotf p.(pindices);;
      psort <- sortf p.(psort);;
      puinst <- uf p.(puinst);;
      preturn <- preturnf p.(preturn);;
      pcontext <- pcontextf p.(pcontext);;
      ret {| pparams := pparams;
            pindices := pindices;
            psort := psort;
            puinst := puinst;
            pcontext := pcontext;
            preturn := preturn |}.
  End map_predicate.

  Section map_predicate_k.
    Context {term : Type}.
    Context (uf : Instance.t -> T Instance.t).
    Context (f : nat -> term -> T term).

    (** The codomain of an application node lives under one binder while its
        domain and its argument do not, which is why [map_annot_k] takes a
        depth; the monadic version spells the three calls out. *)
    Definition monad_map_annot_k k (a : app_annot_ term) :=
      dom <- f k a.(aa_dom);;
      cod <- f (S k) a.(aa_cod);;
      arg <- f k a.(aa_arg);;
      ret {| aa_name := a.(aa_name); aa_sdom := a.(aa_sdom);
             aa_scod := a.(aa_scod); aa_dom := dom; aa_cod := cod;
             aa_arg := arg |}.

    Definition monad_map_predicate_k k (p : predicate term) :=
      pparams <- monad_map (monad_map_annot_k k) p.(pparams);;
      pindices <- monad_map (monad_map_annot_k k) p.(pindices);;
      puinst <- uf p.(puinst);;
      preturn <- f (#|p.(pcontext)| + k) p.(preturn);;
      ret {| pparams := pparams;
            pindices := pindices;
            psort := p.(psort);
            puinst := puinst;
            pcontext := p.(pcontext);
            preturn := preturn |}.

  End map_predicate_k.

  Section map_branch.
    Context {term term' : Type}.
    Context (bbodyf : term -> T term').
    Context (bcontextf : list (BasicAst.context_decl sort term) ->
                         T (list (BasicAst.context_decl sort term'))).

    Definition monad_map_branch (b : branch term) :=
      bbody <- bbodyf b.(bbody);;
      bcontext <- bcontextf b.(bcontext);;
      ret {| bcontext := bcontext;
            bbody := bbody |}.
  End map_branch.

  Definition monad_map_branches {term B} (f : term -> T B)
    (g : list (BasicAst.context_decl sort term) ->
         T (list (BasicAst.context_decl sort B))) l :=
    monad_map (monad_map_branch f g) l.

  Definition monad_map_branch_k {term term'} (f : nat -> term -> T term') g k b
    := @monad_map_branch term term' (f (#|bcontext b| + k)) g b.

  Definition monad_map_branches_k {term term'} f h k brs :=
    (monad_map (@monad_map_branch_k term term' f h k) brs).
End with_monad.
