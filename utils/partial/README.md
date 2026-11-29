# Partial functions

These files adapt [rocq-partial v0.1](https://github.com/TheoWinterhalter/rocq-partial/tree/v0.1)
by Théo Winterhalter, Meven Lennon-Bertrand, and Kenji Maillard, under the
[MIT license](LICENSE). The Utils build registers them under the upstream
`Partial` logical path.

`hProp` stores the proposition. Opaque uniqueness proofs use proof irrelevance.
`p_bind` uses a dependent record in Prop for the two termination proofs, and
`guard` wraps its result in a Type-valued record. The recursive interpreter uses
structural recursion on the call tree with opaque domain lemmas. Its
well-founded driver stores domain evidence in a subset type.
Graph inversions use dependent matches in opaque proofs.
