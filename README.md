# provability-logic

[![CI](https://github.com/moenarch-research/provability-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/provability-logic/actions/workflows/ci.yml)

The provability logic GL (Gödel–Löb), in Lean 4 on top of Mathlib and [modal-logic](https://github.com/moenarch-research/modal-logic): completeness, a decision procedure, and Löb’s theorem for any theory with the derivability conditions and the fixed points that its proof needs.

**[Tour with examples](https://moenarch-research.github.io/provability-logic/)** · [all definitions and theorems](https://moenarch-research.github.io/provability-logic/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`ProvabilityLogic.Frame`](ProvabilityLogic/Frame.lean) | the frames of Löb’s formula are the transitive, conversely well-founded ones; on finite frames these are the transitive irreflexive ones; fixed points of modalized formulas are unique |
| [`ProvabilityLogic.Hilbert`](ProvabilityLogic/Hilbert.lean) | a Hilbert system for GL, its soundness, the derivation of axiom 4, Löb’s rule, substitution, and what GL does not prove |
| [`ProvabilityLogic.Completeness`](ProvabilityLogic/Completeness.lean) | completeness for finite frames and for all GL frames, `Decidable (Proves φ)`, the modal disjunction property, failure of compactness |
| [`ProvabilityLogic.Arithmetic`](ProvabilityLogic/Arithmetic.lean) | theories with a provability operator that satisfies the Hilbert–Bernays–Löb conditions and has the fixed points of `□X → A`: Löb’s theorem and Gödel’s second incompleteness theorem, also inside the theory, and arithmetical soundness of GL |

The box is read as “it is provable that”. The formulas, frames and validity are those of `ModalLogic`. `Proves` is its `KProves`, derivability in K with additional axioms, for the instances of Löb’s scheme. So its derived rules apply, such as `KProves.box_mono`. To decide truth and validity on finite frames, import `ModalLogic.Decide`.

For example:

```lean
theorem proves_iff_valid_finite {φ : Formula Atom} :
    Proves φ ↔ ∀ (n : ℕ) (F : Frame (Fin n)), F.Transitive → Irreflexive F → Valid F φ
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "ProvabilityLogic"
git = "https://github.com/moenarch-research/provability-logic"
rev = "v0.2.0"
```

Then `import ProvabilityLogic`, or a single module. Version 0.2.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

Missing are:

* Solovay’s theorem, that GL proves every formula that is provable in Peano arithmetic under all interpretations. [arithmetic-bridge](https://github.com/moenarch-research/arithmetic-bridge) has it for the GL of this library;
* a proof that Peano arithmetic, or any other concrete theory of arithmetic, satisfies the derivability conditions and has fixed points. `ProvabilityLogic.Arithmetic` takes both as hypotheses, and its models of them are modal. [arithmetic-bridge](https://github.com/moenarch-research/arithmetic-bridge) proves both for theories that contain IΣ₁;
* the existence of fixed points of modalized formulas (de Jongh and Sambin). Only uniqueness is proved;
* the logic GLS and logics with several provability operators.

The decision procedure goes through all truth-value assignments to the atoms and boxes of the formula. It is meant for small formulas.

## Related work

These Lean 4 projects go further on the side of arithmetic, which this library leaves open:

* [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation) proves the derivability conditions for theories of arithmetic, Löb’s theorem and both incompleteness theorems, and Solovay’s theorem for Σ₁-sound theories that contain IΣ₁. It also has the fixed-point theorem of de Jongh and Sambin, interpolation, and a classification of provability logics. [FormalizedFormalLogic/ProvabilityLogic](https://github.com/FormalizedFormalLogic/ProvabilityLogic) contains sequent calculi, and the decidability of GL by way of them.
* [typhdotcom/incomplete](https://github.com/typhdotcom/incomplete) proves Löb’s and Solovay’s theorems for a specification of Lean’s own type theory.
* [mgignoux/lean4-gl-coalgebras](https://github.com/mgignoux/lean4-gl-coalgebras) proves Craig interpolation for GL with non-wellfounded proofs.
* In [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), `PaperLib.Logic.Modal.ProvabilityCompleteness` has soundness and finite completeness of GL, and `PaperLib.Logic.Arithmetic.LobIncompleteness` has the diagonal lemma, incompleteness and Löb’s theorem.

This library is smaller. It keeps the modal side and the abstract argument apart: Löb’s theorem is proved for any theory with the derivability conditions and Löb sentences, without coding of syntax. `decide` settles small formulas of GL in Lean’s kernel.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## References

* M. H. Löb, *Solution of a problem of Leon Henkin*, The Journal of Symbolic Logic 20, 1955
* K. Segerberg, *An Essay in Classical Modal Logic*, 1971
* R. M. Solovay, *Provability interpretations of modal logic*, Israel Journal of Mathematics 25, 1976
* G. Boolos, *The Logic of Provability*, 1993
* C. Bernardi, *The uniqueness of the fixed-point in every diagonalizable algebra*, Studia Logica 35, 1976
* P. Blackburn, M. de Rijke and Y. Venema, *Modal Logic*, 2001

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
