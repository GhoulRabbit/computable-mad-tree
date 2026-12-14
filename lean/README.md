# Formal verification of a computable MAD trace

[Theorem 1.1](../paper.pdf) is proved from the universal program enumeration in Mathlib. The tree is a predicate on lists of bits with a proof of primitive recursiveness and a proof that it is closed under prefixes. Paths are functions from the natural numbers to the Booleans. The trace uses Mathlib's `Computable` predicate.

| Statement | Declaration | Source |
| --- | --- | --- |
| Infinite computable trace, almost disjoint and maximal for computable test sets | `TreeMAD.McDonaldNies` | [MadTree.lean](MadTree.lean) |
| Maximality for all infinite c.e. test sets and the two reductions for the spectrum | `TreeMAD.strong_tree` | [MadTree.lean](MadTree.lean) |
| Construction of rows from program codes | `pBook`, `apart`, `covers_ce` | [MadRows.lean](MadRows.lean) |
| Computability of each row and its entry times | `computable_row`, `computable_entry` | [MadEntry.lean](MadEntry.lean) |
| Uniform computation of the finite tests and prefix tree | `Effective.tree`, `forest_tree` | [MadClosed.lean](MadClosed.lean), [MadRules.lean](MadRules.lean) |
| Identification of all computable solutions | `forest_classify` | [MadSelector.lean](MadSelector.lean) |
| A single-query extraction from each noncomputable path and coding arbitrary data alongside a binary DNC function | `read_dnc`, `realize` | [MadSpectrum.lean](MadSpectrum.lean) |

The reduction statements are in terms of actual bit functions. The interpretation in the Turing degree structure uses the classical PA characterization. Theorem 1.2 on arbitrary special classes is a separate mathematical generalization in the paper. The Lean construction specializes to binary diagonal avoidance.

## The first assertion of Theorem 1.5

[MadObstruction.lean](MadObstruction.lean) proves **Missed.finite_test_obstruction**. Given a computable prefix-closed tree with at least one path and no cofinite union of finitely many paths, the theorem produces a computable size bound and a single decider for a family of nonempty finite sets. Every member of the ideal misses a whole test and contains only finitely many tests. The paths need not be computable.

| Part of the argument | Source |
| --- | --- |
| Uniform finite level from compactness of the space of tuples, then the remainder argument | [MadBlocks.lean](MadBlocks.lean) |
| Computable search with a computable node predicate | [MadSearch.lean](MadSearch.lean) |
| Equivalence of node tables and prefixes of arbitrary binary sequences, including dead ends | [MadLevelSearch.lean](MadLevelSearch.lean) |
| Decider on unsorted lists with repetitions and a bound at every element | [MadTestFamily.lean](MadTestFamily.lean) |
| Positivity, finite containment and a common decider | [MadObstruction.lean](MadObstruction.lean) |
| Equivalence to finite unions modulo finite sets, the minimum bound and boundary examples | [MadIdealComparison.lean](MadIdealComparison.lean) |

The finite search finds a level N(k) where every tuple of 2k nodes misses a point in [k,N(k)). The implementation takes all nonempty subsets of this interval on which every tuple of k nodes misses at least one point. The interval for stage k starts at k, so membership requires only finitely many stages. Section 2 of the paper gives a separate proof of the successive-block and weight refinement. The formal theorem proved here concerns the first assertion alone.

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 46 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.
