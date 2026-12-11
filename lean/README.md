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

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 25 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.

