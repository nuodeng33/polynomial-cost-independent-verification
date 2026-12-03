# Exact-degree thirty: QED compatibility package

Minrui Xu, [ORCID 0009-0004-9123-7093](https://orcid.org/0009-0004-9123-7093).

The target theorem is `MultiplicationBudget.minimal_cost_degree_thirty`: every real polynomial of **exact degree 30** has minimum product cost six, with scalar linear operations free. MF-25 remains open.

`Solution.lean` is the complete proof, copied byte-for-byte from the Git blob at [the already verified Lean 4.24 snapshot](https://github.com/nuodeng33/open-math-lean-studies/blob/b9f52852e255008d6ff96442ccf24b85e81e5467/MatrixFormal/IndependentChecks/Degree30ResultStandalone.lean). [That exact proof passed CI](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/47146228922). No mathematical definition, statement, or proof was changed for this package.

Source SHA-256: `941b2c24587cee43c7d3153265c7439d75bfa319caf0673bcbe7c4aadc3e5dca`.

This isolated project has one default build target and pins the original Lean and mathlib versions. It is intended for QED.bot's Lean 4.24 checker compatibility. The newer Lean 4.35 package has separately passed the full Palomar verification. This compatibility branch is not a Palomar submission snapshot.

Reproduce from this directory:

```sh
lake exe cache get Mathlib.Algebra.Polynomial.Eval.Degree Mathlib.Analysis.Normed.Group.Constructions Mathlib.LinearAlgebra.FiniteDimensional.Basic Mathlib.LinearAlgebra.Matrix.ToLin Mathlib.RingTheory.Polynomial.Basic Mathlib.Tactic Mathlib.Topology.MetricSpace.Contracting
lake build Solution
```

The source prints the target's axioms. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted; no `sorry` or added axioms are used by the solution. QED.bot acceptance is pending and is not inferred from the earlier CI result.

Mathematical source: Minrui Xu, [Real Polynomial Evaluation with Six Products: Exact Costs and Euclidean Closure](https://doi.org/10.5281/zenodo.24690891). Contribution of this package: **FORMALIZATION** and verification packaging. AI-assisted preparation uses Codex; human understanding was reported as partial. No mathematical priority claim is added. License: Apache-2.0.
