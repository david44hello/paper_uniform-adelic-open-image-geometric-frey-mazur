# Lean proofs: elementary steps of the proofs of a uniform adelic open image theorem and a geometric Frey–Mazur theorem

This folder proves in Lean 4 elementary steps of the proofs of the paper's two theorems, stated with Lean's mathematical library: the ratio bound for the class of families, the Cayley and Gaussian identities behind the metric, the counting and width estimates of Lemmas 3.1, 4.1 and 4.2 including a short primitive integral vector, the tensor and sign identities that exclude graphs, elementary steps of Lemma 6.1 and Proposition 6.2, the congruence and Lie algebra identities of Sections 7 and 8, the polynomial bound on the expression for the prime threshold, and the lattice and scalar lemmas behind the integral Tate theorem. Every theorem is proved outright, with its hypotheses stated in full. Theorems A and B themselves are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 50 distinct declarations across 36 mapped rows (13 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
