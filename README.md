# Serre's Open Image and Frey–Mazur Go Uniform for Abelian Families with Enough Rank-One Degenerations

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25319862](https://doi.org/10.5281/zenodo.25319862)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Serre's Open Image and Frey–Mazur Go Uniform for Abelian Families with Enough Rank-One Degenerations*.

## Summary

Over the function field `K` of a smooth projective complex curve of genus `b`, we prove a uniform form of Serre's open image theorem and a uniform integral Tate / geometric Frey–Mazur theorem for absolutely simple principally polarized abelian varieties of dimension at most `g` with everywhere semistable reduction and at least a positive proportion `δ` of toric rank-one bad fibers. For any `r` pairwise geometrically nonisogenous members, the joint adelic monodromy image contains a full principal congruence subgroup of level depending only on `g`, `b`, `δ`, and `r`, with the largest exceptional prime bounded polynomially in `(b + 1) / δ`, and an isomorphism at any sufficiently large level forces a `K`-isogeny.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/uniform_adelic_open_image_geometric_frey_mazur_v1.pdf` | Frozen `v1` manuscript PDF (15 pages) |
| `paper/uniform_adelic_open_image_geometric_frey_mazur.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`OpenImage`, `50` unconditional `PROVED` declarations across `15` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`50` unconditional `PROVED` declarations, `0` conditional `PROVED GIVEN`, `0` custom axioms; Theorems A and B kept in paper):** Selected elementary steps of the proofs in Sections 1–9 are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, including the ratio bound after (1), the Cayley and Gaussian identities behind the metric, the counting and width estimates of Lemmas 3.1, 4.1, and 4.2 (including the short primitive vector), the tensor and sign identities excluding graphs, elementary steps of Lemma 6.1 and Proposition 6.2, the congruence and Lie algebra identities of Sections 7 and 8, the polynomial bound on (20) for `B_g(U)`, and the lattice and scalar lemmas behind the integral Tate theorem. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
