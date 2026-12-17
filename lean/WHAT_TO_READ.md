# What to read

This folder proves in Lean 4 elementary steps of the proofs of Theorems A and B that can be stated with Lean's mathematical library (Mathlib). Theorems A and B themselves are not formalized: they concern abelian varieties over function fields of complex curves, their Néron models and monodromy, period maps to Siegel space, Siegel theta functions of several variables and the Galois action on torsion points, and this folder does not construct these objects. Every Lean theorem here is proved outright, with its hypotheses stated in full. No result of another paper is assumed, and the Lean files contain no axioms of their own.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized step, or what is outside the formalization. The definitions are in [OpenImage/Defs.lean](OpenImage/Defs.lean) and the statements in [OpenImage/Paper/Statements.lean](OpenImage/Paper/Statements.lean). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## Proved

Each summary below inherits every hypothesis of its Lean theorem; the statements in [OpenImage/Paper/Statements.lean](OpenImage/Paper/Statements.lean) are the exact claims. The constants of (7), (13) and (20) are defined in [OpenImage/Defs.lean](OpenImage/Defs.lean): P_d(q) = (d! q^d)^{(d+1)^2}, R = 2P_g(4) + 1, 𝒞 = 32g²R², D = ⌈8𝒞U⌉, q = 4⌈256gUD²⌉ and B_g(U) = max{3, gD, D^g, P_{2g}(q)}.

§1, statements:

- `sec1_ratio_bound`: if t ≤ s and t ≥ δs > 0, then 0 < δ ≤ 1, t > 0, (2b − 2 + s)/t ≤ (2b + 1)/δ, and (2b + 1)/δ ≥ 1.

§2.2, the available degree:

- `sec2_2_cayley`: for a symmetric complex matrix Z with I − Z invertible, the entrywise imaginary part of τ = i(I − Z)⁻¹(I + Z) is Y = (I − Z*)⁻¹(I − Z*Z)(I − Z)⁻¹.
- `sec2_2_det_cayley`: under the same hypotheses, det Y · |det(I − Z)|² = det(I − Z*Z).

§3, evaluation on a finite subgroup:

- `sec3_1_degree_count` (Lemma 3.1): with D_Θ = d! q^d, D_Θ^{d+1} · (D_Θ^{d+1})^d = P_d(q), and D_Θ^d ≤ D_Θ^{d+1}.
- `sec3_2_gaussian`: for a positive definite real symmetric matrix Y and q > 0, the integral over ℝ^d of exp(−2πq xᵗYx) is det(2qY)^{−1/2}.
- `sec3_3_half_rows`: for a primitive integral linear form λ on ℤ^d and a positive multiple q of four, at least half of the q^d residues a ∈ (ℤ/q)^d have λ(a)/q at distance at least 1/4 from ℤ.
- `sec3_3_entry_order`: if M[u] ≥ λ(u)²/2 and λ(u) differs by an integer from a number at distance at least 1/4 from ℤ, then (qe/2)M[u] ≥ qe/64 for q, e ≥ 0.
- `sec3_3_weighted_count` ((12)): if the orders ν_w are nonnegative with sum at most (L/2)·deg(f)·h, L > 0, and ν_w ≥ Lqe_w/128 on a subset 𝒯, then q·Σ_{w∈𝒯} e_w ≤ 64·deg(f)·h.
- `sec3_3_rank_one_forms`: for positive integers m, n and real x, y: x²/2 ≤ mx², and (x ∓ y)²/2 ≤ mx² + ny².

§4, widths and invariant subgroups:

- `sec4_1_cauchy_schwarz` (Lemma 4.1): for a positive definite real matrix Q, λ(u)² ≤ (λQ⁻¹λᵗ)·Q[u].
- `sec4_1_quadratic_lower`: if λQ⁻¹λᵗ ≤ 4a/d with d > 0 and a ≥ 1, then Q[u] ≥ dλ(u)²/(4a).
- `sec4_1_short_vector`: for a positive definite real a × a matrix Q with det Q = d^a, d > 0, a ≥ 1, there is a primitive integral row λ (its entries have greatest common divisor 1) with λQ⁻¹λᵗ ≤ 4a/d.
- `sec4_1_odd_distance`: for odd R > 0, odd n and any integer m, n/4 + m/R is at distance at least 1/(4R) from ℤ.
- `sec4_1_sum_bound` ((14)): if the orders above each bad place v are at least L·deg(f)·d_v/(64gR²), their total is at most (L/2)·deg(f)·h, and h ≤ gUt/2 (all constants positive, U, t ≥ 0), then Σ d_v ≤ 32gR²h ≤ 16g²R²Ut ≤ 32g²R²Ut.
- `sec4_1_few_wide`: if d_v ≥ 0, Σ d_v ≤ 𝒞Ut, t ≥ 0 and D ≥ 8𝒞U with D > 0, then at most t/8 places have d_v > D.
- `sec4_2_weight_half` (Lemma 4.2): if at least 7t/8 places each carry total weight j ≥ 0 on pairwise disjoint fibers, then for any division of the points into two classes one class has total weight at least 7jt/16.
- `sec4_2_contradiction`: for g ≥ 1, U ≥ 1 and j, t > 0, the inequality q·7jt/16 ≤ 32jgUt is false for q as in (13).
- `sec4_2_exponent` ((15)): for ℓ ≥ 2 and JD ≥ 1, with h = max(0, k − ⌊log_ℓ(JD)⌋) and c = ⌈h/2⌉, if ℓ^c ≤ P then ℓ^k ≤ JD·P² and ℓ^{k−⌈k/2⌉} ≤ JD·P.

§5, excluding graphs:

- `sec5_1_width_pigeonhole` (Lemma 5.1): if at least 3t/4 places carry widths m, n ∈ [1, D], some pair of widths occurs at least 3t/(4D²) times.
- `sec5_1_tensor_root` ((16)): over a field, if n(φ ⊗ φ) = c(β ⊗ β) with n ≠ 0 and β ≠ 0, then φ = zβ with nz² = c.
- `sec5_1_two_roots`: over a field, two solutions of nz² = c with n ≠ 0 are equal or opposite.
- `sec5_1_contradiction` ((17)): for g ≥ 1, U ≥ 1 and j, t > 0, the inequality q·3jt/(4D²) ≤ 64jgUt is false for D and q as in (13).
- `sec5_2_cube_zero` (Lemma 5.2): in any ring, for A² = B² = 0, the map X ↦ (1 − B)X(1 + A) − X (that is, X ↦ (T′)⁻¹XT − X for T = 1 + A, T′ = 1 + B) has cube zero.
- `sec5_2_eight`: in any ring, for A² = B² = 0, (1 + B)F = −F(1 + A) forces 8F = 0.
- `sec5_2_unit_multiples`: for a prime ℓ and a unit u of ℤ/ℓ^k, 2u ≠ 0 when k ≥ 2 and 8u ≠ 0 when k > 3.

§6, the joint residual image:

- `sec6_1_square_ne_one` (Lemma 6.1): for a prime p ≥ 5 there is a nonzero square in 𝔽_p other than 1.
- `sec6_1_commutator`: if u is a homomorphism from the additive group of a field into a group and conjugation by c multiplies the parameter by s ≠ 1, every u(b) is a commutator.
- `sec6_1_transvection_moves`: for an alternating form over a field, if ⟨v, w⟩ ≠ 0 then some transvection u ↦ u + a⟨u, x⟩x with x = w − v carries v to w.
- `sec6_1_line_scalar`: a linear map that maps every vector to a multiple of itself is scalar.
- `sec6_1_sylow_exponent`: d(d + 1)/2 + d(d − 1)/2 = d².
- `sec6_2_commuting_normal` (Proposition 6.2): in a nonabelian simple group, two normal subgroups that commute elementwise cannot both be nontrivial.

§7, congruence subgroups supported at one prime:

- `sec7_binomial` (the identity used in (21)): in any ring, N² = 0 gives (1 + N)^n = 1 + nN.
- `sec7_symplectic_derivative`: over a domain of characteristic zero, if (1 + xN)ᵗJ(1 + xN) = J for every x, then NᵗJ + JN = 0.
- `sec7_lie_symmetric`: for a matrix J with Jᵗ = −J over a commutative ring, XᵗJ + JX = 0 holds exactly when JX is symmetric; when J is invertible, every symmetric S equals JX for such an X.
- `sec7_1_depth` (Lemma 7.1): k ≥ 2a + 1 gives 2(k − a) ≥ k + 1.
- `sec7_1_product`: in any ring, if ϖ is central, ϖ^{k+1} = 0 and 2m ≥ k + 1, then ∏(1 + ϖ^m Y_j) = 1 + ϖ^m Σ Y_j.
- `sec7_quadratic_form`: over a field of characteristic not two, a nonzero symmetric matrix S has xᵗSx ≠ 0 for some x.
- `sec7_interpolation`: over a field of characteristic not two, if f(t) = a + tb + t²c then c = (f(1) + f(−1) − 2f(0))/2.

§8, uniformity at a fixed prime:

- `sec8_1_bracket`: for an alternating form over a commutative ring, with N_x(u) = ⟨u, x⟩x and (x ⊙ y)(u) = ⟨u, x⟩y + ⟨u, y⟩x: [N_x, N_y] = ⟨y, x⟩ x ⊙ y and [x ⊙ y, N_z] = ⟨z, y⟩ x ⊙ z + ⟨z, x⟩ y ⊙ z.
- `sec8_2_ad_square`: in any ring, for N² = 0, the map W ↦ (1 + N)W(1 − N) − W applied twice sends Z to −2NZN.
- `sec8_3_growth`: for each g there is K > 0 with D ≤ KU and q ≤ KU³ for all U ≥ 1.
- `sec8_3_prime_bound`: for each g there is K > 0 with B_g(U) ≤ K·U^{6g(2g+1)²} for all U ≥ 1.

§9, integral homomorphisms and arbitrary levels:

- `sec9_lattice_contains` (consequence 1): over a commutative ring, if a submodule L is stable under u ↦ u + H₀⟨u, x⟩x for every x, contains v, and the x with ⟨v, x⟩ a unit span the module, then L contains H₀w for every w.
- `sec9_unit_span`: over a local ring, if ⟨v, x₀⟩ is a unit for some x₀, the x with ⟨v, x⟩ a unit span the module.
- `sec9_commuting_eigen` (consequence 2): if S commutes with N_x and ⟨u, x⟩ = 1, then Sx = ⟨Su, x⟩x.
- `sec9_scalar`: an endomorphism of Rⁿ (n ≥ 1, R a commutative ring) that maps each basis vector and each sum of two basis vectors to a multiple of itself is scalar.
- `sec9_kill`: if T∘N_x = 0 for every x and the vectors x with ⟨u, x⟩ = 1 for some u span, then T = 0.
- `sec9_supported_scalar` (consequence 2, as printed): on Rⁿ with a perfect pairing (every linear form is ⟨v, ·⟩ for some v, as for the standard symplectic form), if S commutes with every transvection u ↦ u + H₀⟨u, x⟩x, then H₀S is scalar.
- `sec9_supported_zero` (the nonisogenous case, as printed): on Rⁿ with a perfect pairing, if T(u + H₀⟨u, x⟩x) = T(u) for all x and u, then H₀T = 0.
- `sec9_level`: if T is an additive isomorphism from (ℤ/n)^m with m > 0 and 0 < E < n, then ET ≠ 0.

## Not formalized

Theorems A and B as stated, and the geometric and analytic inputs that the rows above take as their hypotheses: the comparison of the integral monodromy with the geometric Galois image (§2); the local monodromy (4)–(5) and the period asymptotics of §2.1; the Arakelov bound (6) and its metric proof (Schwarz's lemma, Gauss–Bonnet); very ampleness, the intersection-degree bound and the stabilizer argument of Lemma 3.1; the theta basis (8), the metric (9) and the vanishing orders (10)–(11) of §§3.2–3.3; the criterion of Arias-de-Reyna, Dieulefait and Wiese and the limit argument after Lemma 4.2; the limits in Lemma 5.2; the generation by transvections, simplicity, order formula, Sylow centers and automorphisms in Lemma 6.1; the Goursat argument of Proposition 6.2 and (22); the limits, Lie algebra and diagonal arguments of §8; and the isogenous case of §9. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) names, for each row, what is outside the formalization.

## Where Lean takes another route

The Lean statements quantify over all data with the stated properties, so several are more general than the printed steps. The cube and sign identities of Lemma 5.2, the binomial and product identities of §7 and the operator identity of §8.2 hold in arbitrary rings under the stated square-zero assumptions. The brackets of §8.1 require an alternating bilinear form over a commutative ring. The §9 arguments hold for a bilinear form over a commutative ring under the stated pairing and span hypotheses. The counting steps of Lemmas 4.1, 4.2 and 5.1 are stated for any finite sets of places with the stated weights. The spanning claim of §9's consequence 1 is proved over a local ring from one vector pairing to a unit with v, instead of from a symplectic basis. The short primitive row of Lemma 4.1 comes from Minkowski's convex body theorem in Mathlib, applied to a cube mapped by a linear change of variables with absolute determinant one, instead of from two points of a cube that agree modulo the lattice.

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the 50 theorems of `OpenImage/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms. [comparator/README.md](../comparator/README.md) gives the commands.

## How this release was checked

All checks below ran on the same Lean files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- `bash scripts/check.sh` from an empty build: exit 0, with the three lines given in [README.md](README.md), and no untracked or changed files afterwards.
- `#print axioms` for each of the 50 theorems: only `propext`, `Classical.choice` and `Quot.sound` (39 use all three, 6 use only `propext` and `Quot.sound`, and 5 use only `propext`), as in [AUDIT.md](AUDIT.md); [PrintAxioms.lean](PrintAxioms.lean) repeats nine of them.
- The Lean kernel replayed the 12 modules containing declarations. The root module contains imports only.
- The export of the whole library (53,978 declaration records including dependencies) was checked by seven checker runs: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-leche`, `con-ron`, the NanoDa bundled with the comparator, and NanoDa 0.4.32. All seven passed.
- `lake comparator` on the 50 theorems: four runs, standard and `--paranoid`, each with the NanoDa bundled with the comparator and with NanoDa 0.4.32. All four ended with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
