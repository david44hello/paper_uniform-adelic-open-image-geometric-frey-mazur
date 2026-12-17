-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpenImage.Defs
public import OpenImage.Proofs.Gaussian
public import OpenImage.Proofs.Counting
public import OpenImage.Proofs.Symplectic
public import OpenImage.Proofs.Residual
public import OpenImage.Proofs.Nilpotents
public import OpenImage.Proofs.Transvections
public import OpenImage.Proofs.Constants
public import OpenImage.Proofs.ThetaRows
public import OpenImage.Proofs.Cayley
public import OpenImage.Proofs.WidthLattice
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Statements

One theorem per formalized claim of the paper
*Uniform adelic open image and the geometric Frey–Mazur conjecture in arbitrary dimension with
rank-one degeneration*. Each docstring names the section of the paper. Theorems A and B concern
abelian varieties over complex function fields, their monodromy, period maps and theta functions,
which are beyond Lean's library; `CLAIM_MAP.tsv` records what is outside the formalization.
-/

@[expose] public section

open Matrix

namespace OpenImage

/-! ## §1 Statements -/

/-- §1, after (1). If `t ≥ δ s > 0` for the numbers `s` of bad fibers and `t ≤ s` of toric
rank-one fibers, then `0 < δ ≤ 1`, `t > 0`, the ratio of (1) is at most `U = (2b + 1)/δ`, and
`U ≥ 1`. -/
theorem sec1_ratio_bound (b s t : ℕ) (δ : ℝ) (hts : t ≤ s) (hδ : δ * s ≤ t) (hpos : 0 < δ * s) :
    0 < δ ∧ δ ≤ 1 ∧ 0 < t ∧ ((2 * b : ℝ) - 2 + s) / t ≤ (2 * b + 1) / δ ∧
      1 ≤ (2 * (b : ℝ) + 1) / δ :=
  sec1_ratio_bound_proof b s t δ hts hδ hpos

/-! ## §3 Evaluation on a finite subgroup -/

/-- §3.1, Lemma 3.1, final count. With `D_Θ = d! q^d`, the stabilizer index bound `D_Θ^{d+1}` times
the component count `(D_Θ^{d+1})^d` is `P_d(q)`, and `D_Θ^d ≤ D_Θ^{d+1}`. -/
theorem sec3_1_degree_count (d q : ℕ) (hq : 0 < q) :
    (d.factorial * q ^ d) ^ (d + 1) * ((d.factorial * q ^ d) ^ (d + 1)) ^ d = thetaP d q ∧
      (d.factorial * q ^ d) ^ d ≤ (d.factorial * q ^ d) ^ (d + 1) :=
  sec3_1_degree_count_proof d q hq

/-- §3.2, before (9). For a positive definite real symmetric matrix `Y` and `q > 0`,
`∫_{ℝ^d} exp(-2π q xᵗ Y x) dx = det(2qY)^{-1/2}`. -/
theorem sec3_2_gaussian {d : ℕ} (Y : Matrix (Fin d) (Fin d) ℝ) (hY : Y.PosDef) (q : ℝ)
    (hq : 0 < q) :
    ∫ x : Fin d → ℝ, Real.exp (-(2 * Real.pi * q) * (x ⬝ᵥ (Y *ᵥ x))) =
      (((2 * q) • Y).det) ^ (-(1 / 2 : ℝ)) :=
  sec3_2_gaussian_proof Y hY q hq

/-- §3.3, before (12). For a primitive integral linear form `λ` on `ℤ^d` and a positive multiple
`q` of four, at least half of the rows `a ∈ (ℤ/q)^d` have `λ(a/q)` at distance at least `1/4`
from `ℤ`. -/
theorem sec3_3_half_rows (d q : ℕ) (lin : Fin d → ℤ) (hprim : Finset.univ.gcd lin = 1)
    (hq : 0 < q) (h4 : 4 ∣ q) :
    q ^ d ≤ 2 * (Finset.univ.filter (fun a : Fin d → Fin q =>
      1 / 4 ≤ distZ (((∑ i, lin i * ((a i : ℕ) : ℤ) : ℤ) : ℝ) / (q : ℝ)))).card :=
  sec3_3_half_rows_proof d q lin hprim hq h4

/-- §3.3, before (12). If `M[u] ≥ λ(u)²/2` and `λ(u) = y + k` with `k ∈ ℤ` and `y` at distance at
least `1/4` from `ℤ`, then the exponent `(q e/2) M[u]` of (10) is at least `q e/64`. -/
theorem sec3_3_entry_order (q e Mu y : ℝ) (k : ℤ) (hq : 0 ≤ q) (he : 0 ≤ e)
    (hM : (y + k) ^ 2 / 2 ≤ Mu) (hy : 1 / 4 ≤ distZ y) :
    q * e / 64 ≤ q * e / 2 * Mu :=
  sec3_3_entry_order_proof q e Mu y k hq he hM hy

/-- §3.3, (12). If `ν_w ≥ L q e_w / 128` on a set `𝒯` of punctures, all orders are nonnegative and
their sum is at most `(L/2) deg(f) h(X)` as in (11), with `L > 0`, then
`q ∑_{w ∈ 𝒯} e_w ≤ 64 deg(f) h(X)`. -/
theorem sec3_3_weighted_count {ι : Type*} (S T : Finset ι) (hTS : T ⊆ S) (ν e : ι → ℝ)
    (L q degf h : ℝ) (hL : 0 < L) (hν0 : ∀ w ∈ S, 0 ≤ ν w)
    (hν : ∀ w ∈ T, L * q * e w / 128 ≤ ν w) (hsum : ∑ w ∈ S, ν w ≤ L / 2 * degf * h) :
    q * ∑ w ∈ T, e w ≤ 64 * degf * h :=
  sec3_3_weighted_count_proof S T hTS ν e L q degf h hL hν0 hν hsum

/-- §3.3, after (12). At a rank-one fiber `M[u] = m x₁² ≥ x₁²/2`, and at two simultaneous rank-one
fibers `m x₁² + n x₁'² ≥ (x₁ ∓ x₁')²/2`, since the widths `m, n` are positive integers. -/
theorem sec3_3_rank_one_forms (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (x y : ℝ) :
    x ^ 2 / 2 ≤ m * x ^ 2 ∧ (x - y) ^ 2 / 2 ≤ m * x ^ 2 + n * y ^ 2 ∧
      (x + y) ^ 2 / 2 ≤ m * x ^ 2 + n * y ^ 2 :=
  sec3_3_rank_one_forms_proof m n hm hn x y

/-! ## §4 Widths and invariant subgroups -/

/-- §4, Lemma 4.1, proof. For the positive definite matrix `Q`, Cauchy–Schwarz gives
`λ(u)² ≤ (λ Q⁻¹ λᵗ) Q[u]`. -/
theorem sec4_1_cauchy_schwarz {a : ℕ} (Q : Matrix (Fin a) (Fin a) ℝ) (hQ : Q.PosDef)
    (lin u : Fin a → ℝ) :
    (lin ⬝ᵥ u) ^ 2 ≤ (lin ⬝ᵥ (Q⁻¹ *ᵥ lin)) * (u ⬝ᵥ (Q *ᵥ u)) :=
  sec4_1_cauchy_schwarz_proof Q hQ lin u

/-- §4, Lemma 4.1, proof. If `λ Q⁻¹ λᵗ ≤ 4a/d` then `Q[u] ≥ d λ(u)²/(4a)`. -/
theorem sec4_1_quadratic_lower {a : ℕ} (ha : 0 < a) (Q : Matrix (Fin a) (Fin a) ℝ) (hQ : Q.PosDef)
    (lin u : Fin a → ℝ) (d : ℝ) (hd : 0 < d) (hlin : lin ⬝ᵥ (Q⁻¹ *ᵥ lin) ≤ 4 * a / d) :
    d * (lin ⬝ᵥ u) ^ 2 / (4 * a) ≤ u ⬝ᵥ (Q *ᵥ u) :=
  sec4_1_quadratic_lower_proof ha Q hQ lin u d hd hlin

/-- §4, Lemma 4.1, proof. For a positive definite real `a × a` matrix `Q` with `det Q = d^a`,
`d > 0`, there is a primitive integral row `λ` with `λ Q⁻¹ λᵗ ≤ 4a/d`. -/
theorem sec4_1_short_vector {a : ℕ} (ha : 0 < a) (Q : Matrix (Fin a) (Fin a) ℝ) (hQ : Q.PosDef)
    (d : ℝ) (hd : 0 < d) (hdet : Q.det = d ^ a) :
    ∃ lin : Fin a → ℤ, Finset.univ.gcd lin = 1 ∧
      (fun i => (lin i : ℝ)) ⬝ᵥ (Q⁻¹ *ᵥ (fun i => (lin i : ℝ))) ≤ 4 * a / d :=
  sec4_1_short_vector_proof ha Q hQ d hd hdet

/-- §4, Lemma 4.1, proof. On a `A[R]` column, a row index with odd value `n` of `λ` and an
`R`-torsion coordinate `m/R` (`R` odd) give `λ(a/4 + x_j)` at distance at least `1/(4R)` from
`ℤ`. -/
theorem sec4_1_odd_distance (R n m : ℤ) (hR : Odd R) (hR0 : 0 < R) (hn : Odd n) :
    1 / (4 * (R : ℝ)) ≤ distZ ((n : ℝ) / 4 + (m : ℝ) / R) :=
  sec4_1_odd_distance_proof R n m hR hR0 hn

/-- §4, Lemma 4.1, (14). If at each bad place `v` the orders above `v` add up to at least
`L deg(f) d_v / (64 g R²)`, the total order is at most `(L/2) deg(f) h` as in (11), and
`h ≤ g U t / 2`, then `∑ d_v ≤ 32 g R² h ≤ 16 g² R² U t ≤ 𝒞 U t` with `𝒞 = 32 g² R²`. -/
theorem sec4_1_sum_bound {ι : Type*} (V : Finset ι) (dv ν : ι → ℝ) (L degf h g R U t : ℝ)
    (hL : 0 < L) (hdeg : 0 < degf) (hg : 0 < g) (hR : 0 < R) (hU : 0 ≤ U) (ht : 0 ≤ t)
    (hν : ∀ v ∈ V, L * degf * dv v / (64 * g * R ^ 2) ≤ ν v)
    (hsum : ∑ v ∈ V, ν v ≤ L / 2 * degf * h) (hh : h ≤ g * U * t / 2) :
    ∑ v ∈ V, dv v ≤ 32 * g * R ^ 2 * h ∧ ∑ v ∈ V, dv v ≤ 16 * g ^ 2 * R ^ 2 * U * t ∧
      ∑ v ∈ V, dv v ≤ 32 * g ^ 2 * R ^ 2 * U * t :=
  sec4_1_sum_bound_proof V dv ν L degf h g R U t hL hdeg hg hR hU ht hν hsum hh

/-- §4, after Lemma 4.1. If `∑ d_v ≤ 𝒞 U t`, all `d_v ≥ 0`, `t ≥ 0` and `D ≥ 8 𝒞 U`, `D > 0`,
then at most `t/8` places have `d_v > D`. -/
theorem sec4_1_few_wide {ι : Type*} (V : Finset ι) (dv : ι → ℝ) (C U t D : ℝ)
    (hdv : ∀ v ∈ V, 0 ≤ dv v) (ht : 0 ≤ t) (hD : 8 * C * U ≤ D) (hD0 : 0 < D)
    (hsum : ∑ v ∈ V, dv v ≤ C * U * t) :
    ((V.filter (fun v => D < dv v)).card : ℝ) ≤ t / 8 :=
  sec4_1_few_wide_proof V dv C U t D hdv ht hD hD0 hsum

/-- §4, Lemma 4.2, proof. If at least `7t/8` places each carry total ramification weight `j ≥ 0`
on disjoint fibers, then for any split of the points into two classes one class has total weight
at least `7jt/16`. -/
theorem sec4_2_weight_half {ι κ : Type*} [DecidableEq κ] (V : Finset ι) (W : ι → Finset κ)
    (e : κ → ℝ) (side : κ → Bool) (j t : ℝ) (hj : 0 ≤ j)
    (hdisj : (V : Set ι).PairwiseDisjoint W) (hW : ∀ v ∈ V, ∑ w ∈ W v, e w = j)
    (hV : 7 * t / 8 ≤ V.card) :
    ∃ b : Bool, 7 * j * t / 16 ≤ ∑ w ∈ (V.biUnion W).filter (fun w => side w = b), e w :=
  sec4_2_weight_half_proof V W e side j t hj hdisj hW hV

/-- §4, Lemma 4.2, proof. With `q` as in (13), the inequality `q · 7jt/16 ≤ 32 j g U t` is
impossible for `j, t > 0`. -/
theorem sec4_2_contradiction (g : ℕ) (hg : 1 ≤ g) (U j t : ℝ) (hU : 1 ≤ U) (hj : 0 < j)
    (ht : 0 < t) :
    ¬ ((orderQ g U : ℝ) * (7 * j * t / 16) ≤ 32 * j * g * U * t) :=
  sec4_2_contradiction_proof g hg U j t hU hj ht

/-- §4, Lemma 4.2, (15). With `h = max(0, k - ⌊log_ℓ(JD)⌋)`, `c = ⌈h/2⌉` and `ℓ^c ≤ P`, one has
`ℓ^k ≤ J D P²` and, with `a = ⌈k/2⌉`, `ℓ^{k-a} ≤ J D P`. -/
theorem sec4_2_exponent (ℓ k J D P : ℕ) (hℓ : 2 ≤ ℓ) (hJD : 1 ≤ J * D)
    (hc : ℓ ^ ((k - Nat.log ℓ (J * D) + 1) / 2) ≤ P) :
    ℓ ^ k ≤ J * D * P ^ 2 ∧ ℓ ^ (k - (k + 1) / 2) ≤ J * D * P :=
  sec4_2_exponent_proof ℓ k J D P hℓ hJD hc

/-! ## §5 Excluding graphs -/

/-- §5, Lemma 5.1, proof. If at least `3t/4` places carry widths `m, n ∈ [1, D]`, some pair of
widths occurs at least `3t/(4D²)` times. -/
theorem sec5_1_width_pigeonhole {ι : Type*} (V : Finset ι) (m n : ι → ℕ) (D : ℕ) (t : ℝ)
    (hD : 0 < D) (hm : ∀ v ∈ V, 1 ≤ m v ∧ m v ≤ D) (hn : ∀ v ∈ V, 1 ≤ n v ∧ n v ≤ D)
    (hV : 3 * t / 4 ≤ V.card) :
    ∃ a b : ℕ, 3 * t / (4 * (D : ℝ) ^ 2) ≤ (V.filter (fun v => m v = a ∧ n v = b)).card :=
  sec5_1_width_pigeonhole_proof V m n D t hD hm hn hV

/-- §5, Lemma 5.1, (16). Over a field, `n (φ ⊗ φ) = c (β ⊗ β)` with `n ≠ 0` and `β ≠ 0` forces
`φ = z β` with `n z² = c`. -/
theorem sec5_1_tensor_root {F : Type*} [Field F] {k : ℕ} (φ β : Fin k → F) (n c : F)
    (hn : n ≠ 0) (hβ : β ≠ 0) (h : ∀ i j, n * (φ i * φ j) = c * (β i * β j)) :
    ∃ z : F, φ = z • β ∧ n * z ^ 2 = c :=
  sec5_1_tensor_root_proof φ β n c hn hβ h

/-- §5, Lemma 5.1, proof. Over a field, the solutions of `n z² = c` with `n ≠ 0` differ at most by
sign. -/
theorem sec5_1_two_roots {F : Type*} [Field F] (n c z z' : F) (hn : n ≠ 0) (hz : n * z ^ 2 = c)
    (hz' : n * z' ^ 2 = c) : z' = z ∨ z' = -z :=
  sec5_1_two_roots_proof n c z z' hn hz hz'

/-- §5, Lemma 5.1, (17). With `D` and `q` as in (13), the inequality
`q · 3jt/(4D²) ≤ 64 j g U t` is impossible for `j, t > 0`. -/
theorem sec5_1_contradiction (g : ℕ) (hg : 1 ≤ g) (U j t : ℝ) (hU : 1 ≤ U) (hj : 0 < j)
    (ht : 0 < t) :
    ¬ ((orderQ g U : ℝ) * (3 * j * t / (4 * (constD g U : ℝ) ^ 2)) ≤ 64 * j * g * U * t) :=
  sec5_1_contradiction_proof g hg U j t hU hj ht

/-- §5, Lemma 5.2, proof. For `A² = B² = 0` the operator `N : X ↦ (1 - B) X (1 + A) - X`
(that is, `X ↦ (T')⁻¹ X T - X`) satisfies `N³ = 0`. -/
theorem sec5_2_cube_zero {R : Type*} [Ring R] (A B X : R) (hA : A ^ 2 = 0) (hB : B ^ 2 = 0) :
    conjStep A B (conjStep A B (conjStep A B X)) = 0 :=
  sec5_2_cube_zero_proof A B X hA hB

/-- §5, Lemma 5.2, proof. For `T = 1 + A`, `T' = 1 + B` with `A² = B² = 0`, a negative sign
`T' F = -F T` forces `8F = 0` (multiplication by `4I - 2N + N²`). -/
theorem sec5_2_eight {R : Type*} [Ring R] (A B F : R) (hA : A ^ 2 = 0) (hB : B ^ 2 = 0)
    (hF : (1 + B) * F = -(F * (1 + A))) : 8 * F = 0 :=
  sec5_2_eight_proof A B F hA hB hF

/-- §5, Lemma 5.2, proof. In `ℤ/ℓ^k` a unit `u` has `2u ≠ 0` for `k ≥ 2` (the signs are unique) and
`8u ≠ 0` for `k > 3`. -/
theorem sec5_2_unit_multiples (ℓ k : ℕ) [Fact ℓ.Prime] (u : ZMod (ℓ ^ k)) (hu : IsUnit u) :
    (2 ≤ k → 2 * u ≠ 0) ∧ (3 < k → 8 * u ≠ 0) :=
  sec5_2_unit_multiples_proof ℓ k u hu

/-! ## §6 The joint residual image -/

/-- §6, Lemma 6.1, proof. For a prime `p ≥ 5` there is a nonzero square in `𝔽_p` different from
one. -/
theorem sec6_1_square_ne_one (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ s : ZMod p, s ≠ 0 ∧ IsSquare s ∧ s ≠ 1 :=
  sec6_1_square_ne_one_proof p hp

/-- §6, Lemma 6.1, proof. If conjugation by `c` multiplies the parameter of a one-parameter group
`u` by `s ≠ 1`, every `u(b)` is a commutator. -/
theorem sec6_1_commutator {G F : Type*} [Group G] [Field F] (u : F → G)
    (hu : ∀ a b, u (a + b) = u a * u b) (c : G) (s : F) (hs : s ≠ 1)
    (hc : ∀ a, c * u a * c⁻¹ = u (s * a)) :
    ∀ b, ∃ x y : G, u b = x * y * x⁻¹ * y⁻¹ :=
  sec6_1_commutator_proof u hu c s hs hc

/-- §6, Lemma 6.1, proof. For an alternating form, if `⟨v, w⟩ ≠ 0` then a transvection
`u ↦ u + a ⟨u, x⟩ x` with direction `x = w - v` carries `v` to `w`. -/
theorem sec6_1_transvection_moves {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ω : LinearMap.BilinForm K V) (hω : ω.IsAlt) (v w : V) (hvw : ω v w ≠ 0) :
    ∃ a : K, v + a • transvDir ω (w - v) v = w :=
  sec6_1_transvection_moves_proof ω hω v w hvw

/-- §6, Lemma 6.1, proof. A linear map preserving every line is scalar. -/
theorem sec6_1_line_scalar {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V) (h : ∀ v : V, ∃ c : K, f v = c • v) : ∃ c : K, f = c • LinearMap.id :=
  sec6_1_line_scalar_proof f h

/-- §6, Lemma 6.1, proof. The symmetric shears (`d(d+1)/2` parameters) and the unitriangular
block diagonals (`d(d-1)/2` parameters) give `p^{d²}` elements in total. -/
theorem sec6_1_sylow_exponent (d : ℕ) : d * (d + 1) / 2 + d * (d - 1) / 2 = d ^ 2 :=
  sec6_1_sylow_exponent_proof d

/-- §6, Proposition 6.2, proof. In a nonabelian simple group two normal subgroups that commute
elementwise cannot both be nontrivial. -/
theorem sec6_2_commuting_normal {G : Type*} [Group G] [IsSimpleGroup G]
    (hG : ∃ a b : G, a * b ≠ b * a) (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal]
    (hcomm : ∀ x ∈ N₁, ∀ y ∈ N₂, x * y = y * x) : N₁ = ⊥ ∨ N₂ = ⊥ :=
  sec6_2_commuting_normal_proof hG N₁ N₂ hcomm

/-! ## §7 Congruence subgroups supported at one prime -/

/-- §7, (21). For square-zero `N`, `(1 + N)^n = 1 + n N`: the binomial expansion is linear. -/
theorem sec7_binomial {R : Type*} [Ring R] (N : R) (hN : N ^ 2 = 0) (n : ℕ) :
    (1 + N) ^ n = 1 + (n : R) * N :=
  sec7_binomial_proof N hN n

/-- §7, after (21). If `1 + xN` preserves the form `J` for every `x` (over a domain of
characteristic zero such as `ℤ_ℓ`), then `N` lies in the symplectic Lie algebra:
`Nᵗ J + J N = 0`. -/
theorem sec7_symplectic_derivative {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {n : Type*} [Fintype n] [DecidableEq n] (J N : Matrix n n R)
    (h : ∀ x : R, (1 + x • N)ᵀ * J * (1 + x • N) = J) : Nᵀ * J + J * N = 0 :=
  sec7_symplectic_derivative_proof J N h

/-- §7, Lemma 7.1, proof. For an alternating form matrix `J` (`Jᵀ = -J`), the defining equation
`Xᵀ J + J X = 0` of the symplectic Lie algebra says exactly that `J X` is symmetric; when `J` is
invertible, every symmetric matrix `S` is `J X` for such an `X`. -/
theorem sec7_lie_symmetric {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n R) (hJ : Jᵀ = -J) :
    (∀ X : Matrix n n R, Xᵀ * J + J * X = 0 ↔ (J * X)ᵀ = J * X) ∧
      (IsUnit J.det → ∀ S : Matrix n n R, Sᵀ = S → ∃ X : Matrix n n R,
        Xᵀ * J + J * X = 0 ∧ J * X = S) :=
  sec7_lie_symmetric_proof J hJ

/-- §7, Lemma 7.1, proof. `k ≥ 2a + 1` gives `2(k - a) ≥ k + 1`. -/
theorem sec7_1_depth (k a : ℕ) (hk : 2 * a + 1 ≤ k) : k + 1 ≤ 2 * (k - a) :=
  sec7_1_depth_proof k a hk

/-- §7, Lemma 7.1, proof. If `ϖ` is central, `ϖ^{k+1} = 0` and `2m ≥ k + 1`, then
`∏ (1 + ϖ^m Y_j) = 1 + ϖ^m ∑ Y_j`. -/
theorem sec7_1_product {R : Type*} [Ring R] (ϖ : R) (hϖ : ∀ y : R, ϖ * y = y * ϖ) (m k : ℕ)
    (hmk : k + 1 ≤ 2 * m) (hk : ϖ ^ (k + 1) = 0) (Y : List R) :
    (Y.map (fun y => 1 + ϖ ^ m * y)).prod = 1 + ϖ ^ m * Y.sum :=
  sec7_1_product_proof ϖ hϖ m k hmk hk Y

/-- §7, before (22). In characteristic not two a nonzero symmetric matrix gives a quadratic form
that does not vanish everywhere. -/
theorem sec7_quadratic_form {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : Type*} [Fintype n]
    [DecidableEq n] (S : Matrix n n K) (hS : Sᵀ = S) (hS0 : S ≠ 0) :
    ∃ x : n → K, x ⬝ᵥ (S *ᵥ x) ≠ 0 :=
  sec7_quadratic_form_proof h2 S hS hS0

/-- §7, before (22). Interpolating at `0, ±1` recovers the coefficient of `t²`. -/
theorem sec7_interpolation {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h2 : (2 : K) ≠ 0) (f : K → V) (a b c : V) (hf : ∀ t : K, f t = a + t • b + t ^ 2 • c) :
    c = (2 : K)⁻¹ • (f 1 + f (-1) - (2 : K) • f 0) :=
  sec7_interpolation_proof h2 f a b c hf

/-! ## §8 Uniformity at a fixed prime -/

/-- §8.1. For an alternating form, `[N_x, N_y] = ⟨y, x⟩ x ⊙ y` and
`[x ⊙ y, N_z] = ⟨z, y⟩ x ⊙ z + ⟨z, x⟩ y ⊙ z`. -/
theorem sec8_1_bracket {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (x y z : V) :
    transvDir ω x * transvDir ω y - transvDir ω y * transvDir ω x = ω y x • symTensor ω x y ∧
      symTensor ω x y * transvDir ω z - transvDir ω z * symTensor ω x y =
        ω z y • symTensor ω x z + ω z x • symTensor ω y z :=
  sec8_1_bracket_proof ω hω x y z

/-- §8.2. For square-zero `N₀`, `(Ad(I + N₀) - I)²(Z) = -2 N₀ Z N₀`. -/
theorem sec8_2_ad_square {R : Type*} [Ring R] (N Z : R) (hN : N ^ 2 = 0) :
    adStep N (adStep N Z) = -(2 * (N * Z * N)) :=
  sec8_2_ad_square_proof N Z hN

/-- §8.3, end of the proof of Theorem A. With the constants of (13), `D ≪_g U` and `q ≪_g U³`. -/
theorem sec8_3_growth (g : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ U : ℝ, 1 ≤ U →
      (constD g U : ℝ) ≤ K * U ∧ (orderQ g U : ℝ) ≤ K * U ^ 3 :=
  sec8_3_growth_proof g

/-- §8.3, end of the proof of Theorem A (and Theorem A's statement). The prime threshold
`B_g(U)` of (20) is at most a constant depending only on `g` times `U^{6g(2g+1)²}`. -/
theorem sec8_3_prime_bound (g : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ U : ℝ, 1 ≤ U →
      (primeBound g U : ℝ) ≤ K * U ^ (6 * g * (2 * g + 1) ^ 2) :=
  sec8_3_prime_bound_proof g

/-! ## §9 Integral homomorphisms and arbitrary levels -/

/-- §9, consequence 1. If a submodule `L` is stable under every transvection
`u ↦ u + H₀ ⟨u, x⟩ x`, contains `v`, and the `x` pairing to a unit with `v` span, then `L`
contains `H₀` times the whole module. -/
theorem sec9_lattice_contains {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ω : LinearMap.BilinForm R V) (H₀ : R) (L : Submodule R V)
    (hL : ∀ x : V, ∀ u ∈ L, u + H₀ • transvDir ω x u ∈ L) (v : V) (hv : v ∈ L)
    (hspan : Submodule.span R {x : V | IsUnit (ω v x)} = ⊤) :
    ∀ w : V, H₀ • w ∈ L :=
  sec9_lattice_contains_proof ω H₀ L hL v hv hspan

/-- §9, consequence 1. Over a local ring such as `ℤ_ℓ` or `ℤ/ℓ^k`, if `v` pairs to a unit with some
vector, then the vectors pairing to a unit with `v` span the module. -/
theorem sec9_unit_span {R V : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup V] [Module R V]
    (ω : LinearMap.BilinForm R V) (v x₀ : V) (hx₀ : IsUnit (ω v x₀)) :
    Submodule.span R {x : V | IsUnit (ω v x)} = ⊤ :=
  sec9_unit_span_proof ω v x₀ hx₀

/-- §9, consequence 2. If `S` commutes with `N_x` and `⟨u, x⟩ = 1`, then `S` preserves the line
of `x`: `S x = ⟨S u, x⟩ x`. -/
theorem sec9_commuting_eigen {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ω : LinearMap.BilinForm R V) (S : Module.End R V) (x u : V) (hux : ω u x = 1)
    (hS : S * transvDir ω x = transvDir ω x * S) : S x = ω (S u) x • x :=
  sec9_commuting_eigen_proof ω S x u hux hS

/-- §9, consequence 2. An endomorphism of `R^n` preserving the lines of the basis vectors and of
their pairwise sums is scalar. -/
theorem sec9_scalar {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (S : Module.End R (n → R))
    (h1 : ∀ i, ∃ c : R, S (Pi.single i 1) = c • Pi.single i 1)
    (h2 : ∀ i j, ∃ c : R,
      S (Pi.single i 1 + Pi.single j 1) = c • (Pi.single i 1 + Pi.single j 1)) :
    ∃ c : R, S = c • LinearMap.id :=
  sec9_scalar_proof S h1 h2

/-- §9. If `T N_x = 0` for every `x` and the vectors pairing to one with some vector span, then
`T = 0`. -/
theorem sec9_kill {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] (ω : LinearMap.BilinForm R V) (T : V →ₗ[R] W)
    (hT : ∀ x : V, T ∘ₗ transvDir ω x = 0)
    (hspan : Submodule.span R {x : V | ∃ u, ω u x = 1} = ⊤) : T = 0 :=
  sec9_kill_proof ω T hT hspan

/-- §9, consequence 2, as printed. On `R^n` with a perfect pairing (`ω` onto the dual, as for the
standard symplectic form over `ℤ_ℓ` or `ℤ/ℓ^k`), if `S` commutes with every transvection
`u ↦ u + H₀ ⟨u, x⟩ x`, then `H₀ S` is scalar. -/
theorem sec9_supported_scalar {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (ω : LinearMap.BilinForm R (n → R)) (hω : Function.Surjective ω) (H₀ : R)
    (S : Module.End R (n → R))
    (hS : ∀ x u, S (u + H₀ • transvDir ω x u) = S u + H₀ • transvDir ω x (S u)) :
    ∃ c : R, H₀ • S = c • LinearMap.id :=
  sec9_supported_scalar_proof ω hω H₀ S hS

/-- §9, nonisogenous case, as printed. On `R^n` with a perfect pairing, if `T` is invariant under
every transvection `u ↦ u + H₀ ⟨u, x⟩ x` of the source (the supported transvections act trivially
on the target), then `H₀ T = 0`. -/
theorem sec9_supported_zero {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    {n : Type*} [Fintype n] [DecidableEq n]
    (ω : LinearMap.BilinForm R (n → R)) (hω : Function.Surjective ω) (H₀ : R)
    (T : (n → R) →ₗ[R] W) (hT : ∀ x u, T (u + H₀ • transvDir ω x u) = T u) :
    H₀ • T = 0 :=
  sec9_supported_zero_proof ω hω H₀ T hT

/-- §9, end. If `T` is an isomorphism from `(ℤ/n)^m`, `m > 0`, and `0 < E < n`, then `E T ≠ 0`. -/
theorem sec9_level {M : Type*} [AddCommGroup M] (n m E : ℕ) (hm : 0 < m) (hE : 0 < E)
    (hEn : E < n) (T : (Fin m → ZMod n) ≃+ M) : ∃ x, E • T x ≠ 0 :=
  sec9_level_proof n m E hm hE hEn T

/-! ## §2 Local periods and curvature -/

/-- §2.2. In Cayley coordinates, for symmetric `Z` with `1 - Z` invertible, the imaginary part of
`τ = i (1 - Z)⁻¹ (1 + Z)` is `Y = (I - Z*)⁻¹ (I - Z* Z) (I - Z)⁻¹`. -/
theorem sec2_2_cayley {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) (hZ : IsUnit (1 - Z).det)
    (hsym : Zᵀ = Z) :
    (cayleyTau Z).map (fun z => ((z.im : ℝ) : ℂ)) = (1 - Zᴴ)⁻¹ * (1 - Zᴴ * Z) * (1 - Z)⁻¹ :=
  sec2_2_cayley_proof Z hZ hsym

/-- §2.2. Up to the harmonic term `-log |det(I - Z)|²`, `log det Y` is `log det(I - Z* Z)`:
`det Y · |det(I - Z)|² = det(I - Z* Z)` for `Y` the imaginary part of `τ = i (1 - Z)⁻¹ (1 + Z)`,
`Z` symmetric with `1 - Z` invertible. -/
theorem sec2_2_det_cayley {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) (hZ : IsUnit (1 - Z).det)
    (hsym : Zᵀ = Z) :
    ((cayleyTau Z).map (fun z => ((z.im : ℝ) : ℂ))).det * (star (1 - Z).det * (1 - Z).det) =
      (1 - Zᴴ * Z).det :=
  sec2_2_det_cayley_proof Z hZ hsym

end OpenImage
