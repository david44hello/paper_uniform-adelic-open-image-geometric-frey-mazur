-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Round
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Complex.Basic

/-!
# Definitions

Shared definitions for the Lean statements of the paper
*Uniform adelic open image and the geometric Frey–Mazur conjecture in arbitrary dimension with
rank-one degeneration*.

* `distZ x` is the distance from a real number `x` to the nearest integer.
* `thetaP d q` is the polynomial `P_d(q) = (d! q^d)^{(d+1)^2}` of (7).
* `levelR`, `constC`, `constD` and `orderQ` are the constants `R`, `𝒞`, `D` and `q` of (13), for a
  dimension bound `g` and a real ratio bound `U`; `primeBound g U` is the threshold
  `B_g(U) = max {3, g D, D^g, P_{2g}(q)}` of (20).
* For a bilinear form `ω` (the pairing `⟨u, x⟩ = ω u x`), `transvDir ω x` is the endomorphism
  `N_x : u ↦ ⟨u, x⟩ x` and `symTensor ω x y` is `x ⊙ y : u ↦ ⟨u, x⟩ y + ⟨u, y⟩ x` (§§7–8).
* In a ring, `adStep N W = (1 + N) W (1 - N) - W` is `Ad(I + N) - I` for square-zero `N` (§8.2),
  and `conjStep A B X = (1 - B) X (1 + A) - X` is the operator `X ↦ (T')⁻¹ X T - X` for
  `T = 1 + A`, `T' = 1 + B` with `A² = B² = 0` (Lemma 5.2).
* `cayleyTau Z = i (1 - Z)⁻¹ (1 + Z)` inverts the Cayley coordinate `Z = (τ - i)(τ + i)⁻¹` of §2.2.
-/

@[expose] public section

namespace OpenImage

/-- The distance from `x` to the nearest integer. -/
noncomputable def distZ (x : ℝ) : ℝ := |x - round x|

/-- The polynomial `P_d(q) = (d! q^d)^{(d+1)^2}` of (7). -/
def thetaP (d q : ℕ) : ℕ := (d.factorial * q ^ d) ^ ((d + 1) ^ 2)

/-- The odd level `R = 2 P_g(4) + 1` of (13). -/
def levelR (g : ℕ) : ℕ := 2 * thetaP g 4 + 1

/-- The constant `𝒞 = 32 g² R²` of (13). -/
def constC (g : ℕ) : ℕ := 32 * g ^ 2 * levelR g ^ 2

/-- The width bound `D = ⌈8 𝒞 U⌉` of (13). -/
noncomputable def constD (g : ℕ) (U : ℝ) : ℕ := ⌈8 * (constC g : ℝ) * U⌉₊

/-- The theta order `q = 4 ⌈256 g U D²⌉` of (13). -/
noncomputable def orderQ (g : ℕ) (U : ℝ) : ℕ := 4 * ⌈256 * (g : ℝ) * U * (constD g U : ℝ) ^ 2⌉₊

/-- The prime threshold `B_g(U) = max {3, g D, D^g, P_{2g}(q)}` of (20). -/
noncomputable def primeBound (g : ℕ) (U : ℝ) : ℕ :=
  max 3 (max (g * constD g U) (max (constD g U ^ g) (thetaP (2 * g) (orderQ g U))))

section Forms

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The endomorphism `N_x : u ↦ ⟨u, x⟩ x` for the pairing `⟨u, x⟩ = ω u x`. -/
def transvDir (ω : LinearMap.BilinForm R V) (x : V) : Module.End R V :=
  (ω.flip x).smulRight x

/-- The symmetric product `x ⊙ y : u ↦ ⟨u, x⟩ y + ⟨u, y⟩ x` for the pairing `⟨u, x⟩ = ω u x`. -/
def symTensor (ω : LinearMap.BilinForm R V) (x y : V) : Module.End R V :=
  (ω.flip x).smulRight y + (ω.flip y).smulRight x

end Forms

/-- `Ad(1 + N) - 1` applied to `W`, written with the inverse `1 - N` of `1 + N` for `N² = 0`. -/
def adStep {R : Type*} [Ring R] (N W : R) : R := (1 + N) * W * (1 - N) - W

/-- `X ↦ (1 - B) X (1 + A) - X`: for `A² = B² = 0`, this is `X ↦ (T')⁻¹ X T - X` with
`T = 1 + A` and `T' = 1 + B`. -/
def conjStep {R : Type*} [Ring R] (A B X : R) : R := (1 - B) * X * (1 + A) - X

/-- The period matrix `τ = i (1 - Z)⁻¹ (1 + Z)` with Cayley coordinate `Z`. -/
noncomputable def cayleyTau {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Complex.I • ((1 - Z)⁻¹ * (1 + Z))

end OpenImage
