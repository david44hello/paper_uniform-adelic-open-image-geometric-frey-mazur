-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpenImage.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Matrix

namespace OpenImage

open MeasureTheory
open scoped MatrixOrder

-- The normalized Gaussian on the product of d real lines has integral one.
private lemma gaussian_mass (d : ℕ) :
    ∫ x : Fin d → ℝ, Real.exp (-Real.pi * (x ⬝ᵥ x)) = 1 := by
  calc
    _ = ∫ x : Fin d → ℝ, ∏ i, Real.exp (-Real.pi * (x i) ^ 2) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← Real.exp_sum, ← Finset.mul_sum]
      simp [dotProduct, pow_two]
    _ = _ := by
      rw [integral_fintype_prod_volume_eq_pow (ι := Fin d)
        (fun y : ℝ => Real.exp (-Real.pi * y ^ 2)), integral_gaussian,
        div_self Real.pi_ne_zero, Real.sqrt_one, one_pow]

theorem sec3_2_gaussian_proof {d : ℕ} (Y : Matrix (Fin d) (Fin d) ℝ) (hY : Y.PosDef) (q : ℝ)
    (hq : 0 < q) :
    ∫ x : Fin d → ℝ, Real.exp (-(2 * Real.pi * q) * (x ⬝ᵥ (Y *ᵥ x))) =
      (((2 * q) • Y).det) ^ (-(1 / 2 : ℝ)) := by
  have hpos := hY.smul (show 0 < 2 * q by positivity)
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpos.posSemidef.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hB
  have hdet : ((2 * q) • Y).det = B.det ^ 2 := by
    rw [hB, det_mul, det_transpose, pow_two]
  have hnd : LinearMap.det B.toLin' ≠ 0 := by
    rw [LinearMap.det_toLin']
    have ht := hpos.det_pos
    rw [hdet] at ht
    exact fun h => by simp [h] at ht
  let G := fun y : Fin d → ℝ => Real.exp (-Real.pi * (y ⬝ᵥ y))
  have hcont : Continuous G := by
    unfold G dotProduct
    fun_prop
  have hquad (x : Fin d → ℝ) : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = 2 * q * (x ⬝ᵥ (Y *ᵥ x)) := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, hB, ← mulVec_mulVec,
      dotProduct_mulVec x, vecMul_transpose]
  calc
    _ = ∫ x, G (B.toLin' x) := by
      apply integral_congr_ae
      filter_upwards with x
      unfold G
      rw [toLin'_apply, hquad]
      congr 1
      ring
    _ = ∫ y, G y ∂(volume.map B.toLin') :=
      (integral_map B.toLin'.continuous_of_finiteDimensional.aemeasurable
        hcont.aestronglyMeasurable).symm
    _ = |B.det|⁻¹ := by
      rw [volume.map_linearMap_addHaar_eq_smul_addHaar hnd, integral_smul_measure,
        LinearMap.det_toLin', ENNReal.toReal_ofReal (abs_nonneg _),
        show (∫ y, G y) = 1 from gaussian_mass d, smul_eq_mul, mul_one, abs_inv]
    _ = _ := by
      rw [Real.rpow_neg hpos.det_pos.le, ← Real.sqrt_eq_rpow, hdet, Real.sqrt_sq_eq_abs]

end OpenImage
