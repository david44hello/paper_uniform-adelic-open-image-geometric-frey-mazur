-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpenImage.Defs
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith

@[expose] public section

open Matrix

namespace OpenImage

-- Clear the denominators before taking the determinant. Symmetry turns the
-- Hermitian part of (1 - Z)⁻¹(1 + Z) into the entrywise imaginary part of τ.
private lemma cayley_clear {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ)
    (hZ : IsUnit (1 - Z).det) (hsym : Zᵀ = Z) :
    (1 - Z)ᴴ * (cayleyTau Z).map (fun z => ((z.im : ℝ) : ℂ)) * (1 - Z) =
      1 - Zᴴ * Z := by
  let M := (1 - Z)⁻¹ * (1 + Z)
  have hr : M * (1 - Z) = 1 + Z := by
    unfold M
    rw [mul_assoc, show (1 + Z) * (1 - Z) = (1 - Z) * (1 + Z) by noncomm_ring,
      nonsing_inv_mul_cancel_left _ _ hZ]
  have hMt : Mᵀ = M := by
    have h := congrArg Matrix.transpose hr
    rw [transpose_mul, transpose_sub, transpose_add, transpose_one, hsym] at h
    exact (nonsing_inv_mul_cancel_left (1 - Z) Mᵀ hZ).symm.trans (congrArg ((1 - Z)⁻¹ * ·) h)
  have hl : (1 - Z)ᴴ * Mᴴ = (1 + Z)ᴴ := by rw [← conjTranspose_mul, hr]
  let Y := (cayleyTau Z).map (fun z => ((z.im : ℝ) : ℂ))
  have hy : Y + Y = M + Mᴴ := by
    apply Matrix.ext
    intro i j
    have hs : M j i = M i j := congrArg (fun A => A i j) hMt
    apply Complex.ext <;>
      simp [Y, cayleyTau, show (1 - Z)⁻¹ * (1 + Z) = M from rfl, hs]
  have hh : (1 - Z)ᴴ * Y * (1 - Z) + (1 - Z)ᴴ * Y * (1 - Z) =
      (1 - Zᴴ * Z) + (1 - Zᴴ * Z) := by
    rw [← add_mul, ← mul_add, hy, mul_add, add_mul, mul_assoc, hr, hl, conjTranspose_sub,
      conjTranspose_add, conjTranspose_one]
    noncomm_ring
  apply Matrix.ext
  intro i j
  have hij := congrArg (fun A => A i j) hh
  simp only [Matrix.add_apply] at hij
  exact (mul_left_cancel₀ (two_ne_zero' ℂ)) (by simpa only [two_mul] using hij)

theorem sec2_2_cayley_proof {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) (hZ : IsUnit (1 - Z).det)
    (hsym : Zᵀ = Z) :
    (cayleyTau Z).map (fun z => ((z.im : ℝ) : ℂ)) = (1 - Zᴴ)⁻¹ * (1 - Zᴴ * Z) * (1 - Z)⁻¹ := by
  have hu : IsUnit (1 - Z)ᴴ.det := by rw [det_conjTranspose]; exact hZ.star
  rw [← cayley_clear Z hZ hsym, show 1 - Zᴴ = (1 - Z)ᴴ by rw [conjTranspose_sub, conjTranspose_one]]
  rw [← mul_assoc, ← mul_assoc, nonsing_inv_mul _ hu, one_mul,
    mul_nonsing_inv_cancel_right _ _ hZ]

theorem sec2_2_det_cayley_proof {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) (hZ : IsUnit (1 - Z).det)
    (hsym : Zᵀ = Z) :
    ((cayleyTau Z).map (fun z => ((z.im : ℝ) : ℂ))).det * (star (1 - Z).det * (1 - Z).det) =
      (1 - Zᴴ * Z).det := by
  have h := congrArg Matrix.det (cayley_clear Z hZ hsym)
  rw [det_mul, det_mul, det_conjTranspose] at h
  rw [← h]
  ring

end OpenImage
