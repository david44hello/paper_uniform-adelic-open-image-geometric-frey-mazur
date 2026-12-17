-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpenImage.Defs
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing

@[expose] public section

open Matrix

namespace OpenImage

theorem sec7_symplectic_derivative_proof {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {n : Type*} [Fintype n] [DecidableEq n] (J N : Matrix n n R)
    (h : ∀ x : R, (1 + x • N)ᵀ * J * (1 + x • N) = J) : Nᵀ * J + J * N = 0 := by
  have hp := h 1
  have hn := h (-1)
  rw [one_smul, transpose_add, transpose_one] at hp
  rw [neg_smul, one_smul, ← sub_eq_add_neg, transpose_sub, transpose_one] at hn
  have hd : (Nᵀ * J + J * N) + (Nᵀ * J + J * N) = 0 := by
    calc
      _ = (1 + Nᵀ) * J * (1 + N) - (1 - Nᵀ) * J * (1 - N) := by noncomm_ring
      _ = 0 := by rw [hp, hn, sub_self]
  apply Matrix.ext
  intro i j
  have hij := congrArg (fun A => A i j) hd
  simp only [Matrix.add_apply, Matrix.zero_apply, ← two_mul] at hij
  exact (mul_eq_zero.mp hij).resolve_left (two_ne_zero' R)

theorem sec7_lie_symmetric_proof {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n R) (hJ : Jᵀ = -J) :
    (∀ X : Matrix n n R, Xᵀ * J + J * X = 0 ↔ (J * X)ᵀ = J * X) ∧
      (IsUnit J.det → ∀ S : Matrix n n R, Sᵀ = S → ∃ X : Matrix n n R,
        Xᵀ * J + J * X = 0 ∧ J * X = S) := by
  have he (X : Matrix n n R) : Xᵀ * J + J * X = 0 ↔ (J * X)ᵀ = J * X := by
    rw [transpose_mul, hJ, mul_neg, add_eq_zero_iff_neg_eq]
  refine ⟨he, fun hu S hS => ⟨J⁻¹ * S, ?_, ?_⟩⟩
  · rw [he, mul_nonsing_inv_cancel_left _ _ hu, hS]
  · rw [mul_nonsing_inv_cancel_left _ _ hu]

theorem sec7_quadratic_form_proof {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : Type*} [Fintype n]
    [DecidableEq n] (S : Matrix n n K) (hS : Sᵀ = S) (hS0 : S ≠ 0) :
    ∃ x : n → K, x ⬝ᵥ (S *ᵥ x) ≠ 0 := by
  by_contra! h
  apply hS0
  apply Matrix.ext
  intro i j
  have hij := h (Pi.single i 1 + Pi.single j 1)
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h, h] at hij
  have hs : S j i = S i j := congrArg (fun A => A i j) hS
  simp only [single_dotProduct, mulVec_single_one, col_apply, one_mul, zero_add, add_zero,
    hs, ← two_mul] at hij
  exact (mul_eq_zero.mp hij).resolve_left h2

theorem sec7_interpolation_proof {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h2 : (2 : K) ≠ 0) (f : K → V) (a b c : V) (hf : ∀ t : K, f t = a + t • b + t ^ 2 • c) :
    c = (2 : K)⁻¹ • (f 1 + f (-1) - (2 : K) • f 0) := by
  have hc : f 1 + f (-1) - (2 : K) • f 0 = (2 : K) • c := by
    rw [hf, hf, hf]
    module
  rw [hc, inv_smul_smul₀ h2]

end OpenImage
