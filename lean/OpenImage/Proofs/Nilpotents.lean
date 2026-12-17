-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpenImage.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.NoncommRing

@[expose] public section

open Matrix

namespace OpenImage

private lemma conj_square {R : Type*} [Ring R] (A B X : R) (hA : A ^ 2 = 0) (hB : B ^ 2 = 0) :
    conjStep A B (conjStep A B X) = -(2 * (B * X * A)) := by
  have hBB (y : R) : B * (B * y) = 0 := by rw [← mul_assoc, ← pow_two, hB, zero_mul]
  rw [pow_two] at hA
  simp only [conjStep, sub_mul, mul_sub, mul_add, add_mul, one_mul, mul_one, mul_assoc, hA, hBB,
    mul_zero, zero_mul]
  noncomm_ring

theorem sec5_2_cube_zero_proof {R : Type*} [Ring R] (A B X : R) (hA : A ^ 2 = 0) (hB : B ^ 2 = 0) :
    conjStep A B (conjStep A B (conjStep A B X)) = 0 := by
  rw [conj_square A B X hA hB]
  have hl : B * (B * X * A) = 0 := by rw [← mul_assoc, ← mul_assoc, ← pow_two, hB, zero_mul, zero_mul]
  have hr : B * X * A * A = 0 := by rw [mul_assoc, ← pow_two, hA, mul_zero]
  simp only [conjStep, two_mul, mul_neg, neg_mul, sub_mul, mul_add, add_mul, hl, hr, one_mul,
    mul_one]
  noncomm_ring

theorem sec5_2_eight_proof {R : Type*} [Ring R] (A B F : R) (hA : A ^ 2 = 0) (hB : B ^ 2 = 0)
    (hF : (1 + B) * F = -(F * (1 + A))) : 8 * F = 0 := by
  have hi : (1 - B) * (1 + B) = 1 := by
    rw [show (1 - B) * (1 + B) = 1 - B ^ 2 by noncomm_ring, hB, sub_zero]
  have hf : conjStep A B F = -(F + F) := by
    rw [conjStep, mul_assoc, show F * (1 + A) = -((1 + B) * F) by rw [hF, neg_neg],
      mul_neg, ← mul_assoc, hi, one_mul]
    noncomm_ring
  have hlin (X : R) : conjStep A B (-(X + X)) = -(conjStep A B X + conjStep A B X) := by
    unfold conjStep
    noncomm_ring
  have h := sec5_2_cube_zero_proof A B F hA hB
  rw [hf, hlin, hf, hlin, hlin, hf] at h
  apply neg_eq_zero.mp
  convert h using 1
  noncomm_ring

theorem sec8_2_ad_square_proof {R : Type*} [Ring R] (N Z : R) (hN : N ^ 2 = 0) :
    adStep N (adStep N Z) = -(2 * (N * Z * N)) := by
  have hNN (y : R) : N * (N * y) = 0 := by rw [← mul_assoc, ← pow_two, hN, zero_mul]
  rw [pow_two] at hN
  simp only [adStep, sub_mul, mul_sub, mul_add, add_mul, one_mul, mul_one, mul_assoc, hN, hNN,
    mul_zero, zero_mul]
  noncomm_ring

theorem sec7_binomial_proof {R : Type*} [Ring R] (N : R) (hN : N ^ 2 = 0) (n : ℕ) :
    (1 + N) ^ n = 1 + (n : R) * N := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, mul_add ((n : R) * N), mul_one,
      mul_assoc, ← pow_two, hN, mul_zero]
    noncomm_ring

theorem sec7_1_depth_proof (k a : ℕ) (hk : 2 * a + 1 ≤ k) : k + 1 ≤ 2 * (k - a) := by
  omega

theorem sec7_1_product_proof {R : Type*} [Ring R] (ϖ : R) (hϖ : ∀ y : R, ϖ * y = y * ϖ) (m k : ℕ)
    (hmk : k + 1 ≤ 2 * m) (hk : ϖ ^ (k + 1) = 0) (Y : List R) :
    (Y.map (fun y => 1 + ϖ ^ m * y)).prod = 1 + ϖ ^ m * Y.sum := by
  have hz : ϖ ^ m * ϖ ^ m = 0 := by
    rw [← pow_add, ← two_mul]
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hmk
    rw [hc, pow_add, hk, zero_mul]
  have hc (y : R) : y * ϖ ^ m = ϖ ^ m * y :=
    ((show Commute ϖ y from hϖ y).pow_left m).symm.eq
  induction Y with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons, List.prod_cons, List.sum_cons, ih, add_mul, one_mul,
      mul_add (ϖ ^ m * y), mul_one, ← mul_assoc _ _ ys.sum, mul_assoc _ y, hc,
      ← mul_assoc, hz, zero_mul, zero_mul]
    noncomm_ring

end OpenImage
