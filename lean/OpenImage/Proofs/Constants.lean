-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpenImage.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Nat.Log

@[expose] public section

open Matrix

namespace OpenImage

private lemma order_lower {g : ℕ} (hg : 1 ≤ g) {U : ℝ} (hU : 1 ≤ U) :
    1 ≤ (constD g U : ℝ) ∧
    1024 * (g : ℝ) * U * (constD g U : ℝ) ^ 2 ≤ (orderQ g U : ℝ) := by
  have hg0 : 0 < g := hg
  have hU0 : 0 < U := by linarith
  have hC : 0 < constC g := by unfold constC levelR; positivity
  constructor
  · have hone : 1 ≤ constD g U :=
      Nat.ceil_pos.mpr (by positivity : 0 < 8 * (constC g : ℝ) * U)
    exact_mod_cast hone
  · unfold orderQ
    push_cast
    linarith only [Nat.le_ceil (256 * (g : ℝ) * U * (constD g U : ℝ) ^ 2)]

theorem sec4_2_contradiction_proof (g : ℕ) (hg : 1 ≤ g) (U j t : ℝ) (hU : 1 ≤ U) (hj : 0 < j)
    (ht : 0 < t) :
    ¬ ((orderQ g U : ℝ) * (7 * j * t / 16) ≤ 32 * j * g * U * t) := by
  obtain ⟨hD, hq⟩ := order_lower hg hU
  have hg0 : 0 < g := hg
  have hU0 : 0 < U := by linarith
  have hq' : 1024 * (g : ℝ) * U ≤ orderQ g U :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hD)).trans hq
  apply not_le_of_gt
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hq' (by positivity))
  linarith only [show 0 < j * (g : ℝ) * U * t by positivity]

theorem sec5_1_contradiction_proof (g : ℕ) (hg : 1 ≤ g) (U j t : ℝ) (hU : 1 ≤ U) (hj : 0 < j)
    (ht : 0 < t) :
    ¬ ((orderQ g U : ℝ) * (3 * j * t / (4 * (constD g U : ℝ) ^ 2)) ≤ 64 * j * g * U * t) := by
  obtain ⟨hD, hq⟩ := order_lower hg hU
  have hD0 : 0 < (constD g U : ℝ) := by linarith
  have hg0 : 0 < g := hg
  have hU0 : 0 < U := by linarith
  apply not_le_of_gt
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hq (by positivity))
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
  linarith only [show 0 < j * (g : ℝ) * U * t * (constD g U : ℝ) ^ 2 by positivity]

theorem sec4_2_exponent_proof (ℓ k J D P : ℕ) (hℓ : 2 ≤ ℓ) (hJD : 1 ≤ J * D)
    (hc : ℓ ^ ((k - Nat.log ℓ (J * D) + 1) / 2) ≤ P) :
    ℓ ^ k ≤ J * D * P ^ 2 ∧ ℓ ^ (k - (k + 1) / 2) ≤ J * D * P := by
  let r := Nat.log ℓ (J * D)
  let c := (k - r + 1) / 2
  have hl : 0 < ℓ := by omega
  have hr : ℓ ^ r ≤ J * D := Nat.pow_log_le_self _ (by omega)
  constructor
  · calc
      _ ≤ ℓ ^ (r + c * 2) := Nat.pow_le_pow_right hl (by unfold c; omega)
      _ = ℓ ^ r * (ℓ ^ c) ^ 2 := by rw [pow_add, pow_mul]
      _ ≤ _ := Nat.mul_le_mul hr (Nat.pow_le_pow_left hc _)
  · calc
      _ ≤ ℓ ^ (r + c) := Nat.pow_le_pow_right hl (by unfold c; omega)
      _ = ℓ ^ r * ℓ ^ c := pow_add _ _ _
      _ ≤ _ := Nat.mul_le_mul hr hc

theorem sec8_3_growth_proof (g : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ U : ℝ, 1 ≤ U →
      (constD g U : ℝ) ≤ K * U ∧ (orderQ g U : ℝ) ≤ K * U ^ 3 := by
  let A : ℝ := 8 * (constC g : ℝ) + 1
  let B : ℝ := 4 * (256 * (g : ℝ) * A ^ 2 + 1)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨A + B, by positivity, fun U hU => ?_⟩
  have hU0 : 0 < U := by linarith
  have hD : (constD g U : ℝ) ≤ A * U := by
    unfold constD A
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * (constC g : ℝ) * U)]
  constructor
  · exact hD.trans (mul_le_mul_of_nonneg_right (by linarith) hU0.le)
  · unfold orderQ
    push_cast
    calc
      _ ≤ 4 * (256 * (g : ℝ) * U * (constD g U : ℝ) ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le (by norm_num)
      _ ≤ 4 * (256 * (g : ℝ) * U * (A * U) ^ 2 + U ^ 3) := by
        have hu := one_le_pow₀ hU (n := 3)
        gcongr
      _ = B * U ^ 3 := by unfold B; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem sec8_3_prime_bound_proof (g : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ U : ℝ, 1 ≤ U →
      (primeBound g U : ℝ) ≤ K * U ^ (6 * g * (2 * g + 1) ^ 2) := by
  by_cases hz : g = 0
  · subst g
    refine ⟨3, by norm_num, fun U _ => ?_⟩
    norm_num [primeBound, thetaP]
  obtain ⟨A, hA, hgrowth⟩ := sec8_3_growth_proof g
  let C : ℝ := (((2 * g).factorial : ℝ) * A ^ (2 * g)) ^ ((2 * g + 1) ^ 2)
  have hC : 0 < C := by unfold C; positivity
  let K : ℝ := 3 + g * A + A ^ g + C
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, fun U hU => ?_⟩
  obtain ⟨hD, hq⟩ := hgrowth U hU
  have hU0 : 0 < U := by linarith
  let e := 6 * g * (2 * g + 1) ^ 2
  have hge : g ≤ e := by
    have he : 1 ≤ (2 * g + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact (show g ≤ 6 * g by omega).trans (Nat.le_mul_of_pos_right _ he)
  have h1 : 1 ≤ e := le_trans (by omega : 1 ≤ g) hge
  have hAg : 0 ≤ A ^ g := by positivity
  have hgA : 0 ≤ g * A := by positivity
  unfold primeBound thetaP
  push_cast
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · exact le_trans (show 3 ≤ K by unfold K; linarith)
      (le_mul_of_one_le_right hK.le (one_le_pow₀ hU))
  · calc
      _ ≤ (g : ℝ) * (A * U) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = (g * A) * U ^ 1 := by ring
      _ ≤ K * U ^ e := mul_le_mul (by unfold K; linarith)
        (pow_le_pow_right₀ hU h1) (by positivity) hK.le
  · calc
      _ ≤ (A * U) ^ g := pow_le_pow_left₀ (by positivity) hD _
      _ = A ^ g * U ^ g := mul_pow _ _ _
      _ ≤ K * U ^ e := mul_le_mul (by unfold K; linarith)
        (pow_le_pow_right₀ hU hge) (by positivity) hK.le
  · calc
      _ ≤ (((2 * g).factorial : ℝ) * (A * U ^ 3) ^ (2 * g)) ^ ((2 * g + 1) ^ 2) := by gcongr
      _ = C * U ^ e := by
        unfold C e
        rw [mul_pow A, ← pow_mul, ← mul_assoc, mul_pow, ← pow_mul]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold K; linarith) (by positivity)

end OpenImage
