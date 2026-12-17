-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpenImage.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

open Matrix

namespace OpenImage

theorem sec1_ratio_bound_proof (b s t : ℕ) (δ : ℝ) (hts : t ≤ s) (hδ : δ * s ≤ t) (hpos : 0 < δ * s) :
    0 < δ ∧ δ ≤ 1 ∧ 0 < t ∧ ((2 * b : ℝ) - 2 + s) / t ≤ (2 * b + 1) / δ ∧
      1 ≤ (2 * (b : ℝ) + 1) / δ := by
  have hd : 0 < δ := pos_of_mul_pos_left hpos (by positivity)
  have hs : (0 : ℝ) < s := pos_of_mul_pos_right hpos hd.le
  have ht : (0 : ℝ) < t := hpos.trans_le hδ
  have hd1 : δ ≤ 1 := by
    apply le_of_mul_le_mul_right _ hs
    rw [one_mul]
    exact hδ.trans (by exact_mod_cast hts)
  have ht' : 0 < t := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t from ht')
  refine ⟨hd, hd1, ht', ?_, ?_⟩
  · rw [div_le_div_iff₀ ht hd]
    linarith [mul_le_mul_of_nonneg_left (hd1.trans ht1) (show 0 ≤ 2 * (b : ℝ) by positivity)]
  · rw [le_div_iff₀ hd]
    linarith [show (0 : ℝ) ≤ b by positivity]

theorem sec3_1_degree_count_proof (d q : ℕ) (hq : 0 < q) :
    (d.factorial * q ^ d) ^ (d + 1) * ((d.factorial * q ^ d) ^ (d + 1)) ^ d = thetaP d q ∧
      (d.factorial * q ^ d) ^ d ≤ (d.factorial * q ^ d) ^ (d + 1) := by
  have hD : 0 < d.factorial * q ^ d := Nat.mul_pos (Nat.factorial_pos d) (pow_pos hq d)
  refine ⟨?_, Nat.pow_le_pow_right hD (by omega)⟩
  unfold thetaP
  rw [← pow_mul, ← pow_add, show d + 1 + (d + 1) * d = (d + 1) ^ 2 by ring]

theorem sec3_3_weighted_count_proof {ι : Type*} (S T : Finset ι) (hTS : T ⊆ S) (ν e : ι → ℝ)
    (L q degf h : ℝ) (hL : 0 < L) (hν0 : ∀ w ∈ S, 0 ≤ ν w)
    (hν : ∀ w ∈ T, L * q * e w / 128 ≤ ν w) (hsum : ∑ w ∈ S, ν w ≤ L / 2 * degf * h) :
    q * ∑ w ∈ T, e w ≤ 64 * degf * h := by
  have hsub : ∑ w ∈ T, ν w ≤ ∑ w ∈ S, ν w :=
    Finset.sum_le_sum_of_subset_of_nonneg hTS fun w hw _ => hν0 w hw
  have htotal := (Finset.sum_le_sum hν).trans (hsub.trans hsum)
  rw [← Finset.sum_div, ← Finset.mul_sum] at htotal
  apply le_of_mul_le_mul_left _ hL
  linarith

theorem sec3_3_rank_one_forms_proof (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (x y : ℝ) :
    x ^ 2 / 2 ≤ m * x ^ 2 ∧ (x - y) ^ 2 / 2 ≤ m * x ^ 2 + n * y ^ 2 ∧
      (x + y) ^ 2 / 2 ≤ m * x ^ 2 + n * y ^ 2 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hx := le_mul_of_one_le_left (sq_nonneg x) hm'
  have hy := le_mul_of_one_le_left (sq_nonneg y) hn'
  refine ⟨?_, ?_, ?_⟩
  · linarith [sq_nonneg x]
  · linarith [sq_nonneg (x + y)]
  · linarith [sq_nonneg (x - y)]

theorem sec4_1_sum_bound_proof {ι : Type*} (V : Finset ι) (dv ν : ι → ℝ) (L degf h g R U t : ℝ)
    (hL : 0 < L) (hdeg : 0 < degf) (hg : 0 < g) (hR : 0 < R) (hU : 0 ≤ U) (ht : 0 ≤ t)
    (hν : ∀ v ∈ V, L * degf * dv v / (64 * g * R ^ 2) ≤ ν v)
    (hsum : ∑ v ∈ V, ν v ≤ L / 2 * degf * h) (hh : h ≤ g * U * t / 2) :
    ∑ v ∈ V, dv v ≤ 32 * g * R ^ 2 * h ∧ ∑ v ∈ V, dv v ≤ 16 * g ^ 2 * R ^ 2 * U * t ∧
      ∑ v ∈ V, dv v ≤ 32 * g ^ 2 * R ^ 2 * U * t := by
  have htotal := (Finset.sum_le_sum hν).trans hsum
  rw [← Finset.sum_div, ← Finset.mul_sum, div_le_iff₀ (by positivity)] at htotal
  have h₁ : ∑ v ∈ V, dv v ≤ 32 * g * R ^ 2 * h := by
    apply le_of_mul_le_mul_left _ (mul_pos hL hdeg)
    linarith
  have h₂ : ∑ v ∈ V, dv v ≤ 16 * g ^ 2 * R ^ 2 * U * t := by
    apply h₁.trans
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 32 * g * R ^ 2 by positivity)]
  refine ⟨h₁, h₂, ?_⟩
  linarith [show 0 ≤ g ^ 2 * R ^ 2 * U * t by positivity]

theorem sec4_1_few_wide_proof {ι : Type*} (V : Finset ι) (dv : ι → ℝ) (C U t D : ℝ)
    (hdv : ∀ v ∈ V, 0 ≤ dv v) (ht : 0 ≤ t) (hD : 8 * C * U ≤ D) (hD0 : 0 < D)
    (hsum : ∑ v ∈ V, dv v ≤ C * U * t) :
    ((V.filter (fun v => D < dv v)).card : ℝ) ≤ t / 8 := by
  let W := V.filter (fun v => D < dv v)
  have h : (W.card : ℝ) * D ≤ C * U * t := calc
    _ = ∑ _v ∈ W, D := by simp
    _ ≤ ∑ v ∈ W, dv v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2.le
    _ ≤ ∑ v ∈ V, dv v := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun v hv _ => hdv v hv
    _ ≤ _ := hsum
  apply le_of_mul_le_mul_right _ hD0
  change (W.card : ℝ) * D ≤ _
  linarith [mul_le_mul_of_nonneg_right hD ht]

theorem sec4_2_weight_half_proof {ι κ : Type*} [DecidableEq κ] (V : Finset ι) (W : ι → Finset κ)
    (e : κ → ℝ) (side : κ → Bool) (j t : ℝ) (hj : 0 ≤ j)
    (hdisj : (V : Set ι).PairwiseDisjoint W) (hW : ∀ v ∈ V, ∑ w ∈ W v, e w = j)
    (hV : 7 * t / 8 ≤ V.card) :
    ∃ b : Bool, 7 * j * t / 16 ≤ ∑ w ∈ (V.biUnion W).filter (fun w => side w = b), e w := by
  have hsum : (Finset.univ : Finset Bool).card • (7 * j * t / 16) ≤
      ∑ w ∈ V.biUnion W, e w := by
    rw [Finset.sum_biUnion hdisj, Finset.sum_congr rfl hW, Finset.sum_const]
    simp only [Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_left hV hj]
  obtain ⟨b, _, hb⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (f := side) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty hsum
  exact ⟨b, hb⟩

theorem sec5_1_width_pigeonhole_proof {ι : Type*} (V : Finset ι) (m n : ι → ℕ) (D : ℕ) (t : ℝ)
    (hD : 0 < D) (hm : ∀ v ∈ V, 1 ≤ m v ∧ m v ≤ D) (hn : ∀ v ∈ V, 1 ≤ n v ∧ n v ≤ D)
    (hV : 3 * t / 4 ≤ V.card) :
    ∃ a b : ℕ, 3 * t / (4 * (D : ℝ) ^ 2) ≤ (V.filter (fun v => m v = a ∧ n v = b)).card := by
  let I := Finset.Icc 1 D
  have hI : I.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hD⟩⟩
  have hmap : ∀ v ∈ V, (m v, n v) ∈ I ×ˢ I := fun v hv =>
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hm v hv), Finset.mem_Icc.mpr (hn v hv)⟩
  have hb : (I ×ˢ I).card • (3 * t / (4 * (D : ℝ) ^ 2)) ≤ (V.card : ℝ) := by
    have hcard : I.card = D := by simp [I, Nat.card_Icc]
    rw [nsmul_eq_mul, Finset.card_product, hcard, Nat.cast_mul]
    apply le_trans _ hV
    exact le_of_eq (by field_simp)
  obtain ⟨⟨a, b⟩, _, h⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (f := fun v => (m v, n v)) hmap (hI.product hI) hb
  exact ⟨a, b, by simpa using h⟩

end OpenImage
