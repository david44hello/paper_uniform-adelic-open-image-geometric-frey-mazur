-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpenImage.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

open Matrix

namespace OpenImage

theorem sec5_1_tensor_root_proof {F : Type*} [Field F] {k : ℕ} (φ β : Fin k → F) (n c : F)
    (hn : n ≠ 0) (hβ : β ≠ 0) (h : ∀ i j, n * (φ i * φ j) = c * (β i * β j)) :
    ∃ z : F, φ = z • β ∧ n * z ^ 2 = c := by
  obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
    by_contra! hz
    exact hβ (funext hz)
  by_cases hφ : φ i = 0
  · have hc : c = 0 := by
      have hh := h i i
      rw [hφ, zero_mul, mul_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_right (mul_ne_zero hi hi)
    refine ⟨0, ?_, by simp [hc]⟩
    ext j
    have hh := h j j
    rw [hc, zero_mul] at hh
    have hj := (mul_eq_zero.mp hh).resolve_left hn
    simpa using (eq_zero_of_mul_self_eq_zero hj)
  refine ⟨φ i / β i, ?_, ?_⟩
  · funext j
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
    apply mul_left_cancel₀ (mul_ne_zero hn hφ)
    linear_combination β i * h j i - β j * h i i
  · field_simp
    simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using h i i

theorem sec5_1_two_roots_proof {F : Type*} [Field F] (n c z z' : F) (hn : n ≠ 0) (hz : n * z ^ 2 = c)
    (hz' : n * z' ^ 2 = c) : z' = z ∨ z' = -z := by
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hn (hz'.trans hz.symm))

private lemma cast_ne_zero_of_lt {m n : ℕ} (hm : 0 < m) (hlt : m < n) : (m : ZMod n) ≠ 0 :=
  fun h => hlt.not_ge (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff m n).mp h))

theorem sec5_2_unit_multiples_proof (ℓ k : ℕ) [Fact ℓ.Prime] (u : ZMod (ℓ ^ k)) (hu : IsUnit u) :
    (2 ≤ k → 2 * u ≠ 0) ∧ (3 < k → 8 * u ≠ 0) := by
  have hl := (Fact.out : ℓ.Prime).two_le
  have lower (k₀ : ℕ) (hk : k₀ ≤ k) : 2 ^ k₀ ≤ ℓ ^ k :=
    (Nat.pow_le_pow_left hl k₀).trans (Nat.pow_le_pow_right (by omega) hk)
  have hu' (m : ℕ) (hm : 0 < m) (hlt : m < ℓ ^ k) : (m : ZMod (ℓ ^ k)) * u ≠ 0 := by
    intro h
    exact cast_ne_zero_of_lt hm hlt (hu.mul_right_cancel (h.trans (zero_mul u).symm))
  constructor
  · intro hk
    simpa using hu' 2 (by decide) (lt_of_lt_of_le (by decide) (lower 2 hk))
  · intro hk
    simpa using hu' 8 (by decide) (lt_of_lt_of_le (by decide) (lower 4 hk))

theorem sec6_1_square_ne_one_proof (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ s : ZMod p, s ≠ 0 ∧ IsSquare s ∧ s ≠ 1 := by
  have hn : (4 : ZMod p) ≠ 0 := by
    simpa using (cast_ne_zero_of_lt (m := 4) (n := p) (by decide) (by omega))
  have ht : (3 : ZMod p) ≠ 0 := by
    simpa using (cast_ne_zero_of_lt (m := 3) (n := p) (by decide) (by omega))
  refine ⟨4, hn, ⟨2, by norm_num⟩, fun h => ht ?_⟩
  linear_combination h

theorem sec6_1_commutator_proof {G F : Type*} [Group G] [Field F] (u : F → G)
    (hu : ∀ a b, u (a + b) = u a * u b) (c : G) (s : F) (hs : s ≠ 1)
    (hc : ∀ a, c * u a * c⁻¹ = u (s * a)) :
    ∀ b, ∃ x y : G, u b = x * y * x⁻¹ * y⁻¹ := by
  intro b
  let t := b / (s - 1)
  refine ⟨c, u t, ?_⟩
  have ht : b + t = s * t := by
    have h : t * (s - 1) = b := div_mul_cancel₀ b (sub_ne_zero.mpr hs)
    linear_combination -h
  rw [hc, ← ht, hu, mul_inv_cancel_right]

theorem sec6_1_sylow_exponent_proof (d : ℕ) : d * (d + 1) / 2 + d * (d - 1) / 2 = d ^ 2 := by
  cases d with
  | zero => decide
  | succ n =>
    rw [Nat.succ_sub_one]
    obtain ⟨m, hm⟩ := Nat.even_mul_succ_self n
    have h₁ : (n + 1) * n = 2 * m := by rw [mul_comm, hm, two_mul]
    have h₂ : (n + 1) * (n + 1 + 1) = (n + 1) * n + 2 * (n + 1) := by ring
    have h₃ : (n + 1) ^ 2 = (n + 1) * n + (n + 1) := by ring
    omega

theorem sec6_2_commuting_normal_proof {G : Type*} [Group G] [IsSimpleGroup G]
    (hG : ∃ a b : G, a * b ≠ b * a) (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal]
    (hcomm : ∀ x ∈ N₁, ∀ y ∈ N₂, x * y = y * x) : N₁ = ⊥ ∨ N₂ = ⊥ := by
  rcases Subgroup.Normal.eq_bot_or_eq_top N₁ with h₁ | h₁
  · exact Or.inl h₁
  rcases Subgroup.Normal.eq_bot_or_eq_top N₂ with h₂ | h₂
  · exact Or.inr h₂
  obtain ⟨a, b, hab⟩ := hG
  exact (hab (hcomm a (by rw [h₁]; trivial) b (by rw [h₂]; trivial))).elim

theorem sec9_level_proof {M : Type*} [AddCommGroup M] (n m E : ℕ) (hm : 0 < m) (hE : 0 < E)
    (hEn : E < n) (T : (Fin m → ZMod n) ≃+ M) : ∃ x, E • T x ≠ 0 := by
  refine ⟨fun _ => 1, ?_⟩
  rw [← map_nsmul]
  intro h
  have hv := T.injective (h.trans (map_zero T).symm)
  have he := congrFun hv ⟨0, hm⟩
  exact cast_ne_zero_of_lt hE hEn (by simpa [nsmul_eq_mul] using he)

end OpenImage
