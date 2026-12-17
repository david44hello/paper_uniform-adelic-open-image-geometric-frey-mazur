-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpenImage.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Matrix

namespace OpenImage

private lemma oddCastAbs {n : ℤ} (hn : Odd n) : (1 : ℝ) ≤ |(n : ℝ)| := by
  have h : n ≠ 0 := by obtain ⟨k, hk⟩ := hn; omega
  exact_mod_cast Int.one_le_abs h

private lemma halfShift {x y : ℝ} {n : ℤ} (hn : Odd n) (h : 2 * (y - x) = n)
    (hx : ¬ 1 / 4 ≤ distZ x) : 1 / 4 ≤ distZ y := by
  have hodd := oddCastAbs (hn.sub_even (even_two_mul (round y - round x)))
  push_cast at hodd
  rw [← h] at hodd
  have hbound := abs_sub_le (y - (round y : ℝ)) 0 (x - (round x : ℝ))
  rw [sub_zero, zero_sub, abs_neg] at hbound
  rw [show 2 * (y - x) - 2 * (↑(round y) - ↑(round x)) =
    2 * ((y - ↑(round y)) - (x - ↑(round x))) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    at hodd
  unfold distZ at *
  linarith

-- An odd coordinate suffices. Translation by half a period in that coordinate
-- injects the rows closer than 1/4 to an integer into the remaining rows.
theorem sec3_3_half_rows_proof (d q : ℕ) (lin : Fin d → ℤ) (hprim : Finset.univ.gcd lin = 1)
    (hq : 0 < q) (h4 : 4 ∣ q) :
    q ^ d ≤ 2 * (Finset.univ.filter (fun a : Fin d → Fin q =>
      1 / 4 ≤ distZ (((∑ i, lin i * ((a i : ℕ) : ℤ) : ℤ) : ℝ) / (q : ℝ)))).card := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨i, hi⟩ : ∃ i, Odd (lin i) := by
    by_contra! he
    have h : (2 : ℤ) ∣ Finset.univ.gcd lin :=
      Finset.dvd_gcd (fun j _ => even_iff_two_dvd.mp (Int.not_odd_iff_even.mp (he j)))
    rw [hprim] at h
    norm_num at h
  let half : Fin q := ⟨q / 2, by omega⟩
  let shift : Fin d → Fin q := Pi.single i half
  let S := fun a : Fin d → Fin q => ∑ j, lin j * ((a j : ℕ) : ℤ)
  let P := fun a => 1 / 4 ≤ distZ ((S a : ℝ) / (q : ℝ))
  have hstep (a : Fin d → Fin q) :
      ∃ n : ℤ, Odd n ∧ 2 * (S (a + shift) - S a) = n * (q : ℤ) := by
    unfold S
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [Pi.add_apply, show shift i = half from Pi.single_eq_same _ _, Fin.val_add_eq_ite]
      have hv : half.val = q / 2 := rfl
      split
      · refine ⟨-lin i, hi.neg, ?_⟩
        rw [← mul_sub, mul_left_comm, show 2 * (((((a i).val + half.val - q : ℕ) : ℤ)) -
          ↑(a i).val) = -(q : ℤ) by omega]
        ring
      · refine ⟨lin i, hi, ?_⟩
        rw [← mul_sub, mul_left_comm, show 2 * (((((a i).val + half.val : ℕ) : ℤ)) -
          ↑(a i).val) = (q : ℤ) by omega]
    · intro j _ hji
      simp [shift, Pi.single_eq_of_ne hji]
    · simp
  have hc : (Finset.univ.filter fun a => ¬P a).card ≤ (Finset.univ.filter P).card := by
    refine Finset.card_le_card_of_injOn (fun a => a + shift) ?_ (fun _ _ _ _ h => add_right_cancel h)
    intro a ha
    obtain ⟨n, hn, he⟩ := hstep a
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, halfShift hn ?_ (Finset.mem_filter.mp ha).2⟩
    change 2 * (↑(S (a + shift)) / (q : ℝ) - ↑(S a) / (q : ℝ)) = ↑n
    rw [← sub_div, ← mul_div_assoc, div_eq_iff (by positivity)]
    exact_mod_cast he
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard
  change q ^ d ≤ 2 * (Finset.univ.filter P).card
  omega

theorem sec3_3_entry_order_proof (q e Mu y : ℝ) (k : ℤ) (hq : 0 ≤ q) (he : 0 ≤ e)
    (hM : (y + k) ^ 2 / 2 ≤ Mu) (hy : 1 / 4 ≤ distZ y) :
    q * e / 64 ≤ q * e / 2 * Mu := by
  have ha : 1 / 4 ≤ |y + k| := by
    simpa [sub_neg_eq_add] using hy.trans (round_le y (-k))
  have hsq := pow_le_pow_left₀ (by norm_num) ha 2
  rw [sq_abs] at hsq
  have hsmall : 1 / 32 ≤ Mu := by linarith
  linarith [mul_le_mul_of_nonneg_left hsmall (mul_nonneg hq he)]

theorem sec4_1_odd_distance_proof (R n m : ℤ) (hR : Odd R) (hR0 : 0 < R) (hn : Odd n) :
    1 / (4 * (R : ℝ)) ≤ distZ ((n : ℝ) / 4 + (m : ℝ) / R) := by
  let x := (n : ℝ) / 4 + (m : ℝ) / R
  have hodd : Odd (n * R + 4 * m - 4 * R * round x) := by
    apply Odd.sub_even
    · exact (hn.mul hR).add_even ⟨2 * m, by ring⟩
    · exact ⟨2 * R * round x, by ring⟩
  have h := oddCastAbs hodd
  push_cast at h
  have hpos : (0 : ℝ) < R := by exact_mod_cast hR0
  have he : (n : ℝ) * R + 4 * m - 4 * R * ↑(round x) = (x - ↑(round x)) * (4 * R) := by
    unfold x
    field_simp
  rw [he, abs_mul, abs_of_pos (show (0 : ℝ) < 4 * R by positivity)] at h
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * R)).mpr h

end OpenImage
