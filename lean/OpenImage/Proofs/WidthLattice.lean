-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpenImage.Defs
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Matrix

namespace OpenImage

open MeasureTheory
open scoped MatrixOrder

theorem sec4_1_cauchy_schwarz_proof {a : ℕ} (Q : Matrix (Fin a) (Fin a) ℝ) (hQ : Q.PosDef)
    (lin u : Fin a → ℝ) :
    (lin ⬝ᵥ u) ^ 2 ≤ (lin ⬝ᵥ (Q⁻¹ *ᵥ lin)) * (u ⬝ᵥ (Q *ᵥ u)) := by
  have h := hQ.star_dotProduct_mulVec_mul_le u (Q⁻¹ *ᵥ lin)
  have hi : Q *ᵥ (Q⁻¹ *ᵥ lin) = lin := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hQ.det_pos.ne'.isUnit, one_mulVec]
  simp only [star_trivial, hi] at h
  rw [pow_two, dotProduct_comm lin u, dotProduct_comm lin (Q⁻¹ *ᵥ lin), mul_comm _ (u ⬝ᵥ (Q *ᵥ u))]
  exact h

theorem sec4_1_quadratic_lower_proof {a : ℕ} (ha : 0 < a) (Q : Matrix (Fin a) (Fin a) ℝ) (hQ : Q.PosDef)
    (lin u : Fin a → ℝ) (d : ℝ) (hd : 0 < d) (hlin : lin ⬝ᵥ (Q⁻¹ *ᵥ lin) ≤ 4 * a / d) :
    d * (lin ⬝ᵥ u) ^ 2 / (4 * a) ≤ u ⬝ᵥ (Q *ᵥ u) := by
  have hu : 0 ≤ u ⬝ᵥ (Q *ᵥ u) := by
    simpa using hQ.posSemidef.dotProduct_mulVec_nonneg u
  have h := (sec4_1_cauchy_schwarz_proof Q hQ lin u).trans (mul_le_mul_of_nonneg_right hlin hu)
  rw [div_mul_eq_mul_div, le_div_iff₀ hd] at h
  rw [div_le_iff₀ (by positivity)]
  linarith

-- Pull the cube back to the standard integer lattice. The determinant normalization
-- keeps its volume equal to 4^a and removes square roots from the comparison.
private lemma cubePoint {a : ℕ} (ha : 0 < a) (B : Matrix (Fin a) (Fin a) ℝ)
    (hdet : |B.det| = 1) :
    ∃ z : Fin a → ℤ, z ≠ 0 ∧ ∀ i, |(B *ᵥ fun j => (z j : ℝ)) i| ≤ 2 := by
  let b := Pi.basisFun ℝ (Fin a)
  let C : Set (Fin a → ℝ) := Set.Icc (fun _ => -2) (fun _ => 2)
  have hc : Convex ℝ (B.toLin' ⁻¹' C) := (convex_Icc _ _).linear_preimage _
  have hs : ∀ x ∈ B.toLin' ⁻¹' C, -x ∈ B.toLin' ⁻¹' C := by
    intro x hx
    change B.toLin' x ∈ C at hx
    rw [Set.mem_preimage, map_neg]
    exact ⟨fun i => neg_le_neg (hx.2 i), fun i => neg_le.mp (hx.1 i)⟩
  have hb : volume (ZSpan.fundamentalDomain b) = 1 := by
    simp [b, ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi, Real.volume_Ico]
  have hn : LinearMap.det B.toLin' ≠ 0 := by
    rw [LinearMap.det_toLin']
    intro h
    simp [h] at hdet
  have hv : volume (B.toLin' ⁻¹' C) = (4 : ENNReal) ^ a := by
    rw [volume.addHaar_preimage_linearMap hn, LinearMap.det_toLin', abs_inv, hdet]
    unfold C
    rw [Real.volume_Icc_pi]
    norm_num
  have hlt : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin a → ℝ) <
      volume (B.toLin' ⁻¹' C) := by
    rw [hb, hv, one_mul, Module.finrank_pi, Fintype.card_fin]
    have hpow : (2 : ℝ) ^ a < 4 ^ a := pow_lt_pow_left₀ (by norm_num) (by norm_num) ha.ne'
    have hvol := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hpow
    norm_num [ENNReal.ofReal_pow] at hvol
    exact hvol
  let : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨x, hx, hmem⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hs hc hlt
  have hx' := (b.mem_span_iff_repr_mem ℤ x.val).mp x.property
  choose z hz using hx'
  have heq : (fun j => (z j : ℝ)) = x.val := by
    funext i
    simpa [b] using hz i
  refine ⟨z, ?_, ?_⟩
  · intro h
    apply hx
    apply Subtype.ext
    rw [← heq, h]
    simp
    rfl
  · rw [heq]
    exact fun i => abs_le.mpr ⟨hmem.1 i, hmem.2 i⟩

theorem sec4_1_short_vector_proof {a : ℕ} (ha : 0 < a) (Q : Matrix (Fin a) (Fin a) ℝ) (hQ : Q.PosDef)
    (d : ℝ) (hd : 0 < d) (hdet : Q.det = d ^ a) :
    ∃ lin : Fin a → ℤ, Finset.univ.gcd lin = 1 ∧
      (fun i => (lin i : ℝ)) ⬝ᵥ (Q⁻¹ *ᵥ (fun i => (lin i : ℝ))) ≤ 4 * a / d := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (hQ.inv.posSemidef.smul hd.le).nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hB
  have hdetB : |B.det| = 1 := by
    have h := congrArg Matrix.det hB
    rw [det_smul, Fintype.card_fin, ← hdet, mul_comm Q.det,
      Q.det_nonsing_inv_mul_det hQ.det_pos.ne'.isUnit,
      det_mul, det_transpose] at h
    nlinarith [sq_abs B.det, abs_nonneg B.det]
  obtain ⟨z, hz, hcube⟩ := cubePoint ha B hdetB
  obtain ⟨lin, hlin, hprim⟩ := Finset.extract_gcd z
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, ha⟩⟩)
  let c := Finset.univ.gcd z
  have hc : c ≠ 0 := by
    intro h
    apply hz
    funext i
    rw [hlin i (Finset.mem_univ i), show Finset.univ.gcd z = 0 from h, zero_mul]
    rfl
  have hc' : 1 ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  let v := fun i => (lin i : ℝ)
  have hzv : (fun j => (z j : ℝ)) = (c : ℝ) • v := by
    funext i
    rw [hlin i (Finset.mem_univ i), Int.cast_mul]
    rfl
  rw [hzv, mulVec_smul] at hcube
  have hsm : ∀ i, (B *ᵥ v) i * (B *ᵥ v) i ≤ (4 : ℝ) := by
    intro i
    have hi := hcube i
    rw [Pi.smul_apply, smul_eq_mul, abs_mul] at hi
    have hle := (le_mul_of_one_le_left (abs_nonneg _) hc').trans hi
    have hsq := sq_le_sq' (abs_le.mp hle).1 (abs_le.mp hle).2
    norm_num [pow_two] at hsq
    exact hsq
  refine ⟨lin, hprim, ?_⟩
  change v ⬝ᵥ (Q⁻¹ *ᵥ v) ≤ _
  rw [le_div_iff₀ hd, mul_comm, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, hB,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  calc
    _ ≤ ∑ _i : Fin a, (4 : ℝ) := Finset.sum_le_sum fun i _ => hsm i
    _ = _ := by simp [mul_comm]

end OpenImage
