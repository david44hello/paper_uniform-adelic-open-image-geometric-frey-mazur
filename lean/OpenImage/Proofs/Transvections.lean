-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpenImage.Defs
public import Mathlib.LinearAlgebra.Center
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Tactic.Module

@[expose] public section

open Matrix

namespace OpenImage

theorem sec6_1_transvection_moves_proof {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ω : LinearMap.BilinForm K V) (hω : ω.IsAlt) (v w : V) (hvw : ω v w ≠ 0) :
    ∃ a : K, v + a • transvDir ω (w - v) v = w := by
  refine ⟨(ω v w)⁻¹, ?_⟩
  change v + (ω v w)⁻¹ • ω v (w - v) • (w - v) = w
  rw [map_sub, hω.self_eq_zero, sub_zero, inv_smul_smul₀ hvw, add_sub_cancel]

theorem sec6_1_line_scalar_proof {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V) (h : ∀ v : V, ∃ c : K, f v = c • v) : ∃ c : K, f = c • LinearMap.id := by
  refine LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (f := f) ?_
  intro v
  by_cases hv : v = 0
  · simp [hv, linearIndependent_fin2]
  obtain ⟨c, hc⟩ := h v
  exact fun hi => (LinearIndependent.pair_iff' hv).mp hi c hc.symm

theorem sec8_1_bracket_proof {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (x y z : V) :
    transvDir ω x * transvDir ω y - transvDir ω y * transvDir ω x = ω y x • symTensor ω x y ∧
      symTensor ω x y * transvDir ω z - transvDir ω z * symTensor ω x y =
        ω z y • symTensor ω x z + ω z x • symTensor ω y z := by
  constructor
  · apply LinearMap.ext
    intro u
    change ω (ω u y • y) x • x - ω (ω u x • x) y • y =
      ω y x • (ω u x • y + ω u y • x)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← hω.neg_eq y x]
    module
  · apply LinearMap.ext
    intro u
    change (ω (ω u z • z) x • y + ω (ω u z • z) y • x) -
      ω (ω u x • y + ω u y • x) z • z =
      ω z y • (ω u x • z + ω u z • x) + ω z x • (ω u y • z + ω u z • y)
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
      smul_eq_mul, ← hω.neg_eq z y, ← hω.neg_eq z x]
    module

theorem sec9_lattice_contains_proof {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ω : LinearMap.BilinForm R V) (H₀ : R) (L : Submodule R V)
    (hL : ∀ x : V, ∀ u ∈ L, u + H₀ • transvDir ω x u ∈ L) (v : V) (hv : v ∈ L)
    (hspan : Submodule.span R {x : V | IsUnit (ω v x)} = ⊤) :
    ∀ w : V, H₀ • w ∈ L := by
  intro w
  have hw : w ∈ Submodule.span R {x : V | IsUnit (ω v x)} := by rw [hspan]; trivial
  induction hw using Submodule.span_induction with
  | mem x hx =>
    have hsub := L.sub_mem (hL x v hv) hv
    rw [add_sub_cancel_left] at hsub
    change H₀ • ω v x • x ∈ L at hsub
    rw [smul_comm] at hsub
    exact (L.smul_mem_iff_of_isUnit (show IsUnit (ω v x) from hx)).mp hsub
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact L.add_mem hx hy
  | smul r x _ hx => rw [smul_comm]; exact L.smul_mem r hx

theorem sec9_unit_span_proof {R V : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup V] [Module R V]
    (ω : LinearMap.BilinForm R V) (v x₀ : V) (hx₀ : IsUnit (ω v x₀)) :
    Submodule.span R {x : V | IsUnit (ω v x)} = ⊤ := by
  apply top_unique
  intro w _
  have h : IsUnit (ω v w) ∨ IsUnit (ω v (x₀ - w)) :=
    IsLocalRing.isUnit_or_isUnit_of_isUnit_add (by rwa [map_sub, add_sub_cancel])
  rcases h with h | h
  · exact Submodule.subset_span h
  · have hx : x₀ ∈ Submodule.span R {x : V | IsUnit (ω v x)} := Submodule.subset_span hx₀
    simpa using Submodule.sub_mem _ hx (Submodule.subset_span (show x₀ - w ∈
      {x : V | IsUnit (ω v x)} from h))

theorem sec9_commuting_eigen_proof {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ω : LinearMap.BilinForm R V) (S : Module.End R V) (x u : V) (hux : ω u x = 1)
    (hS : S * transvDir ω x = transvDir ω x * S) : S x = ω (S u) x • x := by
  have h := DFunLike.congr_fun hS u
  change S (ω u x • x) = ω (S u) x • x at h
  rwa [hux, one_smul] at h

theorem sec9_scalar_proof {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (S : Module.End R (n → R))
    (h1 : ∀ i, ∃ c : R, S (Pi.single i 1) = c • Pi.single i 1)
    (h2 : ∀ i j, ∃ c : R,
      S (Pi.single i 1 + Pi.single j 1) = c • (Pi.single i 1 + Pi.single j 1)) :
    ∃ c : R, S = c • LinearMap.id := by
  choose c hc using h1
  obtain ⟨j⟩ := ‹Nonempty n›
  refine ⟨c j, (Pi.basisFun R n).ext fun i => ?_⟩
  have he : c i = c j := by
    by_cases hij : i = j
    · rw [hij]
    obtain ⟨b, hb⟩ := h2 i j
    rw [map_add, hc, hc, smul_add] at hb
    have hi : c i = b := by
      simpa [Pi.single_eq_of_ne hij] using congrFun hb i
    have hj : c j = b := by
      simpa [Pi.single_eq_of_ne (Ne.symm hij)] using congrFun hb j
    exact hi.trans hj.symm
  simpa [Pi.basisFun_apply, he] using hc i

theorem sec9_kill_proof {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] (ω : LinearMap.BilinForm R V) (T : V →ₗ[R] W)
    (hT : ∀ x : V, T ∘ₗ transvDir ω x = 0)
    (hspan : Submodule.span R {x : V | ∃ u, ω u x = 1} = ⊤) : T = 0 := by
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← hspan, Submodule.span_le]
  rintro x ⟨u, hu⟩
  have h := DFunLike.congr_fun (hT x) u
  change T (ω u x • x) = 0 at h
  rw [hu, one_smul] at h
  exact h

-- A perfect pairing supplies a test vector for any coordinate equal to one.
private theorem transv_coordinate {R : Type*} [CommRing R] {n : Type*}
    (ω : LinearMap.BilinForm R (n → R)) (hω : Function.Surjective ω)
    (x : n → R) (i : n) (hi : x i = 1) : ∃ u, ω u x = 1 := by
  obtain ⟨u, hu⟩ := hω (LinearMap.proj i)
  exact ⟨u, by rw [hu]; exact hi⟩

theorem sec9_supported_scalar_proof {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (ω : LinearMap.BilinForm R (n → R)) (hω : Function.Surjective ω) (H₀ : R)
    (S : Module.End R (n → R))
    (hS : ∀ x u, S (u + H₀ • transvDir ω x u) = S u + H₀ • transvDir ω x (S u)) :
    ∃ c : R, H₀ • S = c • LinearMap.id := by
  have hline (x : n → R) (i : n) (hi : x i = 1) : ∃ c : R, (H₀ • S) x = c • x := by
    obtain ⟨u, hu⟩ := transv_coordinate ω hω x i hi
    have h := hS x u
    rw [map_add, map_smul, add_right_inj] at h
    change H₀ • S (ω u x • x) = H₀ • ω (S u) x • x at h
    rw [hu, one_smul, smul_smul] at h
    exact ⟨_, h⟩
  cases isEmpty_or_nonempty n with
  | inl hempty =>
    exact ⟨0, LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  | inr hne =>
    apply sec9_scalar_proof (H₀ • S)
    · exact fun i => hline _ i (Pi.single_eq_same _ _)
    · intro i j
      by_cases hij : i = j
      · subst j
        obtain ⟨c, hc⟩ := hline (Pi.single i 1) i (Pi.single_eq_same _ _)
        exact ⟨c, by rw [map_add, hc, smul_add]⟩
      · exact hline _ i (by simp [Pi.single_eq_of_ne hij])

theorem sec9_supported_zero_proof {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    {n : Type*} [Fintype n] [DecidableEq n]
    (ω : LinearMap.BilinForm R (n → R)) (hω : Function.Surjective ω) (H₀ : R)
    (T : (n → R) →ₗ[R] W) (hT : ∀ x u, T (u + H₀ • transvDir ω x u) = T u) :
    H₀ • T = 0 := by
  apply (Pi.basisFun R n).ext
  intro i
  let x : n → R := Pi.single i 1
  obtain ⟨u, hu⟩ := transv_coordinate ω hω x i (Pi.single_eq_same _ _)
  have h := hT x u
  rw [map_add, map_smul, add_eq_left] at h
  change H₀ • T (ω u x • x) = 0 at h
  rw [hu, one_smul] at h
  simpa [Pi.basisFun_apply, x] using h

end OpenImage
