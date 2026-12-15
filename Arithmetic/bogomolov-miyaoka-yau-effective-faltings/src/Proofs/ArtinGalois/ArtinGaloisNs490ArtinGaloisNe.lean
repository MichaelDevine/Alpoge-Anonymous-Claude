import Proofs.WittSubspace.ArtinGaloisNs490ArtinGaloisNs20

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace ArtinGaloisNs1804

variable {k : Type} [Field k]

theorem artin_galois_ne_zero_lem_290 {G : k[X]} (hG : Squarefree G) : Squarefree G.mirror := by
  intro q hq
  have h_ne_zero_hyp_1506 : G ≠ 0 := hG.ne_zero
  obtain ⟨s, hs⟩ := hq
  have h2 : q.mirror * q.mirror ∣ G := by
    refine ⟨s.mirror, ?_⟩
    rw [← mirror_mul_of_domain, ← mirror_mul_of_domain, ← hs, mirror_mirror]
  have hu := hG _ h2
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
    rintro rfl
    apply h_ne_zero_hyp_1506
    rw [← mirror_mirror (p := G), hs]
    simp
  have hd : q.natDegree = 0 := by
    rw [← mirror_natDegree]
    exact natDegree_eq_zero_of_isUnit hu
  rw [eq_C_of_natDegree_eq_zero hd]
  refine isUnit_C.mpr (Ne.isUnit ?_)
  intro h0
  apply polynomial_rings_eq_lem_1442
  rw [eq_C_of_natDegree_eq_zero hd, h0, C_0]

theorem separable_eq_lem_20 {G : k[X]} (hG : G.Separable) : G.reverse.Separable := by
  let φ := algebraMap k (AlgebraicClosure k)
  have hm : (G.map φ).Separable := hG.map
  have hsq : Squarefree (G.map φ).mirror := artin_galois_ne_zero_lem_290 hm.squarefree
  have hsep : (G.map φ).mirror.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have h_step_hyp_32032 : (G.map φ).reverse.Separable :=
    hsep.of_dvd ⟨X ^ (G.map φ).natTrailingDegree, rfl⟩
  have he : (G.map φ).reverse = G.reverse.map φ := by
    rw [reverse, reverse, natDegree_map, reflect_map]
  rw [he] at h_step_hyp_32032
  exact (separable_map φ).mp h_step_hyp_32032

theorem artin_galois_le_of_separable_lem {G : k[X]} (hG : G.Separable) : G.natTrailingDegree ≤ 1 := by
  by_contra h
  replace h := not_le.mp h
  have hX : X ^ 2 ∣ G := X_pow_dvd_iff.mpr fun d hd =>
    coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd h)
  rw [pow_two] at hX
  exact not_isUnit_X (hG.squarefree X hX)

end ArtinGaloisNs1804

theorem ArtinGaloisNs1804 : SeparableNatDegStruct := by
  intro k K _ _ _ g G hG
  obtain ⟨_, hsep, IsPolyCoeffNatDegLePred6, _⟩ := hG
  have hR : reflect (2 * g + 2) G = G.reverse := by rw [reverse, IsPolyCoeffNatDegLePred6]
  refine ⟨?_, ?_, ?_⟩
  · rw [hR]; exact ArtinGaloisNs1804.separable_eq_lem_20 hsep
  · rw [hR, reverse_natDegree, IsPolyCoeffNatDegLePred6]
    have := ArtinGaloisNs1804.artin_galois_le_of_separable_lem hsep
    omega
  · intro x y ⟨matrix_linear_mem_lem_1702, hy, hadj⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact matrix_linear_mem_lem_1702 (isAlgebraic_zero)
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact matrix_linear_mem_lem_1702 (IsAlgebraic.inv_iff.mp h)
    · let _ : Invertible x := invertibleOfNonzero hx0
      have key := eval₂_reflect_mul_pow (algebraMap k K) x (2 * g + 2) G IsPolyCoeffNatDegLePred6.le
      rw [invOf_eq_inv] at key
      rw [aeval_def, div_pow, ← pow_mul, hy, aeval_def, ← key]
      rw [show (g + 1) * 2 = 2 * g + 2 by ring]
      field_simp
    · rw [eq_top_iff, ← hadj]
      rw [adjoin_le_iff]
      intro z hz
      rcases hz with h | h <;> rw [h]
      · have : x⁻¹ ∈ adjoin k {x⁻¹, y / x ^ (g + 1)} := subset_adjoin k _ (by simp)
        simpa using inv_mem this
      · have h1 : y / x ^ (g + 1) ∈ adjoin k {x⁻¹, y / x ^ (g + 1)} :=
          subset_adjoin k _ (by simp)
        have h2 : x⁻¹ ∈ adjoin k {x⁻¹, y / x ^ (g + 1)} := subset_adjoin k _ (by simp)
        have h3 := mul_mem h1 (pow_mem (inv_mem h2) (g + 1))
        rw [inv_inv, div_mul_cancel₀ _ (pow_ne_zero _ hx0)] at h3
        exact h3

end Arithmetic2.MilnorWood.ArtinGaloisNs490
