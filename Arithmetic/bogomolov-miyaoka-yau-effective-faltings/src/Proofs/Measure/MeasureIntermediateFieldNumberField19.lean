import Proofs.Measure.MeasurableMeasureIntegral49

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs3989

variable {k : Type} [Field k]

theorem of_poly_lem_106 {G : k[X]} (hG : Squarefree G) : Squarefree G.mirror := by
  intro q hq
  have h_step_41509 : G ≠ 0 := hG.ne_zero
  obtain ⟨s, hs⟩ := hq
  have h2 : q.mirror * q.mirror ∣ G := by
    refine ⟨s.mirror, ?_⟩
    rw [← mirror_mul_of_domain, ← mirror_mul_of_domain, ← hs, mirror_mirror]
  have hu := hG _ h2
  have aux_sym_2439 : q ≠ 0 := by
    rintro rfl
    apply h_step_41509
    rw [← mirror_mirror (p := G), hs]
    simp
  have hd : q.natDegree = 0 := by
    rw [← mirror_natDegree]
    exact natDegree_eq_zero_of_isUnit hu
  rw [eq_C_of_natDegree_eq_zero hd]
  refine isUnit_C.mpr (Ne.isUnit ?_)
  intro h0
  apply aux_sym_2439
  rw [eq_C_of_natDegree_eq_zero hd, h0, C_0]

theorem of_poly_lem_244 {G : k[X]} (hG : G.Separable) : G.reverse.Separable := by
  let φ := algebraMap k (AlgebraicClosure k)
  have hm : (G.map φ).Separable := hG.map
  have hsq : Squarefree (G.map φ).mirror := of_poly_lem_106 hm.squarefree
  have hsep : (G.map φ).mirror.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have h_step_28251 : (G.map φ).reverse.Separable :=
    hsep.of_dvd ⟨X ^ (G.map φ).natTrailingDegree, rfl⟩
  have he : (G.map φ).reverse = G.reverse.map φ := by
    rw [reverse, reverse, natDegree_map, reflect_map]
  rw [he] at h_step_28251
  exact (separable_map φ).mp h_step_28251

theorem le_of_poly_lem_83 {G : k[X]} (hG : G.Separable) : G.natTrailingDegree ≤ 1 := by
  by_contra h
  replace h := not_le.mp h
  have hX : X ^ 2 ∣ G := X_pow_dvd_iff.mpr fun d hd =>
    coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd h)
  rw [pow_two] at hX
  exact not_isUnit_X (hG.squarefree X hX)

end AuxNs3989

theorem AuxNs3989 : polyDef := by
  intro k K _ _ _ g G hG
  obtain ⟨_, hsep, aux_sym_8921, _⟩ := hG
  have hR : reflect (2 * g + 2) G = G.reverse := by rw [reverse, aux_sym_8921]
  refine ⟨?_, ?_, ?_⟩
  · rw [hR]; exact AuxNs3989.of_poly_lem_244 hsep
  · rw [hR, reverse_natDegree, aux_sym_8921]
    have := AuxNs3989.le_of_poly_lem_83 hsep
    omega
  · intro x y ⟨aux_sym_6778, hy, hadj⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact aux_sym_6778 (isAlgebraic_zero)
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact aux_sym_6778 (IsAlgebraic.inv_iff.mp h)
    · let _ : Invertible x := invertibleOfNonzero hx0
      have key := eval₂_reflect_mul_pow (algebraMap k K) x (2 * g + 2) G aux_sym_8921.le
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

end aux_sym_5167.aux_sym_7962.AuxNs1254
