module
public import Proofs.ArtinGalois.LiftArtinGaloisNs2676

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.Lift
open scoped NNReal

variable {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F]

private lemma matrix_linear_iff_lem_198 {s : ArtinGaloisDefsNs6} {v : Valuation F ℝ≥0} (core_arithmetic_eq_lem_15176 : CoreArithmeticNs1794 s v) (x : F) :
    ∃ a : ArtinGaloisStruct462, s.v a = v x ∧ (a = 0 ↔ x = 0) := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx], by simp [hx]⟩
  obtain ⟨K, π, hS, -, nat_deg_lt_fld_2, -, hK⟩ := core_arithmetic_eq_lem_15176.level {x}
  obtain ⟨n, hn⟩ := hK x (hS (by simp)) hx
  exact ⟨π ^ n, by rw [map_zpow₀, hn], ⟨fun h => absurd h (zpow_ne_zero n nat_deg_lt_fld_2), fun h => absurd h hx⟩⟩

private lemma matrix_linear_le_lem_1486 {s : ArtinGaloisDefsNs6} {v : Valuation F ℝ≥0} (core_arithmetic_eq_lem_15176 : CoreArithmeticNs1794 s v) {c e : ArtinGaloisStruct462} (hc : s.v c ≤ 1)
    (he : s.v e ≤ 1) {x : F} (hx : v (x - algebraMap ArtinGaloisStruct462 F e) ≤ s.v c) : v x ≤ 1 := by
  have : x = (x - algebraMap ArtinGaloisStruct462 F e) + algebraMap ArtinGaloisStruct462 F e := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le (hx.trans hc) (by rw [core_arithmetic_eq_lem_15176.const]; exact he))

private lemma artin_galois_eq_lem_7778 {x y : ℝ≥0} (hx : x ≤ 1) (hy : y ≤ 1) (h : x * y = 1) : x = 1 := by
  refine le_antisymm hx ?_
  by_contra hlt
  push_neg at hlt
  have : x * y ≤ x := mul_le_of_le_one_right (by positivity) hy
  rw [h] at this
  exact absurd (this.trans_lt hlt) (lt_irrefl 1)

public theorem matrix_linear_eq_lem_4450 : IsArtinGaloisExistsPred500 := by
  classical
  intro h_step_hyp_48964 _ h_step_hyp_56438 F _ _ s v g T ψ f c r hT hψ hf hr hc hc1
  have hP := hT.place
  have h_ne_zero_hyp_1368 : ∀ x : ArtinGaloisStruct462, x ≠ 0 → algebraMap ArtinGaloisStruct462 F x ≠ 0 := fun x hx => (map_ne_zero (algebraMap ArtinGaloisStruct462 F)).2 hx
  obtain ⟨a, ha, ha0⟩ := matrix_linear_iff_lem_198 hP ψ
  have h_ne_zero_hyp_982 : a ≠ 0 := fun h => hψ (ha0.1 h)
  obtain ⟨b, hb, polynomial_rings_eq_lem_496⟩ := matrix_linear_iff_lem_198 hP (f - 1)
  obtain ⟨u, hwu, hu⟩ : ∃ u, f - 1 = algebraMap ArtinGaloisStruct462 F b * u ∧ v u ≤ 1 := by
    by_cases h : b = 0
    · exact ⟨0, by simp [polynomial_rings_eq_lem_496.1 h], by simp⟩
    refine ⟨(f - 1) / algebraMap ArtinGaloisStruct462 F b, by rw [mul_div_cancel₀ _ (h_ne_zero_hyp_1368 b h)], ?_⟩
    rw [map_div₀, hP.const, hb]
    exact div_self_le_one _
  have h_step_hyp_18654 : v (ψ / algebraMap ArtinGaloisStruct462 F a) ≤ 1 := by
    rw [map_div₀, hP.const, ha]; exact div_self_le_one _
  have h_mem_hyp_4276 : v (algebraMap ArtinGaloisStruct462 F a / ψ) ≤ 1 := by
    rw [map_div₀, hP.const, ha]; exact div_self_le_one _
  obtain ⟨v', t, hv', hfr, hS⟩ := h_step_hyp_56438 F s v g T {u, ψ / algebraMap ArtinGaloisStruct462 F a, algebraMap ArtinGaloisStruct462 F a / ψ} c hT
    (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption) hc hc1
  obtain ⟨artinGaloisDef_260, h_step_hyp_33414, hau⟩ := hS u (by simp)
  obtain ⟨a1, h_step_hyp_14364, polynomial_rings_lt_lem_106⟩ := hS (ψ / algebraMap ArtinGaloisStruct462 F a) (by simp)
  obtain ⟨a2, h_step_hyp_34064, matrix_linear_eq_lem_2406⟩ := hS (algebraMap ArtinGaloisStruct462 F a / ψ) (by simp)
  have h1 := matrix_linear_le_lem_1486 hv' hc1.le h_step_hyp_14364 polynomial_rings_lt_lem_106
  have h2 := matrix_linear_le_lem_1486 hv' hc1.le h_step_hyp_34064 matrix_linear_eq_lem_2406
  have mvpoly_poly_tot_deg_le_lem_206 : v' (ψ / algebraMap ArtinGaloisStruct462 F a) * v' (algebraMap ArtinGaloisStruct462 F a / ψ) = 1 := by
    rw [← map_mul, show ψ / algebraMap ArtinGaloisStruct462 F a * (algebraMap ArtinGaloisStruct462 F a / ψ) = 1 by
      field_simp [h_ne_zero_hyp_1368 a h_ne_zero_hyp_982, hψ], map_one]
  have hψ' : v' ψ = v ψ := by
    have h3 := artin_galois_eq_lem_7778 h1 h2 mvpoly_poly_tot_deg_le_lem_206
    rw [map_div₀, hv'.const, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 h_ne_zero_hyp_982)] at h3
    rw [h3, ha]
  have h_step_hyp_52512 : s.v (b * artinGaloisDef_260) ≤ r := by
    rw [map_mul, hb]
    exact (mul_le_of_le_one_right (by positivity) h_step_hyp_33414 : v (f - 1) * s.v artinGaloisDef_260 ≤ v (f - 1)).trans hf
  have hunit : s.v (1 + b * artinGaloisDef_260) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left, map_one]
    rw [map_one]; exact h_step_hyp_52512.trans_lt hr
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (1 + b * artinGaloisDef_260) s.prime.pos
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rintro rfl
    rw [zero_pow s.prime.ne_zero] at hk
    rw [← hk, map_zero] at hunit
    exact zero_ne_one hunit
  have hK0 : (1 + b * artinGaloisDef_260) ≠ 0 := by rw [← hk]; exact pow_ne_zero _ core_arithmetic_exists_lem_758
  refine ⟨v', _, k, hv', hfr, ?_, hψ', core_arithmetic_exists_lem_758, ?_⟩
  · have key := (h_step_hyp_48964 ArtinGaloisStruct462 F g (fun i => (T i - algebraMap ArtinGaloisStruct462 F (t i)) / algebraMap ArtinGaloisStruct462 F c)).1 ψ T
      (Matrix.diagonal fun _ => algebraMap ArtinGaloisStruct462 F c) (by
        intro i
        simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        have hTi : T i = c • ((T i - algebraMap ArtinGaloisStruct462 F (t i)) / algebraMap ArtinGaloisStruct462 F c) + algebraMap ArtinGaloisStruct462 F (t i) := by
          rw [Algebra.smul_def]; field_simp [h_ne_zero_hyp_1368 c hc]; ring
        conv_lhs => rw [hTi]
        rw [map_add, Derivation.map_algebraMap, add_zero, Derivation.map_smul, algebraMap_smul])
    rw [key, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have hf' : f = 1 + algebraMap ArtinGaloisStruct462 F b * u := by linear_combination hwu
    have h_eq_hyp_3408 : algebraMap ArtinGaloisStruct462 F k ^ s.p = algebraMap ArtinGaloisStruct462 F (1 + b * artinGaloisDef_260) := by rw [← map_pow, hk]
    have hK : algebraMap ArtinGaloisStruct462 F (1 + b * artinGaloisDef_260) ≠ 0 := h_ne_zero_hyp_1368 _ hK0
    have : f / algebraMap ArtinGaloisStruct462 F k ^ s.p - 1 =
        algebraMap ArtinGaloisStruct462 F b * (u - algebraMap ArtinGaloisStruct462 F artinGaloisDef_260) / algebraMap ArtinGaloisStruct462 F (1 + b * artinGaloisDef_260) := by
      rw [h_eq_hyp_3408, hf']
      rw [map_add, map_one, map_mul] at hK ⊢
      field_simp
      ring
    rw [this, map_div₀, map_mul, hv'.const, hv'.const,   hunit, div_one, hb]
    exact mul_le_mul' hf hau

end Arithmetic2.AbelianHeights.Dual.Lift
