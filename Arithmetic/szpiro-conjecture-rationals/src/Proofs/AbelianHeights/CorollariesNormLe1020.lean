module

public import Proofs.AbelianHeights.CorollariesNormIff

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]}

private lemma norm_le_lem_1020 {a b : ℤ_[p]} (h : b ∣ a) : ‖a‖ ≤ ‖b‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one c)

private lemma abelian_heights_prop_lem_416 (hW : IsAbelianHeightsNeZeroPred34 W) :
    IsAbelianHeightsNeZeroPred68 (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) := by
  obtain ⟨h₂, h₄, h₆, hp, h₈⟩ := hW
  simp only [IsAbelianHeightsNeZeroPred68, baseChange, map_b₂, map_b₄, map_b₆, map_b₈]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (PadicInt.isUnit_iff.mp h₂ :)
  · exact norm_le_lem_1020 h₄
  · exact norm_le_lem_1020 h₆
  · exact (PadicInt.norm_lt_one_iff_dvd _).mpr hp
  · exact fun h => h₈ (PadicInt.coe_eq_zero.mp h)

private lemma abelian_heights_eq_lem_452 (R : (W.baseChange ℚ_[p]).toAffine.Point) :
    abelianHeightsDef_714 (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) R =
      max (min ‖R.xRep 0‖ 1) √‖W.b₈‖ := by
  simp [abelianHeightsDef_714, baseChange, map_b₈]

private lemma abelian_heights_mem_lem_16 (h_step_hyp_33510 : IsPrimeNormLtPred2)
    (hW : IsAbelianHeightsNeZeroPred34 W) {R : (W.baseChange ℚ_[p]).toAffine.Point}
    (hR : abelianHeightsDef_714 (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) R = 1) :
    R ∈ nonsingularPoints W := by
  rcases R with _ | ⟨x, y, h⟩
  · exact abelian_heights_mem_lem_132 W
  rw [abelian_heights_iff_lem_34 W h]
  intro hxy
  have hx := h_step_hyp_33510 p W x y hW h.1 hxy
  have hb : √‖W.b₈‖ < 1 :=
    (Real.sqrt_lt' one_pos).mpr <|
      by simpa using (PadicInt.norm_lt_one_iff_dvd _).mpr hW.2.2.2.1
  rw [abelian_heights_eq_lem_452] at hR
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hR
  exact (max_lt ((min_le_left _ _).trans_lt hx) hb).ne hR

open Classical in
theorem abelian_heights_eq_lem_962 : IsAbelianHeightsEqPred620 := by
  intro h_step_hyp_28838 h_step_hyp_33510 p _ W P Q hW
  set v := NormedField.toAbsoluteValue ℚ_[p]
  have core_arithmetic_eq_lem_15176 : IsNonarchimedean v := IsUltrametricDist.norm_add_le_max
  have hl := h_step_hyp_28838 ℚ_[p] v _ core_arithmetic_eq_lem_15176 (abelian_heights_prop_lem_416 hW) P Q _ _ rfl rfl
  have h₈ : 0 < ‖W.b₈‖ := norm_pos_iff.mpr hW.2.2.2.2
  have hr : 0 < √‖W.b₈‖ := Real.sqrt_pos.mpr h₈
  have hpos (R : (W.baseChange ℚ_[p]).toAffine.Point) : 0 < abelianHeightsDef_714 v _ R :=
    hr.trans_le ((le_max_right _ _).trans_eq (abelian_heights_eq_lem_452 R).symm)
  have core_arithmetic_prop_lem_2620 (R : (W.baseChange ℚ_[p]).toAffine.Point) (hR : ‖R.xRep 0‖ ^ 2 ≤ ‖W.b₈‖) :
      abelianHeightsDef_714 v _ R = √‖W.b₈‖ := by
    rw [abelian_heights_eq_lem_452]
    exact max_eq_right ((min_le_left _ _).trans (Real.le_sqrt_of_sq_le hR))
  refine ⟨fun hPQ => ?_, fun hP hQ => ?_⟩
  · have hst : abelianHeightsDef_714 v _ P = abelianHeightsDef_714 v _ Q := by
      rw [abelian_heights_eq_lem_452, abelian_heights_eq_lem_452, hPQ]
    have h1 : (1 : ℝ) ∈ ({abelianHeightsDef_714 v _ (P + Q), abelianHeightsDef_714 v _ (P - Q)} : Multiset ℝ) := by
      rw [hl, hst, min_self, max_self, div_self (hpos Q).ne']
      simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1
    rcases h1 with h1 | h1
    · exact .inr (abelian_heights_mem_lem_16 h_step_hyp_33510 hW h1.symm)
    · exact .inl (abelian_heights_mem_lem_16 h_step_hyp_33510 hW h1.symm)
  · have hb : v (W.baseChange ℚ_[p]).b₈ = ‖W.b₈‖ := by simp [v, baseChange, map_b₈]
    rw [core_arithmetic_prop_lem_2620 P hP, core_arithmetic_prop_lem_2620 Q hQ, hb, min_self, max_self, div_self hr.ne', Real.mul_self_sqrt h₈.le,
      div_self h₈.ne', max_eq_right (PadicInt.norm_le_one _)] at hl
    have h1 : abelianHeightsDef_714 v _ (P - Q) ∈ ({1, 1} : Multiset  ℝ) := by
      rw [← hl]
      simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at h1
    exact abelian_heights_mem_lem_16 h_step_hyp_33510 hW                            h1

end Corollaries
