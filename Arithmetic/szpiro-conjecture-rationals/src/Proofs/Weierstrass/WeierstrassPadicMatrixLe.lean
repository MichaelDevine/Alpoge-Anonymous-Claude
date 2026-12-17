module

public import Proofs.Weierstrass.WeierstrassPrimeNorm

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]}

private lemma norm_le_lem_263 {a b : ℤ_[p]} (h : b ∣ a) : ‖a‖ ≤ ‖b‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one c)

private lemma norm_lem_17 (hW : weierstrassDef_21 W) :
    weierstrassDef_52 (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) := by
  obtain ⟨h₂, h₄, h₆, hp, h₈⟩ := hW
  simp only [weierstrassDef_52, baseChange, map_b₂, map_b₄, map_b₆, map_b₈]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (PadicInt.isUnit_iff.mp h₂ :)
  · exact norm_le_lem_263 h₄
  · exact norm_le_lem_263 h₆
  · exact (PadicInt.norm_lt_one_iff_dvd _).mpr hp
  · exact fun h => h₈ (PadicInt.coe_eq_zero.mp h)

private lemma aux_sym_1760 (R : (W.baseChange ℚ_[p]).toAffine.Point) :
    aux_sym_9238 (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) R =
      max (min ‖R.xRep 0‖ 1) √‖W.b₈‖ := by
  simp [aux_sym_9238, baseChange, map_b₈]

private lemma mem_of_norm_lem (h_step_29503 : weierstrassPrimeNormDef_4)
    (hW : weierstrassDef_21 W) {R : (W.baseChange ℚ_[p]).toAffine.Point}
    (hR : aux_sym_9238 (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) R = 1) :
    R ∈ nonsingularPoints_2 W := by
  rcases R with _ | ⟨x, y, h⟩
  · exact mem_of_weierstrass_lem_2 W
  rw [iff_of_weierstrass_lem_3 W h]
  intro hxy
  have hx := h_step_29503 p W x y hW h.1 hxy
  have hb : √‖W.b₈‖ < 1 :=
    (Real.sqrt_lt' one_pos).mpr <|
      by simpa using (PadicInt.norm_lt_one_iff_dvd _).mpr hW.2.2.2.1
  rw [aux_sym_1760] at hR
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hR
  exact (max_lt ((min_le_left _ _).trans_lt hx) hb).ne hR

open Classical in
theorem aux_lem_9630 : auxDef_7259 := by
  intro h_step_25479 h_step_29503 p _ W P Q hW
  set v := NormedField.toAbsoluteValue ℚ_[p]
  have aux_sym_6589 : IsNonarchimedean v := IsUltrametricDist.norm_add_le_max
  have hl := h_step_25479 ℚ_[p] v _ aux_sym_6589 (norm_lem_17 hW) P Q _ _ rfl rfl
  have h₈ : 0 < ‖W.b₈‖ := norm_pos_iff.mpr hW.2.2.2.2
  have hr : 0 < √‖W.b₈‖ := Real.sqrt_pos.mpr h₈
  have hpos (R : (W.baseChange ℚ_[p]).toAffine.Point) : 0 < aux_sym_9238 v _ R :=
    hr.trans_le ((le_max_right _ _).trans_eq (aux_sym_1760 R).symm)
  have aux_sym_7472 (R : (W.baseChange ℚ_[p]).toAffine.Point) (hR : ‖R.xRep 0‖ ^ 2 ≤ ‖W.b₈‖) :
      aux_sym_9238 v _ R = √‖W.b₈‖ := by
    rw [aux_sym_1760]
    exact max_eq_right ((min_le_left _ _).trans (Real.le_sqrt_of_sq_le hR))
  refine ⟨fun hPQ => ?_, fun hP hQ => ?_⟩
  · have hst : aux_sym_9238 v _ P = aux_sym_9238 v _ Q := by
      rw [aux_sym_1760, aux_sym_1760, hPQ]
    have h1 : (1 : ℝ) ∈ ({aux_sym_9238 v _ (P + Q), aux_sym_9238 v _ (P - Q)} : Multiset ℝ) := by
      rw [hl, hst, min_self, max_self, div_self (hpos Q).ne']
      simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1
    rcases h1 with h1 | h1
    · exact .inr (mem_of_norm_lem h_step_29503 hW h1.symm)
    · exact .inl (mem_of_norm_lem h_step_29503 hW h1.symm)
  · have hb : v (W.baseChange ℚ_[p]).b₈ = ‖W.b₈‖ := by simp [v, baseChange, map_b₈]
    rw [aux_sym_7472 P hP, aux_sym_7472 Q hQ, hb, min_self, max_self, div_self hr.ne', Real.mul_self_sqrt h₈.le,
      div_self h₈.ne', max_eq_right (PadicInt.norm_le_one _)] at hl
    have h1 : aux_sym_9238 v _ (P - Q) ∈ ({1, 1} : Multiset  ℝ) := by
      rw [← hl]
      simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at h1
    exact mem_of_norm_lem h_step_29503 hW                            h1

end AuxNs3019
