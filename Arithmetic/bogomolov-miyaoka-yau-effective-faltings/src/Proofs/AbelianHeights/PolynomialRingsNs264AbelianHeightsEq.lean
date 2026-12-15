module
public import Proofs.WittSubspace.PolynomialRingsNs264CoreArithmetic2072
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264
open AbcStatement NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm

private theorem abelian_heights_eq_lem_300 {P : Pair} {F : Type} [Field F] {y : Fin (P.M + 1) → F}
    (hy : Specialises P.x y) : y 0 = 1 := by
  have h := hy (MvPolynomial.X 0 - 1) (by simp [P.x_zero])
  simpa [sub_eq_zero] using h

private theorem abelian_heights_prop_lem_178 {e e' : ℕ} (he : e ≤ e') {σ F : Type} [CommRing F]
    {t : σ → F} (h : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, ⟨IsPolyCoeffNatDegLePred6, hsum⟩, hz⟩ := h
  exact ⟨H, hH, ⟨IsPolyCoeffNatDegLePred6.trans he, hsum.trans (Nat.pow_le_pow_right two_pos he)⟩, hz⟩

private theorem abelian_heights_le_of_discr_finrank_lem {F : Type} [Field F] [NumberField F] {h t A : ℝ} {a E b : ℕ}
    (hb : finrank ℚ F ≤ b) (hΔ : |(discr F : ℝ)| ≤ b) (ht : A * t ≤ a * b)
    (hy : h / finrank ℚ F ≤ A * t + E * (1 + Real.log |(discr F : ℝ)|)) :
    h ≤ (b * (a * b + E * (1 + b)) : ℕ) := by
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have diff_on_diff_exists_lem_8 : Real.log |(discr F : ℝ)| ≤ b := (Real.log_le_self (abs_nonneg _)).trans hΔ
  have hd : (finrank ℚ F : ℝ) ≤ b := by exact_mod_cast hb
  rw [div_le_iff₀ hpos] at hy
  have hE : (E : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ E * (1 + b) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hX : (0 : ℝ) ≤ a * b + E * (1 + b) := by positivity
  push_cast
  calc h ≤ (A * t + E * (1 + Real.log |(discr F : ℝ)|)) * finrank ℚ F := hy
    _ ≤ (a * b + E * (1 + b)) * finrank ℚ F := mul_le_mul_of_nonneg_right (by linarith) hpos.le
    _ ≤ (a * b + E * (1 + b)) * b := mul_le_mul_of_nonneg_left hd hX
    _ = _ := by ring

theorem abelian_heights_eq_lem_3084 : IsWittSubspaceEqPred952 := by
  intro G G' hL h_card_hyp_132 h_step_hyp_24782 hbl g b P T m f hP hQ hind F _ _ hd hΔ
  have hG := hL.1
  have h_step_hyp_55418 : |(discr F : ℝ)| ≤ b := by rw [← Int.cast_abs]; exact_mod_cast hΔ
  have matrix_linear_mem_lem_2216 : g ≤ g + b := Nat.le_add_right g b
  have hbc : b ≤ g + b := Nat.le_add_left b g
  have hb1 : b ≤ G^[1] (g + b) := hbc.trans (hG.core_arithmetic_le_lem_262 1 _)
  have h_le_hyp_7696 : 1 + b ≤ G^[1] (g + b) := by
    have := hG.witt_subspace_le_lem_236 (g + b)
    simp only [Function.iterate_one]
    omega
  have hsum : G g * b + G (g + b) * (1 + b) ≤ G^[3] (g + b) :=
    hG.log_le_lem_14 (hG.tensor_liouville_le_lem_8 (hG.1 matrix_linear_mem_lem_2216) hb1) (hG.tensor_liouville_le_lem_8 (le_refl (G (g + b))) h_le_hyp_7696)
  have hH : b * (G g * b + G (g + b) * (1 + b)) ≤ G^[4] (g + b) :=
    hG.tensor_liouville_le_lem_8 (hG.up hb1 (by norm_num)) hsum
  have h_step_hyp_41356 : G g ≤ G' g :=
    (hG.core_arithmetic_le_lem_2330 (i := 1) (j := 99) (by norm_num) le_rfl).trans (hL.2 g)
  have hsub : {y : Fin (P.M + 1) → F |
      Specialises P.x y ∧ ¬ Exceptional (G' g) (y ∘ T) ∧ P.IsPrimeSpectrumIdealNormIdealLtPred4 y ≤ b} ⊆
      {y : Fin (P.M + 1) → F | y 0 = 1 ∧ logHeight y ≤ (G^[4] (g + b) : ℕ)} := by
    rintro y ⟨hy, hex, hB⟩
    refine ⟨abelian_heights_eq_lem_300 hy, ?_⟩
    have hex' : ¬ Exceptional (G g) (y ∘ T) := fun h => hex (abelian_heights_prop_lem_178 h_step_hyp_41356 h)
    have hE : G (g + finrank ℚ F) ≤ G (g + b) := hG.1 (by omega)
    have hle : logHeight y ≤ (b * (G g * b + G (g + finrank ℚ F) * (1 + b)) : ℕ) := by
      rcases hQ with hfr | hreg
      · refine abelian_heights_le_of_discr_finrank_lem hd h_step_hyp_55418 ?_
          ((h_step_hyp_24782 g P T m f hP hfr hind F y hy).resolve_left hex')
        exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
      · refine abelian_heights_le_of_discr_finrank_lem (A := ((0 : ℕ) : ℝ)) hd h_step_hyp_55418 ?_
          ((hbl g P T m f hP hreg hind F y hy).resolve_left hex')
        simp only [Nat.cast_zero, zero_mul]
        positivity
    refine hle.trans (Nat.cast_le.mpr (hH.trans' ?_))
    gcongr
  have h_step_hyp_41126 : P.M + finrank ℚ F ≤ G^[4] (g + b) := by
    have := hP.1.1
    exact (show P.M + finrank ℚ F ≤ g + b by omega).trans (hG.core_arithmetic_le_lem_262 4 _)
  have h_le_hyp_4856 : G (G^[4] (g + b)) ≤ G' (g + b) :=
    (hG.abelian_heights_le_lem_2 le_rfl).trans
      ((hG.core_arithmetic_le_lem_2330 (i := 4 + 1) (j := 99) (by norm_num) le_rfl).trans (hL.2 _))
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ (G (G^[4] (g + b)) : ℕ∞) := h_card_hyp_132 _ P.M F h_step_hyp_41126
    _ ≤ G' (g + b) := by exact_mod_cast h_le_hyp_4856

end Arithmetic2.PolynomialRingsNs264
