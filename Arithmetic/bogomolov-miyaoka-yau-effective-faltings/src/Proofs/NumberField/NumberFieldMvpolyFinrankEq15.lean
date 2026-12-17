module
public import Proofs.NumberField.NumberFieldPlaceMvpoly90
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890
open aux_sym_4157 NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

private theorem aux_eq_lem_1770 {P : Pair} {F : Type} [Field F] {y : Fin (P.M + 1) → F}
    (hy : AuxNs3351 P.x y) : y 0 = 1 := by
  have h := hy (MvPolynomial.X 0 - 1) (by simp [P.x_zero])
  simpa [sub_eq_zero] using h

private theorem aux_lem_7501 {e e' : ℕ} (he : e ≤ e') {σ F : Type} [CommRing F]
    {t : σ → F} (h : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, ⟨aux_sym_8921, hsum⟩, hz⟩ := h
  exact ⟨H, hH, ⟨aux_sym_8921.trans he, hsum.trans (Nat.pow_le_pow_right two_pos he)⟩, hz⟩

private theorem le_of_number_field_finrank_lem_8 {F : Type} [Field F] [NumberField F] {h t A : ℝ} {a E b : ℕ}
    (hb : finrank ℚ F ≤ b) (hΔ : |(discr F : ℝ)| ≤ b) (ht : A * t ≤ a * b)
    (hy : h / finrank ℚ F ≤ A * t + E * (1 + Real.log |(discr F : ℝ)|)) :
    h ≤ (b * (a * b + E * (1 + b)) : ℕ) := by
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have aux_sym_5417 : Real.log |(discr F : ℝ)| ≤ b := (Real.log_le_self (abs_nonneg _)).trans hΔ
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

theorem aux_lem_31608 : auxDef_8518 := by
  intro G G' hL h_step_40890 h_step_21936 hbl g b P T m f hP hQ hind F _ _ hd hΔ
  have hG := hL.1
  have h_step_49070 : |(discr F : ℝ)| ≤ b := by rw [← Int.cast_abs]; exact_mod_cast hΔ
  have aux_sym_8786 : g ≤ g + b := Nat.le_add_right g b
  have hbc : b ≤ g + b := Nat.le_add_left b g
  have hb1 : b ≤ G^[1] (g + b) := hbc.trans (hG.aux_sym_582 1 _)
  have h_step_27555 : 1 + b ≤ G^[1] (g + b) := by
    have := hG.aux_le_lem_2123 (g + b)
    simp only [Function.iterate_one]
    omega
  have hsum : G g * b + G (g + b) * (1 + b) ≤ G^[3] (g + b) :=
    hG.aux_sym_266 (hG.aux_sym_351 (hG.1 aux_sym_8786) hb1) (hG.aux_sym_351 (le_refl (G (g + b))) h_step_27555)
  have hH : b * (G g * b + G (g + b) * (1 + b)) ≤ G^[4] (g + b) :=
    hG.aux_sym_351 (hG.up hb1 (by norm_num)) hsum
  have h_step_36500 : G g ≤ G' g :=
    (hG.aux_sym_3857 (i := 1) (j := 99) (by norm_num) le_rfl).trans (hL.2 g)
  have hsub : {y : Fin (P.M + 1) → F |
      AuxNs3351 P.x y ∧ ¬ aux_sym_6190 (G' g) (y ∘ T) ∧ P.logSumDef_13 y ≤ b} ⊆
      {y : Fin (P.M + 1) → F | y 0 = 1 ∧ logHeight y ≤ (G^[4] (g + b) : ℕ)} := by
    rintro y ⟨hy, hex, hB⟩
    refine ⟨aux_eq_lem_1770 hy, ?_⟩
    have hex' : ¬ aux_sym_6190 (G g) (y ∘ T) := fun h => hex (aux_lem_7501 h_step_36500 h)
    have hE : G (g + finrank ℚ F) ≤ G (g + b) := hG.1 (by omega)
    have hle : logHeight y ≤ (b * (G g * b + G (g + finrank ℚ F) * (1 + b)) : ℕ) := by
      rcases hQ with hfr | hreg
      · refine le_of_number_field_finrank_lem_8 hd h_step_49070 ?_
          ((h_step_21936 g P T m f hP hfr hind F y hy).resolve_left hex')
        exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
      · refine le_of_number_field_finrank_lem_8 (A := ((0 : ℕ) : ℝ)) hd h_step_49070 ?_
          ((hbl g P T m f hP hreg hind F y hy).resolve_left hex')
        simp only [Nat.cast_zero, zero_mul]
        positivity
    refine hle.trans (Nat.cast_le.mpr (hH.trans' ?_))
    gcongr
  have h_step_36310 : P.M + finrank ℚ F ≤ G^[4] (g + b) := by
    have := hP.1.1
    exact (show P.M + finrank ℚ F ≤ g + b by omega).trans (hG.aux_sym_582 4 _)
  have h_step_17517 : G (G^[4] (g + b)) ≤ G' (g + b) :=
    (hG.aux_le_lem_6 le_rfl).trans
      ((hG.aux_sym_3857 (i := 4 + 1) (j := 99) (by norm_num) le_rfl).trans (hL.2 _))
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ (G (G^[4] (g + b)) : ℕ∞) := h_step_40890 _ P.M F h_step_36310
    _ ≤ G' (g + b) := by exact_mod_cast h_step_17517

end aux_sym_5167.AuxNs890
