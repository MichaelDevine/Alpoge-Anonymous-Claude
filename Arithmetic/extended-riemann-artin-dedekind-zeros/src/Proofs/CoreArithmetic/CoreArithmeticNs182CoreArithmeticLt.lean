module

public import Proofs.WittSubspace.CoreArithmeticNs1810Matrix852

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def IsCoreArithmeticLtPred72 (κ : ℝ) (b MatrixLinearNs1918 : ℕ) (θ : ℝ) (x : ℝ) : ℝ :=
  b * ⌊(x / κ + MatrixLinearNs1918 + θ) / b⌋

theorem abs_eq_lem_566 {κ : ℝ} (hκ : 0 < κ) (b MatrixLinearNs1918 : ℕ) (θ : ℝ) : FilteredRingGrading.ConvexMeasureNs412 (IsCoreArithmeticLtPred72 κ b MatrixLinearNs1918 θ) := by
  refine ⟨fun x y hxy => ?_, ⟨1 / κ + MatrixLinearNs1918 + |θ| + b, fun x => ?_⟩⟩
  · unfold IsCoreArithmeticLtPred72
    gcongr
  · unfold IsCoreArithmeticLtPred72
    set y : ℝ := x / κ + MatrixLinearNs1918 + θ with hy
    have key : |(b : ℝ) * ⌊y / b⌋| ≤ |y| + b := by
      rcases Nat.eq_zero_or_pos b with h0 | hpos
      · simp [h0]
      · have hb' : (0 : ℝ) < b := by exact_mod_cast hpos
        have h1 : (b : ℝ) * ⌊y / b⌋ ≤ y := by
          have := Int.floor_le (y / b)
          calc (b : ℝ) * ⌊y / b⌋ ≤ b * (y / b) := by gcongr
            _ = y := by field_simp
        have h2 : y - b < (b : ℝ) * ⌊y / b⌋ := by
          have := Int.lt_floor_add_one (y / b)
          calc y - b = b * (y / b - 1) := by field_simp
            _ < b * ⌊y / b⌋ := by gcongr; linarith
        rw [abs_le]
        constructor <;> linarith [neg_abs_le y, le_abs_self y]
    have hyb : |y| ≤ |x| / κ + MatrixLinearNs1918 + |θ| := by
      have h3 : |x / κ| = |x| / κ := by rw [abs_div, abs_of_pos hκ]
      calc |y| ≤ |x / κ + MatrixLinearNs1918| + |θ| := abs_add_le _ _
        _ ≤ |x / κ| + |(MatrixLinearNs1918 : ℝ)| + |θ| := by gcongr; exact abs_add_le _ _
        _ = |x| / κ + MatrixLinearNs1918 + |θ| := by rw [h3, abs_of_nonneg (by positivity : (0 : ℝ) ≤ MatrixLinearNs1918)]
    have h4 : 0 ≤ ((MatrixLinearNs1918 : ℝ) + |θ| + b) * |x| := by positivity
    have h5 : |x| / κ = 1 / κ * |x| := by ring
    have core_arithmetic_eq_lem_23628 : 0 ≤ 1 / κ := by positivity
    nlinarith [abs_nonneg x]

def IsMvpolyPolyMvpolyLePred2 (c : CoreArithmeticNs2430 M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b MatrixLinearNs1918 : ℕ) (θ : ℝ)
    (q : ℕ) : FilteredRingGrading (M.Sub (Fin q)) :=
  FilteredRingGrading.comp (IsCoreArithmeticLtPred72 κ b MatrixLinearNs1918 θ) (abs_eq_lem_566 hκ b MatrixLinearNs1918 θ) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)

def val_mem_lem (c : CoreArithmeticNs2430 M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b MatrixLinearNs1918 : ℕ) (θ : ℝ)
    (q : ℕ) : FilteredRingGrading (M.Sub (Fin q)) :=
  convexMeasureDef_428 (0 : M.F) q ⊞₂ IsMvpolyPolyMvpolyLePred2 c g hg hκ b MatrixLinearNs1918 θ q

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182
