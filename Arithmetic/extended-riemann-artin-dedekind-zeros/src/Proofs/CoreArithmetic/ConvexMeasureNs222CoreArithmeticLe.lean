module

public import Proofs.CoreArithmetic.CoreArithmeticNs182CoreArithmeticLt

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.ConvexMeasureNs222

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def IsCoreArithmeticLePred414 (κ : ℝ) (b MatrixLinearNs1918 : ℕ) (θ : ℝ) (x : ℝ) : ℝ :=
  b * ⌊min (max (x / κ + MatrixLinearNs1918 + θ) 0) (2 * (MatrixLinearNs1918 : ℝ)) / b⌋

theorem core_arithmetic_le_lem_3152 (κ : ℝ) (b MatrixLinearNs1918 : ℕ) (θ x : ℝ) : 0 ≤ IsCoreArithmeticLePred414 κ b MatrixLinearNs1918 θ x := by
  unfold IsCoreArithmeticLePred414
  have core_arithmetic_eq_lem_15176 : 0 ≤ min (max (x / κ + MatrixLinearNs1918 + θ) 0) (2 * (MatrixLinearNs1918 : ℝ)) := le_min (le_max_right _ _) (by positivity)
  have hf : (0 : ℤ) ≤ ⌊min (max (x / κ + MatrixLinearNs1918 + θ) 0) (2 * (MatrixLinearNs1918 : ℝ)) / b⌋ :=
    Int.floor_nonneg.2 (div_nonneg core_arithmetic_eq_lem_15176 (Nat.cast_nonneg _))
  have hf' : (0 : ℝ) ≤ (⌊min (max (x / κ + MatrixLinearNs1918 + θ) 0) (2 * (MatrixLinearNs1918 : ℝ)) / b⌋ : ℝ) := by exact_mod_cast hf
  exact mul_nonneg (Nat.cast_nonneg _) hf'

theorem core_arithmetic_le_lem_2280 (κ : ℝ) (b MatrixLinearNs1918 : ℕ) (θ x : ℝ) : IsCoreArithmeticLePred414 κ b MatrixLinearNs1918 θ x ≤ 2 * (MatrixLinearNs1918 : ℝ) := by
  unfold IsCoreArithmeticLePred414
  have hv1 : min (max (x / κ + MatrixLinearNs1918 + θ) 0) (2 * (MatrixLinearNs1918 : ℝ)) ≤ 2 * (MatrixLinearNs1918 : ℝ) := min_le_right _ _
  rcases Nat.eq_zero_or_pos b with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, zero_mul]
    positivity
  · have hb' : (0 : ℝ) < b := by exact_mod_cast hpos
    have hfl := Int.floor_le (min (max (x / κ + MatrixLinearNs1918 + θ) 0) (2 * (MatrixLinearNs1918 : ℝ)) / b)
    calc (b : ℝ) * ⌊min (max (x / κ + MatrixLinearNs1918 + θ) 0) (2 * (MatrixLinearNs1918 : ℝ)) / b⌋
        ≤ b * (min (max (x / κ + MatrixLinearNs1918 + θ) 0) (2 * (MatrixLinearNs1918 : ℝ)) / b) := by gcongr
      _ = min (max (x / κ + MatrixLinearNs1918 + θ) 0) (2 * (MatrixLinearNs1918 : ℝ)) := by field_simp
      _ ≤ 2 * (MatrixLinearNs1918 : ℝ) := hv1

theorem core_arithmetic_le_lem_4216 {κ : ℝ} (hκ : 0 < κ) (b MatrixLinearNs1918 : ℕ) (θ : ℝ) : FilteredRingGrading.ConvexMeasureNs412 (IsCoreArithmeticLePred414 κ b MatrixLinearNs1918 θ) := by
  refine ⟨fun x y hxy => ?_, ⟨2 * (MatrixLinearNs1918 : ℝ), fun x => ?_⟩⟩
  · have h1 : x / κ + MatrixLinearNs1918 + θ ≤ y / κ + MatrixLinearNs1918 + θ := by gcongr
    have h2 : min (max (x / κ + MatrixLinearNs1918 + θ) 0) (2 * (MatrixLinearNs1918 : ℝ)) ≤ min (max (y / κ + MatrixLinearNs1918 + θ) 0) (2 * (MatrixLinearNs1918 : ℝ)) :=
      min_le_min_right _ (max_le_max_right _ h1)
    have h3 : min (max (x / κ + MatrixLinearNs1918 + θ) 0) (2 * (MatrixLinearNs1918 : ℝ)) / b ≤
        min (max (y / κ + MatrixLinearNs1918 + θ) 0) (2 * (MatrixLinearNs1918 : ℝ)) / b :=
      div_le_div_of_nonneg_right h2 (Nat.cast_nonneg           _)
    have h4 := Int.floor_mono h3
    have h5 : (⌊min (max (x / κ + MatrixLinearNs1918 + θ) 0) (2 * (MatrixLinearNs1918 : ℝ)) / b⌋ : ℝ) ≤
        (⌊min (max (y / κ + MatrixLinearNs1918 + θ) 0) (2 * (MatrixLinearNs1918 : ℝ)) / b⌋ : ℝ) := by exact_mod_cast h4
    unfold IsCoreArithmeticLePred414
    exact mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg        _)
  · rw [abs_of_nonneg (core_arithmetic_le_lem_3152 κ b MatrixLinearNs1918 θ x)]
    have core_arithmetic_eq_lem_23628 := core_arithmetic_le_lem_2280 κ b MatrixLinearNs1918 θ x
    have h7 : (0 : ℝ) ≤ 2 * (MatrixLinearNs1918 : ℝ) * |x| := by positivity
    nlinarith

def absMvpolyPolyDef_2 (c : CoreArithmeticNs2430 M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b MatrixLinearNs1918 : ℕ) (θ : ℝ)
    (q : ℕ) : FilteredRingGrading (M.Sub (Fin q)) :=
  FilteredRingGrading.comp (IsCoreArithmeticLePred414 κ b MatrixLinearNs1918 θ) (core_arithmetic_le_lem_4216 hκ b MatrixLinearNs1918 θ) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)

def matrixDetDef_10 (c : CoreArithmeticNs2430 M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b MatrixLinearNs1918 : ℕ) (θ : ℝ)
    (q : ℕ) : FilteredRingGrading (M.Sub (Fin q)) :=
  convexMeasureDef_428 (0 : M.F) q ⊞₂ absMvpolyPolyDef_2 c g hg hκ b MatrixLinearNs1918 θ q

end ArtinDedekindLSeries.CoreArithmeticNs1810.ConvexMeasureNs222
