module

public import Proofs.ConvexMeasure.HeightsCoreArithmeticNe
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart29
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

variable {M : ConvexMeasureNs826.{0} ℚ} {a c : ℕ}

private theorem matrix_linear_le_lem_1630 (hM : M.mass_2 = 1) {z : M.F} {ρ : ℕ} (h : ConvexMeasureNs2026.ConvexMeasureNs836 z ρ) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem z ≤ ρ := by
  obtain ⟨-, low, high⟩ := convex_measure_iff_lem_166.2 h
  have sq := FilteredRingGrading.convex_measure_le_lem_3332 low high
  rw [show PlacedTensorLiouville.mass_2 (M.Sub Unit) = 1 from hM, mul_one] at sq
  exact (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 z) (Nat.cast_nonneg ρ) two_ne_zero).1 sq

def card_prod_ne_zero_lem (ha : 0 < a) (hac : a < c) (z : Fin 4 → M.F) (ρ : Fin 4 → ℕ) (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) (ρ v)) :
    ConvexMeasureNs2026.Data2 M 4 where
  g := ![!![1, 0; 0, 1], !![-1, 1; 1, 0], !![0, 1; 1, 0], !![(c : ℚ), -(a : ℚ); 0, 1]]
  det v := by fin_cases v <;> simp [Matrix.det_fin_two, (ha.trans hac).ne']
  IsMatrixLePred24 v w h := by
    fin_cases v <;> fin_cases w <;> simp [ha.ne', hac.ne, hac.ne', (ha.trans hac).ne', @eq_comm ℚ 0] at h ⊢
  z := z
  R := ρ
  int := h

variable (ha : 0 < a) (hac : a < c)

theorem matrix_linear_eq_lem_13738 (z : Fin 4 → M.F) (ρ h) : (fun v => (card_prod_ne_zero_lem ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v
  fin_cases v <;> rfl

theorem matrix_linear_lt_lem_192 (z : Fin 4 → M.F) (ρ h) : (card_prod_ne_zero_lem ha hac z ρ h).MatrixLinearNs2764 (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (0 : ℚ) < c + a := by positivity
  fin_cases v <;> simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, card_prod_ne_zero_lem, this.ne']

theorem matrix_linear_le_lem_1654 (hM : M.mass_2 = 1) {z₀ z₁ core_arithmetic_eq_of_matrix_lem_184 y : M.F} (ρ) (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184, y] v) (ρ v)) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem ((card_prod_ne_zero_lem ha hac _ ρ h).convex_measure_eq_lem_120 (1, -1)) ≤
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (IsPrimeExistsPred2 hM (MatrixLinearNs1366 ℚ) ![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184] (0, 1)) + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y := by
  have p0 : ((1, -1) : ℚ × ℚ) ≠ 0 := by simp
  have core_arithmetic_eq_lem_18882 : ∀ v : Fin 3, ConvexMeasureNs2026.ConvexMeasureNs836 (![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184] v) (ρ v.castSucc) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2]
  have val_fld_3274 : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20.mono (Nat.zero_le _)]
  obtain ⟨D, hg, hz, -⟩ := card_eq_of_inj_zmod_lem (inj_lt_lem_28 (K := ℚ)) core_arithmetic_eq_lem_18882
  have drop : (card_prod_ne_zero_lem ha hac _ ρ val_fld_3274).matrixLinearDef_38.convex_measure_eq_lem_120 (1, -1) = D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, -1) := by
    have e := ConvexMeasureNs2026.sum_eq_lem_1406 D (card_prod_ne_zero_lem ha hac _ ρ val_fld_3274) Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa using e
    · refine ⟨![1, -1, 1] v, funext fun j => ?_⟩
      rw [hg]
      fin_cases v <;> fin_cases j <;> simp [card_prod_ne_zero_lem, MatrixLinearNs1366, ConvexMeasureNs2026.matrixDef_26]
    · rw [hz]
      fin_cases v <;> simp [card_prod_ne_zero_lem]
    · fin_cases w
      exacts [absurd ⟨0, rfl⟩ hw, absurd ⟨1, rfl⟩ hw, absurd ⟨2, rfl⟩ hw, rfl]
  have three : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, -1)) = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (IsPrimeExistsPred2 hM (MatrixLinearNs1366 ℚ) ![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184] (0, 1)) := by
    have e : IsPrimeExistsPred2 hM (MatrixLinearNs1366 ℚ) D.z (1, -1) = D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, -1) := convex_measure_eq_lem_2928 hM D _ (fun v => ⟨1, by rw [hg, one_smul]⟩) p0
    rw [← e, hz]
    exact convex_measure_eq_of_inj_lem_20 hM inj_lt_lem_28 (fun v => ⟨_, core_arithmetic_eq_lem_18882 v⟩) p0 (by simp)
  have IsSumZmodLePred8 := ConvexMeasureNs2026.sum_le_lem_754 (card_prod_ne_zero_lem ha hac _ ρ h) (card_prod_ne_zero_lem ha hac _ ρ val_fld_3274) rfl (1, -1) p0
  rw [drop, ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ (matrix_linear_lt_lem_192 ha hac _ ρ h)] at IsSumZmodLePred8
  have sum : ∑ v, dist (![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184, y] v) (![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184, 0] v) = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y := by
    simp [Fin.sum_univ_four, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem]
  rw [← three, add_comm, ← sum]
  exact (dist_triangle _ _ _).trans (add_le_add_left IsSumZmodLePred8 _)

theorem sum_prop_lem_14 (z : Fin 4 → M.F) (ρ h) :
    ConvexMeasureNs2026.ConvexMeasureNs836 ((card_prod_ne_zero_lem ha hac z ρ h).convex_measure_eq_lem_120 (1, -1)) (∑ v, ρ v) :=
  ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ (matrix_linear_lt_lem_192 ha hac z ρ h) ▸ (card_prod_ne_zero_lem ha hac z ρ h).convex_measure_eq_lem_882 (by simp)

theorem matrix_linear_le_of_coprime_lem_14 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} (combinatoricsGraphDef_132 : d.IsCoprimeLePred6 C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ core_arithmetic_eq_of_matrix_lem_184 y : A.M.F} {ρ₀ ρ₁ : ℕ} (h_le_hyp_2296 : 1 ≤ ρ₀) (h_le_hyp_12318 : 1 ≤ ρ₁)
    (fin : ∀ v, A.ConvexMeasureReductionNs2 (![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184, y] v)) (int : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : MatrixLinearNs110.ConvexMeasureNs A) : ∃ h' : A.M.F, A.ConvexMeasureReductionNs2 h' ∧ ConvexMeasureNs2026.ConvexMeasureNs836 h' (3 * ρ₀ + ρ₁) ∧
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h'.matrix_linear_eq_lem_3254 ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.logSumDef_14 ν y + A.wittSubspaceDef_534 a y z₀ + A.wittSubspaceDef_534 b y z₁ + A.wittSubspaceDef_534 c y core_arithmetic_eq_of_matrix_lem_184 + d.logAbsSumDef_2 y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (IsPrimeExistsPred2 A.mass (MatrixLinearNs1366 ℚ) ![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184] (0, 1)) + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y) +
          9 * ρ₁ ^ 2) + (d.logSumDef_14 ν z₀ + d.logSumDef_14 ν z₁ + d.logSumDef_14 ν core_arithmetic_eq_of_matrix_lem_184) - d.logSumDef_14 ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hc, core_arithmetic_eq_of_prime_lem_4⟩ := h
  have hac : a < c := by omega
  have range : ∑ v, ![ρ₀, ρ₀, ρ₀, ρ₁] v = 3 * ρ₀ + ρ₁ := by simp [Fin.sum_univ_four]; ring
  have convexMeasureDef_462 := range ▸ sum_prop_lem_14 ha hac _ _ int
  have matrix_linear_eq_lem_3254 := FilteredRingGrading.matrix_linear_le_lem_668 (L := A.M.Sub Unit) A.mass ((card_prod_ne_zero_lem ha hac _ _ int).convex_measure_eq_lem_120 (1, -1))
  refine ⟨_, MatrixLinearNs110.witt_subspace_eq_lem_3204 _ fin _, convexMeasureDef_462, matrix_linear_eq_lem_3254.trans (matrix_linear_le_lem_1630 A.mass convexMeasureDef_462), fun hν => ?_⟩
  have ub := combinatoricsGraphDef_132 a b c (card_prod_ne_zero_lem ha hac _ _ int) ρ₀ ρ₁ ν ha hab hc core_arithmetic_eq_of_prime_lem_4 h_le_hyp_2296 h_le_hyp_12318 fin rfl (matrix_linear_eq_lem_13738 ha hac _ _ int) hν
  rw [show (card_prod_ne_zero_lem ha hac _ _ int).PolynomialRingsNs1248 = 3 * ρ₀ + ρ₁ from range] at ub
  have norm := mul_le_mul_of_nonneg_left (matrix_linear_eq_lem_3254.trans (matrix_linear_le_lem_1654 ha hac A.mass _ int))
    (mul_nonneg (Real.log_natCast_nonneg c) (convex_measure_eq_zero_lem_728 y.matrix_linear_eq_lem_3254))
  refine ub.trans ?_
  change _ * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * _ + _ + (d.logSumDef_14 ν z₀ + d.logSumDef_14 ν z₁ + d.logSumDef_14 ν core_arithmetic_eq_of_matrix_lem_184) - _ + _ ≤ _
  linarith

end PlacedTensorLiouville.Heights
