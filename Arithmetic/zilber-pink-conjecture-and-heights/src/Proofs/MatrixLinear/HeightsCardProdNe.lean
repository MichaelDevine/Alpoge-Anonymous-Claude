module
public import Proofs.ConvexMeasure.HeightsCoreArithmeticNePart2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart29
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

variable {M : ConvexMeasureNs826.{0} ℚ} {a c : ℕ}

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

private theorem matrix_linear_le_lem_1630 (hM : M.mass_2 = 1) {z : M.F} {ρ : ℕ} (h : ConvexMeasureNs2026.ConvexMeasureNs836 z ρ) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem z ≤ ρ :=
  have m := convex_measure_iff_lem_166.2 h
  (sq_le_sq₀ (convex_measure_eq_zero_lem_728 z) ρ.cast_nonneg).1 <|
    (FilteredRingGrading.convex_measure_le_lem_3332 m.2.1 m.2.2).trans (mul_le_of_le_one_right (sq_nonneg _) hM.le)

theorem matrix_linear_eq_lem_13738 (z : Fin 4 → M.F) (ρ h) : (fun v => (card_prod_ne_zero_lem ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v i
  fin_cases v <;> fin_cases i <;> rfl

theorem matrix_linear_lt_lem_192 (z : Fin 4 → M.F) (ρ h) : (card_prod_ne_zero_lem ha hac z ρ h).MatrixLinearNs2764 (1, -1) := by
  have hc : (0 : ℚ) < c + a := by positivity
  refine ⟨by simp, fun v => ?_⟩
  fin_cases v <;> (simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, card_prod_ne_zero_lem]; try linarith)

theorem matrix_linear_le_lem_1654 (hM : M.mass_2 = 1) {z₀ z₁ core_arithmetic_eq_of_matrix_lem_184 y : M.F} (ρ) (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184, y] v) (ρ v)) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem ((card_prod_ne_zero_lem ha hac _ ρ h).convex_measure_eq_lem_120 (1, -1)) ≤
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (IsPrimeExistsPred2 hM (MatrixLinearNs1366 ℚ) ![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184] (0, 1)) + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y := by
  have h0 : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20.mono (Nat.zero_le _)]
  set E := card_prod_ne_zero_lem ha hac _ ρ h
  set E₀ := card_prod_ne_zero_lem ha hac _ ρ h0
  have hp : ((1 : ℚ), (-1 : ℚ)) ≠ 0 := by simp
  have IsSumZmodLePred8 : dist (E.matrixLinearDef_38.convex_measure_eq_lem_120 (1, -1)) (E₀.matrixLinearDef_38.convex_measure_eq_lem_120 (1, -1)) ≤ CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y := by
    refine (ConvexMeasureNs2026.sum_le_lem_754 E E₀ rfl (1, -1) hp).trans_eq ?_
    simp [Fin.sum_univ_four, E, E₀, card_prod_ne_zero_lem, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem]
  obtain ⟨D, hg, hz, -⟩ := card_eq_of_inj_zmod_lem (inj_lt_lem_28 (K := ℚ)) (z := ![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184])
    (ρ := fun v => ρ (Fin.castSucc v)) fun v => by
      fin_cases v
      exacts [h 0, h 1, h 2]
  have drop : E₀.matrixLinearDef_38.convex_measure_eq_lem_120 (1, -1) = D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, -1) := by
    have := ConvexMeasureNs2026.sum_eq_lem_1406 D E₀ Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa [FilteredRingGrading.convex_measure_eq_lem_2798] using this
    · rw [hg]
      fin_cases v
      exacts [⟨1, by ext i; fin_cases i <;> simp [E₀, card_prod_ne_zero_lem, ConvexMeasureNs2026.matrixDef_26, MatrixLinearNs1366]⟩,
        ⟨-1, by ext i; fin_cases i <;> simp [E₀, card_prod_ne_zero_lem, ConvexMeasureNs2026.matrixDef_26, MatrixLinearNs1366]⟩,
        ⟨1, by ext i; fin_cases i <;> simp [E₀, card_prod_ne_zero_lem, ConvexMeasureNs2026.matrixDef_26, MatrixLinearNs1366]⟩]
    · rw [hz]
      fin_cases v <;> simp [E₀, card_prod_ne_zero_lem, FilteredRingGrading.convex_measure_eq_lem_2798]
    · fin_cases w
      exacts [(hw ⟨0, rfl⟩).elim, (hw ⟨1, rfl⟩).elim, (hw ⟨2, rfl⟩).elim, rfl]
  have integrable_eq_of_cont_lem_6 : ∀ v, ∃ r, ConvexMeasureNs2026.ConvexMeasureNs836 (![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184] v) r := fun v => ⟨_, hz ▸ D.int v⟩
  have coeff_eq_lem_556 : ∀ {s : ℚ × ℚ}, s ≠ 0 → IsPrimeExistsPred2 hM (MatrixLinearNs1366 ℚ) ![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184] s = D.matrixLinearDef_38.convex_measure_eq_lem_120 s := fun hs => by
    rw [← hz]
    exact convex_measure_eq_lem_2928 hM D (MatrixLinearNs1366 ℚ) (fun v => ⟨1, by rw [hg, one_smul]⟩) hs
  have statement_type_bridge := convex_measure_eq_of_inj_lem_20 hM inj_lt_lem_28 integrable_eq_of_cont_lem_6 hp (s' := (0, 1)) (by simp)
  rw [coeff_eq_lem_556 hp] at statement_type_bridge
  rw [← ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ (matrix_linear_lt_lem_192 ha hac _ ρ h), ← statement_type_bridge, ← drop]
  linarith [dist_triangle (E.matrixLinearDef_38.convex_measure_eq_lem_120 (1, -1)) (E₀.matrixLinearDef_38.convex_measure_eq_lem_120 (1, -1)) 0,
    show CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (E.matrixLinearDef_38.convex_measure_eq_lem_120 (1, -1)) = dist (E.matrixLinearDef_38.convex_measure_eq_lem_120 (1, -1)) 0 from rfl,
    show CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (E₀.matrixLinearDef_38.convex_measure_eq_lem_120 (1, -1)) = dist (E₀.matrixLinearDef_38.convex_measure_eq_lem_120 (1, -1)) 0 from rfl]

theorem sum_prop_lem_14 (z : Fin 4 → M.F) (ρ h) :
    ConvexMeasureNs2026.ConvexMeasureNs836 ((card_prod_ne_zero_lem ha hac z ρ h).convex_measure_eq_lem_120 (1, -1)) (∑ v, ρ v) := by
  rw [← ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ (matrix_linear_lt_lem_192 ha hac z ρ h)]
  exact ConvexMeasureNs2026.Data2.convex_measure_eq_lem_882 _ (by simp)

theorem matrix_linear_le_of_coprime_lem_14 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} (combinatoricsGraphDef_132 : d.IsCoprimeLePred6 C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ core_arithmetic_eq_of_matrix_lem_184 y : A.M.F} {ρ₀ ρ₁ : ℕ} (h_le_hyp_2296 : 1 ≤ ρ₀) (h_le_hyp_12318 : 1 ≤ ρ₁)
    (fin : ∀ v, A.ConvexMeasureReductionNs2 (![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184, y] v)) (int : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : MatrixLinearNs110.ConvexMeasureNs A) : ∃ h' : A.M.F, A.ConvexMeasureReductionNs2 h' ∧ ConvexMeasureNs2026.ConvexMeasureNs836 h' (3 * ρ₀ + ρ₁) ∧
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h'.matrix_linear_eq_lem_3254 ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.logSumDef_14 ν y + A.wittSubspaceDef_534 a y z₀ + A.wittSubspaceDef_534 b y z₁ + A.wittSubspaceDef_534 c y core_arithmetic_eq_of_matrix_lem_184 + d.logAbsSumDef_2 y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (IsPrimeExistsPred2 A.mass (MatrixLinearNs1366 ℚ) ![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184] (0, 1)) + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y) +
          9 * ρ₁ ^ 2) + (d.logSumDef_14 ν z₀ + d.logSumDef_14 ν z₁ + d.logSumDef_14 ν core_arithmetic_eq_of_matrix_lem_184) - d.logSumDef_14 ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hsum, hcop⟩ := h
  have hac : a < c := by omega
  set E := card_prod_ne_zero_lem ha hac _ _ int
  set h' := E.convex_measure_eq_lem_120 (1, -1)
  have h_eq_hyp_1778 : E.PolynomialRingsNs1248 = 3 * ρ₀ + ρ₁ := by
    simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, E, card_prod_ne_zero_lem, Fin.sum_univ_four]
    ring
  have convexMeasureDef_462 : ConvexMeasureNs2026.ConvexMeasureNs836 h' (3 * ρ₀ + ρ₁) := by
    have := sum_prop_lem_14 ha hac _ _ int
    simp only [Fin.sum_univ_four] at this
    convert this using 1
    simp
    ring
  have h_le_hyp_384 : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h' ≤ CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (IsPrimeExistsPred2 A.mass (MatrixLinearNs1366 ℚ) ![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184] (0, 1)) + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y :=
    matrix_linear_le_lem_1654 ha hac A.mass _ int
  have artin_galois_le_of_mvpoly_poly_lem_2 : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h'.matrix_linear_eq_lem_3254 ≤ CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h' := FilteredRingGrading.matrix_linear_le_lem_668 (L := A.M.Sub Unit) A.mass _
  refine ⟨h', MatrixLinearNs110.witt_subspace_eq_lem_3204 E fin _, convexMeasureDef_462, artin_galois_le_of_mvpoly_poly_lem_2.trans (matrix_linear_le_lem_1630 A.mass convexMeasureDef_462), fun hν => ?_⟩
  have key : -d.logSumDef_14 ν y + A.wittSubspaceDef_534 a y z₀ + A.wittSubspaceDef_534 b y z₁ + A.wittSubspaceDef_534 c y core_arithmetic_eq_of_matrix_lem_184 + d.logAbsSumDef_2 y z₀ ρ₁ ρ₀ (c / a) ≤
      Real.log c * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h'.matrix_linear_eq_lem_3254 + 9 * ρ₁ ^ 2 * Real.log c +
        (d.logSumDef_14 ν z₀ + d.logSumDef_14 ν z₁ + d.logSumDef_14 ν core_arithmetic_eq_of_matrix_lem_184) - d.logSumDef_14 ν h' + C * E.PolynomialRingsNs1248 ^ 3 * Real.log (2 * E.PolynomialRingsNs1248) :=
    combinatoricsGraphDef_132 a b c E ρ₀ ρ₁ ν ha hab hsum hcop h_le_hyp_2296 h_le_hyp_12318 fin rfl (matrix_linear_eq_lem_13738 ha hac _ _ _) hν
  rw [h_eq_hyp_1778] at key
  have submodule_mem_lem_284 : Real.log c * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h'.matrix_linear_eq_lem_3254 ≤
      Real.log c *
        (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (IsPrimeExistsPred2 A.mass (MatrixLinearNs1366 ℚ) ![z₀, z₁, core_arithmetic_eq_of_matrix_lem_184] (0, 1)) + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (artin_galois_le_of_mvpoly_poly_lem_2.trans h_le_hyp_384) (convex_measure_eq_zero_lem_728 _))
      (Real.log_natCast_nonneg c)
  linarith

end PlacedTensorLiouville.Heights
