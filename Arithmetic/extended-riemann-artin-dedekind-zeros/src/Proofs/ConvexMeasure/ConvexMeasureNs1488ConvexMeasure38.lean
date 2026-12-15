module

public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4
public import Proofs.ConvexMeasure.ConvexMeasureNs732AbsSubset10

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def convexMeasureDef_38 (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : ℝ≥0 := U.indicator (fun μ => (min (a : ℝ) (e' * μ)).toNNReal) μ

def sqrtDef_16 (r : ℕ) (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (b : ℕ → ℝ → ℝ≥0) : AbsAbsStruct r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * convexMeasureDef_38 a U e' μ * b j μ

def IsPrimeLePred88 (r : ℕ) (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (b c : ℕ → ℝ → ℝ≥0) : AbsAbsStruct r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a - convexMeasureDef_38 a U e' μ) * b j μ + a * c j μ

end ArtinDedekindLSeries.ConvexMeasureNs1488

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1886

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ConvexMeasureNs1488

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem convex_measure_le_lem_3598 (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : convexMeasureDef_38 a U e' μ ≤ a := by
  classical
  unfold convexMeasureDef_38
  by_cases hμ : μ ∈ U
  · simp only [Set.indicator_apply, if_pos hμ]
    exact Real.toNNReal_le_iff_le_coe.2 (min_le_left _ _)
  · simp [Set.indicator_apply, hμ]

theorem measurable_le_lem_14 (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : convexMeasureDef_38 a U e' μ ≤ ((e' : ℝ) * μ).toNNReal := by
  classical
  unfold convexMeasureDef_38
  by_cases hμ : μ ∈ U
  · simp only [Set.indicator_apply, if_pos hμ]
    exact Real.toNNReal_le_toNNReal (min_le_right _ _)
  · simp [Set.indicator_apply, hμ]

theorem measurable_eq_lem_196 (a : ℝ≥0) {U : Set ℝ} (hU : MeasurableSet U) (e' : ℕ) : Measurable (convexMeasureDef_38 a U e') := by
  unfold convexMeasureDef_38
  exact (Measurable.real_toNNReal (measurable_const.min (measurable_const.mul measurable_id))).indicator hU

theorem convex_measure_prop_of_measurable_lem_112 (L : ConvexMeasureStruct52 p n) {U : Set ℝ} (hU : MeasurableSet U) (r e' : ℕ) :
    IsConvexMeasureEqPred56 n (sqrtDef_16 r L.a U e' L.b) := by
  intro i
  refine ⟨fun j => ?_, ⟨(r : ℝ≥0) * L.a, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_const.mul (measurable_eq_lem_196 L.a hU e')).mul (L.val_fld_794.1 j)
  · simp only [sqrtDef_16]
    calc ((r - (i : ℕ) : ℕ) : ℝ≥0) * convexMeasureDef_38 L.a U e' μ * L.b j μ ≤ (r : ℝ≥0) * L.a * 1 :=
          mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le r i)) (convex_measure_le_lem_3598 _ _ _ _)) (L.prop_fld_1162 j μ)
      _ = (r : ℝ≥0) * L.a := mul_one _
  · simp only [sqrtDef_16]
    exact mul_le_mul' le_rfl (L.val_fld_794.2.2.1 j μ)
  · funext μ
    simp [sqrtDef_16, L.val_fld_794.2.2.2 j (L.prop_fld_1900.trans hj)]

theorem convex_measure_prop_of_measurable_lem_126 (L : ConvexMeasureStruct52 p n) {U : Set ℝ} (hU : MeasurableSet U) (r e' : ℕ) :
    IsConvexMeasureEqPred56 n (IsPrimeLePred88 r L.a U e' L.b L.c) := by
  intro i
  obtain ⟨MatrixLinearNs2072, hBc⟩ := L.val_fld_3512.2.1
  refine ⟨fun j => ?_, ⟨(r : ℝ≥0) * L.a + L.a * MatrixLinearNs2072, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact ((measurable_const.mul (measurable_const.sub (measurable_eq_lem_196 L.a hU e'))).mul
      (L.val_fld_794.1 j)).add (measurable_const.mul (L.val_fld_3512.1 j))
  · simp only [IsPrimeLePred88]
    refine add_le_add ?_ (mul_le_mul' le_rfl (hBc j μ))
    calc ((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a - convexMeasureDef_38 L.a U e' μ) * L.b j μ ≤ (r : ℝ≥0) * L.a * 1 :=
          mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le r i)) tsub_le_self) (L.prop_fld_1162 j μ)
      _ = (r : ℝ≥0) * L.a := mul_one _
  · simp only [IsPrimeLePred88]
    exact add_le_add (mul_le_mul' le_rfl (L.val_fld_794.2.2.1 j μ)) (mul_le_mul' le_rfl (L.val_fld_3512.2.2.1 j μ))
  · funext μ
    simp [IsPrimeLePred88, L.val_fld_794.2.2.2 j (L.prop_fld_1900.trans hj), L.val_fld_3512.2.2.2 j (L.prop_fld_1900.trans hj)]

theorem mvpoly_poly_deriv_eq_zero_lem_38 (r : ℕ) (i : Fin r) : ArtinDedekindLSeries.ConvexMeasureNs188.rho r i.succ = ArtinDedekindLSeries.ConvexMeasureNs188.rho r i.castSucc - 1 := by
  simp only [ArtinDedekindLSeries.ConvexMeasureNs188.rho, Fin.val_succ, Fin.coe_castSucc]
  push_cast
  ring

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1886

namespace ArtinDedekindLSeries.ConvexMeasureNs1488

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem convex_measure_eq_zero_lem_722 (L : ConvexMeasureStruct52 p n) {B : Set ℝ} (hB : IsMeasurableZmodLtPred L B) {r : ℕ} (hrp : r < p) {e : ℕ} (he : Odd e)
    (e' : ℕ) :
    IsConvexMeasureEqPred56 n (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) e' L.b) ∧ IsConvexMeasureEqPred56 n (IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) e' L.b L.c) ∧
      ConvexMeasureNs1216 p (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) e' L.b) ∧ ConvexMeasureNs1216 p (IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) e' L.b L.c) ∧
      (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) e' L.b + IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) e' L.b L.c = L.a • coreArithmeticDef_1914 r L.b L.c) ∧
      (e' = 0 → sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) e' L.b = 0) ∧
      (∀ (i : Fin r) (j : ℕ), ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p,
        sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) e' L.b i.castSucc j μ ≤
          sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) e' L.b i.succ j μ + ((e' : ℝ) * μ).toNNReal) ∧
      IsConvexMeasureLePred148 p (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) := by
  classical
  have hU : MeasurableSet (IsPrimePrimeLtPred6 L.a B e) := ConvexMeasureNs732.measurable_eq_lem_116 _ hB.1 e
  refine ⟨ConvexMeasureNs1886.convex_measure_prop_of_measurable_lem_112 L hU r e', ConvexMeasureNs1886.convex_measure_prop_of_measurable_lem_126 L hU r e', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j μ _
    simp only [sqrtDef_16]
    refine mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left ?_ r)) le_rfl) le_rfl
    simp [Fin.val_succ]
  · intro i j μ _
    simp only [IsPrimeLePred88]
    refine add_le_add (mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left ?_ r)) le_rfl) le_rfl) le_rfl
    simp [Fin.val_succ]
  · funext i j μ
    have h := add_tsub_cancel_of_le (ConvexMeasureNs1886.convex_measure_le_lem_3598 L.a (IsPrimePrimeLtPred6 L.a B e) e' μ)
    simp only [sqrtDef_16, IsPrimeLePred88, coreArithmeticDef_1914, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc _ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (convexMeasureDef_38 L.a (IsPrimePrimeLtPred6 L.a B e) e' μ + (L.a - convexMeasureDef_38 L.a (IsPrimePrimeLtPred6 L.a B e) e' μ)) *
          L.b j μ + L.a * L.c j μ := by ring
      _ = _ := by rw [h]; ring
  · rintro rfl
    funext i j μ
    simp [sqrtDef_16, convexMeasureDef_38, Set.indicator_apply, min_eq_right L.a.coe_nonneg]
  · intro i j μ _
    simp only [sqrtDef_16]
    have hi : r - (i.castSucc : ℕ) = r - (i.succ : ℕ) + 1 := by
      have := i.isLt
      simp only [Fin.val_succ, Fin.coe_castSucc]
      omega
    rw [hi, Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, add_le_add_iff_left]
    calc convexMeasureDef_38 L.a (IsPrimePrimeLtPred6 L.a B e) e' μ * L.b j μ ≤ convexMeasureDef_38 L.a (IsPrimePrimeLtPred6 L.a B e) e' μ * 1 :=
          mul_le_mul' le_rfl (L.prop_fld_1162 j μ)
      _ = convexMeasureDef_38 L.a (IsPrimePrimeLtPred6 L.a B e) e' μ := mul_one _
      _ ≤ _ := ConvexMeasureNs1886.measurable_le_lem_14 _ _ _ _
  · refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
    · by_cases hμ : μ ∈ IsPrimePrimeLtPred6 (L.a : ℝ) B e
      · by_cases hj : j < L.PolynomialRingsNs1632
        · simp only [IsConvexMeasureLtPred14, Set.indicator_apply, if_pos hμ, if_pos hj]
          refine Real.toNNReal_le_toNNReal (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (le_max_left _ _)))
          rw [ConvexMeasureNs1886.mvpoly_poly_deriv_eq_zero_lem_38]
          linarith
        · simp [IsConvexMeasureLtPred14, Set.indicator_apply, hμ, hj]
      · simp [IsConvexMeasureLtPred14, Set.indicator_apply, hμ]
    · by_cases hμ : μ ∈ IsPrimePrimeLtPred6 (L.a : ℝ) B e
      · by_cases hj1 : j + 1 < L.PolynomialRingsNs1632
        · have hj : j < L.PolynomialRingsNs1632 := by omega
          simp only [IsConvexMeasureLtPred14, Set.indicator_apply, if_pos hμ, if_pos hj, if_pos hj1]
          apply Real.toNNReal_le_toNNReal
          have hB' : μ ∈ B := hμ.1.1
          have hhi : μ ∉ IsAbsLePred30 (L.a    : ℝ) := hμ.1.2
          have hb1 : L.b j μ = 1 :=      by rw [hB.2 j μ hhi, if_pos ⟨hj, hB'⟩]
          have h_eq_hyp_7536 := L.prop_fld_2168 j μ
          rw [hb1] at h_eq_hyp_7536
          have hc : (1 : ℝ) + (L.c (j    + 1) μ : ℝ) ≤ (L.c j μ : ℝ) := by exact_mod_cast h_eq_hyp_7536
          have hlt : μ < 0.76 * (L.a     : ℝ) := by
            simp only [IsAbsLePred30, Set.mem_setOf_eq, not_le] at hhi
            exact hhi
          have ha : (0 : ℝ) < L.a :=     L.a_pos
          have hg : contDef_50 (L.a : ℝ) e μ ≤ 3 * L.a := by
            refine max_le (by positivity) ?_
            have := abs_nonneg ((L.a     : ℝ) - e * μ)
            linarith
          rw [ConvexMeasureNs1886.mvpoly_poly_deriv_eq_zero_lem_38]
          nlinarith
        · simp [IsConvexMeasureLtPred14, Set.indicator_apply, hμ, hj1]
      · simp [IsConvexMeasureLtPred14, Set.indicator_apply, hμ]

end ArtinDedekindLSeries.ConvexMeasureNs1488
