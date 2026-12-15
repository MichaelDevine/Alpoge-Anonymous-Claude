module

public import Proofs.ConvexMeasure.IsSaturatedCoreArithmeticNs2290
public import Proofs.ConvexMeasure.GeneralPositionMeasurableIntegralLe
public import Proofs.ConvexMeasure.ConeMeasurableEq68
public import Proofs.ConvexMeasure.ConeConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1350
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.IsSaturated

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

theorem convex_measure_mem_lem_204 (hf : CoreArithmeticNs2290 p n ϖ f) {μ : ℝ} (h : 0 < f μ) :
    μ ∈ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) := by
  by_contra hμ
  have := hf.prop_fld_1660 μ hμ
  omega

theorem convex_measure_lt_of_measurable_lem_6 (hf : CoreArithmeticNs2290 p n ϖ f) (g : Fin (m + 1) → ℝ → ℝ≥0) (hg : ∀ i, Measurable (g i))
    (B : ℝ≥0) (hB : ∀ i μ, 0 < f μ → g i μ ≤ B) :
    IsConvexMeasureEqPred56 n (fun i j μ => if j < f μ then g i μ else 0) := by
  intro i
  refine ⟨fun j => ?_, ⟨B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact Measurable.ite (hf.measurable MeasurableSet.of_discrete) (hg i) measurable_const
  · dsimp only
    split_ifs with h
    · exact hB i μ (by omega)
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    dsimp only
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem convex_measure_eq_lem_3920 (hf : CoreArithmeticNs2290 p n ϖ f) : IsConvexMeasureEqPred56 n (CoreArithmeticNs1482 r m k f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if (i : ℕ) + j < t then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · unfold CoreArithmeticNs1482
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold CoreArithmeticNs1482
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold CoreArithmeticNs1482
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem convex_measure_eq_lem_4158 : IsConvexMeasureLePred148 p (CoreArithmeticNs1482 r m k f) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · unfold CoreArithmeticNs1482
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · unfold CoreArithmeticNs1482
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact le_rfl

theorem core_arithmetic_eq_lem_22696 : IsConvexMeasureEqPred56 n (0 : AbsAbsStruct m) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

def IsSumEqZeroPred36 (m : ℕ) (F : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 + x.2 < F then (m - (m - (x.1 + x.2)) - x.1, x.2 + x.1 - (m - (m - (x.1 + x.2)) - x.1)) else x

theorem sum_eq_zero_lem_196 (m n F : ℕ) (hF : F ≤ n) (c : ℕ → ℝ) :
    ∑ i : Fin (m + 1), ∑ j ∈ Finset.range n,
      (if (i : ℕ) + j < F then c ((i : ℕ) + j) * (((m - (m - ((i : ℕ) + j)) : ℕ) : ℝ) - 2 * ((i : ℕ) : ℝ)) else 0) = 0 := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n,
      (if i + j < F then c (i + j) * (((m - (m - (i + j)) : ℕ) : ℝ) - 2 * (i : ℝ)) else 0)) (m + 1)]
  rw [← Finset.sum_product' (Finset.range (m + 1)) (Finset.range n) (fun i j =>
      (if i + j < F then c (i + j) * (((m - (m - (i + j)) : ℕ) : ℝ) - 2 * (i : ℝ)) else 0))]
  refine Finset.sum_involution (fun x _ => IsSumEqZeroPred36 m F x) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    by_cases h : i + j < F
    · have e1 : m - (m - (i + j)) - i + (j + i - (m - (m - (i + j)) - i)) = i + j := by omega
      simp only [IsSumEqZeroPred36, if_pos h, e1]
      rw [Nat.cast_sub (by omega : i ≤ m - (m - (i + j)))]
      ring
    · simp only [IsSumEqZeroPred36, if_neg h, add_zero]
  · rintro ⟨i, j⟩ hx coeff_ne_zero_of_val_lem
    simp only [Finset.mem_product, Finset.mem_range] at hx
    by_cases h : i + j < F
    · simp only [IsSumEqZeroPred36, if_pos h]
      intro heq
      apply coeff_ne_zero_of_val_lem
      have hi : m - (m - (i + j)) - i = i := (Prod.mk.injEq _ _ _ _ ▸ heq).1
      simp only [if_pos h]
      have : ((m - (m - (i + j)) : ℕ) : ℝ) = 2 * (i : ℝ) := by
        have : m - (m - (i + j)) = 2 * i := by omega
        rw [this]; push_cast; ring
      rw [this, sub_self, mul_zero]
    · simp only [if_neg h] at coeff_ne_zero_of_val_lem
      exact absurd rfl coeff_ne_zero_of_val_lem
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    unfold IsSumEqZeroPred36
    split_ifs with h
    · simp only
      constructor <;> omega
    · exact hx
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    unfold IsSumEqZeroPred36
    by_cases h : i + j < F
    · have e1 : m - (m - (i + j)) - i + (j + i - (m - (m - (i + j)) - i)) = i + j := by omega
      simp only [if_pos h, e1]
      ext <;> simp only <;> omega
    · simp only [if_neg h]

theorem measurable_eq_lem_68 : MeasurableSet (matrix_linear_eq_lem_80 p) := AnalyticZeroFree.Cone.measurable_eq_lem_68

theorem integrable_eq_of_measurable_lem_34 {a b : ℝ → ℝ≥0} (ha : Measurable a) (hb : Measurable b)
    (hA : ∃ B : ℝ≥0, ∀ μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p a μ ≤ B) (hB : ∃ B : ℝ≥0, ∀ μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p b μ ≤ B) :
    Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p a μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p b μ : ℝ)) (zmodDef_38 p) := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  have hm : Measurable fun μ => AnalyticZeroFree.core_arithmetic_prop_lem_2 p a μ * AnalyticZeroFree.core_arithmetic_prop_lem_2 p b μ :=
    (show Measurable (AnalyticZeroFree.core_arithmetic_prop_lem_2 p a) from ha.indicator measurable_eq_lem_68).mul
      (show Measurable (AnalyticZeroFree.core_arithmetic_prop_lem_2 p b) from hb.indicator measurable_eq_lem_68)
  have := AnalyticZeroFree.Cone.ConvexMeasureNs794.GeneralPosition.integrable_prop_of_measurable_abs_lem_14 (p := p) hm ⟨A * B, fun μ => mul_le_mul' (hA μ) (hB μ)⟩
  simpa using this

theorem convex_measure_le_of_measurable_lem_2 {g : ℝ → ℝ≥0} (h : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) : ∃ B : ℝ≥0, ∀ μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ ≤ B := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun μ => ?_⟩
  unfold AnalyticZeroFree.core_arithmetic_prop_lem_2 Set.indicator
  split_ifs
  · exact hB μ
  · exact zero_le

theorem convex_measure_le_lem_1432 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) : ∃ B : ℝ≥0, ∀ μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => μ.toNNReal) μ ≤ B := by
  refine ⟨p, fun μ => ?_⟩
  unfold AnalyticZeroFree.core_arithmetic_prop_lem_2 Set.indicator
  split_ifs with h
  · have h' := AnalyticZeroFree.Cone.convex_measure_le_lem_700 hW h
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [h'.1])]
    push_cast; exact h'.2.le
  · exact zero_le

theorem convex_measure_le_lem_2402 {a : AbsAbsStruct m} (ha : IsConvexMeasureEqPred56 n a) (i : Fin (m + 1)) (j : ℕ) :
    ∃ B : ℝ≥0, ∀ μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i j) μ ≤ B := by
  obtain ⟨B, hB⟩ := (ha i).2.1
  exact convex_measure_le_of_measurable_lem_2 ⟨B, fun μ => hB j μ⟩

theorem integrable_sum_mem_lem {a b : AbsAbsStruct m} (ha : IsConvexMeasureEqPred56 n a) (hb : IsConvexMeasureEqPred56 n b) :
    Integrable (fun μ => ∑ i, ∑ j ∈ Finset.range n, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i j) μ : ℝ))
      (zmodDef_38 p) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_eq_of_measurable_lem_34 ((ha i).1 j) ((hb i).1 j) (convex_measure_le_lem_2402 ha i j) (convex_measure_le_lem_2402 hb i j)

theorem sum_integral_mem_lem_40 {a b : AbsAbsStruct m} (ha : IsConvexMeasureEqPred56 n a) (hb : IsConvexMeasureEqPred56 n b) :
    primeSumPrimeDef p n a b =
      ∫ μ, ∑ i, ∑ j ∈ Finset.range n, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i j) μ : ℝ) ∂zmodDef_38 p := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_eq_of_measurable_lem_34 ((ha i).1 j) ((hb i).1 j) (convex_measure_le_lem_2402 ha i j) (convex_measure_le_lem_2402 hb i j)]
  unfold primeSumPrimeDef AnalyticZeroFree.Cone.matrixMatrixDef_4
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ =>
    integrable_eq_of_measurable_lem_34 ((ha i).1 j) ((hb i).1 j) (convex_measure_le_lem_2402 ha i j) (convex_measure_le_lem_2402 hb i j)]
  rfl

theorem sum_integral_mem_lem_14 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {a : AbsAbsStruct m} (ha : IsConvexMeasureEqPred56 n a) :
    sumPrimeDef_10 p n a = ∫ μ, 2 * ∑ i, ArtinDedekindLSeries.ConvexMeasureNs188.rho m i * ∑ j ∈ Finset.range n,
      (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ) ∂zmodDef_38 p := by
  have hI : ∀ i j, Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i j) μ : ℝ) *
      (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (zmodDef_38 p) := fun i j =>
    integrable_eq_of_measurable_lem_34 ((ha i).1 j) measurable_id.real_toNNReal (convex_measure_le_lem_2402 ha i j) (convex_measure_le_lem_1432 hW)
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => hI i j).const_mul _]
  unfold sumPrimeDef_10
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hI i j]
  rfl

theorem integrable_integral_eq_zero_lem_2 (a b : AbsAbsStruct m) : primePrimeDef_12 p n a b = primeSumPrimeDef p n (a ∘ Fin.rev) b := by
  unfold primePrimeDef_12 primeSumPrimeDef
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp [Function.comp, Fin.rev_rev]

theorem integral_eq_of_integrable_lem_2 {A B C D E : ℝ → ℝ} (hA : Integrable A (zmodDef_38 p)) (hB : Integrable B (zmodDef_38 p))
    (hC : Integrable C (zmodDef_38 p)) (hD : Integrable D (zmodDef_38 p)) (hE : Integrable E (zmodDef_38 p)) (c : ℝ)
    (h : ∀ x, A x + A x + B x + C x - D x - c * E x = 0) :
    (∫ x, A x ∂zmodDef_38 p) + (∫ x, A x ∂zmodDef_38 p) + (∫ x, B x ∂zmodDef_38 p) + (∫ x, C x ∂zmodDef_38 p)
      - (∫ x, D x ∂zmodDef_38 p) = c * ∫ x, E x ∂zmodDef_38 p := by
  have h0 : ∫ x, (A x + A x + B x + C x - D x - c * E x) ∂zmodDef_38 p = 0 := by
    simp only [h, integral_zero]
  have e1 : ∫ x, (A x + A x + B x + C x - D x - c * E x) ∂zmodDef_38 p =
      (∫ x, (A x + A x + B x + C x - D x) ∂zmodDef_38 p) - ∫ x, c * E x ∂zmodDef_38 p :=
    integral_sub (((hA.add hA).add hB).add hC |>.sub hD) (hE.const_mul c)
  have e2 : ∫ x, (A x + A x + B x + C x - D x) ∂zmodDef_38 p =
      (∫ x, (A x + A x + B x + C x) ∂zmodDef_38 p) - ∫ x, D x ∂zmodDef_38 p :=
    integral_sub (((hA.add hA).add hB).add hC) hD
  have matrix_linear_eq_lem_9940 : ∫ x, (A x + A x + B x + C x) ∂zmodDef_38 p = (∫ x, (A x + A x + B x) ∂zmodDef_38 p) + ∫ x, C x ∂zmodDef_38 p :=
    integral_add ((hA.add hA).add hB) hC
  have matrix_linear_eq_lem_662 : ∫ x, (A x + A x + B x) ∂zmodDef_38 p = (∫ x, (A x + A x) ∂zmodDef_38 p) + ∫ x, B x ∂zmodDef_38 p :=
    integral_add (hA.add hA) hB
  have matrix_linear_eq_lem_8308 : ∫ x, (A x + A x) ∂zmodDef_38 p = (∫ x, A x ∂zmodDef_38 p) + ∫ x, A x ∂zmodDef_38 p := integral_add hA hA
  have core_arithmetic_eq_lem_18972 : ∫ x, c * E x ∂zmodDef_38 p = c * ∫ x, E x ∂zmodDef_38 p := integral_const_mul c _
  linarith

theorem core_arithmetic_eq_zero_of_prime_lem_8 (b : AbsAbsStruct m) : primePrimeDef_12 p n (0 : AbsAbsStruct m) b = 0 := by
  simp [primePrimeDef_12, primeSumPrimeDef, AnalyticZeroFree.Cone.matrixMatrixDef_4, primeIntegralPrimeDef, AnalyticZeroFree.core_arithmetic_prop_lem_2]

theorem integrable_sum_mem_lem_4 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {a : AbsAbsStruct m} (ha : IsConvexMeasureEqPred56 n a) :
    Integrable (fun μ => 2 * ∑ i, ArtinDedekindLSeries.ConvexMeasureNs188.rho m i * ∑ j ∈ Finset.range n,
      (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (zmodDef_38 p) :=
  (integrable_finsetSum _ fun i _ => (integrable_finsetSum _ fun j _ =>
    integrable_eq_of_measurable_lem_34 ((ha i).1 j) measurable_id.real_toNNReal (convex_measure_le_lem_2402 ha i j) (convex_measure_le_lem_1432 hW)).const_mul _).const_mul 2

end ArtinDedekindLSeries.ConvexMeasureNs1350
