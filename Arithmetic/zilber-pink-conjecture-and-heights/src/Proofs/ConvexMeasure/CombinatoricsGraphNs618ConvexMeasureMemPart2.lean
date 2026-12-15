module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod324

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs1460
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ}

theorem convex_measure_mem_lem_300 (hUI : U ⊆ matrix_linear_eq_lem_80 p) : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (artinGaloisDef_1432 U) = artinGaloisDef_1432 U := by
  funext μ
  by_cases hμ : μ ∈ U
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem (hUI hμ)]
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, artinGaloisDef_1432, Set.indicator_apply, hμ]

theorem convex_measure_lt_lem_92 (c : ℝ≥0) (γ : ℝ → ℝ≥0) : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c • γ) = c • AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ := by
  funext μ
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p <;> simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_apply, hμ]

theorem sum_mem_lem_1210 (a b : ℝ≥0) (γ γ' : ℝ → ℝ≥0) : primeIntegralPrimeDef p (a • γ) (b • γ') = a * b * primeIntegralPrimeDef p γ γ' := by
  unfold primeIntegralPrimeDef
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem sum_mem_lem_742 (hUI : U ⊆ matrix_linear_eq_lem_80 p) (n : ℕ) {f g : ℕ → ℝ → ℝ≥0} (cf cg : ℕ → ℝ≥0) (hf : ∀ i, f i = cf i • artinGaloisDef_1432 U)
    (hg : ∀ i, g i = cg i • artinGaloisDef_1432 U) :
    matrixMatrixDef_4 p n f g = (∑ i ∈ Finset.range n, (cf i * cg i : ℝ)) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  unfold matrixMatrixDef_4
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf, hg, convex_measure_lt_lem_92, convex_measure_lt_lem_92, convex_measure_mem_lem_300 hUI, sum_mem_lem_1210]

theorem sum_lt_lem_150 (A B : ℝ) {m n : ℕ} (hm : m < n) :
    ∑ i ∈ Finset.range n, (if i < m then A else if i = m then B else 0) = m * A + B := by
  obtain ⟨t, rfl⟩ : ∃ t, n = m + 1 + t := ⟨n - m - 1, by omega⟩
  induction t with
  | zero =>
    rw [Nat.add_zero, Finset.sum_range_succ, if_neg (lt_irrefl m), if_pos rfl]
    have : ∑ i ∈ Finset.range m, (if i < m then A else if i = m then B else 0) = ∑ _i ∈ Finset.range m, A :=
      Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.1 hi)
    rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  | succ t ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, ih (by omega), if_neg (by omega), if_neg (by omega), add_zero]

theorem measurable_le_lem_58 (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) :
    Measurable (artinGaloisDef_1432 U) ∧ ∀ μ, artinGaloisDef_1432 U μ ≤ (p : ℝ≥0) := by
  refine ⟨measurable_real_toNNReal.indicator hU, fun μ => ?_⟩
  by_cases hμ : μ ∈ U
  · have h := (hUI hμ).2
    simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    push_cast
    linarith
  · simp [artinGaloisDef_1432, hμ]

theorem convex_measure_eq_of_measurable_lem_44 (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {n : ℕ} {f : ℕ → ℝ → ℝ≥0} (cf : ℕ → ℝ≥0)
    (hf : ∀ i, f i = cf i • artinGaloisDef_1432 U) (hc1 : ∀ i, cf i ≤ 1) (h_exists_hyp_268 : ∀ i, cf (i + 1) ≤ cf i)
    (hz : ∀ i, n ≤ i → cf i = 0) : ConvexMeasureNs1910 n f := by
  obtain ⟨hmeas, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := measurable_le_lem_58 hU hUI
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · rw [hf]; exact hmeas.const_smul _
  · rw [hf, Pi.smul_apply, smul_eq_mul]
    calc cf i * artinGaloisDef_1432 U μ ≤ 1 * p := mul_le_mul (hc1 i) (supp_coeff_le_of_mvpoly_poly_lem_80 μ) (by positivity) zero_le_one
      _ = p := one_mul _
  · rw [hf, hf, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h_exists_hyp_268 i) (by positivity)
  · rw [hf, hz i hi, zero_smul]

theorem sum_lt_lem_72 {m n : ℕ} (hm : m < n) (x₀ x₁ y₀ y₁ : ℝ≥0) :
    ∑ i ∈ Finset.range n, (((if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) : ℝ) *
      ((if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) : ℝ)) = m * ((x₀ : ℝ) * y₀) + (x₁ : ℝ) * y₁ := by
  rw [← sum_lt_lem_150 ((x₀ : ℝ) * y₀) ((x₁ : ℝ) * y₁) hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem convex_measure_lt_lem_350 (m : ℕ) (i : ℕ) :
    IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i = (if i < m then 1 else if i = m then 1 else 0 : ℝ≥0) • artinGaloisDef_1432 U := by
  unfold IsPrimeZmodLtPred4
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h, Nat.lt_succ_of_lt h]
  · simp
  · simp [not_lt.2 h.le, h.ne', show ¬ i < m + 1 by omega]

theorem convex_measure_lt_lem_216 (m : ℕ) (i : ℕ) :
    IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i = (if i < m then 1 else if i = m then 0 else 0 : ℝ≥0) • artinGaloisDef_1432 U := by
  unfold IsPrimeZmodLtPred4
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem convex_measure_lt_lem_388 (m : ℕ) (ε : ℝ≥0) (i : ℕ) :
    IsConvexMeasureLtPred24 U m ε i = (if i < m then 1 else if i = m then 1 - ε else 0 : ℝ≥0) • artinGaloisDef_1432 U := by
  unfold IsConvexMeasureLtPred24
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem convex_measure_lt_lem_268 (m : ℕ) (ε : ℝ≥0) (i : ℕ) :
    IsZmodLtPred2 U m ε i = (if i < m then 1 else if i = m then ε else 0 : ℝ≥0) • artinGaloisDef_1432 U := by
  unfold IsZmodLtPred2
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem convex_measure_prop_of_measurable_lem_12 (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m n : ℕ} (hm : m < n) {f : ℕ → ℝ → ℝ≥0}
    (x₁ : ℝ≥0) (hx : x₁ ≤ 1) (hf : ∀ i, f i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • artinGaloisDef_1432 U) :
    ConvexMeasureNs1910 n f := by
  refine convex_measure_eq_of_measurable_lem_44 hU hUI _ hf (fun i => ?_) (fun i => ?_) (fun i hi => ?_)
  · split_ifs <;> simp [hx]
  · rcases lt_trichotomy (i + 1) m with h | h | h
    · simp [h, show i < m by omega]
    · simp [h, show i < m by omega, hx]
    · simp [not_lt.2 h.le, h.ne']
  · simp [show ¬ i < m by omega, show i ≠ m by omega]

end AnalyticZeroFree.Cone.ConvexMeasureNs1460
