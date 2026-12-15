module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.ConvexMeasureNs1530LocalMeasurableLt18
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ConvexMeasureNs828ConvexMeasure716
public import Proofs.ConvexMeasure.IsSaturatedConvexMeasureEq
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.ConvexMeasure.ConeConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs2214
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

open Classical in
theorem convex_measure_prop_of_measurable_lem_8 {r m k n : ℕ} {d : ℝ → ℕ} (hdm : Measurable d) (hdn : ∀ μ, d μ ≤ n) (i : Fin (m + 1)) :
    ConvexMeasureNs1910 n (IsSaturated.CoreArithmeticNs1482 r m k d i) := by
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSaturated.CoreArithmeticNs1482
    exact (measurable_from_nat (f := fun e : ℕ => if (i : ℕ) + j < e then
      ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hdm
  · unfold IsSaturated.CoreArithmeticNs1482
    split_ifs
    · exact_mod_cast (by omega : 5 * r - k + (m - (i : ℕ) - j) ≤ 5 * r + m)
    · exact zero_le'
  · unfold IsSaturated.CoreArithmeticNs1482
    split_ifs with h1 h2
    · exact_mod_cast (by omega : 5 * r - k + (m - (i : ℕ) - (j + 1)) ≤ 5 * r - k + (m - (i : ℕ) - j))
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · funext μ
    unfold IsSaturated.CoreArithmeticNs1482
    rw [if_neg (by have := hdn μ; omega)]
    rfl

theorem convex_measure_eq_lem_3920 {r m k n : ℕ} {d : ℝ → ℕ} (hdm : Measurable d) (hdn : ∀ μ, d μ ≤ n) :
    IsConvexMeasureEqPred56 n (IsSaturated.CoreArithmeticNs1482 r m k d) := fun i => convex_measure_prop_of_measurable_lem_8 hdm hdn i

theorem convex_measure_eq_lem_4156 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (c : ℝ≥0) :
    ConvexMeasureNs1910 n (fun j μ => a j μ / c) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  refine ⟨fun j => ?_, ⟨B / c, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [div_eq_mul_inv]
    exact (h1 j).mul_const _
  · simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hB j μ) zero_le'
  · simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (h3 j μ) zero_le'
  · funext μ
    simp [h4 j hj]

theorem convex_measure_prop_lem_1082 {r n : ℕ} (k : ℕ) (g : CoreArithmeticNs2422) {f : ℕ → ℕ} (matrix_eq_lem_224 : ∀ i, f i ≤ n) :
    IsConvexMeasureEqPred56 n (IsSaturated.core_arithmetic_eq_lem_18000 r k (IsSaturated.CoreArithmeticNs1482 r (r - k) k (absSumZmodDef g f))) :=
  IsSaturated.convex_measure_le_lem_3550 (convex_measure_eq_lem_3920 (ConvexMeasureNs1530.measurable_prime_le_lem_4 g f) (ConvexMeasureNs1530.convex_measure_le_lem_912 g matrix_eq_lem_224))

def IsConvexMeasureLePred42 (r k : ℕ) (g : CoreArithmeticNs2422) (f : ℕ → ℕ) : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  fun α j μ => IsSaturated.core_arithmetic_eq_lem_18000 r k (IsSaturated.CoreArithmeticNs1482 r (r - k) k (absSumZmodDef g f)) α.2 j μ / (10 * r : ℝ≥0)

theorem convex_measure_prop_lem_1556 {r n : ℕ} (k : ℕ) (g : CoreArithmeticNs2422) {f : ℕ → ℕ} (matrix_eq_lem_224 : ∀ i, f i ≤ n) (α : Unit × Fin (r + 1)) :
    ConvexMeasureNs1910 n (IsConvexMeasureLePred42 r k g f α) := by
  exact convex_measure_eq_lem_4156 (convex_measure_prop_lem_1082 k g matrix_eq_lem_224 α.2) (10 * r : ℝ≥0)

theorem convex_measure_le_lem_1416 {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) (g : CoreArithmeticNs2422) (f : ℕ → ℕ) (α : Unit × Fin (r + 1)) (j : ℕ)
    (μ : ℝ) : IsConvexMeasureLePred42 r k g f α j μ ≤ 1 := by
  have h_step_hyp_48100 : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  have h_mem_hyp_1110 : ∀ i j μ, IsSaturated.CoreArithmeticNs1482 r (r - k) k (absSumZmodDef g f) i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
    intro i j μ
    unfold IsSaturated.CoreArithmeticNs1482
    split_ifs
    · exact_mod_cast (by omega : 5 * r - k + (r - k - (i : ℕ) - j) ≤ 6 * r)
    · exact zero_le'
  have matrix_linear_eq_lem_8968 : IsSaturated.core_arithmetic_eq_lem_18000 r k (IsSaturated.CoreArithmeticNs1482 r (r - k) k (absSumZmodDef g f)) α.2 j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
    unfold IsSaturated.core_arithmetic_eq_lem_18000
    split_ifs
    · exact h_mem_hyp_1110 _ _ _
    · exact zero_le'
  unfold IsConvexMeasureLePred42
  rw [div_le_one h_step_hyp_48100]
  exact matrix_linear_eq_lem_8968.trans (by exact_mod_cast (by omega : 6 * r ≤ 10 * r))

theorem prime_le_lem_42 (r k : ℕ) (g : CoreArithmeticNs2422) (f : ℕ → ℕ) (α : Unit × Fin (r + 1)) : g.CoreArithmeticNs2604 (IsConvexMeasureLePred42 r k g f α) := by
  constructor
  · intro m i hi μ hμ μ' hμ'
    unfold IsConvexMeasureLePred42 IsSaturated.core_arithmetic_eq_lem_18000 IsSaturated.CoreArithmeticNs1482
    rw [ArtinDedekindLSeries.ConvexMeasureNs828.convex_measure_eq_lem_4600 g f hi hμ, ArtinDedekindLSeries.ConvexMeasureNs828.convex_measure_eq_lem_4600 g f hi hμ']
  · intro m μ hμ
    unfold IsConvexMeasureLePred42 IsSaturated.core_arithmetic_eq_lem_18000 IsSaturated.CoreArithmeticNs1482
    rw [ArtinDedekindLSeries.ConvexMeasureNs828.convex_measure_eq_zero_lem_806 g f hμ]
    simp

theorem convex_measure_prop_of_prime_zmod_lem_2 {r k n : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) (g : CoreArithmeticNs2422) {f : ℕ → ℕ} (matrix_eq_lem_224 : ∀ i, f i ≤ n)
    (P : Nat.Primes) {E : towerBound → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) :
    (10 * r : ℝ≥0) • CoreArithmeticNs32.primeZmodDef_48 (w := w) P n (fun φ l => IsConvexMeasureLePred42 r k g f (φ, l)) E (some 0) =
      primeZmodDef_14 (w := w) n (IsSaturated.core_arithmetic_eq_lem_18000 r k (IsSaturated.CoreArithmeticNs1482 r (r - k) k (absSumZmodDef g f))) P E := by
  have h_step_hyp_48100 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  unfold CoreArithmeticNs32.primeZmodDef_48 primeZmodDef_14
  split_ifs with h7
  · have prod_prop_lem : ∀ u : Unit → (w.core P).W'.M.F, core_arithmetic_prop_lem_1546 Finset.univ u = u () := by
      intro u
      unfold core_arithmetic_prop_lem_1546
      rw [Finset.univ_unique, Finset.toList_singleton]
      simp [CoreArithmeticNs3666.convex_measure_eq_lem_2852]
    rw [prod_prop_lem]
    show (10 * r : ℝ≥0) • zmodZmodDef_46 (w.sys P h7) n (fun l : Fin (r + 1) => IsConvexMeasureLePred42 r k g f ((), l))
      (fun o l => E o ((), l)) 0 = _
    unfold zmodZmodDef_46
    have h_step_hyp_22448 : (fun ω => sumDef_528 (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) (fun l : Fin (r + 1) => E ω ((), l))) =
        fun ω l => E ω ((), l) := by
      funext ω
      rw [Int.cast_zero]
      unfold sumDef_528
      rw [ArtinDedekindLSeries.ConvexMeasureNs188.matrix_ne_lem_16, Matrix.one_mulVec]
    rw [h_step_hyp_22448]
    let e : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun z l => z ((), l), invFun := fun z x => z x.2,
        left_inv := fun z => funext fun x => by cases x; rfl, right_inv := fun z => rfl }
    have hF : MatrixLinearNs1134 fun ω l => E ω ((), l) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE e
    rw [← AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_190 (S := w.sys P h7) (hA := fun l => convex_measure_prop_lem_1556 k g matrix_eq_lem_224 ((), l))
      (t := (10 * r : ℝ≥0)) (hF := hF)]
    congr 1
    funext l j μ
    show (10 * r : ℝ≥0) * IsConvexMeasureLePred42 r k g f ((), l) j μ = _
    unfold IsConvexMeasureLePred42
    exact mul_div_cancel₀ _ h_step_hyp_48100
  · simp

theorem convex_measure_prop_of_prime_lem_16 {r k n : ℕ} (g : CoreArithmeticNs2422) {f : ℕ → ℕ} (matrix_eq_lem_224 : ∀ i, f i ≤ n) (P : Nat.Primes) :
    Eqv (primeZmodDef_14 (w := w) n (IsSaturated.core_arithmetic_eq_lem_18000 r k (IsSaturated.CoreArithmeticNs1482 r (r - k) k (absSumZmodDef g f))) P) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [primeZmodDef_14, dif_pos h]
    exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 (w.sys P h) (convex_measure_prop_lem_1082 k g matrix_eq_lem_224)).eqv γ _ (ConvexMeasureNs1530.convex_measure_eq_of_zmod_lem_340 hE)
  · simp only [primeZmodDef_14, dif_neg h]
    first
    | exact convex_measure_eq_zero_lem_972 γ
    | simp

theorem convex_measure_le_lem_1302 (g : CoreArithmeticNs2422) {f : ℕ → ℕ} {n : ℕ} (matrix_eq_lem_224 : ∀ i, f i ≤ n) : ConvexMeasureNs1910 n (IsSumLtPred18 g f) := by
  exact ArtinDedekindLSeries.ConvexMeasureNs828.convex_measure_lt_lem_14 g f matrix_eq_lem_224

theorem prime_ne_zero_lem_22 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : IsSumLtPred18 g f j μ ≤ 1 := by
  rw [ArtinDedekindLSeries.ConvexMeasureNs828.convex_measure_eq_lem_6538]
  unfold IsSaturated.propIndicator
  split_ifs <;> simp

end ArtinDedekindLSeries.Full.ConvexMeasureNs2214
