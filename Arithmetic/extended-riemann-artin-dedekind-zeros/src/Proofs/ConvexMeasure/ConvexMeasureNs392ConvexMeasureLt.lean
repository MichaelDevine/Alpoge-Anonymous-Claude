module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs392
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

section h_step_hyp_28796

private theorem convex_measure_lt_lem_316 {g : CoreArithmeticNs2422} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.absDef_114 i) (hj : μ ∈ g.absDef_114 j) : i = j := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.absDef_114 a → μ ∈ g.absDef_114 b → False := by
    intro a b hab ha hb
    unfold CoreArithmeticNs2422.absDef_114 at ha hb
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have h1 : Real.exp (((a : ℝ) + 1) * g.η) ≤ Real.exp ((b : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab' g.val_fld_6058.le)
    have h2 := mul_le_mul_of_nonneg_left h1 g.val_fld_5168.le
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

open Classical in
private theorem convex_measure_eq_lem_3936 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) {r : ℕ} (hr : 1 ≤ r) (l : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (10 * r : ℝ≥0) * IsSumLtPred10 g f r l j μ = IsSaturated.IsPolynomialRingsExistsPred124 r (absSumZmodDef g f) l j μ := by
  have h_step_hyp_48100 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  unfold IsSumLtPred10 IsSaturated.IsPolynomialRingsExistsPred124 absSumZmodDef
  by_cases hμ : ∃ i ∈ Finset.range g.K, μ ∈ g.absDef_114 i
  · obtain ⟨i₀, hi₀, hμ₀⟩ := hμ
    have hoff : ∀ i ∈ Finset.range g.K, i ≠ i₀ → μ ∉ g.absDef_114 i := fun i _ coeff_ne_zero_of_val_lem h_step_hyp_31552 =>
      coeff_ne_zero_of_val_lem (convex_measure_lt_lem_316 h_step_hyp_31552 hμ₀)
    rw [Finset.sum_eq_single i₀ (fun i hi coeff_ne_zero_of_val_lem => by
      split_ifs
      · rw [Set.indicator_of_notMem (hoff i hi coeff_ne_zero_of_val_lem), _root_.smul_zero]
      · rfl) (fun h => absurd hi₀ h)]
    rw [Finset.sum_eq_single i₀ (fun i hi coeff_ne_zero_of_val_lem => by rw [if_neg (hoff i hi coeff_ne_zero_of_val_lem)]) (fun h => absurd hi₀ h)]
    rw [if_pos hμ₀]
    split_ifs with hj
    · rw [Set.indicator_of_mem hμ₀, Pi.one_apply, smul_eq_mul, mul_one, mul_div_cancel₀ _ h_step_hyp_48100]
    · exact mul_zero _
  · push_neg at hμ
    have h0 : ∀ i ∈ Finset.range g.K, (if μ ∈ g.absDef_114 i then f i else 0) = 0 := fun i hi => by
      rw [if_neg (hμ i hi)]
    rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero (fun i hi => by
      split_ifs
      · rw [Set.indicator_of_notMem (hμ i hi), _root_.smul_zero]
      · rfl)]
    simp

open Classical in
private theorem convex_measure_prop_lem_364 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) {r n : ℕ} (matrix_eq_lem_224 : ∀ i, f i ≤ n) (l : Fin (r + 1)) :
    ConvexMeasureNs1910 n (IsSaturated.IsPolynomialRingsExistsPred124 r (absSumZmodDef g f) l) := by
  have hmeas : Measurable (absSumZmodDef g f) := by
    unfold absSumZmodDef
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite (by unfold CoreArithmeticNs2422.absDef_114; exact measurableSet_Ioc) measurable_const measurable_const
  have hle : ∀ μ, absSumZmodDef g f μ ≤ n := by
    intro μ
    unfold absSumZmodDef
    by_cases hμ : ∃ i ∈ Finset.range g.K, μ ∈ g.absDef_114 i
    · obtain ⟨i₀, hi₀, hμ₀⟩ := hμ
      rw [Finset.sum_eq_single i₀ (fun i _ coeff_ne_zero_of_val_lem => by
        rw [if_neg (fun h_step_hyp_31552 => coeff_ne_zero_of_val_lem (convex_measure_lt_lem_316 h_step_hyp_31552 hμ₀))]) (fun h => absurd hi₀ h), if_pos hμ₀]
      exact matrix_eq_lem_224 i₀
    · push_neg at hμ
      rw [Finset.sum_eq_zero fun i hi => by rw [if_neg (hμ i hi)]]
      exact Nat.zero_le _
  refine ⟨fun j => ?_, ⟨(6 * r : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSaturated.IsPolynomialRingsExistsPred124
    exact (measurable_from_nat (f := fun d : ℕ => if j < d then
      (((5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - d) : ℕ) : ℝ≥0)) else 0)).comp hmeas
  · unfold IsSaturated.IsPolynomialRingsExistsPred124
    split_ifs
    · have : (5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - absSumZmodDef g f μ) : ℕ) ≤ 6 * r := by omega
      exact_mod_cast this
    · exact zero_le'
  · unfold IsSaturated.IsPolynomialRingsExistsPred124
    split_ifs with h1 h2
    · have : (5 * r + (r - ((l : ℕ) + (j + 1))) - ((l : ℕ) + (j + 1) + 1 - absSumZmodDef g f μ) : ℕ) ≤
          5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - absSumZmodDef g f μ) := by omega
      exact_mod_cast this
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · funext μ
    unfold IsSaturated.IsPolynomialRingsExistsPred124
    rw [if_neg (by have := hle μ; omega)]
    rfl

private theorem convex_measure_prop_lem_1616 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) {r n : ℕ} (hr : 1 ≤ r) (matrix_eq_lem_224 : ∀ i, f i ≤ n)
    (l : Fin (r + 1)) : ConvexMeasureNs1910 n (IsSumLtPred10 g f r l) := by
  have h_step_hyp_48100 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  have heq : IsSumLtPred10 g f r l = fun j μ => (10 * r : ℝ≥0)⁻¹ * IsSaturated.IsPolynomialRingsExistsPred124 r (absSumZmodDef g f) l j μ := by
    funext j μ
    rw [← convex_measure_eq_lem_3936 g f hr l j μ, ← mul_assoc, inv_mul_cancel₀ h_step_hyp_48100, one_mul]
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := convex_measure_prop_lem_364 g f matrix_eq_lem_224 l
  rw [heq]
  refine ⟨fun j => (h1 j).const_mul _, ⟨(10 * r : ℝ≥0)⁻¹ * B, fun j μ => mul_le_mul_of_nonneg_left (hB j μ) zero_le'⟩,
    fun j μ => mul_le_mul_of_nonneg_left (h3 j μ) zero_le', fun j hj => ?_⟩
  funext μ
  show (10 * r : ℝ≥0)⁻¹ * IsSaturated.IsPolynomialRingsExistsPred124 r (absSumZmodDef g f) l j μ = 0
  rw [h4 j hj]
  simp

end h_step_hyp_28796

theorem convex_measure_prop_of_prime_zmod_lem_18 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) {r n : ℕ} (hr : 1 ≤ r) (matrix_eq_lem_224 : ∀ i, f i ≤ n) (P : Nat.Primes)
    {E : towerBound → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) :
    (10 * r : ℝ≥0) • CoreArithmeticNs32.primeZmodDef_48 (w := w) P n (fun _ : Unit => fun l : Fin (r + 1) => IsSumLtPred10 g f r l) E (some 0) =
      primeZmodDef_14 (w := w) n (IsSaturated.IsPolynomialRingsExistsPred124 r (absSumZmodDef g f)) P E := by
  unfold CoreArithmeticNs32.primeZmodDef_48 primeZmodDef_14
  split_ifs with h7
  · have prod_prop_lem : ∀ u : Unit → (w.core P).W'.M.F, core_arithmetic_prop_lem_1546 Finset.univ u = u () := by
      intro u
      unfold core_arithmetic_prop_lem_1546
      rw [Finset.univ_unique, Finset.toList_singleton]
      simp [CoreArithmeticNs3666.convex_measure_eq_lem_2852]
    rw [prod_prop_lem]
    show (10 * r : ℝ≥0) • zmodZmodDef_46 (w.sys P h7) n (fun l : Fin (r + 1) => IsSumLtPred10 g f r l)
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
    rw [← AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_190 (S := w.sys P h7) (hA := fun l => convex_measure_prop_lem_1616 g f hr matrix_eq_lem_224 l) (t := (10 * r : ℝ≥0)) (hF := hF)]
    congr 1
    funext l j μ
    exact convex_measure_eq_lem_3936 g f hr l j μ
  · simp

end ArtinDedekindLSeries.Full.ConvexMeasureNs392
