module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableLogNePart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasurePrimePart5
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart20
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618WittSubspaceExists

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace Chain2

def IsWittSubspaceExistsPred156 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (S l : ℝ)
    (e : ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (B err : ℝ) : Prop :=
  w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => e (μ / l)) β (fun _ => q) B err

theorem log_le_lem_146 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (β : L ≃ₐ[ℚ] L) (S G CoreArithmeticNs428 l B err : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (e : ℝ → ℝ≥0),
    w.ConvexMeasureNs2052 ω S G → w.artinGaloisDef_1328 ≤ CoreArithmeticNs428 → 2 ≤ CoreArithmeticNs428 → CoreArithmeticNs428 ^ c ≤ S → Real.log S ≤ CoreArithmeticNs428 → (∀ P ∈ ω.S, Real.log P ≤ CoreArithmeticNs428) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → AnalyticZeroFree.Chain2.ConvexMeasureNs1166 l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ CoreArithmeticNs428 ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * CoreArithmeticNs428 → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    IsWittSubspaceExistsPred156 w ω S l e β q₀ B err →
    IsWittSubspaceExistsPred156 w ω S l (convex_measure_eq_lem_5644 k e) β q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (convex_measure_eq_lem_5644 k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * CoreArithmeticNs428 ^ c)
      (err + 10 / S) := by
  obtain ⟨c, hc⟩ := AnalyticZeroFree.Field.Quantitative.measurable_log_ne_zero_lem L
  refine ⟨c, fun w ω β S G CoreArithmeticNs428 l B err k b q q₀ _ _ e hreg prop_fld_2202 hL hLc hS hP hl h_eq_hyp_7112 he h_le_hyp_7330 prop_fld_1940 h_lt_hyp_880 hb hbL hbq hq hB
    h_sum_hyp_8 hq₀ h => ?_⟩
  have hS0 : (0 : ℝ) < S := by linarith [hreg.1.1]
  have h_ne_zero_hyp_608 : 0 < l := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hem, he1, hex, core_arithmetic_eq_lem_4516⟩ := he
  have h_eq_hyp_9734 : (fun μ => AnalyticZeroFree.Chain2.IsConvexMeasureLtPred40 l e μ / l.toNNReal) = fun μ => e (μ / l) :=
    funext (AnalyticZeroFree.Chain2.integral_lt_lem_10 h_ne_zero_hyp_608 e)
  have h_eq_hyp_3864 : (fun μ => convex_measure_eq_lem_5644 k (AnalyticZeroFree.Chain2.IsConvexMeasureLtPred40 l e) μ / l.toNNReal) = fun μ => convex_measure_eq_lem_5644 k e (μ / l) := by
    rw [AnalyticZeroFree.Chain2.convex_measure_eq_lem_2778 h_ne_zero_hyp_608]; exact funext (AnalyticZeroFree.Chain2.integral_lt_lem_10 h_ne_zero_hyp_608 _)
  have hmeas : Measurable (AnalyticZeroFree.Chain2.IsConvexMeasureLtPred40 l e) := by
    unfold AnalyticZeroFree.Chain2.IsConvexMeasureLtPred40
    exact measurable_const.mul (hem.comp (measurable_id.div_const l))
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ μ, (AnalyticZeroFree.Chain2.IsConvexMeasureLtPred40 l e μ : ℝ) ≤ l := fun μ => by
    have := he1 (μ / l)
    simp only [AnalyticZeroFree.Chain2.IsConvexMeasureLtPred40, NNReal.coe_mul, Real.coe_toNNReal l h_ne_zero_hyp_608.le]
    nlinarith [(e (μ / l)).2, NNReal.coe_le_coe.mpr this]
  have h_eq_hyp_9392 : ∀ μ, 0 ≤ μ → (AnalyticZeroFree.Chain2.IsConvexMeasureLtPred40 l e μ : ℝ) ≤ μ := fun μ hμ => by
    have := hex (μ / l) (div_nonneg hμ h_ne_zero_hyp_608.le)
    simp only [AnalyticZeroFree.Chain2.IsConvexMeasureLtPred40, NNReal.coe_mul, Real.coe_toNNReal l h_ne_zero_hyp_608.le]
    calc l * (e (μ / l) : ℝ) ≤ l * (μ / l) := mul_le_mul_of_nonneg_left this h_ne_zero_hyp_608.le
      _ = μ := by field_simp
  have hsupp : ∀ μ, AnalyticZeroFree.Chain2.IsConvexMeasureLtPred40 l e μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ hμ => by
    have coeff_ne_zero_of_val_lem : e (μ / l) ≠ 0 := fun h0 => hμ (by simp [AnalyticZeroFree.Chain2.IsConvexMeasureLtPred40, h0])
    obtain ⟨h1, h2⟩ := core_arithmetic_eq_lem_4516 _ coeff_ne_zero_of_val_lem
    constructor
    · exact (div_le_div_iff_of_pos_right h_ne_zero_hyp_608).mp h1
    · have := (div_le_iff₀ h_ne_zero_hyp_608).mp h2; linarith
  have core_arithmetic_prop_lem_2620 : w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) =>
      convexMeasureDef_644 fun μ => AnalyticZeroFree.Chain2.IsConvexMeasureLtPred40 l e μ / l.toNNReal) β (fun _ => q₀) B err := by
    rw [h_eq_hyp_9734]; exact h
  have h1 := hc w ω β S G CoreArithmeticNs428 l B err k b q q₀ (AnalyticZeroFree.Chain2.IsConvexMeasureLtPred40 l e) hreg prop_fld_2202 hL hLc hS hP hl h_eq_hyp_7112 hmeas supp_coeff_le_of_mvpoly_poly_lem_80 h_eq_hyp_9392
    hsupp h_le_hyp_7330 prop_fld_1940 h_lt_hyp_880 hb hbL hbq hq hB h_sum_hyp_8 hq₀ core_arithmetic_prop_lem_2620
  rw [h_eq_hyp_3864] at h1
  unfold IsWittSubspaceExistsPred156
  refine AnalyticZeroFree.Field.Quantitative.Chain2.convex_measure_prop_of_prime_lem_24 w h1 (le_of_eq ?_) le_rfl
  rw [AnalyticZeroFree.Chain2.convex_measure_eq_lem_2778 h_ne_zero_hyp_608, AnalyticZeroFree.Chain2.integral_eq_lem_194 h_ne_zero_hyp_608, AnalyticZeroFree.Chain2.integral_eq_lem_194 h_ne_zero_hyp_608]
  field_simp

end Chain2

end AnalyticZeroFree.Field.Quantitative
