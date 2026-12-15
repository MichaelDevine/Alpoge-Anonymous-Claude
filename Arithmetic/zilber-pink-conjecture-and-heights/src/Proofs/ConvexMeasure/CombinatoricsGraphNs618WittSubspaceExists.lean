module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableLogNe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart7
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart20

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
namespace Chain2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def IsWittSubspaceExistsPred156 (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (S l : ℝ) (e : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (B err : ℝ) : Prop :=
  w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => e (μ / l)) (fun _ => q) B err

def ConvexMeasureNs1166 (l : ℝ) (e : ℝ → ℝ≥0) : Prop :=
  Measurable e ∧ (∀ x, e x ≤ 1) ∧ (∀ x, 0 ≤ x → (e x : ℝ) ≤ x) ∧ ∀ x, e x ≠ 0 → x ∈ Set.Icc (1 / l) 2

theorem ConvexMeasureNs1166.convex_measure_eq_lem_5644 {l : ℝ} {e : ℝ → ℝ≥0} (h : ConvexMeasureNs1166 l e) (k : ℕ) : ConvexMeasureNs1166 l (convex_measure_eq_lem_5644 k e) := by
  obtain ⟨hm, h1, hx, hs⟩ := h
  refine ⟨measurable_le_lem_32 k hm, fun x => (convex_measure_eq_zero_lem_1002 k e x).trans (h1 x),
    fun x hx0 => (NNReal.coe_le_coe.mpr (convex_measure_eq_zero_lem_1002 k e x)).trans (hx x hx0), fun x coeff_ne_zero_of_val_lem => hs x ?_⟩
  intro h0
  apply coeff_ne_zero_of_val_lem
  exact le_antisymm ((convex_measure_eq_zero_lem_1002 k e x).trans h0.le) (by positivity)

theorem ConvexMeasureNs1166.iterate {l : ℝ} {e : ℝ → ℝ≥0} (h : ConvexMeasureNs1166 l e) (k n : ℕ) :
    ConvexMeasureNs1166 l ((AnalyticZeroFree.convex_measure_eq_lem_5644 k)^[n] e) := by
  induction n generalizing e with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (h.convex_measure_eq_lem_5644 k)

theorem log_le_lem_146 : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (S G L l B err : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (e : ℝ → ℝ≥0),
    ConvexMeasureNs2052 ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → ConvexMeasureNs1166 l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    IsWittSubspaceExistsPred156 w ω S l e q₀ B err →
    IsWittSubspaceExistsPred156 w ω S l (convex_measure_eq_lem_5644 k e) q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (convex_measure_eq_lem_5644 k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * L ^ c)
      (err + 10 / S) := by
  obtain ⟨c, hc⟩ := measurable_log_ne_zero_lem
  refine ⟨c, fun w ω S G L l B err k b q q₀ _ _ e hreg hL hLc hS hP hl h_eq_hyp_7112 he h_le_hyp_7330 prop_fld_1940 h_lt_hyp_880 hb hbL hbq hq hB
    h_sum_hyp_8 hq₀ h => ?_⟩
  have hS0 : (0 : ℝ) < S := by linarith [hreg.1]
  have h_ne_zero_hyp_608 : 0 < l := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hem, he1, hex, core_arithmetic_eq_lem_4516⟩ := he
  have h_eq_hyp_9734 : (fun μ => IsConvexMeasureLtPred40 l e μ / l.toNNReal) = fun μ => e (μ / l) := funext (integral_lt_lem_10 h_ne_zero_hyp_608 e)
  have h_eq_hyp_3864 : (fun μ => convex_measure_eq_lem_5644 k (IsConvexMeasureLtPred40 l e) μ / l.toNNReal) = fun μ => convex_measure_eq_lem_5644 k e (μ / l) := by
    rw [convex_measure_eq_lem_2778 h_ne_zero_hyp_608]; exact funext (integral_lt_lem_10 h_ne_zero_hyp_608 _)
  have hmeas : Measurable (IsConvexMeasureLtPred40 l e) := by
    unfold IsConvexMeasureLtPred40
    exact measurable_const.mul (hem.comp (measurable_id.div_const l))
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ μ, (IsConvexMeasureLtPred40 l e μ : ℝ) ≤ l := fun μ => by
    have := he1 (μ / l)
    simp only [IsConvexMeasureLtPred40, NNReal.coe_mul, Real.coe_toNNReal l h_ne_zero_hyp_608.le]
    nlinarith [(e (μ / l)).2, NNReal.coe_le_coe.mpr this]
  have h_eq_hyp_9392 : ∀ μ, 0 ≤ μ → (IsConvexMeasureLtPred40 l e μ : ℝ) ≤ μ := fun μ hμ => by
    have := hex (μ / l) (div_nonneg hμ h_ne_zero_hyp_608.le)
    simp only [IsConvexMeasureLtPred40, NNReal.coe_mul, Real.coe_toNNReal l h_ne_zero_hyp_608.le]
    calc l * (e (μ / l) : ℝ) ≤ l * (μ / l) := mul_le_mul_of_nonneg_left this h_ne_zero_hyp_608.le
      _ = μ := by field_simp
  have hsupp : ∀ μ, IsConvexMeasureLtPred40 l e μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ hμ => by
    have coeff_ne_zero_of_val_lem : e (μ / l) ≠ 0 := fun h0 => hμ (by simp [IsConvexMeasureLtPred40, h0])
    obtain ⟨h1, h2⟩ := core_arithmetic_eq_lem_4516 _ coeff_ne_zero_of_val_lem
    constructor
    · exact (div_le_div_iff_of_pos_right h_ne_zero_hyp_608).mp h1
    · have := (div_le_iff₀ h_ne_zero_hyp_608).mp h2; linarith
  have core_arithmetic_prop_lem_2620 : w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => IsConvexMeasureLtPred40 l e μ / l.toNNReal)
      (fun _ => q₀) B err := by rw [h_eq_hyp_9734]; exact h
  have h1 := hc w ω S G L l B err k b q q₀ (IsConvexMeasureLtPred40 l e) hreg hL hLc hS hP hl h_eq_hyp_7112 hmeas supp_coeff_le_of_mvpoly_poly_lem_80 h_eq_hyp_9392 hsupp h_le_hyp_7330 prop_fld_1940 h_lt_hyp_880
    hb hbL hbq hq hB h_sum_hyp_8 hq₀ core_arithmetic_prop_lem_2620
  rw [h_eq_hyp_3864] at h1
  unfold IsWittSubspaceExistsPred156
  refine convex_measure_prop_of_prime_lem_24 w h1 (le_of_eq ?_) le_rfl
  rw [convex_measure_eq_lem_2778 h_ne_zero_hyp_608, integral_eq_lem_194 h_ne_zero_hyp_608, integral_eq_lem_194 h_ne_zero_hyp_608]
  field_simp

end Chain2
end AnalyticZeroFree
