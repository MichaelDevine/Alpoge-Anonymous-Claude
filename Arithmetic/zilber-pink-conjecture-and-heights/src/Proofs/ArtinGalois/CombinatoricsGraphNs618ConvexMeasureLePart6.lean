module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart10
import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogSqrtLe
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart58

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem CombinatoricsGraphNs232.convex_measure_le_of_prime_zmod_lem_12 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → towerBound → 𝓞 L} (ht : w.ArtinGaloisNs2378 ω S n a V) {P : Nat.Primes}
    (hP : P ∈ ω.S) {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o α => E α o) :
    norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E) ≤ S ^ 2 := by
  obtain ⟨-, hcard, htP⟩ := ht
  obtain ⟨hst, hb, hnl, -⟩ := htP P hP
  have hS0 : 0 ≤ S := le_trans (Nat.cast_nonneg _) hcard
  have h := w.combinatoricsGraphDef_32.log_card_le_lem_150 P (ω.prop_fld_2172 P hP) hst (ϱ := S.toNNReal)
    (fun α μ _ => by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0]; exact hb α 0 μ) hE
  rw [Real.coe_toNNReal _ hS0] at h
  have diff_on_diff_exists_lem_8 : 0 ≤ (n : ℝ) * Real.log P :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have mvpoly_poly_tot_deg_le_lem_206 : (Fintype.card σ : ℝ) * n * Real.log P ≤ S * S := by
    rw [mul_assoc]; exact mul_le_mul hcard hnl diff_on_diff_exists_lem_8 hS0
  have hsq : Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) ≤ S := by
    calc Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) ≤ Real.sqrt (S * S) := Real.sqrt_le_sqrt mvpoly_poly_tot_deg_le_lem_206
      _ = S := Real.sqrt_mul_self hS0
  calc norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E) ≤ S * Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) := h
    _ ≤ S * S := mul_le_mul_of_nonneg_left hsq hS0
    _ = S ^ 2 := by ring

theorem CombinatoricsGraphNs232.convex_measure_prop_of_prime_zmod_lem_10 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → towerBound → 𝓞 L} (ht : w.ArtinGaloisNs2378 ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) {ν : ℝ} (hν : 1 ≤ ν) (h_step_hyp_31568 : ν ≤ S ^ 2)
    (h_step_hyp_16176 : ∀ P ∈ ω.S, ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ n), (MatrixLinearNs1134 fun o α => E α o) →
      norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E) ≤ ν)
    (E : (P : Nat.Primes) → σ → towerBound → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.CombinatoricsGraphNs150 P n (4 * tau_2 S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ 3 / 2) (IsSumExistsPred28 : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (h_eq_hyp_3334 : ω.ConvexMeasureNs2124 (S⁻¹ ^ 9) fun P => dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.ArtinGaloisNs110 ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + 2) B (e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have h_mem_hyp_3632 : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hc := w.convex_measure_prop_of_prime_zmod_lem_30 hreg ht hy hν h_step_hyp_31568 h_step_hyp_16176 E hE hg (by linarith) IsSumExistsPred28 h_eq_hyp_3334
  obtain ⟨y', f, hy', core_arithmetic_eq_zero_lem_46, hsum, hd⟩ := hc
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)) IsSumExistsPred28
  refine ⟨y', f, ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht⟩, core_arithmetic_eq_zero_lem_46, hsum, hd⟩
  have : e * (1 + 1 / S) ≤ 3 / 2 * (1 + 1 / 100) := mul_le_mul he (by linarith) (by positivity) (by norm_num)
  linarith

theorem CombinatoricsGraphNs232.convex_measure_prop_of_prime_sum_lem_2 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → towerBound → 𝓞 L} (ht : w.ArtinGaloisNs2378 ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) (hR : R ≤ S ^ 7)
    (E : (P : Nat.Primes) → σ → towerBound → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.CombinatoricsGraphNs150 P n (4 * tau_2 S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ S + 1) (IsSumExistsPred28 : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (h_eq_hyp_3334 : ω.ConvexMeasureNs2124 (S⁻¹ ^ 9) fun P => dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.ConvexMeasureNs1088 ω S n a V B (e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have h_mem_hyp_3632 : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hν : (1 : ℝ) ≤ S ^ 2 := by nlinarith
  have hc := w.convex_measure_prop_of_prime_zmod_lem_30 hreg ht hy hν le_rfl (fun P hP E' h_exp_le_hyp_114 => w.convex_measure_le_of_prime_zmod_lem_12 ht hP h_exp_le_hyp_114) E hE hg he
    IsSumExistsPred28 h_eq_hyp_3334
  obtain ⟨y', f, hy', core_arithmetic_eq_zero_lem_46, hsum, hd⟩ := hc
  refine ⟨y', f, ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht⟩, core_arithmetic_eq_zero_lem_46, hsum, hd⟩
  have hA := log_sqrt_le_lem_54 hS hν le_rfl
  have : e * (1 + 1 / S) ≤ (S + 1) * (1 + 1 / 100) := mul_le_mul he (by linarith) (by positivity) (by linarith)
  nlinarith

end AnalyticZeroFree.Field.Quantitative
