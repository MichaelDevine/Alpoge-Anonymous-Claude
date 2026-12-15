module
public import Proofs.ConvexMeasure.CorollariesNcardEqSum
public import Proofs.ConvexMeasure.CorollariesMeasurableClosedNorm

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem convex_measure_le_lem_1148 (hE : ComplexAnalyticNs44) (hA : IsDiffOnDiffMeasurableEqZeroPred) (hL : IsMeasurableSumIntegralLePred)
    (hT : CombinatoricsGraphNs310) {M : ℕ} (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} {c : ℕ} {L : PeriodPair}
    {k : ℕ} {B : Set ℂ} (hM : 1 ≤ M) (hc : 1 ≤ c) (ha : a 1 ≠ 0) (hf : CoreArithmeticNs2810 f a)
    (hP : IsAbelianHeightsMemPred4 (Gamma0 M) a c L) (hB : B.Countable) (hk : ∀ w ∉ B, IsConvexMeasureExistsPred116 M a c L k w) :
    (k : ℝ) * absDef_354 L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * normSumIntegralDef f := by
  have : NeZero M := ⟨by omega⟩
  set s : Set ℂ := ((↑) : ℍ → ℂ) '' ModularGroup.fd
  set S : SL(2, ℤ) ⧸ Gamma0 M → ℂ → ℝ≥0∞ := fun σ w =>
    ((s ∩ (fun z : ℂ => (c : ℂ) * abelianHeightsDef_800 a ((σ.out)⁻¹ • ofComplex z)) ⁻¹' {w}).encard : ℝ≥0∞)
  have h_step_hyp_26934 := fun σ : SL(2, ℤ) ⧸ Gamma0 M =>
    convex_measure_eq_of_measurable_ncard_lem hE hA f hM hc ha hf ((σ.out)⁻¹)
  have hmeas : AEMeasurable (fun w => ∑' σ, S σ w) :=
    AEMeasurable.tsum fun σ => (h_step_hyp_26934 σ).1
  have hae : ∀ᵐ w : ℂ, (k : ℝ≥0∞) ≤ ∑' l : L.lattice, ∑' σ, S σ (w + l) := by
    have h0 : volume B = 0 := hB.measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with w hw
    exact ncard_eq_of_sum_lem hP (hk w hw)
  have h_step_hyp_26984 := (hL L (fun w => ∑' σ, S σ w) k hmeas).1 hae
  have hint : ∫⁻ w, ∑' σ, S σ w =
      ENNReal.ofReal (4 * π ^ 2 * (c : ℝ) ^ 2) * ENNReal.ofReal (normSumIntegralDef f) := by
    rw [lintegral_tsum fun σ => (h_step_hyp_26934 σ).1, (hT M f hM).1, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun σ => (h_step_hyp_26934 σ).2
  have hP0 : 0 ≤ normSumIntegralDef f :=
    finsum_nonneg fun σ => integral_nonneg fun z => sq_nonneg _
  have val_fld_5594 : 0 ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 := by positivity
  rw [hint, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
    ← ENNReal.ofReal_mul val_fld_5594, ENNReal.ofReal_le_ofReal_iff (mul_nonneg val_fld_5594 hP0)] at h_step_hyp_26984
  exact h_step_hyp_26984

end Corollaries
