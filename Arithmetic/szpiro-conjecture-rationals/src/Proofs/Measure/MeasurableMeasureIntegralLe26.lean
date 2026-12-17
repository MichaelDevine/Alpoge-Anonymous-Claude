module
public import Proofs.Measure.MeasureSubgroupComplexLe2
public import Proofs.Measure.MeasurableMeasureIntegral64

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem le_of_complex_lem_37 (hE : AuxNs1700) (hA : measurableIntegralComplexDef_3) (hL : measurableIntegralComplexDef_2)
    (hT : AuxNs2166) {M : ℕ} (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} {c : ℕ} {L : PeriodPair}
    {k : ℕ} {B : Set ℂ} (hM : 1 ≤ M) (hc : 1 ≤ c) (ha : a 1 ≠ 0) (hf : AuxNs4803 f a)
    (hP : subgroupDef_36 (Gamma0 M) a c L) (hB : B.Countable) (hk : ∀ w ∉ B, complexDef_462 M a c L k w) :
    (k : ℝ) * complexDef_387 L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * integralComplexNormDef_2 f := by
  have : NeZero M := ⟨by omega⟩
  set s : Set ℂ := ((↑) : ℍ → ℂ) '' ModularGroup.fd
  set S : SL(2, ℤ) ⧸ Gamma0 M → ℂ → ℝ≥0∞ := fun σ w =>
    ((s ∩ (fun z : ℂ => (c : ℂ) * aux_sym_10246 a ((σ.out)⁻¹ • ofComplex z)) ⁻¹' {w}).encard : ℝ≥0∞)
  have h_step_23817 := fun σ : SL(2, ℤ) ⧸ Gamma0 M =>
    measurable_integral_lem hE hA f hM hc ha hf ((σ.out)⁻¹)
  have hmeas : AEMeasurable (fun w => ∑' σ, S σ w) :=
    AEMeasurable.tsum fun σ => (h_step_23817 σ).1
  have hae : ∀ᵐ w : ℂ, (k : ℝ≥0∞) ≤ ∑' l : L.lattice, ∑' σ, S σ (w + l) := by
    have h0 : volume B = 0 := hB.measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with w hw
    exact complex_ennreal_le_lem hP (hk w hw)
  have h_step_23863 := (hL L (fun w => ∑' σ, S σ w) k hmeas).1 hae
  have hint : ∫⁻ w, ∑' σ, S σ w =
      ENNReal.ofReal (4 * π ^ 2 * (c : ℝ) ^ 2) * ENNReal.ofReal (integralComplexNormDef_2 f) := by
    rw [lintegral_tsum fun σ => (h_step_23817 σ).1, (hT M f hM).1, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun σ => (h_step_23817 σ).2
  have hP0 : 0 ≤ integralComplexNormDef_2 f :=
    finsum_nonneg fun σ => integral_nonneg fun z => sq_nonneg _
  have aux_sym_9176 : 0 ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 := by positivity
  rw [hint, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
    ← ENNReal.ofReal_mul aux_sym_9176, ENNReal.ofReal_le_ofReal_iff (mul_nonneg aux_sym_9176 hP0)] at h_step_23863
  exact h_step_23863

end AuxNs3019
