module
public import Proofs.Measure.MeasurableMeasureIntegral124
public import Proofs.Measure.MeasurableMeasurePrimeEq6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_9833.Cone

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (aux_sym_9860 : aux_sym_10109 D)

theorem log_le_of_nnreal_lem_2 {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ≥0} (hf : ∀ μ, (f μ : ℝ) ≤ B) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p f) ≤ B ^ 2 * Real.log p := by
  haveI := aux_sym_9833.AuxNs257.aux_lem_18775 (p := p)
  have hle : ∀ μ, ((aux_sym_9833.aux_sym_23 p f μ : ℝ≥0) : ℝ) ≤ B := fun μ =>
    (NNReal.coe_le_coe.2 (Set.indicator_le_self _ f μ)).trans (hf μ)
  unfold integralPrimeNnrealDef
  calc ∫ μ, ((aux_sym_9833.aux_sym_23 p f μ : ℝ) * (aux_sym_9833.aux_sym_23 p f μ : ℝ)) ∂measureEnnrealDef p ≤ ∫ _μ, B ^ 2 ∂measureEnnrealDef p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
          (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
        rw [sq]
        exact mul_le_mul (hle μ) (hle μ) (NNReal.coe_nonneg _) hB
    _ = B ^ 2 * Real.log p := by
        rw [integral_const, smul_eq_mul, aux_sym_9833.AuxNs257.log_eq_lem_102, mul_comm]

theorem log_le_of_nnreal_lem_8 {n : ℕ} {B : ℝ} (hB : 0 ≤ B) {a : ℕ → ℝ → ℝ≥0} (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    aux_decl_156 p n a a ≤ n * (B ^ 2 * Real.log p) := by
  unfold aux_decl_156
  calc ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a i)) (aux_sym_9833.aux_sym_23 p (a i))
      ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ => log_le_of_nnreal_lem_2 hB (ha i)
    _ = n * (B ^ 2 * Real.log p) := by simp

theorem log_le_of_zmod_nnreal_lem {n : ℕ} {M : ℝ} (hM : 0 ≤ M) {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a)
    (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M) {L : aux_sym_1797 → ZMod (p ^ n)} (hL : AuxNs2909 L) :
    aux_sym_2804 (zmodPrimeNnrealDef_6 aux_sym_9860 n a L) ^ 2 ≤ 16 * M ^ 2 * (n * Real.log p) := by
  rw [← aux_sym_2604, aux_eq_lem_13245 aux_sym_9860 ha ha hL]
  calc aux_decl_156 p n a a ≤ n * ((4 * M) ^ 2 * Real.log p) := log_le_of_nnreal_lem_8 (by linarith) ha4
    _ = 16 * M ^ 2 * (n * Real.log p) := by ring

theorem of_zmod_nnreal_lem_62 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) {L : aux_sym_1797 → ZMod (p ^ n)} (hL : AuxNs2909 L) :
    aux_sym_34 L (zmodPrimeNnrealDef_6 aux_sym_9860 n a L) := by
  refine aux_sym_34.mono (aux_eq_lem_12799 aux_sym_9860 ha le_rfl hL).1 ?_
  intro ω ω' hω
  simp only [Function.comp_apply, hω]

theorem le_of_zmod_log_lem_9 (hw : auxDef_5356) {n : ℕ} {M : ℝ} (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M)
    {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M)
    (h_step_8279 : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) {L L' : aux_sym_1797 → ZMod (p ^ n)} (hL : AuxNs2909 (aux_sym_352 L L')) :
    aux_sym_2804 (zmodPrimeNnrealDef_6 aux_sym_9860 n a L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n c L') ≤ 6 * M ^ 2 := by
  obtain ⟨hL₁, hL₂, hI⟩ := aux_sym_3104.1 hL
  have aux_sym_7333 : 0 ≤ M := by linarith
  have h0 : aux_sym_6129 (zmodPrimeNnrealDef_6 aux_sym_9860 n a L) (zmodPrimeNnrealDef_6 aux_sym_9860 n c L') = 0 :=
    aux_eq_zero_lem_338 hI ((aux_sym_460 aux_sym_9860 ha).aux_sym_3123 L hL₁) (of_zmod_nnreal_lem_62 aux_sym_9860 ha hL₁) (of_zmod_nnreal_lem_62 aux_sym_9860 hc hL₂)
  have hx := log_le_of_zmod_nnreal_lem aux_sym_9860 aux_sym_7333 ha ha4 hL₁
  have hy := log_le_of_zmod_nnreal_lem aux_sym_9860 aux_sym_7333 hc h_step_8279 hL₂
  have hb : 16 * M ^ 2 * (n * Real.log p) ≤ 16 * M ^ 2 * M := by gcongr
  have h3 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have h2 : aux_sym_2804 (zmodPrimeNnrealDef_6 aux_sym_9860 n a L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n c L') ^ 2 ≤ (6 * M ^ 2) ^ 2 := by
    rw [aux_eq_lem_15214, h0]
    nlinarith
  exact (pow_le_pow_iff_left₀ (aux_sym_6881 _) (by positivity) two_ne_zero).1 h2

end aux_sym_9833
