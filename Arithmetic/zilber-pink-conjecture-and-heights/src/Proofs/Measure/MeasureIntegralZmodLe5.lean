module
public import Proofs.Measure.MeasurableMeasureIntegral123
import Proofs.Measure.MeasureIntegralPrimeEqZero4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxStruct209
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem le_of_nnreal_lem_207 {a a' : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (ha' : AuxNs5949 n a') {δ : ℝ}
    (h : ∀ m, ∀ μ ∈ aux_decl_165 p, |(a m μ : ℝ) - a' m μ| ≤ δ) :
    aux_sym_6029 p n a a' ≤ n * (δ ^ 2 * (measureEnnrealDef p).real Set.univ) := by
  have hm : ∀ m ∈ Finset.range n, aux_decl_804 p (aux_sym_9833.aux_sym_23 p (a m)) (aux_sym_9833.aux_sym_23 p (a' m)) ≤ δ ^ 2 * (measureEnnrealDef p).real Set.univ := by
    intro m _
    have aux_sym_2202 : ∀ μ, (((aux_sym_9833.aux_sym_23 p (a m) μ : ℝ≥0) : ℝ) - (aux_sym_9833.aux_sym_23 p (a' m) μ : ℝ≥0)) ^ 2 ≤ δ ^ 2 := by
      intro μ
      by_cases hμ : μ ∈ aux_decl_165 p
      · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h m μ hμ) 2
      · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero]
        nlinarith [sq_nonneg δ]
    calc aux_decl_804 p (aux_sym_9833.aux_sym_23 p (a m)) (aux_sym_9833.aux_sym_23 p (a' m))
        ≤ ∫ _μ, δ ^ 2 ∂measureEnnrealDef p := by
          unfold aux_decl_804
          exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall aux_sym_2202)
      _ = δ ^ 2 * (measureEnnrealDef p).real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  calc aux_sym_6029 p n a a' ≤ ∑ _m ∈ Finset.range n, δ ^ 2 * (measureEnnrealDef p).real Set.univ := Finset.sum_le_sum hm
    _ = n * (δ ^ 2 * (measureEnnrealDef p).real Set.univ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem le_of_zmod_nnreal_lem_24 (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) :
    0 ≤ integralZmodPrimeDef p n N a c := by
  unfold integralZmodPrimeDef
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ => ?_)
  refine setIntegral_nonneg (by unfold aux_decl_165; exact measurableSet_Ioo) fun μ hμ => ?_
  have h := le_of_zmod_nnreal_lem_23 (N := N) (a - c) m hμ
  have h0 : (0 : ℝ) ≤ zmodNnrealFinsetDef_13 N (a - c) m μ := NNReal.coe_nonneg _
  have h1 : (zmodNnrealFinsetDef_13 N (a - c) m μ : ℝ) ≤ zmodNnrealFinsetDef_25 N (a - c) m μ := by exact_mod_cast h
  nlinarith

end aux_sym_9833.Cone.AuxStruct209
