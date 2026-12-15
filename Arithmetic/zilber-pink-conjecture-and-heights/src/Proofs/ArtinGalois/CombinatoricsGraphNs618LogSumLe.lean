module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436.ArtinGaloisNs1634.ArtinGaloisNs1458
open PlacedTensorLiouville

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem log_sum_le_of_prime_lem_18 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) (hS : h.W.ConvexMeasureNs104 S) :
    (∀ q : CoreArithmeticNs226 L, (h.core_arithmetic_eq_lem_17920 q).tau_2 t S ≠ ∞) ∧ ∀ s : Finset (CoreArithmeticNs226 L),
      ∑ q ∈ s, ((h.core_arithmetic_eq_lem_17920 q).tau_2 t S).toReal * h.galoisLogCardDef q ≤ h.A.tau_2 (matrixDef_8 h.ω t) (h.e κ S) / Fintype.card h.D := by
  classical
  have hW : h.A.ConvexMeasureNs104 (h.e κ S) := h.finrank_prop_lem_20 S hS
  have h_step_hyp_42578 : h.A.logPrimeSumDef_10 (matrixDef_8 h.ω t) (h.e κ S) ≠ ∞ := h.deg.summable _ _ hW
  have h_finite_hyp_10 : ∀ P : Nat.Primes, h.A.matrixMatrixPrimeDef P (matrixDef_8 h.ω t) (h.e κ S) ≠ ∞ := fun P =>
    MatrixLinearNs110.log_ne_zero_of_matrix_lem P h_step_hyp_42578
  have coeff_ne_zero_of_val_lem : ∀ q : CoreArithmeticNs226 L, (h.core_arithmetic_eq_lem_17920 q).tau_2 t S ≠ ∞ := by
    intro q
    have hs := h.matrix_sum_eq_lem_206 q.1.P {q} (by simp) t S
    rw [Finset.sum_singleton] at hs
    exact ne_top_of_le_ne_top (h_finite_hyp_10 _) hs
  refine ⟨coeff_ne_zero_of_val_lem, fun s => ?_⟩
  set T := s.image fun p : CoreArithmeticNs226 L => p.1.P with hT
  have hP : ∀ P : Nat.Primes, ∑ q ∈ s with q.1.P = P, ((h.core_arithmetic_eq_lem_17920 q).tau_2 t S).toReal ≤
      h.A.matrixMatrixPrimeDef_2 P (matrixDef_8 h.ω t) (h.e κ S) := by
    intro P
    have hs := h.matrix_sum_eq_lem_206 P (s.filter fun q => q.1.P = P) (fun q hq => (Finset.mem_filter.1 hq).2) t S
    rw [MatrixLinearNs110.matrix_ne_lem_22, ← ENNReal.toReal_sum (fun q _ => coeff_ne_zero_of_val_lem q)]
    exact ENNReal.toReal_mono (h_finite_hyp_10 P) hs
  have diff_on_diff_exists_lem_8 : ∀ P : Nat.Primes, 0 ≤ Real.log (P : ℕ) := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have h_step_hyp_26934 : ∑ q ∈ s, ((h.core_arithmetic_eq_lem_17920 q).tau_2 t S).toReal * h.galoisLogCardDef q =
      (∑ P ∈ T, Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, ((h.core_arithmetic_eq_lem_17920 q).tau_2 t S).toReal) /
        (Fintype.card h.D : ℝ) := by
    rw [Finset.sum_div]
    conv_lhs => rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : CoreArithmeticNs226 L => p.1.P) (t := T)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q hq => ?_
    have h_ideal_hyp_104 := (Finset.mem_filter.1 hq).2
    simp only [Ext.galoisLogCardDef, h_ideal_hyp_104]
    ring
  rw [h_step_hyp_26934]
  gcongr
  calc ∑ P ∈ T, Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, ((h.core_arithmetic_eq_lem_17920 q).tau_2 t S).toReal
      ≤ ∑ P ∈ T, Real.log (P : ℕ) * h.A.matrixMatrixPrimeDef_2 P (matrixDef_8 h.ω t) (h.e κ S) :=
        Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (hP P) (diff_on_diff_exists_lem_8 P)
    _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * h.A.matrixMatrixPrimeDef_2 P (matrixDef_8 h.ω t) (h.e κ S) :=
        Summable.sum_le_tsum T (fun P _ => mul_nonneg (diff_on_diff_exists_lem_8 P)
          (by rw [MatrixLinearNs110.matrix_ne_lem_22]; exact ENNReal.toReal_nonneg)) (MatrixLinearNs110.log_prime_eq_of_matrix_lem h_step_hyp_42578)
    _ = h.A.tau_2 (matrixDef_8 h.ω t) (h.e κ S) := rfl

end AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436.ArtinGaloisNs1634.ArtinGaloisNs1458
