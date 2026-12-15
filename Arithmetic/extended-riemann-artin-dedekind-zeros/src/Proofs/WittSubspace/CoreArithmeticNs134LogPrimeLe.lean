module

public import Proofs.CoreArithmetic.CoreArithmeticNs134AbsLe716
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {k : ℕ} (E : WittSubspaceNs624 A k) {p : ℤ × ℤ}

theorem log_prime_le_of_coprime_lem_4 (hc : IsCoprime p.1 p.2) (hp : E.MatrixLinearNs2764 (primeDef p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ padicValLogSumDef_2 (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.padicValLogPrimeDef ℓ (E.u v p) y z ≤
        A.wittSubspaceDef_534 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) := by
  obtain ⟨𝔓, 𝔔, hd, h⟩ := WittSubspaceNs838.log_prime_le_of_coprime_lem (u := fun v => E.u v p)
    (fun v => WittSubspaceNs838.matrix_linear_ne_zero_lem_648 E hp v) (mul_nonneg (by norm_num) (log_le_lem_1010 E.H))
    (log_abs_ne_zero_of_coprime_lem E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨hPQ, hiff, hQ⟩ := h v
  have hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v :=
    fun ℓ hl => Finset.mem_union.mpr ((hiff ℓ).mp hl)
  have hu := WittSubspaceNs838.matrix_linear_ne_zero_lem_648 E hp v
  refine ⟨fun ℓ hl => (hiff ℓ).mpr (Or.inl hl), ?_, fun y z => ?_⟩
  · have := WittSubspaceNs838.log_sum_mem_of_prime_lem_4 hs
    rw [Finset.sum_union hPQ] at this
    unfold padicValLogSumDef_2
    linarith
  · rw [MatrixLinearNs110.sum_mem_of_prime_lem_6 hu y z _ hs, Finset.sum_union hPQ]
    have hQ' : -∑ ℓ ∈ 𝔔 v, A.padicValLogPrimeDef ℓ (E.u v p) y z ≤
        (∑ ℓ ∈ 𝔔 v, padicValInt ℓ (E.u v p) * Real.log ℓ) * (norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro ℓ _
      have h1 := WittSubspaceNs838.padic_val_log_abs_le_lem ℓ (E.u v p) y z
      have h2 := neg_le_abs (A.padicValLogPrimeDef ℓ (E.u v p) y z)
      linarith
    have hnn : 0 ≤ norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := mul_nonneg dist_nonneg dist_nonneg
    have := mul_le_mul_of_nonneg_right hQ hnn
    linarith

theorem sum_le_lem_550 {R : ℕ} (hR : ∀ v, E.R v = R) : E.PolynomialRingsNs1248 = k * R := by
  simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, hR]

theorem sum_le_lem_1400 (hp : E.MatrixLinearNs2764 (primeDef p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)).matrix_linear_eq_lem_3254 ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)) ^ 2 - E.PolynomialRingsNs1248 ^ 2) +
      (E.PolynomialRingsNs1248 + (E.convex_measure_eq_lem_120 (primeDef p)).integrable_integral_eq_of_tendsto_lem) * ∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * ln v := by
  have h_mem_hyp_3636 := FilteredRingGrading.convex_measure_eq_lem_4926 ((ConvexMeasureNs826.sum_mem_lem_2074 (M := A.M)).trans A.mass) (E.convex_measure_eq_lem_120 (primeDef p))
  have h_eq_hyp_8354 := WittSubspaceNs838.sum_eq_lem_2154 E hp
  have h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) = k * R := by exact_mod_cast sum_le_lem_550 E hR
  have h_sum_eq_hyp_32 : (E.PolynomialRingsNs1248 : ℝ) = ∑ v, (E.R v : ℝ) := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248]
  have ha : ∀ v, 0 ≤ (E.R v : ℝ) - (E.z v).integrable_integral_eq_of_tendsto_lem ∧ (E.R v : ℝ) - (E.z v).integrable_integral_eq_of_tendsto_lem ≤ 2 * R := by
    intro v
    have := WittSubspaceNs838.abs_le_lem_1222 (E.int v)
    rw [abs_le, hR v] at this
    obtain ⟨h1, h2⟩ := this
    rw [hR v]
    constructor <;> linarith
  have hb : 0 ≤ (E.PolynomialRingsNs1248 : ℝ) + (E.convex_measure_eq_lem_120 (primeDef p)).integrable_integral_eq_of_tendsto_lem ∧ (E.PolynomialRingsNs1248 : ℝ) + (E.convex_measure_eq_lem_120 (primeDef p)).integrable_integral_eq_of_tendsto_lem ≤ 2 * E.PolynomialRingsNs1248 := by
    have := WittSubspaceNs838.abs_le_lem_1222 (WittSubspaceNs838.convex_measure_eq_lem_882 E hp)
    rw [abs_le] at this
    obtain ⟨h1, h2⟩ := this
    constructor <;> linarith
  have hsa : ∑ v, ((E.R v : ℝ) - (E.z v).integrable_integral_eq_of_tendsto_lem) = E.PolynomialRingsNs1248 - (E.convex_measure_eq_lem_120 (primeDef p)).integrable_integral_eq_of_tendsto_lem := by
    rw [Finset.sum_sub_distrib, h_eq_hyp_8354, h_sum_eq_hyp_32]
  have hX : ∑ v, ((E.R v : ℝ) - (E.z v).integrable_integral_eq_of_tendsto_lem) * (t - δ v) ≤ ∑ v, ((E.R v : ℝ) - (E.z v).integrable_integral_eq_of_tendsto_lem) * ln v :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (ha v).1
  have hX' : ∑ v, ((E.R v : ℝ) - (E.z v).integrable_integral_eq_of_tendsto_lem) * (t - δ v) =
      t * (E.PolynomialRingsNs1248 - (E.convex_measure_eq_lem_120 (primeDef p)).integrable_integral_eq_of_tendsto_lem) - ∑ v, ((E.R v : ℝ) - (E.z v).integrable_integral_eq_of_tendsto_lem) * δ v := by
    rw [← hsa, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hX'] at hX
  have h_mem_hyp_2608 : 0 ≤ ∑ v, ((E.R v : ℝ) - (E.z v).integrable_integral_eq_of_tendsto_lem) * δ v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (ha v).1 (hδ v)
  have hY : ∑ v, ((E.R v : ℝ) - (E.z v).integrable_integral_eq_of_tendsto_lem) * δ v ≤ 2 * R * ∑ v, δ v := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (ha v).2 (hδ v)
  have e1 := mul_le_mul_of_nonneg_left hX hb.1
  have e2 := mul_le_mul hb.2 hY h_mem_hyp_2608 (by positivity)
  have matrix_linear_eq_lem_9940 : (2 * (E.PolynomialRingsNs1248 : ℝ)) * (2 * R * ∑ v, δ v) = 4 * k * R ^ 2 * ∑ v, δ v := by rw [h_eq_hyp_1778]; ring
  rw [h_mem_hyp_3636]
  nlinarith

end AnalyticZeroFree.CoreArithmeticNs134
