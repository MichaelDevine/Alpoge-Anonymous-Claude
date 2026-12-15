module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart105

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1340

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs38

open Classical in
theorem convex_measure_prop_of_prime_lem_2 {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}
    (h_le_hyp_860 : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (hη : 0 < η)
    {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) {D : ℕ} (hD : 0 < D) (h_eq_hyp_2760 : η ≤ 1 / D)
    (p n : ℕ) [Fact p.Prime] (matrix_linear_eq_lem_14132 : k ≤ n) {T : Type} [Fintype T] [DecidableEq T] (τ : T)
    (A : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D → T → ℕ → ℝ → ℝ≥0)
    (hA : ∀ x, (x.1.2, x.2) ∈ IsCardLePred96 k r D (64 * k) → A x τ = artinGaloisDef_1354 f h η x.1.1)
    (hA₀ : ∀ x τ', (x.1.2, x.2) ∈ IsCardLePred96 k r D (64 * k) → τ' ≠ τ →
      A x τ' = AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun _ => 0) h η)
    (hA₁ : ∀ x τ', (x.1.2, x.2) ∉ IsCardLePred96 k r D (64 * k) →
      A x τ' = AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k)
        (artinGaloisDef_1022 (n := k) f h η r h x.1.1 (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) h η n)) h η) :
    ∑ x : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) × T, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n
        (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h x.1.1.1
          (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2) (A x.1 x.2) ≤
      (N : ℝ) * k * M * (r + 1) * Fintype.card T * 4 * k := by
  classical
  have hz : IsExpCardLePred (0 : ℕ → ℝ → ℝ≥0) h η n = fun _ => 0 := by
    funext k'
    simp only [IsExpCardLePred]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ core_arithmetic_eq_lem_7230
    have hlt : h * Real.exp (k' * η) < h * Real.exp ((k' + 1) * η) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hh
    have h1 := core_arithmetic_eq_lem_7230 _ hlt le_rfl
    simp at h1
  have hnn : ∀ a b : ℕ → ℝ → ℝ≥0, 0 ≤ AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n a b := fun a b =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have ideal_mem_lem_130 : ∀ a : ℕ → ℝ → ℝ≥0, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n a a = 0 := fun a =>
    Finset.sum_eq_zero fun _ _ => by simp [PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef_4]
  have h_abs_hyp_36 : ∀ (x : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) (τ' : T),
      AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h x.1.1
          (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) (A x τ') ≤
        AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h x.1.1
          (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2)
          (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h x.1.1
            (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) h η n)) h η) := by
    intro x τ'
    by_cases hx : (x.1.2, x.2) ∈ IsCardLePred96 k r D (64 * k)
    · have hx' := hx
      simp only [IsCardLePred96, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      obtain ⟨hi, hα, hα'⟩ := hx'
      by_cases ht : τ' = τ
      · rw [if_pos ht, ht, hA x hx,
          artin_galois_prop_lem_1002 f h_le_hyp_860 hβ₀ hh hη hr x.1.1 x.1.2 hi (by positivity) hD _ hα hα', ideal_mem_lem_130]
        exact hnn _ _
      · rw [if_neg ht, hA₀ x τ' hx ht,
          artin_galois_prop_lem_1716 f h_le_hyp_860 hβ₀ hh hη hr x.1.1 x.1.2 hi (by positivity) hD _ hα, hz]
    · rw [hA₁ x τ' hx]
  calc _ ≤ ∑ x : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) × T, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n
          (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h x.1.1.1
            (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2)
          (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h x.1.1.1
            (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2) h η n)) h η) :=
        Finset.sum_le_sum fun x _ => h_abs_hyp_36 x.1 x.2
    _ = ∑ y : (Fin N × Fin k × Fin M) × Fin (r + 1), ∑ τ' : T, ∑ α : Fin D, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n
          (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h y.1 (if τ' = τ then y.2 else Fin.rev y.2)) α)
          (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h y.1
            (if τ' = τ then y.2 else Fin.rev y.2)) α) h η n)) h η) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ ≤ ∑ _y : (Fin N × Fin k × Fin M) × Fin (r + 1), ∑ h_step_hyp_16500 : T, (4 * k : ℝ) := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun τ' _ => ?_
        exact (Fin.sum_univ_eq_sum_range (fun a : ℕ => AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n
          (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h y.1 (if τ' = τ then y.2 else Fin.rev y.2)) a)
          (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h y.1
            (if τ' = τ then y.2 else Fin.rev y.2)) a) h η n)) h η)) D).le.trans
          (sum_mem_of_prime_lem_34 f h_le_hyp_860 hβ₀ hh hη hr hk y.1 _ hD h_eq_hyp_2760 p n matrix_linear_eq_lem_14132).1
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1340
