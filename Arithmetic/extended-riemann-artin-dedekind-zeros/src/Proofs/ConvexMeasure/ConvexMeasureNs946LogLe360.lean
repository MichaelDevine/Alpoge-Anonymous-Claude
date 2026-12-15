module

public import Proofs.ConvexMeasure.ConvexMeasureNs212ConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs212ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs946

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem log_le_lem_360 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {i₀ kl val_fld_1420 m Q q' : ℕ} [NeZero Q] [NeZero q']
    (hmn : m ≤ sc.n) (hK : i₀ + val_fld_1420 ≤ g.K) (h_le_hyp_532 : ConvexMeasureNs848 w sc g i₀ kl val_fld_1420 m Q) (hsq : ConvexMeasureNs848 w sc g i₀ kl val_fld_1420 m q')
    (row : ℕ) : ∀ (a : ℕ → ℝ → ℝ≥0), AnalyticZeroFree.ConvexMeasureNs1910 sc.n a → g.CoreArithmeticNs2604 a →
      (∀ j μ, a j μ ≤ IsSumLePred24 g i₀ kl val_fld_1420 m row j μ) →
      (∀ (Q'' : ℕ) [NeZero Q''], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q'' → Real.log Q'' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.ConvexMeasureNs1206 sc Q'' a)) ∧
      (∃ ζ : ZmodLogZmodStruct w sc Q a, ConvexMeasureNs1482.AbsZmodStruct2 ζ) ∧ (∃ ζ : ZmodLogZmodStruct w sc q' a, ConvexMeasureNs1482.AbsZmodStruct2 ζ) := by
  intro a ha hon hle
  have hz : ∀ j, m ≤ j → a j = 0 := by
    intro j hj
    funext μ
    have h := hle j μ
    have hs : IsSumLePred24 g i₀ kl val_fld_1420 m row j μ = 0 := by
      unfold IsSumLePred24
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      omega
    rw [hs] at h
    exact nonpos_iff_eq_zero.mp h
  have hst : AnalyticZeroFree.ConvexMeasureNs1910 m a := ⟨ha.1, ha.2.1, ha.2.2.1, hz⟩
  have matrix_linear_le_lem_662 := (convex_measure_eq_zero_lem_56 (kl := kl) (row := row) hK hmn).2.2
  have h1 : ∀ j μ, a j μ ≤ 1 := by
    intro j μ
    refine (hle j μ).trans ?_
    rcases matrix_linear_le_lem_662 j μ with h | h <;> rw [h]
    exact zero_le_one
  have hsupp : ∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420), μ ∈ g.absDef_114 i := by
    intro j μ coeff_ne_zero_of_val_lem
    have hs : IsSumLePred24 g i₀ kl val_fld_1420 m row j μ ≠ 0 := by
      intro h0
      exact coeff_ne_zero_of_val_lem (nonpos_iff_eq_zero.mp ((hle j μ).trans h0.le))
    unfold IsSumLePred24 at hs
    obtain ⟨i, hi, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    apply hne'
    split_ifs
    · exact Set.indicator_of_notMem hμ _
    · rfl
  obtain ⟨h_step_hyp_23306, hQ⟩ := h_le_hyp_532 a hst hon h1 hsupp
  exact ⟨h_step_hyp_23306, hQ, (hsq a hst hon h1 hsupp).2⟩

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs946
