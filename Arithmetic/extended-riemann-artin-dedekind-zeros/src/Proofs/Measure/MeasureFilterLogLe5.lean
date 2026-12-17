module

public import Proofs.Measure.MeasurableMeasureFilterEq14
public import Proofs.Measure.MeasurePrimeFilterLe6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs909.AuxNs3077

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem log_nnreal_le_lem_6 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {i₀ kl aux_sym_2565 m Q q' : ℕ} [NeZero Q] [NeZero q']
    (hmn : m ≤ sc.n) (hK : i₀ + aux_sym_2565 ≤ g.K) (h_step_1917 : AuxNs2680 w sc g i₀ kl aux_sym_2565 m Q) (hsq : AuxNs2680 w sc g i₀ kl aux_sym_2565 m q')
    (row : ℕ) : ∀ (a : ℕ → ℝ → ℝ≥0), aux_sym_9833.AuxNs5949 sc.n a → g.AuxNs4445 a →
      (∀ j μ, a j μ ≤ nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 m row j μ) →
      (∀ (Q'' : ℕ) [NeZero Q''], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q'' → Real.log Q'' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.AuxNs3805 sc Q'' a)) ∧
      (∃ ζ : ZmodDistLogStruct2 w sc Q a, aux_sym_7357.ZmodNnrealStruct ζ) ∧ (∃ ζ : ZmodDistLogStruct2 w sc q' a, aux_sym_7357.ZmodNnrealStruct ζ) := by
  intro a ha hon hle
  have hz : ∀ j, m ≤ j → a j = 0 := by
    intro j hj
    funext μ
    have h := hle j μ
    have hs : nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 m row j μ = 0 := by
      unfold nnrealFinsetIndicatorDef_4
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      omega
    rw [hs] at h
    exact nonpos_iff_eq_zero.mp h
  have hst : aux_sym_9833.AuxNs5949 m a := ⟨ha.1, ha.2.1, ha.2.2.1, hz⟩
  have aux_sym_3145 := (aux_eq_zero_lem_104 (kl := kl) (row := row) hK hmn).2.2
  have h1 : ∀ j μ, a j μ ≤ 1 := by
    intro j μ
    refine (hle j μ).trans ?_
    rcases aux_sym_3145 j μ with h | h <;> rw [h]
    exact zero_le_one
  have hsupp : ∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565), μ ∈ g.aux_sym_2084 i := by
    intro j μ aux_sym_8036
    have hs : nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 m row j μ ≠ 0 := by
      intro h0
      exact aux_sym_8036 (nonpos_iff_eq_zero.mp ((hle j μ).trans h0.le))
    unfold nnrealFinsetIndicatorDef_4 at hs
    obtain ⟨i, hi, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    apply hne'
    split_ifs
    · exact Set.indicator_of_notMem hμ _
    · rfl
  obtain ⟨h_step_20624, hQ⟩ := h_step_1917 a hst hon h1 hsupp
  exact ⟨h_step_20624, hQ, (hsq a hst hon h1 hsupp).2⟩

end aux_sym_10207.AuxNs77.AuxNs909.AuxNs3077
