module

public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasurableMeasureIntegralIff4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833

theorem aux_sym_2427.aux_le_lem_2961 {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    P.aux_sym_3831 h η j μ ≤ 1 := by
  unfold aux_sym_2427.aux_sym_3831
  split_ifs
  · exact hP.2.1 _ _
  · exact zero_le_one

theorem exp_le_lem_153 : ∃ aux_sym_2291 : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) (T' : ℝ), sc.T ≤ T' → T'⁻¹ ≤ sc.e →
    aux_sym_4585 aux_sym_2291 sc g T' → (g.β * T') ^ aux_sym_2291 ≤ sc.G → sc.τ ≤ (T' ^ aux_sym_2291)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ {σ : Type} (P : σ → aux_sym_2427) (k₁ : ℤ), (∀ α, (P α).AuxNs149 sc.n 0 k₁) → k₁ ≤ g.K →
    ∀ (q : ℕ) [NeZero q], sc.Y ^ sc.n * (g.β * T') ^ aux_sym_2291 ≤ q → (q : ℝ) ≤ Real.exp sc.T →
    Nonempty (∀ α, w.AuxNs3805 sc q ((P α).aux_sym_3831 g.β g.η)) := by
  obtain ⟨c, hc⟩ := aux_sym_9833.nnreal_le_lem_34 aux_lem_17216
  refine ⟨c, fun w sc g T' h1 h2 h3 h4 h5 aux_sym_10106 σ P k₁ hP hk q _ aux_sym_1386 aux_sym_5010 => ?_⟩
  have aux_sym_5952 : ∀ α, Nonempty (w.AuxNs3805 sc q ((P α).aux_sym_3831 g.β g.η)) := fun α =>
    hc w sc g T' h1 h2 h3 h4 h5 aux_sym_10106 _ q (aux_sym_2427.aux_lem_32991 (hP α) _ _)
      (aux_sym_2427.aux_lem_25197 (hP α) g le_rfl hk) (aux_sym_2427.aux_le_lem_2961 (hP α) _ _) aux_sym_1386 aux_sym_5010
  exact ⟨fun α => (aux_sym_5952 α).some⟩

end aux_sym_10207
