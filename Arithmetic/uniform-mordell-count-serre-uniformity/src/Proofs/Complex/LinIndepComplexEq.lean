module
public import Proofs.Topology.LinIndepComplexFilter

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane

theorem aux_eq_lem_12086 {L L' : PeriodPair} (h : L.lattice = L'.lattice) (n : ℕ) :
    L.G n = L'.G n := by
  rw [PeriodPair.G, PeriodPair.G, h]

private theorem aux_ne_zero_lem_281 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

private theorem aux_ne_zero_lem_698 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

private theorem aux_sym_10760 (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro aux_sym_6739
  set z := L.ω₂ / L.ω₁ with hz
  have h1 := aux_ne_zero_lem_281 L
  have hzr : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [aux_sym_6739]
  have h2 : L.ω₂ = (z.re : ℂ) * L.ω₁ := by
    rw [← hzr, hz, div_mul_cancel₀ _ h1]
  have h3 : z.re • L.ω₁ + (-1 : ℝ) • L.ω₂ = 0 := by
    rw [h2, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have := (LinearIndependent.pair_iff.1 L.indep) _ _ h3
  norm_num at this

theorem complex_ne_zero_lem_38 (L : PeriodPair) :
    ∃ (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0), L.lattice = (linIndepComplexDef_8 τ μ hμ).lattice := by
  have h1 := aux_ne_zero_lem_281 L
  have h2 := aux_ne_zero_lem_698 L
  rcases lt_or_gt_of_ne (aux_sym_10760 L) with aux_sym_6739 | aux_sym_6739
  · have h_step_48710 : 0 < (L.ω₁ / L.ω₂).im := by
      rw [← inv_div, Complex.inv_im, neg_div]
      exact neg_pos.2 (div_neg_of_neg_of_pos aux_sym_6739 (Complex.normSq_pos.2 (div_ne_zero h2 h1)))
    refine ⟨UpperHalfPlane.mk (L.ω₁ / L.ω₂) h_step_48710, L.ω₂, h2, ?_⟩
    simp only [PeriodPair.lattice, linIndepComplexDef_8, mul_div_cancel₀ _ h2,
      Set.pair_comm L.ω₁ L.ω₂]
  · refine ⟨UpperHalfPlane.mk (L.ω₂ / L.ω₁) aux_sym_6739, L.ω₁, h1, ?_⟩
    simp only [PeriodPair.lattice, linIndepComplexDef_8, mul_div_cancel₀ _ h1]

end AuxNs3019
