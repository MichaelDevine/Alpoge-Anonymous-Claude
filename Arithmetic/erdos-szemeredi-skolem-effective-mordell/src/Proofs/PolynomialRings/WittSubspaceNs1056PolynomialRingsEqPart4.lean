module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem polynomial_rings_eq_lem_7068 (hB : IsMvpolyPolyLogExistsPred10) (hD : IsMvpolyPolyWeightedHomogExistsPred24) (h2 : IsMvpolyPolySqrtExistsPred) (hS : IsMvpolyPolyPrimeEqZeroPred2) (hE : IsPrimeMemPred18) (h3 : IsMvpolyPolyPrimeExistsPred26) : IsMvpolyPolyLogExistsPred24 := by
  intro a b δ Φ hΦ
  obtain ⟨D, hD0, h_discr_eq_hyp_4, hg⟩ := hB a b δ Φ hΦ
  refine ⟨D, hD0, h_discr_eq_hyp_4, ?_⟩
  intro ν hν p hp h_nat_deg_hyp h_step_hyp_50076 x hx
  have prop_fld_1748 : δ + 2 < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have h_step_hyp_58940 : ArtinGaloisNs210 p a b Φ := hg p hp h_nat_deg_hyp (by omega)
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, -, -, hr₁, hd₁, -, -, -, -, -⟩ := hD p a b δ Φ hΦ h_step_hyp_58940 prop_fld_1748
  obtain ⟨Q, E, T, hT, h_le_hyp_12414, hiso, h_mem_hyp_680, hind, coeff_ne_zero_of_val_lem⟩ := h2 p a b δ ν l₁ m₁ Φ x hΦ h_step_hyp_58940 hν h_step_hyp_50076 hr₁ hd₁ hx
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  refine ⟨IsCoreArithmeticEqPred10 p a b Q, (E : ℝ) / p, ?_, hE p a b E Q hiso, coeff_ne_zero_of_val_lem, ?_⟩
  · rw [div_le_iff₀ hpos]
    linarith [mul_comm (p : ℝ) (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1)]
  · exact h3 p a b δ ν E T Φ Q hΦ h_step_hyp_58940 hν h_step_hyp_50076 hT h_le_hyp_12414 hiso
      (fun l m hr hd => hS p a b δ (p * ν) Φ l₁ m₁ l m Q hΦ h_step_hyp_58940 prop_fld_1748 hr₁ hd₁ hr hd hind)

end Arithmetic2.Roth.WittSubspaceNs1056
