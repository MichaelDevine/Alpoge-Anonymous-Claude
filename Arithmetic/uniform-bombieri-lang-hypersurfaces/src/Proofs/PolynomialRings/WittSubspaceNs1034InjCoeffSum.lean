module
public import Proofs.WittSubspace.WittSubspaceNs1034PolynomialRingsNs2130

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
open MvPolynomial NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)

namespace PolynomialRingsNs2130

theorem inj_coeff_sum_eq_zero_lem {F : Type} [Field F] [NumberField F] : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  simp [logHeightFinrankDef_2, NumberField.house]

theorem coeff_sum_eq_of_inj_lem {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (h_step_hyp_18768 : Function.Injective mon) (c : μ → R) (b : μ) :
    (∑ i, monomial (mon i) (c i)).coeff (mon b) = c b := by
  classical
  rw [coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [coeff_monomial, h_step_hyp_18768.ne hi]
  · simp

theorem coeff_sum_eq_zero_lem_6 {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ) (c : μ → R)
    (a : σ →₀ ℕ) (ha : ∀ b, mon b ≠ a) : (∑ i, monomial (mon i) (c i)).coeff a = 0 := by
  classical
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, ha i]

end PolynomialRingsNs2130

open PolynomialRingsNs2130 in
theorem sum_eq_lem_1634 : PolynomialRingsNs2130 := by
  intro σ μ _ κ mon h_step_hyp_18768 IsPolyCoeffNatDegLePred6 F _ _ y L c hL hc hc0 hrel
  refine ⟨∑ b, monomial (mon b) (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hc0
    intro h
    exact hb (by rw [← coeff_sum_eq_of_inj_lem mon h_step_hyp_18768 c b, h]; simp)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial (c b) (IsPolyCoeffNatDegLePred6 b)
  · intro a
    by_cases ha : ∃ b, mon b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [coeff_sum_eq_of_inj_lem mon h_step_hyp_18768 c b]
      exact hc b
    · push Not at ha
      rw [coeff_sum_eq_zero_lem_6 mon c a ha, inj_coeff_sum_eq_zero_lem]
      exact hL
  · simpa [map_sum, eval_monomial] using hrel

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
