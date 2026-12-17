module
public import Proofs.WittVector.WittNumberFieldMvpoly10

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
open MvPolynomial NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)

namespace AuxNs6316

theorem aux_eq_zero_lem_460 {F : Type} [Field F] [NumberField F] : aux_sym_2211 (0 : 𝓞 F) = 0 := by
  simp [aux_sym_2211, NumberField.house]

theorem coeff_sum_eq_lem_15 {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (h_step_16576 : Function.Injective mon) (c : μ → R) (b : μ) :
    (∑ i, monomial (mon i) (c i)).coeff (mon b) = c b := by
  classical
  rw [coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [coeff_monomial, h_step_16576.ne hi]
  · simp

theorem coeff_sum_eq_zero_lem_2 {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ) (c : μ → R)
    (a : σ →₀ ℕ) (ha : ∀ b, mon b ≠ a) : (∑ i, monomial (mon i) (c i)).coeff a = 0 := by
  classical
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, ha i]

end AuxNs6316

open AuxNs6316 in
theorem aux_lem_20779 : AuxNs6316 := by
  intro σ μ _ κ mon h_step_16576 aux_sym_8921 F _ _ y L c hL hc hc0 hrel
  refine ⟨∑ b, monomial (mon b) (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hc0
    intro h
    exact hb (by rw [← coeff_sum_eq_lem_15 mon h_step_16576 c b, h]; simp)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial (c b) (aux_sym_8921 b)
  · intro a
    by_cases ha : ∃ b, mon b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [coeff_sum_eq_lem_15 mon h_step_16576 c b]
      exact hc b
    · push Not at ha
      rw [coeff_sum_eq_zero_lem_2 mon c a ha, aux_eq_zero_lem_460]
      exact hL
  · simpa [map_sum, eval_monomial] using hrel

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
