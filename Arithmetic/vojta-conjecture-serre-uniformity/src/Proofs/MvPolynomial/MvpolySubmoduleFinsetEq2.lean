module
public import Proofs.WittVector.WittNumberFieldMvpoly27

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167
namespace MvpolySubmoduleNs7
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem aux_eq_lem_14190 (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ) (a : aux_sym_87 dep) :
    aux_sym_377 p (fun l => τ l + δ) a = aux_sym_377 p τ a + δ * aux_sym_377 p 1 a := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring

end MvpolySubmoduleNs7

open aux_sym_4249.AuxNs4096.aux_sym_9450 in
theorem aux_lem_10822 : primeDef_9 := by
  intro p _ K _ ν n k τ δ γ hδ Q hQ
  rw [Submodule.mem_inf] at hQ
  obtain ⟨h1, h2⟩ := hQ
  rw [aux_sym_6919] at h1 h2 ⊢
  intro a ha
  have e1 : aux_sym_377 p 1 a ≤ (k : ℝ) := h1 a ha
  have e2 : aux_sym_377 p τ a ≤ γ := h2 a ha
  rw [MvpolySubmoduleNs7.aux_eq_lem_14190]
  nlinarith [mul_le_mul_of_nonneg_left e1 hδ]

end aux_sym_5167
