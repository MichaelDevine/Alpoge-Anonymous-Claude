import Proofs.NumberField.NumberFieldMvpolyMatrix103
import Proofs.NumberField.NumberFieldPlaceMvpolyLe

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs8

open NumberField Height MvPolynomial Module

namespace AuxNs3836

theorem aux_eq_lem_7605 {q D : ℕ} {μ : Fin q →₀ ℕ} (h : μ ∈ auxDef_1897 q D) : μ.degree = D := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp h
  rw [Finsupp.degree_eq_sum]
  simpa using Finset.Nat.mem_antidiagonalTuple.mp ht

theorem coeff_sum_le_lem_8 {σ : Type*} (μ : σ →₀ ℕ) :
    ∑ s ∈ (monomial μ (1 : ℤ)).support, |((monomial μ (1 : ℤ)).coeff s : ℝ)| ≤ 1 := by
  classical
  simp [support_monomial]

theorem eq_of_number_field_lem_48 (F : Type) [Field F] [NumberField F] (q D : ℕ) :
    max (mulHeightBound fun μ : auxDef_1897 q D => monomial μ.1 (1 : F)) 1 = 1 := by
  refine le_antisymm ?_ (le_max_right _ _)
  have h := aux_sym_5167.V.aux_sym_388.finrank_le_of_mvpoly_coeff_lem (F := F)
    (fun μ : auxDef_1897 q D => monomial μ.1 (1 : ℤ)) le_rfl fun μ => coeff_sum_le_lem_8 μ.1
  simpa [map_monomial] using h

end AuxNs3836

theorem aux_lem_6334 : AuxNs3836 := by
  intro F _ _ q D x
  have hhom : ∀ μ : auxDef_1897 q D, (monomial μ.1 (1 : F)).IsHomogeneous D :=
    fun μ => isHomogeneous_monomial _ (AuxNs3836.aux_eq_lem_7605 μ.2)
  have key := logHeight_eval_le hhom x
  rw [AuxNs3836.eq_of_number_field_lem_48, Real.log_one, zero_add] at key
  exact key

end aux_sym_5167.AuxNs409.AuxNs8
