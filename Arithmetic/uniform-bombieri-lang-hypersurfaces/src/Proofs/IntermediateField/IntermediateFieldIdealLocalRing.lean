import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly114
import Proofs.General.AuxLemmas1048

noncomputable section

namespace aux_sym_5167.AuxNs4873

open AuxNs228 V.aux_sym_956

section AuxNs4442

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def aux_decl_415 (A : Subalgebra k K) (O : ValuationSubring K) (hA : ∀ a : A, (a : K) ∈ O) :
    PrimeSpectrum A :=
  ⟨(IsLocalRing.maximalIdeal O).comap (((A.val : A →+* K)).codRestrict O hA), inferInstance⟩

theorem subset_of_subalgebra_lem (A : Subalgebra k K) (O : ValuationSubring K)
    (hA : ∀ a : A, (a : K) ∈ O) :
    subalgebraDef_22 A (aux_decl_415 A O hA) ⊆ O := by
  rintro y ⟨s, hs, hsy⟩
  have hs1 : O.valuation (s : K) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hA s)) (not_lt.1 fun hlt => hs ?_)
    exact Ideal.mem_comap.2 ((O.valuation_lt_one_iff _).2 hlt)
  have h_step_29111 := (O.valuation_le_one_iff _).2 (hA ⟨_, hsy⟩)
  rw [map_mul, hs1, one_mul] at h_step_29111
  exact (O.valuation_le_one_iff _).1 h_step_29111

end AuxNs4442

variable {M : ℕ} (X : AuxNs2966 M)

open Classical in
def intermediateFieldDef_36 : AuxNs400 ℚ X.K where
  M := M
  x b := if X.x b = 0 then 1 else X.x b
  x_zero := by simp [X.one]
  x_ne b := by
    by_cases h : X.x b = 0
    · simp [h]
    · simp [h]
  intermediate_field_fld_3 := by
    rw [eq_top_iff, ← X.top]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨b, rfl⟩
    by_cases h : X.x b = 0
    · rw [h]
      exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨b, by simp [h]⟩

theorem aux_lem_30183 : auxDef_845 := by
  intro h_step_11635 h_step_3579 h_step_4500 M X h_step_13020
  have hT : HasTrdeg2 ℚ X.K X.n := ⟨X.x ∘ X.T, X.basis⟩
  refine h_step_4500.1 ℚ X.K X.n hT fun _ => ?_
  obtain ⟨-, m, ω, h_step_23585, hω⟩ := h_step_13020
  obtain ⟨J, A, hA, hcov⟩ := h_step_11635 ℚ X.K X.n hT ⟨intermediateFieldDef_36 X⟩
  refine ⟨hT, m, ω, h_step_23585, fun i O hO => ?_⟩
  obtain ⟨j, hj⟩ := hcov O hO
  exact aux_lem_2167 (subset_of_subalgebra_lem (A j) O fun a => hj a a.2)
    (h_step_3579 ℚ X.K X.n m (A j) (hA j) hT (ω i) (hω i) _)

end aux_sym_5167.AuxNs4873
