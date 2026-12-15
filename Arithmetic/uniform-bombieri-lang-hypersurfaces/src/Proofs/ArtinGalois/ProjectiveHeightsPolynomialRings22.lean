import Proofs.ArtinGalois.ProjectiveHeightsMvpolyPolyLt
import Proofs.CoreArithmetic.SchemeSettingCoreArithmetic3764

noncomputable section

namespace Arithmetic2.ProjectiveHeights

open HeightTransfer V.SchemeSetting

section CoreArithmeticNs2600

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def polynomial_rings_prop_lem_22 (A : Subalgebra k K) (O : ValuationSubring K) (hA : ∀ a : A, (a : K) ∈ O) :
    PrimeSpectrum A :=
  ⟨(IsLocalRing.maximalIdeal O).comap (((A.val : A →+* K)).codRestrict O hA), inferInstance⟩

theorem artin_galois_subset_lem_56 (A : Subalgebra k K) (O : ValuationSubring K)
    (hA : ∀ a : A, (a : K) ∈ O) :
    IsIdealAbsPrimeExistsPred A (polynomial_rings_prop_lem_22 A O hA) ⊆ O := by
  rintro y ⟨s, hs, hsy⟩
  have hs1 : O.valuation (s : K) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hA s)) (not_lt.1 fun hlt => hs ?_)
    exact Ideal.mem_comap.2 ((O.valuation_lt_one_iff _).2 hlt)
  have h_val_eq_hyp_4 := (O.valuation_le_one_iff _).2 (hA ⟨_, hsy⟩)
  rw [map_mul, hs1, one_mul] at h_val_eq_hyp_4
  exact (O.valuation_le_one_iff _).1 h_val_eq_hyp_4

end CoreArithmeticNs2600

variable {M : ℕ} (X : ConvexMeasureIncNs M)

open Classical in
def artinGaloisDef_814 : ArtinGaloisNs80 ℚ X.K where
  M := M
  x b := if X.x b = 0 then 1 else X.x b
  x_zero := by simp [X.one]
  x_ne b := by
    by_cases h : X.x b = 0
    · simp [h]
    · simp [h]
  adjoin_x := by
    rw [eq_top_iff, ← X.top]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨b, rfl⟩
    by_cases h : X.x b = 0
    · rw [h]
      exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨b, by simp [h]⟩

theorem artin_galois_eq_lem_9556 : IsArtinGaloisEqPred96 := by
  intro h_step_hyp_13192 h_step_hyp_4060 h_eq_hyp_746 M X h_step_hyp_14776
  have hT : HasTrdeg ℚ X.K X.n := ⟨X.x ∘ X.T, X.basis⟩
  refine h_eq_hyp_746.1 ℚ X.K X.n hT fun _ => ?_
  obtain ⟨-, m, ω, h_step_hyp_26658, hω⟩ := h_step_hyp_14776
  obtain ⟨J, A, hA, hcov⟩ := h_step_hyp_13192 ℚ X.K X.n hT ⟨artinGaloisDef_814 X⟩
  refine ⟨hT, m, ω, h_step_hyp_26658, fun i O hO => ?_⟩
  obtain ⟨j, hj⟩ := hcov O hO
  exact core_arithmetic_prop_lem_300 (artin_galois_subset_lem_56 (A j) O fun a => hj a a.2)
    (h_step_hyp_4060 ℚ X.K X.n m (A j) (hA j) hT (ω i) (hω i) _)

end Arithmetic2.ProjectiveHeights
