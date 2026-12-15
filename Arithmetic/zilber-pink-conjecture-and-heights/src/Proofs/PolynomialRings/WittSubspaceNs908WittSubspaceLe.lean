import Proofs.WittSubspace.WittSubspaceNs908InfPlaceFinrank

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 polynomialRingsDef_600 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 IsMvpolyPolyLtPred4 mvpolyPolyLogDef_4)

private theorem witt_subspace_le_lem {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (matrix_eq_zero_lem_168 : 0 < J)
    (h : logHeightFinrankDef_2 x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ logHeightFinrankDef_2 x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 matrix_eq_zero_lem_168
  linarith

theorem polynomial_rings_le_lem_1806 (hH : InfPlaceFinrankLogStruct4) (hW : WittSubspaceStruct126) (hP : IsWittSubspaceNeZeroPred46) : PolynomialRingsNs398 := by
  intro F _ _ ι _ n s k _ hn hnk hs J z u g τ γ M matrix_eq_zero_lem_168 hz hu hM h_matrix_hyp_10
  have h_le_hyp_8702 : ∀ l, 0 ≤ τ l := fun l => witt_subspace_le_lem matrix_eq_zero_lem_168 (hz l).1
  exact ⟨h_le_hyp_8702, (hW ι n s k τ u hn hnk fun l => ⟨h_le_hyp_8702 l, (hz l).2⟩).2.1,
    hP hH F ι n s k hn hnk hs J z u g τ γ M matrix_eq_zero_lem_168 hz hu hM h_matrix_hyp_10⟩

theorem polynomial_rings_le_lem_1884 (hN : IsLogPrimeLePred4) (hH : InfPlaceFinrankLogStruct4) (hO : LogPrimeStruct) (h_step_hyp_38376 : IsLogPrimeNeZeroPred) (hSC : IsInfPlaceLogPrimeNeZeroPred) : IsInfPlacePrimeCardNeZeroPred := by
  intro hT F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c matrix_eq_zero_lem_168 hz h_step_hyp_48842 hq norm_le_lem_540 hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨h_lt_hyp_1466, -, h_eq_hyp_322, h_le_hyp_15252, hQq, h_eq_hyp_6570⟩ := hN hT F k Q' q J hk matrix_eq_zero_lem_168 hq norm_le_lem_540
  have hz' : ∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, witt_subspace_le_lem h_lt_hyp_1466 (hz l).1, (hz l).2⟩
  have h_eq_hyp_4800 := hO F ι n s k hn hnk Q' J z u τ q c h_lt_hyp_1466 hq h_le_hyp_15252 hz'
  have h_eq_hyp_1992 := h_step_hyp_38376 hH F ι n s k hn hnk Q' J z u τ q c h_lt_hyp_1466 hq h_le_hyp_15252 hQq hz' (fun j => (h_step_hyp_48842 j j.2).1)
  have h_eq_hyp_5260 := hSC hH F ι n s k hn hnk Q' J z u τ q c h_lt_hyp_1466 hq h_le_hyp_15252 hQq h_eq_hyp_6570 hz' (fun j => h_step_hyp_48842 j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, h_eq_hyp_322⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact h_eq_hyp_4800.1 l
  · exact h_eq_hyp_4800.2
  · fin_cases a
    · exact h_eq_hyp_1992 j 0 (Or.inl rfl)
    · exact h_eq_hyp_1992 j 1 (Or.inr rfl)
    · exact h_eq_hyp_5260 j 2 (Or.inl rfl)
    · exact h_eq_hyp_5260 j 3 (Or.inr rfl)

theorem polynomial_rings_eq_lem_1054 (hS : MvpolyPolyStruct380) (hV : MvpolyPolyPrimeStruct6) : MvpolyPolyPrimeStruct20 := by
  intro F _ _ ι κ _ _ n s k _ _ hn hnk _ IsAbsExistsPred382 Q' J z ρ u τ q c matrix_eq_zero_lem_168 hQ hτ hρ hq
  obtain ⟨h_mem_hyp_1406, matrix_linear_eq_lem_8968⟩ := hV F ι κ n s k J z ρ u τ q c hq fun i => (hρ i).2
  exact ⟨fun i => ⟨hS F ι κ n s k hn hnk IsAbsExistsPred382 Q' J ρ u τ matrix_eq_zero_lem_168 hQ hτ (fun i => (hρ i).1) i, h_mem_hyp_1406 i⟩, matrix_linear_eq_lem_8968⟩

theorem abs_lt_lem_132 (hM : MvpolyPolyStruct384) (hW : MvpolyPolySuppStruct12) : MvpolyPolyTotDegStruct16 := by
  intro F _ _ ι κ _ _ n s k τ ρ u R _ σ hτ hρ
  refine ⟨?_, hW F ι κ n k τ ρ R σ hτ hρ⟩
  rintro (i | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hM ι s (𝓞 F) R σ (ackermannBound n k τ) (suppMvpolyPolyDef n k τ ρ i) (ρ i)
  · fin_cases a <;> simp [relativeLogHeight]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
