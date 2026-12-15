import Proofs.PolynomialRings.ConstantTupleSuppSubsetPred2
import Proofs.PolynomialRings.ConstantTuplePolynomialRingsLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem polynomial_rings_lt_lem_258 (hf : CardSumStruct16) (core_arithmetic_eq_lem_15176 : IsMvpolyPolyCardLePred16) (hs : MvpolyPolyLogStruct6) (h_step_hyp_13094 : IsLogLePred80) : MvpolyPolyCardStruct10 := by
  intro ι κ φ _ _ _ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 Q J z ρ u g τ γ matrix_eq_zero_lem_168 hH
  have h_lt_hyp_600 : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos Q) (polynomial_rings_le_lem_1550 k)) matrix_eq_zero_lem_168
  obtain ⟨hz, hρ, hu⟩ := hH
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ artinGaloisDef (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h h_lt_hyp_600
    linarith [(hz l).1], (hz l).2⟩
  obtain ⟨x, hA, hG, h_eq_hyp_534⟩ := hf ι φ s k c1 matrix_linear_eq_lem_12938 (by omega) polynomial_rings_prop_lem_1164 g τ γ (fun j f => artinGaloisDef (eval z (u j f)) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hu j hj).1 f).2.1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_lt_hyp_600.le, by
      rw [div_le_iff₀ h_lt_hyp_600]; linarith [((hu j hj).1 f).2.2.2]⟩, (hu j hj).2.2.1, (hu j hj).2.2.2⟩)
  exact ⟨x, core_arithmetic_eq_lem_15176 hs h_step_hyp_13094 ι κ φ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 Q J z ρ u g τ γ x matrix_eq_zero_lem_168 ⟨hz, hρ, hu⟩ hA
    (fun i f hi => ((h_eq_hyp_534 i f).1 hi).2), hA, hG⟩

theorem PolynomialRingsStruct370 (h1 : SchemesCurvesNs34) (h_step_hyp_19634 : FinrankPrimeStruct20) (h1f : PrimeStruct64) (h2 : ArtinGaloisNs674) (h_step_hyp_14544 : CardStruct128) (h_step_hyp_35854 : CardSumStruct16) (h_step_hyp_46204 : IsMvpolyPolyCardLePred16) (h_step_hyp_55094 : MvpolyPolyLogStruct6) (h_eq_hyp_32 : CoreArithmeticNs2540) (h_step_hyp_48100 : IsMvpolyPolyPrimeLePred54) (h_step_hyp_9214 : IsMvpolyPolyPrimeLePred44)
    (h_step_hyp_13094 : IsLogLePred80) : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), IsMvpolyPolyCardExistsPred54 ι κ φ n s k := by
  intro ι κ φ _ _ _ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164
  obtain ⟨hk, hwf⟩ := h_step_hyp_14544 ι κ φ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164
  refine ⟨mvpolyPolyAbsDef_12 ι κ φ n s k, ?_, ?_⟩
  · intro T hT
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hT
    exact ⟨hwf x, hk, le_rfl⟩
  · intro Q J z ρ u g τ γ matrix_eq_zero_lem_168 hH
    obtain ⟨x, hV, hF⟩ := polynomial_rings_lt_lem_258 h_step_hyp_35854 h_step_hyp_46204 h_step_hyp_55094 h_step_hyp_13094 ι κ φ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 Q J z ρ u g τ γ matrix_eq_zero_lem_168 hH
    refine ⟨polynomialRingsDef_1060 ι κ φ n s k x, List.mem_map.2 ⟨x, by simp, rfl⟩, artinGaloisDef_864 (s := s) (k := k) n z ρ u, hV, ?_⟩
    intro p _ N hp hN prop_fld_854 hR
    exact h_step_hyp_9214 h1 h_step_hyp_19634 h1f h2 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_13094 ι κ φ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 z ρ u g τ γ x p N _ _
      (fun i f => artinGaloisDef (eval z (u i f)) / J) (fun c => ⟨(hH.2.1 c).1.1, by rw [(hH.2.1 c).2]; exact dvd_zero _⟩)
      (fun j hj f => ((hH.2.2 j hj).1 f).1.1) hp hN prop_fld_854 (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hF.2 hR hF.1

theorem polynomial_rings_prop_lem_84 (h1 : SchemesCurvesNs34) (h_step_hyp_19634 : FinrankPrimeStruct20) (h1f : PrimeStruct64) (h2 : ArtinGaloisNs674) (h_step_hyp_14544 : CardStruct128) (h_step_hyp_35854 : CardSumStruct16) (h_step_hyp_46204 : IsMvpolyPolyCardLePred16) (h_step_hyp_55094 : MvpolyPolyLogStruct6) (h_eq_hyp_32 : CoreArithmeticNs2540) (h_step_hyp_48100 : IsMvpolyPolyPrimeLePred54) (h_step_hyp_9214 : IsMvpolyPolyPrimeLePred44)
    (h_step_hyp_13094 : IsLogLePred80) : IsCardExistsPred90 constantSizeC :=
  polynomial_rings_prop_lem_1992 (PolynomialRingsStruct370 h1 h_step_hyp_19634 h1f h2 h_step_hyp_14544 h_step_hyp_35854 h_step_hyp_46204 h_step_hyp_55094 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_9214 h_step_hyp_13094)

theorem polynomial_rings_prop_lem_302 (h1 : SchemesCurvesNs34) (h_step_hyp_19634 : FinrankPrimeStruct20) (h1f : PrimeStruct64) (h2 : ArtinGaloisNs674) (h_step_hyp_14544 : CardStruct128) (h_step_hyp_35854 : CardSumStruct16) (h_step_hyp_46204 : IsMvpolyPolyCardLePred16) (h_step_hyp_55094 : MvpolyPolyLogStruct6)
    (h_step_hyp_24768 : IsPolynomialRingsEqPred836) (h_step_hyp_15842 : PrimeCardStruct2) (h_step_hyp_10838 : MvpolyPolyPrimeStruct12) (h_step_hyp_33198 : IsMvpolyPolyPrimeLePred2) (h_step_hyp_33684 : IsMvpolyPolyPrimeLePred16) (h_step_hyp_58970 : IsMvpolyPolyPrimeLePred56) (h_step_hyp_48100 : IsMvpolyPolyPrimeLePred54) (h_step_hyp_9214 : IsMvpolyPolyPrimeLePred44) (h_step_hyp_13094 : IsLogLePred80) :
    IsCardExistsPred90 constantSizeC :=
  polynomial_rings_prop_lem_84 h1 h_step_hyp_19634 h1f h2 h_step_hyp_14544 h_step_hyp_35854 h_step_hyp_46204 h_step_hyp_55094 (h_step_hyp_24768 h1f h_step_hyp_13094 h_step_hyp_15842 h_step_hyp_10838 h_step_hyp_33198 h_step_hyp_33684 h_step_hyp_58970) h_step_hyp_48100 h_step_hyp_9214 h_step_hyp_13094

end Arithmetic2.ConstantTuple
