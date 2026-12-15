import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart62
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLt
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart43
import Proofs.ArtinGalois.CoreArithmeticNs2522PrimeSpectrumMatrix

namespace Arithmetic2.AbelianHeights

theorem artin_galois_prop_lem_1774 (hD : IsMvpolyPolyMatrixExistsPred96)
    (hT : IsMatrixCardExistsPred6) (hG : IsMatrixExistsPred170) (matrix_eq_zero_lem_168 : IsMatrixNeZeroPred8)
    (hK : IsMatrixEqPred26) (hO : IsMatrixExistsPred46)
    (h_step_hyp_33476 : IsWittSubspaceExistsPred274) (h_step_hyp_20032 : IsWittSubspaceExistsPred88) :
    IsMvpolyPolyFinrankExistsPred100 ∧ IsMvpolyPolyMatrixExistsPred86 :=
  ⟨core_arithmetic_eq_lem_17288, core_arithmetic_prop_lem_3452 hD hT hG matrix_eq_zero_lem_168 hK hO h_step_hyp_33476 h_step_hyp_20032⟩

theorem artin_galois_prop_lem_2960 (hD : IsMvpolyPolyMatrixExistsPred96)
    (hT : IsMatrixCardExistsPred6) (hG : IsMatrixExistsPred170) (matrix_eq_zero_lem_168 : IsMatrixNeZeroPred8)
    (hK : IsMatrixEqPred26) (hO : IsMatrixExistsPred46)
    (h_step_hyp_33476 : IsWittSubspaceExistsPred274) (h_step_hyp_20032 : IsWittSubspaceExistsPred88) :
    IsMvpolyPolyFinrankExistsPred70 ∧ IsMvpolyPolyMatrixExistsPred86 :=
  ⟨core_arithmetic_eq_lem_7880, core_arithmetic_prop_lem_3452 hD hT hG matrix_eq_zero_lem_168 hK hO h_step_hyp_33476 h_step_hyp_20032⟩

theorem artin_galois_prop_lem_1102 (hD : IsMvpolyPolyMatrixExistsPred96)
    (hT : IsMatrixCardExistsPred6) (hG : IsMatrixExistsPred170) (matrix_eq_zero_lem_168 : IsMatrixNeZeroPred8)
    (hK : IsMatrixEqPred26) (hO : IsMatrixExistsPred46)
    (h_step_hyp_33476 : IsWittSubspaceExistsPred274) (h_step_hyp_20032 : IsWittSubspaceExistsPred88)
    (hS : IsPolynomialRingsEqPred884) : IsPrimeSpectrumIdealNormIdealExistsPred6 ∧ IsPrimeSpectrumExistsPred6 ∧ IsPrimeSpectrumEqPred8 :=
  ⟨core_arithmetic_eq_lem_19164, core_arithmetic_prop_lem_3994 hD hT hG matrix_eq_zero_lem_168 hK hO h_step_hyp_33476 h_step_hyp_20032 hS,
    core_arithmetic_prop_lem_3588 hD hT hG matrix_eq_zero_lem_168 hK hO h_step_hyp_33476 h_step_hyp_20032 hS⟩


theorem artin_galois_eq_lem_9714 : IsMvpolyPolyFinrankExistsPred100 ∧ IsMvpolyPolyMatrixExistsPred86 :=
  ⟨core_arithmetic_eq_lem_17288, core_arithmetic_eq_lem_19624⟩

theorem artin_galois_eq_lem_7648 : IsMvpolyPolyFinrankExistsPred70 ∧ IsMvpolyPolyMatrixExistsPred86 :=
  ⟨core_arithmetic_eq_lem_7880, core_arithmetic_eq_lem_19624⟩

theorem artin_galois_prop_lem_1644 :
    IsPrimeSpectrumIdealNormIdealExistsPred6 ∧ IsPrimeSpectrumExistsPred6 ∧ IsPrimeSpectrumEqPred8 :=
  ⟨core_arithmetic_eq_lem_19164, core_arithmetic_eq_lem_23558, core_arithmetic_eq_lem_7138⟩


open Module NumberField IsDedekindDomain in
theorem prime_spectrum_exists_lem (g : ℕ) :
    ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : AbelianVariety K)
      (S : Finset (HeightOneSpectrum (𝓞 K))),
      A.dim = g ∧ A.IsMatrixExistsPred160 ∧ ∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w := by
  obtain ⟨K, hK, A, σ, Ω, S, hd, h_step_hyp_61992, hT, hS⟩ := CoreArithmeticNs2522.prime_spectrum_matrix_exists_lem g
  exact ⟨K, hK, A, S, hd, ⟨σ, Ω, h_step_hyp_61992, hT⟩, hS⟩

end Arithmetic2.AbelianHeights
