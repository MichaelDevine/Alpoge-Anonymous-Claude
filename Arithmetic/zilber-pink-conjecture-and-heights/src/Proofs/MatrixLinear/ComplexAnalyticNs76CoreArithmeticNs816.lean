import Proofs.ArtinGalois.CoreArithmeticNs3752PolyCoeffNat
import Proofs.MatrixLinear.CoreArithmeticNs16MvpolyPolyTot
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.W.ComplexAnalyticNs76
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs1676.ArtinGaloisNs1516 Submodule PureShimuraBounds.CoreArithmeticNs3752
open PureShimura.W (IsMvpolyPolyExistsPred54 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24)
abbrev CoreArithmeticNs816 (D H : PolynomialRingsNs280) (t : CoreArithmeticNs1920 D.n ℚ) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) : CoreArithmeticNs2664 := (CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 t).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 H).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 φ)))
variable [Sc] {D H : PolynomialRingsNs280} {t : CoreArithmeticNs1920 D.n ℚ} {φ ψ} {z : IsPolynomialRingsEqPred490 D.n ℝ} {q : ℚ}
theorem core_arithmetic_mem_lem_2 (Y : MatrixLinearNs2718 D H t φ ψ z q) (tt : t * t = 1) (s₀ : IsPolynomialRingsNeZeroPred D) : (ArtinGaloisNs1958 (CoreArithmeticNs816 D H t φ) (CoreArithmeticNs3798 q) 1 ∧ ArtinGaloisNs1958 (CoreArithmeticNs816 D H t φ) (CoreArithmeticNs3798 q⁻¹) 1) ∧
    (WittSubspaceNs304 (CoreArithmeticNs816 D H t φ) 2 CoreArithmeticNs3798 fun M : ℕ => IsMatrixMatrixExistsPred24 M φ) ∧ (WittSubspaceNs304 (CoreArithmeticNs816 D H t φ) 7 CoreArithmeticNs3798 fun R : ℕ => z ∈ span ℝ (MatrixLinearNs1676.ArtinGaloisNs1516.PolynomialRingsNs988 D t R)) ∧
    ∀ u, u = t ∨ u = φ * ψ → (∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * u = u * ω) → WittSubspaceNs304 (CoreArithmeticNs816 D H t φ) 12 CoreArithmeticNs3798 fun c : ℕ => ∀ D' ι N X, IsMatrixPrimeNormExistsPred4 D D' ι N X →
      ∃ t', t' * ι = ι * u ∧ (∀ ω ∈ IsMvpolyPolyExistsPred54 D', ω * t' = t' * ω) ∧ IsMatrixMatrixExistsPred24 ((N + 2) ^ c) t' := by
  have k := fun R (s : (CoreArithmeticNs816 D H t φ).p R) => CoreArithmeticNs16.core_arithmetic_mem_lem_2 (artin_galois_iff_lem_370.1 s.1).1 K.CoreArithmeticNs186.norm_le_lem_130 K.CoreArithmeticNs186.core_arithmetic_eq_lem_4304 Y tt (artin_galois_iff_lem_370.1 s.1).2.1 (artin_galois_iff_lem_370.1 s.2.2.1).2.1
    (artin_galois_iff_of_matrix_lem.1 s.2.1) (artin_galois_iff_of_matrix_lem.1 s.2.2.2)
  refine ⟨⟨⟨fun R s => ⟨(k R s).1.2.1.trans (CoreArithmeticNs3752.core_arithmetic_le_lem_2526 1 R), (k R s).1.2.2.1.trans (CoreArithmeticNs3752.core_arithmetic_le_lem_2526 1 R)⟩⟩, 
    ⟨fun R s => (CoreArithmeticNs3798 q⁻¹).mono (core_arithmetic_prop_of_sum_lem_68 (PolynomialRingsNs274.poly_coeff_nat_deg_ne_zero_lem (k R s).1.1)) (CoreArithmeticNs3752.core_arithmetic_le_lem_2526 1 R)⟩⟩,
    .convexMeasureDef_16 (prod_exists_lem_4 φ) fun R s => ⟨_, CoreArithmeticNs3752.core_arithmetic_le_lem_2526 2 R, (k R s).2.2.1.2.1⟩, .convexMeasureDef_16 Y.IsSchemesCurvesNeZeroPred10 fun R s => ⟨_, CoreArithmeticNs3752.core_arithmetic_le_lem_2526 7 R, (k R s).2.2.2⟩,
    fun u e c => .convexMeasureDef_16 (MatrixLinearNs1676.MatrixLinearNs2072.ext s₀ c) fun R s => (CoreArithmeticNs16.polynomial_rings_eq_lem_4610 (artin_galois_iff_lem_370.1 s.1).1 s₀ (artin_galois_iff_lem_370.1 s.1).2.1 c ?_).imp fun _ h => ⟨h.1.trans (CoreArithmeticNs3752.core_arithmetic_le_lem_2526 12 R), h.2⟩⟩
  rcases e with rfl | rfl
  exacts [(k R s).2.2.1.1, (k R s).2.2.1.2.2]
end PureShimuraBounds.W.ComplexAnalyticNs76
