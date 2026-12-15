import Proofs.CoreArithmetic.CoreArithmeticUnitPart20
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticIffPart3
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixExistsPred152

namespace CoreArithmeticNs2522

open Arithmetic2.AbelianHeights NumberField IsDedekindDomain

theorem prime_spectrum_matrix_exists_lem (g : ℕ) : ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
    (A : AbelianVariety K) (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
    A.dim = g ∧ Siegel Ω ∧ A.IsMatrixPropPred20 σ Ω ∧ ∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w := by
  obtain ⟨K, _, X, σ, U, t, u, Ω, N, d, x, s, n, k⟩ := matrix_linear_eq_lem_10984 g
  obtain ⟨-, S, good⟩ := core_arithmetic_eq_lem_4054 K X
  refine ⟨K, inferInstance, ⟨X.X, X.grp, X.proper, X.integral⟩, σ, Ω, S, d, s, ⟨U, t, u, N, ⟨x.1, x.2, x.3, x.4⟩, n, k⟩,
    fun w hw γ hγ ⟨p, prime, e, above, inertia⟩ m P hm hP => ?_⟩
  exact good w hw ⟨γ.toRingEquiv, fun z hz => hγ ⟨z, hz⟩⟩ ⟨⟨p, e, above⟩, fun z hz => by simpa using inertia z hz⟩ m P
    (by simpa [SchemesCurvesGaloisNs4.CoreArithmeticNs1746] using hm) hP

end CoreArithmeticNs2522
