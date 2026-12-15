import Proofs.MatrixLinear.ContainsSpecialLinearMatrixLinearNs1270
import Proofs.MatrixLinear.ArtinGaloisNs3042AbelianHeightsNs314
import Proofs.PolynomialRings.MatrixLinearNs1338SumMem1160
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs2312.ContainsSpecialLinear
open ArtinGaloisNs2890 MvPolynomial Module ArtinGaloisNs3042
noncomputable section
variable {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] {ν : ℕ} {y : Fin ν → K} {D : Fin ν → Derivation κ K K}

theorem coeff_eq_of_val_lem (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (S₀ : Set K)
    (hS : S₀.Finite) (N j : ℕ) (hj : 0 < j) (x : Fin (ν + 1) → K) (hx : x = Fin.cons 1 y) : ∃ U : Finset (Fin ν → K),
    (∀ u ∈ U, IsInfPlaceFinPlaceExistsPred4 D u ≠ 0) ∧ ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∀ c, (∀ a, x a / x c ∈ O) → ∃ u ∈ U,
      (∀ i, O.valuation (u i) = 1) ∧ ∃ T : K →+* MatrixLinearNs1270 ν K, (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧
        (∀ g, (T g).coeff 0 = g) ∧ (∀ a, AbelianHeightsNs314 O N (T (x a / x c)) 1) ∧ (∀ g ∈ S₀, g ∈ O → AbelianHeightsNs314 O N (T g) 1) ∧
        1 ≤ O.valuation (ideal_deg_exists_of_mvpoly_poly_lem fun a => T (x a / x c)).det ^ j * O.valuation (IsInfPlaceFinPlaceExistsPred4 D u * x c ^ (ν + 1)) ^ (j + 2 * ν) :=
  MatrixLinearNs1338.coeff_eq_of_val_lem hy hD S₀ hS N j hj x hx

end
end PolynomialRingsNs2312.ContainsSpecialLinear
