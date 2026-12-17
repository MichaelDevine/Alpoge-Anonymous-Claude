import Proofs.MvPolynomial.MvpolyMatrixDet124
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe6
import Proofs.Valuation.ValuationDerivationMvpolyEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs6818.aux_sym_6058
open aux_sym_10004 MvPolynomial Module aux_sym_10583
noncomputable section
variable {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] {ν : ℕ} {y : Fin ν → K} {D : Fin ν → Derivation κ K K}

theorem aux_ne_zero_lem_260 (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (S₀ : Set K)
    (hS : S₀.Finite) (N j : ℕ) (hj : 0 < j) (x : Fin (ν + 1) → K) (hx : x = Fin.cons 1 y) : ∃ U : Finset (Fin ν → K),
    (∀ u ∈ U, auxDef_7729 D u ≠ 0) ∧ ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∀ c, (∀ a, x a / x c ∈ O) → ∃ u ∈ U,
      (∀ i, O.valuation (u i) = 1) ∧ ∃ T : K →+* aux_sym_4958 ν K, (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧
        (∀ g, (T g).coeff 0 = g) ∧ (∀ a, aux_sym_5701 O N (T (x a / x c)) 1) ∧ (∀ g ∈ S₀, g ∈ O → aux_sym_5701 O N (T g) 1) ∧
        1 ≤ O.valuation (aux_decl_770 fun a => T (x a / x c)).det ^ j * O.valuation (auxDef_7729 D u * x c ^ (ν + 1)) ^ (j + 2 * ν) :=
  AuxNs3360.aux_ne_zero_lem_260 hy hD S₀ hS N j hj x hx

end
end AuxNs6818.aux_sym_6058
