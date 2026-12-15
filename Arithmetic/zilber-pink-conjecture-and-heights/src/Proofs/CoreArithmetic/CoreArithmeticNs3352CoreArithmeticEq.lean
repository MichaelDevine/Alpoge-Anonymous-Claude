import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.ArtinGalois.CoreArithmeticNs1968MatrixLinearNs1736

set_option autoImplicit false
namespace PureShimuraBounds.CoreArithmeticNs3352
open PureShimura PureShimura.CoreArithmeticNs1968 PureShimuraBounds.Y
def IsCoreArithmeticEqPred1290 [MvpolyPolyStruct20] : Prop := ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} (s : CoreArithmeticNs1734.PolynomialRingsNs1658) {K N} (g : CoreArithmeticNs3762.MatrixDetStruct4 C s.s K N) [FiniteDimensional ℚ K] {ζ : ℂ}, IsAlgebraic ℚ ζ →
  let S := (CoreArithmeticNs3798 C).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 s).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 ζ)))
  WittSubspaceNs304 S (convex_measure_le_lem_54 1) CoreArithmeticNs3798 fun n : ℕ => WittSubspaceNs304 S (convex_measure_le_lem_54 1) CoreArithmeticNs3798 fun c : ℕ => ∃ r : Fin n → g.R,
    (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.ArtinGaloisNs2186 x y E → C.ArtinGaloisNs846 k y →
      C.PolynomialRingsNs56 k y η → ∃ k' : H.AlgClosureLoc10, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
        ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ ArtinGaloisNs2100 (c * (η + 1)) (i.elim ζ (x ∘ r))
end PureShimuraBounds.CoreArithmeticNs3352
