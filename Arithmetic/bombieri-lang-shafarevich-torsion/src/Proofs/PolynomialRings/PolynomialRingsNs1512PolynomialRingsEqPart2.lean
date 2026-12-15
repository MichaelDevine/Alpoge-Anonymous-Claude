module
public import Proofs.WittSubspace.PolynomialRingsNs1512MvpolyPolyPrime
import Proofs.MatrixLinear.MatrixLinearNs24BijEq20
import Proofs.CoreArithmetic.MatrixLinearNs24CoreArithmeticNs1776
import Proofs.PolynomialRings.MatrixLinearNs24PolynomialRingsEqPart2

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1512
open MvPolynomial MatrixLinearNs24

public theorem polynomial_rings_eq_lem_7004 : IsMvpolyPolyPrimeExistsPred46 := by
  intro p _ σ S _ _ P x ξ
  have ring := core_arithmetic_eq_lem_15162 polynomial_rings_eq_lem_6794
  obtain ⟨V, _, first, second, hj, hb⟩ := ring p S 1
  choose v core_arithmetic_eq_lem_15176 using fun j => hb.2 (x (algebraMap (MvPolynomial σ ℤ) P.Ring (X j)), ξ j)
  let h := eval₂Hom (Int.castRingHom V) v
  have e : ∀ a, first (h a) = x.comp (algebraMap _ P.Ring) a := fun a => RingHom.congr_fun (f := first.comp h)
    (MvPolynomial.ringHom_ext (fun r => by simp) fun j => by simpa [h] using congrArg Prod.fst (core_arithmetic_eq_lem_15176 j)) a
  obtain ⟨δ, h₁, h₂⟩ := matrix_linear_eq_lem_10284 ring p (MvPolynomial σ ℤ) P.Ring S x 1 (fun a => second (h a))
    ⟨fun a b => by rw [map_add, hj.map_add, e, e], fun a b => by rw [map_mul, hj.map_mul, e, e]⟩
  exact ⟨δ, h₁, fun j => by simpa [h, h₂] using congrArg Prod.snd (core_arithmetic_eq_lem_15176 j)⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1512
