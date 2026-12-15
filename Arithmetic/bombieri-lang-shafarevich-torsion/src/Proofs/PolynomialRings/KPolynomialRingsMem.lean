import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsEqPart5
import Proofs.ArtinGalois.ArtinGaloisNs790JacobianConvexMeasureCone
import Proofs.PolynomialRings.KPolynomialRingsEqPart6
import Proofs.MatrixLinear.KMatrixLinearNs1282

namespace CoreArithmeticNs1168.K

open Complex ComplexConjugate
open ArtinGaloisNs790 MvPolynomial
variable {κ N : ℕ} {ι : AlgebraicNumbers →+* ℂ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem polynomial_rings_mem_of_abs_lem {x : ℂ}
    (h : {y | ∃ ψ : RingAut ℂ, (∀ a, ψ (ι a) = ι a) ∧ y = ψ x}.Finite) : x ∈ ι.range := by
  let := ι.toAlgebra
  by_contra hx
  obtain ⟨ψ, h1, h2⟩ := polynomial_rings_eq_lem_1576 (k := AlgebraicNumbers) (a := x) fun ha =>
    hx (minpoly.mem_range_of_degree_eq_one AlgebraicNumbers x
      (IsAlgClosed.degree_eq_one_of_irreducible AlgebraicNumbers (minpoly.irreducible ha.isIntegral)))
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => x + n)
    (fun a b e => by simpa using e) (fun n => ?_) h
  induction n with
  | zero => exact ⟨1, fun _ => rfl, by simp⟩
  | succ n ih =>
    obtain ⟨χ, c1, c2⟩ := ih
    refine ⟨χ.trans ψ, fun a => (congrArg ψ (c1 a)).trans (h1 a), ?_⟩
    rw [RingEquiv.trans_apply, ← c2, map_add, h2, map_natCast]
    push_cast
    ring

end CoreArithmeticNs1168.K
