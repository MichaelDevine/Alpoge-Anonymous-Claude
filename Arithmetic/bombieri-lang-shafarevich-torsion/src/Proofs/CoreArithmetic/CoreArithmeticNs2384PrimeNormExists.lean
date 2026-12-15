import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.ArtinGalois.CoreArithmeticNs2384ArtinGalois258
import Proofs.CoreArithmetic.ArtinGaloisNs790ArtinGaloisNs1190
import Proofs.CoreArithmetic.ArtinGaloisNs790MatrixLinearLe
import Proofs.ArtinGalois.ArtinGaloisNs790JacobianConvexMeasureCone

namespace ArtinGaloisNs790.CoreArithmeticNs2384

open CoreArithmeticNs188
variable {p : ℕ} [Fact p.Prime]

theorem prime_norm_exists_lem_2 (n : ℕ) : ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← PadicAlgCl.norm_extends]; simp

theorem norm_le_of_prime_lem_98 {M : Type} [Field M] [NumberField M] (z : M) :
    ∃ m, ∀ (q : ℕ) [Fact q.Prime], m < q → ∀ ι : M →+* PadicAlgCl q, ‖ι z‖ ≤ 1 := by
  obtain ⟨d, hd, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ M).2
    (Algebra.IsAlgebraic.isAlgebraic z)).exists_integral_multiple
  refine ⟨d.natAbs, fun q _ hq ι => ?_⟩
  have h1 : IsIntegral (Valued.v : Valuation (PadicAlgCl q) NNReal).integer (ι (d • z)) :=
    (map_isIntegral_int ι h).tower_top
  have h2 : ‖ι (d • z)‖₊ ≤ 1 := (Valuation.integer.integers _).mem_of_integral h1
  have h3 : ‖(d : PadicAlgCl q)‖ = 1 := by
    have : ‖(d.natAbs : PadicAlgCl q)‖ = 1 := by
      rw [prime_norm_exists_lem_2, Padic.norm_natCast_eq_one_iff]
      exact Nat.coprime_of_lt_prime (by simpa using hd) hq Fact.out
    rcases Int.natAbs_eq d with e | e <;> rw [e] <;> simpa using this
  have h4 : ‖ι (d • z)‖ ≤ 1 := h2
  rwa [zsmul_eq_mul, map_mul, map_intCast, norm_mul, h3, one_mul] at h4

theorem prime_exists_lem_14 {M : Type} [Field M] [NumberField M] {z : M} (hz : z ≠ 0) :
    ∃ m, ∀ (q : ℕ) [Fact q.Prime], m < q → IsNormEqPred2 q z := by
  obtain ⟨a, ha⟩ := norm_le_of_prime_lem_98 z
  obtain ⟨b, hb⟩ := norm_le_of_prime_lem_98 z⁻¹
  refine ⟨a + b, fun q _ hq ι => matrix_linear_le_lem_16 (ha q (by omega) ι) (hb q (by omega) ι) ?_⟩
  rw [← map_mul, mul_inv_cancel₀ hz, map_one, norm_one]

end ArtinGaloisNs790.CoreArithmeticNs2384
