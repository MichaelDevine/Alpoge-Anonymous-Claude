module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs2982
public import Proofs.PolynomialRings.CurveReductionDerivEqMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction.CoreArithmeticNs3300
variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittSubspaceCarryNs p k) A] [CharP K p] (M : CoreArithmeticNs3300 p k K A) (d : Derivation k K K)

theorem core_arithmetic_eq_lem_14140 (φ : M.Lift) :
    CoreArithmeticNs2982 p k M.red fun u => M.red u ^ (p - 1) * d (M.red u) + d (φ.IsAbsPropPred u) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have core_arithmetic_prop_of_abs_lem_6 : ∀ a : K, d (a ^ p) = 0 := fun a => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have deriv_coeff_nat_deg_le_lem_6 : ∀ a : K, a ^ (p - 1) * a = a ^ p := fun a => by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  refine ⟨fun u v => ?_, fun u v => ?_, fun l => ?_⟩
  · simp only [φ.core_arithmetic_eq_lem_11184, map_add, polynomial_rings_eq_lem_6900]
    ring
  · rw [φ.core_arithmetic_eq_lem_7814, map_mul, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      core_arithmetic_prop_of_abs_lem_6, core_arithmetic_prop_of_abs_lem_6, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [mul_pow, ← deriv_coeff_nat_deg_le_lem_6 (M.red u), ← deriv_coeff_nat_deg_le_lem_6 (M.red v)]
    ring
  · rw [φ.core_arithmetic_eq_lem_9032, M.artin_galois_eq_lem_5758, Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp

theorem convex_measure_eq_lem_6568 (hd : d M.ArtinGaloisStruct12 = 1) (φ : M.Lift) (u : A) :
    M.red u ^ (p - 1) * d (M.red u) + d (φ.IsAbsPropPred u) =
      d (M.red u) ^ p * (M.ArtinGaloisStruct12 ^ (p - 1) + d (φ.IsAbsPropPred M.coord)) := by
  have h := M.core_arithmetic_eq_lem_8666 hd (M.core_arithmetic_eq_lem_14140 d φ) u
  simp only [CoreArithmeticNs3300.ArtinGaloisStruct12] at hd ⊢
  rw [h, hd, mul_one]

end Arithmetic2.CurveReduction.CoreArithmeticNs3300
