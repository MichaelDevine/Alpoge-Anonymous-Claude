module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs228
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart6
public import Proofs.ArtinGalois.CurveReductionPrimeEqZero

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial WittSubspaceCarryNs
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittSubspaceCarryNs p k) A] [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K]

namespace ArtinGaloisNs228
variable {M : CoreArithmeticNs3300 p k K A} {E : α → A} {c : ArtinGaloisNs228 M E} {P : CoreArithmeticNs226 k K}

theorem core_arithmetic_eq_zero_lem_118 (c : ArtinGaloisNs228 M E) : ∃ φ : M.Lift, φ.IsAbsPropPred c.x = 0 :=
  M.core_arithmetic_eq_zero_lem_650 (d := matrixLinearDef_196 k (M.red c.x)) (by rw [artin_galois_eq_lem_9070 c.IsMvpolyPolyExistsPred114]; exact one_ne_zero)

theorem CoreArithmeticNs3170.core_arithmetic_eq_lem_38 (h : c.CoreArithmeticNs3170 P) : ∃ φ : M.Lift, M.LinearRecurrenceNs E P φ := by
  obtain ⟨φ, hφ⟩ := c.core_arithmetic_eq_zero_lem_118
  exact ⟨φ, h.core_arithmetic_prop_lem_50 (by rw [hφ, map_zero]; exact zero_le)⟩

omit [CharP K p] in
theorem CoreArithmeticNs3170.core_arithmetic_eq_zero_lem_836 (h : c.CoreArithmeticNs3170 P) : submoduleSuppDef k (M.red c.x) P = 0 := by
  rw [artin_galois_ne_zero_lem_34 c.IsMvpolyPolyExistsPred114]
  exact ArtinGaloisNs3078.artin_galois_eq_zero_lem_84 h (c.monic.map _) c.coeff_iff_lem_18 c.artin_galois_eq_lem_5068

omit [CharP K p] in
theorem CoreArithmeticNs3170.core_arithmetic_eq_lem_19474 (hx : IsDerivCoeffExistsPred2 k M.ArtinGaloisStruct12) (h : c.CoreArithmeticNs3170 P) :
    P.1 (matrixLinearDef_196 k M.ArtinGaloisStruct12 (M.red c.x)) = WithZero.exp (submoduleSuppDef k M.ArtinGaloisStruct12 P) := by
  have hf : matrixLinearDef_196 k M.ArtinGaloisStruct12 (M.red c.x) ≠ 0 := (artin_galois_iff_lem_552 hx).1 c.IsMvpolyPolyExistsPred114
  have h1 := DFunLike.congr_fun (artin_galois_eq_lem_1198 hx c.IsMvpolyPolyExistsPred114) P
  rw [Finsupp.add_apply, supp_eq_lem_4, h.core_arithmetic_eq_zero_lem_836] at h1
  rw [CoreArithmeticNs226.sum_eq_zero_lem_206 P hf]
  congr 1
  omega

theorem CoreArithmeticNs3170.matrix_linear_eq_lem_10104 (hx : IsDerivCoeffExistsPred2 k M.ArtinGaloisStruct12) (h : c.CoreArithmeticNs3170 P) : M.IsMatrixLinearIffPred82 E P :=
  ⟨c.x, h.matrix_linear_mem_lem_1556, h.core_arithmetic_eq_lem_19474 hx⟩

omit [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem core_arithmetic_prop_of_deriv_lem_4 (hx : P.1 (M.red c.x) ≤ 1) {U : k[X][Y]} {n : K}
    (h : aevalAeval (M.red c.x) (M.red c.y) (derivative (coeff_nat_deg_mem_lem c.G) * U) = n) (hn : P.1 n = 1) :
    c.CoreArithmeticNs3170 P := by
  have hy := artin_galois_le_lem_34 P (c.monic.map _) c.coeff_iff_lem_18 hx
  have hD := artin_galois_le_lem_358 P hx hy (derivative (coeff_nat_deg_mem_lem c.G))
  have hU := artin_galois_le_lem_358 P hx hy U
  have hle : P.1 n ≤ P.1 (aevalAeval (M.red c.x) (M.red c.y) (derivative (coeff_nat_deg_mem_lem c.G))) := by
    rw [← h, map_mul, map_mul]
    exact mul_le_of_le_one_right' hU
  unfold CoreArithmeticNs3170 ArtinGaloisNs3078
  rw [hn] at hle
  exact ⟨hx, le_antisymm hD hle⟩

end ArtinGaloisNs228
end Arithmetic2.CurveReduction
