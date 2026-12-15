module
public import Proofs.MatrixLinear.CurveReductionPolynomialRingsNs2156
public import Proofs.CoreArithmetic.CoreArithmeticNs3300CoreArithmeticEq
public import Proofs.ArtinGalois.CurveReductionPrimeEqZero

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial WittSubspaceCarryNs
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittSubspaceCarryNs p k) A] [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K]

private theorem core_arithmetic_le_lem_4708 {a b c : ℤᵐ⁰} (hc : c ≠ 0)
    (h : c * a ≤ c * b) : a ≤ b := by
  simpa [inv_mul_cancel_left₀ hc] using mul_le_mul_right h c⁻¹

private theorem core_arithmetic_le_lem_5152 {a b : ℤᵐ⁰} {n : ℤ} (h : WithZero.exp n * a ≤ b) :
    a ≤ WithZero.exp (-n) * b := by
  calc a = (WithZero.exp n)⁻¹ * (WithZero.exp n * a) :=
        (inv_mul_cancel_left₀ WithZero.exp_ne_zero a).symm
    _ ≤ (WithZero.exp n)⁻¹ * b := mul_le_mul_right h _
    _ = WithZero.exp (-n) * b := by rw [WithZero.exp_neg]

namespace CoreArithmeticNs3300
variable {M : CoreArithmeticNs3300 p k K A} {E : α → A} {P : CoreArithmeticNs226 k K} (hx : IsDerivCoeffExistsPred2 k M.ArtinGaloisStruct12) {φ ψ : M.Lift}
include hx

theorem LinearRecurrenceNs.core_arithmetic_prop_lem_2972 (hφ : M.LinearRecurrenceNs E P φ)
    (h : P.1 (ψ.IsAbsPropPred M.coord - φ.IsAbsPropPred M.coord) ≤ WithZero.exp (-(p * submoduleSuppDef k M.ArtinGaloisStruct12 P))) :
    M.LinearRecurrenceNs E P ψ := by
  intro b hb a
  have hd := artin_galois_eq_lem_9070 hx
  have h1 := hφ b hb a
  have hr : P.1 (M.red (E a * Ring.inverse (E b))) ≤ 1 := by
    rw [map_mul, M.core_arithmetic_eq_zero_lem_890, map_mul, map_inv₀]
    have polynomial_rings_eq_lem_496 : P.1 (M.red (E b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hb.1
    calc P.1 (M.red (E a)) * (P.1 (M.red (E b)))⁻¹ ≤ P.1 (M.red (E b)) * (P.1 (M.red (E b)))⁻¹ :=
          mul_le_mul_left (hb.2 a) _
      _ = 1 := mul_inv_cancel₀ polynomial_rings_eq_lem_496
  have hD := artin_galois_le_lem_3422 hx P hr
  have hsub := M.core_arithmetic_eq_lem_24600 hd φ ψ (E a * Ring.inverse (E b))
  rw [sub_eq_iff_eq_add'] at hsub
  rw [hsub]
  refine Valuation.map_add_le _ h1 ?_
  rw [map_mul, map_pow]
  calc _ ≤ WithZero.exp (submoduleSuppDef k M.ArtinGaloisStruct12 P) ^ p * WithZero.exp (-(p * submoduleSuppDef k M.ArtinGaloisStruct12 P)) :=
        mul_le_mul' (pow_le_pow_left' hD p) h
    _ = 1 := by rw [← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul, add_neg_cancel, WithZero.exp_zero]

theorem LinearRecurrenceNs.combinatorics_graph_le_lem_32 (hc : M.IsMatrixLinearIffPred82 E P) (hφ : M.LinearRecurrenceNs E P φ) (hψ : M.LinearRecurrenceNs E P ψ) :
    P.1 (ψ.IsAbsPropPred M.coord - φ.IsAbsPropPred M.coord) ≤ WithZero.exp (-(p * submoduleSuppDef k M.ArtinGaloisStruct12 P)) := by
  obtain ⟨z, hz, h_norm_lt_hyp_44⟩ := hc
  have hd := artin_galois_eq_lem_9070 hx
  have h1 := ((artin_galois_le_lem_1960.1 hz) φ hφ).2
  have h2 := ((artin_galois_le_lem_1960.1 hz) ψ hψ).2
  have hle : P.1 (ψ.IsAbsPropPred z - φ.IsAbsPropPred z) ≤ 1 := Valuation.map_sub_le _ h2 h1
  rw [M.core_arithmetic_eq_lem_24600 hd φ ψ z, map_mul, map_pow, h_norm_lt_hyp_44, ← WithZero.exp_nsmul, nsmul_eq_mul] at hle
  exact (core_arithmetic_le_lem_5152 hle).trans_eq (mul_one _)

theorem LinearRecurrenceNs.core_arithmetic_prop_lem_2812 (hφ : M.LinearRecurrenceNs E P φ) {u : A} (hu : matrixLinearDef_196 k M.ArtinGaloisStruct12 (M.red u) ≠ 0)
    (h : P.1 (φ.IsAbsPropPred u) ≤ P.1 (matrixLinearDef_196 k M.ArtinGaloisStruct12 (M.red u)) ^ p * WithZero.exp (-(p * submoduleSuppDef k M.ArtinGaloisStruct12 P)))
    (hψ : ψ.IsAbsPropPred u = 0) : M.LinearRecurrenceNs E P ψ := by
  refine LinearRecurrenceNs.core_arithmetic_prop_lem_2972 hx hφ ?_
  have hd := artin_galois_eq_lem_9070 hx
  have hsub := M.core_arithmetic_eq_lem_24600 hd ψ φ u
  rw [hψ, sub_zero] at hsub
  rw [hsub, map_mul, map_pow] at h
  have hD : P.1 (matrixLinearDef_196 k M.ArtinGaloisStruct12 (M.red u)) ^ p ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hu)
  rw [Valuation.map_sub_swap]
  exact core_arithmetic_le_lem_4708 hD h

theorem LinearRecurrenceNs.core_arithmetic_prop_lem_2786 (hφ : M.LinearRecurrenceNs E P φ) {u : A} (hu : u ∈ M.artinGaloisDef_962 E P)
    (h : P.1 (matrixLinearDef_196 k M.ArtinGaloisStruct12 (M.red u)) = WithZero.exp (submoduleSuppDef k M.ArtinGaloisStruct12 P)) (hψ : ψ.IsAbsPropPred u = 0) :
    M.LinearRecurrenceNs E P ψ := by
  refine LinearRecurrenceNs.core_arithmetic_prop_lem_2812 hx hφ ?_ ?_ hψ
  · intro h0
    rw [h0, map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  · rw [h, ← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul, add_neg_cancel, WithZero.exp_zero]
    exact ((artin_galois_le_lem_1960.1 hu) φ hφ).2

theorem LinearRecurrenceNs.combinatorics_graph_le_lem_242 (hc : M.IsMatrixLinearIffPred82 E P) (hφ : M.LinearRecurrenceNs E P φ) :
    P.1 (M.ArtinGaloisStruct12 ^ (p - 1) + matrixLinearDef_196 k M.ArtinGaloisStruct12 (φ.IsAbsPropPred M.coord)) ≤
      WithZero.exp ((1 - (p : ℤ)) * submoduleSuppDef k M.ArtinGaloisStruct12 P) := by
  obtain ⟨z, hz, h_norm_lt_hyp_44⟩ := hc
  have hd := artin_galois_eq_lem_9070 hx
  obtain ⟨h_step_hyp_21172, matrix_linear_eq_lem_13028⟩ := (artin_galois_le_lem_1960.1 hz) φ hφ
  have hle : P.1 (M.red z ^ (p - 1) * matrixLinearDef_196 k M.ArtinGaloisStruct12 (M.red z) + matrixLinearDef_196 k M.ArtinGaloisStruct12 (φ.IsAbsPropPred z)) ≤
      WithZero.exp (submoduleSuppDef k M.ArtinGaloisStruct12 P) := by
    refine Valuation.map_add_le _ ?_ (artin_galois_le_lem_3422 hx P matrix_linear_eq_lem_13028)
    rw [map_mul, map_pow, h_norm_lt_hyp_44]
    exact mul_le_of_le_one_left' (pow_le_one' h_step_hyp_21172 _)
  rw [M.convex_measure_eq_lem_6568 _ hd φ z, map_mul, map_pow, h_norm_lt_hyp_44, ← WithZero.exp_nsmul, nsmul_eq_mul] at hle
  refine (core_arithmetic_le_lem_5152 hle).trans_eq ?_
  rw [← WithZero.exp_add]
  congr 1
  ring

end CoreArithmeticNs3300
end Arithmetic2.CurveReduction
