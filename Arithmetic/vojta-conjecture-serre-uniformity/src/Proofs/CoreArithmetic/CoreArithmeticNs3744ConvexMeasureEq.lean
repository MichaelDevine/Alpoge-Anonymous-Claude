module
public import Proofs.AbelianHeights.AbelianHeightsNs304FieldMatrixLinearNs2774
public import Proofs.MatrixLinear.CorollariesMatrixZmod8Part2

@[expose] public section

open Corollaries UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.CoreArithmeticNs3744
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem convex_measure_eq_of_prime_lem_54 (X Y : matrixZmodDef_32 p) : matrixZmodMatrixDef_16 X Y = (X + Y).det - X.det - Y.det := by
  simp only [matrixZmodMatrixDef_16, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Matrix.add_apply]
  ring

theorem core_arithmetic_eq_lem_92 (X Y : matrixZmodDef_32 p) : matrixZmodMatrixDef_16 X Y = matrixZmodMatrixDef_16 Y X := by
  rw [convex_measure_eq_of_prime_lem_54, convex_measure_eq_of_prime_lem_54, add_comm]; ring

theorem artin_galois_eq_lem_40 (X X' Y : matrixZmodDef_32 p) : matrixZmodMatrixDef_16 (X + X') Y = matrixZmodMatrixDef_16 X Y + matrixZmodMatrixDef_16 X' Y := by
  simp [matrixZmodMatrixDef_16, add_mul]

theorem finrank_sum_zmod_iff_lem (U : Sub p) (X : matrixZmodDef_32 p) : ConvexMeasureNs724 U (-X) ↔ ConvexMeasureNs724 U X := by
  simp [ConvexMeasureNs724, matrixZmodMatrixDef_16]

theorem combinatorics_graph_ne_zero_of_sum_lem_6 (U : Sub p) (Y : matrixZmodDef_32 p) :
    ∑ X, (if X ∈ U then ZMod.stdAddChar (-matrixZmodMatrixDef_16 X Y) else 0) =
      if ConvexMeasureNs724 U Y then (p : ℂ) ^ finrank (ZMod p) U else 0 := by
  split_ifs with h
  · have e : ∀ X, (if X ∈ U then ZMod.stdAddChar (-matrixZmodMatrixDef_16 X Y) else 0) = if X ∈ U then (1 : ℂ) else 0 := by
      intro X
      split_ifs with hX
      · rw [core_arithmetic_eq_lem_92, h X hX]; simp
      · rfl
    simp only [e, Finset.sum_boole]
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := U)
    rw [Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    exact_mod_cast h1
  · simp only [ConvexMeasureNs724, not_forall] at h
    obtain ⟨Z, IsConvexMeasureExistsPred82, coeff_ne_zero_of_val_lem⟩ := h
    have h1 : ZMod.stdAddChar (-matrixZmodMatrixDef_16 Z Y) ≠ 1 := by
      intro h
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h
      exact coeff_ne_zero_of_val_lem (by rw [core_arithmetic_eq_lem_92]; exact neg_eq_zero.1 (ZMod.injective_stdAddChar h))
    have h2 := Equiv.sum_comp (Equiv.addLeft Z)
      fun X => (if X ∈ U then ZMod.stdAddChar (-matrixZmodMatrixDef_16 X Y) else 0)
    simp only [Equiv.coe_addLeft, U.add_mem_iff_right IsConvexMeasureExistsPred82, artin_galois_eq_lem_40, neg_add, AddChar.map_add_eq_mul,
      ← mul_ite_zero, ← Finset.mul_sum] at h2
    by_contra h3
    exact h1 (mul_right_cancel₀ h3 (h2.trans (one_mul _).symm))

def IsConvexMeasureExistsPred2 (t : ℝ) (ht : 0 < t) : ℍ := UpperHalfPlane.mk (Complex.I * t) (by simpa using ht)

theorem prime_lt_lem_2 (t : ℝ) (ht : 0 < t) : (IsConvexMeasureExistsPred2 t ht : ℂ) ^ 2 = -((t ^ 2 : ℝ) : ℂ) := by
  simp [IsConvexMeasureExistsPred2, mul_pow]

omit [Fact p.Prime] in
theorem core_arithmetic_eq_lem_25526 (t : ℝ) (ht : 0 < t) (m : ℕ) :
    Function.Periodic.qParam p (IsConvexMeasureExistsPred2 t ht) ^ m = ((exp (-2 * π * m * t / p) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp, ← Complex.exp_nat_mul]
  congr 1
  simp only [IsConvexMeasureExistsPred2, UpperHalfPlane.coe_mk]
  push_cast
  linear_combination (2 * π * m * t / p : ℂ) * Complex.I_sq

theorem core_arithmetic_ne_zero_lem_332 (t : ℝ) (ht : 0 < t) : ModularGroup.S • IsConvexMeasureExistsPred2 t ht = IsConvexMeasureExistsPred2 t⁻¹ (inv_pos.2 ht) := by
  rw [UpperHalfPlane.modular_S_smul]
  ext1
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [IsConvexMeasureExistsPred2, UpperHalfPlane.coe_mk]
  push_cast
  apply inv_eq_of_mul_eq_one_right
  field_simp
  simp

def coreArithmeticDef_1110 (y m : ℕ) : ℝ := exp (-2 * π * m / √y)
def IsFinrankHasSumSumExistsPred (p i y m : ℕ) : ℝ := y / p ^ (4 - i) * exp (-2 * π * m * √y / p ^ 2)

theorem mvpolyPolyAbsDef_2 {G : matrixZmodDef_32 p → ℍ → ℂ} {g : ℕ → matrixZmodDef_32 p → ℂ} (hG : CoreArithmeticNs1922 G g) {i y : ℕ}
    (hi : i ≤ 4) (hy : 1 ≤ y) {U : Sub p} (hU : finrank (ZMod p) U = i) :
    ∃ s, HasSum (fun m => (coreArithmeticDef_1110 y m : ℂ) * ∑ X, if X ∈ U then g m X else 0) s ∧
      HasSum (fun m => (IsFinrankHasSumSumExistsPred p i y m : ℂ) * ∑ X, if ConvexMeasureNs724 U X then g m X else 0) (-s) := by
  obtain ⟨matrix_linear_eq_lem_5150, -, hS⟩ := hG
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have hs : 0 < √(y : ℝ) := sqrt_pos.2 hy0
  have ht : 0 < √(y : ℝ) / p := by positivity
  have key : ∀ (S : matrixZmodDef_32 p → Prop) t (ht : 0 < t), HasSum
      (fun m : ℕ => ((exp (-2 * π * m * t / p) : ℝ) : ℂ) * ∑ X, if S X then g m X else 0)
      (∑ X, if S X then G X (IsConvexMeasureExistsPred2 t ht) else 0) := fun S t ht => by
    simp only [Finset.mul_sum]
    refine hasSum_sum fun X _ => ?_
    split_ifs
    · have h := (matrix_linear_eq_lem_5150 X).2 (IsConvexMeasureExistsPred2 t ht)
      simp only [pow_zero, one_mul, core_arithmetic_eq_lem_25526] at h
      simpa only [mul_comm] using h
    · simp [hasSum_zero]
  refine ⟨_, by
    convert key (· ∈ U) _ (inv_pos.2 ht) using 4 with m
    unfold coreArithmeticDef_1110
    congr 1
    field_simp, ?_⟩
  have h := (key (ConvexMeasureNs724 U) _ ht).mul_left ((y / p ^ (4 - i) : ℝ) : ℂ)
  convert h using 1
  · funext m
    rw [← mul_assoc, ← Complex.ofReal_mul]
    unfold IsFinrankHasSumSumExistsPred
    congr 4
    field_simp
  · have hX : ∀ X, (if X ∈ U then G X (IsConvexMeasureExistsPred2 _ (inv_pos.2 ht)) else 0) = (IsConvexMeasureExistsPred2 _ ht : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ *
        ∑ Y, (if X ∈ U then ZMod.stdAddChar (-matrixZmodMatrixDef_16 X Y) else 0) * G Y (IsConvexMeasureExistsPred2 _ ht)) := fun X => by
      rw [← core_arithmetic_ne_zero_lem_332 _ ht, hS]
      split_ifs <;> simp
    simp only [hX]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, combinatorics_graph_ne_zero_of_sum_lem_6, hU]
    simp only [prime_lt_lem_2, div_pow, sq_sqrt hy0.le, ite_mul, zero_mul, ← mul_ite_zero, ← Finset.mul_sum]
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have e : (p : ℂ) ^ 4 = p ^ i * p ^ (4 - i) := by rw [← pow_add]; congr 1; omega
    generalize (∑ X : matrixZmodDef_32 p, if ConvexMeasureNs724 U X then G X (IsConvexMeasureExistsPred2 _ ht) else 0) = z
    push_cast
    field_simp
    rw [e]; ring

end
end AbelianHeightsNs304.CoreArithmeticNs3744
