module

public import Proofs.ConvexMeasure.MatrixLinearNs1650PolynomialRings1108
import Proofs.CoreArithmetic.CoreArithmeticNs1686CoreArithmeticEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}

namespace MatrixLinearNs850
open Classical in
def artinGaloisDef_1432 (a : ℕ) (u : IsSubmoduleIffPred42 p m) (D : ℕ) (t : AlgClosureLoc6 p) : ConvexMeasureLatticeNs (Ω.Sub Unit) :=
  if h : t = 0 then 1 else convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (Units.mk0 t h))⁻¹ * X.a (convexMeasureDef_476 a u) *
    convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (Units.mk0 t h))
theorem convex_measure_eq_lem_7370 (a : ℕ) (u : IsSubmoduleIffPred42 p m) (D : ℕ) : X.artinGaloisDef_1432 a u D 0 = 1 := dite_eq_left rfl
private theorem convex_measure_eq_lem_2632 (a : ℕ) (u : IsSubmoduleIffPred42 p m) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) :
    X.artinGaloisDef_1432 a u D t = convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D t)⁻¹ * X.a (convexMeasureDef_476 a u) * convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D t) := by
  rw [artinGaloisDef_1432, dite_eq_right t.ne_zero, Units.mk0_val]
theorem abs_eq_lem_130 (a D : ℕ) (t : AlgClosureLoc6 p) : X.artinGaloisDef_1432 a 0 D t = 1 := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · exact X.convex_measure_eq_lem_7370 a 0 D
  · rw [convex_measure_eq_lem_2632, matrix_linear_eq_lem_3310, map_one, mul_one, map_inv, inv_mul_cancel]
theorem convex_measure_eq_lem_1756 (a : ℕ) (u u' : IsSubmoduleIffPred42 p m) (D : ℕ) (t : AlgClosureLoc6 p) :
    X.artinGaloisDef_1432 a (u + u') D t = X.artinGaloisDef_1432 a u D t * X.artinGaloisDef_1432 a u' D t := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · simp only [convex_measure_eq_lem_7370, mul_one]
  · simp only [convex_measure_eq_lem_2632, matrix_linear_eq_lem_618, map_mul, map_inv convexMeasureDef_274]
    group
theorem convex_measure_eq_lem_2084 (a : ℕ) (u : IsSubmoduleIffPred42 p m) (D : ℕ) (r : (AlgClosureLoc6 p)ˣ) (t : AlgClosureLoc6 p) :
    convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D r)⁻¹ * X.artinGaloisDef_1432 a u D t * convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D r) = X.artinGaloisDef_1432 a u D (r * t) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [mul_zero, convex_measure_eq_lem_7370, mul_one, map_inv, inv_mul_cancel]
  · rw [← Units.val_mul, mul_comm r t]
    simp only [convex_measure_eq_lem_2632, map_mul, map_inv convexMeasureDef_274]
    group
private theorem artin_galois_ne_zero_lem_64 (a : ℕ) (u : IsSubmoduleIffPred42 p m) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) {N : CoreArithmeticNs3798 p m} (h : MatrixLinearNs1468 N)
    (hN : WittSubspaceNs908 (Finsupp.single a 1) N) :
    X.artinGaloisDef_1432 a u D t • X.ζ N = convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D t)⁻¹ • X.ζ (matrix_linear_eq_lem_120 (convexMeasureDef_476 a u) N) := by
  rw [convex_measure_eq_lem_2632, mul_smul, mul_smul, CoreArithmeticNs1686.core_arithmetic_eq_lem_402 (n := X.matrixLinearDef_216 a) (X.sum_mem_lem_1840 h hN), X.matrix_linear_eq_lem_3236 _ h]
theorem convex_measure_eq_lem_4584 (a : ℕ) (u : IsSubmoduleIffPred42 p m) (D : ℕ) (t : AlgClosureLoc6 p) {N : CoreArithmeticNs3798 p m} (h : MatrixLinearNs1468 N) (hN : N ≤ hyp 1 a) :
    X.artinGaloisDef_1432 a u D t • X.ζ N = X.ζ N := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [convex_measure_eq_lem_7370, one_smul]
  · rw [X.artin_galois_ne_zero_lem_64 a u D t h (CoreArithmeticNs1686.matrix_linear_eq_lem_9184 hN), CoreArithmeticNs1686.matrix_linear_eq_lem_7960 u hN]
    exact CoreArithmeticNs1686.core_arithmetic_eq_lem_5246 (X.sum_mem_lem_1840 h (CoreArithmeticNs1686.matrix_linear_eq_lem_9184 hN)) D t

variable {i a b : ℕ} (hi : i ≤ m) (h : a ≠ b)
include h in
private theorem convex_measure_eq_lem_4266 (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) : X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D t • X.ζ (absDef_232 i a b 0) = X.polynomialRingsDef_1108 i a b 1 D t ∧
    (X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D t)⁻¹ • X.ζ (absDef_232 i a b 0) = X.polynomialRingsDef_1108 i a b (-1) D t := by
  have key : ∀ q, X.artinGaloisDef_1432 a (q • convexMeasureDef_40 b) D t • X.ζ (absDef_232 i a b 0) = X.polynomialRingsDef_1108 i a b q D t := fun q => by
    rw [X.artin_galois_ne_zero_lem_64 _ _ _ _ (.inl (CoreArithmeticNs1686.matrix_linear_eq_zero_of_zmod_lem_16 _ _ _ _)) (CoreArithmeticNs1686.zmod_ne_lem_18 _), CoreArithmeticNs1686.matrix_linear_eq_of_zmod_lem_68 h, zero_add, polynomialRingsDef_1108]
  refine ⟨by simpa only [one_smul] using key 1, ?_⟩
  rw [← key, neg_smul, one_smul, inv_eq_of_mul_eq_one_right]
  rw [← convex_measure_eq_lem_1756, add_neg_cancel, abs_eq_lem_130]
private theorem convex_measure_eq_of_zmod_lem_78 (s : ZMod (p ^ (m + 1))) (D : ℕ) (r t : (AlgClosureLoc6 p)ˣ) :
    X.polynomialRingsDef_1108 i a b s D (t * r) = convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D r)⁻¹ • X.polynomialRingsDef_1108 i a b s D t := by
  simp only [polynomialRingsDef_1108, map_mul, mul_inv_rev, mul_smul]
include hi h
set_option linter.unusedSectionVars false in
theorem core_arithmetic_eq_lem_12982 {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) : X.MatrixLinearNs1816 (Finsupp.single a 1) (absDef_232 i a b s) := CoreArithmeticNs1686.core_arithmetic_eq_lem_12982 X h hs
theorem core_arithmetic_eq_lem_13398 : X.IsConvexMeasureEqPred18 i a b := CoreArithmeticNs1686.core_arithmetic_eq_lem_13398 X hi h
private theorem convex_measure_eq_lem_1064 (s t r : ι → (AlgClosureLoc6 p)ˣ) (hr : ∀ x, (s x : AlgClosureLoc6 p) + t x = r x) :
    CoreArithmeticNs1194 p (fun D x => ((X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (t x))⁻¹ * X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (r x) * (X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (s x))⁻¹) •
      X.ζ (absDef_232 i a b 0)) fun _ _ => X.ζ (absDef_232 i a b 0) := by
  have one : ∀ x, ((s x / r x : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p) + (t x / r x : (AlgClosureLoc6 p)ˣ) = 1 := fun x => by
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, ← add_div, hr, div_self (r x).ne_zero]
  have base := (((X.core_arithmetic_eq_lem_13398 hi h).comp fun _ x => ⟨(s x / r x, t x / r x), one x⟩).smul
    fun D x => convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (r x))⁻¹).smul fun D x => (X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (t x))⁻¹
  refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => ?_).trans (base.trans (.core_arithmetic_eq_lem_216 fun D x => ?_))
  · have e := X.convex_measure_eq_of_zmod_lem_78 (i := i) (a := a) (b := b) (-1) D (r x) (s x / r x)
    rw [div_mul_cancel] at e
    rw [mul_smul, mul_smul, (X.convex_measure_eq_lem_4266 h D (s x)).2, e, X.convex_measure_eq_lem_2632 a _ D (r x), mul_smul, mul_smul, map_inv convexMeasureDef_274,
      smul_inv_smul]
  · rw [← convex_measure_eq_of_zmod_lem_78, div_mul_cancel, ← (X.convex_measure_eq_lem_4266 h D (t x)).1, inv_smul_smul]
theorem convex_measure_eq_lem_1480 (s t : ι → AlgClosureLoc6 p) (hst : ∀ x, s x + t x ≠ 0) :
    CoreArithmeticNs1194 p (fun D x => ((X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (t x))⁻¹ * X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (s x + t x) * (X.artinGaloisDef_1432 a (convexMeasureDef_40 b) D (s x))⁻¹) •
      X.ζ (absDef_232 i a b 0)) fun _ _ => X.ζ (absDef_232 i a b 0) := by
  refine CoreArithmeticNs1194.convex_measure_prop_lem_1706 (fun x => s x = 0 ∨ t x = 0) fun J => ?_
  by_cases matrix_eq_zero_lem_168 : J
  · refine .core_arithmetic_eq_lem_216 fun D x => ?_
    rcases x.2.mpr matrix_eq_zero_lem_168 with e | e <;> simp [e, convex_measure_eq_lem_7370]
  · have ne : ∀ x : {x // (s x = 0 ∨ t x = 0) = J}, s x ≠ 0 ∧ t x ≠ 0 := fun x => not_or.1 fun e => matrix_eq_zero_lem_168 (x.2.mp e)
    exact X.convex_measure_eq_lem_1064 hi h (fun x => .mk0 _ (ne x).1) (fun x => .mk0 _ (ne x).2) (fun x => .mk0 _ (hst x))
      fun _ => rfl
end MatrixLinearNs850

end PlacedTensorLiouville.MatrixLinearNs1650
