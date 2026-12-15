import Proofs.CoreArithmetic.CoreArithmeticNs2430CoreArithmetic1952
import Proofs.MatrixLinear.MatrixLinearNs2708Zmod206Part2

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs370

namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430.MatrixLinearOmegaNs

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ)

abbrev polynomial_rings_mem_of_has_deriv_deriv_lem : MatrixLinearNs370.CurveReduction p Ω :=
  submoduleDef p (primeDef_168 p) (primeDef_210 (X.matrixLinearDef_216 0).up (MatrixLinearNs2708.MatrixLinearNs1182 X 0 1 1) (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2)

theorem convex_measure_eq_lem_3164 (s : OnePoint (AlgClosureLoc6 p)) : (polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 s = MatrixLinearNs2708.matrixLinearDef X 0 1 s := convex_measure_eq_lem_6696 p _ _ s

private theorem card_sum_mem_lem_18 : (primeDef_168 p).card = 3 := by
  classical
  simp [primeDef_168]

private theorem sum_mem_lem_578 (f : OnePoint (AlgClosureLoc6 p) → ℝ) :
    ∑ v ∈ primeDef_168 p, f v = f ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) + f ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) + f ∞ := by
  classical
  simp [primeDef_168, Finset.sum_insert, add_assoc]

theorem matrix_linear_le_lem_246 (t : AlgClosureLoc6 p) (matrix_linear_exists_lem_1318 : t ≠ 0) (core_arithmetic_eq_lem_1284 : t ≠ 1) :
    norm_integral_eq_of_measurable_lem (polynomial_rings_mem_of_has_deriv_deriv_lem X) ^ 2 ≤ (polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_le_lem_46 (t : AlgClosureLoc6 p) ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 (t : AlgClosureLoc6 p)) := by
  have hs : ((t : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) ∉ primeDef_168 p := by simp [primeDef_168, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284]
  have := convex_measure_le_of_card_lem p (primeDef_168 p) (primeDef_210 (X.matrixLinearDef_216 0).up (MatrixLinearNs2708.MatrixLinearNs1182 X 0 1 1) (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2) (by rw [card_sum_mem_lem_18]; norm_num)
    hs 1 (by rw [card_sum_mem_lem_18]; norm_num) one_ne_zero (polynomial_rings_mem_of_has_deriv_deriv_lem X)
  rw [convex_measure_eq_zero_lem_266, NNReal.coe_one, div_one, inv_one, one_smul, ← convex_measure_eq_lem_6696] at this
  exact this


private theorem matrix_linear_eq_lem_9992 :
    (polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_le_lem_46 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) (X.matrixLinearDef_216 0).up + (polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_le_lem_46 ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))
        (MatrixLinearNs2708.MatrixLinearNs1182 X 0 1 1) + (polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_le_lem_46 ∞ (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2 - (polynomial_rings_mem_of_has_deriv_deriv_lem X).matrix_linear_le_lem_12 = norm_integral_eq_of_measurable_lem (polynomial_rings_mem_of_has_deriv_deriv_lem X) ^ 2 := by
  have H := (convex_measure_eq_lem_3984 p (primeDef_168 p) (primeDef_210 (X.matrixLinearDef_216 0).up (MatrixLinearNs2708.MatrixLinearNs1182 X 0 1 1) (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2)).eq
  rw [ConvexMeasureNs2026.ConvexMeasureNs1422.PolynomialRingsLemmasNs, sum_mem_lem_578, MatrixLinearNs2708.core_arithmetic_eq_lem_8316, MatrixLinearNs2708.core_arithmetic_eq_lem_11588, MatrixLinearNs2708.core_arithmetic_eq_lem_1450] at H
  exact H

private theorem matrix_linear_le_lem_2382 :
    (polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_le_lem_46 ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) (MatrixLinearNs2708.MatrixLinearNs1182 X 0 1 1) ≤ norm_integral_eq_of_measurable_lem (polynomial_rings_mem_of_has_deriv_deriv_lem X) ^ 2 := by
  have h := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_3826 (polynomial_rings_mem_of_has_deriv_deriv_lem X) ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) (MatrixLinearNs2708.MatrixLinearNs1182 X 0 1 1)
  have fib : (polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = MatrixLinearNs2708.MatrixLinearNs1182 X 0 1 1 := by
    rw [convex_measure_eq_lem_3164]; exact MatrixLinearNs2708.matrix_linear_eq_lem_9832 X zero_ne_one
  have n := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4080 (polynomial_rings_mem_of_has_deriv_deriv_lem X) ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))
  rw [fib] at h n
  rwa [convex_measure_eq_zero_lem_266, n] at h

theorem matrix_linear_le_lem_704 (hsum : tensorLiouvilleDef_126 (X.matrixLinearDef_216 0).up (MatrixLinearNs2708.matrixLinearDef X 0 1 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) +
      tensorLiouvilleDef_126 (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2 (MatrixLinearNs2708.matrixLinearDef X 0 1 ∞) ≤ κ) : (polynomial_rings_mem_of_has_deriv_deriv_lem X).matrix_linear_le_lem_12 ≤ κ := by
  have e := matrix_linear_eq_lem_9992 X
  have h0 := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_3826 (polynomial_rings_mem_of_has_deriv_deriv_lem X) ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) (X.matrixLinearDef_216 0).up
  have hinf := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_3826 (polynomial_rings_mem_of_has_deriv_deriv_lem X) ∞ (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2
  rw [convex_measure_eq_lem_3164] at h0 hinf
  linarith [matrix_linear_le_lem_2382 X]

theorem matrix_linear_le_lem_148 (hgen : ∃ a b : AlgClosureLoc6 p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ norm_integral_eq_of_measurable_lem (polynomial_rings_mem_of_has_deriv_deriv_lem X) ^ 2 - tensorLiouvilleDef_126 (MatrixLinearNs2708.matrixLinearDef X 0 1 (a : AlgClosureLoc6 p)) (MatrixLinearNs2708.matrixLinearDef X 0 1 (b : AlgClosureLoc6 p))) :
    κ ≤ (polynomial_rings_mem_of_has_deriv_deriv_lem X).matrix_linear_le_lem_12 := by
  obtain ⟨a, b, hab, ha0, polynomial_rings_lt_lem_106, polynomial_rings_eq_lem_496, hb1, hk⟩ := hgen
  have fin : (polynomial_rings_mem_of_has_deriv_deriv_lem X).ConvexMeasureNs310 :=
    (convex_measure_eq_lem_3984 p (primeDef_168 p) (primeDef_210 (X.matrixLinearDef_216 0).up (MatrixLinearNs2708.MatrixLinearNs1182 X 0 1 1) (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2)).fin
  rw [← convex_measure_eq_lem_3164, ← convex_measure_eq_lem_3164] at hk
  have mkPlacedTensor := convex_measure_le_lem_668 p (a := ((a : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) (b := ((b : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)))
    (by simpa using hab) ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 (a : AlgClosureLoc6 p)) ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 (b : AlgClosureLoc6 p)) fin
  have matrix_deriv_coeff_eq_lem := matrix_linear_le_lem_246 X a ha0 polynomial_rings_lt_lem_106
  have IsCoreArithmeticLtPred24 := matrix_linear_le_lem_246 X b polynomial_rings_eq_lem_496 hb1
  have box := ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (polynomial_rings_mem_of_has_deriv_deriv_lem X) ((a : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) 0
    ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 (a : AlgClosureLoc6 p) ⊞₂ (polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 (b : AlgClosureLoc6 p))
  rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, zero_add, convex_measure_eq_lem_5090 0, convex_measure_eq_lem_2852] at box
  have h_eq_hyp_8314 := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_3826 (polynomial_rings_mem_of_has_deriv_deriv_lem X) ((a : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))
    ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 (a : AlgClosureLoc6 p) ⊞₂ (polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 (b : AlgClosureLoc6 p))
  have self := CoreArithmeticNs2318.convex_measure_eq_lem_2582 ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 (a : AlgClosureLoc6 p)) ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 (b : AlgClosureLoc6 p))
  have IsCombinatoricsGraphLePred60 : norm_integral_eq_of_measurable_lem ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 (a : AlgClosureLoc6 p)) = norm_integral_eq_of_measurable_lem (polynomial_rings_mem_of_has_deriv_deriv_lem X) := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4080 _ _
  have c1 := convex_measure_eq_lem_500 (polynomial_rings_mem_of_has_deriv_deriv_lem X) (ConvexMeasureNs2026.ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p)
    ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 (a : AlgClosureLoc6 p) ⊞₂ (polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 (b : AlgClosureLoc6 p)))
  have c2 := convex_measure_eq_lem_500 ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 (a : AlgClosureLoc6 p) ⊞₂ (polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 (b : AlgClosureLoc6 p)) ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 (a : AlgClosureLoc6 p))
  have h_step_hyp_34976 : norm_integral_eq_of_measurable_lem ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 (a : AlgClosureLoc6 p)) ^ 2 = norm_integral_eq_of_measurable_lem (polynomial_rings_mem_of_has_deriv_deriv_lem X) ^ 2 := by rw [IsCombinatoricsGraphLePred60]
  linarith

theorem matrix_linear_le_lem_1400 (hsum : tensorLiouvilleDef_126 (X.matrixLinearDef_216 0).up (MatrixLinearNs2708.matrixLinearDef X 0 1 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) +
      tensorLiouvilleDef_126 (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2 (MatrixLinearNs2708.matrixLinearDef X 0 1 ∞) ≤ κ) (matrix_linear_eq_lem_5466 : κ ≤ (polynomial_rings_mem_of_has_deriv_deriv_lem X).matrix_linear_le_lem_12) :
    norm_integral_eq_of_measurable_lem (polynomial_rings_mem_of_has_deriv_deriv_lem X) ^ 2 ≤
      (polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_le_lem_46 ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) := by
  have e := matrix_linear_eq_lem_9992 X
  have h0 := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_3826 (polynomial_rings_mem_of_has_deriv_deriv_lem X) ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) (X.matrixLinearDef_216 0).up
  have hinf := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_3826 (polynomial_rings_mem_of_has_deriv_deriv_lem X) ∞ (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2
  rw [convex_measure_eq_lem_3164] at h0 hinf
  rw [convex_measure_eq_lem_3164, MatrixLinearNs2708.matrix_linear_eq_lem_9832 X zero_ne_one]
  linarith

open Classical in
private def matrix_lt_lem : GL (Fin 2) (AlgClosureLoc6 p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)

open Classical in
private theorem zmod_exists_lem_48 (t : AlgClosureLoc6 p) : (matrix_lt_lem : GL (Fin 2) (AlgClosureLoc6 p)) • ((t : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) =
    ((1 - t : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
  simp [matrix_lt_lem, OnePoint.smul_some_eq_ite, neg_add_eq_sub]

open Classical in
private theorem zmod_eq_lem_356 : (matrix_lt_lem : GL (Fin 2) (AlgClosureLoc6 p)) • (∞ : OnePoint (AlgClosureLoc6 p)) = ∞ := by
  simp [matrix_lt_lem, OnePoint.smul_infty_eq_ite]

open Classical in
private theorem matrix_linear_eq_lem_2900
    (hinf : X.a (MatrixLinearNs2708.matrixLinearDef_1148 p m 0 1) • MatrixLinearNs2708.matrixLinearDef X 0 1 ∞ = MatrixLinearNs2708.matrixLinearDef X 0 1 ∞) :
    (polynomial_rings_mem_of_has_deriv_deriv_lem X).artin_galois_eq_zero_of_mvpoly_poly_lem_20 matrix_lt_lem =
      (polynomial_rings_mem_of_has_deriv_deriv_lem X).hom (X.act.hom (MatrixLinearNs2708.matrixLinearDef_1148 p m 0 1)) (X.act.matrixLinearDef_900 (MatrixLinearNs2708.matrixLinearDef_1148 p m 0 1) Unit) := by
  refine ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => ?_
  induction s using OnePoint.rec with
  | infty => rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_1338, zmod_eq_lem_356, ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_eq_lem_2718, convex_measure_eq_lem_3164]; exact hinf.symm
  | coe t =>
    rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_1338, zmod_exists_lem_48, ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_eq_lem_2718, convex_measure_eq_lem_3164, convex_measure_eq_lem_3164]
    exact (MatrixLinearNs2708.matrix_linear_eq_lem_12516 X zero_ne_one t).symm

open Classical in
private theorem matrix_linear_eq_lem_13438
    (hinf : X.a (MatrixLinearNs2708.matrixLinearDef_1148 p m 0 1) • MatrixLinearNs2708.matrixLinearDef X 0 1 ∞ = MatrixLinearNs2708.matrixLinearDef X 0 1 ∞) :
    (polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_le_lem_46 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) =
      (polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_le_lem_46 ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) := by
  have e := matrix_linear_eq_lem_2900 X hinf
  have linear_recurrence_eq_lem_96 : (matrix_lt_lem (p := p)) • ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
    rw [zmod_exists_lem_48, sub_zero]
  have ms := (ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_6728 (polynomial_rings_mem_of_has_deriv_deriv_lem X) (polynomial_rings_mem_of_has_deriv_deriv_lem X) ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))
    ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) (matrix_lt_lem (p := p))).2.2
  have fib : (polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) =
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 (X.act.hom (MatrixLinearNs2708.matrixLinearDef_1148 p m 0 1)) (X.act.matrixLinearDef_900 (MatrixLinearNs2708.matrixLinearDef_1148 p m 0 1) Unit)
        ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) := by
    rw [← ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_eq_lem_2718, ← e, ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_1338, linear_recurrence_eq_lem_96]
  rw [linear_recurrence_eq_lem_96, e] at ms
  have key : ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))
      (ConvexMeasureNs826.matrix_linear_prop_lem_2170 (X.act.hom (MatrixLinearNs2708.matrixLinearDef_1148 p m 0 1)) (X.act.matrixLinearDef_900 (MatrixLinearNs2708.matrixLinearDef_1148 p m 0 1) Unit)
        ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))))
      ((polynomial_rings_mem_of_has_deriv_deriv_lem X).hom (X.act.hom (MatrixLinearNs2708.matrixLinearDef_1148 p m 0 1)) (X.act.matrixLinearDef_900 (MatrixLinearNs2708.matrixLinearDef_1148 p m 0 1) Unit)) =
      (polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_le_lem_46 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) :=
    ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_1708 _ _ _ _ _
  rw [← fib] at key
  exact key.symm.trans ms

omit [Fact p.Prime] in
private theorem submodule_zmod_eq_lem_4 : coreArithmeticDef_62 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) ⊓ coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) • convexMeasureDef_40 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h1 := congrArg (fun v : IsSubmoduleIffPred42 p m => v 1) hd
  simp at h1
  simp [← h1]

omit [Fact p.Prime] in
private theorem submodule_zmod_eq_lem_10 : coreArithmeticDef_62 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) ⊓ coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) • (convexMeasureDef_40 0 + convexMeasureDef_40 1)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h0 := congrArg (fun v : IsSubmoduleIffPred42 p m => v 0) hd
  simp at h0
  rw [← hd, smul_smul, h0, zero_smul]

omit [Fact p.Prime] in
private theorem zmod_eq_lem_340 : coreArithmeticDef_62 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) ⊔ coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) • (convexMeasureDef_40 0 + convexMeasureDef_40 1)) =
    coreArithmeticDef_62 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) ⊔ coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) • convexMeasureDef_40 0) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup.2 ?_)
  · exact ⟨(p : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (p : ZMod (p ^ (m + 1))) • convexMeasureDef_40 0, Submodule.mem_span_singleton_self _, by rw [smul_add, add_comm]⟩
  · exact ⟨-((p : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1), Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)), (p : ZMod (p ^ (m + 1))) • (convexMeasureDef_40 0 + convexMeasureDef_40 1),
      Submodule.mem_span_singleton_self _, by rw [smul_add]; abel⟩

theorem matrix_linear_eq_of_zmod_lem_148
    (hinf : MatrixLinearNs2708.matrixLinearDef X 0 1 ∞ = X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 1)) ⊞₂ X.ζ (coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) • convexMeasureDef_40 0))) :
    X.a (MatrixLinearNs2708.matrixLinearDef_1148 p m 0 1) • MatrixLinearNs2708.matrixLinearDef X 0 1 ∞ = MatrixLinearNs2708.matrixLinearDef X 0 1 ∞ := by
  have fg := fun v : IsSubmoduleIffPred42 p m => (Or.inl (Submodule.fg_span_singleton v) : MatrixLinearNs1468 (coreArithmeticDef_62 v))
  rw [hinf, ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, X.matrix_linear_eq_lem_3236 _ (fg _), X.matrix_linear_eq_lem_3236 _ (fg _), submodule_eq_lem_302, submodule_eq_lem_302, map_smul,
    MatrixLinearNs2708.matrix_linear_ne_lem_52 zero_ne_one, MatrixLinearNs2708.matrix_linear_ne_lem_8 zero_ne_one]
  have neg : coreArithmeticDef_62 (-convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) = coreArithmeticDef_62 (convexMeasureDef_40 1) := by
    rw [← neg_one_smul (ZMod (p ^ (m + 1))) (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  rw [neg, X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod _ _ (fg _) (fg _), X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod _ _ (fg _) (fg _), submodule_zmod_eq_lem_4, submodule_zmod_eq_lem_10, zmod_eq_lem_340]

theorem matrix_linear_prop_of_zmod_lem_28
    (hinf : MatrixLinearNs2708.matrixLinearDef X 0 1 ∞ = X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 1)) ⊞₂ X.ζ (coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) • convexMeasureDef_40 0)))
    (hsum : tensorLiouvilleDef_126 (X.matrixLinearDef_216 0).up (MatrixLinearNs2708.matrixLinearDef X 0 1 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) +
      tensorLiouvilleDef_126 (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2 (MatrixLinearNs2708.matrixLinearDef X 0 1 ∞) ≤ κ)
    (hgen : ∃ a b : AlgClosureLoc6 p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ norm_integral_eq_of_measurable_lem (polynomial_rings_mem_of_has_deriv_deriv_lem X) ^ 2 - tensorLiouvilleDef_126 (MatrixLinearNs2708.matrixLinearDef X 0 1 (a : AlgClosureLoc6 p)) (MatrixLinearNs2708.matrixLinearDef X 0 1 (b : AlgClosureLoc6 p))) :
    (polynomial_rings_mem_of_has_deriv_deriv_lem X).ConvexMeasureNs310 ∧ (polynomial_rings_mem_of_has_deriv_deriv_lem X).matrix_linear_le_lem_12 ≤ κ ∧
      ∀ t : AlgClosureLoc6 p, norm_integral_eq_of_measurable_lem (polynomial_rings_mem_of_has_deriv_deriv_lem X) ^ 2 ≤ (polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_le_lem_46 (t : AlgClosureLoc6 p) ((polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 (t : AlgClosureLoc6 p)) := by
  have matrix_linear_eq_lem_5466 := matrix_linear_le_lem_148 X hgen
  refine ⟨(convex_measure_eq_lem_3984 p (primeDef_168 p) (primeDef_210 (X.matrixLinearDef_216 0).up (MatrixLinearNs2708.MatrixLinearNs1182 X 0 1 1) (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2)).fin,
    matrix_linear_le_lem_704 X hsum, fun t => ?_⟩
  by_cases h0 : t = 0
  · subst h0
    rw [matrix_linear_eq_lem_13438 X (matrix_linear_eq_of_zmod_lem_148 X hinf)]
    exact matrix_linear_le_lem_1400 X hsum matrix_linear_eq_lem_5466
  by_cases h1 : t = 1
  · subst h1
    exact matrix_linear_le_lem_1400 X hsum matrix_linear_eq_lem_5466
  exact matrix_linear_le_lem_246 X t h0 h1

end Omega
end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430.MatrixLinearOmegaNs
