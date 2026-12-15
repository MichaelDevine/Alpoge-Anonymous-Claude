import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs2854WeightsSumLe1164
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs1622FieldCoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176
open Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.CoreArithmeticNs2532 NumberField WittSubspaceNs70

namespace CombinatoricsGraphNs724
section Pair
variable {A : ConvexMeasureReductionNs} {P : A.CoreArithmeticInjNs2} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : WittSubspaceNs46 P.1} {u y z : Fin (K + 2) → (A.tensor_liouville_le_lem_2 P).M.F}
  {x z' : (A.tensor_liouville_le_lem_2 P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (tendstoCardNcardDef v • y v) ≤ 2)
  (hx : dist x (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) u (coeffDef_52 t)) ≤ 1)
include hd hu hx

theorem sum_le_of_inj_lem_24 {b : ℝ} (inj : Function.Injective fun v => (N v : ZMod P.1))
    (exact : dist (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) (fun v => tendstoCardNcardDef v • z v) (coeffDef_52 t))
      ((∑ v : Fin (K + 2), tendstoCardNcardDef v) • z') ≤ b) :
    dist x ((∑ v : Fin (K + 2), tendstoCardNcardDef v) • z') ≤ (2 + K / 2) * e + (1 + 2 * (K + 2) + b) := by
  have IsSumZmodLePred8 := (sum_le_of_inj_lem_14 (A.tensor_liouville_le_lem_2 P).mass P.1 (N := fun v => zmodZmodDef_250 (N v : ZMod P.1)) (CoreArithmeticNs1622.inj_zmod_eq_lem.comp inj) u
    (fun v => tendstoCardNcardDef v • z v) (coeffDef_52 t)).1
  have sum : ∑ v, dist (u v) (tendstoCardNcardDef v • z v) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (tendstoCardNcardDef v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have det_eq_lem_342 := dist_triangle (u v) (tendstoCardNcardDef v • y v) (tendstoCardNcardDef v • z v)
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem] at det_eq_lem_342
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (tendstoCardNcardDef v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, core_arithmetic_eq_of_sum_lem_70]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (IsSumZmodLePred8.trans sum)) exact).trans_eq (by ring))

theorem core_arithmetic_le_of_sum_zmod_lem_2 (det_eq_lem_278 : CoreArithmeticStruct148) {r ρ μ : ℝ} (abelianHeightsDef_526 : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, norm_integral_eq_of_measurable_lem (y v) = ρ)
    (hz : ∀ v, norm_integral_eq_of_measurable_lem (z v) = r) (hr : norm_integral_eq_of_measurable_lem z' = r) (mean : z'.integrable_integral_eq_of_tendsto_lem = 0)
    (polynomial_rings_mem_of_has_deriv_deriv_lem : ∑ v, r * (r - dist (u v) (z v)) - μ ≤ tensorLiouvilleDef_126 (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) u (coeffDef_52 t)) z') :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - μ ≤ norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 * r := by
  have hm : PlacedTensorLiouville.mass_2 ((A.tensor_liouville_le_lem_2 P).M.Sub Unit) = 1 := (A.tensor_liouville_le_lem_2 P).mass
  have IsConvexMeasureExistsPred58 := sum_le_lem_434 det_eq_lem_278 abelianHeightsDef_526 he hz hy hd hu
  have sum_ne_zero_of_abs_lem := convex_measure_le_lem_66 z' (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) u (coeffDef_52 t)) x
  have cs := (abs_le.1 (abs_le_lem_606 x.matrix_linear_eq_lem_3254 z'.matrix_linear_eq_lem_3254)).2
  have c₂ := mul_le_mul_of_nonneg_left ((FilteredRingGrading.matrix_linear_le_lem_668 hm _).trans_eq hr) (convex_measure_eq_zero_lem_728 x.matrix_linear_eq_lem_3254)
  rw [FilteredRingGrading.convex_measure_eq_lem_3122 hm, mean, mul_zero, sub_zero, convex_measure_eq_lem_500] at cs
  rw [hr, dist_comm, convex_measure_eq_lem_500] at sum_ne_zero_of_abs_lem
  linarith [mul_le_mul_of_nonneg_left hx abelianHeightsDef_526.le]
end Pair

variable {A : ConvexMeasureReductionNs}
theorem core_arithmetic_eq_zero_lem_838 (P : A.CoreArithmeticInjNs2) (y : A.M.F) : A.primeDef_126 P y.matrix_linear_eq_lem_3254 = (A.primeDef_126 P y).matrix_linear_eq_lem_3254 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, ConvexMeasureReductionNs.convex_measure_eq_lem_1674, ConvexMeasureReductionNs.convex_measure_eq_lem_7690]

theorem core_arithmetic_le_lem_1428 (P : A.CoreArithmeticInjNs2) {y y' : A.M.F} {z z' : (A.tensor_liouville_le_lem_2 P).M.F} {e : ℝ} (h : dist (A.primeDef_126 P y) z ≤ e)
    (h' : dist (A.primeDef_126 P y') z' ≤ e) (mean : z.integrable_integral_eq_of_tendsto_lem = 0) : tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 ≤ tensorLiouvilleDef_126 z' z + (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + norm_integral_eq_of_measurable_lem z') * e := by
  have hm : PlacedTensorLiouville.mass_2 ((A.tensor_liouville_le_lem_2 P).M.Sub Unit) = 1 := (A.tensor_liouville_le_lem_2 P).mass
  have red := ConvexMeasureReductionNs.convex_measure_le_lem_922 P y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254
  have a := convex_measure_le_lem_66 (A.primeDef_126 P y.matrix_linear_eq_lem_3254) (A.primeDef_126 P y'.matrix_linear_eq_lem_3254) z'.matrix_linear_eq_lem_3254
  have b := convex_measure_le_lem_66 z'.matrix_linear_eq_lem_3254 (A.primeDef_126 P y.matrix_linear_eq_lem_3254) z.matrix_linear_eq_lem_3254
  rw [ConvexMeasureReductionNs.convex_measure_eq_lem_3584, convex_measure_eq_lem_500 _ z'.matrix_linear_eq_lem_3254] at a
  rw [FilteredRingGrading.convex_measure_eq_lem_3122 hm z' z, mean, mul_zero, sub_zero] at b
  have a' := mul_le_mul_of_nonneg_left ((FilteredRingGrading.abs_le_lem_1176 hm _ _).trans h') (convex_measure_eq_zero_lem_728 y.matrix_linear_eq_lem_3254)
  have b' := mul_le_mul (FilteredRingGrading.matrix_linear_le_lem_668 hm z') ((FilteredRingGrading.abs_le_lem_1176 hm _ _).trans h) dist_nonneg (convex_measure_eq_zero_lem_728 z')
  rw [← core_arithmetic_eq_zero_lem_838] at a' b'
  linarith

theorem core_arithmetic_exists_lem_444 {y : A.M.F} {ρ : ℕ} (fin : A.ConvexMeasureReductionNs2 y) (convexMeasureDef_462 : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (hρ : 4 ≤ ρ) {K : ℕ} (v : Fin (K + 2)) :
    ∃ y', A.ConvexMeasureNs4 ρ (tendstoCardNcardDef v * A.D y) y' ∧ dist y' (tendstoCardNcardDef v • y) ≤ 2 := by
  unfold tendstoCardNcardDef
  split_ifs
  · exact ⟨y, ⟨fin, convexMeasureDef_462, by simp⟩, by simp⟩
  · obtain ⟨y', f, l, d, sum_ne_zero_of_abs_lem⟩ := A.convex_measure_exists_lem_386 fin convexMeasureDef_462.computable_exists_lem_38 2⁻¹
    refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := ρ) (by omega)))),
      d⟩, sum_ne_zero_of_abs_lem⟩
    have : (4 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith

theorem core_arithmetic_le_lem_344 {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2 * a ≤ q ^ m ∧ q ^ m ≤ 2 * (q * b) := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2 * b by linarith) hq
  refine ⟨m + 1, m.succ_pos, by linarith, ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hq.le)]

theorem zmod_eq_of_inj_lem_24 {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k => ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem core_arithmetic_ne_lem_108 {s : A.CoreArithmeticNs16} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) : s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.CoreArithmeticNs16) * (Q : A.CoreArithmeticNs16) : A.CoreArithmeticNs16) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end CombinatoricsGraphNs724

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
