module

public import Proofs.CoreArithmetic.CoreArithmeticNs240MatrixLinearNs1402
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs240
open CoreArithmeticNs1618

variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {T : ℕ → MatrixLinearNs1402 S.A}

private theorem tendsto_eq_lem_554 (p q : CoreArithmeticNs228 S T) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (TensorLiouvilleNs162.mk p) (TensorLiouvilleNs162.mk q))) :=
  (TensorLiouvilleNs162.tendsto_eq_lem_554 p q).congr fun i => abs_eq_lem_392 S i _

private theorem core_arithmetic_eq_lem_9844 (x : S.X) : ∃ y : coreArithmeticDef_2474 S, S.CoreArithmeticNs42 y.val x.1 ∧ x.1 = TensorLiouvilleNs162.mk y := by
  obtain ⟨adm, b, e⟩ := S.prime_eq_lem_232 x
  exact ⟨⟨_, b⟩, ⟨adm, b, e⟩, e⟩

private theorem core_arithmetic_eq_lem_22314 (g : ProjectiveVarieties) (x : S.X) :
    ∃ y y' : coreArithmeticDef_2474 S, x.1 = TensorLiouvilleNs162.mk y ∧ (g • x).1 = TensorLiouvilleNs162.mk y' ∧ ∀ i, y'.val i = g i • y.val i := by
  obtain ⟨y, rep, e⟩ := core_arithmetic_eq_lem_9844 x
  obtain ⟨-, b, e'⟩ := (rep.matrix_linear_eq_lem_120 g).1
  exact ⟨y, ⟨_, b⟩, e, e', fun _ => rfl⟩

private theorem tendsto_eq_lem_132 {x z : S.convexMeasureDef_686} {y y'} (h : S.CoreArithmeticNs42 y x) (h' : S.CoreArithmeticNs42 y' z) :
    Tendsto (fun i => CoreArithmeticNs3666.tensorLiouvilleDef_126 (y i).matrix_linear_eq_lem_3254 (y' i).matrix_linear_eq_lem_3254 / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (CoreArithmeticNs3666.tensorLiouvilleDef_126 x z)) := by
  have lim := (h.tendsto_eq_lem_540 h').sub (h.1.mean.tendsto_div_nhds_zero.mul h'.1.mean.tendsto_div_nhds_zero)
  rw [zero_mul, sub_zero] at lim
  refine lim.congr fun i => ?_
  rw [FilteredRingGrading.convex_measure_eq_lem_3122 (convex_measure_eq_lem_1214 S.A), sub_div, div_mul_div_comm, ← sq]

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).CoreArithmeticNs134)
include H

private theorem core_arithmetic_eq_lem_22134 (g : ProjectiveVarieties) (x : S.X) : IsAbsEventuallyPred10 H (g • x).1 = g • IsAbsEventuallyPred10 H x.1 := by
  obtain ⟨y, y', e, e', hy⟩ := core_arithmetic_eq_lem_22314 g x
  rw [e, e', core_arithmetic_eq_lem_5394, core_arithmetic_eq_lem_5394, core_arithmetic_eq_lem_208]
  exact TensorLiouvilleNs162.abs_eventually_lem (H.mono fun i hi => (congrArg (T i).ν (hy i)).trans (hi.prop_fld_1510 _ _))

private theorem core_arithmetic_eq_lem_20570 (x : S.X) : dist (IsAbsEventuallyPred10 H x.1) (IsAbsEventuallyPred10 H 0) = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x.1 := by
  obtain ⟨y, rep, e⟩ := core_arithmetic_eq_lem_9844 x
  refine tendsto_nhds_unique ?_ rep.tendsto_eq_lem_524.2.1
  rw [e, core_arithmetic_eq_lem_5394, tendsto_eq_lem_46]
  exact (tendsto_eq_lem_554 _ _).congr' (H.mono fun i hi => congrArg (· / _) (hi.prop_fld_1890 _))

private theorem convex_measure_le_lem_2448 (x : S.convexMeasureDef_686) : CoreArithmeticNs176.IsConvexMeasureLePred68 (IsAbsLePred148 x : MatrixLinearNs2860 S T → ℝ) := fun p q t ht => by
  obtain ⟨y, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem p
  obtain ⟨q, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem q
  obtain ⟨m, hm⟩ := TensorLiouvilleNs162.convex_measure_le_lem_3732 p q ht
  rw [TensorLiouvilleNs162.tensor_liouville_eq_lem_432 p q m ht hm]
  refine le_of_tendsto_of_tendsto (((tendsto_eq_lem_364 H y p).const_mul _).add ((tendsto_eq_lem_364 H y q).const_mul _))
    (tendsto_eq_lem_364 H y m) (H.mono fun i hi => ?_)
  simp only [← mul_div_assoc, ← add_div, hm]
  exact div_le_div_of_nonneg_right (hi.abs_le_lem_368 _ _ _ t ht) (sq_nonneg _)

private theorem core_arithmetic_eq_zero_lem_830 (x : S.convexMeasureDef_686) : IsAbsLePred148 x (IsAbsEventuallyPred10 H 0) = 0 := by
  obtain ⟨y, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  rw [tendsto_eq_lem_46]
  refine tendsto_nhds_unique (tendsto_eq_lem_364 H y _) (tendsto_const_nhds.congr' (H.mono fun i hi => ?_))
  simp only [CoreArithmeticNs228.ArtinGaloisStruct12, hi.core_arithmetic_eq_zero_lem_512, zero_div]

private theorem tendsto_eq_lem_568 (t : ℝ≥0) (x : S.convexMeasureDef_686) (p : MatrixLinearNs2860 S T) : IsAbsLePred148 (t • x) p = t * IsAbsLePred148 x p := by
  obtain ⟨y, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem p
  rw [TensorLiouvilleNs162.core_arithmetic_eq_lem_208]
  refine tendsto_nhds_unique (tendsto_eq_lem_364 H _ p) (((tendsto_eq_lem_364 H y p).const_mul _).congr' (H.mono fun i hi => ?_))
  simp only [TensorLiouvilleNs162.tensorLiouvilleDef_44, hi.convex_measure_eq_lem_1024, mul_div_assoc]

private theorem core_arithmetic_eq_lem_24150 (g : ProjectiveVarieties) (x : S.X) (p : MatrixLinearNs2860 S T) : IsAbsLePred148 (g • x).1 (g • p) = IsAbsLePred148 x.1 p := by
  obtain ⟨y, y', e, e', hy⟩ := core_arithmetic_eq_lem_22314 g x
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem p
  rw [e, e', core_arithmetic_eq_lem_208]
  refine tendsto_nhds_unique (tendsto_eq_lem_364 H _ _) ((tendsto_eq_lem_364 H y p).congr' (H.mono fun i hi => ?_))
  simp only [CoreArithmeticNs228.matrix_linear_eq_lem_120, hy, hi.prop_fld_1394]

private theorem convex_measure_le_lem_464 (x z : S.convexMeasureDef_686) (p q : MatrixLinearNs2860 S T) :
    (IsAbsLePred148 x p - IsAbsLePred148 z p) - (IsAbsLePred148 x q - IsAbsLePred148 z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  obtain ⟨y', rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem z
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem p
  obtain ⟨q, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem q
  refine le_of_tendsto_of_tendsto (((tendsto_eq_lem_364 H y p).sub (tendsto_eq_lem_364 H y' p)).sub
    ((tendsto_eq_lem_364 H y q).sub (tendsto_eq_lem_364 H y' q))) ((TensorLiouvilleNs162.tendsto_eq_lem_554 y y').mul (tendsto_eq_lem_554 p q))
    (H.mono fun i hi => ?_)
  simp only [← sub_div, abs_eq_lem_392, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (hi.core_arithmetic_le_lem_1526 _ _ _ _) (sq_nonneg _)

private theorem core_arithmetic_le_lem_2504 (x z : S.X) : CoreArithmeticNs3666.tensorLiouvilleDef_126 x.1 z.1 ≤ IsAbsLePred148 x.1 (IsAbsEventuallyPred10 H z.1) := by
  obtain ⟨y, rep, e⟩ := core_arithmetic_eq_lem_9844 x
  obtain ⟨y', coeff_deg_le_of_mvpoly_poly_lem, e'⟩ := core_arithmetic_eq_lem_9844 z
  refine le_of_tendsto_of_tendsto (tendsto_eq_lem_132 rep coeff_deg_le_of_mvpoly_poly_lem) (b := R.U) (g := fun i =>
    (T i).b (y.val i) ((T i).ν (y'.val i)) / (S.lam i : ℝ) ^ 2) ?_ (H.mono fun i hi => ?_)
  · rw [e, e', core_arithmetic_eq_lem_5394]
    exact tendsto_eq_lem_364 H y (coreArithmeticDef_2630 H y')
  · exact div_le_div_of_nonneg_right (hi.core_arithmetic_le_lem_6208 _ _) (sq_nonneg _)

private theorem core_arithmetic_le_lem_2450 (x : S.convexMeasureDef_686) (p : MatrixLinearNs2860 S T) :
    dist p (IsAbsEventuallyPred10 H x) ^ 2 ≤ dist p (IsAbsEventuallyPred10 H 0) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x ^ 2 - 2 * IsAbsLePred148 x p := by
  obtain ⟨y, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem p
  rw [core_arithmetic_eq_lem_5394, tendsto_eq_lem_46]
  refine le_of_tendsto_of_tendsto ((tendsto_eq_lem_554 p _).pow 2) ((((tendsto_eq_lem_554 p CoreArithmeticNs228.ArtinGaloisStruct12).pow 2).add
    ((TensorLiouvilleNs162.tendsto_eq_lem_524 y).pow 2)).sub ((tendsto_eq_lem_364 H y p).const_mul 2)) (H.mono fun i hi => ?_)
  simp only [abs_eq_lem_392, div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (hi.prop_fld_1284 _ _) (sq_nonneg _)

theorem core_arithmetic_prop_lem_760 : (coreArithmeticDef_2848 H).CoreArithmeticNs134 where
  prop_fld_1510 := core_arithmetic_eq_lem_22134 H
  prop_fld_1490 x y := ((core_arithmetic_eventually_lem_18 H).choose_spec.1.dist_le_mul x.1 y.1).trans_eq (one_mul _)
  prop_fld_1890 := core_arithmetic_eq_lem_20570 H
  abs_le_lem_368 x := convex_measure_le_lem_2448 H x.1
  core_arithmetic_eq_zero_lem_512 x := core_arithmetic_eq_zero_lem_830 H x.1
  convex_measure_eq_lem_1024 t x := tendsto_eq_lem_568 H t x.1
  prop_fld_1394 := core_arithmetic_eq_lem_24150 H
  core_arithmetic_le_lem_1526 x y := convex_measure_le_lem_464 H x.1 y.1
  core_arithmetic_le_lem_6208 := core_arithmetic_le_lem_2504 H
  prop_fld_1284 x := core_arithmetic_le_lem_2450 H x.1

end PlacedTensorLiouville.Heights.CoreArithmeticNs240
