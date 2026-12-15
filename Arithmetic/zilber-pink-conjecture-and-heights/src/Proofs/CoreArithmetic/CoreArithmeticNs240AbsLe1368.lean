module
public import Proofs.CoreArithmetic.CoreArithmeticNs240MatrixLinearNs1402Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44Part2
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs240
open CoreArithmeticNs1618

variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {T : ℕ → MatrixLinearNs1402 S.A}

private theorem abs_le_lem_1368 {a b c : ℝ} (i : ℕ) (h : a ≤ b * c) :
    a / (S.lam i : ℝ) ^ 2 ≤ |1 / (S.lam i : ℝ)| * b * (|1 / (S.lam i : ℝ)| * c) := by
  calc a / (S.lam i : ℝ) ^ 2 ≤ b * c / (S.lam i : ℝ) ^ 2 := div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = _ := by rw [abs_eq_lem_392, abs_eq_lem_392]; ring

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_490 {x : S.convexMeasureDef_686} {y : ℕ → S.A.M.F} (h : S.CoreArithmeticNs42 y x) :
    ∃ c : coreArithmeticDef_2474 S, (∀ i, c.val i = (y i).matrix_linear_eq_lem_3254) ∧ TensorLiouvilleNs162.mk c = x := by
  have e := h.tendsto_eq_lem_524.2.2
  obtain ⟨-, ⟨C, hC⟩, rfl⟩ := h
  refine ⟨⟨fun i => (y i).matrix_linear_eq_lem_3254, C, hC.mono fun i hi => le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hi⟩,
    fun _ => rfl, TensorLiouvilleNs162.tendsto_abs_iff_lem.2 (e.congr fun i => ?_)⟩
  · have d := FilteredRingGrading.abs_le_lem_1176 (convex_measure_eq_lem_1214 S.A) (y i) 0
    rwa [FilteredRingGrading.convex_measure_eq_zero_lem_720] at d
  · rw [abs_eq_lem_392, dist_comm]

private theorem tendsto_eq_lem_132 {x z : S.convexMeasureDef_686} {y y'} (h : S.CoreArithmeticNs42 y x) (h' : S.CoreArithmeticNs42 y' z) :
    Tendsto (fun i => CoreArithmeticNs3666.tensorLiouvilleDef_126 (y i).matrix_linear_eq_lem_3254 (y' i).matrix_linear_eq_lem_3254 / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (CoreArithmeticNs3666.tensorLiouvilleDef_126 x z)) := by
  obtain ⟨c, hc, rfl⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_490 h
  obtain ⟨c', hc', rfl⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_490 h'
  refine (TensorLiouvilleNs162.tendsto_eq_lem_540 c c').congr fun i => ?_
  rw [hc, hc']; ring

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).CoreArithmeticNs134)
include H

private theorem core_arithmetic_eq_lem_22134 (g : ProjectiveVarieties) (x : S.X) : IsAbsEventuallyPred10 H (g • x).1 = g • IsAbsEventuallyPred10 H x.1 := by
  obtain ⟨-, b, e⟩ := S.prime_eq_lem_232 x
  obtain ⟨-, b', e'⟩ := ((S.prime_eq_lem_232 x).matrix_linear_eq_lem_120 g).1
  change IsAbsEventuallyPred10 H (S.convexMeasureDef_390 g x.1) = _
  rw [e', e, core_arithmetic_eq_lem_5394, core_arithmetic_eq_lem_5394, core_arithmetic_eq_lem_208]
  exact TensorLiouvilleNs162.abs_eventually_lem (H.mono fun i hi => hi.prop_fld_1510 (g i) _)

private theorem core_arithmetic_eq_lem_20570 (x : S.X) : dist (IsAbsEventuallyPred10 H x.1) (IsAbsEventuallyPred10 H 0) = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x.1 := by
  have h := S.prime_eq_lem_232 x
  have lim := h.tendsto_eq_lem_524.2.1
  obtain ⟨-, b, e⟩ := h
  rw [e] at lim ⊢
  rw [core_arithmetic_eq_lem_5394, tendsto_eq_lem_46]
  refine tendsto_nhds_unique (TensorLiouvilleNs162.tendsto_eq_lem_554 _ _) (lim.congr' (H.mono fun i hi => ?_))
  simp only [coreArithmeticDef_2630, CoreArithmeticNs228.ArtinGaloisStruct12]
  rw [abs_eq_lem_392, hi.prop_fld_1890]

private theorem convex_measure_le_lem_2448 (x : S.convexMeasureDef_686) : CoreArithmeticNs176.IsConvexMeasureLePred68 (IsAbsLePred148 x : MatrixLinearNs2860 S T → ℝ) := by
  intro p q t ht
  obtain ⟨y, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem p
  obtain ⟨q, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem q
  obtain ⟨z, hz⟩ := TensorLiouvilleNs162.convex_measure_le_lem_3732 p q ht
  rw [TensorLiouvilleNs162.tensor_liouville_eq_lem_432 p q z ht hz]
  refine le_of_tendsto_of_tendsto (((tendsto_eq_lem_364 H y p).const_mul _).add ((tendsto_eq_lem_364 H y q).const_mul _))
    (tendsto_eq_lem_364 H y z) (H.mono fun i hi => ?_)
  dsimp only
  rw [hz, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (hi.abs_le_lem_368 _ _ _ t ht) (sq_nonneg _)

private theorem core_arithmetic_eq_zero_lem_830 (x : S.convexMeasureDef_686) : IsAbsLePred148 x (IsAbsEventuallyPred10 H 0) = 0 := by
  obtain ⟨y, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  rw [tendsto_eq_lem_46]
  exact tendsto_nhds_unique (tendsto_eq_lem_364 H y CoreArithmeticNs228.ArtinGaloisStruct12)
    (tendsto_const_nhds.congr' (H.mono fun i hi => by simp [CoreArithmeticNs228.ArtinGaloisStruct12, hi.core_arithmetic_eq_zero_lem_512]))

private theorem tendsto_eq_lem_568 (t : ℝ≥0) (x : S.convexMeasureDef_686) (p : MatrixLinearNs2860 S T) : IsAbsLePred148 (t • x) p = t * IsAbsLePred148 x p := by
  obtain ⟨y, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  obtain ⟨q, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem p
  rw [TensorLiouvilleNs162.core_arithmetic_eq_lem_208]
  refine tendsto_nhds_unique (tendsto_eq_lem_364 H _ q)
    (((tendsto_eq_lem_364 H y q).const_mul (t : ℝ)).congr' (H.mono fun i hi => ?_))
  simp only [TensorLiouvilleNs162.tensorLiouvilleDef_44, hi.convex_measure_eq_lem_1024, mul_div_assoc]

private theorem core_arithmetic_eq_lem_24150 (g : ProjectiveVarieties) (x : S.X) (p : MatrixLinearNs2860 S T) : IsAbsLePred148 (g • x).1 (g • p) = IsAbsLePred148 x.1 p := by
  obtain ⟨-, b, e⟩ := S.prime_eq_lem_232 x
  obtain ⟨-, b', e'⟩ := ((S.prime_eq_lem_232 x).matrix_linear_eq_lem_120 g).1
  obtain ⟨q, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem p
  change IsAbsLePred148 (S.convexMeasureDef_390 g x.1) _ = _
  rw [e', e, core_arithmetic_eq_lem_208]
  exact tendsto_nhds_unique (tendsto_eq_lem_364 H _ _)
    ((tendsto_eq_lem_364 H _ q).congr' (H.mono fun i hi => congrArg (· / _) (hi.prop_fld_1394 (g i) _ _).symm))

private theorem convex_measure_le_lem_464 (x z : S.convexMeasureDef_686) (p q : MatrixLinearNs2860 S T) :
    (IsAbsLePred148 x p - IsAbsLePred148 z p) - (IsAbsLePred148 x q - IsAbsLePred148 z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  obtain ⟨y', rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem z
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem p
  obtain ⟨q, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem q
  refine le_of_tendsto_of_tendsto
    (((tendsto_eq_lem_364 H y p).sub (tendsto_eq_lem_364 H y' p)).sub ((tendsto_eq_lem_364 H y q).sub (tendsto_eq_lem_364 H y' q)))
    ((TensorLiouvilleNs162.tendsto_eq_lem_554 y y').mul (TensorLiouvilleNs162.tendsto_eq_lem_554 p q)) (H.mono fun i hi => ?_)
  dsimp only
  rw [← sub_div, ← sub_div, ← sub_div]
  exact abs_le_lem_1368 i (hi.core_arithmetic_le_lem_1526 _ _ _ _)

private theorem core_arithmetic_le_lem_2504 (x z : S.X) : CoreArithmeticNs3666.tensorLiouvilleDef_126 x.1 z.1 ≤ IsAbsLePred148 x.1 (IsAbsEventuallyPred10 H z.1) := by
  have hx := S.prime_eq_lem_232 x
  have hz := S.prime_eq_lem_232 z
  have lim := tendsto_eq_lem_132 hx hz
  obtain ⟨-, b, e⟩ := hx
  obtain ⟨-, b', e'⟩ := hz
  rw [e, e'] at lim ⊢
  rw [core_arithmetic_eq_lem_5394]
  exact le_of_tendsto_of_tendsto lim (tendsto_eq_lem_364 H _ _)
    (H.mono fun i hi => div_le_div_of_nonneg_right (hi.core_arithmetic_le_lem_6208 _ _) (sq_nonneg _))

private theorem core_arithmetic_le_lem_2450 (x : S.convexMeasureDef_686) (p : MatrixLinearNs2860 S T) :
    dist p (IsAbsEventuallyPred10 H x) ^ 2 ≤ dist p (IsAbsEventuallyPred10 H 0) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x ^ 2 - 2 * IsAbsLePred148 x p := by
  obtain ⟨y, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x
  obtain ⟨q, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem p
  rw [core_arithmetic_eq_lem_5394, tendsto_eq_lem_46]
  refine le_of_tendsto_of_tendsto ((TensorLiouvilleNs162.tendsto_eq_lem_554 q (coreArithmeticDef_2630 H y)).pow 2)
    ((((TensorLiouvilleNs162.tendsto_eq_lem_554 q CoreArithmeticNs228.ArtinGaloisStruct12).pow 2).add ((TensorLiouvilleNs162.tendsto_eq_lem_524 y).pow 2)).sub
      ((tendsto_eq_lem_364 H y q).const_mul 2)) (H.mono fun i hi => ?_)
  have h := div_le_div_of_nonneg_right (hi.prop_fld_1284 (y.val i) (q.val i)) (sq_nonneg (S.lam i : ℝ))
  have e : ∀ a : ℝ, (|1 / (S.lam i : ℝ)| * a) ^ 2 = a ^ 2 / (S.lam i : ℝ) ^ 2 := fun a => by
    rw [abs_eq_lem_392]; ring
  simp only [coreArithmeticDef_2630, CoreArithmeticNs228.ArtinGaloisStruct12, e]
  rwa [sub_div, add_div, mul_div_assoc] at h

theorem core_arithmetic_prop_lem_760 : (coreArithmeticDef_2848 H).CoreArithmeticNs134 where
  prop_fld_1510 g x := core_arithmetic_eq_lem_22134 H g x
  prop_fld_1490 x z := by
    have h := (core_arithmetic_eventually_lem_18 H).choose_spec.1.dist_le_mul x.1 z.1
    rwa [NNReal.coe_one, one_mul] at h
  prop_fld_1890 x := core_arithmetic_eq_lem_20570 H x
  abs_le_lem_368 x := convex_measure_le_lem_2448 H x.1
  core_arithmetic_eq_zero_lem_512 x := core_arithmetic_eq_zero_lem_830 H x.1
  convex_measure_eq_lem_1024 t x p := tendsto_eq_lem_568 H t x.1 p
  prop_fld_1394 g x p := core_arithmetic_eq_lem_24150 H g x p
  core_arithmetic_le_lem_1526 x z p q := convex_measure_le_lem_464 H x.1 z.1 p q
  core_arithmetic_le_lem_6208 x z := core_arithmetic_le_lem_2504 H x z
  prop_fld_1284 x p := core_arithmetic_le_lem_2450 H x.1 p

end PlacedTensorLiouville.Heights.CoreArithmeticNs240
