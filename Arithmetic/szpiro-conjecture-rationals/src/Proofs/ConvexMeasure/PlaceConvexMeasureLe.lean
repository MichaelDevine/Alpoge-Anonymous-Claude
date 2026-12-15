module

public import Proofs.ConvexMeasure.HeightsIndexLogSumMem
import Proofs.CoreArithmetic.CoreArithmeticNs2964ConvexMeasureLe
import Proofs.CoreArithmetic.CoreArithmeticNs240TensorLiouville24
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.Place
variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)

theorem convex_measure_le_lem_3870 {y y' : FilteredRingGrading 𝔏} (hy : (Set.range y.step).Finite) (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.IsPolynomialRingsExistsPred102 (y.step a)) (v.T.coreArithmeticDef_804 (g * q) (v.IsPolynomialRingsExistsPred102 (y'.step (a - g))))).toReal ≤
      dist (v.val_fld_6074 (q • y)) (v.val_fld_6074 (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hq
  have key := CoreArithmeticNs2964.convex_measure_le_lem_3870 v (FilteredRingGrading.abs_eq_lem_826 hy q) (FilteredRingGrading.abs_eq_lem_826 hy' q) (a * q)
    (mul_nonneg hg q.coe_nonneg)
  rwa [FilteredRingGrading.convex_measure_eq_lem_7182 hq, FilteredRingGrading.convex_measure_eq_lem_7182 hq, ← sub_mul, mul_div_cancel_right₀ _ hq', mul_div_cancel_right₀ _ hq'] at key

end PlacedTensorLiouville.Place

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666 ConvexMeasureNs2062

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.MatrixLinearNs1734}

private theorem log_sum_le_of_prime_lem_46 {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) : ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have cs : (∑ ℓ : coreArithmeticDef_100 m, CoreArithmeticNs240.tensorLiouvilleDef_24 m ℓ.1 * d ℓ.1) ^ 2 ≤ (∑ ℓ : coreArithmeticDef_100 m, CoreArithmeticNs240.tensorLiouvilleDef_24 m ℓ.1 * m.factorization ℓ.1) *
      ∑ ℓ : coreArithmeticDef_100 m, CoreArithmeticNs240.tensorLiouvilleDef_24 m ℓ.1 / m.factorization ℓ.1 * d ℓ.1 ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (CoreArithmeticNs240.core_arithmetic_le_lem_1518 ℓ) (CoreArithmeticNs240.supp_lt_lem_16 ℓ)).le)
      (fun ℓ _ => mul_nonneg (div_pos (CoreArithmeticNs240.core_arithmetic_le_lem_1518 ℓ) (CoreArithmeticNs240.supp_lt_lem_16 ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
    field_simp [(CoreArithmeticNs240.supp_lt_lem_16 ℓ).ne']
  rw [CoreArithmeticNs240.log_lt_of_sum_lem hm, one_mul, Finset.sum_coe_sort (coreArithmeticDef_100 m) fun ℓ => CoreArithmeticNs240.tensorLiouvilleDef_24 m ℓ * d ℓ,
    Finset.sum_coe_sort (coreArithmeticDef_100 m) fun ℓ => CoreArithmeticNs240.tensorLiouvilleDef_24 m ℓ / m.factorization ℓ * d ℓ ^ 2] at cs
  rw [← div_le_iff₀' pos, Finset.sum_div, Finset.sum_div]
  refine Real.le_sqrt_of_sq_le ?_
  convert cs using 2
  · exact Finset.sum_congr rfl fun ℓ _ => by rw [CoreArithmeticNs240.tensorLiouvilleDef_24, div_mul_eq_mul_div]
  · rw [CoreArithmeticNs240.tensorLiouvilleDef_24]
    ring

private theorem log_sum_le_lem_128 (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.logSumDef_22 m φ (w.matrix_linear_eq_lem_3254.step a) (w'.matrix_linear_eq_lem_3254.step (a - φ)) ≤ ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ *
      dist ((S.A.pl ℓ).nu_2 ((m.factorization ℓ : ℝ≥0) • w)) ((S.A.pl ℓ).nu_2 ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have hq : (m.factorization ℓ : ℝ≥0) ≠ 0 := by exact_mod_cast (CoreArithmeticNs240.supp_lt_lem_16 ⟨ℓ, hℓ⟩).ne'
  rw [Place.nu_2, Place.nu_2, FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, S.A.prop_fld_2220, S.A.prop_fld_2220]
  exact (S.A.pl ℓ).convex_measure_le_lem_3870 (FilteredRingGrading.convex_measure_eq_lem_798 hw _) (FilteredRingGrading.convex_measure_eq_lem_798 hw' _) hq a hφ

private theorem CoreArithmeticNs42.convex_measure_le_lem_658 {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.matrixLinearDef_14.ν (.fin u) x = S.matrixLinearDef_14.ν (.fin u) x') (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' x'.1) (b : ℝ) :
    S.mvpolyPolySuppDef u g (fun i => (y i).matrix_linear_eq_lem_3254.step (b * S.lam i)) (fun i => (y' i).matrix_linear_eq_lem_3254.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  obtain ⟨IsMvpolyPolyCardExistsPred10, pt⟩ := (S.convex_measure_eq_lem_6150 hu).prop_fld_658 x y h
  obtain ⟨norm_sum_le_of_compact_lem_2, mvpoly_poly_eq_zero_lem_82⟩ := (S.convex_measure_eq_lem_6150 hu).prop_fld_658 x' y' h'
  have small := (S.convex_measure_eq_lem_6150 hu).tensor_liouville_eq_lem_822 _ _ IsMvpolyPolyCardExistsPred10 norm_sum_le_of_compact_lem_2
  rw [← pt, ← mvpoly_poly_eq_zero_lem_82, show (S.norm_iff_lem (.fin u)).ν x = (S.norm_iff_lem (.fin u)).ν x' from e, dist_self] at small
  have lim := hu.2.1.tendsto_log_le_lem_10.1.mul small.sqrt
  rw [zero_pow two_ne_zero, Real.sqrt_zero, mul_zero] at lim
  refine le_of_tendsto_of_tendsto (tendsto_eq_lem_428 hu hg _ _) lim ?_
  filter_upwards [hu.1, CoreArithmeticNs1618.convex_measure_eventually_lem_86 S, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i hm hl matrix_eq_zero_lem_168
  have hl' : (0 : ℝ) < S.lam i := one_pos.trans_le hl
  have le := (log_sum_le_lem_128 (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i) (mul_nonneg hg hl'.le)).trans
    (log_sum_le_of_prime_lem_46 hm _)
  refine (div_le_div_of_nonneg_right le (by positivity)).trans_eq ?_
  rw [logSumDef_10, ← div_div _ _ ((S.lam i : ℝ) ^ 2), Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hl'.le, div_mul_div_comm,
    mul_comm (R.J i)]
  rfl

private theorem CoreArithmeticNs42.tendsto_eq_of_abs_lem_6 (h : S.CoreArithmeticNs42 y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).integrable_integral_eq_of_tendsto_lem) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have lim := h.1.mean.tendsto_div_nhds_zero.const_add b
  rw [add_zero] at lim
  refine lim.congr' ((CoreArithmeticNs1618.convex_measure_eventually_lem_86 S).mono fun i hl => ?_)
  have hl' : (S.lam i : ℝ) ≠ 0 := (one_pos.trans_le hl).ne'
  field_simp
  ring

theorem convex_measure_le_lem_3198 {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.matrixLinearDef_14.ν (.fin u) x = S.matrixLinearDef_14.ν (.fin u) x') (h : S.IsSubmoduleIffPred T ≤ (S.IsCoreArithmeticEqPred10 x).step β)
    (h' : (S.IsCoreArithmeticEqPred10 x').step (β - g) ≤ S.IsSubmoduleIffPred T') : S.mvpolyPolySuppDef u g T T' ≤ 0 := by
  have bound : ∀ b < β - g, S.mvpolyPolySuppDef u g T T' ≤
      (CoreArithmeticNs226.fin u).depth R * g * (val ((S.IsCoreArithmeticEqPred10 x').step b) - val ((S.IsCoreArithmeticEqPred10 x').step (β - g))) := fun b hb => by
    have rep := S.prime_eq_lem_232 x
    have coeff_deg_le_of_mvpoly_poly_lem := S.prime_eq_lem_232 x'
    have mid := rep.convex_measure_le_lem_658 hu hg e coeff_deg_le_of_mvpoly_poly_lem (b + g)
    simp only [← sub_mul, add_sub_cancel_right] at mid
    set U : S.MatrixLinearNs1734 := fun i => (S.rep x i).matrix_linear_eq_lem_3254.step ((b + g) * S.lam i)
    set U' : S.MatrixLinearNs1734 := fun i => (S.rep x' i).matrix_linear_eq_lem_3254.step (b * S.lam i)
    have low : S.IsSubmoduleIffPred T ≤ S.IsSubmoduleIffPred U := h.trans (rep.convex_measure_le_of_tendsto_lem_34 (rep.tendsto_eq_of_abs_lem_6 (b + g)) (by linarith))
    have high : S.IsSubmoduleIffPred U' ≤ (S.IsCoreArithmeticEqPred10 x').step b := coeff_deg_le_of_mvpoly_poly_lem.convex_measure_le_lem_1098 (coeff_deg_le_of_mvpoly_poly_lem.tendsto_eq_of_abs_lem_6 b) le_rfl
    have first := witt_subspace_le_lem_564 hu hg T U
    rw [convex_measure_eq_zero_lem_766 low, mul_zero] at first
    have tail : rel (S.IsSubmoduleIffPred U') (S.IsSubmoduleIffPred T') ≤ val ((S.IsCoreArithmeticEqPred10 x').step b) - val ((S.IsCoreArithmeticEqPred10 x').step (β - g)) := by
      refine ((convex_measure_le_lem_2076 high _).trans (convex_measure_le_lem_3936 _ h')).trans_eq ?_
      rw [rel, inf_eq_right.2 ((S.IsCoreArithmeticEqPred10 x').anti hb.le)]
    have last := (witt_subspace_le_lem_564 hu hg U' T').trans
      (mul_le_mul_of_nonneg_left tail (mul_nonneg hu.2.1.tendsto_log_le_lem_10.2 hg))
    linarith [convex_measure_le_lem_3394 hu hg T U T', convex_measure_le_lem_3394 hu hg U U' T']
  have lim := ((FilteredRingGrading.tendsto_lt_lem_12 (S.IsCoreArithmeticEqPred10 x') (β - g)).sub_const (val ((S.IsCoreArithmeticEqPred10 x').step (β - g)))).const_mul
    ((CoreArithmeticNs226.fin u).depth R * g)
  rw [sub_self, mul_zero] at lim
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall bound)

end ConvexMeasureNs30
end PlacedTensorLiouville.Heights
