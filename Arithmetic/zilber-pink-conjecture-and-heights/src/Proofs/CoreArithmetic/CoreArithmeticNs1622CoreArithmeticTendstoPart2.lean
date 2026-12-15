module
public import Proofs.ConvexMeasure.HeightsWittSubspaceNs26Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1622FieldCoreArithmeticLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44Part2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs1622
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {k : ℕ} {x z : S.X} {u h w : S.WittSubspaceNs26} {δ μ : ℕ × Nat.Primes → ℝ} {IsMatrixLinearExistsPred212 m : ℝ}

private theorem core_arithmetic_prop_of_tendsto_lem_14 (hk : 0 < k) (hx : S.PolynomialRingsNs6 x u) (hz : S.PolynomialRingsNs6 z w)
    (sum_ne_zero_of_abs_lem : ∀ᶠ p in R.primeDef_32, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.primeDef_32 (𝓝 (k * IsMatrixLinearExistsPred212)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.primeDef_32 (𝓝 m))
    (norm : ∀ᶠ p in R.primeDef_32, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (h p) ≤ k * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p)) {ε : ℝ}
    (c2 : ∀ᶠ p in R.primeDef_32, k * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 (h p) (w p)) :
    k * norm_integral_eq_of_measurable_lem z ^ 2 - (m + ε) - k * IsMatrixLinearExistsPred212 * norm_integral_eq_of_measurable_lem z ≤ tensorLiouvilleDef_126 x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ IsMatrixLinearExistsPred212 + √(2 * (m + ε) / k) := by
  have pos : ∀ᶠ p in R.primeDef_32, (0 : ℝ) < S.lam p.1 :=
    ((CoreArithmeticNs1618.tendsto_eventually_lem_44 S).comp R.tendsto_eventually_lem_6).eventually_gt_atTop 0
  have normSumDef_16 := hz.tendsto_eq_lem_524
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  constructor
  ·
    have low := ((((normSumDef_16.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub (normSumDef_16.mul hδ))
    have key : ∀ᶠ p in R.primeDef_32, (k : ℝ) * (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p) / S.lam p.1) ^ 2 - (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) -
        CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p) / S.lam p.1 * (δ p / S.lam p.1) ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 (u p) (w p) / (S.lam p.1 : ℝ) ^ 2 := by
      filter_upwards [pos, sum_ne_zero_of_abs_lem, c2] with p hp hn hc
      have IsSumZmodLePred8 := CoreArithmeticNs3666.convex_measure_le_lem_66 (w p) (h p) (u p)
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (w p), CoreArithmeticNs3666.convex_measure_eq_lem_500 (w p), dist_comm] at IsSumZmodLePred8
      have h_step_hyp_16040 := mul_le_mul_of_nonneg_left hn (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (w p))
      have e : (k : ℝ) * (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p) / S.lam p.1) ^ 2 - (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) -
          CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p) / S.lam p.1 * (δ p / S.lam p.1) =
          (k * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 - CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p) * δ p) / (S.lam p.1 : ℝ) ^ 2 := by
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have := le_of_tendsto_of_tendsto low (hx.tendsto_eq_lem_540 hz) key
    linarith
  ·
    have inv : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (k : ℝ)⁻¹ := by push_cast; rfl
    have high := (hδ.const_mul (k : ℝ)⁻¹).add (((hμ.add_const ε).const_mul 2).div_const (k : ℝ)).sqrt
    rw [← mul_assoc, inv_mul_cancel₀ hk'.ne', one_mul] at high
    refine le_of_tendsto_of_tendsto ((hx.smul _).tendsto_eq_lem_554 hz) high ?_
    filter_upwards [pos, sum_ne_zero_of_abs_lem, c2, norm] with p hp hn hc hh
    have d1 : dist ((k : ℝ≥0)⁻¹ • u p) ((k : ℝ≥0)⁻¹ • h p) ≤ (k : ℝ)⁻¹ * δ p := by
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, inv]
      exact mul_le_mul_of_nonneg_left hn (inv_nonneg.2 hk'.le)
    have sq : dist ((k : ℝ≥0)⁻¹ • h p) (w p) ^ 2 ≤ 2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k := by
      rw [CoreArithmeticNs3666.abs_le_lem_16, CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_eq_lem_1146, inv, le_div_iff₀ hk']
      have h0 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (h p)
      have hsq : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (h p) ^ 2 ≤ (k * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p)) ^ 2 := pow_le_pow_left₀ h0 hh 2
      have e : ((k : ℝ)⁻¹ * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (h p)) ^ 2 * k = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (h p) ^ 2 / k := by field_simp
      have e' : (k : ℝ)⁻¹ * CoreArithmeticNs3666.tensorLiouvilleDef_126 (h p) (w p) * k = CoreArithmeticNs3666.tensorLiouvilleDef_126 (h p) (w p) := by field_simp
      have : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (h p) ^ 2 / k ≤ k * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p) ^ 2 := by
        rw [div_le_iff₀ hk']
        nlinarith
      nlinarith
    have d2 := (le_abs_self _).trans (Real.abs_le_sqrt sq)
    have det_eq_lem_342 := (dist_triangle _ ((k : ℝ≥0)⁻¹ • h p) (w p)).trans (add_le_add d1 d2)
    have e : √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) / S.lam p.1 =
        √(2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k) := by
      rw [← Real.sqrt_sq hp.le, ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hp.le]
      congr 1
      field_simp
    rw [← e, mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right det_eq_lem_342 hp.le

theorem tensor_liouville_iff_of_ideal_lem (hk : 0 < k) (hx : S.PolynomialRingsNs6 x u) (hz : S.PolynomialRingsNs6 z w) (sum_ne_zero_of_abs_lem : ∀ᶠ p in R.primeDef_32, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.primeDef_32 (𝓝 (k * IsMatrixLinearExistsPred212)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.primeDef_32 (𝓝 m))
    (norm : ∀ᶠ p in R.primeDef_32, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (h p) ≤ k * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.primeDef_32,
      k * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 (h p) (w p)) :
    k * norm_integral_eq_of_measurable_lem z ^ 2 - m - k * IsMatrixLinearExistsPred212 * norm_integral_eq_of_measurable_lem z ≤ tensorLiouvilleDef_126 x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ IsMatrixLinearExistsPred212 + √(2 * m / k) := by
  refine ⟨le_of_forall_pos_le_add fun ε hε => ?_, ?_⟩
  · have := (core_arithmetic_prop_of_tendsto_lem_14 hk hx hz sum_ne_zero_of_abs_lem hδ hμ norm (c2 ε hε)).1
    linarith
  · have lim : Tendsto (fun ε : ℝ => IsMatrixLinearExistsPred212 + √(2 * (m + ε) / k)) (𝓝[>] 0) (𝓝 (IsMatrixLinearExistsPred212 + √(2 * m / k))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have c : Continuous fun ε : ℝ => IsMatrixLinearExistsPred212 + √(2 * (m + ε) / k) := by fun_prop
      simpa using c.tendsto 0
    exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε =>
      (core_arithmetic_prop_of_tendsto_lem_14 hk hx hz sum_ne_zero_of_abs_lem hδ hμ norm (c2 ε hε)).2)

theorem tendsto_eq_lem_452 (S : ConvexMeasureNs30 R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => mass_2 R.n (S.abs_ne_zero_lem_140 p.1) a / (S.lam p.1 : ℝ) ^ 2) R.primeDef_32 (𝓝 (mass_2 R.n S.κ a)) := by
  have lim := S.tendsto_eq_fld_2.comp R.tendsto_eventually_lem_6
  refine (tendsto_finsetSum _ fun j _ => lim.const_mul ((a j : ℝ) * ((j : ℕ) + 1))).congr fun p => ?_
  simp only [mass_2, Finset.sum_div, Function.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end PlacedTensorLiouville.Heights.CoreArithmeticNs1622
