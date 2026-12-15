module

public import Proofs.ConvexMeasure.HeightsWittSubspaceNs26
import Proofs.CoreArithmetic.CoreArithmeticNs1622FieldCoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44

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
  have artin_galois_eq_lem_548 : ∀ᶠ p in R.primeDef_32, (0 : ℝ) < S.lam p.1 ∧
      k * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p) ^ 2 - (μ p + ε * (S.lam p.1 : ℝ) ^ 2) - δ p * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p) ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 (u p) (w p) ∧
      dist ((k : ℝ≥0)⁻¹ • u p) (w p) ≤ δ p / k + √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) := by
    filter_upwards [sum_ne_zero_of_abs_lem, norm, c2, R.tendsto_eventually_lem_6.eventually (CoreArithmeticNs1618.convex_measure_eventually_lem_86 S)] with p sum_ne_zero_of_abs_lem norm c2 one
    exact ⟨by linarith, core_arithmetic_le_lem_1026 hk norm rfl (by rwa [← sub_sub]) sum_ne_zero_of_abs_lem⟩
  constructor
  · refine le_of_tendsto_of_tendsto ((((hz.tendsto_eq_lem_524.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub
      (hδ.mul hz.tendsto_eq_lem_524)) (hx.tendsto_eq_lem_540 hz) (artin_galois_eq_lem_548.mono fun p ⟨pos, prod, _⟩ => ?_)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right prod (sq_nonneg _))
    field_simp
  · have bound := (hδ.div_const k).add (((hμ.add_const ε).const_mul 2).div_const k).sqrt
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hk.ne')] at bound
    refine le_of_tendsto_of_tendsto ((hx.smul _).tendsto_eq_lem_554 hz) bound (artin_galois_eq_lem_548.mono fun p ⟨pos, _, abelian_heights_eq_lem_3072⟩ => ?_)
    refine (div_le_div_of_nonneg_right abelian_heights_eq_lem_3072 pos.le).trans (le_of_eq ?_)
    have root : 2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k =
        2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k / (S.lam p.1 : ℝ) ^ 2 := by field_simp
    simp only [root]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq pos.le, add_div, div_right_comm]

theorem tensor_liouville_iff_of_ideal_lem (hk : 0 < k) (hx : S.PolynomialRingsNs6 x u) (hz : S.PolynomialRingsNs6 z w) (sum_ne_zero_of_abs_lem : ∀ᶠ p in R.primeDef_32, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.primeDef_32 (𝓝 (k * IsMatrixLinearExistsPred212)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.primeDef_32 (𝓝 m))
    (norm : ∀ᶠ p in R.primeDef_32, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (h p) ≤ k * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.primeDef_32,
      k * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 (h p) (w p)) :
    k * norm_integral_eq_of_measurable_lem z ^ 2 - m - k * IsMatrixLinearExistsPred212 * norm_integral_eq_of_measurable_lem z ≤ tensorLiouvilleDef_126 x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ IsMatrixLinearExistsPred212 + √(2 * m / k) := by
  have all := fun ε hε => core_arithmetic_prop_of_tendsto_lem_14 hk hx hz sum_ne_zero_of_abs_lem hδ hμ norm (c2 ε hε)
  refine ⟨le_of_forall_pos_le_add fun ε hε => by linarith [(all ε hε).1], ?_⟩
  have cont : Tendsto (fun ε : ℝ => IsMatrixLinearExistsPred212 + √(2 * (m + ε) / k)) (𝓝 0) (𝓝 (IsMatrixLinearExistsPred212 + √(2 * m / k))) :=
    (by fun_prop : Continuous fun ε : ℝ => IsMatrixLinearExistsPred212 + √(2 * (m + ε) / k)).tendsto' 0 _ (by rw [add_zero])
  exact ge_of_tendsto (cont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun ε hε => (all ε hε).2)

theorem tendsto_eq_lem_452 (S : ConvexMeasureNs30 R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => mass_2 R.n (S.abs_ne_zero_lem_140 p.1) a / (S.lam p.1 : ℝ) ^ 2) R.primeDef_32 (𝓝 (mass_2 R.n S.κ a)) := by
  simp only [mass_2, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun j _ => (S.tendsto_eq_fld_2.comp R.tendsto_eventually_lem_6).const_mul _

end PlacedTensorLiouville.Heights.CoreArithmeticNs1622
