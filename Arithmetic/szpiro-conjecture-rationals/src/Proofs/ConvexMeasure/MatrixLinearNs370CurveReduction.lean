module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart30
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart4
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure462

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev CurveReduction (M : ConvexMeasureNs826.{0} K) := ConvexMeasureNs1422 (ConvexMeasureNs412.convexMeasureDef_12 K p) M
def submoduleDef (N : Finset (OnePoint K)) (z : OnePoint K → CoreArithmeticNs2402 M) : CurveReduction p M :=
  haveI : Nonempty (CurveReduction p M) := ⟨0⟩
  limUnder atTop fun f => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • (IsInjInjEqZeroPred (ConvexMeasureNs412.convexMeasureDef_12 K p) N z f).matrixLinearDef_38.convexMeasureDef_74 (ConvexMeasureNs412.convexMeasureDef_12 K p) f
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → CoreArithmeticNs2402 M)
omit [Infinite K] in
private theorem tendsto_eq_lem_188 (v : OnePoint K) : Tendsto (ConvexMeasureNs894.convexMeasureDef_462 (ConvexMeasureNs412.convexMeasureDef_12 K p) · (z v)) atTop (𝓝 (z v)) :=
  ConvexMeasureNs894.tendsto_eq_lem_188 _ (Fact.out : p.Prime).one_lt _
theorem tendsto_eq_lem_172 : Tendsto (fun f => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ •
    (IsInjInjEqZeroPred (ConvexMeasureNs412.convexMeasureDef_12 K p) N z f).matrixLinearDef_38.convexMeasureDef_74 (ConvexMeasureNs412.convexMeasureDef_12 K p) f) atTop (𝓝 (submoduleDef p N z)) :=
  haveI := FilteredRingGrading.matrix_exists_of_lin_indep_lem (L := ConvexMeasureNs1758 (ConvexMeasureNs412.convexMeasureDef_12 K p) M)
  haveI : Nonempty (CurveReduction p M) := ⟨0⟩
  (ConvexMeasureNs2026.ConvexMeasureNs894.convex_measure_prop_of_tendsto_lem_2 (ConvexMeasureNs894.convex_measure_eq_lem_3632 _ N z) fun v _ => tendsto_eq_lem_188 p z v).tendsto_limUnder
theorem convex_measure_eq_lem_6696 (s : OnePoint K) : (submoduleDef p N z).convex_measure_eq_lem_120 s = convexMeasureDef_844 p N z s := by
  have IsSumZmodLePred8 := FilteredRingGrading.convex_measure_eq_lem_5148 (ConvexMeasureNs1758.ev (Λ := ConvexMeasureNs412.convexMeasureDef_12 K p) (M := M) s) (ConvexMeasureNs1758.core_arithmetic_eq_lem_11058 s) (ConvexMeasureNs1758.convex_measure_eq_lem_468 s)
  exact tendsto_nhds_unique (((IsSumZmodLePred8.continuous.tendsto _).comp (tendsto_eq_lem_172 p N z)).congr fun f =>
    ConvexMeasureNs894.convex_measure_eq_lem_6056 _ N z f s) (tendsto_mem_lem_6 p N z s)
theorem convex_measure_eq_lem_3984 : ConvexMeasureNs1422.ConvexMeasureNs996 N z (submoduleDef p N z) :=
  ConvexMeasureNs2026.ConvexMeasureNs894.convex_measure_prop_of_tendsto_lem_10 (ConvexMeasureNs894.convex_measure_eq_lem_3632 _ N z) (fun v _ => tendsto_eq_lem_188 p z v) (tendsto_eq_lem_172 p N z)
theorem convex_measure_ne_lem_92 (s : OnePoint K) : norm_integral_eq_of_measurable_lem (submoduleDef p N z) = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) := by rw [← convex_measure_eq_lem_6696, ConvexMeasureNs1422.convex_measure_eq_lem_4080]
theorem convex_measure_eq_lem_7712 [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) :
    submoduleDef p {a, b} z = ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (z a ⊞₂ z b) :=
  ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => by rw [convex_measure_eq_lem_6696, inj_eq_lem_210 p z s h, ConvexMeasureNs1422.convex_measure_eq_lem_5472]
theorem convex_measure_le_lem_668 {a b : OnePoint K} (h : a ≠ b) (x y : CoreArithmeticNs2402 M) {ξ : CurveReduction p M} (hξ : ξ.ConvexMeasureNs310) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 a x ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 b y ξ - ξ.matrix_linear_le_lem_12 ≤ tensorLiouvilleDef_126 ξ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (x ⊞₂ y)) := by
  classical
  have := (convex_measure_eq_lem_3984 p {a, b} fun v => if v = a then x else y).le ξ hξ
  rw [convex_measure_eq_lem_7712 p _ h, ConvexMeasureNs1422.PolynomialRingsLemmasNs, Finset.sum_pair h] at this
  simpa only [ite_true, h.symm, ite_false] using this
theorem convex_measure_prop_lem_426 {M' : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    submoduleDef p N (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z v)) = (submoduleDef p N z).hom φ hφ :=
  ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => by rw [convex_measure_eq_lem_6696, convex_measure_prop_lem_1358, ConvexMeasureNs1422.matrix_eq_lem_2718, convex_measure_eq_lem_6696]
theorem sum_mem_lem_514 {n n' : CoreArithmeticNs2402 M} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v)) (a : OnePoint K → ℝ≥0) :
    submoduleDef p N (fun v => z v ⊞₂ a v • n) = submoduleDef p N z ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ ((∑ v ∈ N, a v) • n) := by
  set m := (∑ v ∈ N, a v) • n
  have const : ∀ s s', tensorLiouvilleDef_126 (convexMeasureDef_844 p N z s) m = tensorLiouvilleDef_126 (convexMeasureDef_844 p N z s') m := fun s s' => by
    have sum := convex_measure_le_lem_3820 p N (fun v => z v ⊞₂ a v • n) s s'
    rw [sum_mem_lem_820 p N z s hn hk, sum_mem_lem_820 p N z s' hn hk] at sum
    have := convex_measure_le_lem_3988 (convexMeasureDef_844 p N z s) m
    rw [sum, convex_measure_le_lem_3988, convex_measure_le_lem_3820 p N z s s'] at this
    linarith
  refine ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => ?_
  have generic := (submoduleDef p N z).tendsto_eq_lem_522 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ m)
  simp only [convex_measure_eq_lem_6696, ConvexMeasureNs1422.convex_measure_eq_lem_5472, const _ s] at generic
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_4980, convex_measure_eq_lem_6696, convex_measure_eq_lem_6696, ConvexMeasureNs1422.convex_measure_eq_lem_5472, sum_mem_lem_820 p N z s hn hk]
  rw [convex_measure_eq_lem_6696, ConvexMeasureNs1422.convex_measure_eq_lem_5472]
  exact (tendsto_nhds_unique tendsto_const_nhds generic).le

theorem convex_measure_le_of_card_lem (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (ξ : ℝ≥0) (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (η : CurveReduction p M) : tensorLiouvilleDef_126 (submoduleDef p N z) η / ξ ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (ξ⁻¹ • convexMeasureDef_844 p N z s) η :=
  ConvexMeasureNs894.convex_measure_le_of_tendsto_card_lem _ N z (tendsto_eq_lem_172 p N z) h2 hs (tendsto_mem_lem_6 p N z s) hξ h0 η
private theorem card_le_lem_868 (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (η : CurveReduction p M) :
    tensorLiouvilleDef_126 (submoduleDef p N z) η / ((N.card - 2 : ℕ) : ℝ≥0) ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (((N.card - 2 : ℕ) : ℝ≥0)⁻¹ • convexMeasureDef_844 p N z s) η :=
  convex_measure_le_of_card_lem p N z (by omega) hs _ (by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two])
    (Nat.cast_ne_zero.2 (by omega)) η
theorem convex_measure_le_lem_2034 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') :
    dist ((submoduleDef p N z).core_arithmetic_le_of_poly_lem_2 d) (submoduleDef p N fun v => d.convexMeasureDef_370 (z v)) ^ 2 ≤
      norm_integral_eq_of_measurable_lem (submoduleDef p N fun v => d.convexMeasureDef_370 (z v)) ^ 2 - norm_integral_eq_of_measurable_lem (submoduleDef p N z) ^ 2 := by
  have H := convex_measure_eq_lem_3984 p N z
  obtain ⟨fin, deg⟩ := ConvexMeasureNs1422.convex_measure_le_lem_2018 N z d H.fin
  have coreArithmeticDef_2430 := (convex_measure_eq_lem_3984 p N fun v => d.convexMeasureDef_370 (z v)).coreArithmeticDef_2430 fin
  rw [(ConvexMeasureNs1422.convex_measure_le_lem_1676 _ (submoduleDef p N z) d).2] at coreArithmeticDef_2430
  linarith [H.eq]
private theorem card_le_lem_998 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (h3 : 3 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) : norm_integral_eq_of_measurable_lem (submoduleDef p N z) ^ 2 - (N.card - 2) * (norm_integral_eq_of_measurable_lem (submoduleDef p N z) *
      (norm_integral_eq_of_measurable_lem (submoduleDef p N fun v => d.convexMeasureDef_370 (z v)) - norm_integral_eq_of_measurable_lem (submoduleDef p N z))) ≤
        tensorLiouvilleDef_126 (d.convexMeasureDef_370 (convexMeasureDef_844 p N z s)) (((submoduleDef p N z).core_arithmetic_le_of_poly_lem_2 d).convex_measure_eq_lem_120 s) := by
  classical
  have H := convex_measure_eq_lem_3984 p N z
  have matrix_linear_le_lem_368 := card_le_lem_868 p N z h3 hs (submoduleDef p N z)
  set κ : ℝ≥0 := ((N.card - 2 : ℕ) : ℝ≥0)
  have hκ : (κ : ℝ) = N.card - 2 := by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two]
  have pos : (0 : ℝ) < κ := NNReal.coe_pos.2 (Nat.cast_pos.2 (by omega))
  obtain ⟨fin, deg⟩ := ConvexMeasureNs1422.convex_measure_le_lem_2018 (insert s N) (Function.update z s (κ⁻¹ • convexMeasureDef_844 p N z s)) d H.fin
  have off : ∀ v ∈ N, Function.update z s (κ⁻¹ • convexMeasureDef_844 p N z s) v = z v := fun v core_arithmetic_eq_lem_15176 =>
    Function.update_of_ne (ne_of_mem_of_not_mem core_arithmetic_eq_lem_15176 hs) _ _
  rw [ConvexMeasureNs2026.ConvexMeasureNs894.convex_measure_eq_lem_722 hs off, ConvexMeasureNs2026.ConvexMeasureNs894.convex_measure_eq_lem_722 hs fun v core_arithmetic_eq_lem_15176 => congrArg d.convexMeasureDef_370 (off v core_arithmetic_eq_lem_15176), Function.update_self,
    H.eq] at deg
  have le := ((convex_measure_eq_lem_3984 p N fun v => d.convexMeasureDef_370 (z v)).le _ fin).trans ((le_abs_self _).trans (abs_le_lem_606 ..))
  have fib := ((submoduleDef p N z).core_arithmetic_le_of_poly_lem_2 d).convex_measure_le_lem_3826 s (d.convexMeasureDef_370 (κ⁻¹ • convexMeasureDef_844 p N z s))
  rw [(ConvexMeasureNs1422.convex_measure_le_lem_1676 _ (submoduleDef p N z) d).2] at le
  rw [d.core_arithmetic_eq_lem_14476, convex_measure_eq_lem_1146, NNReal.coe_inv, ← div_eq_inv_mul, ← d.core_arithmetic_eq_lem_14476] at fib
  rw [convex_measure_eq_zero_lem_266] at matrix_linear_le_lem_368
  rw [← hκ, ← div_le_div_iff_of_pos_right pos, sub_div, mul_div_cancel_left₀ _ pos.ne']
  linarith
theorem convex_measure_prop_of_card_lem_16 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) :
    let S := norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s)
    let S' := norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N (fun v => d.convexMeasureDef_370 (z v)) s)
    dist (d.convexMeasureDef_370 (convexMeasureDef_844 p N z s)) (convexMeasureDef_844 p N (fun v => d.convexMeasureDef_370 (z v)) s) ≤
      √(2 * (N.card - 2) * (S * (S' - S))) + √(S' ^ 2 - S ^ 2) := by
  intro S S'
  have key := card_le_lem_998 p N z d h3 hs
  have polynomial_rings_mem_of_has_deriv_deriv_lem := convex_measure_le_lem_2034 p N z d
  rw [convex_measure_ne_lem_92 p N z s, convex_measure_ne_lem_92 p N _ s] at key polynomial_rings_mem_of_has_deriv_deriv_lem
  refine (dist_triangle _ (((submoduleDef p N z).core_arithmetic_le_of_poly_lem_2 d).convex_measure_eq_lem_120 s) _).trans
    (add_le_add (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_))
  · rw [abs_le_lem_16, d.convex_measure_eq_lem_6048, ConvexMeasureNs1422.convex_measure_eq_lem_4080, (ConvexMeasureNs1422.convex_measure_le_lem_1676 _ (submoduleDef p N z) d).2, convex_measure_ne_lem_92 p N z s]
    linarith
  · rw [← convex_measure_eq_lem_6696]
    exact (pow_le_pow_left₀ dist_nonneg (ConvexMeasureNs1422.core_arithmetic_le_lem_2512 ..) 2).trans polynomial_rings_mem_of_has_deriv_deriv_lem
theorem convex_measure_eq_of_card_lem_2 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N)
    (h : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N (fun v => d.convexMeasureDef_370 (z v)) s) ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s)) :
    d.convexMeasureDef_370 (convexMeasureDef_844 p N z s) = convexMeasureDef_844 p N (fun v => d.convexMeasureDef_370 (z v)) s := by
  have h₁ := convex_measure_prop_of_card_lem_16 p N z d h3 hs
  have h₂ := le_antisymm h (convex_measure_le_lem_4202 p N z s d s)
  simp only [h₂, sub_self, mul_zero, Real.sqrt_zero, add_zero] at h₁
  exact dist_le_zero.1 h₁
end PlacedTensorLiouville.MatrixLinearNs370
