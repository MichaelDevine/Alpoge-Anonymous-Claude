module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart61
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure462Part2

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
theorem tendsto_eq_lem_172 : Tendsto (fun f => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ •
    (IsInjInjEqZeroPred (ConvexMeasureNs412.convexMeasureDef_12 K p) N z f).matrixLinearDef_38.convexMeasureDef_74 (ConvexMeasureNs412.convexMeasureDef_12 K p) f) atTop (𝓝 (submoduleDef p N z)) :=
  (PlacedTensorLiouville.ConvexMeasureNs2026.ConvexMeasureNs894.convex_measure_prop_of_tendsto_lem_2 (fun f => ConvexMeasureNs894.convex_measure_eq_lem_3632 _ N z f)
    fun v _ => ConvexMeasureNs894.tendsto_eq_lem_188 _ (Fact.out : p.Prime).one_lt (z v)).tendsto_limUnder
theorem convex_measure_eq_lem_6696 (s : OnePoint K) : (submoduleDef p N z).convex_measure_eq_lem_120 s = convexMeasureDef_844 p N z s := by
  have hf : LipschitzWith 1 (fun ξ : CurveReduction p M => ξ.convex_measure_eq_lem_120 s) := LipschitzWith.mk_one fun ξ η => ConvexMeasureNs1422.core_arithmetic_le_lem_2512 ξ η s
  exact tendsto_nhds_unique (((hf.continuous.tendsto _).comp (tendsto_eq_lem_172 p N z)).congr
    fun f => ConvexMeasureNs894.convex_measure_eq_lem_6056 _ N z f s) (tendsto_mem_lem_6 p N z s)
theorem convex_measure_eq_lem_3984 : ConvexMeasureNs1422.ConvexMeasureNs996 N z (submoduleDef p N z) :=
  PlacedTensorLiouville.ConvexMeasureNs2026.ConvexMeasureNs894.convex_measure_prop_of_tendsto_lem_10 (fun f => ConvexMeasureNs894.convex_measure_eq_lem_3632 _ N z f)
    (fun v _ => ConvexMeasureNs894.tendsto_eq_lem_188 _ (Fact.out : p.Prime).one_lt (z v)) (tendsto_eq_lem_172 p N z)
theorem convex_measure_ne_lem_92 (s : OnePoint K) : norm_integral_eq_of_measurable_lem (submoduleDef p N z) = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) := by
  rw [← convex_measure_eq_lem_6696 p N z s, ConvexMeasureNs1422.convex_measure_eq_lem_4080]
theorem convex_measure_eq_lem_7712 [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) :
    submoduleDef p {a, b} z = ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (z a ⊞₂ z b) :=
  ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => by rw [convex_measure_eq_lem_6696, inj_eq_lem_210 p z s h, ConvexMeasureNs1422.convex_measure_eq_lem_5472]
theorem convex_measure_le_lem_668 {a b : OnePoint K} (h : a ≠ b) (x y : CoreArithmeticNs2402 M) {ξ : CurveReduction p M} (hξ : ξ.ConvexMeasureNs310) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 a x ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 b y ξ - ξ.matrix_linear_le_lem_12 ≤ tensorLiouvilleDef_126 ξ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (x ⊞₂ y)) := by
  classical
  have H := (convex_measure_eq_lem_3984 p {a, b} fun v => if v = a then x else y).le ξ hξ
  rw [convex_measure_eq_lem_7712 p _ h] at H
  simpa [ConvexMeasureNs1422.PolynomialRingsLemmasNs, Finset.sum_pair h, h.symm] using H
theorem convex_measure_prop_lem_426 {M' : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    submoduleDef p N (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z v)) = (submoduleDef p N z).hom φ hφ :=
  ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => by rw [convex_measure_eq_lem_6696, convex_measure_prop_lem_1358, ConvexMeasureNs1422.matrix_eq_lem_2718, convex_measure_eq_lem_6696]
theorem sum_mem_lem_514 {n n' : CoreArithmeticNs2402 M} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v)) (a : OnePoint K → ℝ≥0) :
    submoduleDef p N (fun v => z v ⊞₂ a v • n) = submoduleDef p N z ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ ((∑ v ∈ N, a v) • n) := by
  have mvpoly_poly_ideal_exists_lem_42 : ∑ v ∈ N, tensorLiouvilleDef_126 (z v) n ≤ tensorLiouvilleDef_126 (submoduleDef p N z) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ n) := by
    rw [convex_measure_eq_lem_500, ← ConvexMeasureNs1422.sum_le_lem_1438]; exact (convex_measure_eq_lem_3984 p N z).le _ (by simp [ConvexMeasureNs1422.ConvexMeasureNs310, ConvexMeasureNs1422.convex_measure_eq_zero_lem_86])
  refine ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => ?_
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_4980 _ _ s ?_, convex_measure_eq_lem_6696, convex_measure_eq_lem_6696, ConvexMeasureNs1422.convex_measure_eq_lem_5472, sum_mem_lem_820 p N z s hn hk a]
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472, convex_measure_eq_lem_6696, ConvexMeasureNs1422.convex_measure_eq_zero_lem_714, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ mvpoly_poly_ideal_exists_lem_42) (NNReal.coe_nonneg _)
  have h0 := Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_44 hn).1 (hk v core_arithmetic_eq_lem_15176))
  linarith [sum_le_lem_424 p N z s n', FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_230 hn (convexMeasureDef_844 p N z s)]

theorem convex_measure_le_of_card_lem (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (ξ : ℝ≥0) (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (η : CurveReduction p M) : tensorLiouvilleDef_126 (submoduleDef p N z) η / ξ ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (ξ⁻¹ • convexMeasureDef_844 p N z s) η :=
  ConvexMeasureNs894.convex_measure_le_of_tendsto_card_lem _ N z (tendsto_eq_lem_172 p N z) h2 hs (tendsto_mem_lem_6 p N z s) hξ h0 η
theorem convex_measure_le_lem_2034 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') :
    dist ((submoduleDef p N z).core_arithmetic_le_of_poly_lem_2 d) (submoduleDef p N fun v => d.convexMeasureDef_370 (z v)) ^ 2 ≤
      norm_integral_eq_of_measurable_lem (submoduleDef p N fun v => d.convexMeasureDef_370 (z v)) ^ 2 - norm_integral_eq_of_measurable_lem (submoduleDef p N z) ^ 2 := by
  have H := convex_measure_eq_lem_3984 p N z
  obtain ⟨hfin, IsPolyCoeffNatDegLePred6⟩ := ConvexMeasureNs1422.convex_measure_le_lem_2018 N z d H.fin
  have hs := (convex_measure_eq_lem_3984 p N fun v => d.convexMeasureDef_370 (z v)).coreArithmeticDef_2430 hfin
  rw [(ConvexMeasureNs1422.convex_measure_le_lem_1676 (submoduleDef p N z) (submoduleDef p N z) d).2] at hs
  linarith [H.eq]
private theorem card_le_lem_1178 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (h3 : 3 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) : norm_integral_eq_of_measurable_lem (submoduleDef p N z) ^ 2 - (N.card - 2) * (norm_integral_eq_of_measurable_lem (submoduleDef p N z) *
      (norm_integral_eq_of_measurable_lem (submoduleDef p N fun v => d.convexMeasureDef_370 (z v)) - norm_integral_eq_of_measurable_lem (submoduleDef p N z))) ≤
        tensorLiouvilleDef_126 (d.convexMeasureDef_370 (convexMeasureDef_844 p N z s)) (((submoduleDef p N z).core_arithmetic_le_of_poly_lem_2 d).convex_measure_eq_lem_120 s) := by
  classical
  set c : ℝ≥0 := ((N.card - 2 : ℕ) : ℝ≥0)
  have hcR : (c : ℝ) = N.card - 2 := by
    simp only [c, NNReal.coe_natCast, Nat.cast_sub (by omega : 2 ≤ N.card), Nat.cast_ofNat]
  have hcpos : (0 : ℝ) < c := by simp [c]; omega
  have matrix_linear_le_lem_368 := convex_measure_le_of_card_lem p N z (by omega) hs c hcR.ge (NNReal.coe_pos.1 hcpos).ne' (submoduleDef p N z)
  rw [convex_measure_eq_zero_lem_266, div_le_iff₀ hcpos] at matrix_linear_le_lem_368
  have e : ∀ v ∈ N, Function.update z s (c⁻¹ • convexMeasureDef_844 p N z s) v = z v := fun v core_arithmetic_eq_lem_15176 =>
    Function.update_of_ne (by rintro rfl; exact hs core_arithmetic_eq_lem_15176) _ _
  have H := convex_measure_eq_lem_3984 p N z
  have D1 := PlacedTensorLiouville.ConvexMeasureNs2026.ConvexMeasureNs894.convex_measure_eq_lem_722 hs e (submoduleDef p N z)
  obtain ⟨hfin, IsPolyCoeffNatDegLePred6⟩ := ConvexMeasureNs1422.convex_measure_le_lem_2018 (insert s N) (Function.update z s (c⁻¹ • convexMeasureDef_844 p N z s)) d H.fin
  have D2 := PlacedTensorLiouville.ConvexMeasureNs2026.ConvexMeasureNs894.convex_measure_eq_lem_722 hs (fun v core_arithmetic_eq_lem_15176 => congrArg d.convexMeasureDef_370 (e v core_arithmetic_eq_lem_15176)) ((submoduleDef p N z).core_arithmetic_le_of_poly_lem_2 d)
  simp only [Function.update_self] at D1 D2
  have cf := ConvexMeasureNs1422.convex_measure_le_lem_3826 (ξ := (submoduleDef p N z).core_arithmetic_le_of_poly_lem_2 d) (s := s) (z := d.convexMeasureDef_370 (c⁻¹ • convexMeasureDef_844 p N z s))
  rw [d.core_arithmetic_eq_lem_14476, convex_measure_eq_lem_1146, NNReal.coe_inv, le_inv_mul_iff₀ hcpos] at cf
  have hle := (convex_measure_eq_lem_3984 p N fun v => d.convexMeasureDef_370 (z v)).le _ hfin
  have hcs := (le_abs_self _).trans (abs_le_lem_606 ((submoduleDef p N z).core_arithmetic_le_of_poly_lem_2 d) (submoduleDef p N fun v => d.convexMeasureDef_370 (z v)))
  rw [(ConvexMeasureNs1422.convex_measure_le_lem_1676 (submoduleDef p N z) (submoduleDef p N z) d).2] at hcs
  rw [d.core_arithmetic_eq_lem_14476] at D2
  rw [← hcR]
  nlinarith [H.eq, hcpos.le]
theorem convex_measure_prop_of_card_lem_16 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) :
    let S := norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s)
    let S' := norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N (fun v => d.convexMeasureDef_370 (z v)) s)
    dist (d.convexMeasureDef_370 (convexMeasureDef_844 p N z s)) (convexMeasureDef_844 p N (fun v => d.convexMeasureDef_370 (z v)) s) ≤
      √(2 * (N.card - 2) * (S * (S' - S))) + √(S' ^ 2 - S ^ 2) := by
  intro S S'
  have hip := card_le_lem_1178 p N z d h3 hs
  have h2 := convex_measure_le_lem_2034 p N z d
  rw [convex_measure_ne_lem_92 p N z s, convex_measure_ne_lem_92 p N _ s] at hip h2
  have h1 : dist (d.convexMeasureDef_370 (convexMeasureDef_844 p N z s)) (((submoduleDef p N z).core_arithmetic_le_of_poly_lem_2 d).convex_measure_eq_lem_120 s) ^ 2 ≤ 2 * (N.card - 2) * (S * (S' - S)) := by
    rw [abs_le_lem_16, d.convex_measure_eq_lem_6048, ConvexMeasureNs1422.convex_measure_eq_lem_4080, (ConvexMeasureNs1422.convex_measure_le_lem_1676 (submoduleDef p N z) (submoduleDef p N z) d).2, convex_measure_ne_lem_92 p N z s]
    linarith
  refine (dist_triangle _ _ _).trans (add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt h1)) ?_)
  rw [← convex_measure_eq_lem_6696]
  exact (ConvexMeasureNs1422.core_arithmetic_le_lem_2512 _ _ s).trans ((le_abs_self _).trans (Real.abs_le_sqrt h2))
theorem convex_measure_eq_of_card_lem_2 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N)
    (h : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N (fun v => d.convexMeasureDef_370 (z v)) s) ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s)) :
    d.convexMeasureDef_370 (convexMeasureDef_844 p N z s) = convexMeasureDef_844 p N (fun v => d.convexMeasureDef_370 (z v)) s := by
  have he : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N (fun v => d.convexMeasureDef_370 (z v)) s) = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) := le_antisymm h (convex_measure_le_lem_4202 p N z s d s)
  simpa [he] using convex_measure_prop_of_card_lem_16 p N z d h3 hs
end PlacedTensorLiouville.MatrixLinearNs370
