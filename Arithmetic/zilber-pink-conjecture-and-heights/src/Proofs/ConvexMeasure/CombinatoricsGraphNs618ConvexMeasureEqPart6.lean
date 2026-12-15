module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegral
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SubmoduleLe94
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Mono
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable (w : CombinatoricsGraphNs232)

theorem convex_measure_eq_lem_5572 {X Y : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [MetricSpace Y] [CoreArithmeticNs3666 Y] {x x' : X} {y y' : Y}
    (h : tensorLiouvilleDef_126 y y' = tensorLiouvilleDef_126 x x') (h1 : norm_integral_eq_of_measurable_lem y = norm_integral_eq_of_measurable_lem x) (h2 : norm_integral_eq_of_measurable_lem y' = norm_integral_eq_of_measurable_lem x') : dist y y' = dist x x' := by
  have e1 : dist y y' ^ 2 = dist x x' ^ 2 := by
    unfold tensorLiouvilleDef_126 at h
    rw [h1, h2] at h
    linarith
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 e1

theorem CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_44 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a)
    (hb : ConvexMeasureNs1910 n b) {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 (w.cone_2 P n a E) (w.cone_2 P n b E) = Cone.matrixMatrixDef_4 P n a b := by
  unfold CombinatoricsGraphNs232.cone_2
  rw [dif_pos h7, dif_pos h7, ((w.core P).convex_measure_eq_lem_6734 _ _).1]
  exact Cone.convex_measure_eq_lem_6076 (w.sys P h7) ha hb hE

theorem convex_measure_eq_lem_1550 {p : ℕ} (hW : IsConvexMeasureIffPred8) {lo : ℝ} (hlo : lo ≤ p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < lo) : core_arithmetic_prop_lem_2 p γ = γ := by
  funext μ
  unfold core_arithmetic_prop_lem_2
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨h1, lt_of_lt_of_le h2 hlo⟩) γ

theorem integral_eq_of_prime_lem_10 {p : ℕ} [Fact p.Prime] {f : ℝ → ℝ} (hf : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < p) :
    ∫ μ, f μ ∂zmodDef_38 p = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  unfold zmodDef_38
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 : ∫ μ in Set.Ico (1 : ℝ) p, (ENNReal.ofReal μ⁻¹).toReal • f μ =
      ∫ μ in Set.Ioo (1 : ℝ) p, f μ / μ := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ico Set.Ioo_subset_Ico_self]
    · refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith [hμ.1])), smul_eq_mul, div_eq_inv_mul]
    · intro μ hμ
      by_cases h : f μ = 0
      · simp [h]
      · exact absurd ⟨(hf μ h).1, (hf μ h).2⟩ hμ.2
  rw [h1, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun μ (hμ : μ ∈ Set.Ioo (1 : ℝ) p) => (show (0 : ℝ) < μ by linarith [hμ.1]))]
  intro μ hμ
  by_cases h : f μ = 0
  · simp [h]
  · exact absurd (hf μ h) hμ.2

theorem convex_measure_eq_of_prime_lem_66 {p : ℕ} [Fact p.Prime] (hW : IsConvexMeasureIffPred8) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    Cone.matrixMatrixDef_4 p n a b = sumIntegralDef n a b := by
  unfold Cone.matrixMatrixDef_4 sumIntegralDef
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [convex_measure_eq_lem_1550 hW hlo (ha m), convex_measure_eq_lem_1550 hW hlo (hb m)]
  unfold PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef
  refine integral_eq_of_prime_lem_10 fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

theorem CombinatoricsGraphNs232.convex_measure_le_of_prime_zmod_lem_14 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a)
    {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) :
    0 ≤ tensorLiouvilleDef_126 (w.cone_2 P n a E) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) := by
  unfold CombinatoricsGraphNs232.cone_2
  split_ifs with h
  · rw [← (w.core P).convex_measure_iff_lem_276 IsConvexMeasureExistsPred82, ((w.core P).convex_measure_eq_lem_6734 _ _).1]
    exact AnalyticZeroFree.Cone.core_arithmetic_lt_lem_72 (w.sys P h) ha hE ((convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82).convex_measure_eq_lem_7594 IsConvexMeasureExistsPred82)
  · simp

theorem CombinatoricsGraphNs232.convex_measure_le_of_prime_zmod_lem_6 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {lo : ℝ} (hlo : lo ≤ (P : ℕ)) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) (hsa : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (finrank_le_lem_260 : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) {Γ : Type}
    {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) :
    sumIntegralDef n b a ≤ tensorLiouvilleDef_126 (w.cone_2 P n b E) (w.cone_2 P n a E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) := by
  have h1 := CoreArithmeticNs2318.convex_measure_le_lem_3684 (w.cone_2 P n b E) (w.cone_2 P n a E) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
  have h2 := w.convex_measure_le_of_prime_zmod_lem_14 P hb hE IsConvexMeasureExistsPred82
  have h3 : tensorLiouvilleDef_126 (w.cone_2 P n b E) (w.cone_2 P n a E) = sumIntegralDef n b a := by
    rw [w.convex_measure_eq_of_prime_zmod_lem_44 P h7 hb ha hE, convex_measure_eq_of_prime_lem_66 w.matrix_linear_mem_lem_64 hlo finrank_le_lem_260 hsa]
  linarith

theorem CombinatoricsGraphNs232.convex_measure_le_of_prime_zmod_lem (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : ConvexMeasureNs1910 n a) (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z)
    (κ : Δ → ZMod ((P : ℕ) ^ n)) {E E' : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) (h_step_hyp_30520 : Indep E Z)
    (h_exp_le_hyp_114 : MatrixLinearNs1134 E') (h_step_hyp_15436 : MatrixLinearNs1134 fun ω => E ω + κ (Z ω)) :
    dist (w.cone_2 P n a E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) (w.cone_2 P n a E' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ≤
      4 * √(H fun ω => E ω + κ (Z ω) - E' ω) := by
  have := (w.core P).dense
  have hs := Cone.convex_measure_eq_of_zmod_lem_312 (w.sys P h7) κ ha (ϱ := 1) (fun μ _ => polynomial_rings_lt_lem_106 0 μ) hE h_step_hyp_30520
  simp only [one_smul] at hs
  have hm := Cone.convex_measure_le_of_zmod_lem_106 (w.sys P h7) ha (ϱ := 1) (fun μ _ => polynomial_rings_lt_lem_106 0 μ) h_step_hyp_15436 h_exp_le_hyp_114
  simp only [NNReal.coe_one, mul_one] at hm
  unfold CombinatoricsGraphNs232.cone_2
  rw [dif_pos h7, dif_pos h7, ← (w.core P).convex_measure_iff_lem_276 IsConvexMeasureExistsPred82, ← (w.core P).convex_measure_eq_lem_510, ← (w.core P).convex_measure_eq_lem_510, ← hs]
  have hd : dist ((w.core P).convexMeasureDef_4 (primeZmodDef_20 (w.sys P h7) n a (fun ω => E ω + κ (Z ω)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' Z))
      ((w.core P).convexMeasureDef_4 (primeZmodDef_20 (w.sys P h7) n a E' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' Z)) =
      dist (primeZmodDef_20 (w.sys P h7) n a (fun ω => E ω + κ (Z ω)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' Z)
        (primeZmodDef_20 (w.sys P h7) n a E' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' Z) :=
    convex_measure_eq_lem_5572 ((w.core P).convex_measure_eq_lem_6734 _ _).1 ((w.core P).convex_measure_eq_lem_6734 _ 0).2 ((w.core P).convex_measure_eq_lem_6734 _ 0).2
  rw [hd]
  calc _ ≤ dist (primeZmodDef_20 (w.sys P h7) n a (fun ω => E ω + κ (Z ω))) (primeZmodDef_20 (w.sys P h7) n a E') +
        dist (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' Z) (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' Z) := CoreArithmeticNs2318.convex_measure_eq_lem_7224 _ _ _ _
    _ ≤ _ := by rw [dist_self, add_zero]; exact hm

end AnalyticZeroFree
