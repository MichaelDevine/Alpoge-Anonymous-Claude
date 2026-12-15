module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasure686

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

def IsLogExistsPred46 : Prop :=
  ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q q₁ : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] [NeZero q₁],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900 → h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 →
    Real.log MatrixLinearNs900 + Real.log h + 40 * Real.log sc.T ≤ US → Real.log q₁ ≤ z →
    ∃ Q₂ h_step_hyp_55798 Q₃ : ℕ, ∃ _ : NeZero Q₂, ∃ _ : NeZero h_step_hyp_55798, ∃ _ : NeZero Q₃,
      h * sc.T ^ 2 * Q ≤ Q₂ ∧ 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q₂ ≤ h_step_hyp_55798 ∧ (q₁ : ℝ) * sc.T ^ 10 ≤ h_step_hyp_55798 ∧
      (h_step_hyp_55798 : ℝ) * sc.T ^ 10 ≤ Q₃ ∧ h_step_hyp_43606 ≤ Real.log h_step_hyp_55798 ∧ Real.log h_step_hyp_55798 + 10 * Real.log sc.T ≤ US ∧
      Real.log Q₃ ≤ US ∧ Nonempty (∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc h_step_hyp_55798 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)) ∧
      Nonempty (∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc Q₃ ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η))

theorem convex_measure_le_lem_1294 : IsLogExistsPred46 := by
  refine ⟨2000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q q₁ _ _ _ hN hR h_le_hyp_8790 hl₁ hl₂ h_step_hyp_11946
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.polynomial_rings_exists_lem_300.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one val_fld_5822
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_step_hyp_9014 : Real.log 2 ≤ Real.log sc.T :=
    Real.log_le_log (by norm_num)
      (le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT)
  clear hT
  have h_log_le_hyp_400 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_le_hyp_8220 : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ val_fld_5822 (by norm_num : 2 ≤ 2000)) hR.env.polynomial_rings_le_lem_1844
  have h_step_hyp_61796 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ val_fld_5822
  have h_step_hyp_26740 : 1 ≤ h := le_trans h_step_hyp_61796 h_le_hyp_8220
  have infPlaceFinPlaceDiscrDef : 0 < h := lt_of_lt_of_le zero_lt_one h_step_hyp_26740
  have h_step_hyp_36492 : 0 ≤ Real.log h := Real.log_nonneg h_step_hyp_26740
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  set f : ℝ := 4 ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 with h_step_hyp_24744
  have hf1 : 1 ≤ f :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [(Nat.cast_nonneg (convexMeasureDef_68 β r) : (0 : ℝ) ≤ _)]))
      h_ne_zero_hyp_2010
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have h_le_hyp_1768 : (1 : ℝ) ≤ MatrixLinearNs900 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne MatrixLinearNs900)
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
  have h_log_hyp_42 : Real.log q₁ + 10 * Real.log sc.T ≤ US - 30 * Real.log sc.T := by
    have h1 := hR.combinatorics_graph_le_lem_2790
    have h2 := hR.log_le_fld_10
    have h3 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    linarith
  set x₂ : ℝ := h * sc.T ^ 2 * Q with hx₂
  have h_le_hyp_4240 : 1 ≤ x₂ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_step_hyp_26740 h_step_hyp_61796) h_step_hyp_9322
  set Q₂ : ℕ := ⌈x₂⌉₊ with h_step_hyp_8268
  have h_le_hyp_13348 : x₂ ≤ Q₂ := Nat.le_ceil _
  have h_le_hyp_11238 : (Q₂ : ℝ) ≤ 2 * x₂ := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have h_step_hyp_57884 : NeZero Q₂ := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  have h_lt_hyp_440 : (0 : ℝ) ≤ Q₂ := Nat.cast_nonneg _
  set y : ℝ := max (max (f * Q₂) (q₁ * sc.T ^ 10)) MatrixLinearNs900 with hy
  have hy1 : 1 ≤ y := le_trans h_le_hyp_1768 (le_max_right _ _)
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  set h_step_hyp_55798 : ℕ := ⌈y⌉₊ with h_step_hyp_35270
  have h_le_hyp_8396 : y ≤ h_step_hyp_55798 := Nat.le_ceil _
  have h_le_hyp_2608 : (h_step_hyp_55798 : ℝ) ≤ 2 * y := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have h_step_hyp_58934 : NeZero h_step_hyp_55798 := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  have h_lt_hyp_1906 : (0 : ℝ) < h_step_hyp_55798 := lt_of_lt_of_le hy0 h_le_hyp_8396
  set x₃ : ℝ := (h_step_hyp_55798 : ℝ) * sc.T ^ 10 with hx₃
  have h_le_hyp_5266 : 1 ≤ x₃ := one_le_mul_of_one_le_of_one_le (by linarith) h_ne_zero_hyp_2010
  set Q₃ : ℕ := ⌈x₃⌉₊ with h_step_hyp_8194
  have h_le_hyp_9692 : x₃ ≤ Q₃ := Nat.le_ceil _
  have h_le_hyp_13946 : (Q₃ : ℝ) ≤ 2 * x₃ := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have h_step_hyp_50458 : NeZero Q₃ := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  set B : ℝ := US - 30 * Real.log sc.T + Real.log 2 with hB
  have tensor_liouville_le_lem_80 : y ≤ Real.exp B := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [← Real.log_le_iff_le_exp (by positivity)]
      have e1 : f * Q₂ ≤ 2 * h * sc.T ^ 2 * MatrixLinearNs900 := by
        calc f * Q₂ ≤ f * (2 * x₂) := mul_le_mul_of_nonneg_left h_le_hyp_11238 (by linarith)
          _ = 2 * h * sc.T ^ 2 * (f * Q) := by rw [hx₂]; ring
          _ ≤ 2 * h * sc.T ^ 2 * MatrixLinearNs900 := mul_le_mul_of_nonneg_left h_le_hyp_8790 (by positivity)
      have e2 : Real.log (2 * h * sc.T ^ 2 * MatrixLinearNs900) = Real.log 2 + Real.log h + 2 * Real.log sc.T + Real.log MatrixLinearNs900 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast; ring
      have matrix_linear_eq_lem_9940 := Real.log_le_log (by positivity) e1
      linarith
    · rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      linarith
    · rw [← Real.log_le_iff_le_exp (by positivity)]
      linarith
  have h_log_height_hyp_32 : Real.log y ≤ B := (Real.log_le_iff_le_exp hy0).2 tensor_liouville_le_lem_80
  have h_log_le_hyp_886 : Real.log h_step_hyp_55798 ≤ Real.log 2 + B := by
    have := Real.log_le_log h_lt_hyp_1906 h_le_hyp_2608
    rw [Real.log_mul (by norm_num) (by positivity)] at this
    linarith
  have h_log_le_hyp_498 : Real.log Q₃ ≤ Real.log 2 + Real.log h_step_hyp_55798 + 10 * Real.log sc.T := by
    have := Real.log_le_log (by positivity) h_le_hyp_13946
    rw [Real.log_mul (by norm_num) (by positivity), hx₃, Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at this
    push_cast at this
    linarith
  have h_le_hyp_8110 : (MatrixLinearNs900 : ℝ) ≤ h_step_hyp_55798 := le_trans (le_max_right _ _) h_le_hyp_8396
  have h_log_le_hyp_1078 : h_step_hyp_43606 ≤ Real.log h_step_hyp_55798 := hl₁.trans (Real.log_le_log (by positivity) h_le_hyp_8110)
  have h_log_le_hyp_676 : Real.log h_step_hyp_55798 + 10 * Real.log sc.T ≤ US := by linarith
  have h_log_le_hyp_812 : Real.log Q₃ ≤ US := by linarith
  have h_le_hyp_2260 : (h_step_hyp_55798 : ℝ) ≤ Q₃ := le_trans (le_mul_of_one_le_right (by positivity) h_ne_zero_hyp_2010) h_le_hyp_9692
  have h_log_le_hyp_1136 : h_step_hyp_43606 ≤ Real.log Q₃ := h_log_le_hyp_1078.trans (Real.log_le_log h_lt_hyp_1906 h_le_hyp_2260)
  have h_le_hyp_5118 : ∀ x : ArtinGaloisNs1314 Φ β r, Nonempty (w.ConvexMeasureNs1206 sc h_step_hyp_55798 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)) := fun x =>
    (hR.abelian_heights_eq_lem_2442 _ (convex_measure_prop_lem_292 hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 h_step_hyp_55798 h_log_le_hyp_1078 (by linarith)
  have h_le_hyp_962 : ∀ x : ArtinGaloisNs1314 Φ β r, Nonempty (w.ConvexMeasureNs1206 sc Q₃ ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)) := fun x =>
    (hR.abelian_heights_eq_lem_2442 _ (convex_measure_prop_lem_292 hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 Q₃ h_log_le_hyp_1136 h_log_le_hyp_812
  refine ⟨Q₂, h_step_hyp_55798, Q₃, h_step_hyp_57884, h_step_hyp_58934, h_step_hyp_50458, h_le_hyp_13348, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_le_hyp_8396,
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_le_hyp_8396, h_le_hyp_9692, h_log_le_hyp_1078, h_log_le_hyp_676, h_log_le_hyp_812,
    ⟨fun x => (h_le_hyp_5118 x).some⟩, ⟨fun x => (h_le_hyp_962 x).some⟩⟩

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146
