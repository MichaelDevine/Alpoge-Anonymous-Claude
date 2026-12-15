module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisNe
public import Proofs.ArtinGalois.SchemesCurvesNs564LogHeightLe
public import Proofs.ArtinGalois.ArtinGaloisNs2912ArtinGaloisLt
public import Proofs.ArtinGalois.ArtinGaloisNs1522ArtinGaloisLt
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs964

variable {E : SchemesCurvesNs564 L}

theorem artin_galois_eq_zero_lem_158 (F : E.ArtinGaloisNs3050) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) : F.y τ k μ = 0 ∨ F.y τ k μ = 1 := by
  have hi : F.i < E.CoreArithmeticNs2718 := by have := F.finrank_lt_of_prime_lem_2; omega
  simp only [ArtinGaloisNs3050.y, SchemesCurvesNs564.IsSubmoduleIffPred]
  rw [Finset.sum_eq_single F.i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_range.mpr hi) h)]
  · split_ifs
    · by_cases hμ : μ ∈ E.artinGaloisDef_566 F.i
      · right
        simp [Set.indicator_of_mem hμ]
      · left
        simp [Set.indicator_of_notMem hμ]
    · left
      rfl
  · simp [artinGaloisDef_1080, hj]

theorem artin_galois_eq_lem_5024 (F : E.ArtinGaloisNs3050) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (F.y τ k μ : ℝ) * F.y τ k μ = F.y τ k μ := by
  rcases artin_galois_eq_zero_lem_158 F τ k μ with h | h <;> simp [h]

theorem artin_galois_eq_zero_lem_876 (F : E.ArtinGaloisNs3050) (m : ℕ) : sumDef_566 m F.y = sumDef_634 m F.y F.y := by
  simp only [sumDef_566, sumDef_634, IsPrimeSumIntegralNeZeroPred, sumIntegralDef, artin_galois_eq_lem_5024]

theorem artin_galois_eq_zero_lem_38 (m : ℕ) : sumDef_566 m (0 : ConvexMeasureNs884 L) = 0 := by
  simp [sumDef_566, IsPrimeSumIntegralNeZeroPred]

theorem artin_galois_eq_zero_lem_434 (x : E.w.W.M.F) : tensorLiouvilleDef_126 x 0 = 0 := by
  simp [CoreArithmeticNs3666.tensorLiouvilleDef_126, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem]

theorem artin_galois_le_lem_2304 (E : SchemesCurvesNs564 L) (k : ℕ) : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  have matrix_linear_eq_lem_8390 : 0 < (E.Z ^ k)⁻¹ := by positivity
  have h_le_hyp_1290 : E.Z⁻¹ * 2 ≤ 1 := by
    rw [inv_mul_le_iff₀ h_diff_hyp]
    linarith
  rw [pow_succ, mul_inv]
  nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_1290 matrix_linear_eq_lem_8390.le]

theorem artin_galois_le_lem_1752 (E : SchemesCurvesNs564 L) {M : ℝ} {κ : ℕ} (hM : M ≤ E.Z ^ κ) (k : ℕ) :
    M * (E.Z ^ (k + κ + 1))⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  calc M * (E.Z ^ (k + κ + 1))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (E.Z ^ (k + 1))⁻¹ := by
        rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add]
        field_simp

end ArtinGaloisNs964

open ArtinGaloisNs964 in
theorem artin_galois_le_lem_3456 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
    tensorLiouvilleDef_126 (E.S.zmodZmodDef F.p) (E.S.zmodZmodDef F.artinGaloisDef_1116) ≤ norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ^ 2 + (E.Z ^ k)⁻¹ ∧ norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ^ 2 ≤ tensorLiouvilleDef_126 F.p F.artinGaloisDef_1116 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h₁⟩ := card_le_lem_710 (L := L) (κ + 1) (k + 1)
  obtain ⟨c₂, h₂⟩ := artin_galois_prop_lem_808 hH k'
  obtain ⟨c₃, h₃⟩ := artin_galois_le_lem_2484 (L := L)
  obtain ⟨c₄, h₄⟩ := ArtinGaloisNs1414.ArtinGaloisNs1954.ArtinGaloisNs1522.artin_galois_le_lem_1950 hH (k + κ + 1)
  refine ⟨c₁ + c₂ + c₃ + c₄ + κ + k + 3, ?_⟩
  intro E hE F hM
  obtain ⟨h_eq_hyp_5914, h_step_hyp_57970, h_step_hyp_43328, h_le_hyp_7342⟩ := h₃ E (hE.mono (by omega)) F
  obtain ⟨-, h_step_hyp_59334⟩ := h₂ E (hE.mono (by omega)) F
  obtain ⟨-, hXs, -, h_le_hyp_14208⟩ := artin_galois_prop_lem_638 F
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  have hc3 : 3 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_lt_hyp_1728 : 0 < E.sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
    have hp : E.sc.T ^ 3 ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 hc3
    have hpos : 0 < E.sc.T ^ 3 := by positivity
    have h_eq_hyp_1590 : E.sc.e ≤ (E.sc.T ^ 3)⁻¹ := le_trans he (inv_anti₀ hpos hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right h_eq_hyp_1590 (by positivity)
      _ = (E.sc.T)⁻¹ := by
          have val_fld_2864 : E.sc.T ≠ 0 := h_lt_hyp_1728.ne'
          field_simp
  have h_le_hyp_10418 : E.Z ^ (k + κ + 1) ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hE.2.1
  have h_le_hyp_3594 : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ (k + 1))⁻¹ := by
    have prop_fld_1538 : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
    calc (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ F.M * (E.Z ^ (k + κ + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (h_ideal_eq_hyp_18.trans (inv_anti₀ (by positivity) h_le_hyp_10418)) prop_fld_1538
      _ ≤ (E.Z ^ (k + 1))⁻¹ := artin_galois_le_lem_1752 E hM k
  have h_le_hyp_2840 := artin_galois_le_lem_2304 E k
  let core_arithmetic_eq_lem_13698 : Option (Fin F.M) → ConvexMeasureNs884 L := fun i => i.elim F.mvpolyPolyDef_720 fun _ => F.s
  let co : Option (Fin F.M) → ConvexMeasureNs884 L := fun i => i.elim 0 fun _ => F.y
  have h_step_hyp_7972 := h_eq_hyp_5914 F.mvpolyPolyDef_720 (by simp) F.q (by simp)
  have h_step_hyp_50918 : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m (0 : ConvexMeasureNs884 L) := by
    have h := matrix_linear_eq_lem_1930 (ArtinGaloisNs1414.ArtinGaloisNs2912.artin_galois_eq_lem_1854 F) (t := 0) zero_le_one
    rwa [zero_smul] at h
  have h_step_hyp_11026 : ∀ i, E.ArtinGaloisNs1154 F.m (core_arithmetic_eq_lem_13698 i) (F.artinGaloisDef_686 i) := by
    intro i
    cases i with
    | none => exact h_step_hyp_7972
    | some _ => exact h_eq_hyp_5914 F.s (by simp) F.q₁ (by simp)
  have hFc : ∀ i, E.ArtinGaloisNs1154 F.m (co i) (F.artinGaloisDef_686 i) := by
    intro i
    cases i with
    | none => exact ⟨h_step_hyp_7972.1, h_step_hyp_7972.2.1, h_step_hyp_7972.2.2.1, h_step_hyp_50918, h_step_hyp_7972.2.2.2.2⟩
    | some _ => exact h_eq_hyp_5914 F.y (by simp) F.q₁ (by simp)
  have h_step_hyp_62252 : E.ArtinGaloisNs1166 F.m (2 * F.r) (E.Z ^ k')⁻¹ (0 : ConvexMeasureNs884 L) := by
    intro q q' _ _ X X' _ _ _ _ _
    show dist (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 0 q X)) (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 0 q' X')) ≤ _
    rw [E.ℛ.zero, E.ℛ.zero, dist_self]
    positivity
  have h_le_hyp_12520 : ∀ i, E.ArtinGaloisNs1166 F.m (2 * F.r) (E.Z ^ k')⁻¹ (co i) := by
    intro i
    cases i with
    | none => exact h_step_hyp_62252
    | some _ => exact h_step_hyp_59334
  have hSo : ∀ i, E.SchemesCurvesNs40 F.m (2 * F.r) (F.artinGaloisDef_686 i) := by
    intro i
    cases i with
    | none => exact h_step_hyp_57970 F.q (by simp)
    | some _ => exact h_step_hyp_57970 F.q₁ (by simp)
  have h_coeff_sum_eq_hyp : ∀ i, F.artinGaloisDef_686 i * E.Υ ≤ E.top := by
    intro i
    cases i with
    | none => exact h_step_hyp_43328
    | some _ => exact h_le_hyp_7342
  have hUo : ∀ i, MatrixLinearNs1134 (F.IsAbsLePred26 i) := (convex_measure_iff_lem_316.mp h_le_hyp_14208).1
  have core_arithmetic_prop_of_prime_lem_8 : ∀ {a : ConvexMeasureNs884 L} {q : ℕ}, E.ArtinGaloisNs1154 F.m a q → ArtinDedekindLSeries.ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h.2.2.2.1⟩
  have h_le_hyp_4398 : ∀ i, ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 (core_arithmetic_eq_lem_13698 i) (F.artinGaloisDef_686 i) (F.IsAbsLePred26 i)) :=
    fun i => E.ℛ.coreArithmeticDef_824 _ (core_arithmetic_prop_of_prime_lem_8 (h_step_hyp_11026 i)) (h_step_hyp_11026 i).2.2.2.2 (hUo i)
  have h_le_hyp_11880 : ∀ i, ConvexMeasureConeNs2 (F.IsAbsLePred26 i) (E.ℛ.matrix_linear_exists_lem_470 (core_arithmetic_eq_lem_13698 i) (F.artinGaloisDef_686 i) (F.IsAbsLePred26 i)) :=
    fun i => E.ℛ.fix _ (core_arithmetic_prop_of_prime_lem_8 (h_step_hyp_11026 i)) (h_step_hyp_11026 i).2.2.2.2 (hUo i)
  have h_le_hyp_4490 : ∀ i, ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 (co i) (F.artinGaloisDef_686 i) (F.IsAbsLePred26 i)) :=
    fun i => E.ℛ.coreArithmeticDef_824 _ (core_arithmetic_prop_of_prime_lem_8 (hFc i)) (hFc i).2.2.2.2 (hUo i)
  have h_card_eq_hyp_30 : ∀ i, ConvexMeasureConeNs2 (F.IsAbsLePred26 i) (E.ℛ.matrix_linear_exists_lem_470 (co i) (F.artinGaloisDef_686 i) (F.IsAbsLePred26 i)) :=
    fun i => E.ℛ.fix _ (core_arithmetic_prop_of_prime_lem_8 (hFc i)) (hFc i).2.2.2.2 (hUo i)
  have hp : E.artinGaloisDef_332 core_arithmetic_eq_lem_13698 F.artinGaloisDef_686 F.IsAbsLePred26 = F.p := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_3760 h_le_hyp_14208 _ h_le_hyp_4398 h_le_hyp_11880
  have core_arithmetic_eq_lem_9086 : E.artinGaloisDef_332 co F.artinGaloisDef_686 F.IsAbsLePred26 = F.artinGaloisDef_1116 := by
    refine (ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_3760 h_le_hyp_14208 _ h_le_hyp_4490 h_card_eq_hyp_30).trans ?_
    show E.ℛ.matrix_linear_exists_lem_470 0 F.q F.X ⊞₂ F.artinGaloisDef_1116 = F.artinGaloisDef_1116
    rw [E.ℛ.zero, CoreArithmeticNs3666.convex_measure_eq_lem_2438]
  have hfy := h_eq_hyp_5914 F.y (by simp) F.q₁ (by simp)
  have h_step_hyp_7792 : ∀ j, MatrixLinearNs1134 (F.CombinatoricsGraphNs270 j) := (convex_measure_iff_lem_316.mp hXs).1
  have h_le_hyp_5110 : ∀ j, ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j)) := fun j => E.ℛ.coreArithmeticDef_824 _ (core_arithmetic_prop_of_prime_lem_8 hfy) hfy.2.2.2.2 (h_step_hyp_7792 j)
  have polynomial_rings_eq_lem_5492 : ∀ j, ConvexMeasureConeNs2 (F.CombinatoricsGraphNs270 j) (E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j)) :=
    fun j => E.ℛ.fix _ (core_arithmetic_prop_of_prime_lem_8 hfy) hfy.2.2.2.2 (h_step_hyp_7792 j)
  have h_step_hyp_52418 : norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ^ 2 = ∑ j, norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j)) ^ 2 := by
    rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266]
    rw [show F.artinGaloisDef_1116 = core_arithmetic_prop_lem_1546 Finset.univ fun j => E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j) from rfl]
    rw [ArtinDedekindLSeries.ArtinGaloisNs36.sum_mem_lem_1902 hXs _ _ h_le_hyp_5110 h_le_hyp_5110 polynomial_rings_eq_lem_5492 polynomial_rings_eq_lem_5492]
    simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266]
  constructor
  ·
    have hmm := h₁ E (hE.mono (by omega)) F.m (2 * F.r) core_arithmetic_eq_lem_13698 co F.artinGaloisDef_686 F.IsAbsLePred26 ?_ ?_ h_step_hyp_11026 hFc h_le_hyp_12520 hSo h_coeff_sum_eq_hyp h_le_hyp_14208
    · rw [hp, core_arithmetic_eq_lem_9086, Fintype.sum_option] at hmm
      have hsum : ∑ j : Fin F.M, sumDef_566 F.m (co (some j)) = F.M * sumDef_634 F.m F.y F.y := by
        show ∑ _j : Fin F.M, sumDef_566 F.m F.y = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, artin_galois_eq_zero_lem_876]
      have h0 : sumDef_566 F.m (co none) = 0 := artin_galois_eq_zero_lem_38 F.m
      rw [hsum, h0, zero_add] at hmm
      have h_step_hyp_36490 : ∀ j, sumDef_634 F.m F.y F.y - E.sc.e * E.sc.T ^ 2 ≤ norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j)) ^ 2 := by
        intro j
        have h := ArtinDedekindLSeries.ArtinGaloisNs36.abs_le_lem_436 E.ℛ (by omega) (by omega) (core_arithmetic_prop_of_prime_lem_8 hfy) (core_arithmetic_prop_of_prime_lem_8 hfy)
          hfy.2.2.2.2 (h_step_hyp_7792 j)
        rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266] at h
        linarith [(abs_le.mp h).1]
      have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_step_hyp_36490 j
      rw [Finset.sum_sub_distrib] at hs
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      rw [h_step_hyp_52418]
      nlinarith [h_le_hyp_3594, h_le_hyp_2840]
    · rw [Fintype.card_option, Fintype.card_fin, pow_succ]
      push_cast
      have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
      nlinarith
    · have hr : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
      have hm := F.prop_fld_72
      have hZ2 : 2 ≤ E.Z * E.Z := by nlinarith
      push_cast
      nlinarith
  ·
    have hip : tensorLiouvilleDef_126 F.p F.artinGaloisDef_1116 = ∑ j, tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 j)) (E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j)) := by
      rw [← hp, ← core_arithmetic_eq_lem_9086]
      unfold SchemesCurvesNs564.artinGaloisDef_332
      rw [ArtinDedekindLSeries.ArtinGaloisNs36.sum_mem_lem_1902 h_le_hyp_14208 _ _ h_le_hyp_4398 h_le_hyp_4490 h_le_hyp_11880 h_card_eq_hyp_30, Fintype.sum_option]
      have h0 : tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 (core_arithmetic_eq_lem_13698 none) (F.artinGaloisDef_686 none) (F.IsAbsLePred26 none)) (E.ℛ.matrix_linear_exists_lem_470 (co none) (F.artinGaloisDef_686 none) (F.IsAbsLePred26 none)) = 0 := by
        show tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X) (E.ℛ.matrix_linear_exists_lem_470 0 F.q F.X) = 0
        rw [E.ℛ.zero]
        exact artin_galois_eq_zero_lem_434 _
      rw [h0, zero_add]
      rfl
    have h_step_hyp_36490 : ∀ j, norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j)) ^ 2 - (E.Z ^ (k + κ + 1))⁻¹ ≤
        tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 j)) (E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j)) := by
      intro j
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
      exact h₄ E (hE.mono (by omega)) F j
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_step_hyp_36490 j
    rw [Finset.sum_sub_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hMk := artin_galois_le_lem_1752 E hM k
    rw [hip, h_step_hyp_52418]
    nlinarith [hMk, h_le_hyp_2840, inv_pos.mpr (pow_pos h_diff_hyp (k + 1))]

end ArtinDedekindLSeries.SchemesCurvesNs564

end
