module

public import Proofs.ArtinGalois.SchemesCurvesNs564WittSubspaceLePart2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart8
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.CoreArithmetic.CoreArithmeticNs1982CoreArithmetic992
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart11
public import Proofs.ArtinGalois.ArtinGaloisNs954ArtinGaloisLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs488

theorem core_arithmetic_le_lem_1526 {E : SchemesCurvesNs564 L} (y : E.w.W.M.F) {n n' : E.S.X} (hn : E.S.convex_measure_eq_lem_7024 n = 0) (hn' : E.S.convex_measure_eq_lem_7024 n' = 0) :
    |E.S.b y n - E.S.b y n'| ≤ norm_integral_eq_of_measurable_lem y * dist n n' := by
  have hz : ((0 : ℝ≥0) • y) = 0 := by
    have h := convex_measure_eq_lem_6884 (0 : ℝ≥0) y
    rw [NNReal.coe_zero, zero_mul] at h
    have h' : dist ((0 : ℝ≥0) • y) 0 = 0 := h
    exact dist_eq_zero.1 h'
  have hb : ∀ m : E.S.X, E.S.b ((0 : ℝ≥0) • y) m = 0 := fun m => by
    have h := E.S.norm_iff_lem.convex_measure_eq_lem_1024 (0 : ℝ≥0) 0 y m
    rw [FilteredRingGrading.convex_measure_eq_lem_2798, NNReal.coe_zero, zero_mul] at h
    exact h
  have h := (E.S.norm_iff_lem.abs_eq_zero_lem_218 y ((0 : ℝ≥0) • y)).2.2.2.2 n n' hn hn'
  have h2 : dist y.matrix_linear_eq_lem_3254 ((0 : ℝ≥0) • y).matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem y := by
    refine (FilteredRingGrading.abs_le_lem_1176 E.S.norm_iff_lem.convex_measure_eq_lem_1214 _ _).trans (le_of_eq ?_)
    rw [hz]; rfl
  calc |E.S.b y n - E.S.b y n'|
        = |(E.S.b y n - E.S.b ((0 : ℝ≥0) • y) n) - (E.S.b y n' - E.S.b ((0 : ℝ≥0) • y) n')| := by
          rw [hb n, hb n', sub_zero, sub_zero]
    _ ≤ dist y.matrix_linear_eq_lem_3254 ((0 : ℝ≥0) • y).matrix_linear_eq_lem_3254 * dist n n' := h
    _ ≤ norm_integral_eq_of_measurable_lem y * dist n n' := mul_le_mul_of_nonneg_right h2 dist_nonneg

theorem matrix_linear_le_lem_668 {E : SchemesCurvesNs564 L} (w : E.w.W.M.F) : norm_integral_eq_of_measurable_lem w.matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem w := by
  have h2 := FilteredRingGrading.convex_measure_eq_lem_4926 (by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact E.w.W.mass) w
  have h3 := convex_measure_eq_zero_lem_728 w.matrix_linear_eq_lem_3254
  have h4 := convex_measure_eq_zero_lem_728 w
  nlinarith [sq_nonneg w.integrable_integral_eq_of_tendsto_lem]

theorem artin_galois_le_lem_4 {Z : ℝ} (IsConvexMeasureExistsPred82 : 1 ≤ Z) {a b : ℕ} (h : a ≤ b) : (Z ^ b)⁻¹ ≤ (Z ^ a)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ IsConvexMeasureExistsPred82 h)

theorem combinatorics_graph_le_lem_3158 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

open ArtinGaloisNs3050 in
theorem artin_galois_eq_zero_lem_806 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ K : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050,
    (F.M : ℝ) ≤ E.Z ^ κ → dist F.IsPolynomialRingsExistsPred102 F.x' ≤ E.g.β * (E.Z ^ K)⁻¹ ∧ E.S.convex_measure_eq_lem_7024 F.IsPolynomialRingsExistsPred102 = 0 := by
  intro κ K
  obtain ⟨combinatoricsGraphDef_290, h5⟩ := artin_galois_le_lem_3212 hH κ (2 * K + 3)
  obtain ⟨polynomial_rings_prop_lem_1164, core_arithmetic_eq_lem_23628⟩ := sum_eq_zero_lem_170 hH (κ + 2) (2 * K + 3)
  obtain ⟨matrix_linear_prop_lem_1382, h7⟩ := artin_galois_le_lem_82 hH κ (2 * K + 3)
  obtain ⟨matrix_linear_prop_lem_1058, h_dvd_hyp_98⟩ := artin_galois_le_lem_1406 hH κ (2 * K + 3)
  obtain ⟨matrix_linear_eq_lem_12148, h_eq_hyp_32⟩ := ArtinGaloisNs954.artin_galois_prop_lem_772 (L := L)
  obtain ⟨matrix_linear_le_lem_1420, h_step_hyp_48100⟩ := artin_galois_le_lem_2974 (L := L)
  obtain ⟨core_arithmetic_eq_lem_17624, h_step_hyp_13094⟩ := card_le_lem_878 (L := L) κ
  refine ⟨combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164 + matrix_linear_prop_lem_1382 + matrix_linear_prop_lem_1058 + matrix_linear_eq_lem_12148 + matrix_linear_le_lem_1420 + core_arithmetic_eq_lem_17624, fun E hE F h_eq_hyp_3132 => ?_⟩
  have hO : ∀ c', c' ≤ combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164 + matrix_linear_prop_lem_1382 + matrix_linear_prop_lem_1058 + matrix_linear_eq_lem_12148 + matrix_linear_le_lem_1420 + core_arithmetic_eq_lem_17624 → E.ConvexMeasureSitesNs2 c' := fun c' h => hE.mono h
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have h_step_hyp_16092 : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := h_step_hyp_16092.ne'
  have h_lt_hyp_1880 : ∀ n : ℕ, 0 < E.Z ^ n := fun n => pow_pos h_step_hyp_16092 n
  have hβ : 0 < E.g.β := E.g.val_fld_5168
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ h_step_hyp_16092).le
  have h_le_hyp_13224 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.convex_measure_le_lem_1730
  have h_le_hyp_11784 : (F.M : ℝ) ≤ E.Z ^ (κ + 2) := h_eq_hyp_3132.trans (pow_le_pow_right₀ val_fld_588 (by omega))
  obtain ⟨hX, hXs, -⟩ := (convex_measure_iff_lem_102 (E := F.X) (E' := fun ω k => F.CombinatoricsGraphNs270 k ω)).1 F.deriv_norm_eventually_lem
  obtain ⟨h_step_hyp_7792, -⟩ := (convex_measure_iff_lem_316 (E := F.CombinatoricsGraphNs270)).1 hXs
  obtain ⟨-, -, matrix_linear_eq_lem_11058, h_step_hyp_33214, linear_recurrence_eq_zero_of_submodule_matrix_lem_4⟩ := h_eq_hyp_32 E (hO matrix_linear_eq_lem_12148 (by omega)) F
  have h_step_hyp_7972 : norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X) ≤ E.Z :=
    combinatorics_graph_le_lem_3158 (convex_measure_eq_zero_lem_728 _) h_step_hyp_16092.le (h_step_hyp_48100 E (hO matrix_linear_le_lem_1420 (by omega)) F.m F.q F.mvpolyPolyDef_720 F.X matrix_linear_eq_lem_11058 hX)
  have h_le_hyp_14464 : F.combinatoricsGraphDef_36 ^ 2 ≤ E.Z ^ 2 := h_step_hyp_48100 E (hO matrix_linear_le_lem_1420 (by omega)) F.m F.q F.c F.X linear_recurrence_eq_zero_of_submodule_matrix_lem_4 hX
  have hsS : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun j => E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 j)) ≤ E.Z ^ (κ + 1) :=
    h_step_hyp_13094 E (hO core_arithmetic_eq_lem_17624 (by omega)) (ν := Fin F.M) F.m (fun _ => F.s) (fun _ => F.q₁) F.CombinatoricsGraphNs270
      (by simpa using h_eq_hyp_3132) (fun _ => h_step_hyp_33214) h_step_hyp_7792
  have hδ : 0 < (E.Z ^ (2 * K + 3))⁻¹ := inv_pos.2 (h_lt_hyp_1880 _)
  have hδ1 : (E.Z ^ (2 * K + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_588)
  have hρ : F.artinGaloisDef_302 ≤ F.combinatoricsGraphDef_36 ^ 2 := by
    have h0 : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
    show F.combinatoricsGraphDef_36 ^ 2 * (1 - (F.M : ℝ)⁻¹) ≤ F.combinatoricsGraphDef_36 ^ 2
    nlinarith [mul_nonneg (sq_nonneg F.combinatoricsGraphDef_36) h0]
  have h_step_hyp_21444 : ∀ j, dist (F.coreArithmeticDef_926 j) F.CoreArithmeticNs782 ^ 2 ≤ F.artinGaloisDef_302 + (E.Z ^ (2 * K + 3))⁻¹ :=
    fun j => h7 E (hO matrix_linear_prop_lem_1382 (by omega)) F h_eq_hyp_3132 j
  have hc : ∀ j, dist (F.coreArithmeticDef_926 j) F.CoreArithmeticNs782 ≤ Real.sqrt (F.artinGaloisDef_302 + (E.Z ^ (2 * K + 3))⁻¹) :=
    fun j => (le_abs_self _).trans (Real.abs_le_sqrt (h_step_hyp_21444 j))
  have h_le_hyp_3122 : norm_integral_eq_of_measurable_lem F.CoreArithmeticNs782 ^ 2 ≤ F.combinatoricsGraphDef_36 ^ 2 / F.M + (E.Z ^ (2 * K + 3))⁻¹ := h_dvd_hyp_98 E (hO matrix_linear_prop_lem_1058 (by omega)) F h_eq_hyp_3132
  have h_le_hyp_3152 : F.combinatoricsGraphDef_36 ^ 2 / F.M ≤ E.Z ^ 2 := (div_le_self (sq_nonneg _) h_le_hyp_13224).trans h_le_hyp_14464
  have h_le_hyp_1914 : norm_integral_eq_of_measurable_lem F.CoreArithmeticNs782 ≤ E.Z + 1 := combinatorics_graph_le_lem_3158 (convex_measure_eq_zero_lem_728 _) (by linarith) (by nlinarith)
  have h_step_hyp_24978 : ∀ j, dist (F.coreArithmeticDef_926 j) F.CoreArithmeticNs782 ≤ E.Z + 1 := fun j =>
    combinatorics_graph_le_lem_3158 dist_nonneg (by linarith) (by nlinarith [h_step_hyp_21444 j])
  have hxo : ∀ j, dist (F.artinGaloisDef_1474 j) Chain2.o ≤ E.A * E.Z ^ (κ + 2) := fun j => by
    have hb1 : norm_integral_eq_of_measurable_lem (F.p ⊞₂ F.coreArithmeticDef_926 j) ≤ norm_integral_eq_of_measurable_lem F.p + norm_integral_eq_of_measurable_lem (F.coreArithmeticDef_926 j) := by
      have h := convex_measure_eq_lem_7224 F.p (F.coreArithmeticDef_926 j) 0 0
      rw [convex_measure_eq_lem_2852] at h
      exact h
    have hp : norm_integral_eq_of_measurable_lem F.p ≤ norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X) + norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun j => E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 j)) := by
      have h := convex_measure_eq_lem_7224 (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X) (core_arithmetic_prop_lem_1546 Finset.univ fun j => E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 j)) 0 0
      rw [convex_measure_eq_lem_2852] at h
      exact h
    have h_eq_hyp_9468 : norm_integral_eq_of_measurable_lem (F.coreArithmeticDef_926 j) ≤ dist (F.coreArithmeticDef_926 j) F.CoreArithmeticNs782 + norm_integral_eq_of_measurable_lem F.CoreArithmeticNs782 := dist_triangle _ _ _
    have deriv_coeff_nat_deg_le_lem_6 : E.Z ≤ E.Z ^ (κ + 1) := le_self_pow₀ val_fld_588 (by omega)
    have hpow2 : E.Z ^ (κ + 2) = E.Z * E.Z ^ (κ + 1) := by ring
    have hw : norm_integral_eq_of_measurable_lem (F.p ⊞₂ F.coreArithmeticDef_926 j) ≤ E.Z ^ (κ + 2) := by
      rw [hpow2]
      nlinarith [h_step_hyp_24978 j, mul_le_mul_of_nonneg_right IsConvexMeasureExistsPred82 (h_lt_hyp_1880 (κ + 1)).le]
    calc dist (F.artinGaloisDef_1474 j) Chain2.o = norm_integral_eq_of_measurable_lem (E.A • (F.p ⊞₂ F.coreArithmeticDef_926 j)).matrix_linear_eq_lem_3254 :=
          E.S.norm_iff_lem.abs_eq_zero_lem_38 (E.A • (F.p ⊞₂ F.coreArithmeticDef_926 j))
      _ = E.A * norm_integral_eq_of_measurable_lem (F.p ⊞₂ F.coreArithmeticDef_926 j).matrix_linear_eq_lem_3254 := by rw [FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884]
      _ ≤ E.A * norm_integral_eq_of_measurable_lem (F.p ⊞₂ F.coreArithmeticDef_926 j) := mul_le_mul_of_nonneg_left (matrix_linear_le_lem_668 _) E.A.2
      _ ≤ E.A * E.Z ^ (κ + 2) := mul_le_mul_of_nonneg_left hw E.A.2
  haveI : Nonempty E.S.norm_iff_lem.T.toConvexMeasureNs1682.X := ⟨E.S.nu_2 0⟩
  have hR : 0 ≤ (E.A : ℝ) * E.Z ^ (κ + 2) := mul_nonneg E.A.2 (h_lt_hyp_1880 _).le
  have hs : (Finset.univ : Finset (Fin F.M)).Nonempty := ⟨⟨0, F.convex_measure_le_lem_1730⟩, Finset.mem_univ _⟩
  have hxK : ∀ j, F.artinGaloisDef_1474 j ∈ {n ∈ E.S.norm_iff_lem.B | E.S.norm_iff_lem.convex_measure_eq_lem_7024 n = 0} ∩
      Metric.closedBall Chain2.o ((E.A : ℝ) * E.Z ^ (κ + 2)) :=
    fun j => ⟨⟨E.S.norm_iff_lem.convex_measure_eq_zero_lem_1016 _, artin_galois_eq_zero_lem_412 _⟩, Metric.mem_closedBall.2 (hxo j)⟩
  have hKc := E.S.norm_iff_lem.abs_eq_zero_lem_220.convex_measure_eq_lem_2 (Local2.CoreArithmeticNs1982.core_arithmetic_prop_lem_992 Chain2.o hR)
    ⟨F.artinGaloisDef_1474 ⟨0, F.convex_measure_le_lem_1730⟩, hxK _⟩
  have h_step_hyp_40868 := Local2.CoreArithmeticNs1982.core_arithmetic_mem_lem_1178 hKc hs (fun j _ => hxK j)
  have h_step_hyp_57996 : E.S.convex_measure_eq_lem_7024 F.IsPolynomialRingsExistsPred102 = 0 := h_step_hyp_40868.1.2
  have h_le_hyp_10794 : dist F.IsPolynomialRingsExistsPred102 Chain2.o ≤ E.A * E.Z ^ (κ + 2) := Metric.mem_closedBall.1 h_step_hyp_40868.2
  have h_step_hyp_34224 := core_arithmetic_eq_lem_23628 E (hO polynomial_rings_prop_lem_1164 (by omega)) F h_le_hyp_11784 F.IsPolynomialRingsExistsPred102 h_step_hyp_57996 h_le_hyp_10794
  have h_eq_hyp_8354 : ∑ j, (E.S.b (F.coreArithmeticDef_926 j) F.IsPolynomialRingsExistsPred102 - E.S.b F.CoreArithmeticNs782 F.IsPolynomialRingsExistsPred102) ≤
      (F.M : ℝ) * (E.g.β * (E.Z ^ (2 * K + 3))⁻¹) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, F.artin_galois_eq_lem_7436 F.IsPolynomialRingsExistsPred102,
      ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have h_le_hyp_7222 : 0 ≤ E.g.β * (E.Z ^ (2 * K + 3))⁻¹ := (mul_pos hβ hδ).le
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_13224 h_le_hyp_7222]
  have h_le_hyp_14286 : ∀ j, (E.A : ℝ) * F.artinGaloisDef_302 - E.g.β * (E.Z ^ (2 * K + 3))⁻¹ ≤
      E.S.b (F.coreArithmeticDef_926 j) (F.artinGaloisDef_1474 j) - E.S.b F.CoreArithmeticNs782 (F.artinGaloisDef_1474 j) := fun j => h5 E (hO combinatoricsGraphDef_290 (by omega)) F h_eq_hyp_3132 j
  have val_fld_5152 := F.artin_galois_le_of_sqrt_sum_lem hδ (mul_pos hβ hδ).le hc h_eq_hyp_8354 h_le_hyp_14286
  have hW : (E.Z ^ (2 * K + 3))⁻¹ * E.Z ^ 3 = ((E.Z ^ K)⁻¹) ^ 2 := by
    rw [show 2 * K + 3 = K * 2 + 3 by ring, pow_add, pow_mul]
    field_simp
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : 3 * E.Z ^ 2 + 4 * E.Z ≤ E.Z ^ 3 := by nlinarith
  refine ⟨combinatorics_graph_le_lem_3158 dist_nonneg (mul_pos hβ (inv_pos.2 (h_lt_hyp_1880 K))).le (val_fld_5152.trans ?_), h_step_hyp_57996⟩
  calc 3 * (E.A : ℝ) ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ + 4 * E.A * (E.g.β * (E.Z ^ (2 * K + 3))⁻¹)
        = E.g.β ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ * (3 * E.Z ^ 2 + 4 * E.Z) := by rw [hA]; ring
    _ ≤ E.g.β ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ * E.Z ^ 3 :=
        mul_le_mul_of_nonneg_left matrix_linear_eq_of_mvpoly_poly_lem_444 (mul_nonneg (sq_nonneg _) hδ.le)
    _ = (E.g.β * (E.Z ^ K)⁻¹) ^ 2 := by rw [mul_assoc, hW]; ring

end ArtinGaloisNs488

end ArtinDedekindLSeries.SchemesCurvesNs564

end
