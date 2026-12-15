module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart4
public import Proofs.ArtinGalois.SchemesCurvesNs564WittSubspaceLePart2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart8
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart6
public import Proofs.ArtinGalois.ArtinGaloisNs2494ArtinGaloisIff
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLt
public import Proofs.ArtinGalois.SchemesCurvesNs564CoreArithmeticLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open ArtinGaloisNs488 ArtinGaloisNs3050

theorem artin_galois_le_lem_1412 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.Y (E.artinGaloisDef_548 F.p) - E.S.b F.artinGaloisDef_1116 (E.artinGaloisDef_548 F.p) ≤
        E.S.b F.artinGaloisDef_632 (E.artinGaloisDef_548 (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X)) + E.g.β * (E.Z ^ k)⁻¹ := by
  exact artin_galois_le_lem_3050

set_option maxHeartbeats 800000 in
theorem sqrt_le_lem_126 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050,
    E.Z ^ (2 * k + 20) ≤ F.M → (F.M : ℝ) ≤ E.Z ^ (2 * k + 21) →
      E.S.b F.artinGaloisDef_632 (E.S.nu_2 (E.prodDef_2 F.σ F.r F.X)) -
          (Real.sqrt E.N₁)⁻¹ * norm_integral_eq_of_measurable_lem F.artinGaloisDef_632 * norm_integral_eq_of_measurable_lem (E.prodDef_2 F.σ F.r F.X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.artinGaloisDef_632 (E.artinGaloisDef_548 (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X)) := by
  intro k
  obtain ⟨c1, h1⟩ := artin_galois_le_lem_1412 hH (2 * k + 21) (k + 3)
  obtain ⟨c2, h2⟩ := artin_galois_le_lem_1548 hH (2 * k + 21) (k + 3)
  obtain ⟨matrix_linear_eq_lem_12938, h3⟩ := artin_galois_le_lem_214 hH (2 * k + 21) (k + 3)
  obtain ⟨combinatoricsGraphDef_634, h4⟩ := core_arithmetic_nonempty_lem hH (k + 3)
  obtain ⟨combinatoricsGraphDef_290, h5⟩ := artin_galois_eq_zero_lem_806 hH (2 * k + 21) (3 * k + 26)
  obtain ⟨matrix_linear_prop_lem_1058, h_dvd_hyp_98⟩ := artin_galois_le_lem_1406 hH (2 * k + 21) (2 * k + 18)
  obtain ⟨matrix_linear_eq_lem_12148, h_eq_hyp_32⟩ := ArtinGaloisNs954.artin_galois_prop_lem_772 (L := L)
  obtain ⟨matrix_linear_le_lem_1420, h_step_hyp_48100⟩ := artin_galois_le_lem_2974 (L := L)
  obtain ⟨core_arithmetic_eq_lem_17624, h_step_hyp_13094⟩ := card_le_lem_878 (L := L) (2 * k + 21)
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + matrix_linear_prop_lem_1058 + matrix_linear_eq_lem_12148 + matrix_linear_le_lem_1420 + core_arithmetic_eq_lem_17624, fun E hE F hM1 hM2 => ?_⟩
  have hO : ∀ c', c' ≤ c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + matrix_linear_prop_lem_1058 + matrix_linear_eq_lem_12148 + matrix_linear_le_lem_1420 + core_arithmetic_eq_lem_17624 → E.ConvexMeasureSitesNs2 c' := fun c' h => hE.mono h
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have h_step_hyp_16092 : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := h_step_hyp_16092.ne'
  have h_lt_hyp_1880 : ∀ n : ℕ, 0 < E.Z ^ n := fun n => pow_pos h_step_hyp_16092 n
  have h_step_hyp_14122 : ∀ n : ℕ, 0 < (E.Z ^ n)⁻¹ := fun n => inv_pos.2 (h_lt_hyp_1880 n)
  have hβ : 0 < E.g.β := E.g.val_fld_5168
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ h_step_hyp_16092).le
  have he0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := (mul_pos hβ (h_step_hyp_14122 k)).le
  have prop_fld_1538 : (0 : ℝ) < F.M := by have := F.convex_measure_le_lem_1730; positivity
  have h_eq_hyp_3132 : (F.M : ℝ) ≤ E.Z ^ (2 * k + 21) := hM2
  obtain ⟨hX, hXs, -⟩ := (convex_measure_iff_lem_102 (E := F.X) (E' := fun ω k => F.CombinatoricsGraphNs270 k ω)).1 F.deriv_norm_eventually_lem
  obtain ⟨h_step_hyp_7792, -⟩ := (convex_measure_iff_lem_316 (E := F.CombinatoricsGraphNs270)).1 hXs
  obtain ⟨polynomial_rings_eq_lem_7266, h_step_hyp_52384, -, -, linear_recurrence_eq_zero_of_submodule_matrix_lem_4⟩ := h_eq_hyp_32 E (hO matrix_linear_eq_lem_12148 (by omega)) F
  have h_step_hyp_50516 : norm_integral_eq_of_measurable_lem F.artinGaloisDef_632 ≤ E.Z :=
    ArtinGaloisNs488.combinatorics_graph_le_lem_3158 (convex_measure_eq_zero_lem_728 _) h_step_hyp_16092.le (h_step_hyp_48100 E (hO matrix_linear_le_lem_1420 (by omega)) F.m F.q F.y F.X polynomial_rings_eq_lem_7266 hX)
  have h_le_hyp_14464 : F.combinatoricsGraphDef_36 ^ 2 ≤ E.Z ^ 2 := h_step_hyp_48100 E (hO matrix_linear_le_lem_1420 (by omega)) F.m F.q F.c F.X linear_recurrence_eq_zero_of_submodule_matrix_lem_4 hX
  have core_arithmetic_eq_lem_9086 : norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ≤ E.Z ^ (2 * k + 22) := by
    have h := h_step_hyp_13094 E (hO core_arithmetic_eq_lem_17624 (by omega)) (ν := Fin F.M) F.m (fun _ => F.y) (fun _ => F.q₁) F.CombinatoricsGraphNs270
      (by simpa using h_eq_hyp_3132) (fun _ => h_step_hyp_52384) h_step_hyp_7792
    rw [show 2 * k + 21 + 1 = 2 * k + 22 by ring] at h
    exact h
  obtain ⟨hD, h_step_hyp_57996⟩ := h5 E (hO combinatoricsGraphDef_290 (by omega)) F h_eq_hyp_3132
  have hV : ((E.Z ^ (k + 9))⁻¹) ^ 2 = (E.Z ^ (2 * k + 18))⁻¹ := by rw [inv_pow, ← pow_mul]; ring_nf
  have hZ2 : E.Z ^ 2 * (E.Z ^ (2 * k + 20))⁻¹ = (E.Z ^ (2 * k + 18))⁻¹ := by
    rw [show E.Z ^ (2 * k + 20) = E.Z ^ (2 * k + 18) * E.Z ^ 2 by ring]; field_simp
  have h_le_hyp_3152 : F.combinatoricsGraphDef_36 ^ 2 / F.M ≤ (E.Z ^ (2 * k + 18))⁻¹ := by
    rw [div_eq_mul_inv, ← hZ2]
    exact mul_le_mul h_le_hyp_14464 (inv_anti₀ (h_lt_hyp_1880 _) hM1) (inv_nonneg.2 prop_fld_1538.le) (sq_nonneg _)
  have h_le_hyp_3122 := h_dvd_hyp_98 E (hO matrix_linear_prop_lem_1058 (by omega)) F h_eq_hyp_3132
  have prop_fld_2190 : norm_integral_eq_of_measurable_lem F.CoreArithmeticNs782 ≤ 2 * (E.Z ^ (k + 9))⁻¹ := by
    refine ArtinGaloisNs488.combinatorics_graph_le_lem_3158 (convex_measure_eq_zero_lem_728 _) (mul_pos two_pos (h_step_hyp_14122 _)).le ?_
    rw [mul_pow, hV]
    nlinarith [h_step_hyp_14122 (2 * k + 18)]
  have h_le_hyp_3348 : (E.A : ℝ) * norm_integral_eq_of_measurable_lem F.CoreArithmeticNs782 ≤ E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
    calc (E.A : ℝ) * norm_integral_eq_of_measurable_lem F.CoreArithmeticNs782 ≤ (E.g.β * E.Z) * (2 * (E.Z ^ (k + 9))⁻¹) := by
          rw [hA]; exact mul_le_mul_of_nonneg_left prop_fld_2190 (mul_pos hβ h_step_hyp_16092).le
      _ = E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
          rw [show E.Z ^ (k + 9) = E.Z ^ k * E.Z ^ 8 * E.Z by ring]; field_simp <;> ring
  have h_mvpoly_poly_eq_hyp_2 : E.g.β * (E.Z ^ (k + 3))⁻¹ = E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹ := by
    rw [show E.Z ^ (k + 3) = E.Z ^ k * E.Z ^ 3 by ring, mul_inv]; ring
  have h_le_hyp_6564 : E.g.β * (E.Z ^ (3 * k + 26))⁻¹ = E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ (2 * k + 26))⁻¹ := by
    rw [show E.Z ^ (3 * k + 26) = E.Z ^ k * E.Z ^ (2 * k + 26) by ring, mul_inv]; ring
  rw [h_le_hyp_6564] at hD
  have h_step_hyp_16540 : dist F.IsPolynomialRingsExistsPred102 (E.artinGaloisDef_548 F.p) ≤
      E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ (2 * k + 26))⁻¹ + E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
    have h := dist_triangle F.IsPolynomialRingsExistsPred102 F.x' (E.artinGaloisDef_548 F.p)
    have h' := F.artin_galois_le_lem_2038
    linarith
  have h_step_hyp_16472 : E.S.convex_measure_eq_lem_7024 (E.artinGaloisDef_548 F.p) = 0 := artin_galois_eq_zero_lem_412 _
  have h_step_hyp_19576 : E.S.convex_measure_eq_lem_7024 F.x' = 0 := artin_galois_eq_zero_lem_412 _
  have h_step_hyp_43514 : E.S.convex_measure_eq_lem_7024 (E.artinGaloisDef_548 (E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q F.X)) = 0 := artin_galois_eq_zero_lem_412 _
  have h_step_hyp_25832 : E.S.convex_measure_eq_lem_7024 (E.S.nu_2 (E.prodDef_2 F.σ F.r F.X)) = 0 :=
    (E.S.norm_iff_lem.abs_eq_zero_lem_218 (E.prodDef_2 F.σ F.r F.X) (E.prodDef_2 F.σ F.r F.X)).2.1
  have matrix_linear_exists_lem_288 : dist (E.artinGaloisDef_548 (E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q F.X)) (E.S.nu_2 (E.prodDef_2 F.σ F.r F.X)) ≤
      (Real.sqrt E.N₁)⁻¹ * norm_integral_eq_of_measurable_lem (E.prodDef_2 F.σ F.r F.X) + E.g.β * (E.Z ^ (k + 3))⁻¹ :=
    h4 E (hO combinatoricsGraphDef_634 (by omega)) F.m F.r F.q F.σ F.X F.prop_fld_1336 F.r_le F.prop_fld_72 F.m_le_n F.val_fld_1466 F.prop_fld_866 F.prop_fld_2094
      F.prop_fld_1204 F.prop_fld_1526 F.adm F.side F.core_arithmetic_eq_lem_5852 hX
  have ha := (le_abs_self _).trans (ArtinGaloisNs488.core_arithmetic_le_lem_1526 F.artinGaloisDef_632 h_step_hyp_25832 h_step_hyp_43514)
  have PolynomialRingsNs244 : norm_integral_eq_of_measurable_lem F.artinGaloisDef_632 * dist (E.S.nu_2 (E.prodDef_2 F.σ F.r F.X)) (E.artinGaloisDef_548 (E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q F.X)) ≤
      norm_integral_eq_of_measurable_lem F.artinGaloisDef_632 * ((Real.sqrt E.N₁)⁻¹ * norm_integral_eq_of_measurable_lem (E.prodDef_2 F.σ F.r F.X) + E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) := by
    rw [← h_mvpoly_poly_eq_hyp_2, dist_comm]; exact mul_le_mul_of_nonneg_left matrix_linear_exists_lem_288 (convex_measure_eq_zero_lem_728 _)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ j, E.S.b F.artinGaloisDef_632 (E.artinGaloisDef_548 (E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q F.X)) + (E.A : ℝ) * norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ^ 2 -
      E.g.β * (E.Z ^ (k + 3))⁻¹ ≤ E.S.b F.Y (F.artinGaloisDef_1474 j) := fun j => h2 E (hO c2 (by omega)) F h_eq_hyp_3132 j
  haveI : Nonempty E.S.norm_iff_lem.T.toConvexMeasureNs1682.X := ⟨E.S.nu_2 0⟩
  have hw1 : ∑ _j : Fin F.M, ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ prop_fld_1538.ne'
  have matrix_eq_zero_lem_168 := Local2.CoreArithmeticNs1982.sum_le_lem_72 E.S.norm_iff_lem F.Y Finset.univ
    (fun _ => ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹) F.artinGaloisDef_1474 (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) hw1
  have hb : E.S.b F.artinGaloisDef_632 (E.artinGaloisDef_548 (E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q F.X)) + (E.A : ℝ) * norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ^ 2 -
      E.g.β * (E.Z ^ (k + 3))⁻¹ ≤ E.S.b F.Y F.IsPolynomialRingsExistsPred102 := by
    refine le_trans ?_ matrix_eq_zero_lem_168
    calc _ = ∑ _j : Fin F.M, ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹ *
          (E.S.b F.artinGaloisDef_632 (E.artinGaloisDef_548 (E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q F.X)) + (E.A : ℝ) * norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ^ 2 -
            E.g.β * (E.Z ^ (k + 3))⁻¹) := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (polynomial_rings_le_of_mvpoly_poly_lem_152 j) (inv_nonneg.2 (Nat.cast_nonneg _))
  have hc3 := (le_abs_self _).trans (F.abs_le_lem_590 h_step_hyp_57996 h_step_hyp_16472)
  have h_eq_hyp_7690 := (le_abs_self _).trans (ArtinGaloisNs488.core_arithmetic_le_lem_1526 F.artinGaloisDef_1116 h_step_hyp_57996 h_step_hyp_19576)
  have h_le_hyp_5278 := h3 E (hO matrix_linear_eq_lem_12938 (by omega)) F h_eq_hyp_3132
  have h_eq_hyp_2570 := h1 E (hO c1 (by omega)) F h_eq_hyp_3132
  have CoreArithmeticNs1156 : norm_integral_eq_of_measurable_lem F.artinGaloisDef_632 * (E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) ≤ E.Z * (E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) :=
    mul_le_mul_of_nonneg_right h_step_hyp_50516 (mul_nonneg he0 (h_step_hyp_14122 3).le)
  have BinaryPolynomial := mul_le_mul h_step_hyp_50516 h_step_hyp_16540 dist_nonneg h_step_hyp_16092.le
  have MatrixLinearNs1854 := mul_le_mul core_arithmetic_eq_lem_9086 hD dist_nonneg (h_lt_hyp_1880 _).le
  have n1 : E.Z * (E.Z ^ 3)⁻¹ = (E.Z ^ 2)⁻¹ := by field_simp <;> ring
  have polynomial_rings_not_lem_24 : E.Z * (E.Z ^ (2 * k + 26))⁻¹ ≤ (E.Z ^ 2)⁻¹ :=
    (mul_le_mul_of_nonneg_left (ArtinGaloisNs488.artin_galois_le_lem_4 val_fld_588 (by omega : 3 ≤ 2 * k + 26)) h_step_hyp_16092.le).trans n1.le
  have convexMeasureDef_106 : E.Z * (E.Z ^ 8)⁻¹ ≤ (E.Z ^ 2)⁻¹ :=
    (mul_le_mul_of_nonneg_left (ArtinGaloisNs488.artin_galois_le_lem_4 val_fld_588 (by norm_num : 3 ≤ 8)) h_step_hyp_16092.le).trans n1.le
  have polynomial_rings_le_lem_1608 : E.Z ^ (2 * k + 22) * (E.Z ^ (2 * k + 26))⁻¹ ≤ (E.Z ^ 2)⁻¹ := by
    rw [show E.Z ^ (2 * k + 26) = E.Z ^ (2 * k + 22) * E.Z ^ 4 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (h_lt_hyp_1880 _).ne', one_mul]
    exact ArtinGaloisNs488.artin_galois_le_lem_4 val_fld_588 (by norm_num)
  have polynomial_rings_le_lem_1756 : (E.Z ^ 3)⁻¹ ≤ (E.Z ^ 2)⁻¹ := ArtinGaloisNs488.artin_galois_le_lem_4 val_fld_588 (by norm_num)
  have h_le_hyp_11532 : (E.Z ^ 2)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
  have CoreArithmeticNs1878 := mul_le_mul_of_nonneg_left n1.le he0
  have IsValProdExistsPred := mul_le_mul_of_nonneg_left polynomial_rings_not_lem_24 he0
  have CoreArithmeticNs3668 := mul_le_mul_of_nonneg_left convexMeasureDef_106 he0
  have CoreArithmeticNs1234 := mul_le_mul_of_nonneg_left polynomial_rings_le_lem_1608 he0
  have MatrixLinearNs2578 := mul_le_mul_of_nonneg_left polynomial_rings_le_lem_1756 he0
  have PolynomialRingsNs220 := mul_le_mul_of_nonneg_left h_le_hyp_11532 he0
  linarith [ha, hb, hc3, h_eq_hyp_7690, h_le_hyp_5278, h_eq_hyp_2570, PolynomialRingsNs244, BinaryPolynomial, MatrixLinearNs1854, CoreArithmeticNs1156, CoreArithmeticNs1878, IsValProdExistsPred, CoreArithmeticNs3668, CoreArithmeticNs1234, MatrixLinearNs2578, PolynomialRingsNs220, h_mvpoly_poly_eq_hyp_2]

end ArtinDedekindLSeries.SchemesCurvesNs564

end
