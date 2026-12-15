module

public import Proofs.ArtinGalois.SchemesCurvesNs564WittSubspaceLe
import Proofs.ArtinGalois.ArtinGaloisNs3072ArtinGaloisLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs360

def wt {M : ℕ} (j : Fin M) (a b : ℝ≥0) : Fin M → ℝ≥0 := fun i => if i = j then a else b

theorem artin_galois_le_lem_2994 {M : ℕ} (j : Fin M) {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) : wt j a b ≤ 1 := by
  intro i
  unfold wt
  split_ifs
  · exact ha
  · exact hb

theorem core_arithmetic_prop_lem_2660 {M : ℕ} (j : Fin M) : wt j 1 1 = 1 := by
  funext i
  simp [wt]

theorem polynomial_rings_eq_zero_lem_274 {M : ℕ} (j : Fin M) : wt j 1 0 = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h
    simp [wt]
  · simp [wt, h]

theorem sum_eq_lem_912 {M : ℕ} (j : Fin M) (a b a' b' : ℝ≥0) :
    ∑ i, (wt j a b i : ℝ) * wt j a' b' i = M * ((b : ℝ) * b') + ((a : ℝ) * a' - (b : ℝ) * b') := by
  have h : ∀ i, (wt j a b i : ℝ) * wt j a' b' i =
      (b : ℝ) * b' + if i = j then (a : ℝ) * a' - (b : ℝ) * b' else 0 := by
    intro i
    unfold wt
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]

theorem sum_eq_lem_824 {M : ℕ} (j : Fin M) (a b : ℝ≥0) :
    ∑ i, (wt j a b i : ℝ) ^ 2 = M * (b : ℝ) ^ 2 + ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) := by
  have h : ∀ i, (wt j a b i : ℝ) ^ 2 = (b : ℝ) ^ 2 + if i = j then (a : ℝ) ^ 2 - (b : ℝ) ^ 2 else 0 := by
    intro i
    unfold wt
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]

theorem combinatorics_graph_le_lem_3158 {d a : ℝ} (ha : 0 ≤ a) (h : d ^ 2 ≤ a ^ 2) : d ≤ a := by
  nlinarith

theorem artin_galois_le_lem_2128 {Z x : ℝ} (IsConvexMeasureExistsPred82 : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ (κ + 2)) (k : ℕ) :
    x * (Z ^ (k + κ + 2))⁻¹ ≤ (Z ^ k)⁻¹ := by
  have h_diff_hyp : 0 < Z := lt_of_lt_of_le one_pos IsConvexMeasureExistsPred82
  have h_le_hyp_4826 : Z ≠ 0 := h_diff_hyp.ne'
  calc x * (Z ^ (k + κ + 2))⁻¹ ≤ Z ^ (κ + 2) * (Z ^ (k + κ + 2))⁻¹ :=
        mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (pow_pos h_diff_hyp _).le)
    _ = (Z ^ k)⁻¹ := by
        rw [show Z ^ (k + κ + 2) = Z ^ k * Z ^ (κ + 2) by ring]
        field_simp

theorem artin_galois_le_lem_1904 {Z : ℝ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (κ : ℕ) : 6 * Z ^ κ ≤ Z ^ (κ + 2) := by
  have h_diff_hyp : 0 ≤ Z := by linarith
  have h_step_hyp_33202 : 6 ≤ Z * Z := by nlinarith
  calc 6 * Z ^ κ ≤ (Z * Z) * Z ^ κ := mul_le_mul_of_nonneg_right h_step_hyp_33202 (pow_nonneg h_diff_hyp κ)
    _ = Z ^ (κ + 2) := by ring

end ArtinGaloisNs360

theorem artin_galois_le_lem_280 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ j : Fin F.M, tensorLiouvilleDef_126 (E.S.zmodZmodDef F.C) (E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) ≤ F.combinatoricsGraphDef_36 ^ 2 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := artin_galois_eq_zero_lem_832 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₂, h₂⟩ := sum_le_lem_742 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₃, h₃⟩ := sum_le_lem_594 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₄, h₄⟩ := artin_galois_exists_lem_694 (L := L)
  obtain ⟨h_step_hyp_20200, h₅⟩ := artin_galois_eq_zero_lem_204 (L := L) κ
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200, fun E hE F hM j => ?_⟩
  have val_fld_2826 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (by omega)
  have val_fld_1674 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (by omega)
  have val_fld_2138 : E.ConvexMeasureSitesNs2 c₃ := hE.mono (by omega)
  have val_fld_2596 : E.ConvexMeasureSitesNs2 c₄ := hE.mono (by omega)
  have val_fld_3886 : E.ConvexMeasureSitesNs2 h_step_hyp_20200 := hE.mono (by omega)
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by rw [hr]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have he : (E.Z ^ ((k + κ + 2) * 2))⁻¹ = r ^ 2 := by rw [hr, pow_mul, inv_pow]
  have hC : F.C = F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 1 1) := by rw [ArtinGaloisNs360.core_arithmetic_prop_lem_2660, F.artin_galois_eq_lem_10104]
  have hx : F.coreArithmeticDef_926 j = F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 1 0) := by rw [ArtinGaloisNs360.polynomial_rings_eq_zero_lem_274, F.artin_galois_eq_lem_7368]
  have h_le_hyp_6054 : ArtinGaloisNs360.wt j 1 1 ≤ 1 := ArtinGaloisNs360.artin_galois_le_lem_2994 j le_rfl le_rfl
  have h_le_hyp_1728 : ArtinGaloisNs360.wt j 1 0 ≤ 1 := ArtinGaloisNs360.artin_galois_le_lem_2994 j le_rfl zero_le_one
  have hw01 : ArtinGaloisNs360.wt j 0 1 ≤ 1 := ArtinGaloisNs360.artin_galois_le_lem_2994 j zero_le_one le_rfl
  have hnx : norm_integral_eq_of_measurable_lem (F.coreArithmeticDef_926 j) = F.combinatoricsGraphDef_36 := h₄ E val_fld_2596 F j
  have h_le_hyp_13052 : 0 ≤ F.combinatoricsGraphDef_36 := by rw [← hnx]; exact dist_nonneg
  have core_arithmetic_mem_lem_832 : F.combinatoricsGraphDef_36 ≤ E.Z ^ (κ + 1) := by
    have := (h₅ E val_fld_3886 F hM _ h_le_hyp_1728).2.2
    rwa [← hx, hnx] at this
  have prop_fld_2238 : norm_integral_eq_of_measurable_lem F.C ^ 2 ≤ F.M * F.combinatoricsGraphDef_36 ^ 2 + r ^ 2 := by
    have := h₃ E val_fld_2138 F hM _ h_le_hyp_6054
    rw [ArtinGaloisNs360.sum_eq_lem_824, he, ← hC] at this
    push_cast at this
    linarith
  have hny : norm_integral_eq_of_measurable_lem (F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 0 1)) ^ 2 ≤ (F.M - 1) * F.combinatoricsGraphDef_36 ^ 2 + r ^ 2 := by
    have := h₃ E val_fld_2138 F hM _ hw01
    rw [ArtinGaloisNs360.sum_eq_lem_824, he] at this
    push_cast at this
    linarith
  have val_fld_2938 : F.combinatoricsGraphDef_36 ^ 2 - r ^ 2 ≤ tensorLiouvilleDef_126 F.C (F.coreArithmeticDef_926 j) := by
    have := h₂ E val_fld_1674 F hM _ _ h_le_hyp_6054 h_le_hyp_1728
    rw [ArtinGaloisNs360.sum_eq_lem_912, he, ← hC, ← hx] at this
    push_cast at this
    linarith
  have val_fld_4718 : (F.M - 1) * F.combinatoricsGraphDef_36 ^ 2 - r ^ 2 ≤ tensorLiouvilleDef_126 F.C (F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 0 1)) := by
    have := h₂ E val_fld_1674 F hM _ _ h_le_hyp_6054 hw01
    rw [ArtinGaloisNs360.sum_eq_lem_912, he, ← hC] at this
    push_cast at this
    linarith
  have hO := h₁ E val_fld_2826 F hM (ArtinGaloisNs360.wt j 0 1) j hw01 (by simp [ArtinGaloisNs360.wt])
  rw [he] at hO
  have hxy : tensorLiouvilleDef_126 (F.coreArithmeticDef_926 j) (F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 0 1)) ≤ r ^ 2 :=
    (ArtinGaloisNs3072.artin_galois_le_lem_3468 E.S _ _).trans hO.1
  have core_arithmetic_eq_lem_3242 : dist F.C (F.coreArithmeticDef_926 j ⊞₂ F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 0 1)) ≤ 3 * r := by
    apply ArtinGaloisNs360.combinatorics_graph_le_lem_3158 (by linarith)
    have hsq := abs_le_lem_16 F.C (F.coreArithmeticDef_926 j ⊞₂ F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 0 1))
    have prod_prop_lem := convex_measure_le_lem_3988 (F.coreArithmeticDef_926 j) (F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 0 1))
    have h_eq_hyp_6218 := convex_measure_le_lem_3684 F.C (F.coreArithmeticDef_926 j) (F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 0 1))
    rw [hsq, prod_prop_lem, hnx]
    linarith
  have has_deriv_eq_lem_62 : dist (E.S.zmodZmodDef (F.coreArithmeticDef_926 j ⊞₂ F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 0 1)))
      (E.S.zmodZmodDef (F.coreArithmeticDef_926 j) ⊞₂ E.S.zmodZmodDef (F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 0 1))) ≤ 2 * r := by
    apply ArtinGaloisNs360.combinatorics_graph_le_lem_3158 (by linarith)
    have hsq := ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_826 E.S (F.coreArithmeticDef_926 j) (F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 0 1))
    linarith [hO.1, hO.2]
  have hD : dist (E.S.zmodZmodDef F.C) (E.S.zmodZmodDef (F.coreArithmeticDef_926 j) ⊞₂ E.S.zmodZmodDef (F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 0 1))) ≤ 5 * r := by
    have h1 := ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_606 E.S F.C (F.coreArithmeticDef_926 j ⊞₂ F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 0 1))
    have h2 := dist_triangle (E.S.zmodZmodDef F.C) (E.S.zmodZmodDef (F.coreArithmeticDef_926 j ⊞₂ F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 0 1)))
      (E.S.zmodZmodDef (F.coreArithmeticDef_926 j) ⊞₂ E.S.zmodZmodDef (F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 0 1)))
    linarith
  have hL := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_le_lem_66 (E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) (E.S.zmodZmodDef F.C)
    (E.S.zmodZmodDef (F.coreArithmeticDef_926 j) ⊞₂ E.S.zmodZmodDef (F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 0 1)))
  rw [PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318.convex_measure_eq_lem_2582, ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544, hnx] at hL
  have h_step_hyp_41072 := mul_le_mul_of_nonneg_left hD h_le_hyp_13052
  have hnum : (5 * F.combinatoricsGraphDef_36 + 1) * r ≤ (E.Z ^ k)⁻¹ := by
    rw [hr]
    apply ArtinGaloisNs360.artin_galois_le_lem_2128 (by linarith)
    have hp1 : (1 : ℝ) ≤ E.Z ^ (κ + 1) := one_le_pow₀ (by linarith)
    have matrix_linear_eq_lem_9940 : E.Z ^ (κ + 2) = E.Z ^ (κ + 1) * E.Z := by ring
    rw [matrix_linear_eq_lem_9940]
    nlinarith
  have h_eq_hyp_2206 : r ^ 2 ≤ r := by nlinarith
  rw [convex_measure_eq_lem_500]
  linarith [hO.1]

theorem artin_galois_le_lem_3712 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (j : Fin F.M) (t : ℝ≥0), 1 ≤ t → (t : ℝ) ≤ E.Z ^ κ →
      dist (E.S.zmodZmodDef F.C ⊞₂ t • E.S.zmodZmodDef (F.coreArithmeticDef_926 j))
          ((1 + t) • E.S.zmodZmodDef (F.CoreArithmeticNs1612 fun i => if i = j then 1 else (1 + t)⁻¹)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, h₀⟩ := artin_galois_le_lem_280 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₂, h₂⟩ := sum_le_lem_742 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₃, h₃⟩ := sum_le_lem_594 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₄, h₄⟩ := artin_galois_exists_lem_694 (L := L)
  refine ⟨c₀ + c₂ + c₃ + c₄, fun E hE F hM j t core_arithmetic_eq_lem_1284 h_le_hyp_6272 => ?_⟩
  have h_step_hyp_4904 : E.ConvexMeasureSitesNs2 c₀ := hE.mono (by omega)
  have val_fld_1674 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (by omega)
  have val_fld_2138 : E.ConvexMeasureSitesNs2 c₃ := hE.mono (by omega)
  have val_fld_2596 : E.ConvexMeasureSitesNs2 c₄ := hE.mono (by omega)
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have he : (E.Z ^ ((k + κ + 2) * 2))⁻¹ = r ^ 2 := by rw [hr, pow_mul, inv_pow]
  have h_val_eq_hyp_8 : (1 : ℝ) ≤ t := by exact_mod_cast core_arithmetic_eq_lem_1284
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := t.2
  have hsle : ((1 + t)⁻¹ : ℝ≥0) ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hs1 : (1 + (t : ℝ)) * (((1 + t)⁻¹ : ℝ≥0) : ℝ) = 1 := by
    have h1t : (0 : ℝ) < 1 + t := by positivity
    push_cast
    field_simp
  have hs0 : (0 : ℝ) ≤ (((1 + t)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  change dist _ ((1 + t) • E.S.zmodZmodDef (F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 1 (1 + t)⁻¹))) ≤ _
  have hC : F.C = F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 1 1) := by rw [ArtinGaloisNs360.core_arithmetic_prop_lem_2660, F.artin_galois_eq_lem_10104]
  have hx : F.coreArithmeticDef_926 j = F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 1 0) := by rw [ArtinGaloisNs360.polynomial_rings_eq_zero_lem_274, F.artin_galois_eq_lem_7368]
  have h_le_hyp_6054 : ArtinGaloisNs360.wt j 1 1 ≤ 1 := ArtinGaloisNs360.artin_galois_le_lem_2994 j le_rfl le_rfl
  have h_le_hyp_1728 : ArtinGaloisNs360.wt j 1 0 ≤ 1 := ArtinGaloisNs360.artin_galois_le_lem_2994 j le_rfl zero_le_one
  have h_step_hyp_39140 : ArtinGaloisNs360.wt j 1 (1 + t)⁻¹ ≤ 1 := ArtinGaloisNs360.artin_galois_le_lem_2994 j le_rfl hsle
  have hnx : norm_integral_eq_of_measurable_lem (F.coreArithmeticDef_926 j) = F.combinatoricsGraphDef_36 := h₄ E val_fld_2596 F j
  have h_integrable_hyp_130 : tensorLiouvilleDef_126 (E.S.zmodZmodDef F.C) (E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) ≤ F.combinatoricsGraphDef_36 ^ 2 + r ^ 2 := by
    have := h₀ E h_step_hyp_4904 F hM j
    rwa [he] at this
  have h_eq_hyp_9140 : tensorLiouvilleDef_126 F.C (F.coreArithmeticDef_926 j) ≤ F.combinatoricsGraphDef_36 ^ 2 + r ^ 2 := (ArtinGaloisNs3072.artin_galois_le_lem_3468 E.S _ _).trans h_integrable_hyp_130
  have prop_fld_2238 : norm_integral_eq_of_measurable_lem F.C ^ 2 ≤ F.M * F.combinatoricsGraphDef_36 ^ 2 + r ^ 2 := by
    have := h₃ E val_fld_2138 F hM _ h_le_hyp_6054
    rw [ArtinGaloisNs360.sum_eq_lem_824, he, ← hC] at this
    push_cast at this
    linarith
  have val_fld_2938 : F.combinatoricsGraphDef_36 ^ 2 - r ^ 2 ≤ tensorLiouvilleDef_126 F.C (F.coreArithmeticDef_926 j) := by
    have := h₂ E val_fld_1674 F hM _ _ h_le_hyp_6054 h_le_hyp_1728
    rw [ArtinGaloisNs360.sum_eq_lem_912, he, ← hC, ← hx] at this
    push_cast at this
    linarith
  generalize hY : F.CoreArithmeticNs1612 (ArtinGaloisNs360.wt j 1 (1 + t)⁻¹) = Y
  have h_le_hyp_15186 : norm_integral_eq_of_measurable_lem Y ^ 2 ≤ (F.M * (((1 + t)⁻¹ : ℝ≥0) : ℝ) ^ 2 + (1 - (((1 + t)⁻¹ : ℝ≥0) : ℝ) ^ 2)) * F.combinatoricsGraphDef_36 ^ 2 + r ^ 2 := by
    have := h₃ E val_fld_2138 F hM _ h_step_hyp_39140
    rw [ArtinGaloisNs360.sum_eq_lem_824, he, hY] at this
    simpa using this
  have h_step_hyp_4894 : (F.M * (((1 + t)⁻¹ : ℝ≥0) : ℝ) + (1 - (((1 + t)⁻¹ : ℝ≥0) : ℝ))) * F.combinatoricsGraphDef_36 ^ 2 - r ^ 2 ≤ tensorLiouvilleDef_126 Y F.C := by
    have := h₂ E val_fld_1674 F hM _ _ h_step_hyp_39140 h_le_hyp_6054
    rw [ArtinGaloisNs360.sum_eq_lem_912, he, ← hC, hY] at this
    simpa using this
  have h_le_hyp_15088 : F.combinatoricsGraphDef_36 ^ 2 - r ^ 2 ≤ tensorLiouvilleDef_126 Y (F.coreArithmeticDef_926 j) := by
    have := h₂ E val_fld_1674 F hM _ _ h_step_hyp_39140 h_le_hyp_1728
    rw [ArtinGaloisNs360.sum_eq_lem_912, he, ← hx, hY] at this
    simpa using this
  generalize hs : (((1 + t)⁻¹ : ℝ≥0) : ℝ) = s at hs1 hs0 h_le_hyp_15186 h_step_hyp_4894
  have core_arithmetic_eq_lem_3242 : dist (E.S.zmodZmodDef F.C ⊞₂ t • E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) (E.S.zmodZmodDef (F.C ⊞₂ t • F.coreArithmeticDef_926 j)) ≤ 2 * t * r := by
    rw [dist_comm]
    apply ArtinGaloisNs360.combinatorics_graph_le_lem_3158 (mul_nonneg (by positivity) hr0)
    have hsq := ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_826 E.S F.C (t • F.coreArithmeticDef_926 j)
    rw [ConvexMeasureIncNs.ArtinGaloisNs2302.matrix_linear_eq_lem_886, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064] at hsq
    have h2 : (t : ℝ) * tensorLiouvilleDef_126 (E.S.zmodZmodDef F.C) (E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) - t * tensorLiouvilleDef_126 F.C (F.coreArithmeticDef_926 j) ≤ t * (2 * r ^ 2) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) matrix_linear_exists_lem_1318
    have h3 : (t : ℝ) * (2 * r ^ 2) ≤ t * t * (2 * r ^ 2) := by
      have : (t : ℝ) ≤ t * t := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  have has_deriv_eq_lem_62 : dist (F.C ⊞₂ t • F.coreArithmeticDef_926 j) ((1 + t) • Y) ≤ 2 * (1 + t) * r := by
    apply ArtinGaloisNs360.combinatorics_graph_le_lem_3158 (mul_nonneg (by positivity) hr0)
    have hsq := abs_le_lem_16 (F.C ⊞₂ t • F.coreArithmeticDef_926 j) ((1 + t) • Y)
    have prod_prop_lem := convex_measure_le_lem_3988 F.C (t • F.coreArithmeticDef_926 j)
    rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 (F.C ⊞₂ t • F.coreArithmeticDef_926 j) Y] at hsq
    rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, hnx] at prod_prop_lem
    have h_eq_hyp_6218 := convex_measure_le_lem_3684 Y F.C (t • F.coreArithmeticDef_926 j)
    rw [convex_measure_eq_lem_5064] at h_eq_hyp_6218
    rw [hsq, prod_prop_lem]
    push_cast at h_eq_hyp_6218 ⊢
    have hA : (1 + (t : ℝ)) ^ 2 * norm_integral_eq_of_measurable_lem Y ^ 2 ≤
        (1 + (t : ℝ)) ^ 2 * ((F.M * s ^ 2 + (1 - s ^ 2)) * F.combinatoricsGraphDef_36 ^ 2 + r ^ 2) :=
      mul_le_mul_of_nonneg_left h_le_hyp_15186 (by positivity)
    have hB0 : (F.M * s + (1 - s)) * F.combinatoricsGraphDef_36 ^ 2 - r ^ 2 + t * (F.combinatoricsGraphDef_36 ^ 2 - r ^ 2) ≤ tensorLiouvilleDef_126 Y (F.C ⊞₂ t • F.coreArithmeticDef_926 j) := by
      have := mul_le_mul_of_nonneg_left h_le_hyp_15088 matrix_linear_exists_lem_1318
      linarith
    have hB : (1 + (t : ℝ)) * ((F.M * s + (1 - s)) * F.combinatoricsGraphDef_36 ^ 2 - r ^ 2 + t * (F.combinatoricsGraphDef_36 ^ 2 - r ^ 2)) ≤
        (1 + t) * tensorLiouvilleDef_126 Y (F.C ⊞₂ t • F.coreArithmeticDef_926 j) :=
      mul_le_mul_of_nonneg_left hB0 (by positivity)
    have h_eq_hyp_6460 : (t : ℝ) * tensorLiouvilleDef_126 F.C (F.coreArithmeticDef_926 j) ≤ t * (F.combinatoricsGraphDef_36 ^ 2 + r ^ 2) := mul_le_mul_of_nonneg_left h_eq_hyp_9140 matrix_linear_exists_lem_1318
    have IsCoreArithmeticLePred400 : (1 + (t : ℝ)) ^ 2 * ((F.M * s ^ 2 + (1 - s ^ 2)) * F.combinatoricsGraphDef_36 ^ 2 + r ^ 2) =
        (F.M + (1 + t) ^ 2 - 1) * F.combinatoricsGraphDef_36 ^ 2 + (1 + t) ^ 2 * r ^ 2 := by
      linear_combination (F.M - 1) * ((1 + t) * s + 1) * F.combinatoricsGraphDef_36 ^ 2 * hs1
    have polynomialRingsDef_1182 : (1 + (t : ℝ)) * ((F.M * s + (1 - s)) * F.combinatoricsGraphDef_36 ^ 2 - r ^ 2 + t * (F.combinatoricsGraphDef_36 ^ 2 - r ^ 2)) =
        (F.M + t) * F.combinatoricsGraphDef_36 ^ 2 + t * (1 + t) * F.combinatoricsGraphDef_36 ^ 2 - (1 + t) ^ 2 * r ^ 2 := by
      linear_combination (F.M - 1) * F.combinatoricsGraphDef_36 ^ 2 * hs1
    have matrix_linear_mem_lem_1702 : 0 ≤ (t : ℝ) ^ 2 * r ^ 2 := by positivity
    linarith only [hA, hB, h_eq_hyp_6460, IsCoreArithmeticLePred400, polynomialRingsDef_1182, prop_fld_2238, matrix_linear_mem_lem_1702]
  have h_poly_hyp_102 : dist (E.S.zmodZmodDef (F.C ⊞₂ t • F.coreArithmeticDef_926 j)) ((1 + t) • E.S.zmodZmodDef Y) ≤ 2 * (1 + t) * r := by
    rw [← ConvexMeasureIncNs.ArtinGaloisNs2302.matrix_linear_eq_lem_886]
    exact (ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_606 E.S _ _).trans has_deriv_eq_lem_62
  have hnum : (2 + 4 * (t : ℝ)) * r ≤ (E.Z ^ k)⁻¹ := by
    rw [hr]
    apply ArtinGaloisNs360.artin_galois_le_lem_2128 (by linarith)
    have core_arithmetic_eq_lem_23628 := ArtinGaloisNs360.artin_galois_le_lem_1904 IsConvexMeasureExistsPred82 κ
    linarith
  have h_eq_hyp_6180 := dist_triangle (E.S.zmodZmodDef F.C ⊞₂ t • E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) (E.S.zmodZmodDef (F.C ⊞₂ t • F.coreArithmeticDef_926 j))
    ((1 + t) • E.S.zmodZmodDef Y)
  linarith


end ArtinDedekindLSeries.SchemesCurvesNs564

end
