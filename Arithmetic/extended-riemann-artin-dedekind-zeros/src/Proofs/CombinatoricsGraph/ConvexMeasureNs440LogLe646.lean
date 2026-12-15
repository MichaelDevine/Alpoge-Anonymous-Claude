module

public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1382ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs24ArtinGaloisNs38Part3
public import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs440

theorem log_le_lem_646 {t S : ℝ} (ht : 10 ^ 9 ≤ t) (hS : t ^ 8 ≤ S) :
    t ^ 7 * Real.log S ≤ 2 * S := by
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have h_eq_hyp_7530 : 0 < t ^ 8 := by positivity
  have hS0 : 0 < S := lt_of_lt_of_le h_eq_hyp_7530 hS
  have hsq : 16 ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by norm_num) matrix_linear_exists_lem_1318.le]; linarith
  have h_step_hyp_59286 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_log_hyp_156 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt matrix_linear_exists_lem_1318.le]; ring
  have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt matrix_linear_exists_lem_1318.le
  have h_dvd_hyp_98 : 8 * Real.log t ≤ t := by nlinarith
  have hsplit : Real.log S = Real.log (S / t ^ 8) + 8 * Real.log t := by
    rw [Real.log_div hS0.ne' h_eq_hyp_7530.ne', Real.log_pow]; push_cast; ring
  have hq : Real.log (S / t ^ 8) ≤ S / t ^ 8 := by
    have := Real.log_le_sub_one_of_pos (div_pos hS0 h_eq_hyp_7530); linarith
  have h1 : t ^ 7 * (S / t ^ 8) ≤ S := by
    have e : t ^ 7 * (S / t ^ 8) = S / t := by field_simp
    rw [e]; exact div_le_self hS0.le (by linarith)
  have h2 : t ^ 7 * (8 * Real.log t) ≤ t ^ 8 := by
    have e : t ^ 8 = t ^ 7 * t := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left h_dvd_hyp_98 (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ t ^ 7)
  rw [hsplit, mul_add]
  linarith

theorem combinatorics_graph_le_lem_1704 {a ρ rr R D' o mvpolyPolyDef_184 S₁ δ L P s σ W t : ℝ} (ha : 0 ≤ a) (hρ : ρ = a + 2 * rr)
    (h_eq_hyp_2206 : 1 ≤ rr) (hR : 0 ≤ R) (hD' : 0 ≤ D') (ho : 0 ≤ o) (hSR : 0 ≤ mvpolyPolyDef_184)
    (prop_fld_1244 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ L) (hP0 : 0 ≤ P) (hK : S₁ * P ≤ 2 * mvpolyPolyDef_184) (hs : 1 ≤ s)
    (h_le_hyp_11494 : 0 ≤ σ) (hσ : σ ≤ s * (a + 1)) (ht : 0 ≤ t)
    (h_eq_hyp_1326 : 10 ^ 12 * ρ * (R + 1 + s * L) * (a + 1) ≤ S₁) (h_eq_hyp_594 : ρ * (a + 1) ^ 2 * D' ≤ mvpolyPolyDef_184 / 10 ^ 10)
    (hW : W ≤ a + 1) :
    (a + 1) * (R + 1) ≤ S₁ ∧ (a + 1) * D' + (a + 1) * P ≤ mvpolyPolyDef_184 ∧ ρ ≤ S₁ ∧
    W * D' + (a + 1) * P ≤ mvpolyPolyDef_184 / 10 ^ 9 ∧
    ρ * ((a + 1) * (R + δ)) + δ ≤ 2 * (ρ * (R + 1 + s * L) * (a + 1)) ∧
    ρ * (W * D' + (a + 1) * P) + P ≤ mvpolyPolyDef_184 / 10 ^ 10 + 4 * mvpolyPolyDef_184 / 10 ^ 12 ∧ σ ≤ S₁ ∧
    2 * (ρ * (R + 1 + s * L) * (a + 1)) + 20 * (ρ + 1) * σ * (3 * L) + a + 2 ≤
      123 * (ρ * (R + 1 + s * L) * (a + 1)) ∧
    123 * (ρ * (R + 1 + s * L) * (a + 1)) ≤ S₁ ∧
    mvpolyPolyDef_184 / 10 ^ 10 + 4 * mvpolyPolyDef_184 / 10 ^ 12 + (a + 2) * P ≤ mvpolyPolyDef_184 / 10 ^ 9 ∧ ρ⁻¹ ≤ S₁ ∧
    ρ⁻¹ * (123 * (ρ * (R + 1 + s * L) * (a + 1))) + δ ≤ 10 ^ 12 * (R + 1 + s * L) * (a + 1) ∧
    ρ⁻¹ * (mvpolyPolyDef_184 / 10 ^ 10 + 4 * mvpolyPolyDef_184 / 10 ^ 12 + (a + 2) * P) + P ≤ mvpolyPolyDef_184 / 10 ^ 8 ∧
    ρ⁻¹ * (ρ * (t * o + δ) + δ + (2 * ρ + a + 3) * δ) + δ ≤ 10 ^ 12 * (t * o + δ) := by
  have hsL : 1 ≤ s * L := by nlinarith
  have hB1 : 1 ≤ R + 1 + s * L := by linarith
  have polynomial_rings_lt_lem_106 : 1 ≤ a + 1 := by linarith
  have h_le_hyp_5268 : 2 ≤ ρ := by linarith
  have h_supp_subset_hyp_14 : a + 2 ≤ ρ := by linarith
  have h_lt_hyp_894 : 0 < ρ := by linarith
  have h_le_hyp_6078 : 0 ≤ ρ * a := mul_nonneg h_lt_hyp_894.le ha
  have hV1 : 2 ≤ ρ * (a + 1) := by linarith
  have pB : 0 ≤ ρ * (a + 1) * (R + 1 + s * L - 1) := mul_nonneg (by linarith) (by linarith)
  have hVU : ρ * (a + 1) ≤ ρ * (R + 1 + s * L) * (a + 1) := by linarith
  have h_le_hyp_5670 : ρ * (a + 1) ≤ S₁ / 10 ^ 12 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have h_dvd_hyp_170 : ρ * (a + 1) * P ≤ 2 * mvpolyPolyDef_184 / 10 ^ 12 := by
    have h1 := mul_le_mul_of_nonneg_right h_le_hyp_5670 hP0
    have h2 : S₁ / 10 ^ 12 * P = S₁ * P / 10 ^ 12 := by ring
    have h3 : S₁ * P / 10 ^ 12 ≤ 2 * mvpolyPolyDef_184 / 10 ^ 12 := div_le_div_of_nonneg_right hK (by norm_num)
    linarith
  have h_le_hyp_6808 : 0 ≤ a * P := mul_nonneg ha hP0
  have h_supp_mem_hyp_66 : (a + 1) * P ≤ ρ * (a + 1) * P := by
    have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ ρ - 1) (by linarith : (0:ℝ) ≤ a + 1)) hP0
    linarith
  have h_le_hyp_3044 : (a + 1) * D' ≤ ρ * (a + 1) ^ 2 * D' := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1) - 1) (mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) hD')
    linarith
  have h_le_hyp_4372 : W * D' ≤ (a + 1) * D' := mul_le_mul_of_nonneg_right hW hD'
  have hc1 : (a + 1) * (R + 1) ≤ ρ * (R + 1 + s * L) * (a + 1) := by
    have p1 := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) (by linarith : (0:ℝ) ≤ ρ - 1))
      (by linarith : (0:ℝ) ≤ R + 1 + s * L)
    have p2 := mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) (by linarith : (0:ℝ) ≤ s * L)
    linarith
  have h_ne_zero_hyp_1246 : σ ≤ s * L * (a + 1) := by
    have := mul_le_mul_of_nonneg_left hL (by nlinarith : (0:ℝ) ≤ s * (a + 1)); linarith
  have h_step_hyp_33240 : σ * L ≤ (R + 1 + s * L) * (a + 1) := by
    have h1 := mul_le_mul_of_nonneg_right hσ (by linarith : (0:ℝ) ≤ L)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : s * L ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1)
    linarith
  have h_step_hyp_42998 : 1 ≤ (R + 1 + s * L) * (a + 1) := one_le_mul_of_one_le_of_one_le hB1 polynomial_rings_lt_lem_106
  have h_ne_zero_hyp_1136 : σ ≤ ρ * (R + 1 + s * L) * (a + 1) := by
    have := mul_le_mul_of_nonneg_right (by linarith : s * L ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1)
    have p := mul_nonneg (by linarith : (0:ℝ) ≤ ρ - 1)
      (mul_nonneg (by linarith : (0:ℝ) ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1))
    linarith
  have hE : 20 * (ρ + 1) * σ * (3 * L) ≤ 120 * (ρ * (R + 1 + s * L) * (a + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left h_step_hyp_33240 (by linarith : (0:ℝ) ≤ 60 * (ρ + 1))
    have h2 := mul_le_mul_of_nonneg_right (by linarith : ρ + 1 ≤ 2 * ρ)
      (mul_nonneg (by linarith : (0:ℝ) ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1))
    linarith
  have h_step_hyp_23476 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_le_hyp_4960 : 0 ≤ ρ⁻¹ := inv_nonneg.2 h_lt_hyp_894.le
  have h_le_hyp_7610 : (a + 2) * P ≤ ρ * (a + 1) * P := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1) - (a + 2)) hP0; linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (by linarith : R + δ ≤ R + 1) (by linarith : (0:ℝ) ≤ ρ * (a + 1))
    have h2 := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1)) (by linarith : (0:ℝ) ≤ s * L)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left 
      (by linarith : W * D' + (a + 1) * P ≤ (a + 1) * D' + (a + 1) * P) h_lt_hyp_894.le
    have h2 := mul_nonneg (mul_nonneg h_lt_hyp_894.le (by linarith : (0:ℝ) ≤ a + 1)) (mul_nonneg ha hD')
    linarith
  · have e : ρ⁻¹ * (123 * (ρ * (R + 1 + s * L) * (a + 1))) = 123 * ((R + 1 + s * L) * (a + 1)) := by
      field_simp
    rw [e]; linarith
  · have h1 : ρ⁻¹ * (mvpolyPolyDef_184 / 10 ^ 10 + 4 * mvpolyPolyDef_184 / 10 ^ 12 + (a + 2) * P) ≤
        mvpolyPolyDef_184 / 10 ^ 10 + 4 * mvpolyPolyDef_184 / 10 ^ 12 + (a + 2) * P :=
      mul_le_of_le_one_left (by positivity) h_step_hyp_23476
    linarith
  · have h1 : ρ⁻¹ * (ρ * (t * o + δ) + δ + (2 * ρ + a + 3) * δ) ≤ t * o + 8 * δ := by
      rw [inv_mul_le_iff₀ h_lt_hyp_894]
      have := mul_le_mul_of_nonneg_right (by linarith : a + 4 ≤ 5 * ρ) prop_fld_1244
      linarith
    have := mul_nonneg ht ho
    linarith

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem combinatorics_graph_prop_of_log_sqrt_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q)) {R D o mvpolyPolyDef_184 S₁ h_step_hyp_30626 z : ℝ}
    (hN : CombinatoricsGraphNs h η β r k₀) (hr : PolynomialRingsNs52.ConvexMeasureStruct30 mvpolyPolyDef_184 S₁ h_step_hyp_30626) (hy : WittSubspaceNs42 y R D o) (hq : Real.log q ≤ z)
    (hz : 1 ≤ z)
    (hS : 10 ^ 12 * convexMeasureDef_276 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (convexMeasureDef_68 β r + 1) ≤ S₁)
    (hD : convexMeasureDef_276 β r * (convexMeasureDef_68 β r + 1) ^ 2 * D ≤ mvpolyPolyDef_184 / 10 ^ 10) (i : Fin 3) :
    WittSubspaceNs42 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) q' (artinGaloisDef_42 (β := β) y))
      (10 ^ 12 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (convexMeasureDef_68 β r + 1))
      (mvpolyPolyDef_184 / 10 ^ 8) (10 ^ 12 * (Real.sqrt (convexMeasureDef_68 β r + 1) * o + h_step_hyp_30626)) := by
  obtain ⟨X₀, -, -, h_step_hyp_40824, -⟩ := disjoint_exists_lem_62 (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q) ∅
  obtain ⟨y₀, hy₀, hd₀⟩ := hy X₀ h_step_hyp_40824
  have h_step_hyp_14068 : 0 ≤ R := CoreArithmeticNs24.IsRat.core_arithmetic_eventually_lem_16 hy₀
  have h_le_hyp_1724 : 0 ≤ o := dist_nonneg.trans hd₀
  have h_step_hyp_48934 : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by unfold convexMeasureDef_276; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have ha0 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have hS₁ := hr.prop_fld_2148
  have h_le_hyp_12680 : 0 < S₁ := by linarith
  have hSR : (100 : ℝ) ≤ mvpolyPolyDef_184 := hr.prop_fld_1016
  have hL : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_le_hyp_12680]; have := Real.exp_one_lt_d9; linarith
  have h_log_le_hyp_450 : 0 ≤ Real.log mvpolyPolyDef_184 := Real.log_nonneg (by linarith)
  have hP0 : 0 ≤ S₁ ^ 6 * Real.log mvpolyPolyDef_184 := by positivity
  have hK : S₁ * (S₁ ^ 6 * Real.log mvpolyPolyDef_184) ≤ 2 * mvpolyPolyDef_184 := by
    have := log_le_lem_646 hS₁ hr.prop_fld_560
    linarith [show S₁ * (S₁ ^ 6 * Real.log mvpolyPolyDef_184) = S₁ ^ 7 * Real.log mvpolyPolyDef_184 by ring]
  have hδ1 := hr.prop_fld_2226
  have prop_fld_1244 : 0 < h_step_hyp_30626 := lt_of_lt_of_le (by positivity) hr.prop_fld_1112
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by exact_mod_cast Fintype.card_pos
  have h_ne_zero_hyp_434 : 1 ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z := by nlinarith
  have hs : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) := Real.one_le_sqrt.2 h_ne_zero_hyp_434
  have hcard : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * z =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z * ((convexMeasureDef_68 β r : ℝ) + 1) := by
    simp only [ArtinGaloisNs1314, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hσ1 : 1 ≤ Real.sqrt ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * z) := by
    rw [Real.one_le_sqrt, hcard]; nlinarith
  have hσ : Real.sqrt ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * z) ≤
      Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * ((convexMeasureDef_68 β r : ℝ) + 1) := by
    have e : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * ((convexMeasureDef_68 β r : ℝ) + 1) =
        Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z * ((convexMeasureDef_68 β r : ℝ) + 1) ^ 2) := by
      rw [Real.sqrt_mul' _ (sq_nonneg ((convexMeasureDef_68 β r : ℝ) + 1)), Real.sqrt_sq (by linarith)]
    rw [e, hcard]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith))
  have hW : ∑ l, (convexMeasureDef_380 β r l : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1 := by
    have h1 : ∀ l ∈ (Finset.univ : Finset (Fin (convexMeasureDef_68 β r + 1))), (convexMeasureDef_380 β r l : ℝ) ≤ 1 := by
      intro l _
      unfold convexMeasureDef_380
      rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
      refine div_le_one_of_le₀ (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
      unfold convexMeasureDef_276; omega
    have := Finset.sum_le_card_nsmul _ _ _ h1
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hy' : WittSubspaceNs42 y R (max D 0) o := witt_subspace_prop_lem_1006 hy le_rfl (le_max_left _ _) le_rfl
  have h_step_hyp_608 : 0 ≤ max D 0 := le_max_right _ _
  have h_eq_hyp_594 : (convexMeasureDef_276 β r : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) ^ 2 * max D 0 ≤ mvpolyPolyDef_184 / 10 ^ 10 := by
    rcases le_total D 0 with hD0 | hD0
    · rw [max_eq_right hD0]; simp; positivity
    · rw [max_eq_left hD0]; exact hD
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164, matrix_linear_prop_lem_1382, matrix_linear_prop_lem_1058, matrix_linear_eq_lem_12148, matrix_linear_le_lem_1420, core_arithmetic_eq_lem_17624, h_le_hyp_14082, f1, f2, linear_recurrence_eq_lem_228⟩ :=
    combinatorics_graph_le_lem_1704 (W := ∑ l, (convexMeasureDef_380 β r l : ℝ)) (t := Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1)) ha0 h_step_hyp_48934 hr1 h_step_hyp_14068 h_step_hyp_608
      h_le_hyp_1724 (by linarith) prop_fld_1244.le hδ1 hL hP0 hK hs (Real.sqrt_nonneg _) hσ (Real.sqrt_nonneg _) hS h_eq_hyp_594 hW
  have h_lt_hyp_582 := mul_le_mul_of_nonneg_left (by linarith : R + h_step_hyp_30626 ≤ R + 1)
    (by linarith : (0 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1)
  have h1 := ConvexMeasureNs1382.convex_measure_prop_of_log_lem_60 (β := β) hr (by linarith [c1]) (by linarith [c2]) hy'
  have h2 := convex_measure_prop_of_zmod_lem_308 hr (convexMeasureDef_276 β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact matrix_linear_eq_lem_12938) (by linarith [c1])
    (by linarith [combinatoricsGraphDef_290]) h1
  rw [NNReal.coe_natCast] at h2
  have h_step_hyp_60864 := witt_subspace_prop_lem_1006 (R' := 2 * ((convexMeasureDef_276 β r : ℝ) * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁) * ((convexMeasureDef_68 β r : ℝ) + 1)))
    (D' := mvpolyPolyDef_184 / 10 ^ 10 + 4 * mvpolyPolyDef_184 / 10 ^ 12) h2 (by linarith [polynomial_rings_prop_lem_1164])
    (by linarith [matrix_linear_prop_lem_1382]) le_rfl
  have e2 : (((2 * r : ℝ≥0)) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
  have hH : Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (q : ℝ)) ≤ (Real.sqrt ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * z)) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
  have h_le_hyp_11494 : 0 < Real.sqrt ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * z) := by linarith
  have hlg : 1 + Real.log (Real.sqrt ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * z) / h_step_hyp_30626) ≤ 3 * Real.log S₁ := by
    rw [Real.log_div h_le_hyp_11494.ne' prop_fld_1244.ne']
    have h1 : Real.log (Real.sqrt ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * z)) ≤ Real.log S₁ := Real.log_le_log h_le_hyp_11494 matrix_linear_prop_lem_1058
    have h2 : Real.log (1 / S₁) ≤ Real.log h_step_hyp_30626 := Real.log_le_log (by positivity) hr.prop_fld_1112
    rw [one_div, Real.log_inv] at h2
    linarith
  have hm := mul_le_mul_of_nonneg_left hlg
    (by positivity : (0 : ℝ) ≤ 20 * ((convexMeasureDef_276 β r : ℝ) + 1) * Real.sqrt ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * z))
  have h3 := CoreArithmeticNs32.log_card_le_lem_26 (q := fun _ : ArtinGaloisNs1314 Φ β r => q) (q' := fun _ : ArtinGaloisNs1314 Φ β r => q') hr
    (some (primeDef_168 i)) (2 * r : ℝ≥0) (by rw [e2, ← h_step_hyp_48934]; exact matrix_linear_eq_lem_12938) hσ1 matrix_linear_prop_lem_1058 hH
    (by rw [e2, ← h_step_hyp_48934]; linarith [matrix_linear_eq_lem_12148, matrix_linear_le_lem_1420]) (by linarith [core_arithmetic_eq_lem_17624]) h_step_hyp_60864
  rw [e2, ← h_step_hyp_48934] at h3
  have h_step_hyp_19020 := witt_subspace_prop_lem_1006 (R' := 123 * ((convexMeasureDef_276 β r : ℝ) * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁) *
      ((convexMeasureDef_68 β r : ℝ) + 1)))
    (D' := mvpolyPolyDef_184 / 10 ^ 10 + 4 * mvpolyPolyDef_184 / 10 ^ 12 + ((convexMeasureDef_68 β r : ℝ) + 2) * (S₁ ^ 6 * Real.log mvpolyPolyDef_184)) h3
    (by linarith [matrix_linear_eq_lem_12148]) (by linarith) le_rfl
  have h4 := convex_measure_prop_of_zmod_lem_308 hr ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv, NNReal.coe_natCast]; exact h_le_hyp_14082)
    (by linarith [matrix_linear_le_lem_1420]) (by linarith [core_arithmetic_eq_lem_17624]) h_step_hyp_19020
  rw [NNReal.coe_inv, NNReal.coe_natCast] at h4
  exact witt_subspace_prop_lem_1006 h4 (by linarith [f1]) (by linarith [f2]) (by linarith [linear_recurrence_eq_lem_228])

theorem combinatorics_graph_eq_zero_lem_266 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] [Subsingleton Γ] (F : ConvexMeasureNs1988 w Γ)
    (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) : F.Y X = 0 := by
  have hm := F.mean X hX
  have hf : ConvexMeasureConeNs2 (fun _ : towerBound => ()) (F.Y X) := fun g _ => F.fix X hX g (Subsingleton.elim _ _)
  have h1 : absDef_484 (fun _ : towerBound => ()) (F.Y X) = F.Y X :=
    CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem_2 (closed_abs_eq_lem_2 _).1 (closed_abs_eq_lem_2 _).2 hf (fun v _ => le_rfl) (convex_measure_eq_zero_lem_266 _).ge
  rw [convex_measure_iff_lem_194] at h1
  rw [← h1]
  exact (convex_measure_iff_lem_368 _).1 (convex_measure_mem_lem_406 w.A.prod hm)

theorem combinatorics_graph_prop_lem_1478 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [IsEmpty Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q)) {R D o mvpolyPolyDef_184 S₁ h_step_hyp_30626 z : ℝ}
    (hN : CombinatoricsGraphNs h η β r k₀) (hr : PolynomialRingsNs52.ConvexMeasureStruct30 mvpolyPolyDef_184 S₁ h_step_hyp_30626) (hy : WittSubspaceNs42 y R D o)
    (hD : convexMeasureDef_276 β r * (convexMeasureDef_68 β r + 1) ^ 2 * D ≤ mvpolyPolyDef_184 / 10 ^ 10) (i : Fin 3) :
    WittSubspaceNs42 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) q' (artinGaloisDef_42 (β := β) y))
      (10 ^ 12 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (convexMeasureDef_68 β r + 1))
      (mvpolyPolyDef_184 / 10 ^ 8) (10 ^ 12 * (Real.sqrt (convexMeasureDef_68 β r + 1) * o + h_step_hyp_30626)) := by
  obtain ⟨X₀, -, -, h_step_hyp_40824, -⟩ := disjoint_exists_lem_62 (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q) ∅
  obtain ⟨y₀, hy₀, hd₀⟩ := hy X₀ h_step_hyp_40824
  have h_step_hyp_14068 : 0 ≤ R := CoreArithmeticNs24.IsRat.core_arithmetic_eventually_lem_16 hy₀
  have h_le_hyp_1724 : 0 ≤ o := dist_nonneg.trans hd₀
  have e0 : y.Y X₀ = 0 := combinatorics_graph_eq_zero_lem_266 y X₀ h_step_hyp_40824
  intro X hX
  rw [combinatorics_graph_eq_zero_lem_266 _ X hX]
  have hA : w.ConvexMeasureNs14 0 R D o := ⟨y₀, hy₀, by rw [← e0]; exact hd₀⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have ha0 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have hρ : (2 : ℝ) ≤ convexMeasureDef_276 β r := by
    have : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by unfold convexMeasureDef_276; push_cast; ring
    linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [hr.prop_fld_2148])
  have hsL : 0 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) hL
  have hSR : (0 : ℝ) ≤ mvpolyPolyDef_184 := by linarith [hr.prop_fld_1016]
  refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ hA ?_ ?_ ?_
  · have p := mul_nonneg (by linarith : (0 : ℝ) ≤ R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) *
      Real.log S₁) ha0
    nlinarith
  · rcases le_total D 0 with hD0 | hD0
    · have : (0 : ℝ) ≤ mvpolyPolyDef_184 / 10 ^ 8 := by positivity
      linarith
    · have h1 : (1 : ℝ) ≤ (convexMeasureDef_276 β r : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 hD0
      have h3 : mvpolyPolyDef_184 / 10 ^ 10 ≤ mvpolyPolyDef_184 / 10 ^ 8 := by
        apply div_le_div_of_nonneg_left hSR (by norm_num) (by norm_num)
      linarith
  · have ht : 1 ≤ Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith)
    have h1 := mul_le_mul_of_nonneg_right ht h_le_hyp_1724
    linarith [hr.prop_fld_1112, show (0 : ℝ) < 1 / S₁ by have := hr.prop_fld_2148; positivity]

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs440
