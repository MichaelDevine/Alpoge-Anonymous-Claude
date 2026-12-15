module
public import Proofs.AbelianHeights.AbelianHeightsNs546AbelianHeightsNe

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.AbelianHeightsNs546
open Arithmetic2.V.EffectiveForm

private theorem core_arithmetic_le_lem_6674 {s : ℝ} (hs : 0 ≤ s) : s + 1 ≤ (s + 1) ^ 2 ∧ 1 ≤ (s + 1) ^ 3 ∧ s + 1 ≤ (s + 1) ^ 3 ∧
    s ^ 2 ≤ (s + 1) ^ 3 ∧ s ^ 3 ≤ (s + 1) ^ 3 := by
  have h1 : 1 ≤ s + 1 := by linarith
  have h2 : s ^ 2 ≤ (s + 1) ^ 2 := pow_le_pow_left₀ hs (by linarith) 2
  have h3 : (s + 1) ^ 2 ≤ (s + 1) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  exact ⟨le_self_pow₀ h1 (by norm_num), one_le_pow₀ h1, le_self_pow₀ h1 (by norm_num), h2.trans h3,
    pow_le_pow_left₀ hs (by linarith) 3⟩

private theorem core_arithmetic_le_lem_6828 {g k s : ℝ} (hk : 0 ≤ k) (h_lt_hyp_224 : k ≤ g) (hgs : g ≤ s) :
    g * k ≤ (s + 1) ^ 2 ∧ g * s ≤ (s + 1) ^ 2 ∧ g ≤ (s + 1) ^ 2 ∧ g * (1 + g - k) ≤ (g + 1) ^ 2 ∧
      g ≤ (g + 1) ^ 2 ∧ g + 2 ≤ 2 * (g + 1) ^ 2 ∧ g * s ^ 2 ≤ s ^ 3 := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

set_option maxHeartbeats 1600000 in
public theorem core_arithmetic_le_lem_342 : IsAbelianHeightsLePred54 := by
  intro s submoduleMatrixSubmoduleDef g n k k₁ m c e d' X abelianHeightsDef_396 h_step_hyp_42606 hπ hG hD hW h_lt_hyp_224 hgs hns hsK hc he hd hX h_discr_eq_hyp_4 h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
  have h_le_hyp_508 : (k : ℝ) ≤ g := by exact_mod_cast h_lt_hyp_224
  have hgs' : (g : ℝ) ≤ s := by exact_mod_cast hgs
  have h_le_hyp_13498 : (n : ℝ) ≤ s := by exact_mod_cast hns
  have h_step_hyp_31364 : 8 * ((s : ℝ) + 1) ^ 3 ≤ submoduleMatrixSubmoduleDef := by exact_mod_cast hsK
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  set ε : ℝ := 1 / (matrix_linear_le_lem_536 g n + 1 : ℝ) with hε
  set u : ℝ := 1 / (n + 1 : ℝ) with hu
  have hε0 : 0 < ε := by positivity
  have hu0 : 0 < u := by positivity
  set δ : ℝ := 1 / (submoduleMatrixSubmoduleDef + 1 : ℝ) with hδ
  have prop_fld_1244 : 0 < δ := by positivity
  obtain ⟨hgk, h_step_hyp_12936, hg2, hgg, hgg', h_step_hyp_21058, val_fld_2500⟩ := core_arithmetic_le_lem_6828 core_arithmetic_exists_lem_758 h_le_hyp_508 hgs'
  obtain ⟨hsq, val_fld_2352, h_eq_hyp_6982, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := core_arithmetic_le_lem_6674 (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  have h_step_hyp_37180 : ε * (100 * (g + 1) ^ 2 * (n + 1) + 1) = 1 := by
    rw [hε]; unfold matrix_linear_le_lem_536; push_cast; field_simp
  have h_step_hyp_46482 : δ * (submoduleMatrixSubmoduleDef + 1) = 1 := by rw [hδ]; field_simp
  have hum : u * (n + 1) = 1 := by rw [hu]; field_simp
  have h2' : hD + (g - k) * hW ≤ hπ + (g - k) * (k₁ + 1) * (e * X) + (hπ + e * X + h_step_hyp_42606) * δ + c := by
    rw [hδ, mul_one_div]; exact h2
  have h_eq_hyp_9622 : hG ≤ ((m + 1 + δ) * X + abelianHeightsDef_396 + c) * e := (div_le_iff₀ (by linarith)).1 h3
  have h_step_hyp_19706 : ε * (g + 1) ^ 2 * (n + 1) ≤ 1 / 100 := by
    have e2 : ε * (100 * (g + 1) ^ 2 * (n + 1) + 1) = 100 * (ε * (g + 1) ^ 2 * (n + 1)) + ε := by ring
    linarith
  have h_step_hyp_24962 : ε * (g + 1) ^ 2 ≤ u / 100 := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_19706 hu0.le
    have e1 : ε * (g + 1) ^ 2 * (n + 1) * u = ε * (g + 1) ^ 2 := by
      rw [mul_assoc, mul_comm (n + 1 : ℝ) u, hum, mul_one]
    linarith
  have hu1 : u ≤ 1 := by rw [hu, div_le_one (by positivity)]; linarith
  have h_step_hyp_19774 : δ * (8 * ((s : ℝ) + 1) ^ 3) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h_step_hyp_31364 prop_fld_1244.le
    linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hs1 : (1 : ℝ) ≤ s + 1 := by linarith
  have h_step_hyp_28582 : δ * ((s : ℝ) + 1) ^ 2 ≤ u / 8 := by
    have a : δ * ((s : ℝ) + 1) ^ 2 * (n + 1) ≤ 1 / 8 := by
      have b : δ * ((s : ℝ) + 1) ^ 2 * (n + 1) ≤ δ * ((s : ℝ) + 1) ^ 2 * (s + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e2 : δ * ((s : ℝ) + 1) ^ 2 * (s + 1) = δ * (8 * ((s : ℝ) + 1) ^ 3) / 8 := by ring
      linarith
    have := mul_le_mul_of_nonneg_right a hu0.le
    have e1 : δ * ((s : ℝ) + 1) ^ 2 * (n + 1) * u = δ * ((s : ℝ) + 1) ^ 2 := by
      rw [mul_assoc, mul_comm (n + 1 : ℝ) u, hum, mul_one]
    linarith
  have h_step_hyp_28706 : δ * ((s : ℝ) + 1) ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hsq prop_fld_1244.le
    linarith
  have hδ1 : δ ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hs1 prop_fld_1244.le
    linarith
  have h_le_hyp_15072 : (s : ℝ) * δ ≤ δ * ((s : ℝ) + 1) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) prop_fld_1244.le
  have hsδ : (s : ℝ) * δ ≤ 1 / 8 := by linarith
  have h_le_hyp_11820 : (k : ℝ) * δ ≤ s * δ := mul_le_mul_of_nonneg_right (h_le_hyp_508.trans hgs') prop_fld_1244.le
  have h_le_hyp_6022 : (k : ℝ) * δ ≤ 1 / 8 := by linarith
  have prop_fld_734 : ε * (g + 2) ≤ 1 / 50 := by
    have := mul_le_mul_of_nonneg_left h_step_hyp_21058 hε0.le
    linarith
  have h_step_hyp_60538 : ε * (1 + g - k) ≤ 1 / 50 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) + g - k ≤ g + 2) hε0.le
    linarith
  have hε2 : ε ≤ 1 / 50 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ g + 2) hε0.le
    linarith
  have s1 : 2 * hπ ≤ e * X * (2 * k + k * δ + ε) + k * e * abelianHeightsDef_396 + k * e * c + c * d' := by
    have := mul_le_mul_of_nonneg_left h_eq_hyp_9622 core_arithmetic_exists_lem_758
    linarith
  have s2 : (k + 2 - ε * (1 + g - k)) * (e * X) ≤ hπ + (hπ + e * X + h_step_hyp_42606) * δ + c + (1 + g - k) * s * d' := by
    have := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ g - k)
    linarith
  have witt_subspace_eq_lem_2272 : (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * X ≤ ((1 + δ) * k + 2 * δ * s) * abelianHeightsDef_396 + ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) := by
    have a := mul_le_mul_of_nonneg_left s1 (by linarith : (0 : ℝ) ≤ 1 + δ)
    have b := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 prop_fld_1244.le
    have hcd : c * d' ≤ c * s := mul_le_mul_of_nonneg_left hd hc
    have h_le_hyp_3746 : (1 + δ) * (c * d') ≤ (1 + δ) * (c * s) := mul_le_mul_of_nonneg_left hcd (by linarith)
    have artin_galois_eq_lem_3870 : (1 + g - k) * s * d' ≤ (1 + g) * s * s := by
      have : (1 + g - k) * s * d' ≤ (1 + g - k) * s * s :=
        mul_le_mul_of_nonneg_left hd (mul_nonneg (by linarith) (Nat.cast_nonneg s))
      have h2 : ((1 : ℝ) + g - k) * s * s ≤ (1 + g) * s * s := by
        have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) + g - k ≤ 1 + g) (by positivity : (0 : ℝ) ≤ s * s)
        linarith
      linarith
    have key : e * ((4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * X) ≤ e * (((1 + δ) * k + 2 * δ * s) * abelianHeightsDef_396 + ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s)) := by
      have zmodDef_180 : 2 * δ * s * X ≤ 2 * δ * s * (e * X) := by
        have : X ≤ e * X := by have := mul_le_mul_of_nonneg_right he hX; linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have coreArithmeticDef_430 : 2 * δ * s * abelianHeightsDef_396 ≤ 2 * δ * s * (e * abelianHeightsDef_396) := by
        have : abelianHeightsDef_396 ≤ e * abelianHeightsDef_396 := by have := mul_le_mul_of_nonneg_right he h_discr_eq_hyp_4; linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h_le_hyp_3080 : (1 + δ) * (c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s ≤
          e * ((1 + δ) * (c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) := by
        have : 0 ≤ (1 + δ) * (c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s := by positivity
        have := mul_le_mul_of_nonneg_right he this
        linarith
      linarith
    exact le_of_mul_le_mul_left key (by linarith)
  have mvpoly_poly_tot_deg_le_lem_206 : (1 + δ) * (k * δ + ε) ≤ 9 / 8 * (1 / 8 + 1 / 50) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have h_le_hyp_1352 : 3 ≤ (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by linarith
  have f1 : (g : ℝ) * (ε * (1 + g - k)) ≤ u / 100 := by
    have := mul_le_mul_of_nonneg_left hgg hε0.le
    linarith
  have linear_recurrence_eq_lem_360 : (g : ℝ) * ε ≤ u / 100 := by
    have := mul_le_mul_of_nonneg_left hgg' hε0.le
    linarith
  have f2 : (g : ℝ) * (k * δ) ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hgk prop_fld_1244.le
    linarith
  have linear_recurrence_eq_lem_228 : (g : ℝ) * δ ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hg2 prop_fld_1244.le
    linarith
  have linear_recurrence_eq_lem_836 : (g : ℝ) * (δ * s) ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h_step_hyp_12936 prop_fld_1244.le
    linarith
  have linear_recurrence_iff_lem_14 : (g : ℝ) * ((1 + δ) * (k * δ + ε)) ≤ 9 / 8 * (g * (k * δ) + g * ε) := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 + δ ≤ 9 / 8)
      (by positivity : (0 : ℝ) ≤ g * (k * δ + ε))
    linarith
  have core_arithmetic_eq_lem_2278 : (s : ℝ) * δ ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq prop_fld_1244.le
    linarith
  have core_arithmetic_eq_lem_20046 := mul_le_mul_of_nonneg_left h_le_hyp_1352 hu0.le
  have h_step_hyp_40716 : 2 * ((1 + δ) * k + 2 * δ * s) ≤ ((g : ℝ) / 2 + u) * (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by
    linarith only [h_le_hyp_508, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, core_arithmetic_eq_lem_2278, core_arithmetic_eq_lem_20046, h_step_hyp_28582, h_le_hyp_11820, hu0]
  have hK1 : 0 ≤ (10 * ((s : ℝ) + 1) ^ 3 * (c + 1)) := by positivity
  have hRK : 2 * ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) ≤ (10 * ((s : ℝ) + 1) ^ 3 * (c + 1)) * (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by
    have a : ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) ≤ (10 * ((s : ℝ) + 1) ^ 3 * (c + 1)) := by
      have matrix_linear_eq_lem_4104 : (k : ℝ) * c ≤ s * c := mul_le_mul_of_nonneg_right (h_le_hyp_508.trans hgs') hc
      have mvpoly_poly_eq_lem_1986 : (1 + δ) * (k * c + c * s) ≤ 9 / 8 * (2 * (s * c)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      have polynomial_rings_exists_lem_690 : (s : ℝ) * c ≤ ((s : ℝ) + 1) ^ 3 * c := mul_le_mul_of_nonneg_right (by linarith [h_eq_hyp_6982]) hc
      have core_arithmetic_le_lem_4402 : c ≤ ((s : ℝ) + 1) ^ 3 * c := by
        have := mul_le_mul_of_nonneg_right val_fld_2352 hc; linarith
      have coreArithmeticDef_306 : δ * s ≤ 1 / 8 := by linarith
      linarith only [matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, coreArithmeticDef_306, hc]
    have := mul_le_mul_of_nonneg_left h_le_hyp_1352 hK1
    linarith only [a, this, hK1]
  have hP0 : 0 < (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by linarith
  have fin : (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * (2 * X) ≤ (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * (((g : ℝ) / 2 + u) * abelianHeightsDef_396 + (10 * ((s : ℝ) + 1) ^ 3 * (c + 1))) := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_40716 h_discr_eq_hyp_4
    linarith only [witt_subspace_eq_lem_2272, this, hRK]
  exact le_of_mul_le_mul_left fin hP0

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.AbelianHeightsNs546
