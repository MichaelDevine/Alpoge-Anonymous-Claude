module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois76
public import Proofs.ArtinGalois.ArtinGaloisNs1214ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs1214ArtinGaloisLePart2
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNePart6

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ArtinGaloisNs662.card_le_lem_1202 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) (hc : 2 ≤ E.matrixDef_284) :
    norm_integral_eq_of_measurable_lem F.B ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T := by
  have h_eq_hyp_5914 := F.artin_galois_le_lem_3760
  have hU := F.X.matrix_linear_eq_of_zmod_lem_106 0 (Nat.zero_le _)
  have h3 := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hU)
  have hX : MatrixLinearNs1134 (F.X.X 0) := (convex_measure_iff_lem_316.1 h3).1 ⟨0, by omega⟩
  exact ArtinGaloisNs36.card_le_lem_448 E.ℛ (by omega) hc
    ⟨h_eq_hyp_5914.1, h_eq_hyp_5914.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_eq_hyp_5914.2.2.2.1⟩ h_eq_hyp_5914.2.2.2.2 hX

theorem artin_galois_le_lem_1740 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      F.γ - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu_2 F.u) := by
  intro k
  obtain ⟨c₁, core_arithmetic_exists_lem_630⟩ := ArtinGaloisNs1214.artin_galois_le_lem_2502 hH
  obtain ⟨c₂, h_eq_hyp_1620⟩ := ArtinGaloisNs1214.artin_galois_le_lem_762 hH (k + 1)
  refine ⟨0, max (max c₁ c₂) (2 * k + 8), ?_⟩
  intro E hE F _
  have val_fld_2826 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have val_fld_1674 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have val_fld_2138 : E.ConvexMeasureSitesNs2 (2 * k + 8) := hE.mono (le_max_right _ _)
  have h_le_hyp_9648 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  have h_le_hyp_10418 : E.Z ^ (2 * k + 8) ≤ E.sc.T := val_fld_2138.2.1
  have val_fld_2864 : 0 < E.sc.T := lt_of_lt_of_le (by positivity) h_le_hyp_10418
  have hβ : 0 < E.g.β := E.g.val_fld_5168
  have hchain : ∀ n : ℕ, n ≤ F.r → dist (E.S.nu_2 (E.A • ArtinGaloisNs1214.coreArithmeticDef_1216 F n)) (E.S.nu_2 (E.A • ArtinGaloisNs1214.coreArithmeticDef_1216 F 0)) ≤
      n * (E.g.β / E.sc.T) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      calc dist (E.S.nu_2 (E.A • ArtinGaloisNs1214.coreArithmeticDef_1216 F (n + 1))) (E.S.nu_2 (E.A • ArtinGaloisNs1214.coreArithmeticDef_1216 F 0))
          ≤ dist (E.S.nu_2 (E.A • ArtinGaloisNs1214.coreArithmeticDef_1216 F (n + 1))) (E.S.nu_2 (E.A • ArtinGaloisNs1214.coreArithmeticDef_1216 F n)) +
            dist (E.S.nu_2 (E.A • ArtinGaloisNs1214.coreArithmeticDef_1216 F n)) (E.S.nu_2 (E.A • ArtinGaloisNs1214.coreArithmeticDef_1216 F 0)) := dist_triangle _ _ _
        _ ≤ E.g.β / E.sc.T + n * (E.g.β / E.sc.T) := add_le_add (core_arithmetic_exists_lem_630 E val_fld_2826 F n (by omega)) (ih (by omega))
        _ = ((n + 1 : ℕ) : ℝ) * (E.g.β / E.sc.T) := by push_cast; ring
  have hd := hchain F.r le_rfl
  rw [ArtinGaloisNs1214.artin_galois_lt_lem_524]
  have hvol : ∀ y, E.S.convex_measure_eq_lem_7024 (E.S.nu_2 y) = 0 := fun y => (E.S.norm_iff_lem.abs_eq_zero_lem_218 y y).2.1
  have hlip : |E.S.b F.B (E.S.nu_2 (E.A • ArtinGaloisNs1214.coreArithmeticDef_1216 F F.r)) - E.S.b F.B (E.S.nu_2 (E.A • ArtinGaloisNs1214.coreArithmeticDef_1216 F 0))| ≤
      2 * norm_integral_eq_of_measurable_lem F.B * dist (E.S.nu_2 (E.A • ArtinGaloisNs1214.coreArithmeticDef_1216 F F.r)) (E.S.nu_2 (E.A • ArtinGaloisNs1214.coreArithmeticDef_1216 F 0)) :=
    E.S.norm_iff_lem.abs_le_lem_950 F.B (hvol (E.A • ArtinGaloisNs1214.coreArithmeticDef_1216 F F.r)) (hvol (E.A • ArtinGaloisNs1214.coreArithmeticDef_1216 F 0))
  have hg := h_eq_hyp_1620 E val_fld_1674 F
  set b := norm_integral_eq_of_measurable_lem F.B with h_step_hyp_47810
  set rr : ℝ := (F.r : ℝ) with h_step_hyp_33042
  set d : ℝ := (Fintype.card E.w.D : ℝ) with h_abs_hyp_130
  have polynomial_rings_eq_lem_496 : 0 ≤ b := convex_measure_eq_zero_lem_728 _
  have hb2 : b ^ 2 ≤ 2 * d * E.sc.T := F.card_le_lem_1202 (le_trans (by omega) val_fld_2138.1)
  have hr0 : 0 ≤ rr := Nat.cast_nonneg _
  have h_lin_indep_hyp_70 : rr ≤ E.Z := le_trans (Nat.cast_le.2 F.r_le) F.prop_fld_1690
  have h_step_hyp_33460 : d ≤ E.Z := by
    have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
      one_add_mul_le_pow (by norm_num) _
    have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.core_arithmetic_le_lem_6742
    have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) hP _
    have h3 := E.pow_le
    norm_num at h1
    linarith
  have e1 : b ^ 2 * rr ^ 2 ≤ 2 * E.sc.T * E.Z ^ 3 := by
    have norm_le_lem_480 : rr ^ 2 ≤ E.Z ^ 2 := pow_le_pow_left₀ hr0 h_lin_indep_hyp_70 2
    calc b ^ 2 * rr ^ 2 ≤ (2 * d * E.sc.T) * E.Z ^ 2 := mul_le_mul hb2 norm_le_lem_480 (sq_nonneg _) (by positivity)
      _ ≤ (2 * E.Z * E.sc.T) * E.Z ^ 2 := by gcongr
      _ = 2 * E.sc.T * E.Z ^ 3 := by ring
  have e2 : 32 * E.Z ^ (2 * k + 3) ≤ E.sc.T := by
    have h5 : (32 : ℝ) ≤ E.Z ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_le_hyp_9648 5
      norm_num at this ⊢
      linarith
    calc 32 * E.Z ^ (2 * k + 3) ≤ E.Z ^ 5 * E.Z ^ (2 * k + 3) := by gcongr
      _ = E.Z ^ (2 * k + 8) := by ring
      _ ≤ E.sc.T := h_le_hyp_10418
  have matrix_linear_eq_lem_9940 : (4 * b * rr * E.Z ^ k) ^ 2 ≤ E.sc.T ^ 2 := by
    calc (4 * b * rr * E.Z ^ k) ^ 2 = 16 * (b ^ 2 * rr ^ 2) * E.Z ^ (2 * k) := by ring
      _ ≤ 16 * (2 * E.sc.T * E.Z ^ 3) * E.Z ^ (2 * k) := by gcongr
      _ = E.sc.T * (32 * E.Z ^ (2 * k + 3)) := by ring
      _ ≤ E.sc.T * E.sc.T := by gcongr
      _ = E.sc.T ^ 2 := by ring
  have h_eq_hyp_322 : 4 * b * rr * E.Z ^ k ≤ E.sc.T := by
    have h0 : 0 ≤ 4 * b * rr * E.Z ^ k := by positivity
    nlinarith
  have h_le_hyp_5686 : 0 < E.Z ^ k := pow_pos h_diff_hyp k
  have h1 : 2 * b * (rr * (E.g.β / E.sc.T)) ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    rw [show 2 * b * (rr * (E.g.β / E.sc.T)) = E.g.β * (2 * b * rr) / E.sc.T by ring, div_le_iff₀ val_fld_2864]
    calc E.g.β * (2 * b * rr) = E.g.β * (E.Z ^ k)⁻¹ * (2 * b * rr * E.Z ^ k) := by field_simp
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ * (E.sc.T / 2) := by gcongr; linarith
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 * E.sc.T := by ring
  have h2 : E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    rw [pow_succ, mul_inv]
    have h_step_hyp_14122 : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ h_diff_hyp (by norm_num)]; linarith
    calc E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ E.g.β * ((E.Z ^ k)⁻¹ * (1 / 2)) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 := by ring
  have hl := (abs_le.1 hlip).1
  have supp_coeff_le_of_mvpoly_poly_lem_80 : 2 * b * dist (E.S.nu_2 (E.A • ArtinGaloisNs1214.coreArithmeticDef_1216 F F.r)) (E.S.nu_2 (E.A • ArtinGaloisNs1214.coreArithmeticDef_1216 F 0)) ≤
      2 * b * (rr * (E.g.β / E.sc.T)) := by gcongr
  have hg' : F.γ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.S.b F.B (E.S.nu_2 (E.A • ArtinGaloisNs1214.coreArithmeticDef_1216 F 0)) := hg
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end
