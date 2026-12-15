module

public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGalois458
public import Proofs.ArtinGalois.ArtinGaloisNs2912ArtinGaloisLt
public import Proofs.ArtinGalois.ArtinGaloisNs2912ArtinGaloisLe
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsLe1342

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414.ArtinGaloisNs1954.ArtinGaloisNs1522
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem artin_galois_lt_lem_422 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.prop_fld_324
  have hq : 0 < (E.CoreArithmeticNs2718 - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.finrank_lt_of_prime_lem_2; omega) hm
  show F.i < F.i + (E.CoreArithmeticNs2718 - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.CoreArithmeticNs2718 - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem artin_galois_le_lem_1950 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs3050, ∀ j : Fin F.M,
      norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j)) ^ 2 - (E.Z ^ k)⁻¹ ≤
        tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j)) (E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 j)) := by
  intro k
  obtain ⟨c₁, hc₁⟩ := ArtinGaloisNs2912.artin_galois_eq_lem_1042 (L := L)
  refine ⟨c₁ + k + 6, ?_⟩
  intro E hE F j
  classical
  have hcR : c₁ + k + 6 ≤ E.matrixDef_284 := hE.1
  have hZc : E.Z ^ (c₁ + k + 6) ≤ E.sc.T := hE.2.1
  have hm1 : 1 ≤ F.m := F.prop_fld_1336
  have hmn : F.m ≤ E.sc.n := F.m_le_n
  have hq₁ : ArtinDedekindLSeries.ConvexMeasureNs1540 E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have hXs : MatrixLinearNs1134 (fun ω k' => F.CombinatoricsGraphNs270 k' ω) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := F.X) (E' := fun ω k' => F.CombinatoricsGraphNs270 k' ω) F.deriv_norm_eventually_lem
  have h_step_hyp_25760 : MatrixLinearNs1134 (F.CombinatoricsGraphNs270 j) := ((convex_measure_iff_lem_316 (E := F.CombinatoricsGraphNs270)).mp hXs).1 j
  have core_arithmetic_prop_of_prime_lem_8 : ∀ a : ConvexMeasureNs884 L, ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m a → ArtinDedekindLSeries.ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m a :=
    fun a h => ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h⟩
  set a' : ConvexMeasureNs884 L := E.IsSubmoduleIffPred (artinGaloisDef_1080 F.V.1 F.V.2 F.r) with ha'
  have h_step_hyp_62040 : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m a' := ArtinGaloisNs1624.convex_measure_le_lem_3034 E fun τ' j' => by
    simp only [artinGaloisDef_1080]
    split_ifs
    · exact F.r_le
    · exact Nat.zero_le _
  have hsum : F.s = F.y + a' := by
    have hV := artin_galois_lt_lem_422 F
    funext τ' k' μ
    simp only [ArtinGaloisNs3050.s, ArtinGaloisNs3050.y, ha', SchemesCurvesNs564.IsSubmoduleIffPred, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [artinGaloisDef_1080]
    split_ifs <;> simp_all <;> omega
  have h_step_hyp_5276 := core_arithmetic_prop_of_prime_lem_8 _ (ArtinGaloisNs2912.artin_galois_eq_lem_1854 F)
  have h_step_hyp_35408 := core_arithmetic_prop_of_prime_lem_8 _ h_step_hyp_62040
  have hTs : ArtinDedekindLSeries.ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m (F.y + a') := hsum ▸ core_arithmetic_prop_of_prime_lem_8 _ (ArtinGaloisNs2912.artin_galois_le_lem_3778 F)
  set u := E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j) with hu
  set v := E.ℛ.matrix_linear_exists_lem_470 a' F.q₁ (F.CombinatoricsGraphNs270 j) with core_arithmetic_eq_lem_15176
  set s' := E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 j) with hs'
  have hd : dist (u ⊞₂ v) s' ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [dist_comm, hs', hsum]
    exact ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_le_lem_3156 E.ℛ (by omega) h_step_hyp_5276 h_step_hyp_35408 hTs hq₁ h_step_hyp_25760
  have hneg : -(E.sc.e * E.sc.T ^ 2) ≤ tensorLiouvilleDef_126 u v :=
    ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_le_lem_1428 E.ℛ (by omega) h_step_hyp_5276 h_step_hyp_35408 hq₁ hq₁ h_step_hyp_25760 h_step_hyp_25760
  have prod_prop_lem := convex_measure_le_lem_3684 u u v
  have ideal_mem_lem_130 := convex_measure_eq_zero_lem_266 u
  have hlip := convex_measure_le_lem_66 u (u ⊞₂ v) s'
  have h_step_hyp_41780 : norm_integral_eq_of_measurable_lem u ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T :=
    ArtinDedekindLSeries.ArtinGaloisNs36.card_le_lem_448 E.ℛ (by omega) (by omega) h_step_hyp_5276 hq₁ h_step_hyp_25760
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ val_fld_588 (by omega : c₁ + k + 6 ≠ 0)).trans hZc
  have h_step_hyp_33460 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h5 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.core_arithmetic_le_lem_6742
    have h1 : (Fintype.card E.w.D : ℝ) ≤ 5 ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 5)).le
    exact h1.trans ((pow_le_pow_left₀ (by norm_num) h5 _).trans E.pow_le)
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
  have he0 : 0 ≤ E.sc.e := E.sc.polynomial_rings_lt_lem_40.le
  have core_arithmetic_le_lem_1142 : 0 ≤ norm_integral_eq_of_measurable_lem u := convex_measure_eq_zero_lem_728 u
  have h_eq_hyp_2426 : norm_integral_eq_of_measurable_lem u ≤ 1 + 2 * E.sc.T ^ 2 := by
    have h1 : norm_integral_eq_of_measurable_lem u ^ 2 ≤ 2 * E.sc.T ^ 2 := h_step_hyp_41780.trans (by nlinarith [h_step_hyp_33460, hZT])
    nlinarith
  have h_ne_zero_hyp_1368 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg he0 (sq_nonneg _)
  have val_fld_1524 : E.sc.e * E.sc.T ^ 2 * (2 + 2 * E.sc.T ^ 2) ≤ (E.Z ^ k)⁻¹ := by
    have h_lt_hyp_1880 : 0 < E.Z ^ k := pow_pos (by linarith) k
    rw [inv_eq_one_div, le_div_iff₀ h_lt_hyp_1880]
    have h1 : E.Z ^ k ≤ E.sc.T ^ k := pow_le_pow_left₀ (by linarith) hZT k
    have h2 : 2 + 2 * E.sc.T ^ 2 ≤ 4 * E.sc.T ^ 2 := by nlinarith
    have h3 : 4 * E.sc.T ^ (k + 4) ≤ E.sc.T ^ E.matrixDef_284 := by
      calc 4 * E.sc.T ^ (k + 4) ≤ E.sc.T * E.sc.T ^ (k + 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
        _ = E.sc.T ^ (k + 5) := by ring
        _ ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 : E.sc.e * E.sc.T ^ E.matrixDef_284 ≤ 1 := by
      rw [← le_div_iff₀ (pow_pos (by linarith) _), one_div]
      exact he
    calc E.sc.e * E.sc.T ^ 2 * (2 + 2 * E.sc.T ^ 2) * E.Z ^ k
        ≤ E.sc.e * E.sc.T ^ 2 * (4 * E.sc.T ^ 2) * E.sc.T ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 h_ne_zero_hyp_1368) h1 h_lt_hyp_1880.le (mul_nonneg h_ne_zero_hyp_1368 (by positivity))
      _ = E.sc.e * (4 * E.sc.T ^ (k + 4)) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.matrixDef_284 := mul_le_mul_of_nonneg_left h3 he0
      _ ≤ 1 := h4
  have mvpoly_poly_tot_deg_le_lem_206 : norm_integral_eq_of_measurable_lem u * dist (u ⊞₂ v) s' ≤ (1 + 2 * E.sc.T ^ 2) * (E.sc.e * E.sc.T ^ 2) :=
    mul_le_mul h_eq_hyp_2426 hd dist_nonneg (by positivity)
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414.ArtinGaloisNs1954.ArtinGaloisNs1522

end
