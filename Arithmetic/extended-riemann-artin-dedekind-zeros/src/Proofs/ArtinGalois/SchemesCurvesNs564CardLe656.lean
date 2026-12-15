module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois1584
public import Proofs.ArtinGalois.SchemesCurvesNs564CardLe678

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2074

theorem card_le_lem_656 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → ConvexMeasureNs884 L) (s : ConvexMeasureNs884 L) (mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 : ι → ℕ) [∀ i, NeZero (mvpoly_poly_tot_deg_eq_lem_10 i)] [∀ i, NeZero (h_step_hyp_62858 i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i)) (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (a i) (mvpoly_poly_tot_deg_eq_lem_10 i)) → (∀ i, E.ArtinGaloisNs1154 m s (h_step_hyp_62858 i)) →
      (∀ i τ j μ, a i τ j μ ≤ s τ j μ) → (∀ i, h_step_hyp_62858 i * E.Υ ≤ mvpoly_poly_tot_deg_eq_lem_10 i) →
      MatrixLinearNs1134 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      dist (E.S.zmodZmodDef (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 (fun i => computable_eq_lem_108 (X i) (D i)) ⊞₂ E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D))
        (E.S.zmodZmodDef (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 X ⊞₂ E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 2, fun E hE ι _ _ m a s mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 _ _ X D hι haf polynomial_rings_eq_of_mvpoly_poly_lem_1140 hle hq hXD => ?_⟩
  obtain ⟨hc, hZT, -⟩ := hE
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_le_hyp_15070 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ val_fld_588 (by omega)) hZT
  have h_step_hyp_27180 : 2 * (Fintype.card ι : ℝ) ≤ E.sc.T := by
    have h1 : E.Z ^ (κ + 1) ≤ E.sc.T := le_trans (pow_le_pow_right₀ val_fld_588 (by omega)) hZT
    have h2 : 2 * E.Z ^ κ ≤ E.Z ^ (κ + 1) := by
      rw [pow_succ]
      nlinarith [pow_pos h_diff_hyp κ, E.prop_fld_1142]
    linarith
  have hc1 : 1 ≤ E.matrixDef_284 := by omega
  have core_arithmetic_prop_of_prime_lem_8 : ∀ {b : ConvexMeasureNs884 L} {q : ℕ}, E.ArtinGaloisNs1154 m b q → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m b :=
    fun h => ⟨h.1, h.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h.2.2.2.1⟩
  have h_eq_hyp_2926 : ∀ i, card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (computable_eq_lem_108 (X i) (D i)) o ≠
      E.w.artinGaloisDef_1058 1 (X i) o + (fun _ => (-1 : 𝓞 L)) i * E.w.artinGaloisDef_1058 1 (D i) o) ≤ E.sc.τ / 8 := by
    intro i
    have hw := (ArtinDedekindLSeries.ArtinGaloisNs36.card_ne_lem_4 (X i) (D i) (artin_galois_prop_lem_922 hXD i)
      (fun y => -core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) y) (ArtinGaloisNs2372 := h_step_hyp_62858 i) (fun δ => artin_galois_le_lem_256 E δ)).2
    rw [artin_galois_eq_lem_4344]
    refine le_trans (le_of_eq (CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun o => ?_)) (le_trans hw ?_)
    · beta_reduce
      rw [neg_one_mul]
    · have hqX : (0 : ℝ) < mvpoly_poly_tot_deg_eq_lem_10 i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (mvpoly_poly_tot_deg_eq_lem_10 i))
      have h_lt_hyp_598 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.Υ)
      have h_ideal_mem_hyp_54 : ((h_step_hyp_62858 i : ℕ) : ℝ) * (E.Υ : ℝ) ≤ mvpoly_poly_tot_deg_eq_lem_10 i := by exact_mod_cast hq i
      have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
      have log_height_le_lem_26 : (Fintype.card E.w.D :  ℝ) * ((h_step_hyp_62858 i : ℕ) : ℝ) / mvpoly_poly_tot_deg_eq_lem_10 i ≤ (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) := by
        rw [div_le_div_iff₀ hqX h_lt_hyp_598]
        nlinarith [mul_le_mul_of_nonneg_left h_ideal_mem_hyp_54 core_arithmetic_exists_lem_828]
      exact le_trans log_height_le_lem_26 (card_le_lem_678       E hc1 h_le_hyp_15070)
  have h_coeff_eq_hyp_48 := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_prop_of_card_lem_42 E.ℛ (q := mvpoly_poly_tot_deg_eq_lem_10) (q' := h_step_hyp_62858) (q'' := mvpoly_poly_tot_deg_eq_lem_10) (a := a) (a' := fun _ => s)
    h_step_hyp_27180 hc1 (fun i => core_arithmetic_prop_of_prime_lem_8 (haf i)) (fun i => core_arithmetic_prop_of_prime_lem_8 (polynomial_rings_eq_of_mvpoly_poly_lem_1140 i)) hle (fun i => (haf i).2.2.2.2) (fun i => (polynomial_rings_eq_of_mvpoly_poly_lem_1140 i).2.2.2.2)
    (fun i => (haf i).2.2.2.2) (X := X) (Y := D) (X' := fun i => computable_eq_lem_108 (X i) (D i)) hXD (artin_galois_eq_lem_5214 hXD)
    (fun _ => -1) (fun _ => Or.inr rfl) h_eq_hyp_2926
  have he1 : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
  have h_lt_hyp_1728 : 0 < E.sc.T := by linarith
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega))) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (pow_pos h_diff_hyp k) (pow_le_pow_left₀ h_diff_hyp.le h_le_hyp_15070 k)
  calc _ ≤ _ := E.S.res.core_arithmetic_le_of_prime_lem_46 _ _
    _ ≤ _ := h_coeff_eq_hyp_48
    _ ≤ _ := h_ideal_eq_hyp_18

end ArtinGaloisNs2074

end ArtinDedekindLSeries.SchemesCurvesNs564

end
