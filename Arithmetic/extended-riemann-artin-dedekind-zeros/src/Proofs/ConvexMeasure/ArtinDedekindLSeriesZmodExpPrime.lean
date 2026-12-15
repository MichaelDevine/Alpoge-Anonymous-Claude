module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1202ExpMem2
public import Proofs.ConvexMeasure.ConvexMeasureNs1202ExpSumMem
public import Proofs.ConvexMeasure.ConvexMeasureNs1202ConvexMeasure1156
public import Proofs.ConvexMeasure.ConvexMeasureNs1202LogSumLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1202ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs832LogLe48
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs1202 CoreArithmeticNs832

set_option maxHeartbeats 800000 in
theorem zmod_prop_of_exp_prime_lem (hH : IsExpGaloisExistsPred) : ∃ c₂ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : CombinatoricsGraphNs232), IsArtinGaloisEqPred1330 w.A →
    ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ), CoreArithmeticNs2922 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (A : Finset σ) (Ps : Finset Nat.Primes),
      (∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T) →
    ∀ X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1), MatrixLinearNs1134 (fun ω k => X k ω) →
      -(2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β * S ^ c₂) -
          (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 3 ≤
        ∑ P ∈ Ps, Real.log P * (w.IsZmodPrimeEqPred P (w.zmodDef_132 N J X) (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω P A X) -
          N * ∑ α ∈ A, (sumIntegralDef_12 sc.n (a α) - g.β / z ^ 2)) := by
  obtain ⟨h_step_hyp_27600, c₀, hG⟩ := prime_le_lem_70 hH
  obtain ⟨h_step_hyp_45968, cN, h_det_le_hyp⟩ := zmod_eq_of_log_card_lem hH 10
  obtain ⟨linearRecurrenceDef_38, matrix_eq_zero_lem_168⟩ := convex_measure_eq_lem_6652 hH c₀ cN
  refine ⟨h_step_hyp_27600 + 2 * h_step_hyp_45968 + 33, linearRecurrenceDef_38 + c₀ + cN + 1, ?_⟩
  intro c' hc' w hiso sc g S z hM σ _ _ N a q Ω _ hF J A Ps hPs X hX
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := hM.prop_fld_696.trans hM.core_arithmetic_le_lem_4808
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_55652 : sc.T ^ c' ≤ g.β := hM.exp_eventually_lem_18.2.2.2.1
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ (by linarith)) h_step_hyp_55652
  have h_log_le_hyp_616 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have h_log_sum_le_hyp_2 : 0 ≤ ∑ P ∈ Ps, Real.log P := Finset.sum_nonneg fun P _ => h_log_le_hyp_616 P
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    subst hA
    have hc : Fintype.card σ = 0 := Fintype.card_eq_zero
    have h0 : ∀ P : Nat.Primes, w.IsZmodPrimeEqPred P (w.zmodDef_132 N J X) (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω P ∅ X) = 0 := by
      intro P
      rw [convex_measure_eq_zero_of_zmod_lem_4 w N J X]
      exact mvpoly_poly_eq_lem_1076 w P _
    simp [h0, hc]
  obtain ⟨α₀⟩ := hσ
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hF.convex_measure_le_lem_1188
  have h_supp_coeff_mem_hyp_2 : 1 ≤ N := by exact_mod_cast hN1
  have h_step_hyp_44056 : (N : ℝ) ≤ sc.T := hF.exp_le_lem_612.trans (by
    calc sc.T ^ (1 / 10 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_card_hyp_100 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨α₀⟩
  set M : ℝ := ((Fintype.card σ * N : ℕ) : ℝ) with h_step_hyp_22732
  have h_ne_zero_hyp_806 : M = (Fintype.card σ : ℝ) * N := by rw [h_step_hyp_22732]; push_cast; ring
  have hM1 : (1 : ℝ) ≤ M := by rw [h_ne_zero_hyp_806]; nlinarith
  have hNM : (N : ℝ) ≤ M := by rw [h_ne_zero_hyp_806]; nlinarith
  have h_mem_hyp_2498 : (A.card : ℝ) * N ≤ M := by
    rw [h_ne_zero_hyp_806]
    have : (A.card : ℝ) ≤ Fintype.card σ := by exact_mod_cast Finset.card_le_univ A
    nlinarith
  have h_log_height_hyp_12 : Real.log sc.T ≤ z := by
    have h_step_hyp_14296 : (1 : ℝ) ≤ Ω α₀ := by
      have coeff_ne_zero_of_val_lem : Ω α₀ ≠ 0 := fun h => by
        have hd := hF.prop_fld_1414 α₀
        rw [h, zero_dvd_iff] at hd
        exact NeZero.ne (q α₀) hd
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr coeff_ne_zero_of_val_lem
    have h_step_hyp_6192 : sc.T ≤ q α₀ := calc
      sc.T = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ c' := pow_le_pow_right₀ (by linarith) (by omega)
      _ = sc.T ^ c' * 1 := (mul_one _).symm
      _ ≤ sc.T ^ c' * Ω α₀ := by gcongr
      _ ≤ q α₀ := hF.prop_fld_964 α₀
    exact (Real.log_le_log (by linarith) h_step_hyp_6192).trans (hF.log_le_fld_12 α₀)
  have h_step_hyp_3496 : z ≤ S := hM.core_arithmetic_le_lem_4808
  have h_le_hyp_10926 : (100 : ℝ) ≤ z := hM.prop_fld_696
  have hnz : (sc.n : ℝ) ≤ z := hM.inj_le_lem_42
  have h_exp_le_hyp_34 : Real.exp (g.K * g.η) ≤ 2 := hM.exp_le_of_log_lem_10
  have h_lt_hyp_828 : g.η ≤ (z ^ 3)⁻¹ := hM.prop_fld_1322
  set L : ℕ := ⌈S ^ 7⌉₊ with h_log_abs_hyp_20
  have val_fld_5668 : S ^ 7 ≤ L := Nat.le_ceil _
  have h_norm_le_hyp_38 : (1 : ℝ) ≤ S ^ 7 := one_le_pow₀ hS1
  have hL2 : (L : ℝ) ≤ 2 * S ^ 7 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 7 by positivity)
    linarith
  have val_fld_2546 : S ^ 6 ≤ (L : ℝ) := (pow_le_pow_right₀ hS1 (by norm_num)).trans val_fld_5668
  have h_mem_hyp_3158 : (1 : ℝ) ≤ L := h_norm_le_hyp_38.trans val_fld_5668
  have h_lt_hyp_998 : (0 : ℝ) < L := by linarith
  have h_le_hyp_4858 : 1 ≤ L := by exact_mod_cast h_mem_hyp_3158
  obtain ⟨sc', hn', hT', hY', prop_fld_1538, hMN, h_mem_hyp_2728, h_step_hyp_47996⟩ := matrix_eq_zero_lem_168 c' (by omega) w sc g S z hM σ N a q Ω hF J L val_fld_5668 hL2
  set t := expDef_66 sc g with h_step_hyp_45322
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by
    simp only [h_step_hyp_45322, expDef_66]
    have := g.val_fld_5168
    positivity
  have polynomial_rings_eq_lem_2624 : t ≤ 2 * z * g.β := by
    simp only [h_step_hyp_45322, expDef_66]
    have := g.val_fld_5168
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 := by gcongr
      _ = 2 * z * g.β := by ring
  have hθ : ∀ l : Fin L, (0 : ℝ) ≤ (((l : ℕ) : ℝ) + 1) / L := fun l => by positivity
  have h_step_hyp_24042 : ∀ (l : Fin L) α, ConvexMeasureNs1910 sc.n (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).convex_measure_eq_lem_2594 ∧
      g.CoreArithmeticNs2604 (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).convex_measure_eq_lem_2594 ∧
      ∀ m μ, (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).convex_measure_eq_lem_2594 m μ ≤ 1 :=
    fun l α => convex_measure_le_lem_2542 (J α).convex_measure_eq_lem_2594 (hF.tiles α) (hθ l)
  have hqc : ∀ k : ℕ, k ≤ c' → ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ q α := by
    intro k hk α
    have h_mem_hyp_3552 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
    have deriv_coeff_nat_deg_le_lem_6 : (g.β * sc.T) ^ k ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_mem_hyp_3552 hk
    rcases le_or_gt 0 (sc.Y ^ sc.n) with h_mem_hyp_2608 | h_mem_hyp_2608
    · exact le_trans (mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 h_mem_hyp_2608) (hF.artin_galois_le_lem_504 α)
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h_mem_hyp_2608.le (by positivity)
      exact this.trans (Nat.cast_nonneg _)
  have h_finite_hyp_214 : ∀ l : Fin L,
      Frame c' sc' g S z N (fun α => (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).convex_measure_eq_lem_2594) q Ω :=
    fun l => ⟨hF.card_le, hF.convex_measure_le_lem_1188, by rw [hT']; exact hF.exp_le_lem_612, fun α => (h_step_hyp_24042 l α).2.1,
      by rw [hY', hn', hT']; exact hF.artin_galois_le_lem_504, hF.log_le_fld_12, hF.prop_fld_1414, by rw [hT']; exact hF.prop_fld_964,
      by rw [hT']; exact hF.exp_le_fld_12⟩
  have htd : expDef_66 sc' g = t := by simp only [h_step_hyp_45322, expDef_66, hn']
  have h_step_hyp_36476 : ∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc'.T := by rw [hT']; exact hPs
  let ν : MatrixLinearNs110.ConvexMeasureNs w.A := ⟨Ps, fun P => (w.A.pl P).nu_2 (w.core_arithmetic_eq_lem_2 N t Ω P A X),
    fun P => ((w.A.pl P).abs_eq_zero_lem_218 (w.core_arithmetic_eq_lem_2 N t Ω P A X) (w.core_arithmetic_eq_lem_2 N t Ω P A X)).2.1⟩
  have hbs : ∀ y : w.A.M.F, zmodDef_96 ν y = ∑ P ∈ Ps, Real.log P * w.IsZmodPrimeEqPred P y (w.core_arithmetic_eq_lem_2 N t Ω P A X) :=
    fun y => rfl
  set h_log_sum_mem_hyp_8 := ∑ P ∈ Ps, Real.log P with h_step_hyp_8678
  have h_has_deriv_hyp_10 : ∀ l : Fin L, -(2 * M * g.β * S ^ h_step_hyp_27600) - h_log_sum_mem_hyp_8 * M * g.β / S ^ 4 ≤
      zmodDef_96 ν (w.zmodDef_132 N (fun α => h_mem_hyp_2728 α l) X) -
        h_log_sum_mem_hyp_8 * (N * ∑ α ∈ A, (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).expSumDef) := by
    intro l
    have h := hG c' (by omega) w hiso sc' g S z prop_fld_1538 σ N
      (fun α => convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)) q Ω (h_finite_hyp_214 l) (fun α i => rfl)
      (fun α i => by rw [hn']; exact convex_measure_le_lem_136 _ _ _ _ _) (fun α => h_mem_hyp_2728 α l) A Ps h_step_hyp_36476 X hX
    rw [htd] at h
    have e : ∑ P ∈ Ps, Real.log P * (w.IsZmodPrimeEqPred P (w.zmodDef_132 N (fun α => h_mem_hyp_2728 α l) X) (w.core_arithmetic_eq_lem_2 N t Ω P A X) -
        N * ∑ α ∈ A, (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).expSumDef) =
        zmodDef_96 ν (w.zmodDef_132 N (fun α => h_mem_hyp_2728 α l) X) -
          h_log_sum_mem_hyp_8 * (N * ∑ α ∈ A, (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).expSumDef) := by
      rw [hbs, h_step_hyp_8678, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun P _ => by ring
    linarith
  have h_step_hyp_49282 : ∀ l : Fin L, w.ConvexMeasureNs14 (w.zmodDef_132 N (fun α => h_mem_hyp_2728 α l) X) (2 * N * S ^ h_step_hyp_45968)
      (2 * N * g.β * S ^ h_step_hyp_45968) (2 * Real.sqrt N * (S ^ 10)⁻¹) := by
    intro l
    exact h_det_le_hyp w sc' g S z hMN σ hF.card_le _ (fun α => (h_step_hyp_24042 l α).2.1) q
      (by rw [hY', hn', hT']; exact hqc cN (by omega)) hF.log_le_fld_12 (fun α => h_mem_hyp_2728 α l) N h_supp_coeff_mem_hyp_2
      (by rw [hT']; exact h_step_hyp_44056) X hX
  have h_step_hyp_21172 : (0 : ℝ) < z := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_ne_zero_hyp_1696 : (0 : ℝ) < g.β := g.val_fld_5168
  have h_eq_hyp_1274 : ∀ P ∈ Ps, (w.core_arithmetic_eq_lem_2 N t Ω P A X).integrable_integral_eq_of_tendsto_lem = 0 ∧
      norm_integral_eq_of_measurable_lem (w.core_arithmetic_eq_lem_2 N t Ω P A X) ≤ 4 * S ^ 2 * g.β * Real.sqrt M := by
    intro P hP
    obtain ⟨h0, h1⟩ := log_sqrt_eq_zero_of_prime_lem w N matrix_linear_exists_lem_1318 Ω P A X hX hF.log_le_fld_12
    refine ⟨h0, h1.trans ?_⟩
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
    have h_log_le_hyp_12 : Real.log P ≤ z := (Real.log_le_log (by linarith) (hPs P hP).2).trans h_log_height_hyp_12
    have core_arithmetic_prop_lem_2620 : (N : ℝ) * A.card * (Real.log P + z) ≤ M * (2 * S) := by
      have h2 : Real.log P + z ≤ 2 * S := by linarith
      have h3 : 0 ≤ Real.log P + z := by linarith [h_log_le_hyp_616 P]
      calc (N : ℝ) * A.card * (Real.log P + z) = (A.card * N) * (Real.log P + z) := by ring
        _ ≤ M * (2 * S) := mul_le_mul h_mem_hyp_2498 h2 h3 (by linarith)
    have det_eq_lem_132 : Real.sqrt (2 * S) ≤ 2 * S := by
      calc Real.sqrt (2 * S) ≤ Real.sqrt ((2 * S) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * S := Real.sqrt_sq (by linarith)
    calc t * Real.sqrt (N * A.card * (Real.log P + z)) ≤ (2 * z * g.β) * Real.sqrt (M * (2 * S)) :=
          mul_le_mul polynomial_rings_eq_lem_2624 (Real.sqrt_le_sqrt core_arithmetic_prop_lem_2620) (Real.sqrt_nonneg _) (by positivity)
      _ = (2 * z * g.β) * (Real.sqrt M * Real.sqrt (2 * S)) := by rw [Real.sqrt_mul (by linarith)]
      _ ≤ (2 * S * g.β) * (Real.sqrt M * (2 * S)) :=
          mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_left det_eq_lem_132 (Real.sqrt_nonneg _))
            (by positivity) (by positivity)
      _ = 4 * S ^ 2 * g.β * Real.sqrt M := by ring
  have h_step_hyp_57022 : logSumDef_12 ν ≤ h_log_sum_mem_hyp_8 * (4 * S ^ 2 * g.β * Real.sqrt M) := by
    have primeSpectrumIdealPrimeDef : logSumDef_12 ν = ∑ P ∈ Ps, Real.log P * dist ((w.A.pl P).nu_2 (w.core_arithmetic_eq_lem_2 N t Ω P A X)) Chain2.o := by
      simp only [logSumDef_12, ν]
    rw [primeSpectrumIdealPrimeDef, h_step_hyp_8678, Finset.sum_mul]
    refine Finset.sum_le_sum fun P hP => ?_
    have hd : dist ((w.A.pl P).nu_2 (w.core_arithmetic_eq_lem_2 N t Ω P A X)) Chain2.o = norm_integral_eq_of_measurable_lem (w.core_arithmetic_eq_lem_2 N t Ω P A X) := by
      rw [(w.A.pl P).abs_eq_zero_lem_38, combinatorics_graph_eq_lem_3636 (h_eq_hyp_1274 P hP).1]
    rw [hd]
    exact mul_le_mul_of_nonneg_left (h_eq_hyp_1274 P hP).2 (h_log_le_hyp_616 P)
  have h_step_hyp_56574 : 0 ≤ logSumDef_12 ν := artin_galois_le_lem_3294 ν
  have prop_fld_1244 : (0 : ℝ) < (S ^ 10)⁻¹ := by positivity
  have hδ1 : (S ^ 10)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hR1 : (1 : ℝ) ≤ 2 * N * S ^ h_step_hyp_45968 := by
    have h1 : (1 : ℝ) ≤ N * S ^ h_step_hyp_45968 := one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ hS1)
    linarith
  have hsplit := log_sum_le_of_card_lem w (Finset.univ : Finset (Fin L)) (N := L) (by simp)
    (fun l => w.zmodDef_132 N (fun α => h_mem_hyp_2728 α l) X) (fun l _ => convex_measure_eq_zero_of_zmod_lem_40 w N _ X hX)
    (fun _ => 2 * N * g.β * S ^ h_step_hyp_45968) (fun _ => 2 * Real.sqrt N * (S ^ 10)⁻¹) (fun l _ => h_step_hyp_49282 l)
    prop_fld_1244 hδ1 hR1 ν
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsplit
  obtain ⟨Y', h_step_hyp_51092⟩ : ∃ Y', Y' = core_arithmetic_prop_lem_1546 Finset.univ fun l : Fin L => (L : ℝ≥0)⁻¹ • w.zmodDef_132 N (fun α => h_mem_hyp_2728 α l) X :=
    ⟨_, rfl⟩
  obtain ⟨matrix_det_ne_zero_of_lin_indep_lem_4, h_step_hyp_30968⟩ : ∃ matrix_det_ne_zero_of_lin_indep_lem_4, matrix_det_ne_zero_of_lin_indep_lem_4 = zmodDef_96 ν (core_arithmetic_prop_lem_1546 Finset.univ fun l : Fin L => w.zmodDef_132 N (fun α => h_mem_hyp_2728 α l) X) :=
    ⟨_, rfl⟩
  have h_step_hyp_30674 : zmodDef_96 ν Y' = (L : ℝ)⁻¹ * matrix_det_ne_zero_of_lin_indep_lem_4 := by
    have h_step_hyp_55752 : Y' = (L : ℝ≥0)⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ (fun l : Fin L => w.zmodDef_132 N (fun α => h_mem_hyp_2728 α l) X) := by
      rw [h_step_hyp_51092]; exact (AnalyticZeroFree.convex_measure_eq_lem_336 _ _ _).symm
    rw [h_step_hyp_55752, h_step_hyp_30968, hbs, hbs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    have h := (w.A.pl P).convex_measure_eq_lem_1024 ((L : ℝ≥0)⁻¹) 0
      (core_arithmetic_prop_lem_1546 Finset.univ (fun l : Fin L => w.zmodDef_132 N (fun α => h_mem_hyp_2728 α l) X)) ((w.A.pl P).nu_2 (w.core_arithmetic_eq_lem_2 N t Ω P A X))
    rw [FilteredRingGrading.convex_measure_eq_lem_2798] at h
    simp only [CombinatoricsGraphNs232.IsZmodPrimeEqPred]
    rw [h]
    push_cast
    ring
  have h_eq_hyp_7688 : (w.zmodDef_132 N J X).integrable_integral_eq_of_tendsto_lem = 0 := convex_measure_eq_zero_of_zmod_lem_40 w N J X hX
  have h_witt_hyp_30 : Y'.integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [h_step_hyp_51092]; exact convex_measure_eq_zero_lem_454 w _ _ _ (fun l _ => convex_measure_eq_zero_of_zmod_lem_40 w N _ X hX)
  have hlip : zmodDef_96 ν Y' - zmodDef_96 ν (w.zmodDef_132 N J X) ≤ dist (w.zmodDef_132 N J X) Y' * logSumDef_12 ν := by
    rw [hbs, hbs, ← Finset.sum_sub_distrib]
    show _ ≤ _ * ∑ P ∈ Ps, Real.log P * dist ((w.A.pl P).nu_2 (w.core_arithmetic_eq_lem_2 N t Ω P A X)) Chain2.o
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun P _ => ?_
    have h := abs_le_lem_404 (w.A.pl P) h_eq_hyp_7688 h_witt_hyp_30 (ν.convex_measure_eq_lem_7024 P)
    have h' := (abs_le.mp h).1
    simp only [CombinatoricsGraphNs232.IsZmodPrimeEqPred]
    have hl := h_log_le_hyp_616 P
    calc Real.log P * (w.A.pl P).b Y' ((w.A.pl P).nu_2 (w.core_arithmetic_eq_lem_2 N t Ω P A X)) -
          Real.log P * (w.A.pl P).b (w.zmodDef_132 N J X) ((w.A.pl P).nu_2 (w.core_arithmetic_eq_lem_2 N t Ω P A X)) =
          Real.log P * ((w.A.pl P).b Y' ((w.A.pl P).nu_2 (w.core_arithmetic_eq_lem_2 N t Ω P A X)) -
            (w.A.pl P).b (w.zmodDef_132 N J X) ((w.A.pl P).nu_2 (w.core_arithmetic_eq_lem_2 N t Ω P A X))) := by ring
      _ ≤ Real.log P * (dist (w.zmodDef_132 N J X) Y' * dist ((w.A.pl P).nu_2 (w.core_arithmetic_eq_lem_2 N t Ω P A X)) Chain2.o) :=
          mul_le_mul_of_nonneg_left (by rw [← neg_sub]; exact neg_le.mpr h') hl
      _ = dist (w.zmodDef_132 N J X) Y' * (Real.log P * dist ((w.A.pl P).nu_2 (w.core_arithmetic_eq_lem_2 N t Ω P A X)) Chain2.o) := by ring
  have hnr : dist (w.zmodDef_132 N J X) Y' ≤ Real.sqrt M / S ^ 6 := by
    have := h_step_hyp_47996 X hX
    rw [← h_step_hyp_51092] at this
    rw [h_ne_zero_hyp_806]
    exact this
  have h_lt_hyp_1032 : 0 ≤ g.η := g.val_fld_6058.le
  have h_le_hyp_6070 : 0 ≤ 1 - g.η := by linarith [g.prop_fld_1322]
  have h_step_hyp_4904 : 0 ≤ Real.exp (g.K * g.η) - 1 := by
    have h1 := Real.add_one_le_exp (g.K * g.η)
    have h2 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) h_lt_hyp_1032
    linarith
  have h_eq_hyp_1620 : ∀ α, (L : ℝ) * (sumIntegralDef_12 sc.n (a α) - g.β / z ^ 2 - 2 * z * g.β / S ^ 6) ≤
      ∑ l : Fin L, (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).expSumDef := by
    intro α
    have hd := exp_sum_le_lem_2 (g := g) (J α).convex_measure_eq_lem_2594 (hF.tiles α) (J α).le_one h_le_hyp_4858
    have core_arithmetic_eq_lem_3242 := exp_le_lem_566 (g := g) (J α).convex_measure_eq_lem_2594 (hF.tiles α) (J α).le_one
    rw [← Fin.sum_univ_eq_sum_range
      (fun l : ℕ => sumIntegralDef_12 sc.n (convexMeasureDef_316 g sc.n (a α) (((l : ℝ) + 1) / L)).convex_measure_eq_lem_2594) L] at hd
    have hfg : (1 - g.η) * ∑ l : Fin L, sumIntegralDef_12 sc.n (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).convex_measure_eq_lem_2594 ≤
        ∑ l : Fin L, (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).expSumDef := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => WittSubspaceNs8.convex_measure_le_lem_1272 _ _
    have h_le_hyp_5088 : 0 ≤ g.β * Real.exp (g.K * g.η) := mul_nonneg h_ne_zero_hyp_1696.le (Real.exp_pos _).le
    have hε : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L ≤ 2 * z * g.β / S ^ 6 := by
      rw [div_le_div_iff₀ h_lt_hyp_998 (pow_pos hS0 6)]
      have h1 : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) ≤ z * (g.β * 2) :=
        mul_le_mul hnz (mul_le_mul_of_nonneg_left h_exp_le_hyp_34 h_ne_zero_hyp_1696.le) h_le_hyp_5088 h_step_hyp_21172.le
      calc (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) * S ^ 6 ≤ z * (g.β * 2) * S ^ 6 :=
            mul_le_mul_of_nonneg_right h1 (pow_pos hS0 6).le
        _ ≤ z * (g.β * 2) * L := mul_le_mul_of_nonneg_left val_fld_2546 (mul_nonneg h_step_hyp_21172.le (by linarith))
        _ = 2 * z * g.β * L := by ring
    have h_prod_le_hyp_10 : sumIntegralDef_12 sc.n (a α) ≤ z * g.β := by
      have h1 : (sc.n : ℝ) * (g.β * (Real.exp (g.K * g.η) - 1)) ≤ z * (g.β * 1) :=
        mul_le_mul hnz (mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_1696.le) (mul_nonneg h_ne_zero_hyp_1696.le h_step_hyp_4904) h_step_hyp_21172.le
      linarith
    have h_eq_hyp_2760 : g.η * sumIntegralDef_12 sc.n (a α) ≤ g.β / z ^ 2 := by
      calc g.η * sumIntegralDef_12 sc.n (a α) ≤ g.η * (z * g.β) := mul_le_mul_of_nonneg_left h_prod_le_hyp_10 h_lt_hyp_1032
        _ ≤ (z ^ 3)⁻¹ * (z * g.β) := mul_le_mul_of_nonneg_right h_lt_hyp_828 (mul_nonneg h_step_hyp_21172.le h_ne_zero_hyp_1696.le)
        _ = g.β / z ^ 2 := by field_simp
    have hε0 : 0 ≤ (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_5088) h_lt_hyp_998.le
    set s := ∑ l : Fin L, sumIntegralDef_12 sc.n (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).convex_measure_eq_lem_2594 with hs
    set D := sumIntegralDef_12 sc.n (a α) with hD
    set ε := (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L with h_step_hyp_16728
    have h_le_hyp_1048 : (L : ℝ) * (D - ε) ≤ s := by
      have h1 := mul_le_mul_of_nonneg_left hd h_lt_hyp_998.le
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ h_lt_hyp_998.ne', one_mul] at h1
      linarith
    have h2 : (1 - g.η) * ((L : ℝ) * (D - ε)) ≤ (1 - g.η) * s := mul_le_mul_of_nonneg_left h_le_hyp_1048 h_le_hyp_6070
    have h4 : (L : ℝ) * (g.η * D) ≤ L * (g.β / z ^ 2) := mul_le_mul_of_nonneg_left h_eq_hyp_2760 h_lt_hyp_998.le
    have h5 : (L : ℝ) * ε ≤ L * (2 * z * g.β / S ^ 6) := mul_le_mul_of_nonneg_left hε h_lt_hyp_998.le
    have core_arithmetic_eq_lem_23628 : 0 ≤ (L : ℝ) * (g.η * ε) := mul_nonneg h_lt_hyp_998.le (mul_nonneg h_lt_hyp_1032 hε0)
    linarith
  have h_sum_eq_hyp_24 : ∑ l : Fin L, h_log_sum_mem_hyp_8 * (N * ∑ α ∈ A, (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).expSumDef) -
      L * (2 * M * g.β * S ^ h_step_hyp_27600 + h_log_sum_mem_hyp_8 * M * g.β / S ^ 4) ≤ ∑ l : Fin L, zmodDef_96 ν (w.zmodDef_132 N (fun α => h_mem_hyp_2728 α l) X) := by
    have h := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin L))) => h_has_deriv_hyp_10 l
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    linarith
  have hswap : ∑ l : Fin L, h_log_sum_mem_hyp_8 * (N * ∑ α ∈ A, (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).expSumDef) =
      h_log_sum_mem_hyp_8 * (N * ∑ α ∈ A, ∑ l : Fin L, (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).expSumDef) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  rw [hswap] at h_sum_eq_hyp_24
  have hA : (L : ℝ) * ∑ α ∈ A, (sumIntegralDef_12 sc.n (a α) - g.β / z ^ 2) - L * (A.card * (2 * z * g.β / S ^ 6)) ≤
      ∑ α ∈ A, ∑ l : Fin L, (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).expSumDef := by
    have h := Finset.sum_le_sum fun α (_ : α ∈ A) => h_eq_hyp_1620 α
    have e : ∑ α ∈ A, (L : ℝ) * (sumIntegralDef_12 sc.n (a α) - g.β / z ^ 2 - 2 * z * g.β / S ^ 6) =
        L * ∑ α ∈ A, (sumIntegralDef_12 sc.n (a α) - g.β / z ^ 2) - L * (A.card * (2 * z * g.β / S ^ 6)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have h_le_hyp_8582 : 0 ≤ h_log_sum_mem_hyp_8 * N := mul_nonneg h_log_sum_le_hyp_2 (Nat.cast_nonneg N)
  have h_eq_hyp_3544 := mul_le_mul_of_nonneg_left hA h_le_hyp_8582
  have h_sum_le_hyp_16 : h_log_sum_mem_hyp_8 * N * (A.card * (2 * z * g.β / S ^ 6)) ≤ 2 * (h_log_sum_mem_hyp_8 * M * g.β / S ^ 5) := by
    calc h_log_sum_mem_hyp_8 * N * (A.card * (2 * z * g.β / S ^ 6)) = h_log_sum_mem_hyp_8 * (A.card * N) * (2 * z * g.β / S ^ 6) := by ring
      _ ≤ h_log_sum_mem_hyp_8 * M * (2 * S * g.β / S ^ 6) := by gcongr
      _ = 2 * (h_log_sum_mem_hyp_8 * M * g.β / S ^ 5) := by field_simp; try ring
  have h_eq_hyp_3648 := mul_le_mul_of_nonneg_left h_sum_le_hyp_16 h_lt_hyp_998.le
  have h_sqrt_le_hyp_26 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (by linarith)
  have h_sqrt_le_hyp_78 : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM1
  have h_sqrt_le_hyp_88 : Real.sqrt N ≤ Real.sqrt M := Real.sqrt_le_sqrt hNM
  have hdt : dist (w.zmodDef_132 N J X) Y' * logSumDef_12 ν ≤ 4 * (h_log_sum_mem_hyp_8 * M * g.β / S ^ 4) := by
    calc dist (w.zmodDef_132 N J X) Y' * logSumDef_12 ν ≤ (Real.sqrt M / S ^ 6) * (h_log_sum_mem_hyp_8 * (4 * S ^ 2 * g.β * Real.sqrt M)) :=
          mul_le_mul hnr h_step_hyp_57022 h_step_hyp_56574 (by positivity)
      _ = 4 * (h_log_sum_mem_hyp_8 * (Real.sqrt M * Real.sqrt M) * g.β / S ^ 4) := by field_simp; try ring
      _ = 4 * (h_log_sum_mem_hyp_8 * M * g.β / S ^ 4) := by rw [h_sqrt_le_hyp_26]
  have h_step_hyp_14396 : 2 * (L * (2 * Real.sqrt N * (S ^ 10)⁻¹) + 4 * L * (S ^ 10)⁻¹) * logSumDef_12 ν ≤
      L * (48 * (h_log_sum_mem_hyp_8 * M * g.β / S ^ 8)) := by
    have hk : 2 * Real.sqrt N + 4 ≤ 6 * Real.sqrt M := by linarith
    have hpre : 0 ≤ 2 * (L : ℝ) * (S ^ 10)⁻¹ := by positivity
    calc 2 * (L * (2 * Real.sqrt N * (S ^ 10)⁻¹) + 4 * L * (S ^ 10)⁻¹) * logSumDef_12 ν =
          (2 * L * (S ^ 10)⁻¹) * (2 * Real.sqrt N + 4) * logSumDef_12 ν := by ring
      _ ≤ (2 * L * (S ^ 10)⁻¹) * (6 * Real.sqrt M) * (h_log_sum_mem_hyp_8 * (4 * S ^ 2 * g.β * Real.sqrt M)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk hpre) h_step_hyp_57022 h_step_hyp_56574 (by positivity)
      _ = L * (48 * (h_log_sum_mem_hyp_8 * (Real.sqrt M * Real.sqrt M) * g.β / S ^ 8)) := by field_simp; try ring
      _ = L * (48 * (h_log_sum_mem_hyp_8 * M * g.β / S ^ 8)) := by rw [h_sqrt_le_hyp_26]
  have h_step_hyp_4630 := mul_le_mul_of_nonneg_left (log_le_lem_48 h_step_hyp_45968 h_le_hyp_1344 hN1 h_step_hyp_44056 h_log_height_hyp_12 h_step_hyp_3496 h_mem_hyp_3158 hL2) h_lt_hyp_998.le
  have h_ne_zero_hyp_1758 : (L : ℝ) * zmodDef_96 ν Y' = matrix_det_ne_zero_of_lin_indep_lem_4 := by rw [h_step_hyp_30674, ← mul_assoc, mul_inv_cancel₀ h_lt_hyp_998.ne', one_mul]
  rw [← h_step_hyp_30968] at hsplit
  have h_eq_hyp_9564 := core_arithmetic_le_lem_6784 h_step_hyp_27600 h_step_hyp_45968 h_le_hyp_1344 (Nat.cast_nonneg N) hNM h_le_hyp_2972
  have h_step_hyp_43784 := core_arithmetic_le_lem_4326 (Λ := h_log_sum_mem_hyp_8) (M := M) (β := g.β) h_le_hyp_1344 (by positivity)
  have h_log_sum_mem_hyp : ∑ P ∈ Ps, Real.log P * (w.IsZmodPrimeEqPred P (w.zmodDef_132 N J X) (w.core_arithmetic_eq_lem_2 N t Ω P A X) -
      N * ∑ α ∈ A, (sumIntegralDef_12 sc.n (a α) - g.β / z ^ 2)) =
      zmodDef_96 ν (w.zmodDef_132 N J X) - h_log_sum_mem_hyp_8 * (N * ∑ α ∈ A, (sumIntegralDef_12 sc.n (a α) - g.β / z ^ 2)) := by
    rw [hbs, h_step_hyp_8678, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  rw [h_log_sum_mem_hyp]
  have h_eq_hyp_4782 := mul_le_mul_of_nonneg_left (hlip.trans hdt) h_lt_hyp_998.le
  have h_step_hyp_47926 := mul_le_mul_of_nonneg_left (add_le_add h_eq_hyp_9564 h_step_hyp_43784) h_lt_hyp_998.le
  have key : (L : ℝ) * (-(2 * M * g.β * S ^ (h_step_hyp_27600 + 2 * h_step_hyp_45968 + 33)) - h_log_sum_mem_hyp_8 * M * g.β / S ^ 3) ≤
      L * (zmodDef_96 ν (w.zmodDef_132 N J X) - h_log_sum_mem_hyp_8 * (N * ∑ α ∈ A, (sumIntegralDef_12 sc.n (a α) - g.β / z ^ 2))) := by
    linarith
  exact le_of_mul_le_mul_left key h_lt_hyp_998

end ArtinDedekindLSeries

end
