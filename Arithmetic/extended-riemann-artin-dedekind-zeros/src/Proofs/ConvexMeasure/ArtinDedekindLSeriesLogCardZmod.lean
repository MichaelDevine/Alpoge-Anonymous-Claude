module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.CoreArithmeticNs2428SumLe320
public import Proofs.CoreArithmetic.CoreArithmeticNs2428LogLe1162
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1146
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem log_card_zmod_le_lem (hH : IsExpGaloisExistsPred) : ∀ c₁ : ℕ, ∃ c₂ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ),
    CoreArithmeticNs2922 c sc g S z → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ S →
    ∀ (a : σ → ℕ → ℝ → ℝ≥0), (∀ α, g.CoreArithmeticNs2604 (a α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (X : ∀ α, towerBound → ZMod (q α)), MatrixLinearNs1134 (fun ω α => X α ω) →
      w.ConvexMeasureNs14 (w.IsZmodEqPred2 J X) (S ^ c₂) (g.β * S ^ c₂) (S ^ c₁)⁻¹ := by
  intro c₁
  obtain ⟨cH, h_le_hyp_11060⟩ := hH (c₁ + 2)
  refine ⟨2 * cH + c₁ + 8, 3 * cH + 4 * c₁ + 60, ?_⟩
  intro w sc g S z hM σ _ _ hσ a ha q _ hq hlq J X hX
  classical
  obtain ⟨⟨h_ideal_eq_hyp_18, -⟩, hW⟩ := hM.exp_eventually_lem_18
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := hM.prop_fld_696.trans hM.core_arithmetic_le_lem_4808
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_lt_hyp_2038 : ∀ k : ℕ, (0 : ℝ) < S ^ k := fun k => pow_pos hS0 k
  have hST : S ≤ sc.T := (le_self_pow₀ hS1 (by omega)).trans hM.prop_fld_548
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ := hW
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans h3
  have h_le_hyp_13538 : 1 ≤ g.β * S := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 hS1
  have h_eq_hyp_2298 : g.β * S ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hST (by linarith)
  have hpc : (g.β * S) ^ (3 * cH + 4 * c₁ + 60) ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) :=
    pow_le_pow_left₀ (by positivity) h_eq_hyp_2298 _
  have hSc : S ^ (3 * cH + 4 * c₁ + 60) ≤ sc.T ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_left₀ hS0.le hST _
  have h_step_hyp_20798 : ArtinGaloisNs1314 (3 * cH + 4 * c₁ + 60) sc g S := by
    refine ⟨hM.core_arithmetic_ne_lem_180, hM.exp_le_of_log_lem_10.trans (by linarith), hSc.trans h3, hpc.trans h4, hpc.trans h5, core_arithmetic_eq_lem_23628,
      fun P hP => ?_, h_dvd_hyp_98⟩
    obtain ⟨hl, hr⟩ := h7 P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ (3 * cH + 4 * c₁ + 60))⁻¹ ≤ (S ^ (3 * cH + 4 * c₁ + 60))⁻¹ := inv_anti₀ (h_lt_hyp_2038 _) hSc
    gcongr
  have hW' : ArtinGaloisNs1314 cH sc g S := ArtinGaloisNs1314.convex_measure_prop_lem_1146 h_step_hyp_20798 hS1 (by omega)
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.computable_exists_lem_38 P hP).2
  have h_eq_hyp_8132 : (S / S⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    calc S ^ (2 * 20) ≤ (g.β * S) ^ (2 * 20) := pow_le_pow_left₀ hS0.le (le_mul_of_one_le_left hS0.le h_le_hyp_2972) _
      _ ≤ (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_right₀ h_le_hyp_13538 (by omega)
      _ ≤ _ := hpc.trans h5
  let sc' : CoreArithmeticNs3364 :=
    { ω := sc.ω, n := sc.n, T := S, e := S⁻¹, τ := (S⁻¹ / S) ^ 4, G := S, lo := sc.lo, Y := sc.Y,
      computable_exists_lem_38 := sc.computable_exists_lem_38, core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838, log_le_fld_60 := hM.log_le_fld_60.trans hM.core_arithmetic_le_lem_4808, artin_galois_le_lem_1846 := h_le_hyp_1344,
      polynomial_rings_le_lem_1844 := le_rfl, polynomial_rings_lt_lem_40 := inv_pos.2 hS0, tot_deg_le_lem_36 := (one_div S).ge, core_arithmetic_lt_lem_244 := by positivity,
      prop_fld_2020 := le_rfl, prop_fld_1558 := h_eq_hyp_8132 }
  have h_step_hyp_12848 : ArtinGaloisNs1314 cH sc' g sc'.T := hW'
  have prod_prop_lem : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cH ≤ q α := fun α => by
    have hp : (g.β * S) ^ cH ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) :=
      (pow_le_pow_right₀ h_le_hyp_13538 (by omega)).trans hpc
    exact (mul_le_mul_of_nonneg_left hp (pow_nonneg hY _)).trans (hq α)
  have matrix_linear_eq_lem_5150 : ∀ α, (q α : ℝ) ≤ Real.exp sc'.T := fun α => by
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    exact (Real.log_le_iff_le_exp polynomial_rings_eq_lem_1442).1 ((hlq α).trans hM.core_arithmetic_le_lem_4808)
  have K : ∀ α, w.ArtinGaloisNs814 sc.ω (q α) sc.n (a α) (S ^ cH) (g.β * S ^ cH) (S ^ (c₁ + 2))⁻¹
      (S ^ (4 * (c₁ + 2) + 4))⁻¹ (S ^ (c₁ + 2))⁻¹ := fun α =>
    Classical.choice (h_le_hyp_11060 w sc' g h_step_hyp_12848 (a α) (q α) (J α).convex_measure_eq_lem_2594 (ha α) (J α).le_one (prod_prop_lem α) (matrix_linear_eq_lem_5150 α))
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans (by rw [div_le_one (by linarith)]; exact val_fld_5822)
  have h_le_hyp_11748 : sc.e ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ :=
    calc sc.e ≤ (sc.T ^ (3 * cH + 4 * c₁ + 60))⁻¹ := h_ideal_eq_hyp_18
      _ ≤ (S ^ (3 * cH + 4 * c₁ + 60))⁻¹ := inv_anti₀ (h_lt_hyp_2038 _) hSc
      _ ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ := inv_anti₀ (h_lt_hyp_2038 _) (pow_le_pow_right₀ hS1 (by omega))
  have h_le_hyp_5570 : sc.τ ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ := by
    have hr : sc.e / sc.T ≤ sc.e := div_le_self he0.le val_fld_5822
    have hr0 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.prop_fld_2020
      _ ≤ sc.e / sc.T := pow_le_of_le_one hr0 (hr.trans he1) (by norm_num)
      _ ≤ sc.e := hr
      _ ≤ _ := h_le_hyp_11748
  have h_le_hyp_8112 : sc.e ≤ ((S ^ (c₁ + 2))⁻¹) ^ 2 := by
    rw [inv_pow, ← pow_mul]
    exact h_le_hyp_11748.trans (inv_anti₀ (h_lt_hyp_2038 _) (pow_le_pow_right₀ hS1 (by omega)))
  have h_le_hyp_6698 : (S ^ (c₁ + 2))⁻¹ ≤ 1 / 10 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by have := le_self_pow₀ hS1 (by omega : c₁ + 2 ≠ 0); linarith)
  have h_le_hyp_7030 : (0 : ℝ) < (S ^ (c₁ + 2))⁻¹ := inv_pos.2 (h_lt_hyp_2038 _)
  have hR : S ^ cH ≤ sc.G :=
    (pow_le_pow_right₀ hS1 (by omega : cH ≤ 3 * cH + 4 * c₁ + 60)).trans (hM.prop_fld_548.trans sc.polynomial_rings_le_lem_1844)
  have hB : g.β * S ^ cH ≤ sc.G :=
    calc g.β * S ^ cH ≤ (g.β * S) ^ (cH + 1) := by
          rw [mul_pow]
          exact mul_le_mul (le_self_pow₀ h_le_hyp_2972 (by omega)) (pow_le_pow_right₀ hS1 (by omega)) (by positivity)
            (by positivity)
      _ ≤ (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_right₀ h_le_hyp_13538 (by omega)
      _ ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) := hpc
      _ ≤ sc.G := hM.prop_fld_2206
  have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 (X α) := convex_measure_prop_of_zmod_lem_206 hX
  have hd : ∀ α, dist ((J α).Y (X α)) ((K α).Y (X α)) ≤ 6 * (S ^ (c₁ + 2))⁻¹ := fun α =>
    CoreArithmeticNs2428.convex_measure_le_of_zmod_lem_112 w (J α) (K α) (h_step_hyp_7040 α) h_le_hyp_5570 hR hB h_le_hyp_7030 h_le_hyp_8112 h_le_hyp_6698 (h_le_hyp_6698.trans (by norm_num))
  obtain ⟨N, h_step_hyp_57466⟩ : ∃ N : ℕ, N = Fintype.card σ + 1 := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by rw [h_step_hyp_57466]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have hN2 : (N : ℝ) ≤ 2 * S := by rw [h_step_hyp_57466]; push_cast; linarith
  obtain ⟨h_le_hyp_3060, h_le_hyp_10888, h_le_hyp_7124⟩ := CoreArithmeticNs2428.log_le_lem_1162 (S := S) (A := S ^ cH) (β := g.β) (N := N)
    (Sc := S ^ c₁) (P := S ^ (c₁ + 2)) h_le_hyp_1344 (one_le_pow₀ hS1) h_le_hyp_2972 hN1 hN2 (one_le_pow₀ hS1) (pow_add S c₁ 2)
  have h_step_hyp_32558 : 8 * ((N : ℝ) * (S ^ cH + 2)) * (N : ℝ) ^ 3 * ((N : ℝ) * (g.β * S ^ cH) + 2000 * (N : ℝ) *
      ((N : ℝ) * (S ^ cH + 2)) * Real.log (2 * ((N : ℝ) * (S ^ cH + 2)) / (S ^ (c₁ + 2))⁻¹)) / 1 ^ 3 ≤
      sc.ω.Λ := by
    rw [one_pow, div_one]
    refine (mul_le_mul_of_nonneg_left h_le_hyp_10888 (by positivity)).trans (h_le_hyp_7124.trans ?_)
    calc g.β * ((S ^ cH) ^ 3 * S ^ c₁ * S ^ 14) = g.β * S ^ (3 * cH + c₁ + 14) := by ring
      _ ≤ g.β ^ (3 * cH + 4 * c₁ + 60) * S ^ (3 * cH + 4 * c₁ + 60) :=
          mul_le_mul (le_self_pow₀ h_le_hyp_2972 (by omega)) (pow_le_pow_right₀ hS1 (by omega)) (by positivity)
            (by positivity)
      _ = (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := (mul_pow _ _ _).symm
      _ ≤ _ := hpc.trans h5
  obtain ⟨hA, -⟩ := w.convex_measure_eq_of_log_card_lem_10 Finset.univ (N := N) (by rw [h_step_hyp_57466, Finset.card_univ]; omega)
    (by omega) (fun α => (K α).Y (X α)) (fun _ => 1) sc.ω (R₀ := S ^ cH) (B₀ := g.β * S ^ cH)
    (e₀ := (S ^ (c₁ + 2))⁻¹) (e₁ := 1) (S := N * (S ^ cH + 2)) (fun α _ => (K α).mean _ (h_step_hyp_7040 α))
    (fun α _ => (K α).approx _ (h_step_hyp_7040 α)) (fun _ _ => le_rfl) (one_le_pow₀ hS1) (by positivity) h_le_hyp_7030
    (h_le_hyp_6698.trans (by norm_num)) one_pos rfl h_step_hyp_32558
  simp only [one_smul] at hA
  have h_eq_hyp_3608 : w.IsZmodEqPred2 J X = core_arithmetic_prop_lem_1546 Finset.univ fun α => (J α).Y (X α) := rfl
  have hdist : dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => (K α).Y (X α)) (w.IsZmodEqPred2 J X) ≤
      (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) := by
    rw [h_eq_hyp_3608, dist_comm]
    refine (CoreArithmeticNs2428.sum_le_lem_320 _ _ _).trans ?_
    refine (Finset.sum_le_sum fun α _ => hd α).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨y, hy, hdy⟩ := hA
  refine ⟨y, hy.mono ?_ ?_, ?_⟩
  · refine h_le_hyp_3060.trans (le_of_eq ?_)
    ring
  · refine h_le_hyp_10888.trans (le_of_eq ?_)
    ring
  ·
    have hsplit : (S ^ (c₁ + 2))⁻¹ = (S ^ c₁)⁻¹ * S⁻¹ * S⁻¹ := by
      rw [pow_add, pow_two, mul_inv, mul_inv, mul_assoc]
    have matrix_linear_exists_lem_1318 : 0 ≤ (S ^ c₁)⁻¹ := (inv_pos.2 (h_lt_hyp_2038 _)).le
    have h_card_hyp_122 : S⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_le_hyp_1344
    have val_fld_6544 : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
    have h_le_hyp_11598 : 20 * (N : ℝ) * (S ^ (c₁ + 2))⁻¹ ≤ 40 * S * (S ^ (c₁ + 2))⁻¹ := by
      have := mul_le_mul_of_nonneg_right hN2 h_le_hyp_7030.le
      linarith
    have hcd : (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) ≤ 6 * S * (S ^ (c₁ + 2))⁻¹ := by
      have := mul_le_mul_of_nonneg_right hσ (by positivity : (0 : ℝ) ≤ 6 * (S ^ (c₁ + 2))⁻¹)
      linarith
    have h_eq_hyp_1326 : 46 * S * (S ^ (c₁ + 2))⁻¹ = 46 * S⁻¹ * (S ^ c₁)⁻¹ := by
      rw [hsplit]
      calc 46 * S * ((S ^ c₁)⁻¹ * S⁻¹ * S⁻¹) = 46 * (S * S⁻¹) * S⁻¹ * (S ^ c₁)⁻¹ := by ring
        _ = 46 * S⁻¹ * (S ^ c₁)⁻¹ := by rw [val_fld_6544]; ring
    have hlast : 46 * S⁻¹ * (S ^ c₁)⁻¹ ≤ (S ^ c₁)⁻¹ := by
      have := mul_le_mul_of_nonneg_right h_card_hyp_122 matrix_linear_exists_lem_1318
      linarith
    calc dist y (w.IsZmodEqPred2 J X) ≤ dist y (core_arithmetic_prop_lem_1546 Finset.univ fun α => (K α).Y (X α)) +
          dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => (K α).Y (X α)) (w.IsZmodEqPred2 J X) := dist_triangle _ _ _
      _ ≤ 20 * (N : ℝ) * (S ^ (c₁ + 2))⁻¹ + (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) :=
          add_le_add hdy hdist
      _ ≤ (S ^ c₁)⁻¹ := by linarith

end ArtinDedekindLSeries
