module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure578
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogLe308

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs720

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight
open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

private theorem sum_le_lem_340 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem log_card_prop_lem_8 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (h_le_hyp_6056 : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : ConvexMeasureNs10)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, ConvexMeasureNs1988 w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (h_mem_hyp_3828 : D ≤ S) (h : ∀ α, WittSubspaceNs42 (F α) R D o) :
    WittSubspaceNs42 (ConvexMeasureNs1988.coreArithmeticDef_34 F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have h_step_hyp_38152 : ∀ α, MatrixLinearNs1134 fun o => X o α := fun α =>
    ((convex_measure_iff_lem_316 (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (h_step_hyp_38152 α)
  choose u hu hdu using h'
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_42908, -⟩ := log_card_sum_exists_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω hS h_le_hyp_6056 hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => h_mem_hyp_3828) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at core_arithmetic_eq_lem_15176 h_step_hyp_42908
  refine ⟨v, core_arithmetic_eq_lem_15176, ?_⟩
  have hsum : dist (core_arithmetic_prop_lem_1546 Finset.univ u) (core_arithmetic_prop_lem_1546 Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (sum_le_lem_340 _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have h_eq_hyp_6180 := dist_triangle v (core_arithmetic_prop_lem_1546 Finset.univ u) (core_arithmetic_prop_lem_1546 Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (core_arithmetic_prop_lem_1546 Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

private theorem log_le_lem_166 {T G m ρ a p : ℝ} (hT : 10 ^ 6 ≤ T) (hG : T ^ 3 ≤ G) (hm0 : 0 ≤ m)
    (hm : m ≤ T ^ (1 / 1000 : ℝ)) (h_le_hyp_10326 : 1 ≤ ρ) (hρ : ρ ≤ 2 * T) (ha0 : 0 ≤ a) (hp0 : 0 ≤ p)
    (hap : a + p ≤ 2 * T) :
    ρ ≤ G ^ 2 ∧ m * G + (G ^ 2)⁻¹ ≤ G ^ 2 ∧
    m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ G ^ 16 / 10 ^ 9 ∧
    a + p ≤ G ^ 2 ∧ T ≤ G ^ 2 ∧
    ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 ≤
      G ^ 2 / 4 ∧
    ρ * (m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16)) + (G ^ 2) ^ 6 * Real.log (G ^ 16) +
      (a + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ G ^ 16 / 10 ^ 9 ∧
    ρ⁻¹ ≤ G ^ 2 ∧
    ρ⁻¹ * (ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2) +
      (G ^ 2)⁻¹ ≤ G ^ 2 ∧
    ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) + (G ^ 2)⁻¹ ≤
      T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have val_fld_6406 : T ≤ T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_step_hyp_51114 : T ^ 3 = T * T ^ 2 := by ring
  have h_step_hyp_54196 : 1000 * T ^ 2 ≤ G :=
    calc 1000 * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 3 := by ring
      _ ≤ G := hG
  have h_step_hyp_47444 : T ≤ G := by linarith [pow_two_nonneg T]
  have h_le_hyp_15460 : 2 * T ≤ G := by linarith [pow_two_nonneg T]
  have val_fld_2938 : (1 : ℝ) ≤ G := by linarith
  have h_ne_zero_hyp_1506 : (0 : ℝ) < G := by linarith
  have h_step_hyp_40434 : G ≤ G ^ 2 := le_self_pow₀ val_fld_2938 (by norm_num)
  have h_lt_hyp_88 : (0 : ℝ) < G ^ 2 := by positivity
  have prop_fld_1244 : (0 : ℝ) < (G ^ 2)⁻¹ := by positivity
  have h_le_hyp_576 : (G ^ 2)⁻¹ * G ^ 2 = 1 := inv_mul_cancel₀ h_lt_hyp_88.ne'
  have h_le_hyp_7040 : (1 : ℝ) ≤ G ^ 2 := one_le_pow₀ val_fld_2938
  have hδ1 : (G ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_le_hyp_7040
  have h_le_hyp_13058 : G ^ 2 = G * G := by ring
  have h_le_hyp_7224 : m ≤ T := hm.trans (by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = T := Real.rpow_one _)
  have h_log_le_hyp_990 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos h_ne_zero_hyp_1506).trans (by linarith)
  have h_log_height_hyp_12 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos val_fld_2864).trans (by linarith)
  have h_log_hyp_256 : Real.log (G ^ 16) ≤ 16 * G := by rw [Real.log_pow]; push_cast; linarith
  have h_log_le_hyp : 0 ≤ Real.log (G ^ 16) := Real.log_nonneg (one_le_pow₀ val_fld_2938)
  have h_log_hyp_558 : Real.log (T / (G ^ 2)⁻¹) ≤ 3 * G := by
    rw [div_inv_eq_mul, Real.log_mul val_fld_2864.ne' h_lt_hyp_88.ne', Real.log_pow]; push_cast; linarith
  have h_log_le_hyp_1204 : 0 ≤ Real.log (T / (G ^ 2)⁻¹) :=
    Real.log_nonneg (by rw [div_inv_eq_mul]; nlinarith)
  have h_le_hyp_11988 : m * G ≤ T * G := mul_le_mul_of_nonneg_right h_le_hyp_7224 h_ne_zero_hyp_1506.le
  have h_le_hyp_236 : 0 ≤ T * G := by positivity
  have hD1 : m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ 7 * 10 ^ 6 * (T ^ 2 * G ^ 2) := by
    have e1 : (1 : ℝ) ≤ T * G := one_le_mul_of_one_le_of_one_le val_fld_5822 val_fld_2938
    have e2 : m * G + 1 ≤ 2 * (T * G) := by linarith
    have matrix_linear_eq_lem_9940 : 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ 2 * 10 ^ 5 * T * (2 * (T * G)) * (16 * G) := by
      have : 0 ≤ m * G + 1 := by positivity
      gcongr
    have matrix_linear_eq_lem_662 : T * G ≤ T ^ 2 * G ^ 2 := mul_le_mul val_fld_6406 h_step_hyp_40434 h_ne_zero_hyp_1506.le (by positivity)
    have matrix_linear_eq_lem_8308 : 2 * 10 ^ 5 * T * (2 * (T * G)) * (16 * G) = 6400000 * (T ^ 2 * G ^ 2) := by ring
    linarith
  have h_le_hyp_4920 : 0 ≤ m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) := by positivity
  have h_le_hyp_8352 : T ^ 2 * G ^ 2 ≤ G ^ 4 := by
    have : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ val_fld_2864.le h_step_hyp_47444 2
    calc T ^ 2 * G ^ 2 ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = G ^ 4 := by ring
  have val_fld_2790 : G ^ 4 ≤ G ^ 14 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have h_le_hyp_10002 : (10 : ℝ) ^ 18 ≤ G ^ 2 := by
    have core_arithmetic_eq_lem_23628 : ((10 : ℝ) ^ 6) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    have : (10 : ℝ) ^ 18 ≤ G := by norm_num at core_arithmetic_eq_lem_23628 ⊢; linarith
    linarith
  have h_step_hyp_37910 : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ 16 * G ^ 13 := by
    have : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) :=
      mul_le_mul_of_nonneg_left h_log_hyp_256 (by positivity)
    calc (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) := this
      _ = 16 * G ^ 13 := by ring
  have h_le_hyp_12564 : G ^ 13 ≤ G ^ 14 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have h_le_hyp_8830 : 10 ^ 9 * (10 ^ 8 * G ^ 14) ≤ G ^ 16 := by
    have e : G ^ 16 = 10 ^ 18 * G ^ 14 + (G ^ 2 - 10 ^ 18) * G ^ 14 := by ring
    have : (0 : ℝ) ≤ (G ^ 2 - 10 ^ 18) * G ^ 14 := mul_nonneg (by linarith) (by positivity)
    nlinarith
  have h_le_hyp_13582 : ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 ≤
      250 * (T ^ 2 * G) := by
    have f1 : ρ * (m * G + (G ^ 2)⁻¹) ≤ 2 * T * (T * G + 1) :=
      mul_le_mul hρ (by linarith) (by positivity) (by linarith)
    have f2 : 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) ≤ 20 * (3 * T) * T * (4 * G) := by
      gcongr
      · linarith
      · linarith
    have linear_recurrence_eq_lem_228 : T ≤ T ^ 2 * G := le_trans val_fld_6406 (le_mul_of_one_le_right (by positivity) val_fld_2938)
    have h_log_le_hyp_674 : 2 * T * (T * G + 1) = 2 * (T ^ 2 * G) + 2 * T := by ring
    have h_log_le_hyp_206 : 20 * (3 * T) * T * (4 * G) = 240 * (T ^ 2 * G) := by ring
    linarith
  have h_step_hyp_7666 : 250 * (T ^ 2 * G) ≤ G ^ 2 / 4 := by
    have : 1000 * T ^ 2 * G ≤ G * G := mul_le_mul_of_nonneg_right h_step_hyp_54196 h_ne_zero_hyp_1506.le
    have e : 250 * (T ^ 2 * G) = (1000 * T ^ 2 * G) / 4 := by ring
    rw [e, h_le_hyp_13058]
    linarith
  have polynomial_rings_eq_lem_774 : 2 * T * G ≤ G * G := mul_le_mul_of_nonneg_right h_le_hyp_15460 h_ne_zero_hyp_1506.le
  have h_le_hyp_4454 : 0 ≤ ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) +
      a + 2 := by positivity
  have h_step_hyp_18204 : ρ⁻¹ * (ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) +
      a + 2) ≤ ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 :=
    mul_le_of_le_one_left h_le_hyp_4454 (inv_le_one_of_one_le₀ h_le_hyp_10326)
  refine ⟨by linarith, by linarith, ?_, by linarith, by linarith, h_le_hyp_13582.trans h_step_hyp_7666, ?_, ?_, by linarith, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · have g1 : ρ * (m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16)) ≤ (2 * T) * (7 * 10 ^ 6 * G ^ 4) :=
      mul_le_mul hρ (hD1.trans (by linarith)) h_le_hyp_4920 (by linarith)
    have g2 : (a + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (2 * T + 2) * (16 * G ^ 13) := by
      rw [mul_assoc]
      exact mul_le_mul (by linarith) h_step_hyp_37910 (by positivity) (by linarith)
    have coreArithmeticDef_2204 : T * G ^ 4 ≤ G ^ 14 := by
      have e : G ^ 5 ≤ G ^ 14 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
      have e' : T * G ^ 4 ≤ G * G ^ 4 := mul_le_mul_of_nonneg_right h_step_hyp_47444 (by positivity)
      have e'' : G * G ^ 4 = G ^ 5 := by ring
      linarith
    have artin_galois_eq_lem_1364 : (2 * T) * (7 * 10 ^ 6 * G ^ 4) = 14000000 * (T * G ^ 4) := by ring
    have artin_galois_eq_lem_4184 : (2 * T + 2) * (16 * G ^ 13) = 32 * (T * G ^ 13) + 32 * G ^ 13 := by ring
    have artin_galois_eq_lem_10278 : T * G ^ 13 ≤ G ^ 14 := by
      have : G ^ 14 = G * G ^ 13 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h_step_hyp_47444 (by positivity)
    rw [le_div_iff₀ (by norm_num)]
    linarith
  · exact (inv_le_one_of_one_le₀ h_le_hyp_10326).trans h_le_hyp_7040
  ·
    have h_lt_hyp_894 : (0 : ℝ) < ρ := by linarith
    have hY : 0 ≤ (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ := by positivity
    have linear_recurrence_eq_lem_486 : ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) =
        m * (1 / T) + (G ^ 2)⁻¹ + ρ⁻¹ * ((G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) := by
      field_simp
      ring
    have linear_recurrence_eq_lem_500 : ρ⁻¹ * ((G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) ≤
        (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ :=
      mul_le_of_le_one_left hY (inv_le_one_of_one_le₀ h_le_hyp_10326)
    have linear_recurrence_eq_lem_320 : (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ ≤ (6 * T + 3) * (G ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) prop_fld_1244.le
    have linear_recurrence_eq_lem_844 : (12 * T) * (G ^ 2)⁻¹ ≤ 1 / T := by
      rw [le_div_iff₀ val_fld_2864]
      have : 12 * T * T ≤ G ^ 2 := by linarith [pow_two T, val_fld_6406]
      calc 12 * T * (G ^ 2)⁻¹ * T = (12 * T * T) * (G ^ 2)⁻¹ := by ring
        _ ≤ G ^ 2 * (G ^ 2)⁻¹ := mul_le_mul_of_nonneg_right this prop_fld_1244.le
        _ = 1 := by rw [mul_comm]; exact h_le_hyp_576
    have linear_recurrence_eq_lem_372 : ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) + (G ^ 2)⁻¹ ≤
        (m + 1) / T := by
      rw [linear_recurrence_eq_lem_486]
      have : m * (1 / T) + 1 / T = (m + 1) / T := by ring
      have h_mem_hyp_3950 : (G ^ 2)⁻¹ ≤ T * (G ^ 2)⁻¹ := le_mul_of_one_le_left prop_fld_1244.le val_fld_5822
      have core_arithmetic_eq_lem_18972 : (6 * T + 3) * (G ^ 2)⁻¹ = 6 * (T * (G ^ 2)⁻¹) + 3 * (G ^ 2)⁻¹ := by ring
      have h_eq_hyp_5750 : (12 * T) * (G ^ 2)⁻¹ = 12 * (T * (G ^ 2)⁻¹) := by ring
      linarith
    refine linear_recurrence_eq_lem_372.trans ?_
    have hx : (1 / 2 : ℝ) + 1 / 1000 ≤ 1 - (1 / 3 : ℝ) ^ 6 := by norm_num
    have h_step_hyp_20156 : T ^ ((1 / 2 : ℝ) + 1 / 1000) ≤ T ^ (1 - (1 / 3 : ℝ) ^ 6) :=
      Real.rpow_le_rpow_of_exponent_le val_fld_5822 hx
    rw [Real.rpow_add val_fld_2864] at h_step_hyp_20156
    have hsq : (2 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt' (by norm_num)).2 (by linarith)
    have h_eq_hyp_3992 : (1 : ℝ) ≤ T ^ (1 / 1000 : ℝ) := Real.one_le_rpow val_fld_5822 (by norm_num)
    have h_step_hyp_55360 : 2 * T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_right hsq (by linarith)
    have hm1 : m + 1 ≤ T ^ (1 - (1 / 3 : ℝ) ^ 6) := by linarith
    rw [show -((1 / 3 : ℝ) ^ 6) = (1 - (1 / 3 : ℝ) ^ 6) - 1 by ring, Real.rpow_sub val_fld_2864, Real.rpow_one]
    exact div_le_div_of_nonneg_right hm1 val_fld_2864.le

theorem convex_measure_prop_of_log_lem_32 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ}
    {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc δ δ₁ o e Λ : ℝ} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {st : ArtinGaloisNs1314 Φ β r → ℕ → ℝ → ℝ≥0},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc δ δ₁ o e Λ → Real.log Q ≤ sc.T →
    ∀ ζ : ∀ x : ArtinGaloisNs1314 Φ β r, ZmodLogZmodStruct w sc Q (st x), (∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ x)) → ∀ i : Fin 3,
    WittSubspaceNs982 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) Q' (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)) (sc.G ^ 2) (ConvexMeasureNs1482.tendstoDef sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc Φ _ _ h η β r k₀ Θ z lo U h_step_hyp_43606 US zc δ δ₁ o e Λ Q Q' _ _ st h_step_hyp_52294 h_le_hyp_14146 hQ ζ hζ i
  have env := h_le_hyp_14146.env
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  set G := sc.G with h_step_hyp_17858
  set T := sc.T with h_step_hyp_60652
  have val_fld_1694 : (10 : ℝ) ^ 6 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) env.polynomial_rings_exists_lem_300.1
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ val_fld_5822) env.polynomial_rings_le_lem_1844
  have h_step_hyp_47444 : T ^ 3 ≤ G :=
    calc T ^ 3 ≤ T ^ 3000 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
      _ ≤ (h * T) ^ 3000 := pow_le_pow_left₀ val_fld_2864.le (le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740) _
      _ ≤ G := env.prop_fld_2206
  have val_fld_2938 : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_47444
  have h_ne_zero_hyp_1506 : (0 : ℝ) < G := by linarith
  have h_le_hyp_7464 : (10 : ℝ) ^ 18 ≤ G := by
    have core_arithmetic_eq_lem_23628 : ((10 : ℝ) ^ 6) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) val_fld_1694 3
    norm_num at core_arithmetic_eq_lem_23628 ⊢
    linarith
  have h_cont_hyp_170 : G ^ 3000 ≤ sc.ω.Λ := env.prop_fld_1654
  have h_le_hyp_7224 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := env.prop_fld_500
  have hm0 : (0 : ℝ) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) := Nat.cast_nonneg _
  have h_step_hyp_58010 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = T := Real.rpow_one _
  have h_ne_zero_hyp_1696 := h_step_hyp_52294.val_fld_5168
  have h_step_hyp_3454 := h_step_hyp_52294.prop_fld_1198
  have h_le_hyp_11928 : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ h_ne_zero_hyp_1696]; linarith
    linarith [h_le_hyp_14146.prop_fld_358]
  have prop_fld_1586 : Θ ≤ T := by
    have h1 : Θ ≤ Θ ^ 3000 := le_self_pow₀ (by linarith) (by norm_num)
    linarith [env.prop_fld_1010]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h_step_hyp_52294.prop_fld_2116
  have h_le_hyp_7764 : 2 * (r : ℝ) ≤ convexMeasureDef_68 β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (convexMeasureDef_68 β r : ℝ) := by unfold convexMeasureDef_68; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ h_ne_zero_hyp_1696]; nlinarith
    linarith
  have h_le_hyp_8560 : (convexMeasureDef_68 β r : ℝ) ≤ T := le_trans h_le_hyp_14146.val_fld_5334 prop_fld_1586
  have h_mem_hyp_3336 : ((convexMeasureDef_276 β r : ℝ≥0) : ℝ) = (convexMeasureDef_68 β r : ℝ) + 2 * r := by simp [convexMeasureDef_276]
  have hpc : (((2 * r : ℝ≥0)) : ℝ) = 2 * r := by push_cast; ring
  have key := log_le_lem_166 (T := T) (G := G) (m := (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ))
    (ρ := ((convexMeasureDef_276 β r : ℝ≥0) : ℝ)) (a := (convexMeasureDef_68 β r : ℝ)) (p := (((2 * r : ℝ≥0)) : ℝ)) val_fld_1694 h_step_hyp_47444 hm0 h_le_hyp_7224
    (by rw [h_mem_hyp_3336]; linarith) (by rw [h_mem_hyp_3336]; linarith) (Nat.cast_nonneg _) (by rw [hpc]; positivity)
    (by rw [hpc]; linarith)
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem, core_arithmetic_eq_lem_21820, core_arithmetic_eq_lem_17608, core_arithmetic_eq_lem_2572, core_arithmetic_eq_lem_3886⟩ := key
  have val_fld_4718 : G ≤ G ^ 2 := le_self_pow₀ val_fld_2938 (by norm_num)
  have h_le_hyp_10546 : G ≤ G ^ 16 := le_self_pow₀ val_fld_2938 (by norm_num)
  have h_lt_hyp_88 : (0 : ℝ) < G ^ 2 := by positivity
  have h_eq_hyp_1778 : ConvexMeasureStruct30 (G ^ 16) (G ^ 2) (G ^ 2)⁻¹ :=
    { prop_fld_1016 := by linarith
      prop_fld_2148 := by  linarith only [h_le_hyp_7464, val_fld_4718]
      prop_fld_396 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
      prop_fld_560 := le_of_eq (by rw [← pow_mul])
      prop_fld_1112 := by rw [one_div]
      prop_fld_2226 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_2938)
      coeff_nat_deg_sum_iff_lem := ⟨sc.ω, by
        rw [← pow_mul]
        exact (pow_le_pow_right₀ val_fld_2938 (by omega)).trans h_cont_hyp_170⟩ }
  have hcell : ∀ x, WittSubspaceNs42 (ζ x).toConvexMeasureNs1988 G G (1 / T) := fun x X hX => (hζ x).approx X hX
  have hpi := log_card_prop_lem_8 (S := G ^ 16) (δ := (G ^ 2)⁻¹) (by linarith)
    (by rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_2938 (by norm_num)))
    h_eq_hyp_1778.prop_fld_2226 sc.ω (by rw [← pow_mul]; exact (pow_le_pow_right₀ val_fld_2938 (by omega)).trans h_cont_hyp_170)
    (by linarith [le_trans (le_self_pow₀ val_fld_5822 (by norm_num : (3 : ℕ) ≠ 0)) h_step_hyp_47444]) h_le_hyp_10546 h_le_hyp_10546 hcell
  have hH : Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (Q : ℝ)) ≤ T ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
    have : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * Real.log Q ≤ T * T :=
      mul_le_mul (h_le_hyp_7224.trans h_step_hyp_58010) hQ (Real.log_natCast_nonneg Q) val_fld_2864.le
    nlinarith
  have h2 := convex_measure_prop_of_zmod_lem_308 h_eq_hyp_1778 (convexMeasureDef_276 β r : ℝ≥0) linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 hpi
  have h3 := CoreArithmeticNs32.log_card_le_lem_26 (q' := fun _ : ArtinGaloisNs1314 Φ β r => Q') h_eq_hyp_1778 (some (primeDef_168 i)) (2 * r : ℝ≥0) linear_recurrence_eq_lem_844
    (σ := T) val_fld_5822 linear_recurrence_eq_lem_372 hH (core_arithmetic_le_of_matrix_zmod_lem.trans (by linarith)) core_arithmetic_eq_lem_21820 h2
  have h4 := convex_measure_prop_of_zmod_lem_308 h_eq_hyp_1778 ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv]; exact core_arithmetic_eq_lem_17608) (core_arithmetic_le_of_matrix_zmod_lem.trans (by linarith)) core_arithmetic_eq_lem_21820 h3
  unfold convex_measure_eq_lem_6218
  refine ArtinDedekindLSeries.CoreArithmeticNs2200.convex_measure_prop_lem_578 (witt_subspace_prop_lem_1006 h4 (by rw [NNReal.coe_inv]; exact core_arithmetic_eq_lem_2572) le_rfl ?_)
  rw [NNReal.coe_inv]
  exact core_arithmetic_eq_lem_3886

end ArtinDedekindLSeries.ConvexMeasureNs720
