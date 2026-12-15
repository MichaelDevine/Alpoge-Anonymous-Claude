module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CombinatoricsGraphNs678MatrixLinearNs104
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

set_option maxHeartbeats 800000 in
theorem combinatorics_graph_prop_lem_672 (hH : IsExpGaloisExistsPred) : ∃ (h_step_hyp_17068 : ℕ) (C : ℝ), ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → AbelianHeightsNs136)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ),
    MatrixLinearNs104 ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em →
    ∀ Y : CoreArithmeticStruct356 w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em,
    WittSubspaceNs42 (ConvexMeasureNs1482.IsZmodZmodPropPred24 (1 / 2) (fun _ : σ => q₂) Y.y) (R + Θ ^ C) (D + sc.T ^ c) (o + sc.T ^ (-(9 / 10 : ℝ))) := by
  refine ⟨0, 4, fun ce _ => ⟨1260, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em hy Y
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hy.step.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have hc1 : 1 ≤ c := by omega
  have h_eq_hyp_7168 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ h_le_hyp_10286 hk).trans hy.step.pow_le
  have prop_fld_1586 : Θ ≤ sc.T := by simpa using h_eq_hyp_7168 1 hc1
  have h_le_hyp_7448 : Θ ^ 4 ≤ sc.T := h_eq_hyp_7168 4 (by omega)
  have h_mem_hyp_1064 : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ val_fld_5822 hk
  have hh : sc.T ≤ h := by
    have := hy.prime_val_lt_lem_2.prop_fld_1688
    exact (by simpa using h_mem_hyp_1064 1 hc1 : sc.T ≤ sc.T ^ c).trans this
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := by linarith
  have h_mem_hyp_2814 : (100 : ℝ) ≤ h * sc.T := by nlinarith
  have h_le_hyp_4734 : (1 : ℝ) ≤ h * sc.T := by linarith
  have h_log_height_hyp_12 : Real.log sc.T ≤ Θ := by
    refine le_trans ?_ hy.step.hT
    exact Real.log_le_log (by linarith) (by nlinarith)
  set S : ℝ := (h * sc.T) ^ 9 with hS
  set S₁ : ℝ := 30 * sc.T with hS₁
  set δ' : ℝ := sc.T ^ (-(9 / 10 : ℝ)) / 30 with prop_fld_1140
  have h_eq_hyp_5220 : 0 < sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have h_step_hyp_53286 : sc.T⁻¹ ≤ sc.T ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_1344 : (100 : ℝ) ^ 8 ≤ (h * sc.T) ^ 8 := pow_le_pow_left₀ (by norm_num) h_mem_hyp_2814 8
  have h_sum_le_hyp_30 : 10 ^ 9 * (h * sc.T) ≤ S := by
    rw [hS, pow_succ]; nlinarith
  have h_le_hyp_10858 : (30 * sc.T) ^ 8 ≤ S := by
    have h1 : (30 * sc.T) ^ 8 ≤ (h * sc.T) ^ 8 :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) 8
    have h2 : (h * sc.T) ^ 8 ≤ (h * sc.T) ^ 9 := pow_le_pow_right₀ h_le_hyp_4734 (by norm_num)
    linarith
  have val_fld_5458 : (100 : ℝ) ^ 5 ≤ sc.T := by
    refine le_trans ?_ (h_eq_hyp_7168 5 (by omega))
    exact pow_le_pow_left₀ (by norm_num) hΘ 5
  have h_card_lt_hyp : ConvexMeasureStruct30 S S₁ δ' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (1 : ℝ) ≤ (h * sc.T) ^ 8 := one_le_pow₀ h_le_hyp_4734
      nlinarith
    · rw [hS₁]; nlinarith
    · have h1 : (1 : ℝ) ≤ S₁ := by rw [hS₁]; linarith
      have h2 : S₁ ≤ S₁ ^ 8 := le_self_pow₀ h1 (by norm_num)
      exact h2.trans h_le_hyp_10858
    · exact h_le_hyp_10858
    · rw [hS₁, prop_fld_1140, one_div, mul_inv]
      have : (30 : ℝ)⁻¹ * sc.T⁻¹ ≤ (30 : ℝ)⁻¹ * sc.T ^ (-(9 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left h_step_hyp_53286 (by norm_num)
      linarith
    · rw [prop_fld_1140]
      have : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
      linarith
    · refine ⟨sc.ω, ?_⟩
      rw [hS, ← pow_mul]
      exact (pow_le_pow_right₀ h_le_hyp_4734 (by omega)).trans hy.prime_val_lt_lem_2.prop_fld_1558
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_le_hyp_15372 : (1 : ℝ) ≤ q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₂)
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have h_step_hyp_49656 : (q₂ : ℝ) ≤ q := by nlinarith [hy.val_fld_118]
  have hlq : Real.log q ≤ Θ := hy.log_le_fld_12
  have h_log_lt_hyp_62 : 0 ≤ Real.log q := Real.log_nonneg polynomial_rings_eq_lem_774
  have h_step_hyp_17102 : Real.log q₂ ≤ Real.log q := Real.log_le_log (by linarith) h_step_hyp_49656
  have h_log_le_hyp_904 : 0 ≤ Real.log q₂ := Real.log_nonneg h_le_hyp_15372
  have hM : (Fintype.card σ : ℝ) ≤ Θ := hy.step.names
  have prop_fld_1538 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have prod_prop_lem : Real.log ((∏ _α : σ, (q : ℝ)) * ∏ _α : σ, (q₂ : ℝ)) ≤ (2 * Θ) ^ 2 := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (Fintype.card σ : ℝ) * Real.log q ≤ Θ * Θ := mul_le_mul hM hlq h_log_lt_hyp_62 (by linarith)
    have h2 : (Fintype.card σ : ℝ) * Real.log q₂ ≤ Θ * Θ :=
      mul_le_mul hM (h_step_hyp_17102.trans hlq) h_log_le_hyp_904 (by linarith)
    nlinarith
  have hθ : (((1 / 2 : ℝ≥0)) : ℝ) = 1 / 2 := by norm_num
  have diff_on_diff_exists_lem_8 : Real.log (2 * Θ / δ') ≤ 3 * Θ := by
    have hpos : 0 < 2 * Θ / δ' := by rw [prop_fld_1140]; positivity
    have hle : 2 * Θ / δ' ≤ sc.T ^ 3 := by
      rw [prop_fld_1140, div_le_iff₀ (by positivity)]
      have h1 : sc.T ^ 3 * (sc.T ^ (-(9 / 10 : ℝ)) / 30) ≥ sc.T ^ 3 * (sc.T⁻¹ / 30) := by
        have : sc.T⁻¹ / 30 ≤ sc.T ^ (-(9 / 10 : ℝ)) / 30 := by linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h2 : sc.T ^ 3 * (sc.T⁻¹ / 30) = sc.T * sc.T / 30 := by
        field_simp
      nlinarith
    calc Real.log (2 * Θ / δ') ≤ Real.log (sc.T ^ 3) := Real.log_le_log hpos hle
      _ = 3 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * Θ := by linarith
  have hK : 200 * (((1 / 2 : ℝ≥0) : ℝ) + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) + 20 ≤ Θ ^ 4 := by
    rw [hθ]
    have h1 : 0 ≤ 1000 * Θ := by linarith
    have h2 : 1000 * Θ * (1 + Real.log (2 * Θ / δ')) ≤ 1000 * Θ * (1 + 3 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith) h1
    have h3 : 200 * ((1 : ℝ) / 2 + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) =
        1000 * Θ * (1 + Real.log (2 * Θ / δ')) := by ring
    have h4 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
    nlinarith
  have hR : R ≤ Θ := hy.combinatorics_graph_iff_lem_524
  have hsplit := ConvexMeasureNs1482.log_prop_of_prod_lem_10 (q := fun _ : σ => q) (q' := fun _ : σ => q₂) h_card_lt_hyp (1 / 2)
    (by rw [hθ, hS₁]; linarith) (s := 2 * Θ) (by linarith) (by rw [hS₁]; linarith) prod_prop_lem
    (by rw [hS₁]; linarith)
    (by rw [hS₁]; linarith)
    (by
      have : D ≤ h * sc.T := hy.prop_fld_2054
      rw [le_div_iff₀ (by norm_num)]; nlinarith)
    Y.rat
  refine witt_subspace_prop_lem_1006 hsplit ?_ ?_ ?_
  · have : Θ ^ (4 : ℝ) = Θ ^ 4 := by exact_mod_cast Real.rpow_natCast Θ 4
    rw [this]; linarith
  · have h_mem_hyp_2646 : Real.log S ≤ 9 * Θ := by
      rw [hS, Real.log_pow]; push_cast; linarith [hy.step.hT]
    have core_arithmetic_eq_lem_23628 : 0 ≤ 20 * S₁ ^ 6 := by positivity
    have h1 : 20 * S₁ ^ 6 * Real.log S ≤ 20 * S₁ ^ 6 * (9 * sc.T) :=
      mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_eq_lem_23628
    have h2 : 20 * S₁ ^ 6 * (9 * sc.T) = 131220000000 * sc.T ^ 7 := by rw [hS₁]; ring
    have h3 : (10 : ℝ) ^ 12 ≤ sc.T ^ 6 := by
      calc (10 : ℝ) ^ 12 = 100 ^ 6 := by norm_num
        _ ≤ sc.T ^ 6 := pow_le_pow_left₀ (by norm_num) hT 6
    have h4 : sc.T ^ 13 ≤ sc.T ^ c := h_mem_hyp_1064 13 (by omega)
    have h5 : sc.T ^ 13 = sc.T ^ 7 * sc.T ^ 6 := by ring
    have h7 : 0 ≤ sc.T ^ 7 := by positivity
    nlinarith
  · rw [hθ, prop_fld_1140]
    nlinarith

end ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678
