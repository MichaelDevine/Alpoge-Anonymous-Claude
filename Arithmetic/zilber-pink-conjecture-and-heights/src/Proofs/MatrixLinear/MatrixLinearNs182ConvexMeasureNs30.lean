import Mathlib
import Proofs.PolynomialRings.MatrixLinearNs182CardSumLe
import Proofs.CoreArithmetic.HPolyIff10
import Proofs.PolynomialRings.PolynomialRingsNs1584MvpolyPolyCoeff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.H.MatrixLinearNs182

open Metric Finset

noncomputable section

variable {n : ℕ}

def ConvexMeasureNs30 (P : ArtinGaloisNs1844 n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) : Prop :=
  (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ MatrixLinearNs4, P.β u k₀ = w) ∧ Indep P (CoreArithmeticNs38 S i k i' k') ∧
    v1 ∈ S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧ v2 ∈ S ∧ (v2 = i' ∨ v2 = k')

def MatrixLinearNs104 (P : ArtinGaloisNs1844 n) (S : Finset (Fin n)) (i k i' k' : Fin n) (MatrixLinearNs1282 : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (T : ℝ) : Prop :=
  (MatrixLinearNs1282 : Set ℂ) ⊆ R ∧ (∀ u ∈ MatrixLinearNs1282, IsDetMatrixLtPred (matrixDef_700 0 (x u)) (P.β u i) (P.β u k)) ∧
    (∀ u ∈ MatrixLinearNs1282, IsDetMatrixLtPred (matrixDef_700 1 (x u)) (P.β u i') (P.β u k')) ∧
    (i = k → ∀ u ∈ MatrixLinearNs1282, IsMatrixMatrixExistsPred10 (matrixDef_700 0 (x u))) ∧ (i' = k' → ∀ u ∈ MatrixLinearNs1282, IsMatrixMatrixExistsPred10 (matrixDef_700 1 (x u))) ∧
    (∀ u ∈ MatrixLinearNs1282, ∀ j, |(x u j : ℝ)| ≤ T) ∧
    ((∀ s ∈ CoreArithmeticNs38 S i k i' k', P.e s = 0) ∨ ∀ u ∈ MatrixLinearNs1282, u.im ≤ T)

theorem matrix_linear_prop_lem_2450 {P : ArtinGaloisNs1844 n} {S : Finset (Fin n)} {i k i' k' : Fin n} {MatrixLinearNs1282 : Finset ℂ}
    {x : ℂ → Fin 8 → ℤ} {T : ℝ} (h : MatrixLinearNs104 P S i k i' k' MatrixLinearNs1282 x T) {h_step_hyp_62292 : Finset ℂ} (hs : h_step_hyp_62292 ⊆ MatrixLinearNs1282) :
    MatrixLinearNs104 P S i k i' k' h_step_hyp_62292 x T := by
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := h
  refine ⟨(Finset.coe_subset.2 hs).trans h1, fun u hu => h2 u (hs hu), fun u hu => h3 u (hs hu),
    fun e u hu => h4 e u (hs hu), fun e u hu => h5 e u (hs hu), fun u hu => core_arithmetic_eq_lem_23628 u (hs hu), ?_⟩
  rcases h7 with h | h
  · exact Or.inl h
  · exact Or.inr fun u hu => h u (hs hu)

theorem mvpoly_poly_exists_lem_6 {P : ArtinGaloisNs1844 n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : ConvexMeasureNs30 P S i k i' k' v1 v2) {MatrixLinearNs1282 : Finset ℂ} {x : ℂ → Fin 8 → ℤ} {T : ℝ}
    (h : MatrixLinearNs104 P S i k i' k' MatrixLinearNs1282 x T) (z δ : ℕ) (hz2 : 2 ≤ z) (h_le_hyp_11242 : z ≤ 8) (hδ : 1 ≤ δ)
    (hst : MatrixLinearStateNs z δ (MatrixLinearNs1282 : Set ℂ) x) :
    ∃ Q : CardStruct152 (z - 1) → (Fin 8 → ℕ) → MvPolynomial (CoreArithmeticNs38 S i k i' k') ℂ,
      (∀ J' : CardStruct152 (z - 1), ∃ α ∈ IsMatrixLinearEqZeroPred6 J'.1 (8 * (2 ^ 39 * δ ^ 8)), Q J' α ≠ 0) ∧
      (∀ J' α s, (Q J' α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
      ∀ J' : CardStruct152 (z - 1), ∀ u ∈ MatrixLinearNs1282, ∑ α ∈ IsMatrixLinearEqZeroPred6 J'.1 (8 * (2 ^ 39 * δ ^ 8)),
        MvPolynomial.eval (fun s : CoreArithmeticNs38 S i k i' k' => P.β u s) (Q J' α) * prodDef_94 (x u) α = 0 := by
  obtain ⟨hc, -, h_mem_hyp_1638, hv1, h_ne_hyp_280, h_ne_hyp_232, h_mem_hyp_1862, matrix_linear_eq_lem_4296⟩ := hs
  obtain ⟨hR, prop_fld_1538, hM1, val_fld_4070, hN1, -, -⟩ := h
  have H := fun J' : CardStruct152 (z - 1) => PolynomialRingsNs360.H.poly_iff_lem_10 n P S i k i' k' v1 v2 MatrixLinearNs1282 x z δ hc h_mem_hyp_1638 hv1 h_ne_hyp_280
    h_ne_hyp_232 h_mem_hyp_1862 matrix_linear_eq_lem_4296 (hR.trans artin_galois_le_lem_3008) prop_fld_1538 hM1 val_fld_4070 hN1 hz2 h_le_hyp_11242 hδ hst J'.1 J'.2
  choose Q h_step_hyp_9322 h_le_hyp_5894 h_le_hyp_13352 using H
  exact ⟨Q, h_step_hyp_9322, h_le_hyp_5894, h_le_hyp_13352⟩

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_92 (P : ArtinGaloisNs1844 n) {S₀ : Finset (Fin n)} (d : ℕ)
    (Q : CardStruct152 1 → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ) (x : ℂ → Fin 8 → ℤ) (u : ℂ)
    (hrel : ∀ J' : CardStruct152 1, ∑ α ∈ IsMatrixLinearEqZeroPred6 J'.1 d,
      MvPolynomial.eval (fun s : S₀ => P.β u s) (Q J' α) * prodDef_94 (x u) α = 0)
    (U : Set ℂ) (polynomial_rings_eq_lem_148 : WittSubspaceNs76 (IsZmodLePred10 P d Q) (1 / 8) (1 / 8) U) (hu : u ∈ U) : x u = 0 := by
  obtain ⟨t, ch, ht, hd, hb, h0, happ⟩ := polynomial_rings_eq_lem_148
  funext ideal_zmod_eventually_lem
  let a : CardStruct152 1 := ⟨{ideal_zmod_eventually_lem}, by simp⟩
  have htu : t u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; linarith [ht u hu]
  have hmaps : Set.MapsTo (ch a) (ball 0 1) (closedBall (ch a 0) 3) := by
    intro q hq
    rw [mem_closedBall, dist_eq_norm]
    calc ‖ch a q - ch a 0‖ ≤ ‖ch a q‖ + ‖ch a 0‖ := norm_sub_le _ _
      _ ≤ 3 := by rw [h0 a]; linarith [hb a q hq]
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd a) hmaps htu
  rw [dist_eq_norm, dist_zero_right] at hs
  have hs' : ‖ch a (t u) - ch a 0‖ ≤ 1 / 2 := by
    have := ht u hu
    linarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : 1 / 2 ≤ ‖ch a (t u)‖ := by
    have := norm_sub_norm_le (ch a 0) (ch a (t u))
    rw [h0 a, norm_sub_rev] at this
    linarith
  obtain ⟨l, hl⟩ := happ u hu a
  have coeff_ne_zero_of_val_lem : IsZmodLePred10 P d Q a u ≠ 0 := by
    intro h
    rw [h, smul_zero, zero_sub, norm_neg] at hl
    linarith
  obtain ⟨α, hα⟩ : ∃ α, IsZmodLePred10 P d Q a u α ≠ 0 := by
    by_contra h
    push Not at h
    exact coeff_ne_zero_of_val_lem (funext h)
  have hr := hrel a
  rw [Finset.sum_eq_single_of_mem α.1 α.2
    (fun b hb coeff_ne_zero_of_val_lem => absurd (matrix_linear_mem_lem_942 ideal_zmod_eventually_lem d b hb α.1 α.2) coeff_ne_zero_of_val_lem)] at hr
  have hx : prodDef_94 (x u) α.1 = 0 := (mul_eq_zero.1 hr).resolve_left hα
  unfold prodDef_94 at hx
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hx
  obtain ⟨hxj, h_measurable_hyp_12⟩ := pow_eq_zero_iff'.1 hj
  have h_step_hyp_38906 : j = ideal_zmod_eventually_lem := by
    by_contra hne'
    have h_eq_hyp_6706 := α.2
    simp only [IsMatrixLinearEqZeroPred6, Finset.mem_filter] at h_eq_hyp_6706
    exact h_measurable_hyp_12 (h_eq_hyp_6706.2 j (by simp [a, hne']))
  subst h_step_hyp_38906
  simpa using hxj

theorem card_le_lem_1152 {P : ArtinGaloisNs1844 n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : ConvexMeasureNs30 P S i k i' k' v1 v2) (ε : ℝ) (hε : 0 < ε) :
    ∀ w : ℕ, w ≤ 6 → ∀ δ : ℕ, 1 ≤ δ → ∃ C : ℝ, ∃ T1 : ℕ, ∀ (T : ℕ) (MatrixLinearNs1282 : Finset ℂ)
      (x : ℂ → Fin 8 → ℤ), T1 ≤ T → MatrixLinearNs104 P S i k i' k' MatrixLinearNs1282 x T → MatrixLinearStateNs (w + 2) δ (MatrixLinearNs1282 : Set ℂ) x →
        (MatrixLinearNs1282.card : ℝ) ≤ C * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
  classical
  intro w
  induction w with
  | zero =>
    intro _ δ hδ
    obtain ⟨CoreArithmeticNs966, h_le_hyp_12582, hcov⟩ := SchemesCurvesNs32 P (CoreArithmeticNs38 S i k i' k') hs.2.1 (2 ^ 39 * δ ^ 8)
      (8 * (2 ^ 39 * δ ^ 8))
    refine ⟨CoreArithmeticNs966 * (1 / 8 : ℝ)⁻¹ ^ 2 * (16 * (2 / (3 * ε)) ^ 2) * 3, 2, ?_⟩
    intro T MatrixLinearNs1282 x hT h hst
    obtain ⟨Q, h_step_hyp_48448, h_step_hyp_24324, h_step_hyp_27498⟩ := mvpoly_poly_exists_lem_6 hs h 2 δ le_rfl (by norm_num) hδ hst
    have val_fld_6406 : (2 : ℝ) ≤ T := by exact_mod_cast hT
    obtain ⟨m, W, hm, h_exp_le_hyp_16, hW⟩ := hcov (2 - 1) Q h_step_hyp_24324 h_step_hyp_48448 MatrixLinearNs1282 T (1 / 8) (1 / 8) h.1 val_fld_6406
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.2.2.2.2.2.2
    have hB : ∀ j, ((MatrixLinearNs1282.filter (fun u => u ∈ W j)).card : ℝ) ≤ 3 := by
      intro j
      rcases hW j with hc | hc
      · have hempty : MatrixLinearNs1282.filter (fun u => u ∈ W j) = ∅ := by
          apply Finset.filter_eq_empty_iff.2
          intro u hu h_mem_hyp_3224
          have h0 := matrix_linear_eq_zero_of_mvpoly_poly_lem_92 P _ Q x u (fun J' => h_step_hyp_27498 J' u hu) _ hc ⟨h_mem_hyp_3224, hu⟩
          have diff_det_eq_of_matrix_lem_6 := (h.2.1 u hu).1
          rw [h0] at diff_det_eq_of_matrix_lem_6
          simp [matrixDef_700, Matrix.det_fin_two] at diff_det_eq_of_matrix_lem_6
        rw [hempty]
        norm_num
      · exact hc
    have hcard := card_le_lem_964 MatrixLinearNs1282 m W h_exp_le_hyp_16 3 hB
    have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
    have diff_on_diff_exists_lem_8 : Real.log (T / (1 / 8)) ^ 2 ≤ 16 * (2 / (3 * ε)) ^ 2 * (T : ℝ) ^ (3 * ε) := by
      have witt_subspace_eq_lem_2668 : (T : ℝ) / (1 / 8) = 8 * T := by ring
      have h4 : Real.log ((T : ℝ) ^ 4) = 4 * Real.log T := by
        rw [Real.log_pow]; norm_num
      have h_dvd_hyp_98 : Real.log (T / (1 / 8)) ≤ 4 * Real.log T := by
        rw [← h4, witt_subspace_eq_lem_2668]
        apply Real.log_le_log (by positivity)
        have h_le_hyp_10462 : (8 : ℝ) ≤ (T : ℝ) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) val_fld_6406 3
          norm_num at this
          linarith
        have h_eq_hyp_9418 : (T : ℝ) ^ 4 = T * T ^ 3 := by ring
        nlinarith
      have h0 : 0 ≤ Real.log (T / (1 / 8)) := Real.log_nonneg (by rw [witt_subspace_eq_lem_2668]; linarith)
      have := log_le_lem_30 T (3 * ε) val_fld_5822 (by positivity)
      nlinarith
    calc (MatrixLinearNs1282.card : ℝ) ≤ m * 3 := hcard
      _ ≤ (CoreArithmeticNs966 * (1 / 8 : ℝ)⁻¹ ^ 2 * Real.log (T / (1 / 8)) ^ 2) * 3 :=
          mul_le_mul_of_nonneg_right hm (by norm_num)
      _ ≤ (CoreArithmeticNs966 * (1 / 8 : ℝ)⁻¹ ^ 2 * (16 * (2 / (3 * ε)) ^ 2 * (T : ℝ) ^ (3 * ε))) * 3 := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (mul_nonneg h_le_hyp_12582 (by positivity))
      _ = _ := by rw [Nat.cast_zero, zero_add, mul_one]; ring
  | succ w ih =>
    intro hw δ hδ
    have core_arithmetic_eq_lem_3242 : 1 ≤ 8 * (2 ^ 39 * δ ^ 8) := by
      have : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ hδ
      have : 1 ≤ 2 ^ 39 := Nat.one_le_two_pow
      nlinarith
    obtain ⟨h_step_hyp_18308, h_le_hyp_10326, MatrixLinearNs2180, h_step_hyp_46586⟩ := PolynomialRingsNs360.H.polynomial_rings_eq_lem_178 (8 * (2 ^ 39 * δ ^ 8))
      (Finset.Nat.antidiagonalTuple 8 (8 * (2 ^ 39 * δ ^ 8))).card ε core_arithmetic_eq_lem_3242 hε
    have hD1 : 1 ≤ matrixLinearDef_982 (8 * (2 ^ 39 * δ ^ 8)) ε := by
      have hh : 1 ≤ matrixLinearDef_1290 ε := by
        unfold matrixLinearDef_1290
        exact Nat.one_le_iff_ne_zero.2 (by
          have : 0 < 16 / ε := by positivity
          exact (Nat.ceil_pos.2 this).ne')
      have hp : 1 ≤ (8 * (2 ^ 39 * δ ^ 8)) ^ 8 := Nat.one_le_pow _ _ core_arithmetic_eq_lem_3242
      have h2 : 2 ≤ 2 ^ 26 * (8 * (2 ^ 39 * δ ^ 8)) ^ 8 * matrixLinearDef_1290 ε := by
        have : 2 ≤ 2 ^ 26 := by norm_num
        calc 2 ≤ 2 ^ 26 * 1 * 1 := by norm_num
          _ ≤ _ := by gcongr
      unfold matrixLinearDef_982 matrixLinearDef_1360
      omega
    obtain ⟨C', h_step_hyp_13754, h_mem_hyp_962⟩ := ih (by omega) (matrixLinearDef_982 (8 * (2 ^ 39 * δ ^ 8)) ε) hD1
    obtain ⟨CoreArithmeticNs966, h_le_hyp_12582, hcov⟩ := SchemesCurvesNs32 P (CoreArithmeticNs38 S i k i' k') hs.2.1 (2 ^ 39 * δ ^ 8)
      (8 * (2 ^ 39 * δ ^ 8))
    have h_lt_hyp_2194 : 0 < min h_step_hyp_18308 (1 / 2) := lt_min h_le_hyp_10326 (by norm_num)
    refine ⟨CoreArithmeticNs966 * (4 / (min h_step_hyp_18308 (1 / 2)) ^ 2) *
      ((2 * (matrixLinearDef_982 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * (2 / ε) ^ 2) * (3 + |C'|),
      max (max MatrixLinearNs2180 h_step_hyp_13754) 2, ?_⟩
    intro T MatrixLinearNs1282 x hT h hst
    have val_fld_2864 : MatrixLinearNs2180 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
    have h_le_hyp_14072 : h_step_hyp_13754 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
    have val_fld_6406 : 2 ≤ T := le_trans (le_max_right _ _) hT
    have h_le_hyp_5486 : (2 : ℝ) ≤ T := by exact_mod_cast val_fld_6406
    have h_lt_hyp_1728 : (0 : ℝ) < T := by linarith
    obtain ⟨Q, h_step_hyp_48448, h_step_hyp_24324, h_step_hyp_27498⟩ := mvpoly_poly_exists_lem_6 hs h (w + 1 + 2) δ (by omega) (by omega) hδ hst
    have h_eq_hyp_2690 := Real.rpow_pos_of_pos h_lt_hyp_1728 (-ε)
    have h_le_hyp_9260 : (T : ℝ) ^ (-ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hr0 : 0 < min h_step_hyp_18308 (1 / 2) * (T : ℝ) ^ (-ε) / 2 := by positivity
    have h_step_hyp_51420 : min h_step_hyp_18308 (1 / 2) * (T : ℝ) ^ (-ε) / 2 ≤ 1 / 4 := by
      have := min_le_right h_step_hyp_18308 (1 / 2 : ℝ)
      nlinarith
    have h_lt_hyp_1032 : 0 < (T : ℝ) ^ (-(2 * (matrixLinearDef_982 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) :=
      Real.rpow_pos_of_pos h_lt_hyp_1728 _
    have h_le_hyp_14512 : (T : ℝ) ^ (-(2 * (matrixLinearDef_982 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) ≤ 1 / 4 := by
      have h1 : (T : ℝ) ^ (-(2 * (matrixLinearDef_982 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) ≤ (T : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by
          have : (0 : ℝ) ≤ (matrixLinearDef_982 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) := Nat.cast_nonneg _
          linarith)
      have h2 : (T : ℝ) ^ (-(2 : ℝ)) = 1 / (T : ℝ) ^ 2 := by
        rw [Real.rpow_neg h_lt_hyp_1728.le, Real.rpow_two, one_div]
      have h3 : 1 / (T : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      calc _ ≤ _ := h1
        _ = _ := h2
        _ ≤ 1 / 4 := h3
    obtain ⟨m, W, hm, h_exp_le_hyp_16, hW⟩ := hcov (w + 1 + 2 - 1) Q h_step_hyp_24324 h_step_hyp_48448 MatrixLinearNs1282 T
      (min h_step_hyp_18308 (1 / 2) * (T : ℝ) ^ (-ε) / 2) ((T : ℝ) ^ (-(2 * (matrixLinearDef_982 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)))
      h.1 h_le_hyp_5486 hr0 h_step_hyp_51420 h_lt_hyp_1032 h_le_hyp_14512 h.2.2.2.2.2.2
    have hA1 : (1 : ℝ) ≤ (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hB : ∀ j, ((MatrixLinearNs1282.filter (fun u => u ∈ W j)).card : ℝ) ≤
        (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
      intro j
      rcases hW j with hc | hc
      · have hUs : ((MatrixLinearNs1282.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ) ⊆ W j ∩ MatrixLinearNs1282 := by
          intro u hu
          have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
          exact ⟨hu'.2, hu'.1⟩
        have hc' := PolynomialRingsNs360.A.core_arithmetic_eq_lem_3426 _ _ (IsZmodLePred10 P (8 * (2 ^ 39 * δ ^ 8)) Q)
          (min h_step_hyp_18308 (1 / 2) * (T : ℝ) ^ (-ε) / 2) (h_step_hyp_18308 * (T : ℝ) ^ (-ε) / 2)
          ((T : ℝ) ^ (-(2 * (matrixLinearDef_982 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)))
          ((T : ℝ) ^ (-(2 * (matrixLinearDef_982 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) _ _
          (by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) h_eq_hyp_2690.le)
          le_rfl hUs hc
        obtain ⟨t, ch, h_step_hyp_22396⟩ := (matrix_linear_iff_lem_1278 _ _ _ _).1 hc'
        have hrel : IsMvpolyPolyTotDegExistsPred24 (w + 1 + 2) (8 * (2 ^ 39 * δ ^ 8)) (IsZmodLePred10 P (8 * (2 ^ 39 * δ ^ 8)) Q) x
            ((MatrixLinearNs1282.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ) := by
          intro J' u hu
          have hu' : u ∈ MatrixLinearNs1282 := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1
          exact (Finset.sum_coe_sort (IsMatrixLinearEqZeroPred6 J'.1 (8 * (2 ^ 39 * δ ^ 8)))
            (fun α => MvPolynomial.eval (fun s : CoreArithmeticNs38 S i k i' k' => P.β u s) (Q J' α) *
              prodDef_94 (x u) α)).trans (h_step_hyp_27498 J' u hu')
        have hxb : ∀ u ∈ ((MatrixLinearNs1282.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ), ∀ j',
            |(x u j' : ℝ)| ≤ (T : ℝ) :=
          fun u hu j' => h.2.2.2.2.2.1 u (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1 j'
        have h_eq_hyp_7104 := h_step_hyp_46586 (w + 1 + 2) x T _ (IsZmodLePred10 P (8 * (2 ^ 39 * δ ^ 8)) Q) t ch (by omega)
          (by omega) (fun J' => card_le_lem_768 J'.1 _) val_fld_2864 hxb hrel h_step_hyp_22396
        have h_mem_hyp_3838 := h_mem_hyp_962 T (MatrixLinearNs1282.filter (fun u => u ∈ W j)) x h_le_hyp_14072
          (matrix_linear_prop_lem_2450 h (Finset.filter_subset _ _)) h_eq_hyp_7104
        calc _ ≤ C' * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := h_mem_hyp_3838
          _ ≤ |C'| * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
          _ ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by nlinarith
      · calc _ ≤ 3 := hc
          _ ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by nlinarith [abs_nonneg C']
    have hcard := card_le_lem_964 MatrixLinearNs1282 m W h_exp_le_hyp_16 _ hB
    have hte := Real.rpow_pos_of_pos h_lt_hyp_1728 ε
    have norm_le_lem_480 : (min h_step_hyp_18308 (1 / 2) * (T : ℝ) ^ (-ε) / 2)⁻¹ ^ 2 =
        4 / (min h_step_hyp_18308 (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε) := by
      have ht : (T : ℝ) ^ (-ε) = ((T : ℝ) ^ ε)⁻¹ := Real.rpow_neg h_lt_hyp_1728.le ε
      have polynomial_rings_eq_lem_2624 : (T : ℝ) ^ (2 * ε) = ((T : ℝ) ^ ε) ^ 2 := by
        rw [show 2 * ε = ε * 2 by ring, Real.rpow_mul h_lt_hyp_1728.le, Real.rpow_two]
      rw [ht, polynomial_rings_eq_lem_2624]
      have h1 : min h_step_hyp_18308 (1 / 2) ≠ 0 := h_lt_hyp_2194.ne'
      have h2 : (T : ℝ) ^ ε ≠ 0 := hte.ne'
      field_simp
      ring
    have diff_on_diff_exists_lem_8 : Real.log (T / (T : ℝ) ^ (-(2 * (matrixLinearDef_982 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) =
        (2 * (matrixLinearDef_982 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) * Real.log T := by
      rw [Real.log_div h_lt_hyp_1728.ne' h_lt_hyp_1032.ne', Real.log_rpow h_lt_hyp_1728]
      ring
    have hls := log_le_lem_30 T ε (by linarith) hε
    have matrix_linear_eq_lem_5150 : (T : ℝ) ^ (2 * ε) * (T : ℝ) ^ ε * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) =
        (T : ℝ) ^ (3 * ε * (((w + 1 : ℕ) : ℝ) + 1)) := by
      rw [← Real.rpow_add h_lt_hyp_1728, ← Real.rpow_add h_lt_hyp_1728]
      congr 1
      push_cast
      ring
    have h_ne_zero_hyp_1368 : 0 ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
      have := abs_nonneg C'
      positivity
    calc (MatrixLinearNs1282.card : ℝ) ≤ m * ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := hcard
      _ ≤ (CoreArithmeticNs966 * (min h_step_hyp_18308 (1 / 2) * (T : ℝ) ^ (-ε) / 2)⁻¹ ^ 2 *
            Real.log (T / (T : ℝ) ^ (-(2 * (matrixLinearDef_982 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) ^ 2) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hm h_ne_zero_hyp_1368
      _ = CoreArithmeticNs966 * (4 / (min h_step_hyp_18308 (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε)) *
            ((2 * (matrixLinearDef_982 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * Real.log T ^ 2) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by
          rw [norm_le_lem_480, diff_on_diff_exists_lem_8]; ring
      _ ≤ CoreArithmeticNs966 * (4 / (min h_step_hyp_18308 (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε)) *
            ((2 * (matrixLinearDef_982 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * ((2 / ε) ^ 2 * (T : ℝ) ^ ε)) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by
          apply mul_le_mul_of_nonneg_right _ h_ne_zero_hyp_1368
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg h_le_hyp_12582 (by positivity))
          exact mul_le_mul_of_nonneg_left hls (by positivity)
      _ = (CoreArithmeticNs966 * (4 / (min h_step_hyp_18308 (1 / 2)) ^ 2) *
            ((2 * (matrixLinearDef_982 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * (2 / ε) ^ 2) * (3 + |C'|)) *
            ((T : ℝ) ^ (2 * ε) * (T : ℝ) ^ ε * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by ring
      _ = _ := by rw [matrix_linear_eq_lem_5150]

end

end PolynomialRingsNs360.H.MatrixLinearNs182
