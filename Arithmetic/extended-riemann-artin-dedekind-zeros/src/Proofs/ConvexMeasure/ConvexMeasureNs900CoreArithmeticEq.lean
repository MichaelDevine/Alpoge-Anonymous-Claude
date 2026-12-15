module
public import Proofs.ConvexMeasure.ConvexMeasureNs900ConvexMeasureStruct64
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs900
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.ConvexMeasureNs1532 ArtinDedekindLSeries.TensorLiouvilleNs168

def core_arithmetic_eq_lem_24524 (artinGaloisDef_1328 matrixDef_284 cS : ℕ) (c₁ : ℝ) : ℕ := 10 ^ 6 * (artinGaloisDef_1328 + matrixDef_284 + cS + ⌈c₁⌉₊ + 1)

structure ConvexMeasureStruct82 (artinGaloisDef_1328 c : ℕ) (Θ : ℝ) (sc : CoreArithmeticNs3364) (h η : ℝ) (m : ℕ) (M : ℝ) (e e' : ℕ → ℕ) (G : ℕ)
    (N len : ℝ) : Prop where
  core_arithmetic_le_lem_686 : 10 ^ 9 ≤ Θ
  artin_galois_le_lem_1846 : 10 ^ 5000 ≤ sc.T
  prop_fld_538 : ∀ n ≤ c, Θ ^ n ≤ sc.T
  val_fld_426 : (c : ℝ) * Real.log sc.T ≤ 3 * Θ
  T_pow : ∀ n ≤ c, sc.T ^ n ≤ h
  val_fld_6058 : 0 < η
  prop_fld_1322 : η ≤ Θ ^ (-(c : ℝ))
  prop_fld_2200 : o₁ sc ≤ Θ ^ (-((c : ℝ) / 243))
  prop_fld_726 : 2 ≤ M
  prop_fld_500 : M * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ)
  finrank_le_lem_122 : (m : ℝ) ^ 2 ≤ Θ
  exp_le_lem_612 : N ≤ 2 * Θ
  artin_galois_le_lem_98 : 0 ≤ len
  witt_subspace_le_lem_564 : len ≤ N
  prop_fld_1962 : 1 ≤ e 0
  matrix_linear_eq_lem_4676 : ∀ s ≤ m, e 0 ≤ e s ∧ e s ≤ e' s
  prop_fld_2266 : ∀ s ≤ m, (e' s : ℝ) ≤ Θ
  artin_galois_le_lem_1336 : (Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 20 ≤ (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ)
  mvpoly_poly_le_lem_180 : (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) ≤ 2 * ((Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 20)
  combinatorics_graph_le_lem_480 : Θ ^ ((c : ℝ) / 2) ≤ convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ)
  combinatorics_graph_le_lem_1412 : convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) ≤ sc.T
  prop_fld_518 : 0 ≤ logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))
  val_fld_2032 : logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ)) ≤ Θ ^ (-((c : ℝ) / 10))
  t_eq : (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) = convexMeasureDef_182 h Θ / mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ
  prop_fld_270 : h / Θ ^ (4 * artinGaloisDef_1328 + 10) ≤ (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ)
  matrix_linear_le_lem_810 : (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * artinGaloisDef_1328 + 10)

theorem card_prop_of_sum_lem (artinGaloisDef_1328 c : ℕ) (hc : 10 ^ 6 * (artinGaloisDef_1328 + 1) ≤ c) {Θ : ℝ} {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : ConvexMeasureStruct64 (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s)) :
    ConvexMeasureStruct82 artinGaloisDef_1328 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length := by
  classical
  have env := H.env
  have hΘ : (10 : ℝ) ^ 9 ≤ Θ := H.core_arithmetic_le_lem_686
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (one_le_pow₀ (by norm_num)) hΘ
  have h_le_hyp_6660 : (0 : ℝ) < Θ := lt_of_lt_of_le one_pos h_le_hyp_10286
  have h_le_hyp_11928 : (20 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have val_fld_5458 : (10 : ℝ) ^ 5000 ≤ sc.T := env.polynomial_rings_exists_lem_300.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_5458
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_eq_hyp_7168 : Θ ^ c ≤ sc.T := env.prop_fld_1010
  have h_mem_hyp_1064 : sc.T ^ c ≤ h := env.polynomial_rings_le_lem_1844
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := le_trans (pow_nonneg val_fld_2864.le _) h_mem_hyp_1064
  have hPc : Θ ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact h_eq_hyp_7168
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have prop_fld_2202 : ((4 * artinGaloisDef_1328 + 21 : ℕ) : ℝ) ≤ (c : ℝ) / 2 := by
    have h1 : ((10 ^ 6 * (artinGaloisDef_1328 + 1) : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
    have h2 : (0 : ℝ) ≤ artinGaloisDef_1328 := Nat.cast_nonneg artinGaloisDef_1328
    push_cast at h1 ⊢
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he0 : 1 ≤ e 0 := by
    have hf := H.floor
    have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_dvd_hyp_100 : 0 < ((m : ℝ) + 1) * Real.log 5 := mul_pos (by positivity) h5
    have h_card_hyp_30 : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg hc0 h_log_height_hyp_12
    rcases Nat.eq_zero_or_pos (e 0) with h0 | h0
    · rw [h0] at hf
      push_cast at hf
      linarith
    · exact h0
  have he'0 : (1 : ℝ) ≤ e' 0 := by rw [H.supp_coeff_eq_zero_of_mvpoly_poly_lem]; exact_mod_cast he0
  have matrix_linear_eq_zero_lem_508 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have h_le_hyp_15020 : (m : ℝ) ^ 2 ≤ Θ :=
    le_trans (le_mul_of_one_le_right (by positivity) he'0) (H.prop_fld_2266 0 (Nat.zero_le _))
  have h_le_hyp_8944 : ∀ s ≤ m, (e' s : ℝ) ≤ Θ := fun s hs =>
    le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) matrix_linear_eq_zero_lem_508) (H.prop_fld_2266 s hs)
  have hmono : ∀ s ≤ m, e 0 ≤ e s := by
    intro s hs
    induction s with
    | zero => exact le_rfl
    | succ k ih =>
      have hg := H.abelian_heights_eq_lem_3072 k (by omega)
      exact le_trans (ih (by omega)) (by omega)
  have hS : (L.sum : ℝ) ≤ (m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ) := by
    have h1 : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), e' s :=
      hN.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun s _ => Nat.sub_le _ _))
    exact_mod_cast h1
  have hsum : (m : ℝ) * ((m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ)) ≤ ((m : ℝ) + 1) * Θ := by
    rw [← mul_assoc, Finset.mul_sum]
    calc ∑ s ∈ Finset.range (m + 1), (m : ℝ) * m * e' s
        ≤ ∑ _s ∈ Finset.range (m + 1), Θ := Finset.sum_le_sum fun s hs => by
          have h1 := H.prop_fld_2266 s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
          nlinarith
      _ = ((m : ℝ) + 1) * Θ := by simp
  have hX : (m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ) ≤ 2 * Θ := by
    refine le_of_mul_le_mul_left (hsum.trans ?_) (by linarith : (0 : ℝ) < m)
    nlinarith [mul_nonneg (sub_nonneg.2 hm1) h_le_hyp_6660.le]
  have h_le_hyp_7142 : (1 : ℝ) ≤ Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = (Fintype.card Λ : ℝ) * ((m : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_log_le_hyp_1024 : (c : ℝ) * Real.log sc.T ≤ 3 * Θ := by
    have h1 := H.convex_measure_le_lem_1784
    have h2 := H.lo_le
    have h3 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y :=
      mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one sc.log_le_lem_1052)
    linarith
  have ho₁ : o₁ sc ≤ Θ ^ (-((c : ℝ) / 243)) := by
    have e1 : o₁ sc = sc.T ^ (-(1 / 243 : ℝ)) := by
      unfold o₁ ConvexMeasureNs1482.tendstoDef; norm_num
    have e2 : Θ ^ (-((c : ℝ) / 243)) = (Θ ^ (c : ℝ)) ^ (-(1 / 243 : ℝ)) := by
      rw [← Real.rpow_mul h_le_hyp_6660.le]; congr 1; ring
    rw [e1, e2]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hPc (by norm_num)
  have hxe : (Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 20 = Θ ^ (4 * artinGaloisDef_1328 + 20) := by rw [← pow_mul, ← pow_add]
  have hx1 : (1 : ℝ) ≤ (Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 20 := by rw [hxe]; exact one_le_pow₀ h_le_hyp_10286
  have h_le_hyp_13732 : (Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 20 ≤ (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) := by unfold mvpoly_poly_eq_zero_of_prime_val_lem; exact Nat.le_ceil _
  have hkle : (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) ≤ 2 * ((Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 20) := by
    unfold mvpoly_poly_eq_zero_of_prime_val_lem; exact (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ := lt_of_lt_of_le one_pos (hx1.trans h_le_hyp_13732)
  have hA2 : Θ ^ ((c : ℝ) / 2) * Θ ^ ((c : ℝ) / 2) = Θ ^ (c : ℝ) := by
    rw [← Real.rpow_add h_le_hyp_6660]; congr 1; ring
  have h_step_hyp_5882 : 2 * (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) ≤ Θ ^ ((c : ℝ) / 2) := by
    calc 2 * (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) ≤ 4 * Θ ^ (4 * artinGaloisDef_1328 + 20) := by rw [← hxe]; linarith
      _ ≤ Θ * Θ ^ (4 * artinGaloisDef_1328 + 20) := by gcongr; linarith
      _ = Θ ^ ((4 * artinGaloisDef_1328 + 21 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, show 4 * artinGaloisDef_1328 + 21 = (4 * artinGaloisDef_1328      + 20) + 1 by ring, pow_succ]; ring
      _ ≤ Θ ^ ((c : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le          h_le_hyp_10286 prop_fld_2202
  have matrix_eq_zero_lem_168 : Θ ^ ((c : ℝ) / 2) ≤ convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) := by
    unfold convexMeasureDef_456
    refine le_min ?_ ?_
    · rw [le_div_iff₀ (by linarith)]
      calc Θ ^ ((c : ℝ) / 2) * (2 * (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ)) ≤ Θ ^ ((c : ℝ) / 2) * Θ ^ ((c : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left h_step_hyp_5882 (by positivity)
        _ = Θ ^ (c : ℝ) := hA2
        _ ≤ 2 ^ G := H.prop_fld_2206
    · exact (Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (by linarith)).trans hPc
  have h_lt_hyp_1466 : 0 < convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) := lt_of_lt_of_le (by positivity) matrix_eq_zero_lem_168
  have hϖ : logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ)) ≤ Θ ^ (-((c : ℝ) / 10)) := by
    generalize convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) = J at matrix_eq_zero_lem_168 h_lt_hyp_1466 ⊢
    unfold logSqrtDef_4
    have hs : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt h_lt_hyp_1466.le
    have hs0 : 0 ≤ Real.sqrt J := Real.sqrt_nonneg J
    have diff_on_diff_exists_lem_8 : Real.log J ≤ 2 * Real.sqrt J := by
      have h1 := Real.log_le_rpow_div h_lt_hyp_1466.le (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at h1
      linarith [show Real.sqrt J / (1 / 2) = 2 * Real.sqrt J by ring]
    have hsA : Θ ^ ((c : ℝ) / 4) ≤ Real.sqrt J := by
      have h1 := Real.sqrt_le_sqrt matrix_eq_zero_lem_168
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h_le_hyp_6660.le] at h1
      have matrix_linear_eq_lem_662 : (c : ℝ) / 4 = (c : ℝ) / 2 * (1 / 2) := by ring
      rw [matrix_linear_eq_lem_662]; exact h1
    have hu0 : 0 ≤ Θ ^ (-((c : ℝ) / 10)) := by positivity
    have hu : (Θ ^ (-((c : ℝ) / 10))) ^ 2 * Θ ^ ((c : ℝ) / 4) = Θ ^ ((c : ℝ) / 20) := by
      rw [sq, ← Real.rpow_add h_le_hyp_6660, ← Real.rpow_add h_le_hyp_6660]; congr 1; ring
    have h_le_hyp_11598 : (20 : ℝ) ≤ Θ ^ ((c : ℝ) / 20) := by
      have h1 : (1 : ℝ) ≤ (c : ℝ) / 20 := by
        have := prop_fld_2202; push_cast at this; linarith
      calc (20 : ℝ) ≤ Θ := h_le_hyp_11928
        _ = Θ ^ (1 : ℝ) := (Real.rpow_one Θ).symm
        _ ≤ Θ ^ ((c : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 h1
    have h_eq_hyp_1326 : 10 * Real.log J ≤ (Θ ^ (-((c : ℝ) / 10))) ^ 2 * J := by
      calc 10 * Real.log J ≤ 20 * Real.sqrt J := by linarith
        _ ≤ ((Θ ^ (-((c : ℝ) / 10))) ^ 2 * Θ ^ ((c : ℝ) / 4)) * Real.sqrt J := by
          rw [hu]; exact mul_le_mul_of_nonneg_right h_le_hyp_11598 hs0
        _ ≤ ((Θ ^ (-((c : ℝ) / 10))) ^ 2 * Real.sqrt J) * Real.sqrt J := by gcongr
        _ = (Θ ^ (-((c : ℝ) / 10))) ^ 2 * J := by rw [mul_assoc, hs]
    rw [Real.sqrt_le_left hu0, div_le_iff₀ h_lt_hyp_1466]
    exact h_eq_hyp_1326
  have h_le_hyp_11608 : 0 ≤ convexMeasureDef_182 h Θ := by unfold convexMeasureDef_182; positivity
  have ht : (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) = convexMeasureDef_182 h Θ / mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ := by
    show (((convexMeasureDef_182 h Θ / mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ).toNNReal : ℝ≥0) : ℝ) = _
    exact Real.coe_toNNReal _ (div_nonneg h_le_hyp_11608 (Nat.cast_nonneg _))
  have hP : (0 : ℝ) < Θ ^ (4 * artinGaloisDef_1328 + 10) := by positivity
  have hsplit : Θ ^ (4 * artinGaloisDef_1328 + 20) = Θ ^ (4 * artinGaloisDef_1328 + 10) * Θ ^ 10 := by ring
  have h_step_hyp_16312 : h / Θ ^ (4 * artinGaloisDef_1328 + 10) ≤ (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) := by
    rw [ht, div_le_div_iff₀ hP core_arithmetic_exists_lem_758]
    unfold convexMeasureDef_182
    calc h * (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) ≤ h * (2 * Θ ^ (4 * artinGaloisDef_1328 + 20)) := by
          rw [← hxe]; exact mul_le_mul_of_nonneg_left hkle infPlaceFinPlaceDiscrDef
      _ = 2 * h * Θ ^ 10 * Θ ^ (4 * artinGaloisDef_1328 + 10) := by rw [hsplit]; ring
  have h_norm_le_hyp_118 : (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * artinGaloisDef_1328 + 10) := by
    rw [ht, div_le_div_iff₀ core_arithmetic_exists_lem_758 hP]
    unfold convexMeasureDef_182
    calc 2 * h * Θ ^ 10 * Θ ^ (4 * artinGaloisDef_1328 + 10) = 2 * h * Θ ^ (4 * artinGaloisDef_1328 + 20) := by rw [hsplit]; ring
      _ ≤ 2 * h * (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) := by
          rw [← hxe]; exact mul_le_mul_of_nonneg_left h_le_hyp_13732 (by positivity)
  exact
    { core_arithmetic_le_lem_686 := hΘ
      artin_galois_le_lem_1846 := val_fld_5458
      prop_fld_538 := fun n hn => (pow_le_pow_right₀ h_le_hyp_10286 hn).trans h_eq_hyp_7168
      val_fld_426 := h_log_le_hyp_1024
      T_pow := fun n hn => (pow_le_pow_right₀ val_fld_5822 hn).trans h_mem_hyp_1064
      val_fld_6058 := env.val_fld_6058
      prop_fld_1322 := env.prop_fld_1322
      prop_fld_2200 := ho₁
      prop_fld_726 := by
        rw [hcard]
        nlinarith [mul_nonneg (sub_nonneg.2 h_le_hyp_7142) (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      prop_fld_500 := by
        rw [hcard]
        have h1 := H.prop_fld_500
        push_cast at h1
        linarith
      finrank_le_lem_122 := h_le_hyp_15020
      exp_le_lem_612 := hS.trans hX
      artin_galois_le_lem_98 := Nat.cast_nonneg _
      witt_subspace_le_lem_564 := by exact_mod_cast List.length_le_sum_of_one_le L fun i hi => (hL i hi).1
      prop_fld_1962 := he0
      matrix_linear_eq_lem_4676 := fun s hs => ⟨hmono s hs, H.tot_deg_le_lem_36 s hs⟩
      prop_fld_2266 := h_le_hyp_8944
      artin_galois_le_lem_1336 := h_le_hyp_13732
      mvpoly_poly_le_lem_180 := hkle
      combinatorics_graph_le_lem_480 := matrix_eq_zero_lem_168
      combinatorics_graph_le_lem_1412 := by unfold convexMeasureDef_456; exact min_le_right _ _
      prop_fld_518 := by unfold logSqrtDef_4; exact Real.sqrt_nonneg _
      val_fld_2032 := hϖ
      t_eq := ht
      prop_fld_270 := h_step_hyp_16312
      matrix_linear_le_lem_810 := h_norm_le_hyp_118 }

end ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs900
