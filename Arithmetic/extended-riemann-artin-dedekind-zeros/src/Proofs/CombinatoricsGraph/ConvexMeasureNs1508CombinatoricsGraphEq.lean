module

public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe
public import Proofs.ConvexMeasure.ConvexMeasureNs620ConvexMeasure402
public import Proofs.CoreArithmetic.AnalyticZeroFreeSmul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1508

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}


private theorem combinatorics_graph_eq_lem_5594 {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : sumDef_528 (0 : R) Z = Z := by
  have h : matrixDef_820 r (0 : R) = 1 := by
    ext i l
    simp only [matrixDef_820, Matrix.one_apply]
    by_cases artin_galois_eq_lem_4524 : i = l
    · subst artin_galois_eq_lem_4524; simp
    · simp only [artin_galois_eq_lem_4524, ite_false]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne artin_galois_eq_lem_4524) with h | h
      · rw [zero_pow (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
  simp only [sumDef_528, h, Matrix.one_mulVec]

private theorem combinatorics_graph_eq_of_prime_zmod_lem_8 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, ConvexMeasureNs1910 n (a' α)) {E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) :
    (w.core P).convexMeasureDef_4 (primeZmodDef_48 P n (fun φ l => a' (φ, l)) E (some 0)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P n (a' α) (fun o => E o α) := by
  simp only [CombinatoricsGraphNs232.cone_2, h7, primeZmodDef_48, IsAbsZmodPropPred8, zmodZmodDef_46, Int.cast_zero, combinatorics_graph_eq_lem_5594, AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem, dite_true]
  rw [← Core.convex_measure_eq_lem_4208]
  congr 1
  have h_eq_hyp_4118 := convex_measure_prop_of_zmod_lem_218 (E := fun α o => E o α) hE
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 (convex_measure_eq_of_zmod_lem_4 (E := fun α o => E o α) hE)
    (x := fun α => primeZmodDef_20 (w.sys P h7) n (a' α) (fun o => E o α))
    fun α => ⟨(AnalyticZeroFree.Cone.convex_measure_eq_lem_180 (w.sys P h7) (ha α)).coreArithmeticDef_824 _ (h_eq_hyp_4118 α),
      (AnalyticZeroFree.Cone.convex_measure_eq_lem_180 (w.sys P h7) (ha α)).eqv.polynomial_rings_exists_lem (h_eq_hyp_4118 α)⟩
  rw [← Finset.univ_product_univ, AnalyticZeroFree.Cone.ConvexMeasureNs620.convex_measure_eq_lem_6858 hK _ _ hmem]

private theorem combinatorics_graph_le_lem_502 {G k T c' N' S L H : ℝ} (hG : 100 ≤ G) (h_step_hyp_642 : k ≤ G) (val_fld_2864 : 0 ≤ T)
    (h_step_hyp_47444 : T ≤ G) (hc' : c' ≤ k) (hN1 : 1 ≤ N') (hN' : N' ≤ 2 * k) (hS : S = N' * (G + 2))
    (hL : L ≤ 2 * S * T ^ 2) (h_le_hyp_4022 : 0 ≤ L) (hH : H = N' * G + 2000 * N' * S * L) :
    c' * (2 * S) ≤ G ^ 4 ∧ c' * H ≤ G ^ 30 ∧ 8 * S * N' ^ 3 * H * T ^ 3 ≤ G ^ 20 := by
  have h_ne_zero_hyp_1506 : 0 ≤ G := by linarith
  have val_fld_4070 : 0 ≤ N' := by linarith
  have h_dvd_hyp_186 : N' ≤ 2 * G := by linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have val_fld_1558 : S ≤ 4 * G ^ 2 := by
    rw [hS]
    calc N' * (G + 2) ≤ (2 * G) * (2 * G) := mul_le_mul h_dvd_hyp_186 (by linarith) (by linarith) (by linarith)
      _ = 4 * G ^ 2 := by ring
  have val_fld_6406 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ val_fld_2864 h_step_hyp_47444 2
  have val_fld_4714 : L ≤ 8 * G ^ 4 := by
    calc L ≤ 2 * S * T ^ 2 := hL
      _ ≤ 2 * (4 * G ^ 2) * G ^ 2 := by gcongr
      _ = 8 * G ^ 4 := by ring
  have val_fld_4718 : G ≤ G ^ 2 := by nlinarith
  have h_eq_hyp_2620 : ∀ m : ℕ, 1 ≤ G ^ m := fun m => one_le_pow₀ (by linarith)
  have h_ne_zero_hyp_280 : 0 ≤ H := by rw [hH]; positivity
  have h_le_hyp_10164 : H ≤ 128002 * G ^ 7 := by
    rw [hH]
    have h1 : N' * G ≤ 2 * G * G := mul_le_mul_of_nonneg_right h_dvd_hyp_186 h_ne_zero_hyp_1506
    have h2 : 2000 * N' * S * L ≤ 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 4) := by gcongr
    have h3 : G * G ≤ G ^ 7 := by
      have : G ^ 7 = G * G * G ^ 5 := by ring
      rw [this]; exact le_mul_of_one_le_right (by positivity) (h_eq_hyp_2620 5)
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · calc c' * (2 * S) ≤ G * (2 * (4 * G ^ 2)) := mul_le_mul (hc'.trans h_step_hyp_642) (by linarith) (by positivity) h_ne_zero_hyp_1506
      _ = 8 * G ^ 3 := by ring
      _ ≤ G * G ^ 3 := by gcongr; linarith
      _ = G ^ 4 := by ring
  · calc c' * H ≤ G * (128002 * G ^ 7) := mul_le_mul (hc'.trans h_step_hyp_642) h_le_hyp_10164 h_ne_zero_hyp_280 h_ne_zero_hyp_1506
      _ = 128002 * G ^ 8 := by ring
      _ ≤ G ^ 22 * G ^ 8 := by
          gcongr
          calc (128002 : ℝ) ≤ 100 ^ 22 := by norm_num
            _ ≤ G ^ 22 := pow_le_pow_left₀ (by norm_num) hG 22
      _ = G ^ 30 := by ring
  · have prop_fld_854 : N' ^ 3 ≤ (2 * G) ^ 3 := pow_le_pow_left₀ val_fld_4070 h_dvd_hyp_186 3
    have val_fld_5644 : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ val_fld_2864 h_step_hyp_47444 3
    calc 8 * S * N' ^ 3 * H * T ^ 3 ≤ 8 * (4 * G ^ 2) * (2 * G) ^ 3 * (128002 * G ^ 7) * G ^ 3 := by gcongr
      _ = 32768512 * G ^ 15 := by ring
      _ ≤ G ^ 5 * G ^ 15 := by
          gcongr
          calc (32768512 : ℝ) ≤ 100 ^ 5 := by norm_num
            _ ≤ G ^ 5 := pow_le_pow_left₀ (by norm_num) hG 5
      _ = G ^ 20 := by ring

theorem combinatorics_graph_prop_of_log_card_lem {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (q₀ : ℕ) [NeZero q₀] (c' : ℝ≥0)
    (hc' : (c' : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst' : ∀ α, ConvexMeasureNs1910 sc.n (a' α)) (ha' : ∀ α m μ, a' α m μ ≤ 1) (J' : ∀ α, w.ConvexMeasureNs1206 sc q₀ (a' α))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq₀ : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀) (hlq : ∀ _ : Φ × Fin (r + 1), Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Full.IsLinearRecurrenceExistsPred2 sc (sc.τ / sc.T) (ConvexMeasureNs1988.smul c' (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988))
      (fun P E => c' • primeZmodDef_48 P sc.n (fun φ l => a' (φ, l)) E (some 0)) (ConvexMeasureNs1482.tendstoDef sc 6) ∧
    PolynomialRingsNs52.WittSubspaceNs42 (ConvexMeasureNs1988.smul c' (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := by
  obtain ⟨h_le_hyp_264, -, h_ideal_eq_hyp_18⟩ := mvpoly_poly_supp_mem_lem_114
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  have core_arithmetic_exists_lem_758 : 0 ≤ k := Real.rpow_nonneg val_fld_2864.le _
  have h_mem_hyp_2734 : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have h_le_hyp_13692 : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have h_step_hyp_51584 : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) h_le_hyp_264 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear h_le_hyp_264
  have schemes_curves_mem_lem_272 : 1 ≤ k := le_trans (by norm_num) h_step_hyp_51584
  have h_mem_hyp_2636 : k ≤ sc.T := by rw [h_mem_hyp_2734]; exact le_self_pow₀ schemes_curves_mem_lem_272 (by norm_num)
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have h_step_hyp_642 : k ≤ sc.G := h_mem_hyp_2636.trans h_step_hyp_47444
  have h_le_hyp_64 : (100 : ℝ) ≤ sc.G := sc.artin_galois_le_lem_1846.trans h_step_hyp_47444
  have h_ne_zero_hyp_1506 : 0 < sc.G := by linarith
  have val_fld_2938 : 1 ≤ sc.G := by linarith
  have h_le_hyp_11310 : 50 * k ^ 11 ≤ sc.T := by
    rw [h_mem_hyp_2734]
    have h1 : (50 : ℝ) ≤ k ^ 989 := (by linarith : (50 : ℝ) ≤ k).trans (le_self_pow₀ schemes_curves_mem_lem_272 (by norm_num))
    calc 50 * k ^ 11 ≤ k ^ 989 * k ^ 11 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k ^ 1000 := by ring
  set u : ℝ := 1 / sc.T with hu
  have hu0 : 0 < u := by positivity
  have h_step_hyp_98 : sc.T * u = 1 := by rw [hu]; field_simp
  have he0 := sc.polynomial_rings_lt_lem_40
  have h_submodule_mem_hyp_8 : sc.e ≤ u ^ 2 := by
    rw [Real.rpow_neg val_fld_2864.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h_ideal_eq_hyp_18
    rw [hu, div_pow, one_pow, one_div]
    exact h_ideal_eq_hyp_18.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num)))
  have hku : 50 * k ^ 11 * u ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_11310 hu0.le
    linarith
  have h_le_hyp_2144 : k ≤ k ^ 11 := le_self_pow₀ schemes_curves_mem_lem_272 (by norm_num)
  have h_le_hyp_6 : 50 * k * u ≤ 1 := by nlinarith
  have core_arithmetic_eq_lem_1694 : k ^ 2 ≤ k ^ 11 := pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num)
  have h_le_hyp_12740 : 50 * k ^ 2 * u ≤ 1 := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have h_sum_hyp_8 : (k ^ 10)⁻¹ ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [← h_le_hyp_13692, ← Real.rpow_neg val_fld_2864.le]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_2682 : 2 * k * u ≤ (k ^ 10)⁻¹ := by
    have h_le_hyp_6414 : 0 < k ^ 10 := by positivity
    rw [le_inv_comm₀ (by positivity) h_le_hyp_6414]
    · rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      nlinarith
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with h_step_hyp_57466
  have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hN2 : ((N + 1 : ℕ) : ℝ) ≤ 2 * k := by push_cast; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ((N + 1 : ℕ) : ℝ) * (sc.G + 2) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((N + 1 : ℕ) : ℝ) * sc.G +
      2000 * ((N + 1 : ℕ) : ℝ) * S * Real.log (2 * S / u ^ 2) := ⟨_, rfl⟩
  have h_le_hyp_4022 : 0 ≤ Real.log (2 * S / u ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have : u ^ 2 ≤ 1 := pow_le_one₀ hu0.le hu1
    have : 1 ≤ S := by rw [hS]; nlinarith
    linarith
  have hL : Real.log (2 * S / u ^ 2) ≤ 2 * S * sc.T ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * S / u ^ 2)
    have h2 : 2 * S / u ^ 2 = 2 * S * sc.T ^ 2 := by rw [hu]; field_simp
    linarith
  obtain ⟨h_le_hyp_11796, h_abs_hyp_8, h_eq_hyp_2136⟩ := combinatorics_graph_le_lem_502 h_le_hyp_64 h_step_hyp_642 val_fld_2864.le h_step_hyp_47444 hc' hN1 hN2 hS hL h_le_hyp_4022 hH
  have hΛ : 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * (((N + 1 : ℕ) : ℝ) * sc.G +
      2000 * ((N + 1 : ℕ) : ℝ) * S * Real.log (2 * S / u ^ 2)) / u ^ 3 ≤ sc.ω.Λ := by
    rw [← hH]
    refine le_trans ?_ sc.prop_fld_1558
    have h3 : 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * H / u ^ 3 = 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * H * sc.T ^ 3 := by
      rw [hu]; field_simp
    rw [h3]
    refine h_eq_hyp_2136.trans (pow_le_pow_left₀ h_ne_zero_hyp_1506.le ?_ 20)
    rw [le_div_iff₀ he0]
    have : sc.e ≤ 1 := h_submodule_mem_hyp_8.trans (pow_le_one₀ hu0.le hu1)
    exact (mul_le_mul_of_nonneg_left this h_ne_zero_hyp_1506.le).trans (le_of_eq (mul_one _))
  have key : ∀ X : towerBound → Φ × Fin (r + 1) → ZMod q₀, MatrixLinearNs1134 X →
      w.ConvexMeasureNs14 (core_arithmetic_prop_lem_1546 Finset.univ fun α => (J' α).Y fun o => X o α) (2 * S) H (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2) ∧
      sc.ω.ConvexMeasureNs2124 u fun P => dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => (J' α).Y fun o => X o α))
        (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.A.primeDef_126 P ((J' α).Y fun o => X o α)) ≤ 20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u := by
    intro X hX
    have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 fun o => X o α := fun α => convex_measure_prop_of_zmod_lem_218 (E := fun α o => X o α) hX α
    have hx : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), w.ConvexMeasureNs14 ((J' α).Y fun o => X o α) sc.G sc.G (u ^ 2) :=
      fun α _ => CombinatoricsGraphNs232.ConvexMeasureNs14.mono (w := w) ((J' α).approx _ (h_step_hyp_7040 α)) le_rfl le_rfl h_submodule_mem_hyp_8
    obtain ⟨h_eq_hyp_6110, h_step_hyp_568⟩ := w.convex_measure_eq_of_log_card_lem_10 Finset.univ (N := N + 1) (by rw [Finset.card_univ]; omega) (by omega)
      (fun α => (J' α).Y fun o => X o α) (fun _ => 1) sc.ω (fun α _ => (J' α).mean _ (h_step_hyp_7040 α)) hx
      (fun _ _ => le_rfl) val_fld_2938 h_ne_zero_hyp_1506.le (by positivity) (pow_le_one₀ hu0.le hu1) hu0 hS hΛ
    simp only [one_smul] at h_eq_hyp_6110 h_step_hyp_568
    rw [← hH] at h_eq_hyp_6110
    exact ⟨h_eq_hyp_6110, h_step_hyp_568⟩
  refine ⟨?_, ?_⟩
  · intro X hX
    have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 fun o => X o α := fun α => convex_measure_prop_of_zmod_lem_218 (E := fun α o => X o α) hX α
    obtain ⟨-, h_step_hyp_568⟩ := key X hX
    have h_step_hyp_38256 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 sc.ω (Finset.univ : Finset (Φ × Fin (r + 1))) (fun _ => sc.e)
      (fun α P => ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), ConvexMeasureNs634 sc.τ E (core_arithmetic_iff_lem_206 fun o => X o α) →
        dist (w.A.primeDef_126 P ((J' α).Y fun o => X o α)) (w.cone_2 P sc.n (a' α) E) ≤ sc.e)
      fun α _ => (J' α).names _ (h_step_hyp_7040 α)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h_step_hyp_38256
    have h_le_hyp_9864 : (N : ℝ) ≤ k := hnm
    have h_step_hyp_34028 : (N : ℝ) * sc.e + u ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
      refine le_trans ?_ (h_le_hyp_2682.trans h_sum_hyp_8)
      have h1 : (N : ℝ) * sc.e ≤ k * u ^ 2 := mul_le_mul h_le_hyp_9864 h_submodule_mem_hyp_8 he0.le core_arithmetic_exists_lem_758
      have h2 : u ^ 2 ≤ u := pow_le_of_le_one hu0.le hu1 (by norm_num)
      have h3 : k * u ^ 2 ≤ k * u := mul_le_mul_of_nonneg_left h2 core_arithmetic_exists_lem_758
      have h4 : u ≤ k * u := le_mul_of_one_le_left hu0.le schemes_curves_mem_lem_272
      linarith
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω h_step_hyp_38256 h_step_hyp_568) h_step_hyp_34028 ?_
    rintro P hP ⟨hn, hm⟩ E hE h_step_hyp_42726
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
    have h_eq_hyp_4118 := convex_measure_prop_of_zmod_lem_218 (E := fun α o => E o α) hE
    change dist (w.A.primeDef_126 P (c' • core_arithmetic_prop_lem_1546 Finset.univ fun α => (J' α).Y fun o => X o α))
      ((w.core P).convexMeasureDef_4 (c' • primeZmodDef_48 P sc.n (fun φ l => a' (φ, l)) E (some 0))) ≤ ConvexMeasureNs1482.tendstoDef sc 6
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, Core.convex_measure_eq_zero_lem_566, combinatorics_graph_eq_of_prime_zmod_lem_8 P h7 sc.n hst' hE, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    have hd : dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => (J' α).Y fun o => X o α))
        (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (a' α) (fun o => E o α)) ≤
        (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u) + N * sc.e := by
      refine (dist_triangle _ (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.A.primeDef_126 P ((J' α).Y fun o => X o α)) _).trans
        (add_le_add hm ((sum_le_lem_206 _ _ _).trans ?_))
      calc ∑ α ∈ Finset.univ, dist (w.A.primeDef_126 P ((J' α).Y fun o => X o α)) (w.cone_2 P sc.n (a' α) (fun o => E o α))
          ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.e := by
            gcongr with α hα
            exact hn α (Finset.mem_univ α) _ ⟨h_eq_hyp_4118 α, (h_step_hyp_42726 α).trans (div_le_self sc.core_arithmetic_lt_lem_244.le val_fld_5822)⟩
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hX2 : (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u) + N * sc.e ≤ 2 * u := by
      have h1 : 20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 ≤ 20 * (2 * k) * u ^ 2 := by gcongr
      have h2 : (N : ℝ) * sc.e ≤ k * u ^ 2 := mul_le_mul h_le_hyp_9864 h_submodule_mem_hyp_8 he0.le core_arithmetic_exists_lem_758
      have h5 : 50 * (k * u ^ 2) ≤ u := by
        calc 50 * (k * u ^ 2) = (50 * k * u) * u := by ring
          _ ≤ 1 * u := mul_le_mul_of_nonneg_right h_le_hyp_6 hu0.le
          _ = u := one_mul u
      have core_arithmetic_eq_lem_23628 : 20 * (2 * k) * u ^ 2 = 40 * (k * u ^ 2) := by ring
      linarith
    calc (c' : ℝ) * dist _ _ ≤ k * (2 * u) :=
          mul_le_mul hc' (hd.trans hX2) dist_nonneg core_arithmetic_exists_lem_758
      _ = 2 * k * u := by ring
      _ ≤ ConvexMeasureNs1482.tendstoDef sc 6 := h_le_hyp_2682.trans h_sum_hyp_8
  · intro X hX
    obtain ⟨h_eq_hyp_6110, -⟩ := key X hX
    have h := CombinatoricsGraphNs232.ConvexMeasureNs14.smul w h_eq_hyp_6110 c'
    change w.ConvexMeasureNs14 (c' • core_arithmetic_prop_lem_1546 Finset.univ fun α => (J' α).Y fun o => X o α) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T)
    refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono (w := w) h h_le_hyp_11796 h_abs_hyp_8 ?_
    rw [← hu]
    calc (c' : ℝ) * (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2) ≤ k * (20 * (2 * k) * u ^ 2) := by gcongr
      _ = 40 * k ^ 2 * u * u := by ring
      _ ≤ 1 * u := by
          apply mul_le_mul_of_nonneg_right _ hu0.le
          linarith
      _ = u := one_mul u

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1508
