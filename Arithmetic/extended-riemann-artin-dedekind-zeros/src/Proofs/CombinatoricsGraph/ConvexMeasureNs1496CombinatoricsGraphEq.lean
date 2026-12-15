module

public import Proofs.ConvexMeasure.FilterConvexMeasure206
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1496

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

private theorem combinatorics_graph_eq_lem_4196 {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) :
    sumDef_528 ((0 : ℤ) : R) Z = Z := by
  have h : matrixDef_820 r (0 : R) = 1 := by
    ext i l
    simp only [matrixDef_820, Matrix.one_apply]
    by_cases artin_galois_eq_lem_4524 : i = l
    · subst artin_galois_eq_lem_4524; simp
    · simp only [artin_galois_eq_lem_4524, ite_false]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne artin_galois_eq_lem_4524) with h | h
      · rw [zero_pow (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
  simp only [Int.cast_zero, sumDef_528, h, Matrix.one_mulVec]

private theorem combinatorics_graph_eq_of_prime_zmod_lem_4 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ m : ℕ}
    (a : AbsAbsStruct m) (ha : ∀ α : MatrixLinearNs1586 κ m, ConvexMeasureNs1910 n (a α.2)) (E : MatrixLinearNs1586 κ m → towerBound → ZMod ((P : ℕ) ^ n))
    (hE : MatrixLinearNs1134 fun o α => E α o) :
    (w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n a (fun o i => E (k, i) o)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun α : MatrixLinearNs1586 κ m => w.cone_2 P n (a α.2) (E α) := by
  classical
  have h_eq_hyp_4118 := convex_measure_prop_of_zmod_lem_218 hE
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 (convex_measure_eq_of_zmod_lem_4 hE) (x := fun α => primeZmodDef_20 (w.sys P h7) n (a α.2) (E α))
    fun α => ⟨(AnalyticZeroFree.Cone.convex_measure_eq_lem_180 (w.sys P h7) (ha α)).coreArithmeticDef_824 _ (h_eq_hyp_4118 α),
      (AnalyticZeroFree.Cone.convex_measure_eq_lem_180 (w.sys P h7) (ha α)).eqv.polynomial_rings_exists_lem (h_eq_hyp_4118 α)⟩
  simp only [CombinatoricsGraphNs232.cone_2, h7, ↓reduceDIte]
  rw [← Core.convex_measure_eq_lem_4208]
  congr 1
  rw [CoreArithmeticNs488.core_arithmetic_eq_lem_576 hK (w := fun α : MatrixLinearNs1586 κ m => primeZmodDef_20 (w.sys P h7) n (a α.2) (E α)) hmem]
  rfl

private theorem log_le_lem_1506 {G e Λ T N : ℝ} (hT : 100 ≤ T) (h_step_hyp_47444 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1) (hN1 : 1 ≤ N)
    (h_step_hyp_44056 : N ≤ T) (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) *
      Real.log (2 * (N * (G + 2)) / e)) / e ^ 3 ≤ Λ := by
  set X := G / e with hX
  have hG : 100 ≤ G := hT.trans h_step_hyp_47444
  have hGX : G ≤ X := by rw [hX, le_div_iff₀ he]; nlinarith
  have h_le_hyp_9488 : 100 ≤ X := hG.trans hGX
  have hinv : 1 / e ≤ X := by rw [hX]; exact div_le_div_of_nonneg_right (by linarith) he.le
  have hNX : N ≤ X := h_step_hyp_44056.trans (h_step_hyp_47444.trans hGX)
  have val_fld_4070 : 0 ≤ N := by linarith
  set S := N * (G + 2) with hS
  have hS0 : 0 ≤ S := by positivity
  have h_dvd_hyp_166 : S ≤ 2 * X ^ 2 := by
    have : G + 2 ≤ 2 * X := by linarith
    calc S ≤ X * (2 * X) := mul_le_mul hNX this (by linarith) (by linarith)
      _ = 2 * X ^ 2 := by ring
  have h_step_hyp_6958 : 2 * S / e ≤ 4 * X ^ 3 := by
    rw [div_eq_mul_one_div]
    calc 2 * S * (1 / e) ≤ (4 * X ^ 2) * X :=
          mul_le_mul (by linarith) hinv (by positivity) (by positivity)
      _ = 4 * X ^ 3 := by ring
  have hL : Real.log (2 * S / e) ≤ 4 * X ^ 3 := by
    rcases (div_nonneg (by linarith : (0:ℝ) ≤ 2 * S) he.le).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; positivity
    · have := Real.log_le_sub_one_of_pos hpos; linarith
  have h_le_hyp_12420 : 0 ≤ 2000 * N * S := by positivity
  have h_eq_hyp_7448 : N * G + 2000 * N * S * Real.log (2 * S / e) ≤ 16001 * X ^ 6 := by
    have h1 : N * G ≤ X * X := mul_le_mul hNX hGX (by linarith) (by linarith)
    have h2 : 2000 * N * S * Real.log (2 * S / e) ≤ 2000 * N * S * (4 * X ^ 3) :=
      mul_le_mul_of_nonneg_left hL h_le_hyp_12420
    have h3 : 2000 * N * S * (4 * X ^ 3) ≤ 2000 * X * (2 * X ^ 2) * (4 * X ^ 3) := by
      have : N * S ≤ X * (2 * X ^ 2) := mul_le_mul hNX h_dvd_hyp_166 hS0 (by linarith)
      nlinarith [pow_pos (show (0:ℝ) < X by linarith) 3]
    have hX1 : 1 ≤ X := by linarith
    have : X * X ≤ X ^ 6 := by
      calc X * X = X ^ 2 := by ring
        _ ≤ X ^ 6 := pow_le_pow_right₀ hX1 (by norm_num)
    nlinarith
  have hA : 8 * S * N ^ 3 ≤ 16 * X ^ 5 := by
    have prop_fld_854 : N ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ val_fld_4070 hNX 3
    calc 8 * S * N ^ 3 ≤ 8 * (2 * X ^ 2) * X ^ 3 :=
          mul_le_mul (by linarith) prop_fld_854 (by positivity) (by positivity)
      _ = 16 * X ^ 5 := by ring
  have h_ne_zero_hyp_1368 : 0 ≤ 8 * S * N ^ 3 := by positivity
  have mvpoly_poly_tot_deg_le_lem_206 : 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) ≤ 16 * X ^ 5 * (16001 * X ^ 6) :=
    (mul_le_mul_of_nonneg_left h_eq_hyp_7448 h_ne_zero_hyp_1368).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  have h_eq_hyp_1590 : 0 < e ^ 3 := by positivity
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / e ^ 3
      ≤ 16 * X ^ 5 * (16001 * X ^ 6) / e ^ 3 := div_le_div_of_nonneg_right mvpoly_poly_tot_deg_le_lem_206 h_eq_hyp_1590.le
    _ = 16 * X ^ 5 * (16001 * X ^ 6) * (1 / e) ^ 3 := by field_simp
    _ ≤ 16 * X ^ 5 * (16001 * X ^ 6) * X ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv 3) (by positivity)
    _ = 256016 * X ^ 14 := by ring
    _ ≤ X ^ 6 * X ^ 14 := by
        have : (256016 : ℝ) ≤ X ^ 6 := by
          calc (256016 : ℝ) ≤ 100 ^ 6 := by norm_num
            _ ≤ X ^ 6 := pow_le_pow_left₀ (by norm_num) h_le_hyp_9488 6
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = X ^ 20 := by ring
    _ ≤ Λ := hΛ

theorem combinatorics_graph_le_lem_2592 : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] (a : AbsAbsStruct m) (J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (a α.2))
      (B : towerBound → MatrixLinearNs796 (κ := κ) Q), MatrixLinearNs1134 B →
      sc.ω.ConvexMeasureNs2124 (1 / 8) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (Z : towerBound → Fin κ → Fin (m + 1) → ZMod ((P : ℕ) ^ sc.n)),
        CombinatoricsGraphNs150 sc.τ (fun α o => Z o α.1 α.2) (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.primeDef_126 P ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α : MatrixLinearNs1586 κ m => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B))
          ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
            IsAbsZmodPropPred8 (w.sys P h7) sc.n a (fun ω => Z ω k) (some 0))) ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by
  classical
  refine ⟨6, ?_⟩
  intro w sc g h_le_hyp_8786 Θ hΘ prop_fld_1586 κ m hm hκ Q _ a J B hB
  have ha : ∀ α : MatrixLinearNs1586 κ m, ConvexMeasureNs1910 sc.n (a α.2) := fun α => (J α).convex_measure_eq_lem_2594
  have h_eq_hyp_1406 : ∀ α : MatrixLinearNs1586 κ m, MatrixLinearNs1134 fun o => B o α := (convex_measure_iff_lem_316.mp hB).1
  set x : MatrixLinearNs1586 κ m → w.A.M.F := fun α => (J α).Y (fun o => B o α) with h_step_hyp_6264
  set N : ℕ := Fintype.card (MatrixLinearNs1586 κ m) + 1 with h_step_hyp_57466
  have log_le_fld_16 : (N : ℝ) ≤ 2 * Θ ^ 2 := by
    have hc : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = κ * (m + 1) := by
      simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
    rw [h_step_hyp_57466]; push_cast; rw [hc]; nlinarith
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have hep := sc.polynomial_rings_lt_lem_40
  have h_exp_le_hyp_48 : sc.e ≤ (sc.T ^ 6)⁻¹ := h_le_hyp_8786.exp_eventually_lem_18.1.1
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_7048 : sc.T ^ 6 * sc.e ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h_exp_le_hyp_48 (by positivity : (0:ℝ) ≤ sc.T ^ 6)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  have h_le_hyp_13736 : 2 * Θ ^ 2 ≤ Θ ^ 6 := by
    have h4 : (2 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hΘ 4]
    nlinarith [sq_nonneg Θ]
  have h_step_hyp_44056 : (N : ℝ) ≤ sc.T := log_le_fld_16.trans (h_le_hyp_13736.trans prop_fld_1586)
  have hN1 : (1 : ℝ) ≤ N := by rw [h_step_hyp_57466]; push_cast; linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ Fintype.card (MatrixLinearNs1586 κ m))]
  have he1 : sc.e ≤ 1 := by
    have : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
    nlinarith
  have h_le_hyp_7346 : sc.T ^ 2 * sc.e ≤ 1 := by
    have : sc.T ^ 2 ≤ sc.T ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  obtain ⟨-, h_step_hyp_568⟩ := w.convex_measure_eq_of_log_card_lem_10 Finset.univ (N := N) (by rw [Finset.card_univ]; omega) (by omega)
    x (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e) (S := N * (sc.G + 2))
    (fun α _ => (J α).mean _ (h_eq_hyp_1406 α)) (fun α _ => (J α).approx _ (h_eq_hyp_1406 α)) (fun _ _ => le_rfl)
    (by linarith) (by linarith) hep he1 hep rfl (log_le_lem_1506 hT h_step_hyp_47444 hep he1 hN1 h_step_hyp_44056 sc.prop_fld_1558)
  simp only [one_smul] at h_step_hyp_568
  have h_step_hyp_38256 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 sc.ω (Finset.univ : Finset (MatrixLinearNs1586 κ m)) (fun _ => sc.e)
    (fun α P => ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), ConvexMeasureNs634 sc.τ E (core_arithmetic_iff_lem_206 fun o => B o α) →
      dist (w.A.primeDef_126 P (x α)) (w.cone_2 P sc.n (a α.2) E) ≤ sc.e)
    fun α _ => (J α).names _ (h_eq_hyp_1406 α)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h_step_hyp_38256
  have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = N - 1 := by rw [h_step_hyp_57466]; push_cast; ring
  have h_step_hyp_34028 : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * sc.e + sc.e ≤ 1 / 8 := by
    rw [hcard]
    have : (N : ℝ) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_step_hyp_44056 hep.le
    have h2 : sc.T * sc.e ≤ 1 / 100 := by
      have : sc.T * sc.e * 100 ≤ sc.T * sc.e * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
      nlinarith
    nlinarith
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := sc.ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := sc.ω) h_step_hyp_38256 h_step_hyp_568) h_step_hyp_34028 ?_
  rintro P _ ⟨hn, hm'⟩ h7 Z IsConvexMeasureExistsPred82
  set E : MatrixLinearNs1586 κ m → towerBound → ZMod ((P : ℕ) ^ sc.n) := fun α o => Z o α.1 α.2 with h_step_hyp_46612
  have h_eq_hyp_4118 : ∀ α, MatrixLinearNs1134 (E α) := convex_measure_prop_of_zmod_lem_218 IsConvexMeasureExistsPred82.1
  have h_exists_hyp_210 : (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
        IsAbsZmodPropPred8 (w.sys P h7) sc.n a (fun ω => Z ω k) (some 0)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) sc.n a (fun o i => E (k, i) o) := by
    congr 1
    funext k
    simp only [IsAbsZmodPropPred8, zmodZmodDef_46, combinatorics_graph_eq_lem_4196, h_step_hyp_46612]
  rw [h_exists_hyp_210, combinatorics_graph_eq_of_prime_zmod_lem_4 w P h7 sc.n a ha E IsConvexMeasureExistsPred82.1]
  show dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => x α)) _ ≤ _
  have hsum : dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => x α))
      (core_arithmetic_prop_lem_1546 Finset.univ fun α : MatrixLinearNs1586 κ m => w.cone_2 P sc.n (a α.2) (E α)) ≤ 21 * N * sc.e := by
    calc _ ≤ dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => x α)) (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.A.primeDef_126 P (x α)) +
          dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.A.primeDef_126 P (x α))
            (core_arithmetic_prop_lem_1546 Finset.univ fun α : MatrixLinearNs1586 κ m => w.cone_2 P sc.n (a α.2) (E α)) := dist_triangle _ _ _
      _ ≤ (20 * N * sc.e + sc.e) + ∑ α : MatrixLinearNs1586 κ m, dist (w.A.primeDef_126 P (x α)) (w.cone_2 P sc.n (a α.2) (E α)) :=
          add_le_add hm' (sum_le_lem_206 _ _ _)
      _ ≤ (20 * N * sc.e + sc.e) + ∑ _α : MatrixLinearNs1586 κ m, sc.e := by
          gcongr with α
          exact hn α (Finset.mem_univ _) (E α) ⟨h_eq_hyp_4118 α, IsConvexMeasureExistsPred82.2 α⟩
      _ = 21 * N * sc.e := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  have hfin : 21 * (N : ℝ) * sc.e ≤ sc.T * sc.e := by
    have h42 : 42 * Θ ^ 2 ≤ Θ ^ 6 := by
      have : (42 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hΘ 4]
      nlinarith [sq_nonneg Θ]
    calc 21 * (N : ℝ) * sc.e ≤ 21 * (2 * Θ ^ 2) * sc.e := by gcongr
      _ = 42 * Θ ^ 2 * sc.e := by ring
      _ ≤ Θ ^ 6 * sc.e := mul_le_mul_of_nonneg_right h42 hep.le
      _ ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right prop_fld_1586 hep.le
  refine hsum.trans (hfin.trans ?_)
  have h_step_hyp_53286 : sc.T * sc.e ≤ sc.T ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ val_fld_2864]
    nlinarith
  unfold ConvexMeasureNs1482.tendstoDef
  refine h_step_hyp_53286.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1496
