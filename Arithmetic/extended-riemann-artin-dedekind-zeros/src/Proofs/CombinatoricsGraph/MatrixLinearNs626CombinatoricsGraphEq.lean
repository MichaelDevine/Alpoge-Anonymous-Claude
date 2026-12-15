module

public import Proofs.CombinatoricsGraph.MatrixLinearNs626MatrixLinearNs972
public import Proofs.CoreArithmetic.MatrixLinearNs626ConvexMeasure860
public import Proofs.MatrixLinear.MatrixLinearNs626MatrixLePred28
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace ArtinDedekindLSeries.Filter.MatrixLinearNs626

private lemma combinatorics_graph_eq_lem_2564 {S : Type*} [CommRing S] {r : ℕ} (Z : Fin (r + 1) → S) (i : Fin (r + 1)) :
    wittSubspaceDef_30 2 Z i = Z i.rev := by
  have h2 : polynomial_rings_dvd_of_mvpoly_poly_lem 2 = none := rfl
  simp [wittSubspaceDef_30, matrixAbsDef_2, h2, Matrix.mulVec, dotProduct]

private def IsMatrixDetNeZeroPred8 {r : ℕ} (z : Fin (r + 1) → ℤ) : Fin (r + 1) → ℤ := fun i => z i.rev

private lemma core_arithmetic_lt_lem_64 {r : ℕ} (z : Fin (r + 1) → ℤ) : IsMatrixDetNeZeroPred8 (IsMatrixDetNeZeroPred8 z) = z := by
  funext i; simp [IsMatrixDetNeZeroPred8]

private lemma exp_eq_lem_56 {r : ℕ} (s : ℝ) (y : Fin (r + 1) → ℤ) :
    convexMeasureDef_860 (matrix_linear_exists_lem r 2 le_rfl) s (IsMatrixDetNeZeroPred8 y) = Real.exp (-CoreArithmeticNs2378 r (fun l => (y l : ℝ)) / (2 * s ^ 2)) := by
  have hsum : ∑ k, (matrix_linear_exists_lem r 2 le_rfl *ᵥ fun l => ((IsMatrixDetNeZeroPred8 y l : ℤ) : ℝ)) k ^ 2 =
      CoreArithmeticNs2378 r (fun l => (y l : ℝ)) := by
    rw [← sum_eq_lem_290 r 2]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := matrix_linear_eq_lem_5244 r 2 (le_refl (r + 1)) (fun l => (y l : ℝ)) k
    simp only [Fin.castLE_refl] at h
    rw [← h]
    congr 2
    funext l
    rw [combinatorics_graph_eq_lem_2564]
    rfl
  unfold convexMeasureDef_860
  rw [hsum]

private lemma abs_lt_lem_126 {r : ℕ} (l : Fin (r + 1)) : 0 < sd r 2 l :=
  lt_of_lt_of_le (by positivity) (matrix_linear_le_lem_732 r 2 l)

private lemma abs_eq_lem_1250 {r : ℕ} (s : ℝ) (l : Fin (r + 1)) :
    s / |matrix_linear_exists_lem r 2 le_rfl l l| = s * sd r 2 l := by
  have h := matrix_linear_eq_lem_11902 r 2 (le_refl (r + 1)) l
  simp only [Fin.castLE_refl] at h
  rw [h, abs_of_pos (by have := abs_lt_lem_126 l; positivity)]
  field_simp

private lemma combinatorics_graph_ne_zero_lem_442 {r : ℕ} (l : Fin (r + 1)) : matrix_linear_exists_lem r 2 le_rfl l l ≠ 0 := by
  have h := matrix_linear_eq_lem_11902 r 2 (le_refl (r + 1)) l
  simp only [Fin.castLE_refl] at h
  rw [h]
  have := abs_lt_lem_126 l
  positivity

private lemma exp_sqrt_sum_le_lem {r : ℕ} {s : ℝ} (hs : 0 < s) (t : Finset (Fin (r + 1) → ℤ)) :
    ∑ y ∈ t, Real.exp (-CoreArithmeticNs2378 r (fun l => (y l : ℝ)) / (2 * s ^ 2)) ≤
      ∏ l, (s * sd r 2 l * Real.sqrt (2 * Real.pi) + 1) := by
  have hinj : Set.InjOn (IsMatrixDetNeZeroPred8 (r := r)) (t : Set _) := fun a _ b _ h => by
    rw [← core_arithmetic_lt_lem_64 a, h, core_arithmetic_lt_lem_64]
  have h := sqrt_abs_le_of_matrix_lem_4 (matrix_linear_exists_lem r 2 le_rfl) (fun k l artin_galois_exists_lem_838 => matrix_linear_eq_zero_lem_188 r 2 le_rfl artin_galois_exists_lem_838) combinatorics_graph_ne_zero_lem_442 hs
    (t.image IsMatrixDetNeZeroPred8)
  rw [Finset.sum_image hinj] at h
  simp only [exp_eq_lem_56, abs_eq_lem_1250] at h
  exact h

private lemma exp_sqrt_sum_le_lem_2 {r : ℕ} {s : ℝ} (hs : 0 < s)
    (h1 : ∀ l : Fin (r + 1), 1 ≤ s * sd r 2 l * Real.sqrt (2 * Real.pi)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset (Fin (r + 1) → ℤ), ∏ l, (s * sd r 2 l * Real.sqrt (2 * Real.pi) - 1) ≤
      ∑ y ∈ t, Real.exp (-CoreArithmeticNs2378 r (fun l => (y l : ℝ)) / (2 * s ^ 2)) + δ := by
  obtain ⟨t, ht⟩ := sqrt_abs_le_of_matrix_lem_2 (matrix_linear_exists_lem r 2 le_rfl) (fun k l artin_galois_exists_lem_838 => matrix_linear_eq_zero_lem_188 r 2 le_rfl artin_galois_exists_lem_838)
    combinatorics_graph_ne_zero_lem_442 hs (fun l => by rw [abs_eq_lem_1250]; exact h1 l) hδ
  refine ⟨t.image IsMatrixDetNeZeroPred8, ?_⟩
  have hinj : Set.InjOn (IsMatrixDetNeZeroPred8 (r := r)) (t : Set _) := fun a _ b _ h => by
    rw [← core_arithmetic_lt_lem_64 a, h, core_arithmetic_lt_lem_64]
  rw [Finset.sum_image hinj]
  simp only [abs_eq_lem_1250] at ht
  convert ht using 3 with z _
  rw [← exp_eq_lem_56, core_arithmetic_lt_lem_64]

private lemma exp_prod_eq_lem {r κ : ℕ} (s : ℝ) (Y : Fin κ → Fin (r + 1) → ℤ) :
    Real.exp (-MatrixLinearNs972 r κ (fun k l => (Y k l : ℝ)) / (2 * s ^ 2)) =
      ∏ k, Real.exp (-CoreArithmeticNs2378 r (fun l => (Y k l : ℝ)) / (2 * s ^ 2)) := by
  rw [← Real.exp_sum]
  congr 1
  simp only [MatrixLinearNs972, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib, neg_mul]

private lemma sum_mem_lem_950 {r κ : ℕ} (s : ℝ) (t : Finset (Fin (r + 1) → ℤ)) :
    ∑ Y ∈ Fintype.piFinset (fun _ : Fin κ => t), Real.exp (-MatrixLinearNs972 r κ (fun k l => (Y k l : ℝ)) / (2 * s ^ 2)) =
      (∑ y ∈ t, Real.exp (-CoreArithmeticNs2378 r (fun l => (y l : ℝ)) / (2 * s ^ 2))) ^ κ := by
  classical
  simp only [exp_prod_eq_lem]
  rw [← Finset.prod_univ_sum (fun _ : Fin κ => t)
    (fun _ y => Real.exp (-CoreArithmeticNs2378 r (fun l => (y l : ℝ)) / (2 * s ^ 2)))]
  simp

private lemma log_le_lem_114 {σ : ℝ} (hσ : 2 ≤ σ) : Real.log σ - 2 / σ ≤ Real.log (σ - 1) := by
  have h_le_hyp_11494 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hσ1 h_le_hyp_11494)
  rw [Real.log_div hσ1.ne' h_le_hyp_11494.ne', inv_div] at h
  have h2 : -(2 / σ) ≤ 1 - σ / (σ - 1) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have e1 : 1 - σ * (σ - 1)⁻¹ = -(σ - 1)⁻¹ := by field_simp; ring
    rw [e1, neg_le_neg_iff, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hσ1 h_le_hyp_11494]
    linarith
  linarith

theorem log_sqrt_card_le_lem_2 {r κ : ℕ} (hκ : 1 ≤ κ) {R : ℝ} (hR : 0 < R)
    (hσ : ∀ l : Fin (r + 1),
      14 * (((r + 1) * κ : ℕ) : ℝ) ≤ R * sd r 2 l * Real.sqrt (2 * Real.pi)) :
    ∃ E : Finset (Fin κ → Fin (r + 1) → ℤ), E.Nonempty ∧
      (∀ y ∈ E, MatrixLinearNs972 r κ (fun k l => (y k l : ℝ)) < 8 * (((r + 1) * κ : ℕ) : ℝ) * R ^ 2) ∧
      (∑ y ∈ E, MatrixLinearNs972 r κ (fun k l => (y k l : ℝ)) / (2 * R ^ 2)) / E.card ≤
        Real.log E.card - κ * ∑ l, Real.log (R * sd r 2 l * Real.sqrt (2 * Real.pi)) +
          Real.log (4 * (((r + 1) * κ : ℕ) : ℝ)) + 2 := by
  classical
  set n : ℕ := (r + 1) * κ with hn
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero r) (by omega))
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnR : (n : ℝ) = ((r : ℝ) + 1) * κ := by rw [hn]; push_cast; ring
  set σ : Fin (r + 1) → ℝ := fun l => R * sd r 2 l * Real.sqrt (2 * Real.pi) with h_step_hyp_62168
  have h_step_hyp_12912 : ∀ l, 14 * (n : ℝ) ≤ σ l := hσ
  have h_le_hyp_2320 : ∀ l, 14 ≤ σ l := fun l => by linarith [h_step_hyp_12912 l]
  set P : ℝ := ∏ l, (σ l - 1) with hP
  have h_lt_hyp_200 : 0 < P := Finset.prod_pos fun l _ => by linarith [h_le_hyp_2320 l]
  have h_lt_hyp_1132 : (0 : ℝ) < κ := by exact_mod_cast hκ
  have h_le_hyp_2576 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  obtain ⟨t, ht⟩ := exp_sqrt_sum_le_lem_2 (r := r) hR (fun l => by linarith [h_le_hyp_2320 l])
    (δ := P / (4 * κ)) (by positivity)
  set A := ∑ y ∈ t, Real.exp (-CoreArithmeticNs2378 r (fun l => (y l : ℝ)) / (2 * R ^ 2)) with hA
  set B := ∑ y ∈ t, Real.exp (-CoreArithmeticNs2378 r (fun l => (y l : ℝ)) / (2 * (Real.sqrt 2 * R) ^ 2)) with hB
  set T := Fintype.piFinset (fun _ : Fin κ => t) with hT
  set q : (Fin κ → Fin (r + 1) → ℤ) → ℝ := fun Y => MatrixLinearNs972 r κ (fun k l => (Y k l : ℝ)) / (2 * R ^ 2)
    with hq
  have polynomial_rings_eq_lem_1442 : ∀ Y, 0 ≤ q Y := fun Y => by
    have := combinatorics_graph_exists_lem_362 r κ (fun k l => (Y k l : ℝ)); positivity
  have h_sum_hyp_348 : ∑ Y ∈ T, Real.exp (-q Y) = A ^ κ := by
    rw [← sum_mem_lem_950]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [hq, neg_div]
  have h_sum_hyp_226 : ∑ Y ∈ T, Real.exp (-q Y / 2) = B ^ κ := by
    rw [← sum_mem_lem_950]
    refine Finset.sum_congr rfl fun Y _ => ?_
    congr 1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [hq]; ring
  have h_le_hyp_3128 : 3 / 4 * P ^ κ ≤ A ^ κ := by
    have h_mem_hyp_292 : P * (1 + -(1 / (4 * κ))) ≤ A := by
      have : P * (1 + -(1 / (4 * κ))) = P - P / (4 * κ) := by field_simp; ring
      rw [this]; linarith
    have hb := one_add_mul_le_pow (a := -(1 / (4 * (κ : ℝ))))
      (by have : 1 / (4 * (κ : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith) κ
    have hk : (1 : ℝ) + κ * -(1 / (4 * κ)) = 3 / 4 := by field_simp; ring
    rw [hk] at hb
    have h0 : 0 ≤ P * (1 + -(1 / (4 * κ))) := by
      have : 1 / (4 * (κ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
    calc 3 / 4 * P ^ κ ≤ (1 + -(1 / (4 * κ))) ^ κ * P ^ κ :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (P * (1 + -(1 / (4 * κ)))) ^ κ := by rw [mul_pow]; ring
      _ ≤ A ^ κ := pow_le_pow_left₀ h0 h_mem_hyp_292 κ
  have h_le_hyp_4280 : B ^ κ ≤ (9 / 5 : ℝ) ^ n * P ^ κ := by
    have h_eq_hyp_8844 := exp_sqrt_sum_le_lem (r := r) (by positivity : 0 < Real.sqrt 2 * R) t
    have hfac : ∀ l, Real.sqrt 2 * R * sd r 2 l * Real.sqrt (2 * Real.pi) + 1 ≤
        9 / 5 * (σ l - 1) := fun l => by
      have det_eq_lem_132 : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h_step_hyp_41104 : 0 ≤ σ l := by linarith [h_le_hyp_2320 l]
      have : Real.sqrt 2 * R * sd r 2 l * Real.sqrt (2 * Real.pi) = Real.sqrt 2 * σ l := by
        simp only [h_step_hyp_62168]; ring
      rw [this]; nlinarith [h_le_hyp_2320 l]
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ l, (Real.sqrt 2 * R * sd r 2 l * Real.sqrt (2 * Real.pi) + 1) ≤
        (9 / 5 : ℝ) ^ (r + 1) * P := by
      calc ∏ l, (Real.sqrt 2 * R * sd r 2 l * Real.sqrt (2 * Real.pi) + 1)
          ≤ ∏ l : Fin (r + 1), (9 / 5 * (σ l - 1)) :=
            Finset.prod_le_prod₀ (fun l _ => by
              have := abs_lt_lem_126 l; positivity) (fun l _ => hfac l)
        _ = (9 / 5 : ℝ) ^ (r + 1) * P := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    calc B ^ κ ≤ ((9 / 5 : ℝ) ^ (r + 1) * P) ^ κ := pow_le_pow_left₀ hB0 (h_eq_hyp_8844.trans mvpoly_poly_tot_deg_le_lem_206) κ
      _ = (9 / 5 : ℝ) ^ n * P ^ κ := by rw [mul_pow, ← pow_mul]
  have matrix_linear_eq_lem_6442 : (9 / 5 : ℝ) * Real.exp (-2) ≤ 1 / 4 := by
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 2), h2]
    nlinarith
  have htail : ∑ Y ∈ T.filter (fun Y => ¬ q Y < 4 * (n : ℝ)), Real.exp (-q Y) ≤ 1 / 4 * P ^ κ := by
    calc ∑ Y ∈ T.filter (fun Y => ¬ q Y < 4 * (n : ℝ)), Real.exp (-q Y)
        ≤ ∑ Y ∈ T.filter (fun Y => ¬ q Y < 4 * (n : ℝ)), Real.exp (-2 * n) * Real.exp (-q Y / 2) := by
          refine Finset.sum_le_sum fun Y hY => ?_
          have hY' := (Finset.mem_filter.mp hY).2
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ ∑ Y ∈ T, Real.exp (-2 * n) * Real.exp (-q Y / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = Real.exp (-2 * n) * B ^ κ := by rw [← Finset.mul_sum, h_sum_hyp_226]
      _ ≤ Real.exp (-2 * n) * ((9 / 5 : ℝ) ^ n * P ^ κ) :=
          mul_le_mul_of_nonneg_left h_le_hyp_4280 (Real.exp_pos _).le
      _ = ((9 / 5 : ℝ) * Real.exp (-2)) ^ n * P ^ κ := by
          rw [mul_pow, show (-2 * (n : ℝ)) = n * (-2) by ring, Real.exp_nat_mul]; ring
      _ ≤ (1 / 4) ^ n * P ^ κ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) matrix_linear_eq_lem_6442 n) (by positivity)
      _ ≤ 1 / 4 * P ^ κ :=
          mul_le_mul_of_nonneg_right (pow_le_of_le_one (by norm_num) (by norm_num)
            (by omega)) (by positivity)
  set U := T.filter (fun Y => q Y < 4 * (n : ℝ)) with hU
  have hW : P ^ κ / 2 ≤ ∑ Y ∈ U, Real.exp (-q Y) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not T (fun Y => q Y < 4 * (n : ℝ))
      (fun Y => Real.exp (-q Y))
    rw [h_sum_hyp_348] at hsplit
    linarith
  have h_eq_hyp_5340 : 0 < ∑ Y ∈ U, Real.exp (-q Y) := lt_of_lt_of_le (by positivity) hW
  have hM : (((4 * n : ℕ)) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
  obtain ⟨E, h_le_hyp_642, h_nat_deg_ne_zero_hyp_8, h_eq_hyp_8354⟩ := log_exp_exists_of_sum_lem U q (4 * n) (by omega) (fun Y _ => polynomial_rings_eq_lem_1442 Y)
    (fun Y hY => by rw [hM]; exact (Finset.mem_filter.mp hY).2) h_eq_hyp_5340
  refine ⟨E, h_nat_deg_ne_zero_hyp_8, fun Y hY => ?_, ?_⟩
  · have h := (Finset.mem_filter.mp (h_le_hyp_642 hY)).2
    simp only [hq] at h
    rw [div_lt_iff₀ (by positivity)] at h
    linarith
  ·
    have h_log_le_hyp_146 : κ * ∑ l, Real.log (σ l) - 1 / 7 - Real.log 2 ≤
        Real.log (∑ Y ∈ U, Real.exp (-q Y)) := by
      have h1 : Real.log (P ^ κ / 2) ≤ Real.log (∑ Y ∈ U, Real.exp (-q Y)) :=
        Real.log_le_log (by positivity) hW
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
        hP, Real.log_prod (fun l _ => by linarith [h_le_hyp_2320 l])] at h1
      have h2 : ∑ l, (Real.log (σ l) - 2 / σ l) ≤ ∑ l, Real.log (σ l - 1) :=
        Finset.sum_le_sum fun l _ => log_le_lem_114 (by linarith [h_le_hyp_2320 l])
      have h3 : (κ : ℝ) * ∑ l : Fin (r + 1), 2 / σ l ≤ 1 / 7 := by
        have h4 : ∑ l : Fin (r + 1), 2 / σ l ≤ ∑ _l : Fin (r + 1), 2 / (14 * (n : ℝ)) :=
          Finset.sum_le_sum fun l _ =>
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (h_step_hyp_12912 l)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
        have h5 : (κ : ℝ) * (((r + 1 : ℕ) : ℝ) * (2 / (14 * (n : ℝ)))) = 1 / 7 := by
          rw [hnR]; push_cast; field_simp; ring
        calc (κ : ℝ) * ∑ l : Fin (r + 1), 2 / σ l
            ≤ (κ : ℝ) * (((r + 1 : ℕ) : ℝ) * (2 / (14 * (n : ℝ)))) :=
              mul_le_mul_of_nonneg_left h4 h_lt_hyp_1132.le
          _ = 1 / 7 := h5
      rw [Finset.sum_sub_distrib] at h2
      nlinarith
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_lt_d9
    rw [hM] at h_eq_hyp_8354
    have : Real.log (4 * (n : ℝ)) = Real.log (4 * (((r + 1) * κ : ℕ) : ℝ)) := rfl
    simp only [h_step_hyp_62168] at h_log_le_hyp_146
    linarith

end ArtinDedekindLSeries.Filter.MatrixLinearNs626
