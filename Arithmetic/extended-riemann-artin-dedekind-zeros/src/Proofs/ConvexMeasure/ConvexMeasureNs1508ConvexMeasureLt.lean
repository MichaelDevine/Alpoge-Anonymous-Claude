module

public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90
import Proofs.CoreArithmetic.AnalyticZeroFreePrimeSumLe
import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1508

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem convex_measure_lt_lem_116 {G Λ h_step_hyp_2128 h_step_hyp_33282 : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 100 ≤ Λ) (hε : h_step_hyp_2128 + h_step_hyp_33282 ≤ 1 / 2) :
    h_step_hyp_2128 + h_step_hyp_33282 + 1 / 8 + (G ^ 30 + G ^ 30 + 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G))) /
        (1 / (16 * G ^ 6) * Λ) < 1 := by
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < 1 / (16 * G ^ 6) * Λ := by positivity
  have e1 : 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G)) = 16000 * G ^ 9 := by field_simp; ring
  have h_eq_hyp_1450 : (16000 : ℝ) ≤ G ^ 21 := by
    have : (100 : ℝ) ^ 21 ≤ G ^ 21 := pow_le_pow_left₀ (by norm_num) hG 21
    norm_num at this ⊢; linarith
  have h_le_hyp_560 : (192 : ℝ) ≤ G ^ 64 := by
    have : (100 : ℝ) ^ 64 ≤ G ^ 64 := pow_le_pow_left₀ (by norm_num) hG 64
    norm_num at this ⊢; linarith
  have hnum : G ^ 30 + G ^ 30 + 16000 * G ^ 9 ≤ 3 * G ^ 30 := by
    have : 16000 * G ^ 9 ≤ G ^ 21 * G ^ 9 := mul_le_mul_of_nonneg_right h_eq_hyp_1450 (by positivity)
    have e : G ^ 21 * G ^ 9 = G ^ 30 := by ring
    linarith
  have h_eq_hyp_7502 : (G ^ 30 + G ^ 30 + 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G))) /
      (1 / (16 * G ^ 6) * Λ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hden, e1]
    have h1 : 1 / 4 * (1 / (16 * G ^ 6) * Λ) = Λ / (64 * G ^ 6) := by field_simp; ring
    rw [h1, le_div_iff₀ (by positivity)]
    have h2 : 3 * G ^ 30 * (64 * G ^ 6) = 192 * G ^ 36 := by ring
    have h3 : 192 * G ^ 36 ≤ G ^ 64 * G ^ 36 := mul_le_mul_of_nonneg_right h_le_hyp_560 (by positivity)
    have h4 : G ^ 64 * G ^ 36 = G ^ 100 := by ring
    nlinarith [mul_le_mul_of_nonneg_right hnum (show (0 : ℝ) ≤ 64 * G ^ 6 by positivity)]
  linarith

private theorem core_arithmetic_le_lem_4212 {T G : ℝ} (hT : 1000 ≤ T) (h_step_hyp_47444 : T ≤ G) : 9 / G ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have val_fld_2864 : 0 < T := by linarith
  set t := T ^ (1 / 3 : ℝ) with ht
  have matrix_linear_exists_lem_1318 : 0 < t := Real.rpow_pos_of_pos val_fld_2864 _
  have val_fld_5644 : T = t ^ 3 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have hneg : T ^ (-((1 / 3 : ℝ) ^ 1)) = t⁻¹ := by
    rw [pow_one, Real.rpow_neg val_fld_2864.le]
  have h_step_hyp_48100 : (10 : ℝ) ≤ t := by
    have h := Real.rpow_le_rpow (by norm_num) hT (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have e : (1000 : ℝ) ^ (1 / 3 : ℝ) = 10 := by
      rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [e] at h
    exact h
  rw [hneg]
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  calc 9 / G ≤ 9 / T := div_le_div_of_nonneg_left (by norm_num) val_fld_2864 h_step_hyp_47444
    _ = 9 / t ^ 3 := by rw [val_fld_5644]
    _ ≤ t⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ matrix_linear_exists_lem_1318]
      have h_eq_hyp_32 : (9 : ℝ) ≤ t ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h_eq_hyp_32 matrix_linear_exists_lem_1318.le]

theorem convex_measure_prop_of_log_prime_lem_14 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {τ' : ℝ} (hτ : 0 < τ')
    (h_mem_hyp_4058 : τ' ≤ sc.τ) (h_cont_hyp_160 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {h_step_hyp_61224 h_step_hyp_62362 : ℝ} (h_step_hyp_28618 : PolynomialRingsNs52.WittSubspaceNs42 ξ (sc.G ^ 4) (sc.G ^ 30) h_step_hyp_61224)
    (hyR : PolynomialRingsNs52.WittSubspaceNs42 y (sc.G ^ 4) (sc.G ^ 30) h_step_hyp_62362)
    {h_eq_hyp_5468 yp : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} {h_step_hyp_2128 h_step_hyp_33282 δ₀ : ℝ}
    (hε : h_step_hyp_2128 + h_step_hyp_33282 ≤ 1 / 2) (hξ : Full.IsLinearRecurrenceExistsPred2 sc τ' ξ h_eq_hyp_5468 h_step_hyp_2128) (hy : Full.IsLinearRecurrenceExistsPred2 sc τ' y yp h_step_hyp_33282)
    (hD : sc.ω.ConvexMeasureNs2124 (1 / 8) fun P =>
      ∀ E : towerBound → σ → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E → dist (h_eq_hyp_5468 P E) (yp P E) ≤ δ₀) :
    MatrixLinearExpansionNs ξ y (δ₀ + h_step_hyp_2128 + h_step_hyp_33282 + 2 * h_step_hyp_61224 + 2 * h_step_hyp_62362 + ConvexMeasureNs1482.tendstoDef sc 1) := by
  intro X hX
  have hG : 100 ≤ sc.G := sc.artin_galois_le_lem_1846.trans sc.polynomial_rings_le_lem_1844
  have h_ne_zero_hyp_1506 : 0 < sc.G := by linarith
  have val_fld_2864 : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hτ1 : τ' ≤ 1 := by
    refine h_mem_hyp_4058.trans (le_trans sc.prop_fld_2020 (pow_le_one₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) ?_))
    rw [div_le_one val_fld_2864]
    exact sc.tot_deg_le_lem_36.trans (by rw [div_le_iff₀ val_fld_2864]; nlinarith [sc.artin_galois_le_lem_1846])
  have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (hξ X hX) (hy X hX)) hD
  have h_step_hyp_26672 : sc.ω.ConvexMeasureNs2124 (h_step_hyp_2128 + h_step_hyp_33282 + 1 / 8) fun P =>
      dist (w.A.primeDef_126 P (ξ.Y X)) (w.A.primeDef_126 P (y.Y X)) ≤ δ₀ + h_step_hyp_2128 + h_step_hyp_33282 := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω core_arithmetic_eq_lem_7230 le_rfl fun P hP h => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h_step_hyp_49020 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.computable_exists_lem_38 P hP).2 _
    have h_abs_hyp_162 : ∀ α, 10 * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ τ' * q α := fun α => by
      push_cast; linarith [hq α]
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h0 : τ' * q α ≤ q α := mul_le_of_le_one_left (Nat.cast_nonneg _) hτ1
      have : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ q α := by
        have := h_abs_hyp_162 α
        have hc : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      exact_mod_cast this
    obtain ⟨E, h_step_hyp_57612, h_step_hyp_29080⟩ := zmod_ne_of_prime_lem_2 (X := fun α o => X o α) hX hm
    have hpr : ∀ α, card_abs_prod_le_lem (fun o => (fun o α => E α o) o α ≠
        matrixLinearDef_666 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ' := fun α => by
      refine (h_step_hyp_29080 α).trans ?_
      have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q α := by
        have := (NeZero.ne (q α)); positivity
      rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
      have := h_abs_hyp_162 α
      have hc : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have d1 := h1 (fun o α => E α o) h_step_hyp_57612 hpr
    have d2 := h2 (fun o α => E α o) h_step_hyp_57612 hpr
    have d3 := h3 (fun o α => E α o) h_step_hyp_57612
    have h_step_hyp_30910 : dist ((w.core P).convexMeasureDef_4 (h_eq_hyp_5468 P fun o α => E α o)) ((w.core P).convexMeasureDef_4 (yp P fun o α => E α o)) ≤ δ₀ := by
      rw [(w.core P).convex_measure_eq_lem_1636.dist_eq]; exact d3
    have t := dist_triangle4 (w.A.primeDef_126 P (ξ.Y X)) ((w.core P).convexMeasureDef_4 (h_eq_hyp_5468 P fun o α => E α o))
      ((w.core P).convexMeasureDef_4 (yp P fun o α => E α o)) (w.A.primeDef_126 P (y.Y X))
    rw [dist_comm ((w.core P).convexMeasureDef_4 (yp P fun o α => E α o))] at t
    linarith
  have hS : sc.G ^ 4 + 2 * (1 / sc.G) ≤ 2 * sc.G ^ 4 := by
    have h1 : 1 / sc.G ≤ 1 := by rw [div_le_one h_ne_zero_hyp_1506]; linarith
    have h2 : (2 : ℝ) ≤ sc.G ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hG 4]
    linarith
  have key := w.sqrt_le_of_card_lem (δ := 1 / sc.G) (S := 2 * sc.G ^ 4) (K := 1 / (16 * sc.G ^ 6))
    (h_step_hyp_28618 X hX) (hyR X hX) (by positivity) hS hS (by positivity) sc.ω h_step_hyp_26672 (convex_measure_lt_lem_116 hG hΛ hε)
  have hsq : Real.sqrt (8 * (2 * sc.G ^ 4) * (1 / (16 * sc.G ^ 6))) = 1 / sc.G := by
    rw [show 8 * (2 * sc.G ^ 4) * (1 / (16 * sc.G ^ 6)) = (1 / sc.G) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have val_fld_5644 : (1000 : ℝ) ≤ sc.T := le_trans ((by norm_num : (1000 : ℝ) ≤ 10 ^ 3).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) mvpoly_poly_supp_mem_lem_114.1
  have h_sum_hyp_8 := core_arithmetic_le_lem_4212 val_fld_5644 sc.polynomial_rings_le_lem_1844
  have e : ConvexMeasureNs1482.tendstoDef sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [hsq] at key
  rw [e]
  have core_arithmetic_eq_lem_2660 : 9 / sc.G = 9 * (1 / sc.G) := by ring
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1508
