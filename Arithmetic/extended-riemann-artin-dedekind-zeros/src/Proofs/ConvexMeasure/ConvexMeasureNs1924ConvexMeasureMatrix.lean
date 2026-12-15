module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs440Zmod364
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72
public import Proofs.ConvexMeasure.ConvexMeasureNs984ConvexMeasureLe
public import Proofs.ConvexMeasure.AnalyticZeroFreePrimeZmodLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeSmul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1924

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440

private theorem convex_measure_prop_of_matrix_sum_lem {G T a S Λ : ℝ} (hG : 100 ≤ G) (val_fld_2864 : 0 ≤ T) (h_step_hyp_47444 : T ≤ G) (ha : 1 ≤ a)
    (hS0 : 0 < S) (hS : S ≤ 13 * G ^ 2 * a) (hΛ : (G * a) ^ 20 ≤ Λ) :
    (G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S / a⁻¹)) / (1 / (8 * S * a ^ 2) * Λ) ≤ a⁻¹ := by
  have ha0 : 0 < a := by linarith
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have e1 : 2 * S / a⁻¹ = 2 * S * a := by rw [div_inv_eq_mul]
  rw [e1, div_le_iff₀ (by positivity)]
  have e2 : a⁻¹ * (1 / (8 * S * a ^ 2) * Λ) = Λ / (8 * S * a ^ 3) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e2, le_div_iff₀ (by positivity)]
  have val_fld_4718 : (10 : ℝ) ^ 4 ≤ G ^ 2 := by nlinarith
  have h_le_hyp_3692 : (10 : ℝ) ^ 6 * G ≤ G ^ 4 := by nlinarith
  have val_fld_2790 : 2000 * (T + 1) ≤ G ^ 4 := by nlinarith
  have hS2 : S * S ≤ (13 * G ^ 2 * a) * (13 * G ^ 2 * a) := mul_le_mul hS hS hS0.le (by positivity)
  have polynomial_rings_eq_lem_5864 : 1 ≤ a ^ 3 := one_le_pow₀ ha
  have hX : G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S * a) ≤ 10 ^ 6 * G ^ 4 * a ^ 3 := by
    have r1 : 2000 * S * (2 * S * a) = 4000 * a * (S * S) := by ring
    rw [r1]
    have h3 : 4000 * a * (S * S) ≤ 4000 * a * ((13 * G ^ 2 * a) * (13 * G ^ 2 * a)) :=
      mul_le_mul_of_nonneg_left hS2 (by positivity)
    have r2 : 4000 * a * ((13 * G ^ 2 * a) * (13 * G ^ 2 * a)) = 676000 * (G ^ 4 * a ^ 3) := by ring
    have h4 : G ^ 4 ≤ G ^ 4 * a ^ 3 := le_mul_of_one_le_right (by positivity) polynomial_rings_eq_lem_5864
    have matrix_linear_le_lem_238 : 10 ^ 6 * G ^ 4 * a ^ 3 = 10 ^ 6 * (G ^ 4 * a ^ 3) := by ring
    rw [matrix_linear_le_lem_238]
    linarith
  have h_sum_hyp_320 : 8 * S * a ^ 3 ≤ 8 * (13 * G ^ 2 * a) * a ^ 3 := by
    have := mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℝ) ≤ a ^ 3)
    linarith
  calc (G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S * a)) * (8 * S * a ^ 3)
      ≤ (10 ^ 6 * G ^ 4 * a ^ 3) * (8 * (13 * G ^ 2 * a) * a ^ 3) :=
        mul_le_mul hX h_sum_hyp_320 (by positivity) (by positivity)
    _ = 104 * 10 ^ 6 * (G ^ 6 * a ^ 7) := by ring
    _ ≤ (G ^ 14 * a ^ 13) * (G ^ 6 * a ^ 7) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h_step_hyp_27294 : (104 * 10 ^ 6 : ℝ) ≤ G ^ 14 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 14)
        have h13 : G ^ 14 ≤ G ^ 14 * a ^ 13 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha)
        linarith
    _ = (G * a) ^ 20 := by ring
    _ ≤ Λ := hΛ

open Classical in
theorem convex_measure_le_lem_2864 (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
      sc.ω.ConvexMeasureNs2124 (sc.T ^ c₁)⁻¹ fun P => ∀ (h_step_hyp_8564 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), CombinatoricsGraphNs150 sc.τ E (fun α => core_arithmetic_iff_lem_206 fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) →
          dist (w.A.primeDef_126 P ((zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y (mvpoly_poly_eq_lem_28 B' Z)))
            ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
              (fun π => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e.up π))
                  (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
                primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e.lo π)) (E (e.lo π)))
              (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' B')) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₀, hc₀⟩ := ConvexMeasureNs984.convex_measure_le_lem_1452 (c₁ + 2)
  refine ⟨max c₀ (c₁ + 2), ?_⟩
  intro c hc w sc g hR h_mem_hyp_2032 Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ MatrixLinearNs1188 hCS J u hu B' Z hU
  have hc0 : c₀ ≤ c := le_trans (le_max_left _ _) hc
  have h_eq_hyp_9468 : c₁ + 2 ≤ c := le_trans (le_max_right _ _) hc
  have hX : MatrixLinearNs1134 (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (convex_measure_eq_lem_6780 (Q := Q) (N := N)) _ hU
  obtain ⟨hA, hM⟩ := hc₀ c hc0 w sc g hR h_mem_hyp_2032 e st m l L q₀ N Q MatrixLinearNs1188 hCS J u hu _ hX
  have val_fld_5822 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have val_fld_2864 : 0 < sc.T := by linarith
  set a : ℝ := sc.T ^ (c₁ + 2) with h_step_hyp_7092
  have polynomial_rings_lt_lem_106 : 1 ≤ a := one_le_pow₀ (by linarith)
  have ha0 : 0 < a := by linarith
  have h_padic_norm_lt_hyp : 0 < a⁻¹ := inv_pos.mpr ha0
  have h_le_hyp_11186 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ polynomial_rings_lt_lem_106
  have h_step_hyp_6948 : MatrixLinearNs1134 B' := hU.computable_eq_lem_10
  have h_step_hyp_52250 : Loc B' := h_step_hyp_6948.1
  have h_le_hyp_3870 : H B' ≤ sc.T ^ 2 := by
    rw [MatrixLinearNs1134.H h_step_hyp_6948]
    have hcard : (Fintype.card (ArtinDedekindLSeries.CoreArithmeticNs2200.Box Q) : ℝ) = ∏ α, (Q α : ℝ) := by
      simp only [ArtinDedekindLSeries.CoreArithmeticNs2200.Box, Fintype.card_pi, ZMod.card, Nat.cast_prod]
    rw [hcard, Real.log_prod (fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α)))]
    have h1 : ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hCS.log_fld_2 α
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T := hCS.card_le.trans (by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    nlinarith
  have hF := artin_galois_prop_lem_1498 w h_step_hyp_52250 (N := sc.T) (e := a⁻¹) (by linarith) h_padic_norm_lt_hyp h_le_hyp_11186 h_le_hyp_3870
  set S : ℝ := sc.G ^ 2 + 10 * sc.T ^ 2 / a⁻¹ + 2 with hS
  have polynomial_rings_eq_lem_1442 : 0 ≤ 10 * sc.T ^ 2 / a⁻¹ := by positivity
  have hS0 : 0 < S := by rw [hS]; positivity
  have h_sum_hyp_320 : sc.G ^ 2 + 2 * a⁻¹ ≤ S := by rw [hS]; linarith
  have h_nat_deg_hyp_62 : 10 * sc.T ^ 2 / a⁻¹ + 2 * a⁻¹ ≤ S := by rw [hS]; nlinarith [sq_nonneg sc.G]
  have h_le_hyp_9102 : S ≤ 13 * sc.G ^ 2 * a := by
    rw [hS, div_inv_eq_mul]
    have val_fld_6406 : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ val_fld_2864.le h_step_hyp_47444 2
    have val_fld_4718 : 1 ≤ sc.G ^ 2 := by nlinarith
    have linear_recurrence_eq_lem_486 : sc.T ^ 2 * a ≤ sc.G ^ 2 * a := mul_le_mul_of_nonneg_right val_fld_6406 ha0.le
    have linear_recurrence_eq_lem_500 : sc.G ^ 2 ≤ sc.G ^ 2 * a := le_mul_of_one_le_right (by positivity) polynomial_rings_lt_lem_106
    have linear_recurrence_eq_lem_320 : 1 ≤ sc.G ^ 2 * a := le_trans val_fld_4718 linear_recurrence_eq_lem_500
    nlinarith
  have M := w.convex_measure_le_lem_4176 hA hF (δ := a⁻¹) (S := S) (K := 1 / (8 * S * a ^ 2)) h_padic_norm_lt_hyp h_sum_hyp_320 h_nat_deg_hyp_62
    (by positivity) sc.ω
  have hsq : √(8 * S * (1 / (8 * S * a ^ 2))) = a⁻¹ := by
    have r : 8 * S * (1 / (8 * S * a ^ 2)) = a⁻¹ ^ 2 := by
      first
        | (field_simp; done)
        | (field_simp; ring)
    rw [r, Real.sqrt_sq h_padic_norm_lt_hyp.le]
  have hΛ : (sc.G * a) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_left₀ (mul_pos (by linarith) ha0).le ?_ 20) sc.prop_fld_1558
    have he0 := sc.polynomial_rings_lt_lem_40
    have artin_galois_eq_lem_7246 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h1 : sc.T ^ c ≤ sc.e⁻¹ := (le_inv_comm₀ he0 (by positivity)).1 artin_galois_eq_lem_7246
    have h2 : a ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) h_eq_hyp_9468
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (h2.trans h1) (by linarith)
  have h_step_hyp_34028 := convex_measure_prop_of_matrix_sum_lem (G := sc.G) (T := sc.T) (S := S) (Λ := sc.ω.Λ) (a := a) (by linarith) val_fld_2864.le h_step_hyp_47444
    polynomial_rings_lt_lem_106 hS0 h_le_hyp_9102 hΛ
  have h_step_hyp_27294 : 14 * a⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    have h_mem_hyp_1064 : 0 < sc.T ^ c₁ := by positivity
    have h_step_hyp_25766 : a = sc.T ^ c₁ * sc.T ^ 2 := by rw [h_step_hyp_7092, pow_add]
    have h_le_hyp_11770 : (14 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have k : 14 * sc.T ^ c₁ ≤ a := by rw [h_step_hyp_25766]; nlinarith
    calc 14 * a⁻¹ = 14 / a := by ring
      _ ≤ 14 / (14 * sc.T ^ c₁) := div_le_div_of_nonneg_left (by norm_num) (by positivity) k
      _ = (sc.T ^ c₁)⁻¹ := div_mul_cancel_left₀ (by norm_num) _
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω hM M) (by linarith) ?_
  rintro P - ⟨h1, h2⟩ h_step_hyp_8564 h_le_hyp_9768 E hE
  rw [convex_measure_eq_lem_3152 P h_step_hyp_52250, hsq] at h2
  have hY : (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y (mvpoly_poly_eq_lem_28 B' Z) =
      (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B' := by
    show (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂
      (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B' = _
    rw [one_smul]
  rw [hY, (w.core P).convex_measure_eq_lem_510, (w.core P).convex_measure_iff_lem_276 h_step_hyp_52250]
  refine (dist_triangle _ _ _).trans (le_trans (add_le_add h2 ((convex_measure_eq_lem_7224 _ _ _ _).trans
    (add_le_add (h1 h_step_hyp_8564 E hE) (dist_self _).le))) ?_)
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1924
