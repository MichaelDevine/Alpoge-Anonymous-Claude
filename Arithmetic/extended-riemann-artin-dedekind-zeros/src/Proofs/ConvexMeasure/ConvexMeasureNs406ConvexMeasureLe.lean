module
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.ConvexMeasure.ConvexMeasureNs498ZmodZmodLt
public import Proofs.ConvexMeasure.ConvexMeasureNs1508Log12
public import Proofs.CoreArithmetic.AnalyticZeroFreeSmul
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.ConvexMeasure.AnalyticZeroFreePrimeZmodLe
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs406
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

private theorem convex_measure_le_lem_2478 (sc : CoreArithmeticNs3364) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) : sc.G ^ 20 * sc.T ^ 400 ≤ sc.ω.Λ := by
  have val_fld_2864 : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_ne_zero_hyp_1506 : 0 < sc.G := lt_of_lt_of_le val_fld_2864 sc.polynomial_rings_le_lem_1844
  have he : sc.e ≤ (sc.T ^ 20)⁻¹ := by
    have := hT.2.2
    rwa [Real.rpow_neg val_fld_2864.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have h1 : sc.G * sc.T ^ 20 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ sc.polynomial_rings_lt_lem_40]
    have : sc.e * sc.T ^ 20 ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]; exact he
    nlinarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 20
  calc sc.G ^ 20 * sc.T ^ 400 = (sc.G * sc.T ^ 20) ^ 20 := by ring
    _ ≤ (sc.G / sc.e) ^ 20 := h2
    _ ≤ sc.ω.Λ := sc.prop_fld_1558


private theorem convex_measure_prop_of_matrix_sum_lem {S B B' T Λ : ℝ} (hS : 1 ≤ S) (hT : 100 ≤ T) (h_nat_deg_eq_hyp_30 : B + B' ≤ 10 ^ 6 * S ^ 2) (hΛ : 10 ^ 8 * S ^ 3 * T ^ 8 ≤ Λ) :
    (B + B' + 2000 * S * (2 * S / (1 / T ^ 2))) / (1 / (8 * S * T ^ 4) * Λ) ≤ 1 / T ^ 2 := by
  have val_fld_2864 : 0 < T := by linarith
  have hS0 : 0 < S := by linarith
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have e1 : 2000 * S * (2 * S / (1 / T ^ 2)) = 4000 * S ^ 2 * T ^ 2 := by field_simp; ring
  have e2 : 1 / (8 * S * T ^ 4) * Λ = Λ / (8 * S * T ^ 4) := by ring
  rw [e1, e2, div_div_eq_mul_div, div_le_div_iff₀ h_le_hyp_6862 (by positivity)]
  have val_fld_6406 : (10 : ℝ) ^ 4 ≤ T ^ 2 := by nlinarith
  have val_fld_1694 : 0 < T ^ 6 := by positivity
  have linear_recurrence_eq_lem_486 : (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 4) * T ^ 2 ≤
      (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) := by
    have : (B + B' + 4000 * S ^ 2 * T ^ 2) ≤ 10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2 := by linarith
    have h_dvd_hyp_98 : 0 ≤ 8 * S * T ^ 6 := by positivity
    calc (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 4) * T ^ 2
        = (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this h_dvd_hyp_98
  have linear_recurrence_eq_lem_500 : (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) ≤ 10 ^ 8 * S ^ 3 * T ^ 8 := by
    have val_fld_3972 : 0 ≤ S ^ 3 * T ^ 6 := by positivity
    have : (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) =
        S ^ 3 * T ^ 6 * (8 * 10 ^ 6 + 32000 * T ^ 2) := by ring
    rw [this, show (10 : ℝ) ^ 8 * S ^ 3 * T ^ 8 = S ^ 3 * T ^ 6 * (10 ^ 8 * T ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith) val_fld_3972
  nlinarith

private theorem convex_measure_le_lem_3074 {T : ℝ} (hT : 1 ≤ T) : T ^ (1 / 1000 : ℝ) ≤ T := by
  calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    _ = T := Real.rpow_one T


private theorem convex_measure_le_lem_1872 {G T S : ℝ} (hT : 100 ≤ T) (h_step_hyp_47444 : T ≤ G) (h0 : 0 ≤ S) (hS : S ≤ 10 * G * T ^ 8) :
    S ^ 10 ≤ G ^ 20 * T ^ 400 ∧ 10 ^ 8 * S ^ 3 * T ^ 8 ≤ G ^ 20 * T ^ 400 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ G := by linarith
  have hc : (0 : ℝ) ≤ 10 * G * T ^ 8 := by positivity
  have hG : ∀ k : ℕ, k ≤ 20 → G ^ k ≤ G ^ 20 := fun k hk => pow_le_pow_right₀ val_fld_2938 hk
  have h_prime_mem_hyp_6 : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b h => pow_le_pow_right₀ val_fld_5822 h
  have h_le_hyp_11280 : ∀ k : ℕ, (100 : ℝ) ^ k ≤ T ^ k := fun k => pow_le_pow_left₀ (by norm_num) hT k
  constructor
  · calc S ^ 10 ≤ (10 * G * T ^ 8) ^ 10 := pow_le_pow_left₀ h0 hS 10
      _ = G ^ 10 * (10 ^ 10 * T ^ 80) := by ring
      _ ≤ G ^ 20 * (T ^ 320 * T ^ 80) := by
          refine mul_le_mul (hG 10 (by norm_num)) ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (10 : ℝ) ^ 10 ≤ 100 ^ 320 :=
                (show (10 : ℝ) ^ 10 = 100 ^ 5 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) (by norm_num)
            _ ≤ T ^ 320 := h_le_hyp_11280 320
      _ = G ^ 20 * T ^ 400 := by ring
  · calc 10 ^ 8 * S ^ 3 * T ^ 8 ≤ 10 ^ 8 * (10 * G * T ^ 8) ^ 3 * T ^ 8 := by
          gcongr
      _ = G ^ 3 * (10 ^ 11 * T ^ 32) := by ring
      _ ≤ G ^ 20 * (T ^ 368 * T ^ 32) := by
          refine mul_le_mul (hG 3 (by norm_num)) ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (10 : ℝ) ^ 11 ≤ 100 ^ 368 :=
                le_trans (by norm_num : (10 : ℝ) ^ 11 ≤ 100 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))
            _ ≤ T ^ 368 := h_le_hyp_11280 368
      _ = G ^ 20 * T ^ 400 := by ring

private theorem convex_measure_eq_lem_6238 {S T : ℝ} (hS : 0 < S) (hT : 0 < T) : √(8 * S * (1 / (8 * S * T ^ 4))) = 1 / T ^ 2 := by
  have : 8 * S * (1 / (8 * S * T ^ 4)) = (1 / T ^ 2) ^ 2 := by field_simp
  rw [this, Real.sqrt_sq (by positivity)]

private theorem convex_measure_eq_lem_5214 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (g : convexMeasureDef_312) (a b : W.M.F) :
    g • a ⊞₂ g • b = g • (a ⊞₂ b) := by
  simp only [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_4974]

private theorem convex_measure_prop_lem_734 {T G Λ : ℝ} (val_fld_5822 : 100 ≤ T) (h_step_hyp_47444 : T ≤ G) (hΛ : G ^ 20 * T ^ 400 ≤ Λ) :
    (T ^ 8 + G + 2000 * (T ^ 8 + G + 1) * (2 * (T ^ 8 + G + 1) / (1 / T ^ 2))) /
        (1 / (8 * (T ^ 8 + G + 1) * T ^ 4) * Λ) +
      (G + 10 ^ 5 * (T ^ 8 + G) ^ 2 + 2000 * (G + 2 * (T ^ 8 + G) + 1) *
          (2 * (G + 2 * (T ^ 8 + G) + 1) / (1 / T ^ 2))) /
        (1 / (8 * (G + 2 * (T ^ 8 + G) + 1) * T ^ 4) * Λ) +
      (G + 10 ^ 5 * (T ^ 8 + G) ^ 2 + 2000 * (G + 2 * (T ^ 8 + G) + 1) *
          (2 * (G + 2 * (T ^ 8 + G) + 1) / (1 / T ^ 2))) /
        (1 / (8 * (G + 2 * (T ^ 8 + G) + 1) * T ^ 4) * Λ) ≤ 2 / T := by
  have val_fld_2864 : 0 < T := by linarith
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ G := by linarith
  have h_le_hyp_1376 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
  have h_le_hyp_9046 : T ^ 8 ≤ G * T ^ 8 := le_mul_of_one_le_left (by positivity) val_fld_2938
  have h_le_hyp_8770 : G ≤ G * T ^ 8 := le_mul_of_one_le_right h_ne_zero_hyp_1506.le h_le_hyp_1376
  set S₁ := T ^ 8 + G + 1 with hS₁
  set S₂ := T ^ 8 + G with hS₂
  set S₃ := G + 2 * S₂ + 1 with h_mvpoly_poly_eq_hyp_42
  have h_le_hyp_3266 : 1 ≤ S₁ := by rw [hS₁]; linarith
  have h_le_hyp_11892 : 1 ≤ S₂ := by rw [hS₂]; linarith
  have h_le_hyp_10816 : S₂ ≤ S₃ := by rw [h_mvpoly_poly_eq_hyp_42]; linarith
  have h_le_hyp_13156 := convex_measure_le_lem_1872 val_fld_5822 h_step_hyp_47444 (by linarith) (show S₁ ≤ 10 * G * T ^ 8 by rw [hS₁]; linarith)
  have h_le_hyp_4092 := convex_measure_le_lem_1872 val_fld_5822 h_step_hyp_47444 (by linarith) (show S₃ ≤ 10 * G * T ^ 8 by rw [h_mvpoly_poly_eq_hyp_42, hS₂]; linarith)
  have hB₁ : T ^ 8 + G ≤ 10 ^ 6 * S₁ ^ 2 := by
    have linear_recurrence_eq_lem_476 : T ^ 8 + G ≤ S₁ := by rw [hS₁]; linarith
    have linear_recurrence_eq_lem_486 : S₁ ≤ S₁ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) h_le_hyp_3266
    have linear_recurrence_eq_lem_500 : 0 ≤ S₁ ^ 2 := sq_nonneg _
    linarith
  have h_not_hyp_12 : G + 10 ^ 5 * S₂ ^ 2 ≤ 10 ^ 6 * S₃ ^ 2 := by
    have linear_recurrence_eq_lem_486 : S₂ ^ 2 ≤ S₃ ^ 2 := pow_le_pow_left₀ (by linarith) h_le_hyp_10816 2
    have linear_recurrence_eq_lem_500 : G ≤ S₂ := by rw [hS₂]; linarith
    have linear_recurrence_eq_lem_320 : S₂ ≤ S₂ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) h_le_hyp_11892
    linarith
  have s1 := convex_measure_prop_of_matrix_sum_lem (S := S₁) (B := T ^ 8) (B' := G) (Λ := Λ) h_le_hyp_3266 val_fld_5822 hB₁ (h_le_hyp_13156.2.trans hΛ)
  have s2 := convex_measure_prop_of_matrix_sum_lem (S := S₃) (B := G) (B' := 10 ^ 5 * S₂ ^ 2) (Λ := Λ) (by linarith) val_fld_5822 h_not_hyp_12 (h_le_hyp_4092.2.trans hΛ)
  have matrix_linear_eq_lem_9940 : 3 / T ^ 2 ≤ 2 / T := by
    rw [div_le_div_iff₀ (by positivity) val_fld_2864]
    have := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ 2 * T by linarith) val_fld_2864.le
    nlinarith
  have matrix_linear_eq_lem_662 : 1 / T ^ 2 + 1 / T ^ 2 + 1 / T ^ 2 = 3 / T ^ 2 := by ring
  linarith

private theorem convex_measure_le_lem_1172 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {L a u v z : X} {c₁ c₂ : ℝ}
    (h₁ : dist L (a ⊞₂ u) ≤ c₁) (h₂ : dist u (v ⊞₂ z) ≤ c₂) : dist L (a ⊞₂ (v ⊞₂ z)) ≤ c₁ + c₂ := by
  have k := CoreArithmeticNs3666.convex_measure_eq_lem_7224 a u a (v ⊞₂ z)
  rw [dist_self, zero_add] at k
  linarith [dist_triangle L (a ⊞₂ u) (a ⊞₂ (v ⊞₂ z))]

private theorem convex_measure_le_lem_970 {o T : ℝ} (ho : 0 ≤ o) (val_fld_5822 : 100 ≤ T) :
    2 * (o + (o + 2 / T ^ 2) + 4 * (1 / T ^ 2)) + 1 / T ^ 2 + (2 * (1 / T ^ 2 + o + 4 * (1 / T ^ 2)) + 1 / T ^ 2) ≤
      60 * o + 61 / T := by
  have val_fld_2864 : 0 < T := by linarith
  have e : 2 * (o + (o + 2 / T ^ 2) + 4 * (1 / T ^ 2)) + 1 / T ^ 2 +
      (2 * (1 / T ^ 2 + o + 4 * (1 / T ^ 2)) + 1 / T ^ 2) = 6 * o + 24 / T ^ 2 := by ring
  have matrix_linear_eq_lem_8308 : 24 / T ^ 2 ≤ 61 / T := by
    rw [div_le_div_iff₀ (by positivity) val_fld_2864]
    have := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ 61 * T by linarith) val_fld_2864.le
    nlinarith
  linarith

theorem combinatorics_graph_prop_of_log_exp_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc)
    (h_cont_hyp_160 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {ξ : ConvexMeasureNs1988 w (∀ α, ZMod (Q α))} {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))}
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (h_step_hyp_28618 : PolynomialRingsNs52.WittSubspaceNs42 ξ sc.G sc.G o) (hyR : PolynomialRingsNs52.WittSubspaceNs42 y sc.G sc.G o) :
    sc.ω.ConvexMeasureNs2124 (2 / sc.T) fun P => ∀ (A : towerBound → ∀ α, ZMod (Q α)) (X : towerBound → ∀ α, ZMod (q α)),
      MatrixLinearNs1134 (fun o => (A o, X o)) →
      dist (w.A.primeDef_126 P (ξ.Y A ⊞₂ (ConvexMeasureNs1988.convexMeasureDef_800 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : σ => ConvexMeasureNs1988.coreArithmeticDef_2316 θ) y).Y X))
        (w.A.primeDef_126 P (ξ.Y A) ⊞₂ (coreArithmeticDef_1216 (w.A.res P) (fun α o => X o α) (fun _ => θ) ⊞₂ w.A.primeDef_126 P (y.Y X))) ≤
          60 * o + 61 / sc.T ∧
      dist (w.A.primeDef_126 P (ξ.Y (fun o => IsZmodZmodEqPred20 (A o) (X o)) ⊞₂ (ConvexMeasureNs1988.convexMeasureDef_800 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : σ => ConvexMeasureNs1988.coreArithmeticDef_2316 θ) y).Y X))
        (w.A.primeDef_126 P (ξ.Y (fun o => IsZmodZmodEqPred20 (A o) (X o))) ⊞₂
          (coreArithmeticDef_1216 (w.A.res P) (fun α o => X o α) (fun _ => θ) ⊞₂ w.A.primeDef_126 P (y.Y X))) ≤ 60 * o + 61 / sc.T := by
  classical
  have val_fld_5822 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have h_ne_zero_hyp_1506 : 0 < sc.G := by linarith
  have hΛ := convex_measure_le_lem_2478 sc hT
  have h_le_hyp_9712 : o ≤ sc.T ^ (-(1 / 2 : ℝ)) := ho
  have h_le_hyp_6890 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := convex_measure_le_lem_3074 (by linarith)
  obtain ⟨Z, IsConvexMeasureExistsPred82, -⟩ := sum_eq_zero_of_submodule_card_lem ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) (Z := fun _ : towerBound => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A₀ : towerBound → ∀ α, ZMod (Q α) := fun o => (Z o).1 with h_step_hyp_14486
  set X₀ : towerBound → ∀ α, ZMod (q α) := fun o => (Z o).2 with h_step_hyp_15968
  have h_log_hyp_334 : MatrixLinearNs1134 fun o => (A₀ o, X₀ o) := IsConvexMeasureExistsPred82
  have hA : MatrixLinearNs1134 A₀ := convex_measure_eq_lem_6298 h_log_hyp_334
  have hX : MatrixLinearNs1134 X₀ := convex_measure_eq_lem_7358 h_log_hyp_334
  have hA' : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (A₀ o) (X₀ o) := (ConvexMeasureNs498.zmod_ne_lem_54 1 h_log_hyp_334).1
  have h_le_hyp_1724 : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := h_step_hyp_28618 A₀ hA
    exact dist_nonneg.trans hz
  set m₀ := coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α o => X₀ o α) (fun _ => θ) with hm₀
  have h_step_hyp_35326 : ∃ a : ℚ, a ≠ 0 ∧ a ≠ 1 := ⟨2, by norm_num, by norm_num⟩
  have hI : CombinatoricsGraphNs454 fun α (o : towerBound) => X₀ o α := ((convex_measure_iff_lem_316 (E := fun α o => X₀ o α)).1 hX).2
  have h_step_hyp_4644 : ∀ α, MatrixLinearNs1134 fun o => X₀ o α := ((convex_measure_iff_lem_316 (E := fun α o => X₀ o α)).1 hX).1
  have hL : ∀ α, Loc fun o => X₀ o α := fun α => (h_step_hyp_4644 α).1
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem m₀ ≤ sc.T ^ 2 := by
    have h1 : norm_integral_eq_of_measurable_lem m₀ ^ 2 = ∑ α, (θ : ℝ) * θ * H (fun o => X₀ o α) := by
      rw [← convex_measure_eq_zero_lem_266]; exact convex_measure_eq_lem_2882 w.A.toConvexMeasureNs210 h_step_hyp_35326 hI hL _ _
    have h2 : ∀ α, (θ : ℝ) * θ * H (fun o => X₀ o α) ≤ sc.T * sc.T * sc.T := by
      intro α
      rw [MatrixLinearNs1134.H (h_step_hyp_4644 α), ZMod.card]
      have h_ne_zero_hyp_608 : 0 ≤ Real.log (q α) := Real.log_natCast_nonneg _
      have h_step_hyp_27948 : (θ : ℝ) ≤ sc.T := hθ.trans h_le_hyp_6890
      have := mul_le_mul (mul_le_mul h_step_hyp_27948 h_step_hyp_27948 θ.coe_nonneg val_fld_2864.le) ((hlq α).trans h_le_hyp_6890) h_ne_zero_hyp_608 (by positivity)
      exact this
    have h3 : norm_integral_eq_of_measurable_lem m₀ ^ 2 ≤ (sc.T ^ 2) ^ 2 := by
      rw [h1]
      calc ∑ α, (θ : ℝ) * θ * H (fun o => X₀ o α) ≤ ∑ _α : σ, sc.T * sc.T * sc.T := Finset.sum_le_sum fun α _ => h2 α
        _ = (Fintype.card σ : ℝ) * (sc.T * sc.T * sc.T) := by simp
        _ ≤ sc.T * (sc.T * sc.T * sc.T) := mul_le_mul_of_nonneg_right (h_cont_hyp_160.trans h_le_hyp_6890) (by positivity)
        _ = (sc.T ^ 2) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (by positivity) two_ne_zero).1 h3
  obtain ⟨tensorLiouvilleDef_130, hxP, hxF⟩ := combinatorics_graph_eq_of_zmod_lem_158 (A := w.A) (fun _ : σ => θ) hX
  have val_fld_6406 : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hm : w.ConvexMeasureNs14 m₀ (sc.T ^ 8) (sc.T ^ 8) (1 / sc.T ^ 2) := by
    have h := artin_galois_prop_lem_1748 w hxP (N := sc.T ^ 2) (e := 1 / sc.T ^ 3) val_fld_6406 (by positivity)
      (by rw [div_le_one (by positivity)]; nlinarith) (by rw [hxF]; exact h_step_hyp_16176)
    rw [hxF] at h
    refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono w h ?_ ?_ ?_
    · rw [div_div_eq_mul_div, div_one]
      have : (10 : ℝ) ≤ sc.T := by linarith
      calc 10 * (sc.T ^ 2) ^ 2 * sc.T ^ 3 = 10 * sc.T ^ 7 := by ring
        _ ≤ sc.T * sc.T ^ 7 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = sc.T ^ 8 := by ring
    · have core_arithmetic_eq_lem_23628 : (4000 : ℝ) ≤ sc.T ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num) val_fld_5822 6]
      nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  set S₁ : ℝ := sc.T ^ 8 + sc.G + 1 with hS₁
  set S₂ : ℝ := sc.T ^ 8 + sc.G with hS₂
  set S₃ : ℝ := sc.G + 2 * S₂ + 1 with h_mvpoly_poly_eq_hyp_42
  have h_eq_hyp_7790 : sc.T ^ 2 ≤ sc.T ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hδ1 : 1 / sc.T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact val_fld_6406
  have MatrixLinearNs328 := CombinatoricsGraphNs232.convex_measure_le_lem_4176 w hm (hyR X₀ hX) (δ := 1 / sc.T ^ 2) (S := S₁)
    (K := 1 / (8 * S₁ * sc.T ^ 4)) (by positivity) (by rw [hS₁]; linarith) (by rw [hS₁]; nlinarith)
    (by positivity) sc.ω
  have h_step_hyp_32508 : w.ConvexMeasureNs14 (m₀ ⊞₂ y.Y X₀) (2 * S₂) (10 ^ 5 * S₂ ^ 2) (o + 2 / sc.T ^ 2) := by
    have h_le_hyp_11280 : (100 : ℝ) ≤ S₂ := by rw [hS₂]; nlinarith
    have h_le_hyp_10120 : S₂ ^ 10 ≤ sc.ω.Λ := by
      refine le_trans ?_ hΛ
      exact (convex_measure_le_lem_1872 val_fld_5822 h_step_hyp_47444 (by rw [hS₂]; positivity) (by rw [hS₂]; nlinarith)).1
    have h := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1508.log_prop_lem_12 (w := w) sc.ω h_le_hyp_11280 (by rw [hS₂]; linarith)
      (by rw [hS₂]; nlinarith) (by rw [hS₂]; linarith) (by rw [hS₂]; nlinarith) h_le_hyp_10120 hm (hyR X₀ hX)
    refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono w h ?_ ?_ ?_
    · have : 1 / S₂ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      rw [hS₂] at this ⊢; linarith
    · have hl : Real.log S₂ ≤ S₂ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h_ne_zero_hyp_608 : 0 ≤ Real.log S₂ := Real.log_nonneg (by linarith)
      have k : 10 ^ 4 * (sc.T ^ 8 + sc.G + 1) * Real.log S₂ ≤ 10 ^ 4 * (2 * S₂) * S₂ := by
        have : sc.T ^ 8 + sc.G + 1 ≤ 2 * S₂ := by rw [hS₂]; linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left this (by norm_num)) hl h_ne_zero_hyp_608 (by positivity)
      rw [hS₂] at k ⊢; nlinarith
    · have : 1 / S₂ ≤ 1 / sc.T ^ 2 := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; rw [hS₂]; linarith
      have e2 : 2 / sc.T ^ 2 = 1 / sc.T ^ 2 + 1 / sc.T ^ 2 := by ring
      linarith
  have M2 := CombinatoricsGraphNs232.convex_measure_le_lem_4176 w (h_step_hyp_28618 A₀ hA) h_step_hyp_32508 (δ := 1 / sc.T ^ 2) (S := S₃)
    (K := 1 / (8 * S₃ * sc.T ^ 4)) (by positivity) (by rw [h_mvpoly_poly_eq_hyp_42]; nlinarith) (by rw [h_mvpoly_poly_eq_hyp_42]; linarith)
    (by positivity) sc.ω
  have LinearRecurrenceNs110 := CombinatoricsGraphNs232.convex_measure_le_lem_4176 w (h_step_hyp_28618 _ hA') h_step_hyp_32508 (δ := 1 / sc.T ^ 2) (S := S₃)
    (K := 1 / (8 * S₃ * sc.T ^ 4)) (by positivity) (by rw [h_mvpoly_poly_eq_hyp_42]; nlinarith) (by rw [h_mvpoly_poly_eq_hyp_42]; linarith)
    (by positivity) sc.ω
  have h_le_hyp_12680 : 0 < S₁ := by rw [hS₁]; positivity
  have h_lt_hyp_488 : 0 < S₃ := by rw [h_mvpoly_poly_eq_hyp_42, hS₂]; positivity
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω MatrixLinearNs328 M2) LinearRecurrenceNs110)
    (convex_measure_prop_lem_734 val_fld_5822 h_step_hyp_47444 hΛ) ?_
  rintro P - ⟨⟨h1, h2⟩, h3⟩ A X hU
  rw [convex_measure_eq_lem_6238 h_le_hyp_12680 val_fld_2864] at h1
  rw [convex_measure_eq_lem_6238 h_lt_hyp_488 val_fld_2864] at h2 h3
  have hb : ∀ a : w.A.M.F,
      dist (w.A.primeDef_126 P (a ⊞₂ (m₀ ⊞₂ y.Y X₀))) (w.A.primeDef_126 P a ⊞₂ w.A.primeDef_126 P (m₀ ⊞₂ y.Y X₀)) ≤
        2 * (o + (o + 2 / sc.T ^ 2) + 4 * (1 / sc.T ^ 2)) + 1 / sc.T ^ 2 →
      dist (w.A.primeDef_126 P (a ⊞₂ (m₀ ⊞₂ y.Y X₀))) (w.A.primeDef_126 P a ⊞₂ (w.A.primeDef_126 P m₀ ⊞₂ w.A.primeDef_126 P (y.Y X₀))) ≤
        60 * o + 61 / sc.T :=
    fun a ha => (convex_measure_le_lem_1172 ha h1).trans (convex_measure_le_lem_970 h_le_hyp_1724 val_fld_5822)
  obtain ⟨g, hgA, h_le_hyp_11190⟩ := MatrixLinearNs1134.combinatorics_graph_eq_lem_380 (E₀ := A₀) (h_step_hyp_24462 := X₀) h_log_hyp_334 hU
  subst hgA h_le_hyp_11190
  have h_eq_hyp_3916 : MatrixLinearNs1134 (convex_measure_eq_lem_1760 g X₀) := convex_measure_eq_lem_7358 hU
  have h_integrable_hyp_158 : CombinatoricsGraphNs454 fun α (o : towerBound) => convex_measure_eq_lem_1760 g X₀ o α := ((convex_measure_iff_lem_316 (E := fun α o => convex_measure_eq_lem_1760 g X₀ o α)).1 h_eq_hyp_3916).2
  have h_step_hyp_54720 : ∀ α, Loc fun o => convex_measure_eq_lem_1760 g X₀ o α :=
    fun α => (((convex_measure_iff_lem_316 (E := fun α o => convex_measure_eq_lem_1760 g X₀ o α)).1 h_eq_hyp_3916).1 α).1
  have zmodDef_270 : (ConvexMeasureNs1988.convexMeasureDef_800 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : σ => ConvexMeasureNs1988.coreArithmeticDef_2316 θ) y).Y (convex_measure_eq_lem_1760 g X₀) = g • (m₀ ⊞₂ y.Y X₀) :=
    ((ConvexMeasureNs1988.convexMeasureDef_800 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : σ => ConvexMeasureNs1988.coreArithmeticDef_2316 θ) y).eqv g X₀ hX).symm
  have em : coreArithmeticDef_1216 (w.A.res P) (fun α o => convex_measure_eq_lem_1760 g X₀ o α) (fun _ => θ) = g • w.A.primeDef_126 P m₀ := by
    rw [← convex_measure_eq_lem_3732, ← core_arithmetic_eq_of_prime_lem_82 w P h_integrable_hyp_158 h_step_hyp_54720]
    congr 1
    exact ((ConvexMeasureNs1988.coreArithmeticDef_34 (w := w) (Γ := fun α => ZMod (q α)) fun _ => ConvexMeasureNs1988.coreArithmeticDef_2316 θ).eqv g X₀ hX).symm
  have mvpolyPolyMvpolyDef_202 : y.Y (convex_measure_eq_lem_1760 g X₀) = g • y.Y X₀ := (y.eqv g X₀ hX).symm
  have eA : ξ.Y (convex_measure_eq_lem_1760 g A₀) = g • ξ.Y A₀ := (ξ.eqv g A₀ hA).symm
  have matrix_linear_le_lem_188 : ξ.Y (fun o => IsZmodZmodEqPred20 (convex_measure_eq_lem_1760 g A₀ o) (convex_measure_eq_lem_1760 g X₀ o)) = g • ξ.Y (fun o => IsZmodZmodEqPred20 (A₀ o) (X₀ o)) :=
    (ξ.eqv g _ hA').symm
  rw [zmodDef_270, em, mvpolyPolyMvpolyDef_202, eA, matrix_linear_le_lem_188]
  simp only [convex_measure_eq_lem_3732, convex_measure_eq_lem_5214, _root_.dist_smul]
  exact ⟨hb _ h2, hb _ h3⟩

end ArtinDedekindLSeries.ConvexMeasureNs406
