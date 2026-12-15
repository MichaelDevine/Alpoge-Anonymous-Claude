module

public import Proofs.ConvexMeasure.ConvexMeasureNs1308SumsConvexMeasureLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open CoreArithmeticNs3666

variable {K : Type} [Field K] [Infinite K] {W : ConvexMeasureNs210 K} [W.IsDense] {L : ConvexMeasureNs832 W.M W.mass}
  {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] {ν : ι → K} {E : towerBound → Γ} {Z : towerBound → Δ}

private theorem convex_measure_le_lem_934 {ϑ P d B : ℝ} (hP : 0 ≤ P) (val_fld_2606 : 1 ≤ ϑ * P) (hd : 0 ≤ d) (h : ϑ * d ≤ B) :
    d ≤ B * P := by nlinarith [mul_le_mul_of_nonneg_right h hP, mul_le_mul_of_nonneg_right val_fld_2606 hd]

private theorem convex_measure_le_lem_2656 {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20) (hb : b ^ 2 ≤ 12 * m + 1) :
    (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]

theorem convex_measure_prop_lem_1170 {π P τ ϑ R m : ℝ} {N : ℕ} {x wittSubspaceDef_1026 z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K} {χ h_poly_hyp_58 ξ : FilteredRingGrading L.S}
    (hν : CoreArithmeticNs48 ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (val_fld_2606 : 1 ≤ ϑ * P) (h_step_hyp_37434 : R ≤ P) (hτ : P * τ ≤ 1 / 20) (hN : 0 < N)
    (hκ : P ^ 2 ≤ N * τ ^ 2) (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : MatrixLinearNs1134 E) (hi : Indep E Z)
    (hx : ∀ i, ConvexMeasureConeNs14 (x i) ∧ ConvexMeasureConeNs2 E (x i) ∧ ConvexMeasureExactNs (wittSubspaceDef_1026 i) R ∧ dist (wittSubspaceDef_1026 i) (x i) ≤ τ) (n₀ : ConvexMeasureConeNs14 x₀) (f₀ : ConvexMeasureConeNs2 E x₀)
    (hz : ∀ i, ConvexMeasureConeNs2 Z (z i) ∧ ConvexMeasureExactNs (z i) R ∧ norm_integral_eq_of_measurable_lem (z i) ≤ m) (hχ : ConvexMeasureExactNs χ R) (fin : L.integralDef_50 χ ≠ ∞)
    (h_step_hyp_60714 : ϑ * (L.integralDef_50 χ).toReal ≤ 1) (sum_ne_zero_of_abs_lem : ∀ i, dist (L.artin_galois_eventually_lem_124 (ν i) χ) (x i) ≤ 3) (convex_measure_le_lem_3234 : dist (L.artin_galois_eventually_lem_124 c₀ χ) x₀ ≤ 3)
    (h₀ : L.ConvexMeasureNs24 ν ϑ z h_poly_hyp_58) (r₀ : ConvexMeasureExactNs h_poly_hyp_58 R) (h_step_hyp_11494 : ∀ c, ConvexMeasureConeNs2 Z (L.artin_galois_eventually_lem_124 c h_poly_hyp_58))
    (h : L.ConvexMeasureNs24 ν ϑ (fun i => wittSubspaceDef_1026 i ⊞₂ z i) ξ) (r : ConvexMeasureExactNs ξ (2 * R)) :
    dist (L.artin_galois_eventually_lem_124 c₀ ξ) (x₀ ⊞₂ L.artin_galois_eventually_lem_124 c₀ h_poly_hyp_58) ^ 2 ≤ 100 * (m + 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hP₀ : 0 ≤ P := by linarith
  have h_le_hyp_12898 : 0 ≤ ϑ := by nlinarith
  have h_step_hyp_15398 : 0 ≤ τ := dist_nonneg.trans (hx i₀).2.2.2
  have hτ₁ : τ ≤ 1 / 20 := by nlinarith
  have hm : 0 ≤ m := (convex_measure_eq_zero_lem_728 _).trans (hz i₀).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have wittSubspaceDef_942 : ∀ i, norm_integral_eq_of_measurable_lem (z i) ≤ P := fun i => ((hz i).2.1.abs_le_lem_2132 W.mass).1.trans h_step_hyp_37434
  have hR : 0 ≤ R := (convex_measure_eq_zero_lem_728 _).trans ((hz i₀).2.1.abs_le_lem_2132 W.mass).1
  have h_step_hyp_50986 : ∀ i, norm_integral_eq_of_measurable_lem (wittSubspaceDef_1026 i ⊞₂ z i) ≤ 2 * P := fun i => by
    linarith [convex_measure_le_lem_1508 (wittSubspaceDef_1026 i) (z i), ((hx i).2.2.1.abs_le_lem_2132 W.mass).1, wittSubspaceDef_942 i]
  have h_eq_hyp_5502 := convex_measure_le_lem_934 hP₀ val_fld_2606 ENNReal.toReal_nonneg h_step_hyp_60714
  have d₀ := convex_measure_le_lem_934 hP₀ val_fld_2606 ENNReal.toReal_nonneg (convex_measure_le_lem_22 h₀ h_le_hyp_12898 wittSubspaceDef_942).2
  have d := convex_measure_le_lem_934 hP₀ val_fld_2606 ENNReal.toReal_nonneg (convex_measure_le_lem_22 h h_le_hyp_12898 h_step_hyp_50986).2
  have drop : 2 * (π * (2 * R * ((L.integralDef_50 χ).toReal + (L.integralDef_50 h_poly_hyp_58).toReal))) ≤ (1 / 2) ^ 2 :=
    calc _ ≤ 2 * (π * (2 * P * (P ^ 3 + P ^ 3))) := by
          have : P ≤ P ^ 3 := le_self_pow₀ hP (by norm_num)
          gcongr <;> nlinarith
      _ ≤ 16 * π * 1 ^ 2 * P ^ 4 := by nlinarith [show 0 ≤ π * P ^ 4 by positivity]
      _ ≤ 16 * π * N ^ 2 * P ^ 4 := by gcongr
      _ ≤ (1 / 2) ^ 2 := by nlinarith
  have up := InjSurjStruct (β := 7 / 2) hν h_le_hyp_12898 hR (by norm_num) (fun i => (hz i).2.2) hχ fin (x := wittSubspaceDef_1026) (fun i => by
    linarith [dist_triangle_right (wittSubspaceDef_1026 i) (L.artin_galois_eventually_lem_124 (ν i) χ) (x i), (hx i).2.2.2, sum_ne_zero_of_abs_lem i]) h₀ r₀ (by norm_num) drop
  obtain ⟨ζ, h_step_hyp_41168, low⟩ := IsPolynomialRingsLePred L (κ := 3 * τ) (ε := τ) hν hπ h_le_hyp_12898 (by linarith) hE hi
    (fun i => ⟨(hx i).1, (hx i).2.1, (hx i).2.2.2⟩) (fun i => (hz i).1) h_step_hyp_50986 h r hN (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith) h_step_hyp_15398 <|
    calc _ ≤ 4 * π * N ^ 2 * (2 * P) * ((2 * P) ^ 2 / 2 * P) := by gcongr
      _ = 16 * π * N ^ 2 * P ^ 4 := by ring
      _ ≤ τ ^ 2 := hε
  have close : dist (χ ⊞₂ h_poly_hyp_58) ξ ^ 2 ≤ 8 * m + 20 := by
    have h₁ := h.2 _ (convex_measure_ne_lem_132 hχ r₀ fin h₀.1).1
    have h₂ := h₀.2 ζ h_step_hyp_41168
    nlinarith [sq_nonneg (dist ζ h_poly_hyp_58)]
  have fib := convex_measure_prop_lem_360 hν hR hχ fin r₀ h₀.1 (convex_measure_le_lem_3566 h₀ h_le_hyp_12898 fun i => (hz i).2.2) sum_ne_zero_of_abs_lem convex_measure_le_lem_3234
    (fun i => (convex_measure_eq_lem_500 _ _).trans (convex_measure_eq_zero_lem_192 hi (hx i).1 (hx i).2.1 (h_step_hyp_11494 _)))
    ((convex_measure_eq_lem_500 _ _).trans (convex_measure_eq_zero_lem_192 hi n₀ f₀ (h_step_hyp_11494 _))) drop
  refine le_trans (pow_le_pow_left₀ dist_nonneg ?_ 2) (convex_measure_le_lem_2656 hm close (fib.trans (by linarith)))
  have last : dist (L.artin_galois_eventually_lem_124 c₀ χ ⊞₂ L.artin_galois_eventually_lem_124 c₀ h_poly_hyp_58) (x₀ ⊞₂ L.artin_galois_eventually_lem_124 c₀ h_poly_hyp_58) ≤ 3 :=
    (convex_measure_eq_lem_7224 _ _ _ _).trans (by simpa using convex_measure_le_lem_3234)
  linarith [dist_triangle4 (L.artin_galois_eventually_lem_124 c₀ ξ) (L.artin_galois_eventually_lem_124 c₀ (χ ⊞₂ h_poly_hyp_58)) (L.artin_galois_eventually_lem_124 c₀ χ ⊞₂ L.artin_galois_eventually_lem_124 c₀ h_poly_hyp_58) (x₀ ⊞₂ L.artin_galois_eventually_lem_124 c₀ h_poly_hyp_58),
    L.convex_measure_iff_lem_216 c₀ ξ (χ ⊞₂ h_poly_hyp_58), dist_comm ξ (χ ⊞₂ h_poly_hyp_58)]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
