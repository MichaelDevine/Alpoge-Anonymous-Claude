module

public import Proofs.ConvexMeasure.ConvexMeasureNs1308SumsConvexMeasureLePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open CoreArithmeticNs3666
variable {K : Type} [Field K] [Infinite K] {W : ConvexMeasureNs210 K} [W.IsDense] {L : ConvexMeasureNs832 W.M W.mass}
  {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] {ν : ι → K} {E : towerBound → Γ} {Z : towerBound → Δ}


private theorem convex_measure_le_lem_934 {ϑ P d B : ℝ} (hP : 0 ≤ P) (val_fld_2606 : 1 ≤ ϑ * P) (hd : 0 ≤ d)
    (h : ϑ * d ≤ B) : d ≤ B * P :=
  (le_mul_of_one_le_right hd val_fld_2606).trans (by nlinarith)
private theorem convex_measure_le_lem_2656 {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20)
    (hb : b ^ 2 ≤ 12 * m + 1) : (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]
theorem convex_measure_prop_lem_1170 {π P τ ϑ R m : ℝ} {N : ℕ} {x wittSubspaceDef_1026 z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K}
    {χ h_poly_hyp_58 ξ : FilteredRingGrading L.S} (hν : CoreArithmeticNs48 ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (val_fld_2606 : 1 ≤ ϑ * P) (h_step_hyp_37434 : R ≤ P)
    (hτ : P * τ ≤ 1 / 20) (hN : 0 < N) (hκ : P ^ 2 ≤ N * τ ^ 2)
    (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : MatrixLinearNs1134 E) (hi : Indep E Z)
    (hx : ∀ i, ConvexMeasureConeNs14 (x i) ∧ ConvexMeasureConeNs2 E (x i) ∧ ConvexMeasureExactNs (wittSubspaceDef_1026 i) R ∧ dist (wittSubspaceDef_1026 i) (x i) ≤ τ) (n₀ : ConvexMeasureConeNs14 x₀)
    (f₀ : ConvexMeasureConeNs2 E x₀) (hz : ∀ i, ConvexMeasureConeNs2 Z (z i) ∧ ConvexMeasureExactNs (z i) R ∧ norm_integral_eq_of_measurable_lem (z i) ≤ m) (hχ : ConvexMeasureExactNs χ R)
    (fin : L.integralDef_50 χ ≠ ∞) (h_step_hyp_60714 : ϑ * (L.integralDef_50 χ).toReal ≤ 1)
    (sum_ne_zero_of_abs_lem : ∀ i, dist (L.artin_galois_eventually_lem_124 (ν i) χ) (x i) ≤ 3) (convex_measure_le_lem_3234 : dist (L.artin_galois_eventually_lem_124 c₀ χ) x₀ ≤ 3)
    (h₀ : L.ConvexMeasureNs24 ν ϑ z h_poly_hyp_58) (r₀ : ConvexMeasureExactNs h_poly_hyp_58 R)
    (h_step_hyp_11494 : ∀ c, ConvexMeasureConeNs2 Z (L.artin_galois_eventually_lem_124 c h_poly_hyp_58)) (h : L.ConvexMeasureNs24 ν ϑ (fun i => wittSubspaceDef_1026 i ⊞₂ z i) ξ)
    (r : ConvexMeasureExactNs ξ (2 * R)) :
    dist (L.artin_galois_eventually_lem_124 c₀ ξ) (x₀ ⊞₂ L.artin_galois_eventually_lem_124 c₀ h_poly_hyp_58) ^ 2 ≤ 100 * (m + 1) := by
  have hP₀ : 0 < P := by linarith
  have h_le_hyp_12898 : 0 ≤ ϑ := by by_contra! c; nlinarith
  have hR : 0 ≤ R := hχ.convex_measure_le_lem_52 L.prop_fld_610
  have h_step_hyp_15398 : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2.2
  have hm : 0 ≤ m := (convex_measure_eq_zero_lem_728 _).trans (hz (Classical.arbitrary ι)).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hτ₁ : τ ≤ 1 / 20 := by linarith [le_mul_of_one_le_left h_step_hyp_15398 hP]
  have nz : ∀ i, norm_integral_eq_of_measurable_lem (z i) ≤ P := fun i => (((hz i).2.1.abs_le_lem_2132 W.mass).1).trans h_step_hyp_37434
  have hA : ∀ i, norm_integral_eq_of_measurable_lem (wittSubspaceDef_1026 i ⊞₂ z i) ≤ 2 * P := fun i => (convex_measure_le_lem_1508 _ _).trans <| by
    linarith [(((hx i).2.2.1.abs_le_lem_2132 W.mass).1).trans h_step_hyp_37434, nz i]
  have h_eq_hyp_5502 := convex_measure_le_lem_934 hP₀.le val_fld_2606 ENNReal.toReal_nonneg h_step_hyp_60714
  have d₀ := convex_measure_le_lem_934 hP₀.le val_fld_2606 ENNReal.toReal_nonneg (convex_measure_le_lem_22 h₀ h_le_hyp_12898 nz).2
  have d := convex_measure_le_lem_934 hP₀.le val_fld_2606 ENNReal.toReal_nonneg (convex_measure_le_lem_22 h h_le_hyp_12898 hA).2
  have h_le_hyp_2010 : 2 * R ≤ 2 * P := by linarith
  have hε' : 2 * (π * (2 * R * ((L.integralDef_50 χ).toReal + (L.integralDef_50 h_poly_hyp_58).toReal))) ≤ τ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul h_le_hyp_2010 (add_le_add h_eq_hyp_5502 d₀) (by positivity)
      (by positivity)) hπ,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP (by norm_num : 2 ≤ 4)) hπ,
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hN₁ (n := 2)) :
        P ^ 4 ≤ N ^ 2 * P ^ 4) hπ, mul_nonneg hπ (sq_nonneg ((N : ℝ) * P ^ 2))]
  have core_arithmetic_le_lem_4224 : ∀ i, dist (wittSubspaceDef_1026 i) (L.artin_galois_eventually_lem_124 (ν i) χ) ≤ 3 + τ := fun i => by
    linarith [dist_triangle (wittSubspaceDef_1026 i) (x i) (L.artin_galois_eventually_lem_124 (ν i) χ), (hx i).2.2.2,
      dist_comm (x i) (L.artin_galois_eventually_lem_124 (ν i) χ), sum_ne_zero_of_abs_lem i]
  have up := InjSurjStruct hν h_le_hyp_12898 hR (by linarith) (fun i => (hz i).2.2) hχ fin core_arithmetic_le_lem_4224 h₀ r₀ h_step_hyp_15398 hε'
  have hκ' : (2 * P + τ) ^ 2 / N ≤ (3 * τ) ^ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hN)]
    linarith [pow_le_pow_left₀ (by linarith) (by linarith : 2 * P + τ ≤ 3 * P) 2]
  obtain ⟨ζ, h_step_hyp_41168, low⟩ := IsPolynomialRingsLePred L hν hπ h_le_hyp_12898 (by linarith) hE hi (fun i => ⟨(hx i).1, (hx i).2.1,
    (hx i).2.2.2⟩) (fun i => (hz i).1) hA h r hN (by linarith) hκ' h_step_hyp_15398 <| by
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul h_le_hyp_2010 d ENNReal.toReal_nonneg (by positivity))
        (mul_nonneg (mul_nonneg (by norm_num) hπ) (sq_nonneg (N : ℝ)) : 0 ≤ 4 * π * N ^ 2)]
  have hτ₂ := mul_le_mul_of_nonneg_left hτ₁ h_step_hyp_15398
  have log_eventually_lem_8 : dist (χ ⊞₂ h_poly_hyp_58) ξ ^ 2 ≤ 8 * m + 20 := by
    linarith [sq_nonneg (dist ζ h_poly_hyp_58), h.2 _ (convex_measure_ne_lem_132 hχ r₀ fin h₀.1).1, h₀.2 ζ h_step_hyp_41168,
      mul_le_mul_of_nonneg_left hτ₁ hm]
  have a := pow_le_pow_left₀ dist_nonneg ((L.convex_measure_iff_lem_216 c₀ ξ (χ ⊞₂ h_poly_hyp_58)).trans_eq (dist_comm _ _)) 2
  have matrix_linear_eq_zero_lem_1342 : ∀ {y u : W.M.F}, ConvexMeasureConeNs14 y → ConvexMeasureConeNs2 E y → ConvexMeasureConeNs2 Z u → tensorLiouvilleDef_126 u y = 0 := fun hy polynomial_rings_eq_lem_7266 matrixLinearDef_580 => by
    rw [convex_measure_eq_lem_500]
    simpa using (convex_measure_eq_lem_7626 hi hy (fun p _ => (convex_measure_eq_zero_lem_578 p).le) (by simpa using hy) polynomial_rings_eq_lem_7266
      (closed_abs_eq_lem_2 E).1.zero (closed_abs_eq_lem_2 Z).1.zero matrixLinearDef_580).2.1
  have b := convex_measure_prop_lem_360 hν hR hχ fin r₀ h₀.1 (convex_measure_le_lem_3566 h₀ h_le_hyp_12898 fun i => (hz i).2.2) sum_ne_zero_of_abs_lem convex_measure_le_lem_3234
    (fun i => matrix_linear_eq_zero_lem_1342 (hx i).1 (hx i).2.1 (h_step_hyp_11494 _)) (matrix_linear_eq_zero_lem_1342 n₀ f₀ (h_step_hyp_11494 _)) hε'
  have c := convex_measure_eq_lem_7224 (L.artin_galois_eventually_lem_124 c₀ χ) (L.artin_galois_eventually_lem_124 c₀ h_poly_hyp_58) x₀ (L.artin_galois_eventually_lem_124 c₀ h_poly_hyp_58)
  rw [dist_self, add_zero] at c
  have det_eq_lem_342 := dist_triangle4 (L.artin_galois_eventually_lem_124 c₀ ξ) (L.artin_galois_eventually_lem_124 c₀ (χ ⊞₂ h_poly_hyp_58)) (L.artin_galois_eventually_lem_124 c₀ χ ⊞₂ L.artin_galois_eventually_lem_124 c₀ h_poly_hyp_58)
    (x₀ ⊞₂ L.artin_galois_eventually_lem_124 c₀ h_poly_hyp_58)
  exact (pow_le_pow_left₀ dist_nonneg (by linarith) 2).trans (convex_measure_le_lem_2656 hm (a.trans log_eventually_lem_8)
    (b.trans (by linarith)))
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
