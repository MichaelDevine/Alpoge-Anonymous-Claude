module

public import Proofs.ConvexMeasure.MatrixLinearNs370DataInj48

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (mvpoly_poly_eq_lem_14)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (log_card_sum_le_lem_82 abs_le_lem_1736 convex_measure_eventually_lem_106 convex_measure_le_lem_2242 convex_measure_exists_lem_290 convex_measure_exists_lem_168)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_1878 discr_measurable_eq_lem)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Sc
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Sc (IsConvexMeasureLePred)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Sc
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Lift
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
theorem log_eq_lem_14 : H (IsPrimeLePred116 B.I) = Real.log q + Real.log q' := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  have u := B.deriv_norm_eventually_lem h h'
  have e : H (IsPrimeLePred116 B.I) = H (mvpoly_poly_eq_lem_28 B.X B.Y) :=
    le_antisymm (log_card_sum_le_lem_82 u.1 (B.combinatorics_graph_eq_lem_6060 h h').2) (log_card_sum_le_lem_82 (discr_measurable_eq_lem _).1 (B.combinatorics_graph_eq_lem_6060 h h').1)
  rw [e, u.H, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense]
theorem convex_measure_eq_lem_5104 (hp : 7 ≤ p) (θ : ℝ≥0) {z : W.M.F} (hz : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z) : IsZmodLePred10 θ B z =
    absDef_484 (IsPrimeLePred116 B.I) (IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) (fun v => B.g (convexMeasureDef_106 v) • z) 6 ⊞₂ θ • convexMeasureDef_424 W B.I) := by
  have fix : ∀ v, ConvexMeasureConeNs2 (IsPrimeLePred116 B.I) (B.g (convexMeasureDef_106 v) • z) := fun v => (hz.smul _).mono fun ω ω' e => by
    obtain ⟨ex, mvpolyPolyMvpolyDef_202⟩ := Prod.ext_iff.1 ((B.combinatorics_graph_eq_lem_6060 h h').1 ω ω' e)
    change (convex_measure_eq_lem_1760 _ B.X ω, convex_measure_eq_lem_1760 _ B.Y ω) = (convex_measure_eq_lem_1760 _ B.X ω', convex_measure_eq_lem_1760 _ B.Y ω')
    rw [B.mvpolyPolyDef_502, B.mvpolyPolyDef_312]
    simp only [mvpolyPolyDef_12, core_arithmetic_iff_lem_206, show artinGaloisDef_50 q B.val_fld_4726 ω = _ from ex, show artinGaloisDef_50 q' B.val_fld_2586 ω = _ from mvpolyPolyMvpolyDef_202]
  rw [IsZmodLePred10, abs_le_lem_1736 (B := WittSubspaceNs122.core_arithmetic_le_lem_6 B.I) (convex_measure_iff_lem_304 _) (convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) fix 6), WittSubspaceNs122.mvpoly_poly_eq_lem_14, WittSubspaceNs122.core_arithmetic_le_lem_6,
    one_smul]

end Shadow

theorem convex_measure_le_lem_3418 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ : Type} (Z : towerBound → Γ) (u : W.M.F) :
    norm_integral_eq_of_measurable_lem (absDef_484 Z u) ≤ norm_integral_eq_of_measurable_lem u := by
  have cc := (closed_abs_eq_lem_2 (X := W.M.F) Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2
  have z0 : absDef_484 Z (0 : W.M.F) = 0 := CoreArithmeticNs176.convex_measure_mem_lem_500 cc fun g _ => convex_measure_eq_zero_lem_972 g
  have := (CoreArithmeticNs176.convex_measure_exists_lem_332 cc).dist_le_mul u 0
  rw [NNReal.coe_one, one_mul] at this
  change dist (absDef_484 Z u) (absDef_484 Z 0) ≤ dist u 0 at this
  simpa [norm_integral_eq_of_measurable_lem, z0] using this

theorem convex_measure_le_lem_2680 {s : Sc} (h : 0 ≤ s.lam) : (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ s.IsConvexMeasureLePred := by unfold Sc.IsConvexMeasureLePred; positivity
  rw [convexMeasureDef_858, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by linarith)

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {C₀ : ℕ}

theorem convex_measure_prop_of_sum_lem_22 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset CombinatoricsGraphNs16) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) →
    R ≤ s.lam ^ c → D ≤ s.J → H (IsPrimeLePred116 I) ≤ s.t ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * s.t ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      norm_integral_eq_of_measurable_lem w ≤ ∑ v, norm_integral_eq_of_measurable_lem (y v) + 2 * s.lam * √(H (IsPrimeLePred116 I)) + 8 ∧
      ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.primeDef_126 p.1 w) (IsConvexMeasureExistsPred82 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (convexMeasureDef_106 v : ℤ)) yb 6 ⊞₂
          θ • convexMeasureDef_424 (A.res p.1) I) ≤ ∑ v, dist (A.primeDef_126 p.1 (y v)) (yb v) + 15 := by
  obtain ⟨C₁, complex_analytic_ne_zero_lem_6⟩ := sum_eventually_lem_10 hA h₀ (c + 1)
  obtain ⟨C₂, neg⟩ := convex_measure_exists_lem_290 hA (c + 2)
  obtain ⟨C₃, box⟩ := convex_measure_le_lem_2242 hA h₀ (c + 4)
  refine ⟨C₁ + C₂ + C₃ + 5, ?_⟩
  filter_upwards [complex_analytic_ne_zero_lem_6, neg, box, convex_measure_le_lem_2518, convex_measure_eventually_lem_46 18, convex_measure_le_lem_3066 2 (C₁ + C₂ + 1), convex_measure_eventually_lem_106 2 0 c,
    convex_measure_eventually_lem_106 2 1 c, convex_measure_lt_lem_288] with s complex_analytic_ne_zero_lem_6 neg box ⟨t2, IsMatrixLinearExistsPred212, h_log_hyp_242⟩ h_le_hyp_2514 idealDef_86 ti1 ti2 ⟨_, _, tpos, h_step_hyp_62442⟩
    y R D I θ hy hR hD hH hθ
  replace ti1 : 2 * s.convexMeasureDef_126 (c + 1) ≤ s.convexMeasureDef_126 c := by simpa using ti1
  replace ti2 : 2 * s.lam * s.convexMeasureDef_126 (c + 2) ≤ s.convexMeasureDef_126 c := by simpa using ti2
  have tensorPower : ∀ a b, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun a b => pow_le_pow_right₀ (by linarith)
  have witt_subspace_le_of_fin_place_ideal_lem_2 : s.convexMeasureDef_126 c ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have lc := tensorPower 0 c c.zero_le
  have core_arithmetic_exists_lem_50 : (0 : ℝ) ≤ θ := θ.2
  have h_eq_hyp_6220 : (θ : ℝ) * s.t ^ 2 ≤ 2 * s.lam * s.t ^ 2 := by gcongr
  have core_arithmetic_le_lem_2090 : 2 * s.lam * s.t ^ 2 ≤ s.lam ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) IsMatrixLinearExistsPred212 2) (by positivity :
      (0 : ℝ) ≤ 2 * s.lam), mul_le_mul_of_nonneg_right h_le_hyp_2514 (by positivity : (0 : ℝ) ≤ s.lam ^ 3)]
  have h_le_hyp_9982 : 18 ≤ s.lam ^ 4 := h_le_hyp_2514.trans (le_self_pow₀ (by linarith) (by norm_num))
  have IsComplexAnalyticMemPred12 : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul h_log_hyp_242 h_log_hyp_242 (by linarith) (by linarith)]
  obtain ⟨w₁, r₁, n₁, m₁⟩ := complex_analytic_ne_zero_lem_6 y R D hy (hR.trans (tensorPower _ _ (by omega))) hD
  obtain ⟨w₂, r₂, d₂⟩ := neg I hH
  have h_card_le_hyp_314 : (θ : ℝ) * s.lam ^ C₂ ≤ 2 * s.lam ^ (C₂ + 1) := by
    rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < s.lam) C₂]
  obtain ⟨w, r, abs_lt_lem_58, m⟩ := box w₁ (θ • w₂) _ _ _ _ r₁ (r₂.smul hA θ)
    (by rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_9982 (by linarith : 0 ≤ s.lam ^ c)])
    (by rw [pow_add]; nlinarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ s.lam ^ 4) lc])
    (by nlinarith [tensorPower C₁ (C₁ + C₂ + 1) (by omega)])
    (by nlinarith [tensorPower (C₂ + 1) (C₁ + C₂ + 1) (by omega)])
  have nn : norm_integral_eq_of_measurable_lem (convexMeasureDef_424 A.toConvexMeasureNs210 I) = √(H (IsPrimeLePred116 I)) := by
    rw [← (convex_measure_eq_lem_1878 (W := A.toConvexMeasureNs210) I).2, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
  have nb := dist_triangle_left (w₁ ⊞₂ θ • w₂) 0 w₁
  have n₂ := dist_triangle w₂ (convexMeasureDef_424 A.toConvexMeasureNs210 I) 0
  have n₀ := dist_triangle w (w₁ ⊞₂ θ • w₂) 0
  rw [convex_measure_le_lem_3588] at nb
  change norm_integral_eq_of_measurable_lem _ ≤ norm_integral_eq_of_measurable_lem (θ • w₂) + norm_integral_eq_of_measurable_lem _ at nb
  change norm_integral_eq_of_measurable_lem w₂ ≤ _ + norm_integral_eq_of_measurable_lem _ at n₂
  change norm_integral_eq_of_measurable_lem w ≤ _ + norm_integral_eq_of_measurable_lem _ at n₀
  rw [convex_measure_eq_lem_6884] at nb
  have e2 := mul_le_mul_of_nonneg_right hθ (tpos (c + 2)).le
  have matrix_linear_lt_lem_352 : s.convexMeasureDef_126 (c + 4) ≤ s.convexMeasureDef_126 (c + 1) := h_step_hyp_62442 (by omega)
  refine ⟨w, r.mono (by linarith) ?_, ?_, (m₁.core_arithmetic_eq_lem_264 m).mono (by linarith) fun p ⟨h1, h2⟩ yb => ?_⟩
  · rw [show C₁ + C₂ + C₃ + 5 = C₁ + C₂ + C₃ + 1 + 4 by omega, pow_add]
    linarith [mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ s.lam ^ 4)
      (by positivity : (0 : ℝ) ≤ s.lam ^ (C₁ + C₂ + C₃ + 1)),
      tensorPower C₁ (C₁ + C₂ + C₃ + 1) (by omega), tensorPower (C₂ + 1) (C₁ + C₂ + C₃ + 1) (by omega),
      tensorPower C₃ (C₁ + C₂ + C₃ + 1) (by omega)]
  · have h_step_hyp_33116 := mul_le_mul_of_nonneg_left (n₂.trans (add_le_add d₂ nn.le)) core_arithmetic_exists_lem_50
    rw [mul_add] at h_step_hyp_33116
    linarith [mul_le_mul_of_nonneg_right hθ (Real.sqrt_nonneg (H (IsPrimeLePred116 I)))]
  · have e1 : dist (A.primeDef_126 p.1 (θ • w₂)) (θ • convexMeasureDef_424 (A.res p.1) I) ≤ θ * s.convexMeasureDef_126 (c + 2) := by
      rw [MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, ← convex_measure_exists_lem_168]
      exact mul_le_mul_of_nonneg_left ((convex_measure_le_lem_2554 _ _ _).trans d₂) core_arithmetic_exists_lem_50
    have k := add_le_add (h1 yb) e1
    refine (dist_triangle _ _ _).trans ((add_le_add h2 (convex_measure_eq_lem_7224 _ _ _ _)).trans ?_)
    linarith only [k, matrix_linear_lt_lem_352, ti1, ti2, e2, witt_subspace_le_of_fin_place_ideal_lem_2]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Lift
