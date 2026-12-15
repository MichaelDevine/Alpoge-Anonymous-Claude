module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SubmoduleLe94
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure404
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLe1542
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableSumMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree.ConvexMeasureNs1246 AnalyticZeroFree.Cone.Order

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : towerBound → ZMod (p ^ n)}

private theorem convex_measure_dvd_of_zmod_lem_2 (hn : 0 < n) (x y : ZMod (p ^ n)) : zmodZmodDef_58 p 0 (x * y) = zmodZmodDef_58 p 0 x * zmodZmodDef_58 p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [bij_zmod_eq_lem_6, ZMod.natCast_val]
  exact ZMod.cast_mul hd x y

private theorem convex_measure_dvd_of_zmod_lem (hn : 0 < n) (x y : ZMod (p ^ n)) : zmodZmodDef_58 p 0 (x + y) = zmodZmodDef_58 p 0 x + zmodZmodDef_58 p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [bij_zmod_eq_lem_6, ZMod.natCast_val]
  exact ZMod.cast_add hd x y

private theorem convex_measure_dvd_of_zmod_lem_4 (hn : 0 < n) (x y : ZMod (p ^ n)) : zmodZmodDef_58 p 0 (x - y) = zmodZmodDef_58 p 0 x - zmodZmodDef_58 p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [bij_zmod_eq_lem_6, ZMod.natCast_val]
  exact ZMod.cast_sub hd x y

private theorem convex_measure_ne_zero_of_zmod_lem (hn : 0 < n) {x : ZMod (p ^ n)} (hx : IsUnit x) : zmodZmodDef_58 p 0 x ≠ 0 := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  obtain ⟨u, rfl⟩ := hx
  intro h
  have h1 := convex_measure_dvd_of_zmod_lem_2 hn (u : ZMod (p ^ n)) (↑u⁻¹)
  rw [Units.mul_inv, h, zero_mul, bij_zmod_eq_lem_6, ZMod.natCast_val, ZMod.cast_one hd] at h1
  exact one_ne_zero h1

private theorem sum_zmod_eq_lem_50 {X Y : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) {α β γ δ : ZMod (p ^ n)}
    (hd : IsUnit (α * δ - β * γ)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => α * X ω + β * Y ω) (fun ω => γ * X ω + δ * Y ω)) := by
  obtain ⟨u, hu⟩ := hd
  refine MatrixLinearNs1134.convex_measure_eq_lem_3554 h fun ω ω' => ?_
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have e1 : (α * δ - β * γ) * X ω = (α * δ - β * γ) * X ω' := by linear_combination δ * h1 - β * h2
    have e2 : (α * δ - β * γ) * Y ω = (α * δ - β * γ) * Y ω' := by linear_combination α * h2 - γ * h1
    rw [← hu] at e1 e2
    exact ⟨(Units.mul_right_inj u).1 e1, (Units.mul_right_inj u).1 e2⟩

private theorem matrix_linear_eq_of_zmod_lem_106 {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂]) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂])) := by
  obtain ⟨α, β, γ, δ, hL, hL', diff_det_eq_of_matrix_lem_6⟩ := zmod_eq_of_matrix_det_lem g hg E₁ E₂ (0 : ZMod p)
  have h := sum_zmod_eq_lem_50 (matrix_linear_prop_of_zmod_lem_22 (p := p) hE (0 : ZMod p)).1 diff_det_eq_of_matrix_lem_6
  rw [show matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂] = _ from funext hL, show matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂] = _ from funext hL']
  exact h

private theorem matrix_linear_eq_lem_12658 (hn : 0 < n) {x y : ℕ → ℝ → ℝ≥0} (hx : ConvexMeasureNs1910 n x) (hy : ConvexMeasureNs1910 n y)
    (hyx : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, y i μ ≤ x i μ) (hb : ConvexMeasureNs1910 n b) (he : ConvexMeasureNs1910 n e)
    (h_step_hyp_48370 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, e i μ ≤ b i μ) {E₁ E₂ : towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    {w : OnePoint (ZMod p)} (hw : ¬ ConvexMeasureNs2250 E₁ E₂ w (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂]) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂])) :
    tensorLiouvilleDef_126 (primeZmodDef_20 S n x (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂]) ⊞₂ primeZmodDef_20 S n y (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂])) (zmodDef_164 S n b e E₁ E₂ w) =
      matrixMatrixDef_4 p n x e + matrixMatrixDef_4 p n y b := by
  obtain ⟨α, β, γ, δ, hL, hL', diff_det_eq_of_matrix_lem_6⟩ := zmod_eq_of_matrix_det_lem g hg E₁ E₂ w
  have hβ : IsUnit β := by
    apply prime_eq_of_zmod_lem
    intro h0
    apply hw
    have hα : zmodZmodDef_58 p 0 α ≠ 0 := by
      intro hα0
      apply convex_measure_ne_zero_of_zmod_lem hn diff_det_eq_of_matrix_lem_6
      rw [convex_measure_dvd_of_zmod_lem_4 hn, convex_measure_dvd_of_zmod_lem_2 hn, convex_measure_dvd_of_zmod_lem_2 hn, hα0, h0]
      simp
    refine ⟨g, hg, rfl, rfl, Units.mk0 _ hα, fun ω => ?_⟩
    rw [hL ω, convex_measure_dvd_of_zmod_lem hn, convex_measure_dvd_of_zmod_lem_2 hn, convex_measure_dvd_of_zmod_lem_2 hn, h0, zero_mul, add_zero, Units.val_mk0]
  set X := absZmodDef_14 E₁ E₂ w with hX
  set Y := absZmodDef_26 E₁ E₂ w with hY
  have hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y) := (matrix_linear_prop_of_zmod_lem_22 hE w).1
  obtain ⟨Δ, hΔ⟩ := diff_det_eq_of_matrix_lem_6
  rw [show matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂] = _ from funext hL, show matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂] = _ from funext hL']
  set Λ : towerBound → ZMod (p ^ n) := fun ω => α * X ω + β * Y ω with hΛ
  set Λ' : towerBound → ZMod (p ^ n) := fun ω => γ * X ω + δ * Y ω with h_eq_hyp_8132
  have h_le_hyp_9506 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Λ) := by
    have h := sum_zmod_eq_lem_50 hXY (α := 1) (β := 0) (γ := α) (δ := β) (by rw [one_mul, zero_mul, sub_zero]; exact hβ)
    have hXe : (fun ω => (1 : ZMod (p ^ n)) * X ω + 0 * Y ω) = X := by funext ω; ring
    rw [hXe] at h
    exact h
  have h_step_hyp_5166 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Λ' Λ) := by
    refine sum_zmod_eq_lem_50 hXY ?_
    have h : γ * β - δ * α = -(α * δ - β * γ) := by ring
    rw [h, ← hΔ]
    exact (Units.isUnit Δ).neg
  have hβ' : IsUnit (-(β * ↑Δ⁻¹)) := (hβ.mul (Units.isUnit _)).neg
  have h_step_hyp_62514 : (fun ω => (hβ'.unit : ZMod (p ^ n)) * Λ' ω +
      (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * (δ * ↑Δ⁻¹) * Λ ω) = X := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, Λ, Λ']
    have h_eq_hyp_6068 : (↑Δ⁻¹ : ZMod (p ^ n)) * (α * δ - β * γ) = 1 := by rw [← hΔ]; exact Δ.inv_mul
    linear_combination (X ω) * h_eq_hyp_6068
  have s1 := zmod_eq_lem_432 S hy hx 0 (fun m μ hμ => by simpa using hyx m μ hμ) hβ'.unit (δ * ↑Δ⁻¹) h_step_hyp_5166
  rw [h_step_hyp_62514] at s1
  have h_zmod_eq_hyp_2 : (fun ω => (hβ.unit : ZMod (p ^ n)) * Y ω + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * α * X ω) = Λ := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, Λ]
    ring
  have s2 := zmod_eq_lem_432 S he hb 0 (fun m μ hμ => by simpa using h_step_hyp_48370 m μ hμ) hβ.unit α hXY.swap
  rw [h_zmod_eq_hyp_2] at s2
  have matrixLinearDef_1242 : zmodDef_164 S n b e E₁ E₂ w = primeZmodDef_20 S n e Λ ⊞₂ primeZmodDef_20 S n b X := by
    show primeZmodDef_20 S n b X ⊞₂ primeZmodDef_20 S n e Y = _
    rw [convex_measure_eq_lem_5090, s2]
  rw [matrixLinearDef_1242, convex_measure_eq_lem_5090 (primeZmodDef_20 S n x Λ) (primeZmodDef_20 S n y Λ'), ← s1, convex_measure_eq_lem_5090 (primeZmodDef_20 S n y X)]
  have hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Λ X) := h_le_hyp_9506.swap
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {Z : towerBound → ZMod (p ^ n)}, ConvexMeasureNs1910 n d → MatrixLinearNs1134 Z →
      ConvexMeasureConeNs14 (primeZmodDef_20 S n d Z) ∧ ConvexMeasureConeNs2 Z (primeZmodDef_20 S n d Z) := fun hd IsConvexMeasureExistsPred82 => (S.abs_prop_lem_10 IsConvexMeasureExistsPred82).2 _ (abs_mem_lem_258 S hd)
  have hxe : ConvexMeasureConeNs14 (primeZmodDef_20 S n x Λ ⊞₂ primeZmodDef_20 S n e Λ) :=
    ((S.abs_prop_lem_10 hU.computable_eq_lem_10).2 _ (Cone.box (abs_mem_lem_258 S hx) (abs_mem_lem_258 S he))).1
  rw [(convex_measure_eq_lem_7626 hU.mvpoly_poly_val_le_lem (fix hx hU.computable_eq_lem_10).1 (fix he hU.computable_eq_lem_10).1 hxe (fix hx hU.computable_eq_lem_10).2 (fix he hU.computable_eq_lem_10).2
    (fix hy hU.snd).2 (fix hb hU.snd).2).2.1, convex_measure_eq_lem_6076 S hx he hU.computable_eq_lem_10, convex_measure_eq_lem_6076 S hy hb hU.snd]

omit [W.IsDense] in
private theorem convex_measure_eq_zero_of_zmod_lem_30 (d : ℕ → ℝ → ℝ≥0) (F : towerBound → ZMod (p ^ 0)) : primeZmodDef_20 S 0 d F = 0 := by
  simp [primeZmodDef_20, core_arithmetic_prop_lem_1546]

private theorem sum_mem_lem_258 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (hb : ConvexMeasureNs1910 n b) (he : ConvexMeasureNs1910 n e)
    (h_step_hyp_48370 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, e i μ ≤ b i μ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (matrixMatrixDef_4 p n (IsPrimeZmodLtPred4 (max j j') (convexMeasureDef_658 p a c j j')) e + matrixMatrixDef_4 p n (IsPrimeZmodLtPred4 (min j j') (convexMeasureDef_658 p a c j j')) b) =
      matrixMatrixDef_4 p n (a + c) e + ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b m - e m)) := by
  exact convex_measure_prop_of_sum_lem_44 ha hc hb he h_step_hyp_48370 (fun i μ => sum_lt_lem_178 ha hc i μ) (fun i μ => sum_lt_lem_156 ha hc i μ)
    (fun i μ => sum_lt_lem_2 ha hc i μ)

private theorem convex_measure_prop_of_measurable_card_lem_22 {x y : ℕ → ℝ → ℝ≥0} (hx : ConvexMeasureNs1910 n x) (hy : ConvexMeasureNs1910 n y)
    (hyx : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, y i μ ≤ x i μ) (hb : ConvexMeasureNs1910 n b) (he : ConvexMeasureNs1910 n e)
    (hint : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    (w : OnePoint (ZMod p)) :
    matrixMatrixDef_4 p n x e + matrixMatrixDef_4 p n y b ≤
      tensorLiouvilleDef_126 (primeZmodDef_20 S n x (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂]) ⊞₂ primeZmodDef_20 S n y (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂])) (zmodDef_164 S n b e E₁ E₂ w) := by
  have h_step_hyp_48370 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [matrixMatrixDef_4, Finset.range_zero, Finset.sum_empty, add_zero, zmodDef_164, convexMeasureDef_462]
    rw [convex_measure_eq_zero_of_zmod_lem_30 S, convex_measure_eq_zero_of_zmod_lem_30 S, convex_measure_eq_zero_of_zmod_lem_30 S, convex_measure_eq_zero_of_zmod_lem_30 S, convex_measure_eq_lem_2438]
    simp
  by_cases hF : ConvexMeasureNs2250 E₁ E₂ w (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂]) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂])
  · rw [convex_measure_eq_of_zmod_lem_466 S hb he hint hE hF]
    have hU := matrix_linear_eq_of_zmod_lem_106 hE g hg
    have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {Z : towerBound → ZMod (p ^ n)}, ConvexMeasureNs1910 n d → MatrixLinearNs1134 Z →
        ConvexMeasureConeNs14 (primeZmodDef_20 S n d Z) ∧ ConvexMeasureConeNs2 Z (primeZmodDef_20 S n d Z) := fun hd IsConvexMeasureExistsPred82 => (S.abs_prop_lem_10 IsConvexMeasureExistsPred82).2 _ (abs_mem_lem_258 S hd)
    have hxb : ConvexMeasureConeNs14 (primeZmodDef_20 S n x (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂]) ⊞₂ primeZmodDef_20 S n b (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂])) :=
      ((S.abs_prop_lem_10 hU.computable_eq_lem_10).2 _ (Cone.box (abs_mem_lem_258 S hx) (abs_mem_lem_258 S hb))).1
    rw [(convex_measure_eq_lem_7626 hU.mvpoly_poly_val_le_lem (fix hx hU.computable_eq_lem_10).1 (fix hb hU.computable_eq_lem_10).1 hxb (fix hx hU.computable_eq_lem_10).2 (fix hb hU.computable_eq_lem_10).2
      (fix hy hU.snd).2 (fix he hU.snd).2).2.1, convex_measure_eq_lem_6076 S hx hb hU.computable_eq_lem_10, convex_measure_eq_lem_6076 S hy he hU.snd]
    exact convex_measure_le_lem_3176 hx hy hb he hyx h_step_hyp_48370
  · exact (matrix_linear_eq_lem_12658 S hn hx hy hyx hb he h_step_hyp_48370 hE g hg hF).ge

private theorem convex_measure_eq_of_zmod_lem_650 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    (core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun j => core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun j' => S.G (convexMeasureDef_658 p a c j j') n j E) =
      primeZmodDef_20 S n a E := by
  have hγ : ∀ j j', CombinatoricsGraphNs812 p (convexMeasureDef_658 p a c j j') := convex_measure_eq_lem_3150 ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), CombinatoricsGraphNs812 p γ → l ≤ n → ∀ E : towerBound → ZMod (p ^ n),
      Cone (S.complex_analytic_eq_lem_98 n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  have hK := (S.abs_prop_lem_10 hE).1
  rw [combinatorics_graph_eq_lem_1084 hK (g := fun j => core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun j' => S.G (convexMeasureDef_658 p a c j j') n j E) n
    fun j hj => core_arithmetic_mem_lem_690 hK fun j' _ => gen _ _ (hγ _ _) hj E]
  rw [ConvexMeasureNs878.convex_measure_eq_zero_lem_176 (s := Finset.range (n + 1)) (u := fun j' => S.G (convexMeasureDef_658 p a c 0 j') n 0 E)
    fun j' _ => S.convex_measure_eq_zero_lem_32 (hγ _ _) hE, convex_measure_eq_lem_2438]
  unfold primeZmodDef_20
  refine MatrixLinearNs370.convex_measure_eq_lem_5068 fun m hm => ?_
  simp only [Finset.mem_range] at hm
  rw [sum_mem_lem_664 ha hc m, S.sum_mem_lem_454 (fun j' _ => hγ _ _) (by omega) hE]

private theorem convex_measure_eq_of_zmod_lem_242 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    (core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun j => core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun j' => S.G (convexMeasureDef_658 p a c j j') n j' E) =
      primeZmodDef_20 S n c E := by
  have hγ : ∀ j j', CombinatoricsGraphNs812 p (convexMeasureDef_658 p a c j j') := convex_measure_eq_lem_3150 ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), CombinatoricsGraphNs812 p γ → l ≤ n → ∀ E : towerBound → ZMod (p ^ n),
      Cone (S.complex_analytic_eq_lem_98 n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  have hK := (S.abs_prop_lem_10 hE).1
  rw [convex_measure_eq_lem_6304 hK (Finset.range (n + 1)) (Finset.range (n + 1))
    (f := fun j j' => S.G (convexMeasureDef_658 p a c j j') n j' E) fun j _ j' hj' => gen _ _ (hγ _ _) (by simp at hj'; omega) E]
  rw [combinatorics_graph_eq_lem_1084 hK (g := fun j' => core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun j => S.G (convexMeasureDef_658 p a c j j') n j' E) n
    fun j' hj' => core_arithmetic_mem_lem_690 hK fun j _ => gen _ _ (hγ _ _) hj' E]
  rw [ConvexMeasureNs878.convex_measure_eq_zero_lem_176 (s := Finset.range (n + 1)) (u := fun j => S.G (convexMeasureDef_658 p a c j 0) n 0 E)
    fun j _ => S.convex_measure_eq_zero_lem_32 (hγ _ _) hE, convex_measure_eq_lem_2438]
  unfold primeZmodDef_20
  refine MatrixLinearNs370.convex_measure_eq_lem_5068 fun m hm => ?_
  simp only [Finset.mem_range] at hm
  rw [sum_mem_lem_1416 ha hc m, S.sum_mem_lem_454 (fun j _ => hγ _ _) (by omega) hE]

private theorem convex_measure_eq_of_zmod_lem_536 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) {L L' : towerBound → ZMod (p ^ n)}
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c L' = core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun j => core_arithmetic_prop_lem_1546 (Finset.range (n + 1))
      fun j' => S.G (convexMeasureDef_658 p a c j j') n j L ⊞₂ S.G (convexMeasureDef_658 p a c j j') n j' L' := by
  obtain ⟨ℒ, h_step_hyp_57356, h₁, h₂⟩ := core_arithmetic_mem_lem_1000 S hU
  have hγ : ∀ j j', CombinatoricsGraphNs812 p (convexMeasureDef_658 p a c j j') := convex_measure_eq_lem_3150 ha hc
  have m₁ : ∀ j ∈ Finset.range (n + 1), ∀ j', S.G (convexMeasureDef_658 p a c j j') n j L ∈ ℒ := fun j hj j' =>
    h₁ _ (Cone.gen (Or.inl ⟨_, j, hγ j j', by simp at hj; omega, rfl⟩))
  have m₂ : ∀ j' ∈ Finset.range (n + 1), ∀ j, S.G (convexMeasureDef_658 p a c j j') n j' L' ∈ ℒ := fun j' hj' j =>
    h₂ _ (Cone.gen (Or.inl ⟨_, j', hγ j j', by simp at hj'; omega, rfl⟩))
  rw [← convex_measure_eq_of_zmod_lem_650 S ha hc hU.computable_eq_lem_10, ← convex_measure_eq_of_zmod_lem_242 S ha hc hU.snd,
    ← CoreArithmeticNs488.convex_measure_eq_lem_5844 h_step_hyp_57356 (fun j hj => core_arithmetic_mem_lem_690 h_step_hyp_57356 fun j' _ => m₁ j hj j')
      (fun j _ => core_arithmetic_mem_lem_690 h_step_hyp_57356 fun j' hj' => m₂ j' hj' j)]
  refine MatrixLinearNs370.convex_measure_eq_lem_5068 fun j hj => ?_
  exact (CoreArithmeticNs488.convex_measure_eq_lem_5844 h_step_hyp_57356 (fun j' _ => m₁ j hj j') (fun j' hj' => m₂ j' hj' j)).symm

private theorem convex_measure_eq_lem_2678 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (j j' : ℕ) :
    AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_658 p a c j j') = convexMeasureDef_658 p a c j j' := by
  funext μ
  rw [polynomial_rings_ne_zero_lem_460]
  split_ifs with hμ
  · rfl
  · exact ((convex_measure_eq_lem_3150 ha hc j j').2 μ hμ).symm

omit [Fact p.Prime] in
private theorem convex_measure_lt_of_measurable_lem {γ : ℝ → ℝ≥0} (hm : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) {j : ℕ}
    (hj : j ≤ n) : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 j γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · unfold IsPrimeZmodLtPred4; split_ifs
    · exact hm
    · exact measurable_const
  · unfold IsPrimeZmodLtPred4; split_ifs
    · exact hB μ
    · simp
  · unfold IsPrimeZmodLtPred4; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold IsPrimeZmodLtPred4; simp [show ¬ m < j by omega]

omit [Fact p.Prime] in
private theorem prod_le_of_prime_lem {γ : ℝ → ℝ≥0} {j j' : ℕ} (h : j' ≤ j) (i : ℕ) (μ : ℝ) :
    IsPrimeZmodLtPred4 j' γ i μ ≤ IsPrimeZmodLtPred4 j γ i μ := by
  unfold IsPrimeZmodLtPred4; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp

theorem sum_le_of_zmod_lem_34 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (hb : ConvexMeasureNs1910 n b) (he : ConvexMeasureNs1910 n e)
    (hint : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 E₁ E₂ v L L')
    (w : OnePoint (ZMod p)) :
    matrixMatrixDef_4 p n (a + c) e + ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b m - e m)) ≤
      tensorLiouvilleDef_126 (primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c L') (zmodDef_164 S n b e E₁ E₂ w) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  have hU := matrix_linear_eq_of_zmod_lem_106 hE g hg
  have h_step_hyp_48370 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rw [convex_measure_eq_of_zmod_lem_536 S ha hc hU, convex_measure_eq_lem_500, ← sum_mem_lem_258 ha hc hb he h_step_hyp_48370]
  refine le_trans ?_ (abs_sum_le_lem_160 _ _ _)
  refine Finset.sum_le_sum fun j hj => le_trans ?_ (abs_sum_le_lem_160 _ _ _)
  refine Finset.sum_le_sum fun j' hj' => ?_
  simp only [Finset.mem_range] at hj hj'
  have h_step_hyp_26646 : Measurable (convexMeasureDef_658 p a c j j') := (convex_measure_eq_lem_3150 (p := p) ha hc j j').1.1
  obtain ⟨A, hA⟩ := ha.2.1
  obtain ⟨C, hC⟩ := hc.2.1
  set B := max A C
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ μ, convexMeasureDef_658 p a c j j' μ ≤ B := fun μ =>
    calc convexMeasureDef_658 p a c j j' μ ≤ convexMeasureDef_404 p a c j μ := tsub_le_self.trans (min_le_left _ _)
      _ ≤ convexMeasureDef_404 p a c 0 μ := abs_eq_zero_lem_244 ha μ (Nat.zero_le j)
      _ ≤ max A C := by
        simp only [convexMeasureDef_404, ↓reduceIte]
        exact max_le_max ((convex_measure_le_lem_4042 _ μ).trans (hA 0 μ)) ((convex_measure_le_lem_4042 _ μ).trans (hC 0 μ))
  have hbl : ∀ {k : ℕ} {F : towerBound → ZMod (p ^ n)}, k ≤ n → MatrixLinearNs1134 F →
      S.G (convexMeasureDef_658 p a c j j') n k F = primeZmodDef_20 S n (IsPrimeZmodLtPred4 k (convexMeasureDef_658 p a c j j')) F := fun hk hF => by
    rw [convex_measure_eq_of_measurable_lem_34 S h_step_hyp_26646 ⟨B, supp_coeff_le_of_mvpoly_poly_lem_80⟩ hk hF, convex_measure_eq_lem_2678 ha hc]
  rw [convex_measure_eq_lem_500, hbl (by omega) hU.computable_eq_lem_10, hbl (by omega) hU.snd]
  rcases le_total j' j with h | h
  · rw [max_eq_left h, min_eq_right h]
    exact convex_measure_prop_of_measurable_card_lem_22 S (convex_measure_lt_of_measurable_lem h_step_hyp_26646 supp_coeff_le_of_mvpoly_poly_lem_80 (by omega)) (convex_measure_lt_of_measurable_lem h_step_hyp_26646 supp_coeff_le_of_mvpoly_poly_lem_80 (by omega))
      (fun i μ _ => prod_le_of_prime_lem h i μ) hb he hint hE g hg w
  · rw [max_eq_right h, min_eq_left h, convex_measure_eq_lem_5090]
    have hg' : IsUnit (Matrix.of ![g 1, g 0]).det := by
      rw [Matrix.det_fin_two] at hg ⊢
      have h' : Matrix.of ![g 1, g 0] 0 0 * Matrix.of ![g 1, g 0] 1 1 -
          Matrix.of ![g 1, g 0] 0 1 * Matrix.of ![g 1, g 0] 1 0 = -(g 0 0 * g 1 1 - g 0 1 * g 1 0) := by
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [h']
      exact hg.neg
    exact convex_measure_prop_of_measurable_card_lem_22 S (convex_measure_lt_of_measurable_lem h_step_hyp_26646 supp_coeff_le_of_mvpoly_poly_lem_80 (by omega)) (convex_measure_lt_of_measurable_lem h_step_hyp_26646 supp_coeff_le_of_mvpoly_poly_lem_80 (by omega))
      (fun i μ _ => prod_le_of_prime_lem h i μ) hb he hint hE (Matrix.of ![g 1, g 0]) hg' w

theorem sum_eq_of_zmod_lem_22 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (hb : ConvexMeasureNs1910 n b) (he : ConvexMeasureNs1910 n e)
    (hca : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c m μ ≤ a m μ) (hint : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ)
    {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : towerBound → ZMod (p ^ n)}
    (hF : ConvexMeasureNs2250 E₁ E₂ v L L') {w : OnePoint (ZMod p)} (hw : w ≠ v) :
    tensorLiouvilleDef_126 (primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c L') (zmodDef_164 S n b e E₁ E₂ w) =
      matrixMatrixDef_4 p n (a + c) e + ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b m - e m)) := by
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  have h_step_hyp_48370 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [matrixMatrixDef_4, Finset.range_zero, Finset.sum_empty, add_zero, zmodDef_164, convexMeasureDef_462]
    rw [convex_measure_eq_zero_of_zmod_lem_30 S, convex_measure_eq_zero_of_zmod_lem_30 S, convex_measure_eq_zero_of_zmod_lem_30 S, convex_measure_eq_zero_of_zmod_lem_30 S, convex_measure_eq_lem_2438]
    simp
  have hnot : ¬ ConvexMeasureNs2250 E₁ E₂ w (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂]) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂]) := by
    rintro ⟨-, -, -, -, u', hu'⟩
    obtain ⟨β, χ, h_log_height_eq_hyp_10⟩ := zmod_exists_lem_32 (E₁ := E₁) (E₂ := E₂) (Ne.symm hw)
    obtain ⟨ω, h1, h2⟩ := matrix_linear_exists_of_zmod_lem_4 (matrix_linear_prop_of_zmod_lem_22 (p := p) hE v).1 0 1
    have linear_recurrence_eq_lem_486 := hu ω
    have linear_recurrence_eq_lem_500 := hu' ω
    have hz : zmodZmodDef_58 p 0 (0 : ZMod (p ^ n)) = 0 := by simp [bij_zmod_eq_lem_6]
    rw [h1, hz, mul_zero] at linear_recurrence_eq_lem_486
    rw [h_log_height_eq_hyp_10] at linear_recurrence_eq_lem_500
    simp only [h1, h2, mul_one, mul_zero, add_zero] at linear_recurrence_eq_lem_500
    rw [linear_recurrence_eq_lem_486] at linear_recurrence_eq_lem_500
    exact (mul_ne_zero u'.ne_zero (convex_measure_ne_zero_of_zmod_lem hn β.isUnit)) linear_recurrence_eq_lem_500.symm
  rw [matrix_linear_eq_lem_12658 S hn ha hc hca hb he h_step_hyp_48370 hE g hg hnot]
  exact sum_mem_lem_1326 ha hc hb he hca h_step_hyp_48370

end AnalyticZeroFree.Cone
