module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableSumMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : towerBound → ZMod (p ^ n)}

theorem submodule_le_lem_94 (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) (h : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, a i μ ≤ b i μ) :
    Le (primeZmodDef_20 S n a) (primeZmodDef_20 S n b) := by
  have hs := Order.zmod_prop_lem_38 S ha hb 0 (fun m μ hμ => by simpa using h m μ hμ) 1
  simp only [Fin.val_zero, pow_zero, mul_one] at hs
  exact CoreArithmeticNs2898.zmod_iff_lem_88.1 hs

theorem convex_measure_eq_lem_1924 (ha : ConvexMeasureNs1910 n a) {ϱ : ℝ≥0} (h : ∀ μ ∈ matrix_linear_eq_lem_80 p, a 0 μ ≤ ϱ) :
    Le (primeZmodDef_20 S n a) fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E := by
  have h_eq_hyp_4536 := Order.convex_measure_prop_of_measurable_lem_60 ha
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∃ B : ℝ≥0, ∀ μ, a 0 μ ≤ B := by obtain ⟨B, hB⟩ := ha.2.1; exact ⟨B, hB 0⟩
  have h_eq_hyp_4572 : CombinatoricsGraphNs812 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a 0)) := Order.measurable_sum_mem_lem (ha.1 0) supp_coeff_le_of_mvpoly_poly_lem_80
  have h1 : Le (primeZmodDef_20 S n a) (primeZmodDef_20 S n (IsPrimeZmodLtPred4 n (a 0))) := by
    refine submodule_le_lem_94 S ha h_eq_hyp_4536 fun i μ _ => ?_
    unfold IsPrimeZmodLtPred4
    split_ifs with hi
    · exact Order.convex_measure_eq_lem_7054 ha μ (Nat.zero_le i)
    · simp [ha.2.2.2 i (not_lt.1 hi)]
  have h2 : Le (primeZmodDef_20 S n (IsPrimeZmodLtPred4 n (a 0))) fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E := by
    intro E E' hE
    have hsum : MatrixLinearNs1134 (fun ω => E ω + E' ω) := (MatrixLinearNs1134.matrix_linear_eq_lem_2346 hE id).computable_eq_lem_10
    rw [convex_measure_eq_of_measurable_lem_34 S (ha.1 0) supp_coeff_le_of_mvpoly_poly_lem_80 le_rfl hsum, convex_measure_eq_of_measurable_lem_34 S (ha.1 0) supp_coeff_le_of_mvpoly_poly_lem_80 le_rfl hE.computable_eq_lem_10]
    refine S.convex_measure_eq_lem_6666 h_eq_hyp_4572 (fun μ => ?_) le_rfl E E' hE
    rw [Order.polynomial_rings_ne_zero_lem_460]
    split_ifs with hμ
    · exact h μ hμ
    · exact zero_le
  exact Le.trans (convex_measure_eq_lem_180 S ha).eqv (convex_measure_eq_lem_180 S h_eq_hyp_4536) ((convex_measure_eq_lem_1964 (W := W)).eqv.smul ϱ) h1 h2

theorem zmod_eq_lem_432 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (i : Fin 2) (h : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a (m + i) μ ≤ c m μ)
    (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) {E E' : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    primeZmodDef_20 S n a (fun ω => β * E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) ⊞₂ primeZmodDef_20 S n c E' =
      primeZmodDef_20 S n a E ⊞₂ primeZmodDef_20 S n c E' := by
  have hβ : (fun ω => β * E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) =
      fun ω => (β : ZMod (p ^ n)) * (E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * ((↑β⁻¹ : ZMod (p ^ n)) * χ) * E' ω) := by
    funext ω
    have hu : (β : ZMod (p ^ n)) * (↑β⁻¹ : ZMod (p ^ n)) = 1 := Units.mul_inv β
    linear_combination (-(p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) * hu
  rw [hβ, convex_measure_eq_of_zmod_lem_574 S ha β (CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 hE _).computable_eq_lem_10]
  exact Order.zmod_prop_lem_38 S ha hc i h _ E E' hE

theorem convex_measure_eq_of_zmod_lem_312 {Δ : Type} {Z : towerBound → Δ} (κ : Δ → ZMod (p ^ n)) (ha : ConvexMeasureNs1910 n a) {ϱ : ℝ≥0}
    (h : ∀ μ ∈ matrix_linear_eq_lem_80 p, a 0 μ ≤ ϱ) (hE : MatrixLinearNs1134 E) (hi : Indep E Z) :
    primeZmodDef_20 S n a (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z = primeZmodDef_20 S n a E ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z :=
  convex_measure_eq_lem_4232 (convex_measure_eq_lem_180 S ha).eqv (convex_measure_eq_lem_1924 S ha h) hE hi κ

theorem convex_measure_le_of_zmod_lem_106 (ha : ConvexMeasureNs1910 n a) {ϱ : ℝ≥0} (h : ∀ μ ∈ matrix_linear_eq_lem_80 p, a 0 μ ≤ ϱ) {E₁ E₂ : towerBound → ZMod (p ^ n)}
    (h₁ : MatrixLinearNs1134 E₁) (h₂ : MatrixLinearNs1134 E₂) :
    dist (primeZmodDef_20 S n a E₁) (primeZmodDef_20 S n a E₂) ≤ 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  have hm := TensorLiouvilleNs16 (convex_measure_eq_lem_180 S ha).eqv (val_iff_lem.1 (convex_measure_eq_lem_1924 S ha h)) h₁ h₂
  simpa using hm

theorem convex_measure_eq_of_zmod_lem_580 (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) (hc : ConvexMeasureNs1910 n c) (he : ConvexMeasureNs1910 n e)
    (hca : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ) (h_step_hyp_48370 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, e i μ ≤ b i μ)
    {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) :
    tensorLiouvilleDef_126 (zmodDef_164 S n a c E₁ E₂ v) (zmodDef_164 S n b e E₁ E₂ v) = matrixMatrixDef_4 p n a b + matrixMatrixDef_4 p n c e := by
  obtain ⟨hL, -, -⟩ := matrix_linear_prop_of_zmod_lem_22 (p := p) hE v
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {X : towerBound → ZMod (p ^ n)}, ConvexMeasureNs1910 n d → MatrixLinearNs1134 X →
      ConvexMeasureConeNs14 (primeZmodDef_20 S n d X) ∧ ConvexMeasureConeNs2 X (primeZmodDef_20 S n d X) := fun hd hX => (S.abs_prop_lem_10 hX).2 _ (abs_mem_lem_258 S hd)
  have hab : ConvexMeasureConeNs14 (primeZmodDef_20 S n a (absZmodDef_14 E₁ E₂ v) ⊞₂ primeZmodDef_20 S n b (absZmodDef_14 E₁ E₂ v)) :=
    ((S.abs_prop_lem_10 hL.computable_eq_lem_10).2 _ (Cone.box (abs_mem_lem_258 S ha) (abs_mem_lem_258 S hb))).1
  unfold zmodDef_164 convexMeasureDef_462
  rw [(convex_measure_eq_lem_7626 hL.mvpoly_poly_val_le_lem (fix ha hL.computable_eq_lem_10).1 (fix hb hL.computable_eq_lem_10).1 hab (fix ha hL.computable_eq_lem_10).2 (fix hb hL.computable_eq_lem_10).2
    (fix hc hL.snd).2 (fix he hL.snd).2).2.1, convex_measure_eq_lem_6076 S ha hb hL.computable_eq_lem_10, convex_measure_eq_lem_6076 S hc he hL.snd]

private theorem convex_measure_eq_of_zmod_lem_398 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (hca : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ)
    {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    zmodDef_164 S n a c E₁ E₂ v = primeZmodDef_20 S n a (absZmodDef_14 E₁ E₂ v) ⊞₂ primeZmodDef_20 S n c (absZmodDef_14 E₁ E₂ w) ∧
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (absZmodDef_14 E₁ E₂ v) (absZmodDef_14 E₁ E₂ w)) := by
  obtain ⟨hL, -, -⟩ := matrix_linear_prop_of_zmod_lem_22 (p := p) hE v
  obtain ⟨β, χ, hw⟩ := Order.zmod_exists_lem_32 (E₁ := E₁) (E₂ := E₂) hvw
  have hs := zmod_eq_lem_432 S hc ha 0 (fun m μ hμ => by simpa using hca m μ hμ) β χ hL.swap
  simp only [Fin.val_zero, pow_zero, one_mul] at hs
  refine ⟨?_, ?_⟩
  · unfold zmodDef_164 convexMeasureDef_462
    rw [convex_measure_eq_lem_5090, ← hs, ← hw, convex_measure_eq_lem_5090]
  · rw [hw]
    exact (CoreArithmeticNs2898.core_arithmetic_eq_lem_11714 hL.swap β χ).swap

theorem convex_measure_eq_of_zmod_lem_204 (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) (hc : ConvexMeasureNs1910 n c) (he : ConvexMeasureNs1910 n e)
    (hca : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ) (h_step_hyp_48370 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, e i μ ≤ b i μ)
    {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    tensorLiouvilleDef_126 (zmodDef_164 S n a c E₁ E₂ v) (zmodDef_164 S n b e E₁ E₂ w) = matrixMatrixDef_4 p n a e + matrixMatrixDef_4 p n c b := by
  obtain ⟨h₁, hU⟩ := convex_measure_eq_of_zmod_lem_398 S ha hc hca hE hvw
  obtain ⟨h₂, -⟩ := convex_measure_eq_of_zmod_lem_398 S hb he h_step_hyp_48370 hE (Ne.symm hvw)
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {X : towerBound → ZMod (p ^ n)}, ConvexMeasureNs1910 n d → MatrixLinearNs1134 X →
      ConvexMeasureConeNs14 (primeZmodDef_20 S n d X) ∧ ConvexMeasureConeNs2 X (primeZmodDef_20 S n d X) := fun hd hX => (S.abs_prop_lem_10 hX).2 _ (abs_mem_lem_258 S hd)
  have hae : ConvexMeasureConeNs14 (primeZmodDef_20 S n a (absZmodDef_14 E₁ E₂ v) ⊞₂ primeZmodDef_20 S n e (absZmodDef_14 E₁ E₂ v)) :=
    ((S.abs_prop_lem_10 hU.computable_eq_lem_10).2 _ (Cone.box (abs_mem_lem_258 S ha) (abs_mem_lem_258 S he))).1
  rw [h₁, h₂, convex_measure_eq_lem_5090 (primeZmodDef_20 S n b _),
    (convex_measure_eq_lem_7626 hU.mvpoly_poly_val_le_lem (fix ha hU.computable_eq_lem_10).1 (fix he hU.computable_eq_lem_10).1 hae (fix ha hU.computable_eq_lem_10).2 (fix he hU.computable_eq_lem_10).2
      (fix hc hU.snd).2 (fix hb hU.snd).2).2.1, convex_measure_eq_lem_6076 S ha he hU.computable_eq_lem_10, convex_measure_eq_lem_6076 S hc hb hU.snd]

theorem convex_measure_eq_of_zmod_lem_370 (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) (hc : ConvexMeasureNs1910 n c) (he : ConvexMeasureNs1910 n e)
    {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) :
    zmodDef_164 S n (a + b) (c + e) E₁ E₂ v = zmodDef_164 S n a c E₁ E₂ v ⊞₂ zmodDef_164 S n b e E₁ E₂ v := by
  obtain ⟨hL, -, -⟩ := matrix_linear_prop_of_zmod_lem_22 (p := p) hE v
  obtain ⟨ℒ, h_step_hyp_57356, h₁, h₂⟩ := Order.core_arithmetic_mem_lem_1000 S hL
  unfold zmodDef_164 convexMeasureDef_462
  rw [convex_measure_eq_lem_6886 S ha hb hL.computable_eq_lem_10, convex_measure_eq_lem_6886 S hc he hL.snd]
  exact ConvexMeasureNs878.CoreArithmeticNs488.convex_measure_eq_lem_4402 h_step_hyp_57356 (h₁ _ (abs_mem_lem_258 S ha)) (h₁ _ (abs_mem_lem_258 S hb)) (h₂ _ (abs_mem_lem_258 S hc))
    (h₂ _ (abs_mem_lem_258 S he))

theorem zmod_eq_lem_828 (ha : ConvexMeasureNs1910 n a) {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) :
    zmodDef_164 S n a a E₁ E₂ v = zmodDef_164 S n a a E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) := by
  have h0 : absZmodDef_14 (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₁ := by
    funext ω; simp [absZmodDef_14]
  have h_deriv_hyp_28 : absZmodDef_26 (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₂ := rfl
  unfold zmodDef_164 convexMeasureDef_462
  rw [h0, h_deriv_hyp_28]
  rcases v with _ | v
  · exact convex_measure_eq_lem_5090 _ _
  · have hs := zmod_eq_lem_432 S ha ha 0 (fun m μ _ => by simp) 1 (v.val : ZMod (p ^ n)) hE
    simp only [Fin.val_zero, pow_zero, one_mul, Units.val_one] at hs
    simpa [absZmodDef_14, absZmodDef_26] using hs

theorem zmod_eq_lem_1078 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (h : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a (m + 1) μ ≤ c m μ)
    {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {v v' : ℤ} (core_arithmetic_eq_lem_15176 : (v : ZMod p) = v') :
    primeZmodDef_20 S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ primeZmodDef_20 S n c E₂ =
      primeZmodDef_20 S n a (fun ω => E₁ ω + (v' : ZMod (p ^ n)) * E₂ ω) ⊞₂ primeZmodDef_20 S n c E₂ := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v v' p).1 core_arithmetic_eq_lem_15176
  have hs := zmod_eq_lem_432 S ha hc 1 (by simpa using h) 1 (k : ZMod (p ^ n))
    (CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 hE (v : ZMod (p ^ n)))
  rw [← hs]
  congr 2
  funext ω
  have hv' : v' = v + p * k := by linarith
  rw [hv']
  push_cast
  simp only [Fin.val_one, pow_one, Units.val_one, one_mul]
  ring

end AnalyticZeroFree.Cone
