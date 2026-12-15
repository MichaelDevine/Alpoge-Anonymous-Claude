module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod332
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumMem1540
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMem
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart11
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart27
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableEq68
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart55
public import Proofs.ConvexMeasure.ConvexMeasureNs878PrimeZmodLePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableMeasurableAbs
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart19

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1962
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : towerBound → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : towerBound → ZMod (p ^ n)}


def sumIntegralDef_4 (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N (a - c) m))

set_option maxHeartbeats 800000 in
theorem zmod_le_of_card_lem (hW : IsConvexMeasureIffPred8) (ha : ∀ w, ConvexMeasureNs1910 n (a w)) (hc : ∀ w, ConvexMeasureNs1910 n (c w))
    (hac : ∀ w m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (hk : 3 ≤ N.card)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (core_arithmetic_eq_lem_15176 : v ∉ N) (hF : ConvexMeasureNs2250 E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : towerBound → Δ'}
    (hZ' : Indep L Z') :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ)
      (a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0),
      (∀ i, MeasurableSet (U i)) → Pairwise (Function.onFun Disjoint U) → (⋃ i, U i) = matrix_linear_eq_lem_80 p →
      (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) →
      (∀ w, ConvexMeasureNs1910 n (a' w) ∧ ConvexMeasureNs1910 n (c' w)) →
      (∀ w m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ) →
      (∀ w m, ∀ μ ∈ matrix_linear_eq_lem_80 p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) →
      (∀ m, n ≤ m → γ m = 0) → ConvexMeasureNs1910 n φ →
      (∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, (1 - 2 * (N.card : ℝ≥0)⁻¹) * sumDef_426 U γ m μ = sumZmodZmodDef_20 N (a' - c') m μ ∧
        IsMeasurableCardSumEqZeroPred n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * sumDef_426 U γ m μ = primeSumZmodDef_8 N a' c' m μ) →
      t * mass_2 p n (primeSumZmodDef_8 N a c) +
          ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N (a - c) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) +
          N.card * t * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) y₀ - 3 * t * sumIntegralDef_4 p n N a c / (N.card - 2) - K * δ ≤
        ∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
            ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (t • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) (zmodDef_20 S n N (U q.2) q.1 E₁ E₂) +
          tensorLiouvilleDef_126 (t • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) (zmodDef_164 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) +
          tensorLiouvilleDef_126 (t • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) ((N.card : ℝ≥0) • y₀) := by
  classical
  set k : ℝ := (N.card : ℝ) with h_step_hyp_5224
  set Λ : ℝ := (zmodDef_38 p).real Set.univ with h_step_hyp_40176
  set G : ℝ := sumIntegralDef_4 p n N a c with h_step_hyp_17858
  have prop_fld_1940 : (3 : ℝ) ≤ k := by rw [h_step_hyp_5224]; exact_mod_cast hk
  have h_le_hyp_6862 : 0 ≤ Λ := measureReal_nonneg
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := t.2
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨10 * t * n * k * Λ + t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ), ?_⟩
  intro δ hδ hδ1 ι _ U a' c' γ φ h_step_hyp_16730 prop_fld_1338 hUc h_log_hyp_72 hst h_le_hyp_14182 polynomial_rings_eq_lem_148 hγ hφ hrel
  have hUI : ∀ i, U i ⊆ matrix_linear_eq_lem_80 p := fun i => hUc ▸ Set.subset_iUnion U i
  choose lo h_le_hyp_15048 hlo using h_log_hyp_72
  have ha' : ∀ w, ConvexMeasureNs1910 n (a' w) := fun w => (hst w).1
  have hc' : ∀ w, ConvexMeasureNs1910 n (c' w) := fun w => (hst w).2
  set e : ℝ := k⁻¹ with h_step_hyp_48986
  have he0 : 0 ≤ e := by positivity
  have h_le_hyp_12408 : e * k = 1 := by rw [h_step_hyp_48986]; field_simp
  have h_eq_hyp_1590 : 3 * e ≤ 1 := by
    have : e * 3 ≤ e * k := mul_le_mul_of_nonneg_left prop_fld_1940 he0
    linarith
  have heR : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = e := by simp [h_step_hyp_48986, h_step_hyp_5224]
  have h_step_hyp_2120 : 2 * (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; rw [← h_step_hyp_5224, ← h_step_hyp_48986]; linarith
  have hcR : ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * e := by
    rw [NNReal.coe_sub h_step_hyp_2120]; push_cast; rw [← h_step_hyp_5224, ← h_step_hyp_48986]
  set hi : ι → ℝ := fun i => (1 + δ) * lo i with h_step_hyp_22874
  set ℓ : ι → ℝ := fun i => primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (U i)) with h_step_hyp_52982
  set convexMeasureDef_126 : ι → ℝ := fun i => ((min t (hi i).toNNReal : ℝ≥0) : ℝ) with h_step_hyp_28478
  have h_step_hyp_7750 : ∀ i, 0 ≤ ℓ i := fun i => integral_nonneg fun μ => NNReal.coe_nonneg _
  have hti : ∀ i, 0 ≤ convexMeasureDef_126 i ∧ convexMeasureDef_126 i ≤ t := fun i => ⟨NNReal.coe_nonneg _, by
    simp only [h_step_hyp_28478, NNReal.coe_min]; exact min_le_left _ _⟩
  have h_le_hyp_5316 : ∀ i, ∀ μ ∈ U i, μ ≤ hi i := fun i μ hμ => (hlo i hμ).2
  have h_lt_hyp_202 : ∀ i, 0 ≤ hi i := fun i => by simp only [h_step_hyp_22874]; nlinarith [h_le_hyp_15048 i]
  have hρ : ∀ i, 0 ≤ 1 - lo i / hi i ∧ 1 - lo i / hi i ≤ δ := fun i => by
    have hl := h_le_hyp_15048 i
    have hq : lo i / hi i = 1 / (1 + δ) := by
      simp only [h_step_hyp_22874]; field_simp
    rw [hq]
    constructor
    · rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · have h1 : 1 - δ ≤ 1 / (1 + δ) := by rw [le_div_iff₀ (by linarith)]; nlinarith
      linarith
  set x : W.M.F := t • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z') with h_step_hyp_6264
  have h_step_hyp_22144 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (γ q.1 q.2 : ℝ) * (q.1 * t * ℓ q.2 + convexMeasureDef_126 q.2 * ℓ q.2 * (1 - 3 * e)) -
          (γ q.1 q.2 : ℝ) * (t * ℓ q.2 * (2 * n + 1) * δ) ≤
        (γ q.1 q.2 : ℝ) * ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) x (zmodDef_20 S n N (U q.2) q.1 E₁ E₂) := by
    intro q hq
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    have h := card_le_of_measurable_lem_6 S (N := N) hW (h_step_hyp_16730 q.2) (hUI q.2) (h_le_hyp_15048 q.2) (h_lt_hyp_202 q.2) (hlo q.2) hm hk hE core_arithmetic_eq_lem_15176 hF t hZ'
    rw [← h_step_hyp_5224, ← h_step_hyp_48986] at h
    have h_le_hyp_8336 : (0 : ℝ) ≤ γ q.1 q.2 := (γ q.1 q.2).2
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ h_le_hyp_8336
    have hm' : (q.1 : ℝ) + 1 ≤ n := by exact_mod_cast hm
    have hb : convexMeasureDef_126 q.2 * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2)) ≤ t * ℓ q.2 * (2 * n + 1) * δ := by
      have h1 : (2 * (q.1 : ℝ) + 1) * (1 - lo q.2 / hi q.2) ≤ (2 * n + 1) * δ :=
        mul_le_mul (by linarith) (hρ q.2).2 (hρ q.2).1 (by linarith)
      have h2 : 0 ≤ (2 * (q.1 : ℝ) + 1) * (1 - lo q.2 / hi q.2) := mul_nonneg (by positivity) (hρ q.2).1
      calc convexMeasureDef_126 q.2 * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2))
          ≤ t * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hti q.2).2 (h_step_hyp_7750 q.2)) h2
        _ ≤ t * ℓ q.2 * ((2 * n + 1) * δ) := mul_le_mul_of_nonneg_left h1 (mul_nonneg matrix_linear_exists_lem_1318 (h_step_hyp_7750 q.2))
        _ = t * ℓ q.2 * (2 * n + 1) * δ := by ring
    simp only [h_step_hyp_52982, h_step_hyp_28478] at h hb ⊢
    linarith
  have h_eq_hyp_4528 := Finset.sum_le_sum h_step_hyp_22144
  rw [Finset.sum_sub_distrib] at h_eq_hyp_4528
  set Q := Finset.range n ×ˢ (Finset.univ : Finset ι) with hQ
  set CoreArithmeticNs3798 : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (q.1 * ℓ q.2) with h_step_hyp_8146
  set S0 : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * ℓ q.2 with h_step_hyp_13764
  set St : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * convexMeasureDef_126 q.2 * ℓ q.2 with h_step_hyp_7148
  have hP1 : ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (q.1 * t * ℓ q.2 + convexMeasureDef_126 q.2 * ℓ q.2 * (1 - 3 * e)) =
      t * CoreArithmeticNs3798 + (1 - 3 * e) * St := by
    rw [h_step_hyp_8146, h_step_hyp_7148, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hP2 : ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (t * ℓ q.2 * (2 * n + 1) * δ) = t * (2 * n + 1) * δ * S0 := by
    rw [h_step_hyp_13764, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hP1, hP2] at h_eq_hyp_4528
  have h_le_hyp_15096 : 0 ≤ S0 := Finset.sum_nonneg fun q _ => mul_nonneg (γ q.1 q.2).2 (h_step_hyp_7750 q.2)
  have h_le_hyp_13684 : St ≤ t * S0 := by
    rw [h_step_hyp_7148, h_step_hyp_13764, Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => by
      have h1 := mul_le_mul_of_nonneg_right (hti q.2).2 (h_step_hyp_7750 q.2)
      have h_le_hyp_8336 : (0 : ℝ) ≤ γ q.1 q.2 := (γ q.1 q.2).2
      have h2 := mul_le_mul_of_nonneg_left h1 h_le_hyp_8336
      linarith
  have hτ : ∀ m, primeIntegralPrimeDef_2 p (sumDef_426 U γ m) = ∑ i, (γ m i : ℝ) * ℓ i := fun m => (integrable_sum_eq_of_measurable_lem hW h_step_hyp_16730 hUI γ m).2
  have h_step_hyp_57186 : ∑ m ∈ Finset.range n, (m : ℝ) * primeIntegralPrimeDef_2 p (sumDef_426 U γ m) = CoreArithmeticNs3798 := by
    rw [h_step_hyp_8146, hQ, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hτ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h_lt_hyp_746 : ∑ m ∈ Finset.range n, primeIntegralPrimeDef_2 p (sumDef_426 U γ m) = S0 := by
    rw [h_step_hyp_13764, hQ, Finset.sum_product]
    exact Finset.sum_congr rfl fun m _ => hτ m
  have h_step_hyp_43760 : mass_2 p n (primeSumZmodDef_8 N a' c') = mass_2 p n φ + CoreArithmeticNs3798 + e * S0 := by
    rw [sum_mem_of_measurable_lem_8 hW h_step_hyp_16730 hUI γ hφ ((N.card : ℝ≥0)⁻¹) (C := primeSumZmodDef_8 N a' c') fun m μ hμ => (hrel m μ hμ).2, heR]
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h_step_hyp_57186, h_lt_hyp_746]
    ring
  have hG' : sumIntegralDef_4 p n N a' c' = (1 - 2 * e) * S0 := by
    unfold sumIntegralDef_4
    rw [← h_lt_hyp_746, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [convex_measure_eq_lem_942 hUI γ m _ fun μ hμ => (hrel m μ hμ).1, hcR]
  have h_sum_mem_hyp_74 : ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N (a' - c') m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) ≤
      (1 - 2 * e) * St := by
    rw [h_step_hyp_7148, hQ, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have h := sum_le_of_measurable_lem_2 hW h_step_hyp_16730 hUI γ m _ (fun μ hμ => (hrel m μ hμ).1) t h_le_hyp_5316
    rw [hcR] at h
    exact h
  set D' : ℝ := n * (k * (2 * δ)) * Λ with h_step_hyp_19630
  have hD0 : 0 ≤ k * (2 * δ) := by positivity
  have h_step_hyp_59134 : mass_2 p n (primeSumZmodDef_8 N a c) ≤ mass_2 p n (primeSumZmodDef_8 N a' c') + D' := by
    have mvpoly_poly_supp_mem_lem_114 : ∑ _j ∈ Finset.range n, k * (2 * δ) * Λ = D' := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h_step_hyp_19630]; ring
    unfold AnalyticZeroFree.Cone.mass_2
    rw [← mvpoly_poly_supp_mem_lem_114, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨hm1, C1, val_fld_5610⟩ := convex_measure_le_of_measurable_zmod_lem (N := N) ha hc j
    obtain ⟨matrix_linear_eq_zero_lem_508, ArtinGaloisNs674, val_fld_1540⟩ := convex_measure_le_of_measurable_zmod_lem (N := N) ha' hc' j
    refine convex_measure_le_of_measurable_lem_58 hm1 matrix_linear_eq_zero_lem_508 val_fld_5610 val_fld_1540 hD0 fun μ hμ => ?_
    have := card_abs_le_of_zmod_lem_8 (N := N) j μ fun w => polynomial_rings_eq_lem_148 w j μ hμ
    rw [← h_step_hyp_5224] at this
    linarith [le_abs_self ((primeSumZmodDef_8 N a c j μ : ℝ) - primeSumZmodDef_8 N a' c' j μ)]
  have hgm : ∀ (a₁ c₁ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0), (∀ w, ConvexMeasureNs1910 n (a₁ w)) → (∀ w, ConvexMeasureNs1910 n (c₁ w)) →
      ∀ m, Measurable (sumZmodZmodDef_20 N (a₁ - c₁) m) := fun a₁ c₁ h1 h2 m =>
    measurable_prop_of_zmod_lem_2 m fun w => ((h1 w).1 m).sub ((h2 w).1 m)
  have h_sum_mem_hyp_152 : ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N (a - c) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) ≤
      ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N (a' - c') m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) +
        D' * t := by
    have mvpoly_poly_supp_mem_lem_114 : ∑ _j ∈ Finset.range n, k * (2 * δ) * t * Λ = D' * t := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h_step_hyp_19630]; ring
    rw [← mvpoly_poly_supp_mem_lem_114, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    have h := log_le_lem_1536 (hgm a c ha hc m) (hgm a' c' ha' hc' m) (fun μ hμ => card_le_of_zmod_lem_22 (N := N) hW _ m hμ)
      (fun μ hμ => card_le_of_zmod_lem_22 (N := N) hW _ m hμ) hD0 (fun μ hμ => by
        have := card_abs_le_of_zmod_lem (N := N) m μ fun w => polynomial_rings_eq_lem_148 w m μ hμ
        rw [← h_step_hyp_5224] at this
        linarith [le_abs_self ((sumZmodZmodDef_20 N (a - c) m μ : ℝ) - sumZmodZmodDef_20 N (a' - c') m μ)]) t
    exact h
  have h_le_hyp_2958 : sumIntegralDef_4 p n N a' c' ≤ G + D' := by
    rw [h_step_hyp_17858]
    have mvpoly_poly_supp_mem_lem_114 : ∑ _j ∈ Finset.range n, k * (2 * δ) * Λ = D' := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h_step_hyp_19630]; ring
    unfold sumIntegralDef_4
    rw [← mvpoly_poly_supp_mem_lem_114, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    refine convex_measure_le_of_measurable_lem_58 (hgm a' c' ha' hc' m) (hgm a c ha hc m) (fun μ hμ => card_le_of_zmod_lem_22 (N := N) hW _ m hμ)
      (fun μ hμ => card_le_of_zmod_lem_22 (N := N) hW _ m hμ) hD0 fun μ hμ => ?_
    have := card_abs_le_of_zmod_lem (N := N) m μ fun w => polynomial_rings_eq_lem_148 w m μ hμ
    rw [← h_step_hyp_5224] at this
    linarith [neg_abs_le ((sumZmodZmodDef_20 N (a - c) m μ : ℝ) - sumZmodZmodDef_20 N (a' - c') m μ)]
  have h_step_hyp_15812 := zmod_le_lem_76 S hφ hE hF t hZ'
  have hy : tensorLiouvilleDef_126 x ((N.card : ℝ≥0) • y₀) = k * t * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) y₀ := by
    rw [h_step_hyp_6264, convex_measure_le_lem_1476, NNReal.coe_natCast, ← h_step_hyp_5224]; ring
  have core_arithmetic_eq_lem_1694 : 1 ≤ k - 2 := by linarith
  have matrix_linear_eq_lem_6442 : 1 - 2 * e = e * (k - 2) := by linarith [h_le_hyp_12408]
  have h_dvd_hyp_98 : 3 * t * sumIntegralDef_4 p n N a' c' / (k - 2) = 3 * t * e * S0 := by
    rw [hG', matrix_linear_eq_lem_6442]; field_simp
  have log_height_le_lem_26 : 3 * t * sumIntegralDef_4 p n N a' c' / (k - 2) ≤ 3 * t * G / (k - 2) + 3 * t * D' := by
    have e1 : 3 * t * sumIntegralDef_4 p n N a' c' / (k - 2) - 3 * t * G / (k - 2) =
        3 * t * (sumIntegralDef_4 p n N a' c' - G) / (k - 2) := by ring
    have e2 : 3 * t * (sumIntegralDef_4 p n N a' c' - G) / (k - 2) ≤ 3 * t * D' / (k - 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [h_le_hyp_2958]) (by positivity : (0 : ℝ) ≤ 3 * t))
        (by linarith)
    have matrix_linear_eq_lem_9940 : 3 * t * D' / (k - 2) ≤ 3 * t * D' := div_le_self (by positivity) core_arithmetic_eq_lem_1694
    linarith
  have h_le_hyp_4636 : S0 ≤ 3 * (G + 2 * k * n * Λ) := by
    have h1 : (1 - 2 * e) * S0 ≤ G + D' := hG' ▸ h_le_hyp_2958
    have h2 : D' ≤ 2 * k * n * Λ := by
      rw [h_step_hyp_19630]
      have : n * (k * (2 * δ)) * Λ = 2 * k * n * Λ * δ := by ring
      rw [this]
      have h0 : 0 ≤ 2 * k * n * Λ := by positivity
      have := mul_le_mul_of_nonneg_left hδ1 h0
      linarith
    have h3 : S0 ≤ 3 * ((1 - 2 * e) * S0) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (1 - 2 * e) - 1) h_le_hyp_15096
      linarith
    linarith
  have h_step_hyp_39258 : D' = 2 * n * k * Λ * δ := by rw [h_step_hyp_19630]; ring
  have h_step_hyp_11482 : t * (2 * n + 1) * δ * S0 ≤ t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ) * δ := by
    have h0 : 0 ≤ t * (2 * n + 1) * δ := by positivity
    calc t * (2 * n + 1) * δ * S0 ≤ t * (2 * n + 1) * δ * (3 * (G + 2 * k * n * Λ)) :=
          mul_le_mul_of_nonneg_left h_le_hyp_4636 h0
      _ = t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ) * δ := by ring
  have h_sum_hyp_234 : t * D' + D' * t + 3 * t * D' ≤ 10 * t * n * k * Λ * δ :=
    le_of_eq (by rw [h_step_hyp_39258]; ring)
  have h_le_hyp_7404 : 0 ≤ t * e * S0 := by positivity
  have h_le_hyp_2750 : e * St ≤ t * e * S0 := by
    have := mul_le_mul_of_nonneg_left h_le_hyp_13684 he0
    linarith
  have hA1 : t * mass_2 p n (primeSumZmodDef_8 N a c) ≤ t * (mass_2 p n φ + CoreArithmeticNs3798 + e * S0 + D') :=
    mul_le_mul_of_nonneg_left (by linarith [h_step_hyp_59134, h_step_hyp_43760]) matrix_linear_exists_lem_1318
  rw [← h_step_hyp_6264] at h_step_hyp_15812
  linarith [h_eq_hyp_4528, h_step_hyp_15812, hy, h_sum_mem_hyp_152, h_sum_mem_hyp_74, log_height_le_lem_26, h_dvd_hyp_98, h_step_hyp_11482, h_sum_hyp_234, h_le_hyp_2750, h_le_hyp_7404, hA1]


end AnalyticZeroFree.ConvexMeasureNs1962
