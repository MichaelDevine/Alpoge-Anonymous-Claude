module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure404
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart56

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1246
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree.Cone AnalyticZeroFree.Cone.Order

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0}


theorem sum_le_lem_1542 {f : ℕ → ℝ} {k N : ℕ} (hk : k ≤ N) :
    ∑ j ∈ Finset.range N, (if k ≤ j then f j - f (j + 1) else 0) = f k - f N := by
  have h : ∀ j, (if k ≤ j then f j - f (j + 1) else 0) = f (max k j) - f (max k (j + 1)) := by
    intro j
    split_ifs with hj
    · rw [max_eq_right hj, max_eq_right (by omega)]
    · rw [max_eq_left (by omega), max_eq_left (by omega)]
      ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_range_sub' (fun j => f (max k j)) N]
  simp [max_eq_right hk]

theorem sum_le_lem_230 {u v : ℕ → ℝ≥0} (hu : Antitone u) (core_arithmetic_eq_lem_15176 : Antitone v) {N : ℕ}
    (h_step_hyp_32366 : u N = 0) (h_card_hyp_180 : v N = 0) {k k' : ℕ} (hk : k ≤ N) (hk' : k' ≤ N) :
    ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N,
      (if k ≤ j ∧ k' ≤ j' then Order.CoreArithmeticNs856.coreArithmeticDef_840 (u (j + 1)) (u j) (v (j' + 1)) (v j') else 0) =
      min (u k) (v k') := by
  have inner : ∀ j, ((∑ j' ∈ Finset.range N,
      (if k ≤ j ∧ k' ≤ j' then Order.CoreArithmeticNs856.coreArithmeticDef_840 (u (j + 1)) (u j) (v (j' + 1)) (v j') else 0) : ℝ≥0) : ℝ) =
      if k ≤ j then ((min (u j) (v k') : ℝ≥0) : ℝ) - ((min (u (j + 1)) (v k') : ℝ≥0) : ℝ) else 0 := by
    intro j
    rw [NNReal.coe_sum]
    split_ifs with hj
    · have h_abs_hyp_36 : ∀ j', (((if k ≤ j ∧ k' ≤ j' then Order.CoreArithmeticNs856.coreArithmeticDef_840 (u (j + 1)) (u j) (v (j' + 1)) (v j')
            else 0 : ℝ≥0)) : ℝ) =
          if k' ≤ j' then ((min (u j) (v j') - u (j + 1) : ℝ≥0) : ℝ) -
            ((min (u j) (v (j' + 1)) - u (j + 1) : ℝ≥0) : ℝ) else 0 := by
        intro j'
        by_cases hj' : k' ≤ j'
        · simp only [hj, hj', and_self, ↓reduceIte]
          exact Order.CoreArithmeticNs856.core_arithmetic_eq_lem_19926 (core_arithmetic_eq_lem_15176 (Nat.le_succ j'))
        · simp [hj']
      rw [Finset.sum_congr rfl fun j' _ => h_abs_hyp_36 j',
        sum_le_lem_1542 (f := fun j' => ((min (u j) (v j') - u (j + 1) : ℝ≥0) : ℝ)) hk', h_card_hyp_180]
      have h1 : (u (j + 1) : ℝ) ≤ u j := NNReal.coe_le_coe.2 (hu (Nat.le_succ j))
      have h2 := (v k').2
      have h3 := (u (j + 1)).2
      simp only [NNReal.coe_sub_def, NNReal.coe_min, NNReal.coe_zero]
      simp only [max_def, min_def]
      split_ifs <;> linarith
    · exact Finset.sum_eq_zero fun j' _ => by simp [hj]
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun j _ => inner j,
    sum_le_lem_1542 (f := fun j => ((min (u j) (v k') : ℝ≥0) : ℝ)) hk, h_step_hyp_32366]
  simp

theorem sum_le_lem_786 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) {k k' : ℕ} (hk : k ≤ n + 1)
    (hk' : k' ≤ n + 1) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if k ≤ j ∧ k' ≤ j' then convexMeasureDef_658 p a c j j' μ else 0) =
      min (convexMeasureDef_404 p a c k μ) (convexMeasureDef_404 p c a k' μ) :=
  sum_le_lem_230 (abs_eq_zero_lem_244 ha μ) (abs_eq_zero_lem_244 hc μ) (convex_measure_eq_zero_lem_380 ha μ) (convex_measure_eq_zero_lem_380 hc μ) hk hk'

theorem sum_lt_lem_2 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then convexMeasureDef_658 p a c j j' μ else 0) = min (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) μ) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i) μ) := by
  rcases le_or_gt i n with hi | hi
  · have h := sum_le_lem_786 (p := p) ha hc (k := i + 1) (k' := i + 1) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff] at h
    rw [h]
    simp [convexMeasureDef_404]
  · rw [ha.2.2.2 i hi.le, hc.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun j' _ => ?_).trans (by simp [polynomial_rings_ne_zero_lem_460])
    simp only [Finset.mem_range] at hj
    simp only [show ¬ (i < j ∧ i < j') from fun h => by omega, ↓reduceIte]

theorem sum_lt_lem_178 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then convexMeasureDef_658 p a c j j' μ else 0) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) μ := by
  rcases le_or_gt i n with hi | hi
  · have h := sum_le_lem_786 (p := p) ha hc (k := i + 1) (k' := 0) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff, Nat.zero_le, and_true] at h
    rw [h, min_eq_left ((abs_eq_zero_lem_244 ha μ (Nat.zero_le _)).trans (sum_mem_lem_2012 (a := a) (c := c) μ).le)]
    simp [convexMeasureDef_404]
  · rw [ha.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun j' _ => ?_).trans (by simp [polynomial_rings_ne_zero_lem_460])
    simp only [Finset.mem_range] at hj
    simp only [show ¬ i < j from fun h => by omega, ↓reduceIte]

theorem sum_lt_lem_156 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then convexMeasureDef_658 p a c j j' μ else 0) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i) μ := by
  rcases le_or_gt i n with hi | hi
  · have h := sum_le_lem_786 (p := p) ha hc (k := 0) (k' := i + 1) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff, Nat.zero_le, true_and] at h
    rw [h, min_eq_right ((abs_eq_zero_lem_244 hc μ (Nat.zero_le _)).trans (sum_mem_lem_2012 (a := a) (c := c) μ).ge)]
    simp [convexMeasureDef_404]
  · rw [hc.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' hj' => ?_).trans (by simp [polynomial_rings_ne_zero_lem_460])
    simp only [Finset.mem_range] at hj'
    simp only [show ¬ i < j' from fun h => by omega, ↓reduceIte]




theorem convex_measure_eq_zero_lem_250 (γ γ' : ℝ → ℝ≥0) : 0 ≤ primeIntegralPrimeDef p γ γ' := by
  unfold primeIntegralPrimeDef
  exact integral_nonneg fun μ => by positivity

theorem convex_measure_eq_zero_lem_336 (γ : ℝ → ℝ≥0) : primeIntegralPrimeDef p 0 γ = 0 := by
  rw [ConvexMeasureNs688.convex_measure_eq_zero_lem_398, ConvexMeasureNs688.sum_eq_zero_lem_12]

theorem measurable_le_lem_50 {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ matrix_linear_eq_lem_80 p, γ μ = 0) : AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ = γ := by
  funext μ
  rw [polynomial_rings_ne_zero_lem_460]
  split_ifs with hμ
  · rfl
  · exact (h μ hμ).symm

theorem convex_measure_prop_of_measurable_lem_26 {f : ℝ → ℝ≥0} (hf : Measurable f) (B : ℝ≥0) (hB : ∀ μ, f μ ≤ B) :
    CombinatoricsGraphNs812 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) := by
  refine ⟨⟨convex_measure_le_of_measurable_lem_50 hf, ⟨B, ?_⟩⟩, fun μ hμ => by simp [polynomial_rings_ne_zero_lem_460, hμ]⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (convex_measure_le_lem_4042 f μ).trans (hB μ)

theorem convex_measure_eq_lem_2578 (ha : ConvexMeasureNs1910 n a) (i : ℕ) : CombinatoricsGraphNs812 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  exact convex_measure_prop_of_measurable_lem_26 (ha.1 i) B (hB i)

theorem convex_measure_prop_lem_118 (hb : ConvexMeasureNs1910 n b) (he : ConvexMeasureNs1910 n e) (i : ℕ) :
    CombinatoricsGraphNs812 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i - e i)) := by
  obtain ⟨B, hB⟩ := hb.2.1
  exact convex_measure_prop_of_measurable_lem_26 ((hb.1 i).sub (he.1 i)) B fun μ => tsub_le_self.trans (hB i μ)

theorem convex_measure_le_lem_4088 (f g : ℝ → ℝ≥0) : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f + g) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p f + AnalyticZeroFree.core_arithmetic_prop_lem_2 p g := by
  funext μ
  simp only [Pi.add_apply, polynomial_rings_ne_zero_lem_460]
  split_ifs <;> simp

theorem convex_measure_eq_lem_1304 {f g : ℝ → ℝ≥0} (h : ∀ μ ∈ matrix_linear_eq_lem_80 p, g μ ≤ f μ) :
    AnalyticZeroFree.core_arithmetic_prop_lem_2 p f = AnalyticZeroFree.core_arithmetic_prop_lem_2 p g + AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f - g) := by
  funext μ
  simp only [Pi.add_apply, Pi.sub_apply, polynomial_rings_ne_zero_lem_460]
  split_ifs with hμ
  · exact (add_tsub_cancel_of_le (h μ hμ)).symm
  · simp

theorem convex_measure_eq_lem_1968 {δ γ γ' : ℝ → ℝ≥0} (hδ : CombinatoricsGraphNs812 p δ) (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') :
    primeIntegralPrimeDef p δ (γ + γ') = primeIntegralPrimeDef p δ γ + primeIntegralPrimeDef p δ γ' :=
  convex_measure_eq_lem_2398 hγ.1 hγ'.1 hδ.1

theorem sum_lt_lem_60 {γ : ℝ → ℝ≥0} (hγ : CombinatoricsGraphNs812 p γ) (k : ℕ) (f : ℕ → ℝ → ℝ≥0) :
    matrixMatrixDef_4 p n (IsPrimeZmodLtPred4 k γ) f = ∑ i ∈ Finset.range n, if i < k then primeIntegralPrimeDef p γ (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i)) else 0 := by
  unfold matrixMatrixDef_4
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [IsPrimeZmodLtPred4]
  split_ifs
  · rw [measurable_le_lem_50 hγ.2]
  · rw [show AnalyticZeroFree.core_arithmetic_prop_lem_2 p (0 : ℝ → ℝ≥0) = 0 from measurable_le_lem_50 fun _ _ => rfl, convex_measure_eq_zero_lem_336]

theorem convex_measure_eq_lem_5664 {δ γ γ' : ℝ → ℝ≥0} (hδ : CombinatoricsGraphNs812 p δ) (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') :
    primeIntegralPrimeDef p (γ + γ') δ = primeIntegralPrimeDef p γ δ + primeIntegralPrimeDef p γ' δ := by
  rw [ConvexMeasureNs688.convex_measure_eq_zero_lem_398, convex_measure_eq_lem_1968 hδ hγ hγ', ConvexMeasureNs688.convex_measure_eq_zero_lem_398, ConvexMeasureNs688.convex_measure_eq_zero_lem_398 δ]

theorem convex_measure_le_lem_3176 {x y : ℕ → ℝ → ℝ≥0} (hx : ConvexMeasureNs1910 n x) (hy : ConvexMeasureNs1910 n y) (hb : ConvexMeasureNs1910 n b)
    (he : ConvexMeasureNs1910 n e) (hyx : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, y i μ ≤ x i μ) (h_step_hyp_48370 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, e i μ ≤ b i μ) :
    matrixMatrixDef_4 p n x e + matrixMatrixDef_4 p n y b ≤ matrixMatrixDef_4 p n x b + matrixMatrixDef_4 p n y e := by
  unfold matrixMatrixDef_4
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have polynomial_rings_eq_lem_6492 := convex_measure_eq_lem_2578 (p := p) hy i
  have pE := convex_measure_eq_lem_2578 (p := p) he i
  have coeffDef_22 := convex_measure_prop_lem_118 (p := p) hb he i
  have mvpolyPolyIdealDef_20 := convex_measure_prop_lem_118 (p := p) hx hy i
  have h_eq_hyp_3596 := convex_measure_eq_lem_2578 (p := p) hx i
  have hxe : primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (x i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (e i)) =
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (y i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (e i)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (x i - y i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (e i)) := by
    rw [convex_measure_eq_lem_1304 (hyx i), convex_measure_eq_lem_5664 pE polynomial_rings_eq_lem_6492 mvpolyPolyIdealDef_20]
  have hxd : primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (x i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i - e i)) =
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (y i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i - e i)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (x i - y i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i - e i)) := by
    rw [convex_measure_eq_lem_1304 (hyx i), convex_measure_eq_lem_5664 coeffDef_22 polynomial_rings_eq_lem_6492 mvpolyPolyIdealDef_20]
  have hxb : primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (x i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i)) =
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (x i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (e i)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (x i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i - e i)) := by
    rw [convex_measure_eq_lem_1304 (h_step_hyp_48370 i), convex_measure_eq_lem_1968 h_eq_hyp_3596 pE coeffDef_22]
  have hyb : primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (y i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i)) =
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (y i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (e i)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (y i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i - e i)) := by
    rw [convex_measure_eq_lem_1304 (h_step_hyp_48370 i), convex_measure_eq_lem_1968 polynomial_rings_eq_lem_6492 pE coeffDef_22]
  have := convex_measure_eq_zero_lem_250 (p := p) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (x i - y i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i - e i))
  linarith

theorem sum_mem_lem_1326 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (hb : ConvexMeasureNs1910 n b) (he : ConvexMeasureNs1910 n e)
    (hca : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ) (h_step_hyp_48370 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, e i μ ≤ b i μ) :
    matrixMatrixDef_4 p n a e + matrixMatrixDef_4 p n c b =
      matrixMatrixDef_4 p n (a + c) e + ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b m - e m)) := by
  unfold matrixMatrixDef_4
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have polynomial_rings_eq_lem_1446 := convex_measure_eq_lem_2578 (p := p) ha i
  have abelianHeightsDef_792 := convex_measure_eq_lem_2578 (p := p) hc i
  have pE := convex_measure_eq_lem_2578 (p := p) he i
  have coeffDef_22 := convex_measure_prop_lem_118 (p := p) hb he i
  have artin_galois_exists_of_submodule_matrix_lem : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i ⊓ c i) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i) := by
    funext μ
    simp only [polynomial_rings_ne_zero_lem_460, Pi.inf_apply]
    split_ifs with hμ
    · exact inf_eq_right.2 (hca i μ hμ)
    · rfl
  have hac : primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((a + c) i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (e i)) =
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (e i)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (e i)) := by
    rw [Pi.add_apply, convex_measure_le_lem_4088, convex_measure_eq_lem_5664 pE polynomial_rings_eq_lem_1446 abelianHeightsDef_792]
  have hcb : primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i)) =
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (e i)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i - e i)) := by
    rw [convex_measure_eq_lem_1304 (h_step_hyp_48370 i), convex_measure_eq_lem_1968 abelianHeightsDef_792 pE coeffDef_22]
  rw [artin_galois_exists_of_submodule_matrix_lem, hac, hcb]
  ring

theorem convex_measure_eq_lem_1116 {γ : ℝ → ℝ≥0} (hγ : CombinatoricsGraphNs812 p γ) (P : Prop) [Decidable P] :
    CombinatoricsGraphNs812 p (fun μ => if P then γ μ else 0) := by
  by_cases h : P
  · simpa [h] using hγ
  · simp only [h, ite_false]
    exact CombinatoricsGraphNs812.mvpoly_poly_eq_lem_20 (p := p)

theorem convex_measure_eq_lem_2618 (δ γ : ℝ → ℝ≥0) (P : Prop) [Decidable P] :
    primeIntegralPrimeDef p δ (fun μ => if P then γ μ else 0) = if P then primeIntegralPrimeDef p δ γ else 0 := by
  by_cases h : P
  · simp [h]
  · simp only [h, ite_false]
    exact ConvexMeasureNs688.sum_eq_zero_lem_12 δ

theorem sum_mem_lem_794 {δ : ℝ → ℝ≥0} (hδ : CombinatoricsGraphNs812 p δ) (s t : Finset ℕ) (g : ℕ → ℕ → ℝ → ℝ≥0)
    (hg : ∀ j j', CombinatoricsGraphNs812 p (g j j')) :
    ∑ j ∈ s, ∑ j' ∈ t, primeIntegralPrimeDef p δ (g j j') = primeIntegralPrimeDef p δ (fun μ => ∑ j ∈ s, ∑ j' ∈ t, g j j' μ) := by
  rw [← Finset.sum_product' (f := fun j j' => primeIntegralPrimeDef p δ (g j j')),
    ← ConvexMeasureNs688.sum_mem_lem_178 hδ (fun x _ => hg x.1 x.2)]
  congr 1
  funext μ
  rw [Finset.sum_apply, ← Finset.sum_product' (f := fun j j' => g j j' μ)]

theorem convex_measure_prop_of_sum_lem_44 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (hb : ConvexMeasureNs1910 n b) (he : ConvexMeasureNs1910 n e)
    (h_step_hyp_48370 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, e i μ ≤ b i μ)
    (hI1 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then convexMeasureDef_658 p a c j j' μ else 0) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) μ)
    (hI2 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then convexMeasureDef_658 p a c j j' μ else 0) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i) μ)
    (has_deriv_eq_lem_70 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then convexMeasureDef_658 p a c j j' μ else 0) = min (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) μ) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i) μ)) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (matrixMatrixDef_4 p n (IsPrimeZmodLtPred4 (max j j') (convexMeasureDef_658 p a c j j')) e + matrixMatrixDef_4 p n (IsPrimeZmodLtPred4 (min j j') (convexMeasureDef_658 p a c j j')) b) =
      matrixMatrixDef_4 p n (a + c) e + ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b m - e m)) := by
  have hγ : ∀ j j', CombinatoricsGraphNs812 p (convexMeasureDef_658 p a c j j') := convex_measure_eq_lem_3150 ha hc
  have key : ∀ j j', matrixMatrixDef_4 p n (IsPrimeZmodLtPred4 (max j j') (convexMeasureDef_658 p a c j j')) e +
      matrixMatrixDef_4 p n (IsPrimeZmodLtPred4 (min j j') (convexMeasureDef_658 p a c j j')) b =
      ∑ i ∈ Finset.range n, (primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (e i)) (fun μ => if i < j then convexMeasureDef_658 p a c j j' μ else 0) +
        primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (e i)) (fun μ => if i < j' then convexMeasureDef_658 p a c j j' μ else 0) +
        primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i - e i)) (fun μ => if i < j ∧ i < j' then convexMeasureDef_658 p a c j j' μ else 0)) := by
    intro j j'
    rw [sum_lt_lem_60 (hγ j j'), sum_lt_lem_60 (hγ j j'), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [convex_measure_eq_lem_2618, convex_measure_eq_lem_2618, convex_measure_eq_lem_2618]
    have hB : primeIntegralPrimeDef p (convexMeasureDef_658 p a c j j') (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i)) = primeIntegralPrimeDef p (convexMeasureDef_658 p a c j j') (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (e i)) +
        primeIntegralPrimeDef p (convexMeasureDef_658 p a c j j') (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i - e i)) := by
      rw [convex_measure_eq_lem_1304 (h_step_hyp_48370 i), convex_measure_eq_lem_1968 (hγ j j') (convex_measure_eq_lem_2578 he i) (convex_measure_prop_lem_118 hb he i)]
    rw [hB, ConvexMeasureNs688.convex_measure_eq_zero_lem_398 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (e i)), ConvexMeasureNs688.convex_measure_eq_zero_lem_398 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i - e i))]
    simp only [lt_max_iff, lt_min_iff]
    by_cases h1 : i < j <;> by_cases h2 : i < j' <;> (simp [h1, h2]; try ring)
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => key j j']
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  unfold matrixMatrixDef_4
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_add_distrib]
  have pE := convex_measure_eq_lem_2578 (p := p) he i
  have coeffDef_22 := convex_measure_prop_lem_118 (p := p) hb he i
  have s1 := sum_mem_lem_794 pE (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j then convexMeasureDef_658 p a c j j' μ else 0) (fun j j' => convex_measure_eq_lem_1116 (hγ j j') _)
  have s2 := sum_mem_lem_794 pE (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j' then convexMeasureDef_658 p a c j j' μ else 0) (fun j j' => convex_measure_eq_lem_1116 (hγ j j') _)
  have witt_subspace_eq_lem_2272 := sum_mem_lem_794 coeffDef_22 (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j ∧ i < j' then convexMeasureDef_658 p a c j j' μ else 0) (fun j j' => convex_measure_eq_lem_1116 (hγ j j') _)
  beta_reduce at s1 s2 witt_subspace_eq_lem_2272
  rw [s1, s2, witt_subspace_eq_lem_2272, show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then convexMeasureDef_658 p a c j j' μ else 0)) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) from funext (hI1 i),
    show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then convexMeasureDef_658 p a c j j' μ else 0)) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i) from funext (hI2 i),
    show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then convexMeasureDef_658 p a c j j' μ else 0)) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i ⊓ c i) from ?_]
  · rw [Pi.add_apply, convex_measure_le_lem_4088, convex_measure_eq_lem_5664 pE (convex_measure_eq_lem_2578 ha i) (convex_measure_eq_lem_2578 hc i), ConvexMeasureNs688.convex_measure_eq_zero_lem_398 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (e i)),
      ConvexMeasureNs688.convex_measure_eq_zero_lem_398 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (e i)), ConvexMeasureNs688.convex_measure_eq_zero_lem_398 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i - e i))]
  · funext μ
    rw [has_deriv_eq_lem_70 i μ]
    simp only [polynomial_rings_ne_zero_lem_460, Pi.inf_apply]
    split_ifs <;> simp


end AnalyticZeroFree.ConvexMeasureNs1246
