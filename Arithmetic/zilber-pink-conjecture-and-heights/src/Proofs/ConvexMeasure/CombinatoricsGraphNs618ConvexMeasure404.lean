module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FlatCoreArithmeticMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.Order
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370.ConvexMeasureNs878

variable {p : ℕ} [Fact p.Prime]

def convexMeasureDef_404 (p : ℕ) (a c : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : ℝ≥0 :=
  if j = 0 then max (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a 0) μ) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c 0) μ) else AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (j - 1)) μ

def convexMeasureDef_658 (p : ℕ) (a c : ℕ → ℝ → ℝ≥0) (j j' : ℕ) (μ : ℝ) : ℝ≥0 :=
  CoreArithmeticNs856.coreArithmeticDef_840 (convexMeasureDef_404 p a c (j + 1) μ) (convexMeasureDef_404 p a c j μ) (convexMeasureDef_404 p c a (j' + 1) μ) (convexMeasureDef_404 p c a j' μ)

variable {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

open Classical in
theorem polynomial_rings_ne_zero_lem_460 (f : ℝ → ℝ≥0) (μ : ℝ) : AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ = if μ ∈ matrix_linear_eq_lem_80 p then f μ else 0 := by
  simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_apply]

theorem convex_measure_eq_lem_7054 (ha : ConvexMeasureNs1910 n a) (μ : ℝ) : Antitone fun m => a m μ :=
  antitone_nat_of_succ_le fun m => ha.2.2.1 m μ

theorem abs_eq_zero_lem_244 (ha : ConvexMeasureNs1910 n a) (μ : ℝ) : Antitone fun j => convexMeasureDef_404 p a c j μ := by
  refine antitone_nat_of_succ_le fun j => ?_
  rcases j with _ | j
  · simp [convexMeasureDef_404, le_max_left]
  · simp only [convexMeasureDef_404, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, polynomial_rings_ne_zero_lem_460]
    split_ifs
    · exact ha.2.2.1 j μ
    · exact le_rfl

theorem convex_measure_eq_zero_lem_380 (ha : ConvexMeasureNs1910 n a) (μ : ℝ) : convexMeasureDef_404 p a c (n + 1) μ = 0 := by
  simp [convexMeasureDef_404, ha.2.2.2 n le_rfl, polynomial_rings_ne_zero_lem_460]

theorem sum_mem_lem_2012 (μ : ℝ) : convexMeasureDef_404 p a c 0 μ = convexMeasureDef_404 p c a 0 μ := by
  simp [convexMeasureDef_404, max_comm]

theorem sum_mem_lem_664 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (m : ℕ) :
    AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - a (m + 1)) = ∑ j' ∈ Finset.range (n + 1), convexMeasureDef_658 p a c (m + 1) j' := by
  funext μ
  rw [Finset.sum_apply]
  simp only [convexMeasureDef_658]
  rw [CoreArithmeticNs856.sum_mem_lem_138 (abs_eq_zero_lem_244 ha μ) (abs_eq_zero_lem_244 hc μ) (sum_mem_lem_2012 μ) (convex_measure_eq_zero_lem_380 hc μ)]
  simp only [convexMeasureDef_404, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, polynomial_rings_ne_zero_lem_460, Pi.sub_apply]
  split_ifs <;> simp

theorem sum_mem_lem_1416 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (m' : ℕ) :
    AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c m' - c (m' + 1)) = ∑ j ∈ Finset.range (n + 1), convexMeasureDef_658 p a c j (m' + 1) := by
  funext μ
  rw [Finset.sum_apply]
  simp only [convexMeasureDef_658]
  rw [CoreArithmeticNs856.sum_mem_lem_1986 (abs_eq_zero_lem_244 ha μ) (abs_eq_zero_lem_244 hc μ) (sum_mem_lem_2012 μ) (convex_measure_eq_zero_lem_380 ha μ)]
  simp only [convexMeasureDef_404, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, polynomial_rings_ne_zero_lem_460, Pi.sub_apply]
  split_ifs <;> simp

theorem convex_measure_eq_zero_lem_960 (ha : ConvexMeasureNs1910 n a) {i : ℕ} (h : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a (m + i) μ ≤ c m μ) {j j' : ℕ}
    (h_step_hyp_38906 : j' + i < j) : convexMeasureDef_658 p a c j j' = 0 := by
  funext μ
  apply CoreArithmeticNs856.sum_eq_zero_lem_128
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [convexMeasureDef_404, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, polynomial_rings_ne_zero_lem_460]
  split_ifs with hμ
  · exact (convex_measure_eq_lem_7054 ha μ (by omega : j' + i ≤ k)).trans (h j' μ hμ)
  · exact le_rfl

theorem convex_measure_le_of_measurable_lem_50 {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) :=
  hf.indicator (by unfold matrix_linear_eq_lem_80; exact measurableSet_Ioo)

theorem convex_measure_le_lem_4042 (f : ℝ → ℝ≥0) (μ : ℝ) : AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ ≤ f μ := by
  rw [polynomial_rings_ne_zero_lem_460]; split_ifs <;> simp

theorem measurable_prop_lem_52 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (j : ℕ) :
    Measurable (convexMeasureDef_404 p a c j) := by
  rcases j with _ | j
  · unfold convexMeasureDef_404
    simp only [↓reduceIte]
    exact (convex_measure_le_of_measurable_lem_50 (ha.1 0)).max (convex_measure_le_of_measurable_lem_50 (hc.1 0))
  · unfold convexMeasureDef_404
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact convex_measure_le_of_measurable_lem_50 (ha.1 _)

theorem convex_measure_eq_lem_3150 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (j j' : ℕ) : CombinatoricsGraphNs812 p (convexMeasureDef_658 p a c j j') := by
  obtain ⟨A, hA⟩ := ha.2.1
  obtain ⟨C, hC⟩ := hc.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ((measurable_prop_lem_52 ha hc j).min (measurable_prop_lem_52 hc ha j')).sub
      ((measurable_prop_lem_52 ha hc (j + 1)).max (measurable_prop_lem_52 hc ha (j' + 1)))
  · refine ⟨max A C, ?_⟩
    rintro _ ⟨μ, -, rfl⟩
    calc convexMeasureDef_658 p a c j j' μ ≤ convexMeasureDef_404 p a c j μ := tsub_le_self.trans (min_le_left _ _)
      _ ≤ convexMeasureDef_404 p a c 0 μ := abs_eq_zero_lem_244 ha μ (Nat.zero_le j)
      _ ≤ max A C := by
        simp only [convexMeasureDef_404, if_true]
        exact max_le_max ((convex_measure_le_lem_4042 _ μ).trans (hA 0 μ)) ((convex_measure_le_lem_4042 _ μ).trans (hC 0 μ))
  · intro μ hμ
    simp [convexMeasureDef_658, convexMeasureDef_404, polynomial_rings_ne_zero_lem_460, hμ, CoreArithmeticNs856.coreArithmeticDef_840]

section CoreArithmeticNs502
variable {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)

theorem convex_measure_eq_zero_of_zmod_lem_46 {j : ℕ} (hj : j ≤ n) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) : S.G 0 n j E = 0 := by
  have h := S.matrix_linear_eq_lem_7334 (CombinatoricsGraphNs812.mvpoly_poly_eq_lem_20 (p := p)) 0 hj hE
  rw [_root_.smul_zero] at h
  rw [h, CoreArithmeticNs3666.zero_smul']

theorem zmod_prop_lem_38 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (i : Fin 2) (h : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a (m + i) μ ≤ c m μ)
    (χ : ZMod (p ^ n)) : CoreArithmeticNs2898.PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (primeZmodDef_20 S n a) (primeZmodDef_20 S n c) := by
  have hγ : ∀ j j', CombinatoricsGraphNs812 p (convexMeasureDef_658 p a c j j') := convex_measure_eq_lem_3150 ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), CombinatoricsGraphNs812 p γ → l ≤ n → ∀ E : towerBound → ZMod (p ^ n),
      Cone (S.complex_analytic_eq_lem_98 n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  refine CoreArithmeticNs2898.PolynomialRingsNs1658.congr (convex_measure_eq_of_zmod_lem_496 S (Finset.range (n + 1))
    (x := fun j E => core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun j' => S.G (convexMeasureDef_658 p a c j j') n j E)
    (y := fun j E => core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun j' => S.G (convexMeasureDef_658 p a c j j') n j' E)
    (fun j hj E hE => core_arithmetic_mem_lem_690 (S.abs_prop_lem_10 hE).1 fun j' _ =>
      gen _ _ (hγ j j') (by simp at hj; omega) E)
    (fun j _ E hE => core_arithmetic_mem_lem_690 (S.abs_prop_lem_10 hE).1 fun j' hj' =>
      gen _ _ (hγ j j') (by simp at hj'; omega) E)
    fun j hj => convex_measure_eq_of_zmod_lem_496 S (Finset.range (n + 1)) (x := fun j' => S.G (convexMeasureDef_658 p a c j j') n j)
      (y := fun j' => S.G (convexMeasureDef_658 p a c j j') n j')
      (fun j' _ E _ => gen _ _ (hγ j j') (by simp at hj; omega) E)
      (fun j' hj' E _ => gen _ _ (hγ j j') (by simp at hj'; omega) E) fun j' hj' => ?_) ?_ ?_
  · simp only [Finset.mem_range] at hj hj'
    by_cases h_step_hyp_38906 : j ≤ j' + i
    · exact (S.sh (convexMeasureDef_658 p a c j j') n j j' i (hγ j j') (by omega) (by omega) h_step_hyp_38906).mul χ
    · rw [convex_measure_eq_zero_lem_960 ha h (by omega)]
      intro E E' hE
      rw [convex_measure_eq_zero_of_zmod_lem_46 S (by omega) (CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 hE _).computable_eq_lem_10, convex_measure_eq_zero_of_zmod_lem_46 S (by omega) hE.computable_eq_lem_10,
        convex_measure_eq_zero_of_zmod_lem_46 S (by omega) hE.snd]
  · intro E hE
    have hK := (S.abs_prop_lem_10 hE).1
    rw [combinatorics_graph_eq_lem_1084 hK (g := fun j => core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun j' => S.G (convexMeasureDef_658 p a c j j') n j E) n
      fun j hj => core_arithmetic_mem_lem_690 hK fun j' _ => gen _ _ (hγ _ _) hj E]
    beta_reduce
    rw [ConvexMeasureNs878.convex_measure_eq_zero_lem_176 (s := Finset.range (n + 1)) (u := fun j' => S.G (convexMeasureDef_658 p a c 0 j') n 0 E)
      fun j' _ => S.convex_measure_eq_zero_lem_32 (hγ _ _) hE, convex_measure_eq_lem_2438]
    unfold primeZmodDef_20
    refine MatrixLinearNs370.convex_measure_eq_lem_5068 fun m hm => ?_
    simp only [Finset.mem_range] at hm
    rw [sum_mem_lem_664 ha hc m, S.sum_mem_lem_454 (fun j' _ => hγ _ _) (by omega) hE]
  · intro E hE
    have hK := (S.abs_prop_lem_10 hE).1
    rw [convex_measure_eq_lem_6304 hK (Finset.range (n + 1)) (Finset.range (n + 1))
      (f := fun j j' => S.G (convexMeasureDef_658 p a c j j') n j' E) fun j _ j' hj' => gen _ _ (hγ _ _) (by simp at hj'; omega) E]
    rw [combinatorics_graph_eq_lem_1084 hK (g := fun j' => core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun j => S.G (convexMeasureDef_658 p a c j j') n j' E) n
      fun j' hj' => core_arithmetic_mem_lem_690 hK fun j _ => gen _ _ (hγ _ _) hj' E]
    beta_reduce
    rw [ConvexMeasureNs878.convex_measure_eq_zero_lem_176 (s := Finset.range (n + 1)) (u := fun j => S.G (convexMeasureDef_658 p a c j 0) n 0 E)
      fun j _ => S.convex_measure_eq_zero_lem_32 (hγ _ _) hE, convex_measure_eq_lem_2438]
    unfold primeZmodDef_20
    refine MatrixLinearNs370.convex_measure_eq_lem_5068 fun m hm => ?_
    simp only [Finset.mem_range] at hm
    rw [sum_mem_lem_1416 ha hc m, S.sum_mem_lem_454 (fun j _ => hγ _ _) (by omega) hE]

end CoreArithmeticNs502

end AnalyticZeroFree.Cone.Order
