module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeZmodLt
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618DisjointConvexMeasureLt
public import Proofs.ConvexMeasure.WittSubspaceNs122FConvexMeasureNs1340
public import Proofs.ConvexMeasure.ConvexMeasureNs198MeasurableLogEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure746Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs104ProductsConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370FlatSumNe8Part3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs620
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {n : ℕ}

def convexMeasureDef_402 (p : ℕ) (a : ℕ → ℝ → ℝ≥0) (m : ℕ) : ℝ → ℝ≥0 := AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - a (m + 1))

def low (p : ℕ) (a : ℕ → ℝ → ℝ≥0) (m i : ℕ) : ℝ → ℝ≥0 := if i < m + 1 then convexMeasureDef_402 p a m else 0

theorem measurable_sum_mem_lem {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ≥0} (hB : ∀ μ, f μ ≤ B) : CombinatoricsGraphNs812 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) := by
  refine ⟨⟨hf.indicator (show MeasurableSet (matrix_linear_eq_lem_80 p) from measurableSet_Ioo), ⟨B, ?_⟩⟩,
    fun μ hμ => Set.indicator_of_notMem hμ f⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ f μ).trans (hB μ)

theorem sum_mem_lem_248 (s : Finset ℕ) {f : ℕ → ℝ → ℝ≥0} (h : ∀ q, ConvexMeasureNs1140 p (f q)) :
    ConvexMeasureNs1140 p (∑ q ∈ s, f q) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ConvexMeasureNs1140.const (p := p) 0
  | insert q s hq ih => rw [Finset.sum_insert hq]; exact (h q).add ih

omit [Fact p.Prime] in
theorem ncard_abs_sum_le_lem_14 {a : ℕ → ℝ → ℝ≥0} (hanti : ∀ m μ, a (m + 1) μ ≤ a m μ) (witt_subspace_eq_zero_lem_174 : ∀ m, n ≤ m → a m = 0)
    {i : ℕ} (hi : i < n) (μ : ℝ) : ∑ m ∈ Finset.range n, low p a m i μ = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) μ := by
  have h_step_hyp_57644 : ∀ m, low p a m i μ = if i ≤ m then AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - a (m + 1)) μ else 0 := by
    intro m
    unfold low convexMeasureDef_402
    by_cases h : i < m + 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
      rfl
  simp only [h_step_hyp_57644]
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.sub_apply]
    have hA : Antitone fun m => a m μ := antitone_nat_of_succ_le fun m => hanti m μ
    have step : ∀ N, i ≤ N →
        ∑ m ∈ Finset.range N, (if i ≤ m then a m μ - a (m + 1) μ else 0) = a i μ - a N μ := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base =>
        rw [tsub_self]
        exact Finset.sum_eq_zero fun m hm => if_neg (by simp at hm; omega)
      | succ N hN ih =>
        rw [Finset.sum_range_succ, ih, if_pos hN, tsub_add_tsub_cancel (hA hN) (hA (Nat.le_succ N))]
    rw [step n hi.le, witt_subspace_eq_zero_lem_174 n le_rfl]
    simp
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, ite_self, Finset.sum_const_zero]

theorem abs_sum_lt_lem_8 {𝒦 : Set W.M.F} (h : CoreArithmeticNs488 𝒦) {u : ℕ → W.M.F} {z : W.M.F} (hz : z ∈ 𝒦) :
    ∀ k, (∀ i < k, u i ∈ 𝒦) →
      core_arithmetic_prop_lem_1546 (Finset.range k) u ∈ 𝒦 ∧ tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 (Finset.range k) u) = ∑ m ∈ Finset.range k, tensorLiouvilleDef_126 z (u m)
  | 0, _ => by simp [CombinatoricsGraphVarNs.convex_measure_eq_zero_lem_830, h.zero, tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem]
  | k + 1, hu => by
    obtain ⟨hm, hs⟩ := abs_sum_lt_lem_8 h hz k fun i hi => hu i (by omega)
    rw [CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_2848 h hu, Finset.sum_range_succ, h.add _ hm _ (hu k (by omega)) _ hz, hs]
    exact ⟨h.box _ hm _ (hu k (by omega)), rfl⟩

variable {W' : primeZmodDef_40 p}

theorem convex_measure_eq_lem_1120 {𝒦 : Set W'.M.F} (h : CoreArithmeticNs488 𝒦) {x y z : W'.M.F} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦)
    (hz : z ∈ 𝒦) : (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have e := CombinatoricsGraphVarNs.convex_measure_eq_lem_5384 h hy hz hx h.zero
  simp only [CoreArithmeticNs3666.convex_measure_eq_lem_2852] at e
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 x (y ⊞₂ z), e, CoreArithmeticNs3666.convex_measure_eq_lem_5090 y x]

theorem convex_measure_eq_lem_5494 {𝒦 : Set W'.M.F} (h : CoreArithmeticNs488 𝒦) {x y r : W'.M.F} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦)
    (hr : r ∈ 𝒦) : x ⊞₂ (y ⊞₂ r) = y ⊞₂ (x ⊞₂ r) := by
  rw [← convex_measure_eq_lem_1120 h hx hy hr, CoreArithmeticNs3666.convex_measure_eq_lem_5090 x y, convex_measure_eq_lem_1120 h hy hx hr]

theorem core_arithmetic_mem_lem_1108 {𝒦 : Set W'.M.F} (h : CoreArithmeticNs488 𝒦) :
    ∀ {l : List W'.M.F}, (∀ x ∈ l, x ∈ 𝒦) → l.foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | x :: l, hl => h.box _ (hl x List.mem_cons_self) _ (core_arithmetic_mem_lem_1108 h fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem core_arithmetic_eq_lem_2768 {𝒦 : Set W'.M.F} (h : CoreArithmeticNs488 𝒦) {l₁ l₂ : List W'.M.F} (hp : l₁.Perm l₂) :
    (∀ x ∈ l₁, x ∈ 𝒦) → l₁.foldr (· ⊞₂ ·) 0 = l₂.foldr (· ⊞₂ ·) 0 := by
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  | swap x y l =>
    intro hl
    simp only [List.foldr_cons]
    exact convex_measure_eq_lem_5494 h (hl y (by simp)) (hl x (by simp)) (core_arithmetic_mem_lem_1108 h fun z hz => hl z (by simp [hz]))
  | trans p₁ _ ih₁ ih₂ =>
    intro hl
    exact (ih₁ hl).trans (ih₂ fun z hz => hl z (p₁.symm.subset hz))

theorem core_arithmetic_mem_lem_430 {σ : Type} {𝒦 : Set W'.M.F} (h : CoreArithmeticNs488 𝒦) {s : Finset σ} {u : σ → W'.M.F}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) : core_arithmetic_prop_lem_1546 s u ∈ 𝒦 := by
  unfold core_arithmetic_prop_lem_1546
  refine core_arithmetic_mem_lem_1108 h fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem convex_measure_eq_lem_1934 {σ : Type} [DecidableEq σ] {𝒦 : Set W'.M.F} (h : CoreArithmeticNs488 𝒦) {s : Finset σ} {a : σ}
    (ha : a ∉ s) {u : σ → W'.M.F} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : core_arithmetic_prop_lem_1546 (insert a s) u = u a ⊞₂ core_arithmetic_prop_lem_1546 s u := by
  unfold core_arithmetic_prop_lem_1546
  rw [core_arithmetic_eq_lem_2768 h ((Finset.toList_insert ha).map u) fun x hx => ?_]
  · rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)

theorem convex_measure_eq_of_disjoint_lem_16 {σ : Type} [DecidableEq σ] {𝒦 : Set W'.M.F} (h : CoreArithmeticNs488 𝒦) {s t : Finset σ}
    (hd : Disjoint s t) {u : σ → W'.M.F} (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) : core_arithmetic_prop_lem_1546 (s ∪ t) u = core_arithmetic_prop_lem_1546 s u ⊞₂ core_arithmetic_prop_lem_1546 t u := by
  induction s using Finset.induction_on with
  | empty => simp [CombinatoricsGraphVarNs.convex_measure_eq_zero_lem_830]
  | insert a s ha ih =>
    have hat : a ∉ t := Finset.disjoint_left.1 hd (Finset.mem_insert_self a s)
    have hd' : Disjoint s t := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hd
    have hs : ∀ i ∈ s ∪ t, u i ∈ 𝒦 := fun i hi =>
      hu i (Finset.mem_union.2 ((Finset.mem_union.1 hi).imp_left (Finset.mem_insert_of_mem)))
    rw [Finset.insert_union, convex_measure_eq_lem_1934 h (by simp [ha, hat]) fun i hi => hu i (by rwa [Finset.insert_union]),
      ih hd' hs, convex_measure_eq_lem_1934 h ha fun i hi => hu i (Finset.mem_union_left _ hi)]
    exact (convex_measure_eq_lem_1120 h (hu a (by simp)) (core_arithmetic_mem_lem_430 h fun i hi => hs i (Finset.mem_union_left _ hi))
      (core_arithmetic_mem_lem_430 h fun i hi => hs i (Finset.mem_union_right _ hi))).symm

theorem convex_measure_eq_lem_6858 {σ τ : Type} [DecidableEq σ] [DecidableEq τ] {𝒦 : Set W'.M.F} (h : CoreArithmeticNs488 𝒦)
    (s : Finset σ) (t : Finset τ) {u : σ × τ → W'.M.F} (hu : ∀ q, u q ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 (s ×ˢ t) u = core_arithmetic_prop_lem_1546 s fun α => core_arithmetic_prop_lem_1546 t fun β => u (α, β) := by
  induction s using Finset.induction_on with
  | empty => simp [CombinatoricsGraphVarNs.convex_measure_eq_zero_lem_830]
  | insert a s ha ih =>
    let f : τ ↪ σ × τ := ⟨fun b => (a, b), fun b b' e => (Prod.mk.inj e).2⟩
    have hf : ∀ b, f b = (a, b) := fun _ => rfl
    have h_closed_hyp_32 : insert a s ×ˢ t = t.map f ∪ s ×ˢ t := by
      ext ⟨x, y⟩
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_union, Finset.mem_map, hf, Prod.mk.injEq]
      aesop
    have hd : Disjoint (t.map f) (s ×ˢ t) := by
      rw [Finset.disjoint_left]
      rintro q hq hq'
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hq
      exact ha (Finset.mem_product.1 hq').1
    rw [h_closed_hyp_32, convex_measure_eq_of_disjoint_lem_16 h hd fun q _ => hu q, CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 h f fun i _ => hu (f i), ih,
      convex_measure_eq_lem_1934 h ha fun α _ => core_arithmetic_mem_lem_430 h fun β _ => hu (α, β)]
    rfl

end AnalyticZeroFree.Cone.ConvexMeasureNs620
