module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370FieldCorePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable {K : Type} [Field K] (W : ConvexMeasureNs210 K)

theorem convex_measure_le_of_log_card_lem_4 {Γ : Type} [Fintype Γ] {Z Z' : towerBound → Γ} (h : Loc Z) (h' : Loc Z') {τ T : ℝ}
    (hτ : card_abs_prod_le_lem (fun ω => Z ω ≠ Z' ω) ≤ τ) (hτ2 : τ ≤ 1 / 2) (hT : Real.log (Fintype.card Γ) ≤ T) :
    dist (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W Z') ≤ 2 * coreArithmeticDef_620 τ T := by
  set combinatorics_graph_eq_lem_5482 := card_abs_prod_le_lem (fun ω => Z ω ≠ Z' ω) with hpe
  have h_le_hyp_10162 : 0 ≤ combinatorics_graph_eq_lem_5482 := by simp only [hpe, card_abs_prod_le_lem]; exact MeasureTheory.measureReal_nonneg
  have h_le_hyp_8702 : 0 ≤ τ := h_le_hyp_10162.trans hτ
  have hcard : ∀ Y : towerBound → Γ, (Set.range Y).ncard ≤ Fintype.card Γ := fun Y =>
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have h1 := log_ne_of_ncard_lem h h' (hcard Z)
  have h2 := log_ne_of_ncard_lem h' h (hcard Z')
  have hsym : card_abs_prod_le_lem (fun ω => Z' ω ≠ Z ω) = combinatorics_graph_eq_lem_5482 := by simp only [hpe, ne_comm]
  have h_step_hyp_18170 : H (mvpoly_poly_eq_lem_28 Z' Z) = H (mvpoly_poly_eq_lem_28 Z Z') := by
    apply le_antisymm
    · exact log_card_sum_le_lem_82 (h.mvpoly_poly_eq_lem_28 h') fun ω ω' e => by
        simp only [Prod.ext_iff] at e ⊢; exact ⟨e.2, e.1⟩
    · exact log_card_sum_le_lem_82 (h'.mvpoly_poly_eq_lem_28 h) fun ω ω' e => by
        simp only [Prod.ext_iff] at e ⊢; exact ⟨e.2, e.1⟩
  have h_step_hyp_27254 : Real.binEntropy combinatorics_graph_eq_lem_5482 ≤ Real.binEntropy τ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h_le_hyp_10162, by linarith⟩ ⟨h_le_hyp_8702, by linarith⟩ hτ
  have diff_on_diff_exists_lem_8 : combinatorics_graph_eq_lem_5482 * Real.log (Fintype.card Γ) ≤ τ * T :=
    mul_le_mul hτ hT (Real.log_natCast_nonneg _) h_le_hyp_8702
  have hA : H (mvpoly_poly_eq_lem_28 Z Z') - H Z' ≤ Real.binEntropy τ + τ * T := by linarith
  have hB : H (mvpoly_poly_eq_lem_28 Z Z') - H Z ≤ Real.binEntropy τ + τ * T := by
    rw [← h_step_hyp_18170]; rw [hsym] at h2; linarith
  calc dist (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W Z') ≤ √(H (mvpoly_poly_eq_lem_28 Z Z') - H Z') + √(H (mvpoly_poly_eq_lem_28 Z Z') - H Z) := convex_measure_le_lem_2762 h h'
    _ ≤ coreArithmeticDef_620 τ T + coreArithmeticDef_620 τ T := add_le_add (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
    _ = 2 * coreArithmeticDef_620 τ T := by ring

section Box

variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type}

theorem convex_measure_eq_lem_336 (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s fun i => c • u i := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, CoreArithmeticNs3666.convex_measure_eq_lem_5054, ih]

theorem convex_measure_eq_lem_4108 [DecidableEq σ] (s : Finset σ) (u : σ → X) {j : σ} (hj : j ∈ s)
    (h0 : ∀ i ∈ s, i ≠ j → u i = 0) : core_arithmetic_prop_lem_1546 s u = u j := by
  unfold core_arithmetic_prop_lem_1546
  have key : ∀ l : List σ, l.Nodup → (∀ i ∈ l, i ≠ j → u i = 0) →
      List.foldr (· ⊞₂ ·) 0 (l.map u) = if j ∈ l then u j else 0 := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a l ih =>
      intro hnd hz
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2 fun i hi hij => hz i (List.mem_cons_of_mem a hi) hij
      simp only [List.map_cons, List.foldr_cons, ih']
      by_cases ha : a = j
      · subst ha
        simp [hnd.1]
      · rw [hz a (by simp) ha, CoreArithmeticNs3666.convex_measure_eq_lem_2438]
        simp [List.mem_cons, Ne.symm ha]
  rw [key s.toList s.nodup_toList fun i hi hij => h0 i (Finset.mem_toList.1 hi) hij]
  simp [hj]

theorem convex_measure_mem_lem_244 {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦) (l : List σ) {u : σ → X} (hu : ∀ i, u i ∈ 𝒦) :
    List.foldr (· ⊞₂ ·) 0 (l.map u) ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hu a) _ ih

theorem core_arithmetic_mem_lem_430 {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦) (s : Finset σ) {u : σ → X} (hu : ∀ i, u i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 s u ∈ 𝒦 :=
  convex_measure_mem_lem_244 h _ hu

theorem convex_measure_eq_lem_1194 {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦) {a A b B : X} (ha : a ∈ 𝒦) (hA : A ∈ 𝒦) (hb : b ∈ 𝒦)
    (hB : B ∈ 𝒦) : a ⊞₂ A ⊞₂ (b ⊞₂ B) = a ⊞₂ b ⊞₂ (A ⊞₂ B) := by
  rw [h.convex_measure_eq_lem_18 ha hA (h.box _ hb _ hB), ← h.convex_measure_eq_lem_18 hA hb hB, convex_measure_eq_lem_5090 A b, h.convex_measure_eq_lem_18 hb hA hB,
    ← h.convex_measure_eq_lem_18 ha hb (h.box _ hA _ hB)]

theorem matrix_linear_eq_of_zmod_lem_40 {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦) (s : Finset σ) {u v : σ → X} (hu : ∀ i, u i ∈ 𝒦)
    (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ 𝒦) : core_arithmetic_prop_lem_1546 s u ⊞₂ core_arithmetic_prop_lem_1546 s v = core_arithmetic_prop_lem_1546 s fun i => u i ⊞₂ v i := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih, convex_measure_eq_lem_1194 h (hu a) (convex_measure_mem_lem_244 h l hu) (core_arithmetic_eq_lem_15176 a) (convex_measure_mem_lem_244 h l core_arithmetic_eq_lem_15176)]

theorem sum_mem_lem_1902 {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦) {z : X} (hz : z ∈ 𝒦) (s : Finset σ) {u : σ → X}
    (hu : ∀ i, u i ∈ 𝒦) : tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 s u) = ∑ i ∈ s, tensorLiouvilleDef_126 z (u i) := by
  rw [← Finset.sum_map_toList]
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [h.add _ (hu a) _ (convex_measure_mem_lem_244 h l hu) _ hz, ih]

end Box

variable {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, towerBound → Γ j}

omit [Fintype ι] in
theorem convex_measure_mem_of_disjoint_lem_2 {I : ι → Finset CombinatoricsGraphNs16} (h_lin_indep_not_hyp : ∀ j, DependsOn (Z j) (I j : Set CombinatoricsGraphNs16))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (l : List ι) (hl : l.Nodup) :
    IsMvpolyPolyIdealEqZeroPred12 W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) = List.foldr (· ⊞₂ ·) 0 (l.map fun j => IsMvpolyPolyIdealEqZeroPred12 W (Z j)) := by
  classical
  induction l with
  | nil =>
    rw [List.map_nil, List.foldr_nil, ← convex_measure_eq_zero_lem_312 (W := W) ()]
    exact convex_measure_eq_lem_5488 (fun _ _ _ => funext fun j => absurd j.2 (by simp)) fun _ _ _ => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hdl : DependsOn (fun ω (j : {j // j ∈ l}) => Z j.1 ω) (l.toFinset.biUnion I : Set CombinatoricsGraphNs16) := by
      intro x y hxy
      funext j
      exact h_lin_indep_not_hyp j.1 fun i hi => hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨j.1, List.mem_toFinset.2 j.2, Finset.mem_coe.1 hi⟩))
    have hdis : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd fun h => hl.1 (h ▸ List.mem_toFinset.1 hj)
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, ← (convex_measure_eq_zero_lem_1022 (W := W) (convex_measure_prop_of_disjoint_lem_2 (h_lin_indep_not_hyp a) hdl hdis)).1]
    apply convex_measure_eq_lem_5488
    · intro ω ω' e
      simp only [mvpoly_poly_eq_lem_28, Prod.ext_iff] at e
      funext ⟨j, hj⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact e.1
      · exact congrFun e.2 ⟨j, hj'⟩
    · intro ω ω' e
      exact Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun j => congrFun e ⟨j.1, List.mem_cons_of_mem a j.2⟩)

theorem convex_measure_eq_of_disjoint_lem_58 {I : ι → Finset CombinatoricsGraphNs16} (h_lin_indep_not_hyp : ∀ j, DependsOn (Z j) (I j : Set CombinatoricsGraphNs16))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) :
    IsMvpolyPolyIdealEqZeroPred12 W (fun ω j => Z j ω) = core_arithmetic_prop_lem_1546 Finset.univ fun j => IsMvpolyPolyIdealEqZeroPred12 W (Z j) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← convex_measure_mem_of_disjoint_lem_2 W h_lin_indep_not_hyp hd _ (Finset.nodup_toList _)]
  apply convex_measure_eq_lem_5488
  · intro ω ω' e
    funext j
    exact congrFun e ⟨j, Finset.mem_toList.2 (Finset.mem_univ j)⟩
  · intro ω ω' e
    funext j
    exact congrFun e j.1

theorem convex_measure_eq_zero_lem_358 (hL : ∀ j, Loc (Z j)) : Loc fun ω j => Z j ω := by
  classical
  choose I hI using hL
  refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => hI j fun i hi => hxy i ?_⟩
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_coe.1 hi⟩)

theorem convex_measure_eq_zero_lem_1114 (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (hL : ∀ j, Loc (Z j)) {j k : ι} (hjk : j ≠ k) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (Z j)) (IsMvpolyPolyIdealEqZeroPred12 W (Z k)) = 0 := by
  obtain ⟨g, I, hd, h_lin_indep_not_hyp⟩ := IsConvexMeasureExistsPred82.disjoint_exists_lem_48
  rw [← convex_measure_eq_lem_3466 g, convex_measure_eq_lem_5350 g (hL j), convex_measure_eq_lem_5350 g (hL k)]
  exact (convex_measure_eq_zero_lem_1022 (convex_measure_prop_of_disjoint_lem_2 (h_lin_indep_not_hyp j) (h_lin_indep_not_hyp k) (hd hjk))).2

private theorem convex_measure_eq_lem_4208 (c : Core W) {σ : Type} (s : Finset σ) (u : σ → c.W'.M.F) :
    c.convexMeasureDef_4 (core_arithmetic_prop_lem_1546 s u) = core_arithmetic_prop_lem_1546 s fun i => c.convexMeasureDef_4 (u i) := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil]
    exact c.convex_measure_eq_zero_lem_332
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, c.convex_measure_eq_lem_510, ih]

theorem convex_measure_exists_lem_82 (c : Core W) (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : c.convexMeasureDef_4 (coreArithmeticDef_1216 c.W' Z t) = coreArithmeticDef_1216 W Z t := by
  unfold coreArithmeticDef_1216
  rw [convex_measure_eq_lem_4208]
  congr 1
  funext j
  rw [c.convex_measure_eq_zero_lem_566, c.convex_measure_iff_lem_276 (hL j)]

theorem convex_measure_mem_lem_110 (c : Core W) (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (hL : ∀ j, Loc (Z j)) :
    ∃ 𝒦 : Set c.W'.M.F, CoreArithmeticNs488 𝒦 ∧ ∀ j, IsMvpolyPolyIdealEqZeroPred12 c.W' (Z j) ∈ 𝒦 := by
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 (W := c.W') IsConvexMeasureExistsPred82 (x := fun j => IsMvpolyPolyIdealEqZeroPred12 c.W' (Z j))
    fun j => ⟨convex_measure_eq_lem_3042 (hL j), convex_measure_eq_lem_6708 (hL j)⟩
  exact ⟨𝒦, h_step_hyp_13302, hmem⟩

theorem sum_eq_lem_1678 {𝒦 : Set W.M.F} (h_step_hyp_13302 : CoreArithmeticNs488 𝒦) (hmem : ∀ j, IsMvpolyPolyIdealEqZeroPred12 W (Z j) ∈ 𝒦) {z : W.M.F} (hz : z ∈ 𝒦)
    (s : ι → ℝ≥0) : tensorLiouvilleDef_126 z (coreArithmeticDef_1216 W Z s) = ∑ j, (s j : ℝ) * tensorLiouvilleDef_126 z (IsMvpolyPolyIdealEqZeroPred12 W (Z j)) := by
  unfold coreArithmeticDef_1216
  rw [sum_mem_lem_1902 h_step_hyp_13302 hz _ fun i => h_step_hyp_13302.smul _ _ (hmem i)]
  simp only [CoreArithmeticNs3666.convex_measure_eq_lem_5064]

theorem convex_measure_eq_lem_4372 (c : ℝ≥0) (t : ι → ℝ≥0) : coreArithmeticDef_1216 W Z (c • t) = c • coreArithmeticDef_1216 W Z t := by
  simp only [coreArithmeticDef_1216, convex_measure_eq_lem_336, Pi.smul_apply, smul_eq_mul, mul_smul]

theorem convex_measure_exists_lem_474 [DecidableEq ι] (j : ι) (c : ℝ≥0) : coreArithmeticDef_1216 W Z (Pi.single j c) = c • IsMvpolyPolyIdealEqZeroPred12 W (Z j) := by
  unfold coreArithmeticDef_1216
  rw [convex_measure_eq_lem_4108 _ _ (Finset.mem_univ j) fun i _ hij => by simp [Pi.single_apply, hij]]
  simp

theorem core_arithmetic_eq_lem_20712 (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    coreArithmeticDef_1216 W Z (t + t') = coreArithmeticDef_1216 W Z t ⊞₂ coreArithmeticDef_1216 W Z t' := by
  obtain ⟨c⟩ := convex_measure_eq_lem_3720 hK W
  obtain ⟨𝒦, h_step_hyp_13302, hmem⟩ := convex_measure_mem_lem_110 W c IsConvexMeasureExistsPred82 hL
  rw [← convex_measure_exists_lem_82 W c hL, ← convex_measure_exists_lem_82 W c hL, ← convex_measure_exists_lem_82 W c hL, ← c.convex_measure_eq_lem_510]
  congr 1
  unfold coreArithmeticDef_1216
  rw [matrix_linear_eq_of_zmod_lem_40 h_step_hyp_13302 _ (fun i => h_step_hyp_13302.smul _ _ (hmem i)) fun i => h_step_hyp_13302.smul _ _ (hmem i)]
  congr 1
  funext j
  rw [Pi.add_apply, CoreArithmeticNs3666.convex_measure_mem_lem_142]

theorem convex_measure_eq_lem_2882 (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    tensorLiouvilleDef_126 (coreArithmeticDef_1216 W Z t) (coreArithmeticDef_1216 W Z t') = ∑ j, (t j : ℝ) * t' j * H (Z j) := by
  obtain ⟨c⟩ := convex_measure_eq_lem_3720 hK W
  obtain ⟨𝒦, h_step_hyp_13302, hmem⟩ := convex_measure_mem_lem_110 W c IsConvexMeasureExistsPred82 hL
  rw [← convex_measure_exists_lem_82 W c hL, ← convex_measure_exists_lem_82 W c hL, (c.convex_measure_eq_lem_6734 _ _).1]
  have hm : coreArithmeticDef_1216 c.W' Z t ∈ 𝒦 := core_arithmetic_mem_lem_430 h_step_hyp_13302 _ fun i => h_step_hyp_13302.smul _ _ (hmem i)
  rw [sum_eq_lem_1678 c.W' h_step_hyp_13302 hmem hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500, sum_eq_lem_1678 c.W' h_step_hyp_13302 hmem (hmem k), Finset.sum_eq_single k]
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, convex_measure_eq_lem_5852 (hL k)]
    ring
  · intro j _ hjk
    rw [convex_measure_eq_zero_lem_1114 c.W' IsConvexMeasureExistsPred82 hL (Ne.symm hjk), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem zmod_exists_lem_20 (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (hL : ∀ j, Loc (Z j)) : coreArithmeticDef_1216 W Z 1 = IsMvpolyPolyIdealEqZeroPred12 W (fun ω j => Z j ω) := by
  obtain ⟨g, I, hd, h_lin_indep_not_hyp⟩ := IsConvexMeasureExistsPred82.disjoint_exists_lem_48
  apply MulAction.injective g
  simp only [coreArithmeticDef_1216, abs_eq_lem_178, Pi.one_apply, one_smul]
  rw [convex_measure_eq_lem_5350 g (convex_measure_eq_zero_lem_358 hL)]
  have h1 : (fun j => g • IsMvpolyPolyIdealEqZeroPred12 W (Z j)) = fun j => IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (Z j)) := funext fun j => convex_measure_eq_lem_5350 g (hL j)
  rw [h1]
  exact (convex_measure_eq_of_disjoint_lem_58 W (Z := fun j => convex_measure_eq_lem_1760 g (Z j)) h_lin_indep_not_hyp hd).symm

end AnalyticZeroFree
