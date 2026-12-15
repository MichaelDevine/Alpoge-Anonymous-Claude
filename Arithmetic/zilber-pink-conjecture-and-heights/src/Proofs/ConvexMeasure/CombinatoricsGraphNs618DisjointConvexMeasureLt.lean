module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic2094
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2898
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def IsConvexMeasureLtPred12 (η l : ℝ) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then convexMeasureDef_566 η l else 0
def sumDef_134 (η : ℝ) (Λ : Finset ℝ) : ℝ → ℝ≥0 := 1 - ∑ l ∈ Λ, convexMeasureDef_566 η l

theorem integrable_eq_zero_lem : ConvexMeasureNs1140 p 0 := ConvexMeasureNs1140.const 0
theorem convex_measure_eq_lem_5646 : ConvexMeasureNs1140 p 1 := ConvexMeasureNs1140.const 1
theorem sum_mem_lem_248 {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0}
    (h : ∀ i ∈ s, ConvexMeasureNs1140 p (γ i)) :
    ConvexMeasureNs1140 p (∑ i ∈ s, γ i) :=
  Finset.sum_induction _ (ConvexMeasureNs1140 p) (fun _ _ => ConvexMeasureNs1140.add) integrable_eq_zero_lem h
theorem core_arithmetic_le_lem_6158 (l : ℝ) (j i : ℕ) : ConvexMeasureNs1140 p (IsConvexMeasureLtPred12 η l j i) := by
  unfold IsConvexMeasureLtPred12
  split_ifs
  exacts [convex_measure_eq_lem_6614 η l, integrable_eq_zero_lem]
theorem convex_measure_eq_lem_736 : ConvexMeasureNs1140 p (sumDef_134 η Λ) :=
  convex_measure_eq_lem_5646.core_arithmetic_prop_lem_12 (sum_mem_lem_248 (p := p) fun l _ => convex_measure_eq_lem_6614 η l).1
theorem integral_le_lem_56 (l μ : ℝ) : convexMeasureDef_566 η l μ * convexMeasureDef_566 η l μ = convexMeasureDef_566 η l μ := by
  by_cases h : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, h]
theorem sum_eq_zero_lem_104 {l : ℝ} (hl : l ∈ Λ) (μ : ℝ) : convexMeasureDef_566 η l μ * sumDef_134 η Λ μ = 0 := by
  by_cases h : μ ∈ coreArithmeticDef_804 η l
  · simpa [convexMeasureDef_566, sumDef_134, h, tsub_eq_zero_iff_le] using
      Finset.single_le_sum (f := (convexMeasureDef_566 η · μ)) (fun _ _ => zero_le) hl
  · simp [convexMeasureDef_566, h]
section Disjoint
variable (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → polynomial_rings_prop_lem_12 η l ≤ lo η l')
include hd
theorem abs_eq_zero_lem_114 {l l' μ : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hμ : μ ∈ coreArithmeticDef_804 η l)
    (hμ' : μ ∈ coreArithmeticDef_804 η l') : l = l' :=
  le_antisymm (not_lt.1 fun e => lt_asymm (hμ'.2.trans_le (hd l' hl' l hl e)) hμ.1)
    (not_lt.1 fun e => lt_asymm (hμ.2.trans_le (hd l hl l' hl' e)) hμ'.1)
theorem sum_eq_zero_lem_242 {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (e : l ≠ l') (μ : ℝ) :
    convexMeasureDef_566 η l μ * convexMeasureDef_566 η l' μ = 0 := by
  by_cases h : μ ∈ coreArithmeticDef_804 η l
  · have h' : μ ∉ coreArithmeticDef_804 η l' := fun h' => e (abs_eq_zero_lem_114 hd hl hl' h h')
    simp [convexMeasureDef_566, h']
  · simp [convexMeasureDef_566, h]
theorem sum_exists_lem_276 : ∑ l ∈ Λ, convexMeasureDef_566 η l + sumDef_134 η Λ = 1 :=
  add_tsub_cancel_of_le fun μ => by
    by_cases hex : ∃ l ∈ Λ, μ ∈ coreArithmeticDef_804 η l
    · obtain ⟨l, hl, hμ⟩ := hex
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
        simpa [convexMeasureDef_566, hμ] using sum_eq_zero_lem_242 hd hl hl' e.symm μ]
      simp [convexMeasureDef_566, hμ]
    · rw [Finset.sum_apply, Finset.sum_eq_zero fun l hl => by
        simpa [convexMeasureDef_566] using fun h => hex ⟨l, hl, h⟩]
      exact zero_le
end Disjoint

theorem combinatorics_graph_lt_lem_636 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) : MatrixLinearNs1134 fun ω (q : σ × Fin n) => zmodZmodDef_58 p q.2 (E q.1 ω) :=
  hE.comp (convex_measure_eq_lem_4216 (((Equiv.refl σ).arrowCongr (.ofBijective _ (bij_zmod_eq_lem_2 n))).trans
    (Equiv.curry _ _ _).symm))
variable (D) in
def IsAbsZmodExistsPred (E : towerBound → ZMod (p ^ n)) : Set W.M.F :=
  {y | ∃ γ, (∀ i, ConvexMeasureNs1140 p (γ i)) ∧ y = convexMeasureDef_818 D n γ E}

theorem zmod_lt_lem_16 : sumDef_450 D n η Λ = convexMeasureDef_818 D n fun _ => sumDef_134 η Λ := rfl
theorem convex_measure_eq_lem_604 {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : towerBound → ZMod (p ^ n)) :
    convexMeasureDef_818 D n γ E = convexMeasureDef_818 D n γ' E :=
  convex_measure_eq_lem_5068 fun i hi => by rw [h i (Finset.mem_range.1 hi)]
variable [W.IsDense] {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E)
include hE
theorem convex_measure_eq_lem_1366 {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, ConvexMeasureNs1140 p (γ i)) (c : ℝ≥0) :
    convexMeasureDef_818 D n (c • γ) E = c • convexMeasureDef_818 D n γ E :=
  (sum_integral_mem_of_zmod_lem_6 h h c hE).2.1
theorem convex_measure_eq_zero_lem_284 : convexMeasureDef_818 D n 0 E = 0 := by
  simpa [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] using convex_measure_eq_lem_1366 (D := D) hE (fun _ => integrable_eq_zero_lem) 0
theorem convex_measure_eq_lem_5932 : CoreArithmeticNs488 (IsAbsZmodExistsPred D E) := by
  obtain ⟨𝒦, h_step_hyp_13302, mem, -⟩ :=
    D.flat (E := fun i : Fin n => zmodZmodDef_58 p i ∘ E)
      (hE.comp (convex_measure_eq_lem_4216 (.ofBijective _ (bij_zmod_eq_lem_2 n))))
  refine h_step_hyp_13302.complexAnalyticDef_118 ⟨⟨0, fun _ => integrable_eq_zero_lem, (convex_measure_eq_zero_lem_284 hE).symm⟩, ?_, ?_⟩ ?_
  · rintro a _ ⟨γ, hγ, rfl⟩
    exact ⟨a • γ, fun i => (hγ i).smul a, (convex_measure_eq_lem_1366 hE hγ a).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (sum_integral_mem_of_zmod_lem_6 hγ hγ' 0 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact h_step_hyp_13302.core_arithmetic_mem_lem_430 fun i hi => mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
theorem sum_mem_lem_490 {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, ConvexMeasureNs1140 p (γ q i)) :
    core_arithmetic_prop_lem_1546 s (fun q => convexMeasureDef_818 D n (γ q) E) = convexMeasureDef_818 D n (∑ q ∈ s, γ q) E := by
  classical
  have hf := convex_measure_eq_lem_5932 (D := D) hE
  induction s using Finset.induction_on with
  | empty => simpa using (convex_measure_eq_zero_lem_284 (D := D) hE).symm
  | insert a s ha ih =>
    have hs : ∀ i, ConvexMeasureNs1140 p ((∑ q ∈ s, γ q) i) := fun i => by
      rw [Finset.sum_apply]; exact sum_mem_lem_248 fun q _ => h q i
    rw [convex_measure_eq_lem_5106 hf ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha]
    exact ((sum_integral_mem_of_zmod_lem_6 (h a) hs 0 hE).1).symm
theorem core_arithmetic_eq_lem_9036 {l : ℝ} {j : ℕ} (hj : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l j) E) (convexMeasureDef_818 D n γ E) =
      ∑ i ∈ Finset.range j, ∫ μ, ((convexMeasureDef_566 η l μ * γ i μ : ℝ≥0) : ℝ) ∂D.m := by
  rw [(sum_integral_mem_of_zmod_lem_6 (D := D) (fun i => core_arithmetic_le_lem_6158 l j i) hγ 0 hE).2.2,
    ← Finset.sum_subset (Finset.range_mono hj)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [IsConvexMeasureLtPred12, Finset.mem_range.1 hi]
  · intro i _ hi
    simp [IsConvexMeasureLtPred12, Finset.mem_range.not.1 hi]
omit hE in
theorem integral_eq_lem_82 {l : ℝ} (h : ConvexMeasureNs1122 p η l) : ∫ μ, (convexMeasureDef_566 η l μ : ℝ) ∂D.m = absDef_16 η := by
  rw [D.convex_measure_eq_lem_2316 (le_trans (by norm_num) h.val_fld_5902)]
  exact h.integral_eq_lem_82.1
theorem convex_measure_eq_lem_4918 {l : ℝ} (h : ConvexMeasureNs1122 p η l) {j : ℕ} (hj : j ≤ n) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l j) E) (IsMvpolyPolyIdealEqZeroPred12 W E) = j * absDef_16 η := by
  rw [← convex_measure_eq_of_zmod_lem_620 (D := D) hE, core_arithmetic_eq_lem_9036 (D := D) hE hj fun _ => convex_measure_eq_lem_5646]
  simp [integral_eq_lem_82 h]
theorem convex_measure_eq_lem_5868 {l : ℝ} (h : ConvexMeasureNs1122 p η l) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l j) E) (convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l j') E) = j * absDef_16 η := by
  rw [core_arithmetic_eq_lem_9036 (D := D) hE (hj.trans hj') fun i => core_arithmetic_le_lem_6158 l j' i,
    Finset.sum_eq_card_nsmul (b := absDef_16 η) fun i hi => ?_]
  · simp
  simp only [IsConvexMeasureLtPred12, if_pos ((Finset.mem_range.1 hi).trans_le hj), integral_le_lem_56, integral_eq_lem_82 h]
theorem convex_measure_eq_zero_lem_414 {l : ℝ} (hl : l ∈ Λ) {j : ℕ} (hj : j ≤ n) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l j) E) (sumDef_450 D n η Λ E) = 0 := by
  rw [zmod_lt_lem_16, core_arithmetic_eq_lem_9036 (D := D) hE hj fun _ => convex_measure_eq_lem_736]
  simp [sum_eq_zero_lem_104 hl]
theorem matrix_linear_eq_lem_906 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → polynomial_rings_prop_lem_12 η l ≤ lo η l') {l l' : ℝ} (hl : l ∈ Λ)
    (hl' : l' ∈ Λ) (e : l ≠ l') {j : ℕ} (hj : j ≤ n) (j' : ℕ) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l j) E) (convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l' j') E) = 0 := by
  rw [core_arithmetic_eq_lem_9036 (D := D) hE hj fun i => core_arithmetic_le_lem_6158 l' j' i]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold IsConvexMeasureLtPred12
  split_ifs <;> simp [sum_eq_zero_lem_242 hd hl hl' e]
theorem convex_measure_eq_lem_3764 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → polynomial_rings_prop_lem_12 η l ≤ lo η l') :
    core_arithmetic_prop_lem_1546 Finset.univ (fun l : Λ => convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l n) E) ⊞₂ sumDef_450 D n η Λ E = IsMvpolyPolyIdealEqZeroPred12 W E := by
  rw [sum_mem_lem_490 (D := D) hE _ fun q : Λ => core_arithmetic_le_lem_6158 (η := η) q n, zmod_lt_lem_16,
    ← (sum_integral_mem_of_zmod_lem_6 (D := D) ?_ (fun _ => convex_measure_eq_lem_736) 0 hE).1, ← convex_measure_eq_of_zmod_lem_620 (D := D) hE]
  · refine convex_measure_eq_lem_604 (fun i hi => ?_) E
    simp only [Pi.add_apply, Finset.sum_apply, IsConvexMeasureLtPred12, if_pos hi, Finset.sum_coe_sort Λ (convexMeasureDef_566 η)]
    exact sum_exists_lem_276 hd
  · exact fun i => by rw [Finset.sum_apply]; exact sum_mem_lem_248 fun q _ => core_arithmetic_le_lem_6158 _ _ _
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2898
