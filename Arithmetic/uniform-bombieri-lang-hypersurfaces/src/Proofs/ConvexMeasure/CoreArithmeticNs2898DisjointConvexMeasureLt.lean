module

public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmetic2094
public import Proofs.CoreArithmetic.MatrixLinearNs370ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2898
open CoreArithmeticNs3666
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def IsConvexMeasureLtPred12 (η l : ℝ) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then convexMeasureDef_566 η l else 0
def sumDef_134 (η : ℝ) (Λ : Finset ℝ) : ℝ → ℝ≥0 := 1 - ∑ l ∈ Λ, convexMeasureDef_566 η l

theorem integrable_eq_zero_lem : ConvexMeasureNs1140 p 0 := ConvexMeasureNs1140.const 0
theorem convex_measure_eq_lem_5646 : ConvexMeasureNs1140 p 1 := ConvexMeasureNs1140.const 1
theorem sum_mem_lem_248 {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, ConvexMeasureNs1140 p (γ i)) :
    ConvexMeasureNs1140 p (∑ i ∈ s, γ i) := Finset.sum_induction γ _ (fun _ _ => ConvexMeasureNs1140.add) integrable_eq_zero_lem h
theorem core_arithmetic_le_lem_6158 (l : ℝ) (j i : ℕ) : ConvexMeasureNs1140 p (IsConvexMeasureLtPred12 η l j i) := by
  unfold IsConvexMeasureLtPred12
  split_ifs
  exacts [convex_measure_eq_lem_6614 η l, integrable_eq_zero_lem]
theorem convex_measure_eq_lem_736 : ConvexMeasureNs1140 p (sumDef_134 η Λ) :=
  convex_measure_eq_lem_5646.core_arithmetic_prop_lem_12 (sum_mem_lem_248 (p := p) fun l _ => convex_measure_eq_lem_6614 η l).1

theorem integral_le_lem_56 (l μ : ℝ) : convexMeasureDef_566 η l μ * convexMeasureDef_566 η l μ = convexMeasureDef_566 η l μ := by
  by_cases hμ : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, hμ]
theorem sum_eq_zero_lem_104 {l : ℝ} (hl : l ∈ Λ) (μ : ℝ) : convexMeasureDef_566 η l μ * sumDef_134 η Λ μ = 0 := by
  by_cases hμ : μ ∈ coreArithmeticDef_804 η l
  · have : convexMeasureDef_566 η l μ ≤ ∑ l ∈ Λ, convexMeasureDef_566 η l μ :=
      Finset.single_le_sum (f := (convexMeasureDef_566 η · μ)) (fun _ _ => zero_le) hl
    rw [convexMeasureDef_566, Set.indicator_of_mem hμ, Pi.one_apply] at this
    rw [sumDef_134, Pi.sub_apply, Finset.sum_apply, Pi.one_apply, tsub_eq_zero_of_le this, mul_zero]
  · rw [convexMeasureDef_566, Set.indicator_of_notMem hμ, zero_mul]

section Disjoint
variable (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → polynomial_rings_prop_lem_12 η l ≤ lo η l')
include hd
theorem abs_eq_zero_lem_114 {l l' μ : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hμ : μ ∈ coreArithmeticDef_804 η l) (hμ' : μ ∈ coreArithmeticDef_804 η l') : l = l' := by
  rcases lt_trichotomy l l' with h | h | h
  exacts [absurd ((hμ.2.trans_le (hd l hl l' hl' h)).trans hμ'.1) (lt_irrefl μ), h,
    absurd ((hμ'.2.trans_le (hd l' hl' l hl h)).trans hμ.1) (lt_irrefl μ)]
theorem sum_eq_zero_lem_242 {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (e : l ≠ l') (μ : ℝ) : convexMeasureDef_566 η l μ * convexMeasureDef_566 η l' μ = 0 := by
  by_cases hμ : μ ∈ coreArithmeticDef_804 η l
  · rw [convexMeasureDef_566, convexMeasureDef_566, Set.indicator_of_notMem fun hμ' => e (abs_eq_zero_lem_114 hd hl hl' hμ hμ'), mul_zero]
  · rw [convexMeasureDef_566, Set.indicator_of_notMem hμ, zero_mul]
theorem sum_exists_lem_276 : ∑ l ∈ Λ, convexMeasureDef_566 η l + sumDef_134 η Λ = 1 := by
  funext μ
  rw [sumDef_134, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  refine add_tsub_cancel_of_le ?_
  by_cases hμ : ∃ l ∈ Λ, μ ∈ coreArithmeticDef_804 η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    rw [Finset.sum_eq_single_of_mem (f := (convexMeasureDef_566 η · μ)) l hl fun l' hl' e =>
      Set.indicator_of_notMem (fun hμ' => e (abs_eq_zero_lem_114 hd hl' hl hμ' hμ)) _]
    exact (Set.indicator_of_mem hμ _).le
  · rw [Finset.sum_eq_zero (f := (convexMeasureDef_566 η · μ)) fun l hl =>
      Set.indicator_of_notMem (fun hμ' => hμ ⟨l, hl, hμ'⟩) _]
    exact zero_le
end Disjoint

theorem combinatorics_graph_lt_lem_636 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) : MatrixLinearNs1134 fun ω (q : σ × Fin n) => zmodZmodDef_58 p q.2 (E q.1 ω) :=
  hE.comp (convex_measure_eq_lem_4216 ((Equiv.piCongrRight fun _ => Equiv.ofBijective _ (bij_zmod_eq_lem_2 (p := p) n)).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))

variable (D) in
def IsAbsZmodExistsPred (E : towerBound → ZMod (p ^ n)) : Set W.M.F := {y | ∃ γ, (∀ i, ConvexMeasureNs1140 p (γ i)) ∧ y = convexMeasureDef_818 D n γ E}

theorem zmod_lt_lem_16 : sumDef_450 D n η Λ = convexMeasureDef_818 D n fun _ => sumDef_134 η Λ := rfl
theorem convex_measure_eq_lem_604 {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : towerBound → ZMod (p ^ n)) :
    convexMeasureDef_818 D n γ E = convexMeasureDef_818 D n γ' E := convex_measure_eq_lem_5068 fun i hi => by rw [h i (Finset.mem_range.1 hi)]

variable [W.IsDense] {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E)
include hE
theorem convex_measure_eq_lem_1366 {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, ConvexMeasureNs1140 p (γ i)) (c : ℝ≥0) :
    convexMeasureDef_818 D n (c • γ) E = c • convexMeasureDef_818 D n γ E := (sum_integral_mem_of_zmod_lem_6 h h c hE).2.1
theorem convex_measure_eq_zero_lem_284 : convexMeasureDef_818 D n 0 E = 0 := by
  simpa using convex_measure_eq_lem_1366 (D := D) hE (γ := 0) (fun _ => integrable_eq_zero_lem) 0

theorem convex_measure_eq_lem_5932 : CoreArithmeticNs488 (IsAbsZmodExistsPred D E) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun i : Fin n => zmodZmodDef_58 p i ∘ E)
    (hE.comp (convex_measure_eq_lem_4216 (Equiv.ofBijective _ (bij_zmod_eq_lem_2 (p := p) n))))
  refine flat.complexAnalyticDef_118 ⟨⟨0, fun _ => integrable_eq_zero_lem, (convex_measure_eq_zero_lem_284 hE).symm⟩, ?_, ?_⟩ ?_
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨c • γ, fun i => (hγ i).smul c, (convex_measure_eq_lem_1366 hE hγ c).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (sum_integral_mem_of_zmod_lem_6 hγ hγ' 1 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact flat.core_arithmetic_mem_lem_430 fun i hi => mem _ ⟨i, Finset.mem_range.1 hi⟩ (hγ i)

theorem sum_mem_lem_490 {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, ConvexMeasureNs1140 p (γ q i)) :
    core_arithmetic_prop_lem_1546 s (fun q => convexMeasureDef_818 D n (γ q) E) = convexMeasureDef_818 D n (∑ q ∈ s, γ q) E := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [convex_measure_eq_zero_lem_830, Finset.sum_empty, convex_measure_eq_zero_lem_284 hE]
  | insert a s ha ih =>
    rw [convex_measure_eq_lem_5106 (convex_measure_eq_lem_5932 hE) ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha,
      (sum_integral_mem_of_zmod_lem_6 (h a) (fun i => Finset.sum_apply i s γ ▸ sum_mem_lem_248 fun q _ => h q i) 1 hE).1]

theorem core_arithmetic_eq_lem_9036 {l : ℝ} {j : ℕ} (hj : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l j) E) (convexMeasureDef_818 D n γ E) =
      ∑ i ∈ Finset.range j, ∫ μ, ((convexMeasureDef_566 η l μ * γ i μ : ℝ≥0) : ℝ) ∂D.m := by
  rw [(sum_integral_mem_of_zmod_lem_6 (core_arithmetic_le_lem_6158 l j) hγ 1 hE).2.2, ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by
    simp [IsConvexMeasureLtPred12, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by simp [IsConvexMeasureLtPred12, Finset.mem_range.1 hi]

omit hE in
theorem integral_eq_lem_82 {l : ℝ} (h : ConvexMeasureNs1122 p η l) : ∫ μ, (convexMeasureDef_566 η l μ : ℝ) ∂D.m = absDef_16 η := by
  rw [D.convex_measure_eq_lem_2316 (le_trans (by norm_num) h.val_fld_5902), h.integral_eq_lem_82.1]

theorem convex_measure_eq_lem_4918 {l : ℝ} (h : ConvexMeasureNs1122 p η l) {j : ℕ} (hj : j ≤ n) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l j) E) (IsMvpolyPolyIdealEqZeroPred12 W E) = j * absDef_16 η := by
  rw [← convex_measure_eq_of_zmod_lem_620 (D := D) hE, core_arithmetic_eq_lem_9036 hE hj fun _ => convex_measure_eq_lem_5646]
  simp [integral_eq_lem_82 h]
theorem convex_measure_eq_lem_5868 {l : ℝ} (h : ConvexMeasureNs1122 p η l) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l j) E) (convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l j') E) = j * absDef_16 η := by
  rw [core_arithmetic_eq_lem_9036 hE (hj.trans hj') (core_arithmetic_le_lem_6158 l j'), Finset.sum_congr rfl fun i hi => by
    rw [IsConvexMeasureLtPred12, ite_eq_left ((Finset.mem_range.1 hi).trans_le hj)]]
  simp only [integral_le_lem_56, integral_eq_lem_82 h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
theorem convex_measure_eq_zero_lem_414 {l : ℝ} (hl : l ∈ Λ) {j : ℕ} (hj : j ≤ n) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l j) E) (sumDef_450 D n η Λ E) = 0 := by
  rw [zmod_lt_lem_16, core_arithmetic_eq_lem_9036 hE hj fun _ => convex_measure_eq_lem_736]
  simp [sum_eq_zero_lem_104 hl]
theorem matrix_linear_eq_lem_906 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → polynomial_rings_prop_lem_12 η l ≤ lo η l') {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ)
    (e : l ≠ l') {j : ℕ} (hj : j ≤ n) (j' : ℕ) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l j) E) (convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l' j') E) = 0 := by
  rw [core_arithmetic_eq_lem_9036 hE hj (core_arithmetic_le_lem_6158 l' j')]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold IsConvexMeasureLtPred12
  split_ifs <;> simp [sum_eq_zero_lem_242 hd hl hl' e]

theorem convex_measure_eq_lem_3764 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → polynomial_rings_prop_lem_12 η l ≤ lo η l') :
    core_arithmetic_prop_lem_1546 Finset.univ (fun l : Λ => convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l n) E) ⊞₂ sumDef_450 D n η Λ E = IsMvpolyPolyIdealEqZeroPred12 W E := by
  rw [sum_mem_lem_490 hE _ fun (l : Λ) => core_arithmetic_le_lem_6158 l n, zmod_lt_lem_16, ← (sum_integral_mem_of_zmod_lem_6 (fun i => Finset.sum_apply i _
    (fun l : Λ => IsConvexMeasureLtPred12 η l n) ▸ sum_mem_lem_248 fun l _ => core_arithmetic_le_lem_6158 l n i) (fun _ => convex_measure_eq_lem_736) 1 hE).1,
    ← convex_measure_eq_of_zmod_lem_620 (D := D) hE]
  refine convex_measure_eq_lem_604 (fun i hi => ?_) E
  rw [Pi.add_apply, Finset.sum_apply, ← sum_exists_lem_276 hd, ← Finset.sum_coe_sort Λ]
  simp only [IsConvexMeasureLtPred12, ite_eq_left hi]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2898
