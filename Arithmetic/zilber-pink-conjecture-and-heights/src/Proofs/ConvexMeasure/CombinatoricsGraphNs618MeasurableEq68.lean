module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeZmodLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CombinatoricsGraphLt
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq
public import Proofs.ConvexMeasure.MatrixLinearNs370SurjZmodLe
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart55
public import Proofs.ConvexMeasure.ConvexMeasureNs198IntegrableSuppEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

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

theorem measurable_eq_lem_68 : MeasurableSet (matrix_linear_eq_lem_80 p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (convex_measure_subset_lem_40 (p := p)).1.1

theorem measurable_sum_mem_lem {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) : CombinatoricsGraphNs812 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨⟨hf.indicator measurable_eq_lem_68, ⟨B, ?_⟩⟩, fun μ hμ => Set.indicator_of_notMem hμ f⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self (matrix_linear_eq_lem_80 p) f μ).trans (hB μ)

abbrev IsZmodEqPred32 (a : ℕ → ℝ → ℝ≥0) (p m : ℕ) : ℝ → ℝ≥0 := AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - a (m + 1))

theorem convex_measure_eq_lem_476 (ha : ConvexMeasureNs1910 n a) (m : ℕ) : CombinatoricsGraphNs812 p (IsZmodEqPred32 a p m) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact measurable_sum_mem_lem ((hm m).sub (hm (m + 1))) ⟨B, fun μ => tsub_le_self.trans (hB m μ)⟩

theorem convex_measure_eq_lem_460 (ha : ConvexMeasureNs1910 n a) (m : ℕ) : CombinatoricsGraphNs812 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact measurable_sum_mem_lem (hm m) ⟨B, hB m⟩

theorem abs_eq_lem_598 : primeZmodDef_20 S n a E = core_arithmetic_prop_lem_1546 (Finset.range n) fun m => S.G (IsZmodEqPred32 a p m) n (m + 1) E := rfl

theorem abs_lt_lem_108 : ConvexMeasureConeNs22 {x | Cone (S.complex_analytic_eq_lem_98 n E) x} :=
  ⟨Cone.zero, fun c _ hx => Cone.smul c hx, fun _ hx _ hy => Cone.box hx hy⟩

theorem convex_measure_eq_lem_7010 (ha : ConvexMeasureNs1910 n a) {m : ℕ} (hm : m < n) : Cone (S.complex_analytic_eq_lem_98 n E) (S.G (IsZmodEqPred32 a p m) n (m + 1) E) :=
  Cone.gen (Or.inl ⟨_, _, convex_measure_eq_lem_476 ha m, hm, rfl⟩)

theorem zmod_eq_lem_782 (ha : ConvexMeasureNs1910 n a) : Cone (S.complex_analytic_eq_lem_98 n E) (primeZmodDef_20 S n a E) := by
  rw [abs_eq_lem_598]
  exact (abs_lt_lem_108 S).core_arithmetic_prop_lem_1546 fun m hm => convex_measure_eq_lem_7010 S ha (Finset.mem_range.1 hm)

abbrev artin_galois_mem_lem_1062 (S : WittSubspaceNs1120 D) (n : ℕ) (E : towerBound → ZMod (p ^ n)) : Set W.M.F := {x | Cone (S.complex_analytic_eq_lem_98 n E) x}

theorem convex_measure_mem_lem_132 (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) (m : ℕ) : IsZmodEqPred32 (a + b) p m = IsZmodEqPred32 a p m + IsZmodEqPred32 b p m := by
  funext μ
  simp only [IsZmodEqPred32, AnalyticZeroFree.core_arithmetic_prop_lem_2, Pi.add_apply]
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [Set.indicator_of_mem h, Pi.sub_apply, Pi.add_apply]
    exact (tsub_add_tsub_comm (ha.2.2.1 m μ) (hb.2.2.1 m μ)).symm
  · simp [Set.indicator_of_notMem h]

theorem convex_measure_eq_zero_lem_278 (t : ℝ≥0) (m : ℕ) : IsZmodEqPred32 (t • a) p m = t • IsZmodEqPred32 a p m := by
  funext μ
  simp only [IsZmodEqPred32, AnalyticZeroFree.core_arithmetic_prop_lem_2, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p
  · simp [Set.indicator_of_mem h, mul_tsub]
  · simp [Set.indicator_of_notMem h]

theorem convex_measure_eq_zero_lem_642 (j : ℕ) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) : S.G 0 n j E = 0 := by
  have h := S.matrix_linear_eq_lem_7334 (CombinatoricsGraphNs812.mvpoly_poly_eq_lem_20 (p := p)) 0 hj hE
  simpa using h

theorem sum_mem_lem_2182 (X : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (X i - X n) = ∑ m ∈ Finset.range n, ((m : ℝ) + 1) * (X m - X (m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∑ i ∈ Finset.range n, (X i - X (n + 1)) =
        ∑ i ∈ Finset.range n, (X i - X n) + n * (X n - X (n + 1)) := by
      rw [Finset.sum_congr rfl fun i _ => (show X i - X (n + 1) = (X i - X n) + (X n - X (n + 1)) by ring),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h, ih]
    push_cast
    ring

theorem sum_mem_lem_1384 (X Y : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range n, ∑ m' ∈ Finset.range n,
        (((min m m' : ℕ) : ℝ) + 1) * ((X m - X (m + 1)) * (Y m' - Y (m' + 1))) =
      ∑ i ∈ Finset.range n, (X i - X n) * (Y i - Y n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ m ∈ Finset.range n, (((min m n : ℕ) : ℝ) + 1) * ((X m - X (m + 1)) * (Y n - Y (n + 1))) =
        (Y n - Y (n + 1)) * ∑ i ∈ Finset.range n, (X i - X n) := by
      rw [sum_mem_lem_2182, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [min_eq_left (Finset.mem_range.1 hm).le]
      ring
    have h2 : ∑ m' ∈ Finset.range n, (((min n m' : ℕ) : ℝ) + 1) * ((X n - X (n + 1)) * (Y m' - Y (m' + 1))) =
        (X n - X (n + 1)) * ∑ i ∈ Finset.range n, (Y i - Y n) := by
      rw [sum_mem_lem_2182, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [min_eq_right (Finset.mem_range.1 hm).le]
      ring
    have h3 : ∑ i ∈ Finset.range n, (X i - X (n + 1)) * (Y i - Y (n + 1)) =
        ∑ i ∈ Finset.range n, (X i - X n) * (Y i - Y n) + (Y n - Y (n + 1)) * ∑ i ∈ Finset.range n, (X i - X n) +
          (X n - X (n + 1)) * ∑ i ∈ Finset.range n, (Y i - Y n) + n * ((X n - X (n + 1)) * (Y n - Y (n + 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      rw [show (n : ℝ) * ((X n - X (n + 1)) * (Y n - Y (n + 1))) =
        ∑ _i ∈ Finset.range n, ((X n - X (n + 1)) * (Y n - Y (n + 1))) by simp]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    conv_lhs => simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ, h3]
    rw [ih, h1, h2, min_self]
    push_cast
    ring

theorem core_arithmetic_le_lem_102 {γ γ' : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') :
    Integrable (fun μ => (γ μ : ℝ) * γ' μ) (zmodDef_38 p) := by
  have := ConvexMeasureNs1140.integrable_supp_eq_lem (m := zmodDef_38 p) ArtinGaloisNs1612.convex_measure_eq_zero_lem_476 (h.mul h')
  simpa using this

theorem matrix_linear_exists_lem_1090 {γ : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) : Integrable (fun μ => (γ μ : ℝ)) (zmodDef_38 p) :=
  ConvexMeasureNs1140.integrable_supp_eq_lem (m := zmodDef_38 p) ArtinGaloisNs1612.convex_measure_eq_zero_lem_476 h

theorem convex_measure_eq_lem_5970 (ha : ConvexMeasureNs1910 n a) (m : ℕ) (μ : ℝ) :
    (IsZmodEqPred32 a p m μ : ℝ) = (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m) μ : ℝ) - AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (m + 1)) μ := by
  simp only [IsZmodEqPred32, AnalyticZeroFree.core_arithmetic_prop_lem_2]
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p
  · simp [Set.indicator_of_mem h, NNReal.coe_sub (ha.2.2.1 m μ)]
  · simp [Set.indicator_of_notMem h]

theorem measurable_exists_lem_2 (ha : ConvexMeasureNs1910 n a) (μ : ℝ) : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a n) μ = 0 := by
  simp [ha.2.2.2 n le_rfl, AnalyticZeroFree.core_arithmetic_prop_lem_2]

theorem convex_measure_prop_of_measurable_lem_60 {γ : ℝ → ℝ≥0} {j : ℕ} (h_step_hyp_26646 : Measurable γ) (h_le_hyp_5350 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B)
    (hj : j ≤ n) : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 j γ) := by
  obtain ⟨B, hB⟩ := h_le_hyp_5350
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold IsPrimeZmodLtPred4; split_ifs
    · exact h_step_hyp_26646
    · exact measurable_const
  · unfold IsPrimeZmodLtPred4; split_ifs
    · exact hB μ
    · exact bot_le
  · unfold IsPrimeZmodLtPred4; split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (Nat.lt_of_succ_lt h1) h2
    · exact bot_le
    · exact le_rfl
  · unfold IsPrimeZmodLtPred4; rw [if_neg (by omega)]

theorem convex_measure_eq_lem_7092 (γ : ℝ → ℝ≥0) (k m : ℕ) :
    IsZmodEqPred32 (IsPrimeZmodLtPred4 (k + 1) γ) p m = if m = k then AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ else 0 := by
  funext μ
  simp only [IsZmodEqPred32, AnalyticZeroFree.core_arithmetic_prop_lem_2, IsPrimeZmodLtPred4]
  by_cases artin_galois_eq_lem_782 : m = k
  · subst artin_galois_eq_lem_782; simp
  · rcases Nat.lt_or_gt_of_ne artin_galois_eq_lem_782 with h | h
    · rw [if_pos (by omega), if_pos (by omega), if_neg artin_galois_eq_lem_782]; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg artin_galois_eq_lem_782]; simp

end AnalyticZeroFree.Cone
