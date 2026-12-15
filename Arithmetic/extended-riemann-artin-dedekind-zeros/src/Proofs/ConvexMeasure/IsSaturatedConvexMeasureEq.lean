module

public import Proofs.ConvexMeasure.IsSaturatedCoreArithmeticNs2290
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureNs2144
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.ConvexMeasure.ConvexMeasureNs2210ConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs1400MeasurableLt
public import Proofs.ConvexMeasure.ConvexMeasureNs824SumMem250
public import Proofs.ConvexMeasure.ConvexMeasureNs1786ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.IsSaturated
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

theorem convex_measure_eq_lem_340 {n : ℕ} (s : Finset ℕ) (g : ℕ → ℕ → ℝ → ℝ≥0) (hg : ∀ k ∈ s, AnalyticZeroFree.ConvexMeasureNs1910 n (g k)) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (fun j μ => s.sup fun k => g k j μ) := by
  classical
  refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
  · have e : (fun μ => s.sup fun k => g k j μ) = s.sup (fun k => g k j) := by
      funext μ
      exact (Finset.sup_apply s (fun k => g k j) μ).symm
    show Measurable (fun μ => s.sup fun k => g k j μ)
    rw [e]
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      simp only [Finset.sup_empty]
      exact measurable_const
    · rw [← Finset.sup'_eq_sup hs]
      exact Finset.measurable_sup' hs fun k hk => (hg k hk).1 j
  · let B : ℕ → ℝ≥0 := fun k => if h : k ∈ s then (hg k h).2.1.choose else 0
    refine ⟨s.sup B, fun j μ => Finset.sup_le fun k hk => ?_⟩
    have hB : g k j μ ≤ B k := by
      simp only [B, dif_pos hk]
      exact (hg k hk).2.1.choose_spec j μ
    exact hB.trans (Finset.le_sup hk)
  · exact Finset.sup_mono_fun fun k hk => (hg k hk).2.2.1 j μ
  · show (fun μ => s.sup fun k => g k j μ) = 0
    funext μ
    refine le_antisymm (Finset.sup_le fun k hk => ?_) zero_le
    rw [(hg k hk).2.2.2 j hj]

theorem convex_measure_eq_lem_3920 (hf : CoreArithmeticNs2290 p n ϖ f) : IsConvexMeasureEqPred56 n (CoreArithmeticNs1482 r m k f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if (i : ℕ) + j < t then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · unfold CoreArithmeticNs1482
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold CoreArithmeticNs1482
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold CoreArithmeticNs1482
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem convex_measure_eq_lem_4158 : IsConvexMeasureLePred148 p (CoreArithmeticNs1482 r m k f) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · unfold CoreArithmeticNs1482
    simp only [Fin.val_succ, Fin.coe_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · unfold CoreArithmeticNs1482
    simp only [Fin.val_succ, Fin.coe_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact le_rfl

theorem convex_measure_le_lem_3550 {a : AbsAbsStruct m} (ha : IsConvexMeasureEqPred56 n a) : IsConvexMeasureEqPred56 n (core_arithmetic_eq_lem_18000 r k a) := by
  intro i
  by_cases h : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m
  · have e : core_arithmetic_eq_lem_18000 r k a i = a ⟨(i : ℕ) - k, by omega⟩ := by
      funext j μ
      simp only [core_arithmetic_eq_lem_18000, dif_pos h]
    rw [e]
    exact ha _
  · have e : core_arithmetic_eq_lem_18000 r k a i = fun _ _ => 0 := by
      funext j μ
      simp only [core_arithmetic_eq_lem_18000, dif_neg h]
    rw [e]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem convex_measure_eq_lem_6196 (hf : CoreArithmeticNs2290 p n ϖ f) : IsConvexMeasureEqPred56 n (convexMeasureDef_206 r k f) := by
  intro i
  exact convex_measure_eq_lem_340 (Finset.range (k + 1)) (fun k' => core_arithmetic_eq_lem_18000 r k' (CoreArithmeticNs1482 r (r - k') k' f) i)
    fun k' _ => convex_measure_le_lem_3550 (convex_measure_eq_lem_3920 hf) i

theorem convex_measure_eq_lem_6300 (hf : CoreArithmeticNs2290 p n ϖ f) : IsConvexMeasureEqPred56 n (IsPolynomialRingsExistsPred124 r f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((6 * r : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if j < t then ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - t) : ℕ) : ℝ≥0) else 0)).comp
        hf.measurable
  · unfold IsPolynomialRingsExistsPred124
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold IsPolynomialRingsExistsPred124
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold IsPolynomialRingsExistsPred124
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem convex_measure_le_of_zmod_lem_104 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : CoreArithmeticNs2290 p n ϖ f)
    (artin_galois_eq_lem_782 : m + k = r) {Z : towerBound → Fin (m + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    primeSumPrimeDef p n (CoreArithmeticNs1482 r m k f) (CoreArithmeticNs1482 r m k f) ≤ tensorLiouvilleDef_126 (core_arithmetic_eq_lem_134 S n ϖ m k f Z) (zmodZmodDef_46 S n (CoreArithmeticNs1482 r m k f) Z 0) :=
  ConvexMeasureNs2210.convex_measure_le_of_zmod_lem_104 S hW hp hn hϖ hf artin_galois_eq_lem_782 IsConvexMeasureExistsPred82

theorem convex_measure_eq_of_zmod_lem_596 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : CoreArithmeticNs2290 p n ϖ f)
    {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    tensorLiouvilleDef_126 (core_arithmetic_eq_lem_134 S n ϖ r 0 f Z) (IsMvpolyPolyIdealEqZeroPred12 W Z) = 5 * r * (r + 1) * AnalyticZeroFree.Cone.mass_2 p n (propIndicator f) :=
  ConvexMeasureNs1400.convex_measure_eq_of_zmod_lem_596 S hW hp hn hϖ hf IsConvexMeasureExistsPred82

theorem convex_measure_prop_lem_1542 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : CoreArithmeticNs2290 p n ϖ f) :
    Eqv (core_arithmetic_eq_lem_134 S n ϖ m k f) :=
  ConvexMeasureNs1400.convex_measure_prop_lem_1542 S hW hp hn hϖ hf

theorem convex_measure_eq_lem_4438 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : CoreArithmeticNs2290 p n ϖ f) :
    IsConvexMeasureLePred118 0 (core_arithmetic_eq_lem_134 S n ϖ r 0 f) fun Z => ((10 * r : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W Z :=
  ConvexMeasureNs1400.convex_measure_eq_lem_4438 S hW hp hn hϖ hf

theorem measurable_eq_lem_74 (hf : CoreArithmeticNs2290 p n ϖ f) : sumPrimeDef_8 p n (IsPolynomialRingsExistsPred124 r f) = 5 * r * (r + 1) * AnalyticZeroFree.Cone.mass_2 p n (propIndicator f) :=
  ConvexMeasureNs824.measurable_eq_lem_74 hf

theorem convex_measure_eq_lem_4404 (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) : convexMeasureDef_206 r r f i j μ = IsPolynomialRingsExistsPred124 r f i j μ := by
  have hi := i.isLt
  have key : ∀ k' ∈ Finset.range (r + 1), core_arithmetic_eq_lem_18000 r k' (CoreArithmeticNs1482 r (r - k') k' f) i j μ =
      if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then ((5 * r - k' + (r - (i : ℕ) - j) : ℕ) : ℝ≥0) else 0 := by
    intro k' hk'
    rw [Finset.mem_range] at hk'
    unfold core_arithmetic_eq_lem_18000 CoreArithmeticNs1482
    by_cases h1 : k' ≤ (i : ℕ)
    · rw [dif_pos ⟨h1, by omega⟩]
      simp only [h1, true_and, Fin.val_mk]
      split_ifs with h2
      · norm_cast
        omega
      · rfl
    · rw [dif_neg (by omega)]
      simp [h1]
  unfold convexMeasureDef_206
  rw [Finset.sup_congr rfl key]
  by_cases hj : j < f μ
  · apply le_antisymm
    · apply Finset.sup_le
      intro k' _
      split_ifs with h
      · unfold IsPolynomialRingsExistsPred124
        rw [if_pos hj]
        exact_mod_cast (by omega)
      · exact zero_le
    · have hmem : (i : ℕ) + j + 1 - f μ ∈ Finset.range (r + 1) := by
        rw [Finset.mem_range]; omega
      refine le_trans ?_ (Finset.le_sup (f := fun k' => if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then
        ((5 * r - k' + (r - (i : ℕ) - j) : ℕ) : ℝ≥0) else 0) hmem)
      rw [if_pos ⟨by omega, by omega⟩]
      unfold IsPolynomialRingsExistsPred124
      rw [if_pos hj]
      exact_mod_cast (by omega)
  · unfold IsPolynomialRingsExistsPred124
    rw [if_neg hj]
    exact le_antisymm (Finset.sup_le fun k' _ => by rw [if_neg (by omega)]) zero_le

theorem measurable_le_lem_56 (hf : CoreArithmeticNs2290 p n ϖ f) {k : ℕ} (hk : k < r) :
    ∃ c : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, Measurable (c i)) ∧
      (∀ i j, ∀ μ ∈ matrix_linear_eq_lem_80 p, core_arithmetic_eq_lem_18000 r (k + 1) (CoreArithmeticNs1482 r (r - (k + 1)) (k + 1) f) i j μ - c i μ ≤
        convexMeasureDef_206 r k f i j μ - c i μ) ∧
      ∀ i j, ∀ μ ∈ matrix_linear_eq_lem_80 p, min (convexMeasureDef_206 r k f i j μ) (c i μ) ≤
        min (core_arithmetic_eq_lem_18000 r (k + 1) (CoreArithmeticNs1482 r (r - (k + 1)) (k + 1) f) i j μ) (c i μ) :=
  ConvexMeasureNs1786.measurable_le_lem_56 hf hk

end ArtinDedekindLSeries.IsSaturated
