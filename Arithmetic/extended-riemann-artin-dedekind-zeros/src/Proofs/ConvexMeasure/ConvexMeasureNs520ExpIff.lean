module

public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ConePrimeZmodLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs520

open AnalyticZeroFree

def IsExpIffPred (g : CoreArithmeticNs2422) (lo hi : ℕ) : Set ℝ :=
  Set.Ioc (g.β * Real.exp ((lo : ℝ) * g.η)) (g.β * Real.exp ((hi : ℝ) * g.η))

theorem convex_measure_iff_lem_164 {g : CoreArithmeticNs2422} {lo hi i : ℕ} {μ : ℝ} (hμ : μ ∈ g.absDef_114 i) :
    μ ∈ IsExpIffPred g lo hi ↔ lo ≤ i ∧ i < hi := by
  unfold CoreArithmeticNs2422.absDef_114 at hμ
  unfold IsExpIffPred
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  constructor
  · rintro ⟨h3, h4⟩
    constructor
    · by_contra hc
      have hc' : ((i : ℝ) + 1) ≤ lo := by exact_mod_cast (by omega : i + 1 ≤ lo)
      have : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((lo : ℝ) * g.η) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc' hη.le)
      nlinarith
    · by_contra hc
      have hc' : (hi : ℝ) ≤ i := by exact_mod_cast (by omega : hi ≤ i)
      have : Real.exp ((hi : ℝ) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc' hη.le)
      nlinarith
  · rintro ⟨hlo, hhi⟩
    have hl : (lo : ℝ) ≤ i := by exact_mod_cast hlo
    have hh : (i : ℝ) + 1 ≤ hi := by exact_mod_cast (by omega : i + 1 ≤ hi)
    have e1 : Real.exp ((lo : ℝ) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl hη.le)
    have e2 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((hi : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hh hη.le)
    constructor <;> nlinarith

theorem convex_measure_mem_lem_170 (g : CoreArithmeticNs2422) (lo L : ℕ) :
    IsExpIffPred g lo (lo + L) ⊆ ⋃ k ∈ Finset.Ico lo (lo + L), g.absDef_114 k := by
  induction L with
  | zero =>
    intro μ hμ
    unfold IsExpIffPred at hμ
    obtain ⟨h1, h2⟩ := hμ
    simp only [Nat.add_zero] at h2
    linarith
  | succ L ih =>
    intro μ hμ
    unfold IsExpIffPred at hμ
    obtain ⟨h1, h2⟩ := hμ
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico]
    by_cases h_le_hyp_4354 : μ ≤ g.β * Real.exp (((lo + L : ℕ) : ℝ) * g.η)
    · have := ih ⟨h1, h_le_hyp_4354⟩
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico] at this
      obtain ⟨k, hk, hk'⟩ := this
      exact ⟨k, ⟨hk.1, by omega⟩, hk'⟩
    · refine ⟨lo + L, ⟨by omega, by omega⟩, ?_⟩
      unfold CoreArithmeticNs2422.absDef_114
      refine ⟨lt_of_not_ge h_le_hyp_4354, ?_⟩
      have : ((lo + (L + 1) : ℕ) : ℝ) = ((lo + L : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [this] at h2
      exact h2

theorem measurable_eq_lem_126 (g : CoreArithmeticNs2422) (lo hi : ℕ) : MeasurableSet (IsExpIffPred g lo hi) := measurableSet_Ioc

theorem convex_measure_prop_of_measurable_lem_60 {I : Set ℝ} (hI : MeasurableSet I) (m : ℕ) :
    ConvexMeasureNs1910 m (Cone.IsPrimeZmodLtPred4 m (I.indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold Cone.IsPrimeZmodLtPred4
    split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold Cone.IsPrimeZmodLtPred4
    split_ifs
    · exact Set.indicator_le_self' (fun _ _ => zero_le_one) μ
    · exact zero_le_one
  · unfold Cone.IsPrimeZmodLtPred4
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · unfold Cone.IsPrimeZmodLtPred4
    rw [if_neg (by omega)]

theorem convex_measure_le_lem_2576 (I : Set ℝ) (m : ℕ) : ∀ j μ, Cone.IsPrimeZmodLtPred4 m (I.indicator fun _ => (1 : ℝ≥0)) j μ ≤ 1 := by
  intro j μ
  unfold Cone.IsPrimeZmodLtPred4
  split_ifs
  · exact Set.indicator_le_self' (fun _ _ => zero_le_one) μ
  · exact zero_le_one

theorem convex_measure_eq_lem_6414 (g : CoreArithmeticNs2422) (m lo hi : ℕ) (hlh : lo ≤ hi) (hK : hi ≤ g.K) :
    g.CoreArithmeticNs2604 (Cone.IsPrimeZmodLtPred4 m ((IsExpIffPred g lo hi).indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold Cone.IsPrimeZmodLtPred4
    split_ifs
    · by_cases h : lo ≤ i ∧ i < hi
      · rw [Set.indicator_of_mem ((convex_measure_iff_lem_164 hμ).2 h), Set.indicator_of_mem ((convex_measure_iff_lem_164 hμ').2 h)]
      · rw [Set.indicator_of_notMem (fun h' => h ((convex_measure_iff_lem_164 hμ).1 h')),
          Set.indicator_of_notMem (fun h' => h ((convex_measure_iff_lem_164 hμ').1 h'))]
    · rfl
  · unfold Cone.IsPrimeZmodLtPred4
    split_ifs
    · apply Set.indicator_of_notMem
      intro core_arithmetic_prop_lem_2620
      obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hlh
      have := convex_measure_mem_lem_170 g lo L core_arithmetic_prop_lem_2620
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico] at this
      obtain ⟨k, hk, hk'⟩ := this
      exact hμ k (by omega) hk'
    · rfl

end ArtinDedekindLSeries.Filter.ConvexMeasureNs520
