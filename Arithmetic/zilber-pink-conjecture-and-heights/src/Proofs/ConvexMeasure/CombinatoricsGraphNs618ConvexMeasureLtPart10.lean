module
public import Mathlib
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs2
public import Proofs.ConvexMeasure.WittSubspaceNs8CardLtPred16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory

noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs2196

open AnalyticZeroFree.WittSubspaceNs8

theorem convex_measure_lt_lem_194 {g : AnalyticZeroFree.CoreArithmeticNs2422} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.absDef_114 i) (hj : μ ∈ g.absDef_114 j) :
    i = j := by
  have key : ∀ p q : ℕ, p < q → μ ∈ g.absDef_114 p → μ ∈ g.absDef_114 q → False := by
    intro p q hpq hp hq
    unfold CoreArithmeticNs2422.absDef_114 at hp hq
    have hpq' : ((p : ℝ) + 1) ≤ q := by exact_mod_cast hpq
    have he : Real.exp (((p : ℝ) + 1) * g.η) ≤ Real.exp (q * g.η) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpq' g.val_fld_6058.le)
    have := mul_le_mul_of_nonneg_left he g.val_fld_5168.le
    linarith [hp.2, hq.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hi hj).elim
  · exact h
  · exact (key j i h hj hi).elim

theorem convex_measure_le_lem_784 (A a : ℕ) (x : ℝ) : 0 ≤ AnalyticZeroFree.absDef_2 A a x ∧ AnalyticZeroFree.absDef_2 A a x ≤ 1 := by
  unfold AnalyticZeroFree.absDef_2
  exact ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem convex_measure_lt_lem_210 {B : ℕ} (hB : 2 ≤ B) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) {d : ℕ}
    (h : c < logSumDef_6 B y d) : d < artinGaloisDef_40 B c y := by
  have h_tot_deg_le_hyp_12 : d < convexMeasureDef_900 B := by
    by_contra hd
    rw [not_lt] at hd
    have h_step_hyp_27402 : (convexMeasureDef_900 B : ℝ) / 8 + 2 ≤ d := by
      have h12 : (12 : ℝ) ≤ convexMeasureDef_900 B := by
        unfold convexMeasureDef_900
        push_cast
        have : (2 : ℝ) ≤ B := by exact_mod_cast hB
        linarith
      have : (convexMeasureDef_900 B : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    rw [convex_measure_eq_zero_lem_76 hy h_step_hyp_27402] at h
    linarith
  have hsub : Finset.range (d + 1) ⊆ (Finset.range (convexMeasureDef_900 B)).filter fun i => c < logSumDef_6 B y i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h.trans_le (convex_measure_eq_lem_1124 B y (by omega))⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  unfold artinGaloisDef_40 IsCardLtPred16
  exact lt_of_lt_of_le (Nat.lt_succ_self d) (hcard.trans (le_max_right _ _))

theorem convex_measure_lt_lem_310 {B : ℕ} {c y : ℝ} {d : ℕ} (hd : 1 ≤ d) (h : d < artinGaloisDef_40 B c y) :
    c < logSumDef_6 B y d := by
  by_contra hW
  rw [not_lt] at hW
  have hsub : ((Finset.range (convexMeasureDef_900 B)).filter fun i => c < logSumDef_6 B y i) ⊆ Finset.range d := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_range]
    by_contra coreArithmeticDef_2274
    rw [not_lt] at coreArithmeticDef_2274
    have := convex_measure_eq_lem_1124 B y coreArithmeticDef_2274
    linarith [hi.2]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  unfold artinGaloisDef_40 IsCardLtPred16 at h
  rcases le_total 1 (((Finset.range (convexMeasureDef_900 B)).filter fun i => c < logSumDef_6 B y i).card) with h1 | h1
  · rw [max_eq_right h1] at h
    omega
  · rw [max_eq_left h1] at h
    omega

end AnalyticZeroFree.ConvexMeasureNs2196
