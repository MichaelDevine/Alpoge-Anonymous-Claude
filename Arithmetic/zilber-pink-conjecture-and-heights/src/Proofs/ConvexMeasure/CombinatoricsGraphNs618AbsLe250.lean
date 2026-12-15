module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod324
public import Proofs.CoreArithmetic.ConvexMeasureNs60SumZmodZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs1652
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {N : Finset (OnePoint (ZMod p))} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}

theorem abs_le_lem_250 {μ : ℝ} (h : μ ∈ matrix_linear_eq_lem_80 p) : 0 < μ := by
  unfold PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 at h
  exact lt_trans (by norm_num) h.1

theorem abs_le_lem_2228 (x y μ : ℝ) : |(2 * min x μ - x) - (2 * min y μ - y)| ≤ |x - y| := by
  have h1 := le_abs_self (x - y)
  have h2 := neg_abs_le (x - y)
  rw [abs_le]
  rcases le_total x μ with hx | hx <;> rcases le_total y μ with hy | hy <;>
    simp only [min_eq_left, min_eq_right, hx, hy] <;> constructor <;> linarith

theorem abs_sum_le_of_zmod_lem_2 (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m m' : ℕ) (μ : ℝ) :
    |(sumZmodZmodDef_20 N d m μ : ℝ) - sumZmodZmodDef_20 N d' m' μ| ≤ ∑ v ∈ N, |(d v m μ : ℝ) - d' v m' μ| := by
  rw [sumZmodZmodDef_20, sumZmodZmodDef_20, Real.coe_toNNReal', Real.coe_toNNReal']
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show (∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ) - 2 * μ) -
      (∑ v ∈ N, (2 * min (d' v m' μ : ℝ) μ - d' v m' μ) - 2 * μ) =
      ∑ v ∈ N, ((2 * min (d v m μ : ℝ) μ - d v m μ) - (2 * min (d' v m' μ : ℝ) μ - d' v m' μ)) by
    simp only [Finset.sum_sub_distrib]; ring]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => abs_le_lem_2228 _ _ _)

theorem abs_sum_le_lem_128 (ha : ∀ v, ConvexMeasureNs1910 n (a v)) (hc : ∀ v, ConvexMeasureNs1910 n (c v)) (m : ℕ) (μ : ℝ) :
    (∑ v ∈ N, ((a v (m + 1) μ : ℝ) + c v (m + 1) μ)) +
        |(sumZmodZmodDef_20 N (a - c) (m + 1) μ : ℝ) - sumZmodZmodDef_20 N (a - c) m μ| ≤ ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) := by
  have hl := abs_sum_le_of_zmod_lem_2 (N := N) (a - c) (a - c) (m + 1) m μ
  have core_arithmetic_eq_lem_15176 : ∀ v ∈ N, |((a - c) v (m + 1) μ : ℝ) - (a - c) v m μ| ≤
      ((a v m μ : ℝ) + c v m μ) - ((a v (m + 1) μ : ℝ) + c v (m + 1) μ) := by
    intro v _
    have h1 : (a v (m + 1) μ : ℝ) ≤ a v m μ := by exact_mod_cast (ha v).2.2.1 m μ
    have h2 : (c v (m + 1) μ : ℝ) ≤ c v m μ := by exact_mod_cast (hc v).2.2.1 m μ
    simp only [Pi.sub_apply, NNReal.coe_sub_def]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [abs_le]; constructor <;> linarith
  have hs := Finset.sum_le_sum core_arithmetic_eq_lem_15176
  rw [Finset.sum_sub_distrib] at hs
  linarith

theorem measurable_eq_of_zmod_lem (ha : ∀ v, ConvexMeasureNs1910 n (a v)) (hc : ∀ v, ConvexMeasureNs1910 n (c v)) (m : ℕ) :
    Measurable fun μ => sumZmodZmodDef_20 N (a - c) m μ := by
  have hd : ∀ v, Measurable fun μ => ((a - c) v m μ : ℝ) := fun v =>
    (((ha v).1 m).sub ((hc v).1 m)).coe_nnreal_real
  unfold sumZmodZmodDef_20
  exact ((Finset.measurable_sum N fun v _ => (measurable_const.mul ((hd v).min measurable_id)).sub (hd v)).sub
    (measurable_const.mul measurable_id)).real_toNNReal

theorem convex_measure_eq_zero_lem_652 (ha : ∀ v, ConvexMeasureNs1910 n (a v)) (hc : ∀ v, ConvexMeasureNs1910 n (c v)) {m : ℕ} (hm : n ≤ m)
    {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) : sumZmodZmodDef_20 N (a - c) m μ = 0 ∧ ∀ v, a v m μ = 0 ∧ c v m μ = 0 := by
  have hz : ∀ v, a v m μ = 0 ∧ c v m μ = 0 := fun v =>
    ⟨congrFun ((ha v).2.2.2 m hm) μ, congrFun ((hc v).2.2.2 m hm) μ⟩
  have h0 := abs_le_lem_250 hμ
  refine ⟨?_, hz⟩
  rw [sumZmodZmodDef_20, Real.toNNReal_eq_zero]
  have : ∀ v ∈ N, (2 * min ((a - c) v m μ : ℝ) μ - (a - c) v m μ) = 0 := by
    intro v _
    simp only [Pi.sub_apply, (hz v).1, (hz v).2, tsub_zero, NNReal.coe_zero, min_eq_left h0.le, mul_zero,
      sub_zero]
  rw [Finset.sum_eq_zero this]
  linarith

theorem card_eq_lem_404 {a₀ c₀ : ℕ → ℝ → ℝ≥0} (hk : 3 ≤ N.card) (m : ℕ) {μ : ℝ} (h0 : 0 < μ)
    (hcle : c₀ m μ ≤ a₀ m μ)
    (hd : a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    (sumZmodZmodDef_20 N ((fun _ => a₀) - fun _ => c₀) m μ : ℝ) =
        (if a₀ m μ = c₀ m μ then 0 else N.card * ((a₀ m μ : ℝ) - c₀ m μ) - 2 * μ) ∧
      (zmodZmodDef_270 N ((fun _ => a₀) - fun _ => c₀) m μ : ℝ) =
        (if a₀ m μ = c₀ m μ then 0 else N.card * ((a₀ m μ : ℝ) - c₀ m μ) - 2 * μ) := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have h_step_hyp_3686 : ((a₀ m μ - c₀ m μ : ℝ≥0) : ℝ) = a₀ m μ - c₀ m μ := NNReal.coe_sub hcle
  have hI : (sumZmodZmodDef_20 N ((fun _ => a₀) - fun _ => c₀) m μ : ℝ) =
      max ((N.card : ℝ) * (2 * min ((a₀ m μ : ℝ) - c₀ m μ) μ - ((a₀ m μ : ℝ) - c₀ m μ)) - 2 * μ) 0 := by
    rw [sumZmodZmodDef_20, Real.coe_toNNReal']
    simp only [Pi.sub_apply, h_step_hyp_3686, Finset.sum_const, nsmul_eq_mul]
  have hS : (zmodZmodDef_270 N ((fun _ => a₀) - fun _ => c₀) m μ : ℝ) =
      μ * (zmodZmodDef_264 N ((a₀ m μ - c₀ m μ) / μ.toNNReal) : ℝ) := by
    rw [zmodZmodDef_270, NNReal.coe_mul, Real.coe_toNNReal _ h0.le]
    rfl
  have hω : (((a₀ m μ - c₀ m μ) / μ.toNNReal : ℝ≥0) : ℝ) = ((a₀ m μ : ℝ) - c₀ m μ) / μ := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ h0.le, h_step_hyp_3686]
  split_ifs with he
  · have hz : a₀ m μ - c₀ m μ = 0 := by rw [he, tsub_self]
    have hz' : ((a₀ m μ : ℝ) - c₀ m μ) = 0 := by rw [he, sub_self]
    refine ⟨?_, ?_⟩
    · rw [hI, hz', min_eq_left h0.le]
      simp only [mul_zero, sub_zero, zero_sub]
      exact max_eq_right (by linarith)
    · rw [hS, hz, zero_div]
      have := sum_le_lem_710 N (fun _ => (0 :   ℝ≥0))
      simp only [Finset.sum_const_zero, nonpos_iff_eq_zero] at this
      rw [show zmodZmodDef_264 N 0 = zmodZmodDef_106 N (fun _ => (0 : ℝ≥0)) from rfl, this, NNReal.coe_zero, mul_zero]
  · obtain ⟨h1, h2⟩ := hd.resolve_left he
    have abs_exists_lem_270 : 2 * μ ≤ N.card * ((a₀ m μ : ℝ) - c₀ m μ) := by
      have := (div_le_iff₀ core_arithmetic_exists_lem_758).mp h1; linarith
    refine ⟨?_, ?_⟩
    · have e : (N.card : ℝ) * (2 * ((a₀ m μ : ℝ) - c₀ m μ) - ((a₀ m μ : ℝ) - c₀ m μ)) - 2 * μ =
          N.card * ((a₀ m μ : ℝ) - c₀ m μ) - 2 * μ := by ring
      rw [hI, min_eq_left h2, e]
      exact max_eq_left (by linarith)
    · rw [hS, PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570.card_le_lem_454 N _ ?_ ?_, hω]
      · field_simp
      · rw [hω, ← mul_div_assoc, le_div_iff₀ h0]; linarith
      · rw [← NNReal.coe_le_coe, hω, NNReal.coe_one, div_le_one h0]; exact h2

theorem convex_measure_eq_of_zmod_lem_276 (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (sumZmodZmodDef_20 N d m μ : ℝ) = μ * max (AnalyticZeroFree.ConvexMeasureNs60.sumZmodZmodDef_14 N fun v => d v m μ / μ.toNNReal) 0 := by
  have hc : ∀ x : ℝ≥0, ((x / μ.toNNReal : ℝ≥0) : ℝ) = x / μ := by
    intro x; rw [NNReal.coe_div, Real.coe_toNNReal _ hμ.le]
  have key : ∀ x : ℝ, μ * (2 * min (x / μ) 1 - x / μ) = 2 * min x μ - x := by
    intro x
    rw [mul_sub, ← mul_assoc, mul_comm μ 2, mul_assoc, mul_min_of_nonneg _ _ hμ.le,
      mul_div_cancel₀ _ hμ.ne', mul_one]
  rw [sumZmodZmodDef_20, Real.coe_toNNReal', mul_max_of_nonneg _ _ hμ.le, mul_zero, AnalyticZeroFree.ConvexMeasureNs60.sumZmodZmodDef_14, mul_sub,
    Finset.mul_sum]
  simp only [hc, key]
  ring_nf

theorem sum_le_of_card_zmod_lem_2 (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (sumZmodZmodDef_20 N d m μ : ℝ) ≤ ∑ v ∈ N, (d v m μ : ℝ) := by
  rw [sumZmodZmodDef_20, Real.coe_toNNReal']
  apply max_le
  · have : ∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ) ≤ ∑ v ∈ N, (d v m μ : ℝ) :=
      Finset.sum_le_sum fun v _ => by linarith [min_le_left (d v m μ : ℝ) μ]
    linarith
  · exact Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _

theorem sum_le_lem_850 (m : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    sumZmodZmodDef_20 N (a - c) m μ ≤ ∑ v ∈ N, (a v m μ + c v m μ) := by
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine (sum_le_of_card_zmod_lem_2 _ m hμ).trans (Finset.sum_le_sum fun v _ => ?_)
  have : (a - c) v m μ ≤ a v m μ + c v m μ := by
    simp only [Pi.sub_apply]; exact tsub_le_self.trans le_self_add
  exact_mod_cast this

end AnalyticZeroFree.Cone.ConvexMeasureNs1652
