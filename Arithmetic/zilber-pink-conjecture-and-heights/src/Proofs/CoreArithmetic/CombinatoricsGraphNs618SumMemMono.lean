module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Exp32

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree

namespace CoreArithmeticNs2280

theorem sum_mem_of_mono_lem_2 {x : ℕ → ℝ} (hx : Monotone x) {a b : ℕ} (hab : a ≤ b) (μ : ℝ) :
    ∑ i ∈ Finset.Ico a b, (Set.Ioc (x i) (x (i + 1))).indicator (1 : ℝ → ℝ≥0) μ =
      (Set.Ioc (x a) (x b)).indicator (1 : ℝ → ℝ≥0) μ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, ← Set.Ioc_union_Ioc_eq_Ioc (hx hab) (hx b.le_succ),
      Set.indicator_union_of_disjoint (Set.Ioc_disjoint_Ioc_of_le le_rfl)]

end CoreArithmeticNs2280

namespace TowerConstants
variable {g : CoreArithmeticNs2422} {L : ℕ} (t : TowerConstants g L)

theorem core_arithmetic_le_lem_286 {i j : ℕ} (hij : i ≤ j) (hj : j < L) : t.card_le_lem_910 i ≤ t.card_le_lem_910 j := by
  unfold card_le_lem_910
  rw [t.flat i (lt_of_le_of_lt hij hj), t.flat j hj]
  exact Nat.sub_le_sub_left (t.anti (by omega)) _

theorem core_arithmetic_iff_lem_860 (i : ℕ) : t.card_le_lem_910 i ≤ t.n :=
  (Nat.sub_le _ _).trans (t.anti (Nat.zero_le i))

theorem core_arithmetic_iff_lem_198 (d : ℕ) : ∃ a ≤ L, ∀ i < L, (d < t.card_le_lem_910 i ↔ a ≤ i) := by
  classical
  have h : ∃ i, L ≤ i ∨ d < t.card_le_lem_910 i := ⟨L, Or.inl le_rfl⟩
  refine ⟨Nat.find h, Nat.find_min' h (Or.inl le_rfl), fun i hi => ⟨fun hd => Nat.find_min' h (Or.inr hd),
    fun hai => ?_⟩⟩
  rcases Nat.find_spec h with hL | hd
  · omega
  · exact lt_of_lt_of_le hd (t.core_arithmetic_le_lem_286 hai hi)

end TowerConstants

theorem TowerConstants.exp_mono_sum_exists_lem {g : CoreArithmeticNs2422} {L : ℕ} (t : TowerConstants g L) {n' : ℕ} (hn : t.n ≤ n')
    (hL : L ≤ g.K) :
    ∃ p : ℕ → ℝ, Monotone p ∧ (∀ d, g.β ≤ p d) ∧ (∀ d, ∃ i ≤ L, p d = g.β * Real.exp (i * g.η)) ∧
      p n' = g.convexMeasureDef_266 L ∧
      t.IsSumLtPred4 L = ∑ d ∈ Finset.range n', core_arithmetic_prop_of_matrix_lem (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
  classical
  choose a h_lt_hyp_154 ha using t.core_arithmetic_iff_lem_198
  set x : ℕ → ℝ := fun i => g.β * Real.exp (i * g.η) with h_step_hyp_6264
  have hx : Monotone x := fun i j hij =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) g.val_fld_6058.le)) g.val_fld_5168.le
  have h_mono_hyp_10 : Monotone a := by
    intro d d' hdd'
    by_cases h : a d' < L
    · exact (ha d (a d') h).mp (lt_of_le_of_lt hdd' ((ha d' (a d') h).mpr le_rfl))
    · exact (h_lt_hyp_154 d).trans (not_lt.mp h)
  have h_ne_hyp_422 : a n' = L := by
    refine le_antisymm (h_lt_hyp_154 n') (not_lt.mp fun h => ?_)
    have h1 := (ha n' (a n') h).mpr le_rfl
    have h2 := t.core_arithmetic_iff_lem_860 (a n')
    omega
  have matrix_linear_eq_lem_7668 : Monotone fun d => x (a d) := hx.comp h_mono_hyp_10
  have h_eq_hyp_7156 : ∀ i, g.absDef_114 i = Set.Ioc (x i) (x (i + 1)) := fun i => by
    simp [CoreArithmeticNs2422.absDef_114, x]
  refine ⟨fun d => x (a d), matrix_linear_eq_lem_7668, fun d => ?_, fun d => ⟨a d, h_lt_hyp_154 d, rfl⟩, ?_, ?_⟩
  · simpa [x] using hx (Nat.zero_le (a d))
  · show x (a n') = _
    rw [h_ne_hyp_422]
    rfl
  · funext m μ
    have hL' : t.IsSumLtPred4 L m μ = (Set.Ioc (x (a m)) (x L)).indicator (1 : ℝ → ℝ≥0) μ := by
      simp only [TowerConstants.IsSumLtPred4]
      rw [← Finset.sum_filter]
      have hs : (Finset.range L).filter (fun i => m < t.card_le_lem_910 i) = Finset.Ico (a m) L := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨hi, hm⟩
          exact ⟨(ha m i hi).mp hm, hi⟩
        · rintro ⟨hai, hi⟩
          exact ⟨hi, (ha m i hi).mpr hai⟩
      rw [hs]
      simp only [h_eq_hyp_7156]
      exact CoreArithmeticNs2280.sum_mem_of_mono_lem_2 hx (h_lt_hyp_154 m) μ
    rw [hL']
    simp only [Finset.sum_apply, core_arithmetic_prop_of_matrix_lem, ite_apply, Pi.zero_apply]
    rw [← Finset.sum_filter]
    have hs : (Finset.range n').filter (fun d => m < d + 1) = Finset.Ico m n' := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hs]
    by_cases hmn : m ≤ n'
    · rw [CoreArithmeticNs2280.sum_mem_of_mono_lem_2 matrix_linear_eq_lem_7668 hmn μ, h_ne_hyp_422]
    · have ham : a m = L := le_antisymm (h_lt_hyp_154 m) (h_ne_hyp_422 ▸ h_mono_hyp_10 (by omega))
      rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, ham]
      simp

end AnalyticZeroFree
