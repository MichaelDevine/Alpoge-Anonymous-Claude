module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2604

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree

private theorem core_arithmetic_lt_lem_448 (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) :
    core_arithmetic_prop_of_matrix_lem j I m μ = if m < j then I.indicator 1 μ else 0 := by
  unfold core_arithmetic_prop_of_matrix_lem
  split_ifs <;> rfl

private theorem CoreArithmeticNs2422.exp_mem_lem_2 (g : CoreArithmeticNs2422) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.absDef_114 i := by
  refine ⟨?_, le_rfl⟩
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) g.val_fld_5168
  nlinarith [g.val_fld_6058]

private theorem CoreArithmeticNs2422.convex_measure_eq_lem_1076 (g : CoreArithmeticNs2422) {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.absDef_114 i) (h' : μ ∈ g.absDef_114 i') :
    i = i' := by
  have key : ∀ {k l : ℕ}, k < l → μ ∈ g.absDef_114 k → μ ∈ g.absDef_114 l → False := by
    intro k l artin_galois_exists_lem_838 hk hl
    have h_le_hyp_2592 : ((k : ℝ) + 1) ≤ l := by exact_mod_cast artin_galois_exists_lem_838
    have : g.β * Real.exp ((k + 1) * g.η) ≤ g.β * Real.exp (l * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_le_hyp_2592 g.val_fld_6058.le))
        g.val_fld_5168.le
    exact absurd (hk.2.trans this) (not_le.mpr hl.1)
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact (key hlt h h').elim
  · exact heq
  · exact (key hgt h' h).elim

private theorem sum_lt_lem_120 {b : ℕ → ℝ≥0} (hb : ∀ k, b (k + 1) ≤ b k) (m k : ℕ) :
    ∑ j ∈ Finset.range k, (b j - b (j + 1)) * (if m < j + 1 then (1 : ℝ≥0) else 0) =
      b m - b (max m k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases lt_or_ge k m with h | h
    · have h1 : ¬ m < k + 1 := by omega
      simp only [h1, ↓reduceIte]
      rw [max_eq_left h.le, max_eq_left (by omega : k + 1 ≤ m)]
      simp
    · have h1 : m < k + 1 := by omega
      simp only [h1, ↓reduceIte]
      rw [max_eq_right h, max_eq_right (by omega : m ≤ k + 1), mul_one]
      exact tsub_add_tsub_cancel (antitone_nat_of_succ_le hb h) (hb k)

theorem CoreArithmeticNs2422.CoreArithmeticNs2604.exp_sum_mem_lem_10 {g : CoreArithmeticNs2422} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hg : g.CoreArithmeticNs2604 a)
    (m : ℕ) (μ : ℝ) :
    a m μ = ∑ p ∈ Finset.range g.K ×ˢ Finset.range n,
      (a p.2 (g.β * Real.exp ((p.1 + 1) * g.η)) - a (p.2 + 1) (g.β * Real.exp ((p.1 + 1) * g.η))) *
        core_arithmetic_prop_of_matrix_lem (p.2 + 1) (g.absDef_114 p.1) m μ := by
  rw [Finset.sum_product]
  by_cases hex : ∃ i < g.K, μ ∈ g.absDef_114 i
  · obtain ⟨i₀, hi₀, hμ⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · set R := g.β * Real.exp ((i₀ + 1) * g.η)
      have hR : R ∈ g.absDef_114 i₀ := g.exp_mem_lem_2 i₀
      have zmodDef_48 : ∀ j ∈ Finset.range n, (a j R - a (j + 1) R) * core_arithmetic_prop_of_matrix_lem (j + 1) (g.absDef_114 i₀) m μ =
          (a j R - a (j + 1) R) * (if m < j + 1 then (1 : ℝ≥0) else 0) := by
        intro j _
        rw [core_arithmetic_lt_lem_448, Set.indicator_of_mem hμ, Pi.one_apply]
      rw [Finset.sum_congr rfl zmodDef_48, sum_lt_lem_120 (b := fun k => a k R)
        (fun k => ha.2.2.1 k R), hg.1 m i₀ hi₀ μ hμ R hR]
      have hz : a (max m n) R = 0 := by rw [ha.2.2.2 (max m n) (le_max_right m n)]; rfl
      simp only [hz, tsub_zero]
    · intro i hi coeff_ne_zero_of_val_lem
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : μ ∉ g.absDef_114 i := fun h => coeff_ne_zero_of_val_lem (g.convex_measure_eq_lem_1076 h hμ)
      rw [core_arithmetic_lt_lem_448, Set.indicator_of_notMem hnot]
      simp
    · intro h
      exact absurd (Finset.mem_range.mpr hi₀) h
  · push Not at hex
    rw [hg.2 m μ hex]
    refine (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_).symm
    rw [core_arithmetic_lt_lem_448, Set.indicator_of_notMem (hex i (Finset.mem_range.mp hi))]
    simp

end AnalyticZeroFree
