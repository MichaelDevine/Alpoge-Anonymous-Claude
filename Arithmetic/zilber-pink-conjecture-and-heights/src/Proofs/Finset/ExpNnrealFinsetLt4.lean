module
public import Proofs.Measure.MeasurableMeasureZmod67

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833

private theorem indicator_lt_lem_2 (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) :
    aux_sym_55 j I m μ = if m < j then I.indicator 1 μ else 0 := by
  unfold aux_sym_55
  split_ifs <;> rfl

private theorem aux_sym_6503.exp_mem_lem_6 (g : aux_sym_6503) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.aux_sym_2084 i := by
  refine ⟨?_, le_rfl⟩
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) g.fld_2271
  nlinarith [g.fld_2681]

private theorem aux_sym_6503.aux_eq_lem_2317 (g : aux_sym_6503) {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.aux_sym_2084 i) (h' : μ ∈ g.aux_sym_2084 i') :
    i = i' := by
  have key : ∀ {k l : ℕ}, k < l → μ ∈ g.aux_sym_2084 k → μ ∈ g.aux_sym_2084 l → False := by
    intro k l aux_sym_8910 hk hl
    have h_step_9585 : ((k : ℝ) + 1) ≤ l := by exact_mod_cast aux_sym_8910
    have : g.β * Real.exp ((k + 1) * g.η) ≤ g.β * Real.exp (l * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_step_9585 g.fld_2681.le))
        g.fld_2271.le
    exact absurd (hk.2.trans this) (not_le.mpr hl.1)
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact (key hlt h h').elim
  · exact heq
  · exact (key hgt h' h).elim

private theorem nnreal_finset_lt_lem_2 {b : ℕ → ℝ≥0} (hb : ∀ k, b (k + 1) ≤ b k) (m k : ℕ) :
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

theorem aux_sym_6503.AuxNs4445.exp_finset_eq_of_nnreal_lem {g : aux_sym_6503} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hg : g.AuxNs4445 a)
    (m : ℕ) (μ : ℝ) :
    a m μ = ∑ p ∈ Finset.range g.K ×ˢ Finset.range n,
      (a p.2 (g.β * Real.exp ((p.1 + 1) * g.η)) - a (p.2 + 1) (g.β * Real.exp ((p.1 + 1) * g.η))) *
        aux_sym_55 (p.2 + 1) (g.aux_sym_2084 p.1) m μ := by
  rw [Finset.sum_product]
  by_cases hex : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i₀, hi₀, hμ⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · set R := g.β * Real.exp ((i₀ + 1) * g.η)
      have hR : R ∈ g.aux_sym_2084 i₀ := g.exp_mem_lem_6 i₀
      have aux_sym_1515 : ∀ j ∈ Finset.range n, (a j R - a (j + 1) R) * aux_sym_55 (j + 1) (g.aux_sym_2084 i₀) m μ =
          (a j R - a (j + 1) R) * (if m < j + 1 then (1 : ℝ≥0) else 0) := by
        intro j _
        rw [indicator_lt_lem_2, Set.indicator_of_mem hμ, Pi.one_apply]
      rw [Finset.sum_congr rfl aux_sym_1515, nnreal_finset_lt_lem_2 (b := fun k => a k R)
        (fun k => ha.2.2.1 k R), hg.1 m i₀ hi₀ μ hμ R hR]
      have hz : a (max m n) R = 0 := by rw [ha.2.2.2 (max m n) (le_max_right m n)]; rfl
      simp only [hz, tsub_zero]
    · intro i hi aux_sym_8036
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : μ ∉ g.aux_sym_2084 i := fun h => aux_sym_8036 (g.aux_eq_lem_2317 h hμ)
      rw [indicator_lt_lem_2, Set.indicator_of_notMem hnot]
      simp
    · intro h
      exact absurd (Finset.mem_range.mpr hi₀) h
  · push Not at hex
    rw [hg.2 m μ hex]
    refine (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_).symm
    rw [indicator_lt_lem_2, Set.indicator_of_notMem (hex i (Finset.mem_range.mp hi))]
    simp

end aux_sym_9833
