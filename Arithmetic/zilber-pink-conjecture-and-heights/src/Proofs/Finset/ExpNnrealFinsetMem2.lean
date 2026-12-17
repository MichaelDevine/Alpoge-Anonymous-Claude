module
public import Proofs.Measure.MeasureExpNnreal5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833

namespace ExpNnrealNs2

theorem nnreal_finset_mem_lem {x : ℕ → ℝ} (hx : Monotone x) {a b : ℕ} (hab : a ≤ b) (μ : ℝ) :
    ∑ i ∈ Finset.Ico a b, (Set.Ioc (x i) (x (i + 1))).indicator (1 : ℝ → ℝ≥0) μ =
      (Set.Ioc (x a) (x b)).indicator (1 : ℝ → ℝ≥0) μ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, ← Set.Ioc_union_Ioc_eq_Ioc (hx hab) (hx b.le_succ),
      Set.indicator_union_of_disjoint (Set.Ioc_disjoint_Ioc_of_le le_rfl)]

end ExpNnrealNs2

namespace AuxStruct14
variable {g : aux_sym_6503} {L : ℕ} (t : AuxStruct14 g L)

theorem aux_le_lem_367 {i j : ℕ} (hij : i ≤ j) (hj : j < L) : t.aux_sym_8131 i ≤ t.aux_sym_8131 j := by
  unfold aux_sym_8131
  rw [t.flat i (lt_of_le_of_lt hij hj), t.flat j hj]
  exact Nat.sub_le_sub_left (t.anti (by omega)) _

theorem aux_le_lem_8790 (i : ℕ) : t.aux_sym_8131 i ≤ t.n :=
  (Nat.sub_le _ _).trans (t.anti (Nat.zero_le i))

theorem aux_iff_lem_336 (d : ℕ) : ∃ a ≤ L, ∀ i < L, (d < t.aux_sym_8131 i ↔ a ≤ i) := by
  classical
  have h : ∃ i, L ≤ i ∨ d < t.aux_sym_8131 i := ⟨L, Or.inl le_rfl⟩
  refine ⟨Nat.find h, Nat.find_min' h (Or.inl le_rfl), fun i hi => ⟨fun hd => Nat.find_min' h (Or.inr hd),
    fun hai => ?_⟩⟩
  rcases Nat.find_spec h with hL | hd
  · omega
  · exact lt_of_lt_of_le hd (t.aux_le_lem_367 hai hi)

end AuxStruct14

theorem AuxStruct14.exp_finset_le_lem_8 {g : aux_sym_6503} {L : ℕ} (t : AuxStruct14 g L) {n' : ℕ} (hn : t.n ≤ n')
    (hL : L ≤ g.K) :
    ∃ p : ℕ → ℝ, Monotone p ∧ (∀ d, g.β ≤ p d) ∧ (∀ d, ∃ i ≤ L, p d = g.β * Real.exp (i * g.η)) ∧
      p n' = g.auxDef_4211 L ∧
      t.nnrealFinsetIndicatorDef L = ∑ d ∈ Finset.range n', aux_sym_55 (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
  classical
  choose a h_step_4123 ha using t.aux_iff_lem_336
  set x : ℕ → ℝ := fun i => g.β * Real.exp (i * g.η) with h_step_5469
  have hx : Monotone x := fun i j hij =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) g.fld_2681.le)) g.fld_2271.le
  have h_step_24189 : Monotone a := by
    intro d d' hdd'
    by_cases h : a d' < L
    · exact (ha d (a d') h).mp (lt_of_le_of_lt hdd' ((ha d' (a d') h).mpr le_rfl))
    · exact (h_step_4123 d).trans (not_lt.mp h)
  have h_step_51447 : a n' = L := by
    refine le_antisymm (h_step_4123 n') (not_lt.mp fun h => ?_)
    have h1 := (ha n' (a n') h).mpr le_rfl
    have h2 := t.aux_le_lem_8790 (a n')
    omega
  have aux_sym_6094 : Monotone fun d => x (a d) := hx.comp h_step_24189
  have h_step_41141 : ∀ i, g.aux_sym_2084 i = Set.Ioc (x i) (x (i + 1)) := fun i => by
    simp [aux_sym_6503.aux_sym_2084, x]
  refine ⟨fun d => x (a d), aux_sym_6094, fun d => ?_, fun d => ⟨a d, h_step_4123 d, rfl⟩, ?_, ?_⟩
  · simpa [x] using hx (Nat.zero_le (a d))
  · show x (a n') = _
    rw [h_step_51447]
    rfl
  · funext m μ
    have hL' : t.nnrealFinsetIndicatorDef L m μ = (Set.Ioc (x (a m)) (x L)).indicator (1 : ℝ → ℝ≥0) μ := by
      simp only [AuxStruct14.nnrealFinsetIndicatorDef]
      rw [← Finset.sum_filter]
      have hs : (Finset.range L).filter (fun i => m < t.aux_sym_8131 i) = Finset.Ico (a m) L := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨hi, hm⟩
          exact ⟨(ha m i hi).mp hm, hi⟩
        · rintro ⟨hai, hi⟩
          exact ⟨hi, (ha m i hi).mpr hai⟩
      rw [hs]
      simp only [h_step_41141]
      exact ExpNnrealNs2.nnreal_finset_mem_lem hx (h_step_4123 m) μ
    rw [hL']
    simp only [Finset.sum_apply, aux_sym_55, ite_apply, Pi.zero_apply]
    rw [← Finset.sum_filter]
    have hs : (Finset.range n').filter (fun d => m < d + 1) = Finset.Ico m n' := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hs]
    by_cases hmn : m ≤ n'
    · rw [ExpNnrealNs2.nnreal_finset_mem_lem aux_sym_6094 hmn μ, h_step_51447]
    · have ham : a m = L := le_antisymm (h_step_4123 m) (h_step_51447 ▸ h_step_24189 (by omega))
      rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, ham]
      simp

end aux_sym_9833
