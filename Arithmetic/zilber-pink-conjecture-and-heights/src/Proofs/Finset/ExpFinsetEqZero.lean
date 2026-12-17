module
public import Proofs.Finset.ExpLogFinsetDefs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_9833
namespace AuxNs4418

variable {e : ℝ → ℝ} {η h : ℝ}

theorem aux_eq_zero_lem_1755 (he : AuxNs1583 η e) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) (hh : 0 < h) {r : ℤ}
    (hr : (auxDef_1837 η h : ℤ) < |r|) : expDef_52 e h r = 0 := by
  by_contra aux_sym_8036
  have hs := he.supp _ aux_sym_8036
  have hρ : η / h ≤ (auxDef_1837 η h : ℝ) := Nat.le_ceil _
  have hr' : (auxDef_1837 η h : ℝ) < |(r : ℝ)| := by exact_mod_cast hr
  have h_step_3492 : η < |(r : ℝ)| * h := by
    have := lt_of_le_of_lt hρ hr'
    rwa [div_lt_iff₀ hh] at this
  rcases le_or_gt 0 r with h0 | h0
  · have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
    rw [abs_of_nonneg hr0] at h_step_3492
    have := Real.add_one_le_exp ((r : ℝ) * h)
    have := hs.2
    linarith
  · have hr0 : (r : ℝ) < 0 := by exact_mod_cast h0
    rw [abs_of_neg hr0] at h_step_3492
    have h1 : Real.exp ((r : ℝ) * h) < Real.exp (-η) := Real.exp_lt_exp.2 (by linarith)
    have h2 : Real.exp (-η) ≤ 1 / (1 + η) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp η])
    have h3 : 1 / (1 + η) ≤ 1 - η / 4 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have := hs.1
    linarith

theorem aux_le_lem_2239 (he : AuxNs1583 η e) (hη : 0 < η) : 1 / 8 ≤ finsetSumDef_140 e η h := by
  unfold finsetSumDef_140
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(auxDef_1837 η h : ℤ)) (auxDef_1837 η h) := by
    simp
  have hle := Finset.single_le_sum (f := fun r => expDef_52 e h r) (fun r _ => he.nonneg _) h0
  have h1 : expDef_52 e h 0 = e 1 := by simp [expDef_52]
  have h2 : 1 / 8 ≤ e 1 := he.low 1 (by constructor <;> linarith)
  linarith

theorem aux_lt_lem_1249 (he : AuxNs1583 η e) (hη : 0 < η) : 0 < finsetSumDef_140 e η h := by
  linarith [aux_le_lem_2239 (h := h) he hη]

theorem eq_zero_of_finset_lem_61 (he : AuxNs1583 η e) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) (hh : 0 < h) {t j : ℤ}
    (hj : j ∉ Finset.Icc (t - auxDef_1837 η h) (t + auxDef_1837 η h)) : expDef_52 e h (t - j) = 0 := by
  apply aux_eq_zero_lem_1755 he hη aux_sym_600 hh
  simp only [Finset.mem_Icc, not_and, not_le] at hj
  rw [lt_abs]
  omega

theorem aux_le_lem_7718 (he : AuxNs1583 η e) (hη : 0 < η) (j₁ j₂ t : ℤ) : 0 ≤ finsetSumDef_141 e η h j₁ j₂ t :=
  div_nonneg (Finset.sum_nonneg fun _ _ => he.nonneg _) (aux_lt_lem_1249 he hη).le

theorem aux_eq_zero_lem_1538 (he : AuxNs1583 η e) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) (hh : 0 < h) {j₁ j₂ t : ℤ}
    (ht : t < j₁ - auxDef_1837 η h ∨ j₂ + auxDef_1837 η h ≤ t) : finsetSumDef_141 e η h j₁ j₂ t = 0 := by
  unfold finsetSumDef_141
  rw [Finset.sum_eq_zero, zero_div]
  intro j hj
  apply eq_zero_of_finset_lem_61 he hη aux_sym_600 hh
  simp only [Finset.mem_Ico] at hj
  simp only [Finset.mem_Icc, not_and, not_le]
  omega

theorem aux_eq_lem_13344 {j₁ j₂ j₃ : ℤ} (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) (t : ℤ) :
    finsetSumDef_141 e η h j₁ j₂ t + finsetSumDef_141 e η h j₂ j₃ t = finsetSumDef_141 e η h j₁ j₃ t := by
  unfold finsetSumDef_141
  rw [← add_div, ← Finset.Ico_union_Ico_eq_Ico h₁₂ h₂₃,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive j₁ j₂ j₃)]

end AuxNs4418
end aux_sym_9833
