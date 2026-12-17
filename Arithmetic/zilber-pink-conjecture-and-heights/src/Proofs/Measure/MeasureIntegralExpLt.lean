module
public import Proofs.Finset.ExpLogFinsetDefs
public import Proofs.Measure.MeasurableMeasureIntegrableLe38

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_9833

variable {e : ℝ → ℝ} {η h : ℝ}

namespace MeasureIntegralNs22

theorem exp_lt_lem_19 (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) : Real.exp (-η) < 1 - η / 4 := by
  have h1 : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have h2 : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-η) := Real.exp_pos _
  nlinarith

end MeasureIntegralNs22

open MeasureIntegralNs22

theorem aux_eq_zero_lem_1755 (he : AuxNs1583 η e) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) (hh : 0 < h) {r : ℤ}
    (hr : (auxDef_1837 η h : ℤ) < |r|) : expDef_52 e h r = 0 := by
  by_contra aux_sym_8036
  have hs := he.supp _ aux_sym_8036
  have hρ : η / h ≤ (auxDef_1837 η h : ℝ) := Nat.le_ceil _
  have h1 : ((auxDef_1837 η h : ℤ) : ℝ) + 1 ≤ |(r : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast (show (auxDef_1837 η h : ℤ) + 1 ≤ |r| by omega)
  have h2 : η < |(r : ℝ)| * h := by
    have : η / h < |(r : ℝ)| := by push_cast at h1; linarith
    rwa [div_lt_iff₀ hh] at this
  rcases le_or_gt 0 r with h0 | h0
  · have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
    rw [abs_of_nonneg hr0] at h2
    have h3 : Real.exp η < Real.exp (r * h) := Real.exp_lt_exp.mpr h2
    have h4 : η + 1 ≤ Real.exp η := Real.add_one_le_exp η
    linarith [hs.2]
  · have hr0 : (r : ℝ) < 0 := by exact_mod_cast h0
    rw [abs_of_neg hr0] at h2
    have h3 : Real.exp (r * h) < Real.exp (-η) := Real.exp_lt_exp.mpr (by linarith)
    linarith [hs.1, exp_lt_lem_19       hη aux_sym_600]

namespace MeasureIntegralNs22

theorem finset_sum_eq_lem_106 (j₁ j₂ t : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, expDef_52 e h (t - j) = ∑ r ∈ Finset.Ioc (t - j₂) (t - j₁), expDef_52 e h r := by
  apply Finset.sum_nbij' (fun j => t - j) (fun r => t - r)
  · intro j hj; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hj ⊢; omega
  · intro r hr; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hr ⊢; omega
  · intro j _; ring
  · intro r _; ring
  · intro j _; rfl

theorem sum_le_of_finset_lem_120 (he : AuxNs1583 η e) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) (hh : 0 < h) (s : Finset ℤ) :
    ∑ r ∈ s, expDef_52 e h r =
      ∑ r ∈ s.filter (fun r => -(auxDef_1837 η h : ℤ) ≤ r ∧ r ≤ auxDef_1837 η h), expDef_52 e h r := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hr
  · rfl
  · exact aux_eq_zero_lem_1755 he hη aux_sym_600 hh (by rw [lt_abs]; omega)

theorem finset_sum_le_lem_24 (he : AuxNs1583 η e) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ t : ℤ) :
    finsetSumDef_141 e η h j₁ j₂ t = (∑ r ∈ (Finset.Ioc (t - j₂) (t - j₁)).filter
      (fun r => -(auxDef_1837 η h : ℤ) ≤ r ∧ r ≤ auxDef_1837 η h), expDef_52 e h r) / finsetSumDef_140 e η h := by
  rw [finsetSumDef_141, finset_sum_eq_lem_106, sum_le_of_finset_lem_120 he hη aux_sym_600 hh]

theorem aux_le_lem_5597 (he : AuxNs1583 η e) : 0 ≤ finsetSumDef_140 e η h :=
  Finset.sum_nonneg fun _ _ => he.nonneg _

end MeasureIntegralNs22

theorem aux_le_lem_8519 (he : AuxNs1583 η e) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) :
    η / (50 * h) ≤ finsetSumDef_140 e η h := by
  set M := ⌊η / (9 * h)⌋₊ with hM
  have hX : 500 ≤ η / h := by rw [le_div_iff₀ hh]; nlinarith
  have h_step_256 : η / (9 * h) = η / h / 9 := by field_simp
  have h_step_35219 : (M : ℝ) * h ≤ η / 9 := by
    have := Nat.floor_le (show 0 ≤ η / (9 * h) by positivity)
    rw [← hM] at this
    calc (M : ℝ) * h ≤ η / (9 * h) * h := by gcongr
      _ = η / 9 := by field_simp
  have h_step_12367 : η / h / 9 < (M : ℝ) + 1 := by rw [← h_step_256, hM]; exact Nat.lt_floor_add_one _
  have h_step_29744 : M ≤ auxDef_1837 η h := by
    refine (Nat.floor_le_floor ?_).trans (Nat.floor_le_ceil _)
    exact div_le_div_of_nonneg_left hη.le hh (by linarith)
  have hsub : Finset.Icc (-(M : ℤ)) M ⊆ Finset.Icc (-(auxDef_1837 η h : ℤ)) (auxDef_1837 η h) := by
    intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
  have aux_sym_8976 : ∀ r ∈ Finset.Icc (-(M : ℤ)) M, (1 / 8 : ℝ) ≤ expDef_52 e h r := by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have hr' : |(r : ℝ)| ≤ M := by
      rw [abs_le]; constructor <;> [exact_mod_cast (show -(M : ℤ) ≤ r from hr.1); exact_mod_cast hr.2]
    have h_step_3492 : |(r : ℝ) * h| ≤ η / 9 := by
      rw [abs_mul, abs_of_pos hh]; exact (mul_le_mul_of_nonneg_right hr' hh.le).trans h_step_35219
    rw [abs_le] at h_step_3492
    apply he.low
    constructor
    · linarith [Real.add_one_le_exp ((r : ℝ) * h)]
    · have h1 : Real.exp ((r : ℝ) * h) ≤ Real.exp (η / 9) := Real.exp_le_exp.mpr h_step_3492.2
      have h2 : Real.exp (η / 9) < 1 / (1 - η / 9) :=
        Real.exp_bound_div_one_sub_of_interval' (by positivity) (by linarith)
      have h3 : 1 / (1 - η / 9) ≤ 1 + η / 8 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
  have hcard : ((Finset.Icc (-(M : ℤ)) M).card : ℝ) = 2 * M + 1 := by
    rw [Int.card_Icc]
    have : (M + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [this]; push_cast; ring
  calc η / (50 * h) = η / h / 50 := by field_simp
    _ ≤ (2 * M + 1) * (1 / 8) := by nlinarith
    _ = ((Finset.Icc (-(M : ℤ)) M).card : ℝ) * (1 / 8) := by rw [hcard]
    _ ≤ ∑ r ∈ Finset.Icc (-(M : ℤ)) M, expDef_52 e h r := by
        rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ aux_sym_8976
    _ ≤ finsetSumDef_140 e η h :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => he.nonneg _

theorem aux_eq_lem_11729 {j₁ j₂ j₃ : ℤ} (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) (t : ℤ) :
    finsetSumDef_141 e η h j₁ j₂ t + finsetSumDef_141 e η h j₂ j₃ t = finsetSumDef_141 e η h j₁ j₃ t := by
  rw [finsetSumDef_141, finsetSumDef_141, finsetSumDef_141, ← add_div, ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive j₁ j₂ j₃),
    Finset.Ico_union_Ico_eq_Ico h₁₂ h₂₃]

theorem aux_mem_lem_1682 (he : AuxNs1583 η e) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100)
    (j₁ j₂ t : ℤ) : finsetSumDef_141 e η h j₁ j₂ t ∈ Set.Icc 0 1 := by
  have hS : 0 < finsetSumDef_140 e η h := lt_of_lt_of_le (by positivity) (aux_le_lem_8519 he hη aux_sym_600 hh hh')
  rw [finset_sum_le_lem_24 he hη aux_sym_600 hh]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => he.nonneg _) hS.le
  · rw [div_le_one hS, finsetSumDef_140]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hr ⊢; omega
    · intro _ _ _; exact he.nonneg _

theorem aux_eq_zero_lem_1594 (he : AuxNs1583 η e) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) (hh : 0 < h) {j₁ j₂ t : ℤ}
    (ht : t ∉ Set.Ico (j₁ - auxDef_1837 η h) (j₂ + auxDef_1837 η h)) : finsetSumDef_141 e η h j₁ j₂ t = 0 := by
  rw [finset_sum_le_lem_24 he hη aux_sym_600 hh]
  rw [Set.mem_Ico] at ht
  have : (Finset.Ioc (t - j₂) (t - j₁)).filter (fun r => -(auxDef_1837 η h : ℤ) ≤ r ∧ r ≤ auxDef_1837 η h) = ∅ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
  rw [this, Finset.sum_empty, zero_div]

theorem aux_eq_lem_5409 (he : AuxNs1583 η e) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100)
    {j₁ j₂ t : ℤ} (ht : t ∈ Set.Ico (j₁ + auxDef_1837 η h) (j₂ - auxDef_1837 η h)) :
    finsetSumDef_141 e η h j₁ j₂ t = 1 := by
  have hS : 0 < finsetSumDef_140 e η h := lt_of_lt_of_le (by positivity) (aux_le_lem_8519 he hη aux_sym_600 hh hh')
  rw [finset_sum_le_lem_24 he hη aux_sym_600 hh]
  rw [Set.mem_Ico] at ht
  have : (Finset.Ioc (t - j₂) (t - j₁)).filter (fun r => -(auxDef_1837 η h : ℤ) ≤ r ∧ r ≤ auxDef_1837 η h) =
      Finset.Icc (-(auxDef_1837 η h : ℤ)) (auxDef_1837 η h) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [this]
  exact div_self hS.ne'

theorem aux_lem_2172 (he : AuxNs1583 η e) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ : ℤ) :
    MonotoneOn (finsetSumDef_141 e η h j₁ j₂) (Set.Iic (j₂ - auxDef_1837 η h - 1)) := by
  intro t _ t' ht' htt'
  simp only [Set.mem_Iic] at ht'
  rw [finset_sum_le_lem_24 he hη aux_sym_600 hh, finset_sum_le_lem_24 he hη aux_sym_600 hh]
  apply div_le_div_of_nonneg_right _ (aux_le_lem_5597 he)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢; omega
  · intro _ _ _; exact he.nonneg _

theorem aux_lem_31394 (he : AuxNs1583 η e) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ : ℤ) :
    AntitoneOn (finsetSumDef_141 e η h j₁ j₂) (Set.Ici (j₁ + auxDef_1837 η h)) := by
  intro t ht t' _ htt'
  simp only [Set.mem_Ici] at ht
  rw [finset_sum_le_lem_24 he hη aux_sym_600 hh, finset_sum_le_lem_24 he hη aux_sym_600 hh]
  apply div_le_div_of_nonneg_right _ (aux_le_lem_5597 he)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢; omega
  · intro _ _ _; exact he.nonneg _

theorem exp_le_lem_192 (he : AuxNs1583 η e) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β μ : ℝ} (hβ : 0 < β) {t j : ℤ}
    (hμ : μ ∈ Set.Icc (β * Real.exp (t * h)) (β * Real.exp ((t + 1) * h))) :
    |e (μ / (β * Real.exp (j * h))) - expDef_52 e h (t - j)| ≤ 5 * h / η :=
  MeasurableMeasureNs19.exp_le_lem_336 he hη aux_sym_600 hh hh' hβ hμ

theorem integral_exp_le_lem_24 (he : AuxNs1583 η e) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) * (∫ x, e x) / finsetSumDef_140 e η h ≤
      (∫ μ, logDef_107 e η h β j₁ j₂ μ) + 500 * (β * Real.exp ((j₂ + auxDef_1837 η h) * h)) * h / η ^ 2 :=
  MeasurableMeasureNs19.integral_exp_le_lem_18 he hη aux_sym_600 hh hh' hβ j₁ j₂

theorem exp_finset_le_lem (he : AuxNs1583 η e) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) / finsetSumDef_140 e η h ≤
      100 * (β * Real.exp ((j₂ + auxDef_1837 η h) * h)) / η :=
  MeasurableMeasureNs19.exp_finset_le_lem_2 he hη aux_sym_600 hh hh' hβ j₁ j₂

end aux_sym_9833
