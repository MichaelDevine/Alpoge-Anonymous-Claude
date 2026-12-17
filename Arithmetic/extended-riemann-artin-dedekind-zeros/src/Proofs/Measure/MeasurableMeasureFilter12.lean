module

public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasurableMeasureZmod34

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs6290
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142

theorem aux_lem_23971 (g : aux_sym_6503) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.aux_sym_2084 i) (g.aux_sym_2084 j) := by
  have key : ∀ {a b : ℕ}, a < b → Disjoint (g.aux_sym_2084 a) (g.aux_sym_2084 b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro μ ha hb
    have h1 : μ ≤ g.β * Real.exp ((a + 1) * g.η) := ha.2
    have h2 : g.β * Real.exp (b * g.η) < μ := hb.1
    have h3 : ((a : ℝ) + 1) * g.η ≤ b * g.η := by
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.fld_2681.le
    have h4 : g.β * Real.exp ((a + 1) * g.η) ≤ g.β * Real.exp (b * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) g.fld_2271.le
    linarith
  rcases lt_or_gt_of_ne hij with h | h
  · exact key h
  · exact (key h).symm

theorem aux_le_lem_2136 (g : aux_sym_6503) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) (μ : ℝ) : finsetSumDef_115 g f μ ≤ n := by
  classical
  unfold finsetSumDef_115
  by_cases h : ∃ i ∈ Finset.range g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi fun j _ hji => if_neg fun h_step_14393 =>
      Set.disjoint_left.1 (aux_lem_23971 g hji) h_step_14393 hμ]
    rw [if_pos hμ]
    exact hf i
  · push_neg at h
    rw [Finset.sum_eq_zero fun i hi => if_neg (h i hi)]
    exact Nat.zero_le n

theorem measurable_lem_165 (g : aux_sym_6503) (f : ℕ → ℕ) : Measurable (finsetSumDef_115 g f) := by
  unfold finsetSumDef_115
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (by exact measurableSet_Ioc) measurable_const measurable_const

theorem aux_eq_zero_lem_1894 (g : aux_sym_6503) {f : ℕ → ℕ} {U : Set ℝ} (ht : ∀ i, f i ≠ 0 → g.aux_sym_2084 i ⊆ U) {μ : ℝ}
    (hμ : μ ∉ U) : finsetSumDef_115 g f μ = 0 := by
  classical
  unfold finsetSumDef_115
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h_step_27829 : μ ∈ g.aux_sym_2084 i
  · rw [if_pos h_step_27829]
    by_contra hfi
    exact hμ (ht i hfi h_step_27829)
  · exact if_neg h_step_27829

theorem exp_mem_lem_12 (g : aux_sym_6503) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.aux_sym_2084 i := by
  refine ⟨?_, le_rfl⟩
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) g.fld_2271
  nlinarith [g.fld_2681]

theorem log_ne_zero_of_exp_nnreal_lem (h_step_28534 : aux_sym_9833.auxDef_5356) {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} (hc : 2 ≤ c) (hW : aux_sym_4585 c sc g sc.T)
    {Θ : ℝ} {r : ℕ}
    (h_step_8765 : (r : ℝ) ≤ Θ) (aux_sym_7601 : Θ ≤ sc.T) (h_step_55190 : sc.n * Real.log sc.Y ≤ Θ) {ϖ : ℝ≥0} {i₀ : ℕ}
    (hK : i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K) (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)))
    {f : ℕ → ℕ} (hf : ∀ i, f i ≤ sc.n)
    (ht : ∀ i, f i ≠ 0 → i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) :
    (sc.n : ℝ) ≤ Θ ∧ 0 < ϖ ∧ ∀ P ∈ sc.ω.S, r < (P : ℕ) ∧ aux_sym_305.AuxNs3906 P sc.n ϖ (finsetSumDef_115 g f) ∧
      ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + ⌈Real.log 2 / g.η⌉₊ := by
  obtain ⟨_, h_step_34463, h_step_45884, hlo, _, h_step_50465, h_step_12496, _⟩ := hW
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_45916 := g.fld_2271
  have h_step_25833 := g.fld_2681
  have aux_sym_10464 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 hc
  have hβ : sc.T ^ 2 ≤ g.β := aux_sym_10464.trans h_step_45884
  have aux_sym_2708 : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have h_step_10953 : (1 : ℝ) ≤ g.β := by linarith
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_21650 : (g.β * sc.T) ^ 2 ≤ sc.lo := (pow_le_pow_right₀ h_step_17974 hc).trans hlo
  have hx : (10000 : ℝ) ≤ g.β * sc.T := by
    have : g.β ≤ g.β * sc.T := le_mul_of_one_le_right h_step_45916.le aux_sym_9572
    linarith
  have hxx : g.β * sc.T ≤ (g.β * sc.T) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by linarith) h_step_17974
  have h_step_17829 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) h_step_10953
  have h_step_10751 : ∀ P ∈ sc.ω.S, sc.lo < ((P : ℕ) : ℝ) := by
    intro P hP
    have h1 : ⌊sc.lo⌋₊ < (P : ℕ) := (h_step_12496 P hP).1
    have h2 : ((⌊sc.lo⌋₊ : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast h1
    rwa [← h_step_50465] at h2
  have hS : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.aux_sym_7409
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := hS
  have hY : sc.lo < sc.Y := (h_step_10751 P₀ hP₀).trans_le (sc.aux_sym_7862 P₀ hP₀).2
  have h_step_8188 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hn : (sc.n : ℝ) ≤ Θ := by
    have h0 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left h_step_8188 h0
    linarith
  have h_step_30863 : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have h_step_47700 : (0 : ℝ) < ϖ := by rw [hϖ]; positivity
  have h_step_19059 : i₀ ≤ g.K := le_trans (Nat.le_add_right _ _) hK
  have h_step_48790 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 ?_) h_step_34463
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_19059) h_step_25833.le
  have h_step_30432 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + ⌈Real.log 2 / g.η⌉₊ := by
    intro i hfi
    have hmem := (ht i hfi).2 (exp_mem_lem_12 g i)
    rw [hϖ] at hmem
    obtain ⟨aux_sym_8976, aux_sym_10764⟩ := hmem
    have hsplit : Real.exp ((i + 1) * g.η) = Real.exp (((i : ℝ) + 1 - i₀) * g.η) * Real.exp (i₀ * g.η) := by
      rw [← Real.exp_add]
      ring_nf
    have h_step_4308 : 0 < Real.exp (i₀ * g.η) := Real.exp_pos _
    have h_step_31046 : 0 < g.β * Real.exp (i₀ * g.η) := mul_pos h_step_45916 h_step_4308
    constructor
    · by_contra hlt
      push_neg at hlt
      have h1 : ((i : ℝ) + 1 - i₀) * g.η ≤ 0 := by
        have : (i : ℝ) + 1 ≤ i₀ := by exact_mod_cast hlt
        nlinarith
      have h2 : Real.exp (((i : ℝ) + 1 - i₀) * g.η) ≤ 1 := Real.exp_le_one_iff.2 h1
      rw [hsplit] at aux_sym_8976
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h_step_4308.le) h_step_45916.le
      linarith
    · rw [hsplit] at aux_sym_10764
      have h1 : Real.exp (((i : ℝ) + 1 - i₀) * g.η) < 2 := by
        by_contra aux_sym_1561
        push_neg at aux_sym_1561
        have := mul_le_mul_of_nonneg_right aux_sym_1561 h_step_31046.le
        linarith
      have h2 : ((i : ℝ) + 1 - i₀) * g.η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 h1
      have h3 : (i : ℝ) + 1 - i₀ < Real.log 2 / g.η := (lt_div_iff₀ h_step_25833).2 h2
      have h4 : (i : ℝ) + 1 < i₀ + (⌈Real.log 2 / g.η⌉₊ : ℕ) := by
        have := Nat.le_ceil (Real.log 2 / g.η)
        linarith
      have h5 : i + 1 < i₀ + ⌈Real.log 2 / g.η⌉₊ := by exact_mod_cast h4
      omega
  have hIoo : ∀ P ∈ sc.ω.S, Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) ⊆ Set.Ioo 1 ((P : ℕ) : ℝ) := by
    intro P hP μ hμ
    rw [hϖ] at hμ
    have hP := h_step_10751 P hP
    constructor
    · have : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right h_step_45916.le h_step_30863
      linarith [hμ.1]
    · have h1 := mul_le_mul_of_nonneg_left h_step_48790 h_step_45916.le
      have h2 : 8 / 5 * (g.β * sc.T) < (g.β * sc.T) ^ 2 := by nlinarith
      linarith [hμ.2]
  refine ⟨hn, h_step_47700, fun P hP => ⟨?_, ?_, h_step_30432⟩⟩
  · have h1 : ((r : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by linarith [h_step_10751 P hP]
    exact_mod_cast h1
  · exact
      { measurable := measurable_lem_165 g f
        le := aux_le_lem_2136 g hf
        fld_2099 := fun μ hμ => aux_eq_zero_lem_1894 g (fun i hfi => (ht i hfi).2) hμ
        fld_1680 := by
          rw [h_step_28534.1 P]
          exact hIoo P hP }

end aux_sym_10207.aux_sym_142.AuxNs6290
