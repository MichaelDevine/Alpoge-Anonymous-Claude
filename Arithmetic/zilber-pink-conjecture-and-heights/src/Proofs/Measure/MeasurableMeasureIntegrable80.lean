module
public import Proofs.Measure.MeasurableLe
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Proofs.Measure.MeasurableMeasureIntegrable118

@[expose] public section

open MeasureTheory
noncomputable section
namespace aux_sym_9833.aux_sym_7357

def aux_sym_5421 (t lam μ : ℝ) : ℝ := 2 * min 1 (μ / t) - 2 * μ / lam - 1

def aux_sym_7739 (j : ℕ) (lo hi : ℝ) (i : ℕ) (μ : ℝ) : ℝ := if i < j ∧ μ ∈ Set.Ioo lo hi then 1 else 0

def auxDef_1801 (j : ℕ) (de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL : ℝ) (i : ℕ) (μ : ℝ) : ℝ :=
  max (min (4 * (AuxNs5789.aux_sym_338 (aux_sym_5421 aux_sym_826 aux_sym_9436 μ) e ((4 * j + 2) ^ 3) i - AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j)) 1 +
      min (20 / de * AuxNs5789.aux_sym_338 (aux_sym_5421 h_step_23122 h_step_731 μ) e ((4 * j + 2) ^ 3) i) 1 +
      min (20 / de * AuxNs5789.aux_sym_338 (aux_sym_5421 h_step_53533 lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0

theorem aux_le_lem_6639 {t lam μ : ℝ} (aux_sym_6910 : 0 < lam) (hμ : 0 ≤ μ) : aux_sym_5421 t lam μ ≤ 1 := by
  unfold aux_sym_5421
  have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ 2 * μ / lam := div_nonneg (by linarith) aux_sym_6910.le
  linarith

theorem measurable_lem_102 (t lam : ℝ) : Measurable (aux_sym_5421 t lam) := by
  unfold aux_sym_5421
  exact (((measurable_const.min (measurable_id.div_const t)).const_mul 2).sub
    ((measurable_id.const_mul 2).div_const lam)).sub measurable_const

theorem aux_le_lem_6654 {t lam μ : ℝ} (ht : 0 < t) (aux_sym_3877 : t ≤ lam) (hμ : μ ≤ 0) : aux_sym_5421 t lam μ ≤ -1 := by
  unfold aux_sym_5421
  have aux_sym_6910 : 0 < lam := ht.trans_le aux_sym_3877
  have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
  have h2 : μ / t ≤ μ / lam := by
    rw [div_le_div_iff₀ ht aux_sym_6910]
    nlinarith
  have h3 : 2 * μ / lam = 2 * (μ / lam) := by ring
  linarith

theorem aux_le_lem_9164 {t lam : ℝ} (ht : 0 < t) (aux_sym_3877 : t ≤ lam) (μ : ℝ) : aux_sym_5421 t lam μ ≤ 1 := by
  rcases le_total 0 μ with hμ | hμ
  · exact aux_le_lem_6639 (ht.trans_le aux_sym_3877) hμ
  · linarith [aux_le_lem_6654 ht aux_sym_3877 hμ]

theorem aux_le_lem_7220 {lo hi t lam : ℝ} {N : ℕ} (hN : 0 < N) (hlo : 0 < lo) (ht : 0 < t) (h_step_30750 : t ≤ lo)
    (aux_sym_6910 : 8 * N * hi ≤ lam) {μ : ℝ} (hμ : μ ∈ Set.Icc lo hi) : 1 - 1 / (4 * N) ≤ aux_sym_5421 t lam μ := by
  obtain ⟨hμ1, h_step_55639⟩ := hμ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hhi : 0 < hi := by linarith
  have h_step_41741 : 0 < lam := by nlinarith
  have aux_sym_2099 : min 1 (μ / t) = 1 := by
    apply min_eq_left
    rw [le_div_iff₀ ht]
    linarith
  unfold aux_sym_5421
  rw [aux_sym_2099]
  have key : 2 * μ / lam ≤ 1 / (4 * N) := by
    rw [div_le_div_iff₀ h_step_41741 (by positivity)]
    nlinarith
  linarith

theorem aux_le_lem_2361 {lo hi de t lam : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (ht : 0 < t) (h_step_30750 : t ≤ lo)
    (aux_sym_6910 : lam = 2 * hi) :
    (∀ μ, hi ≤ μ → aux_sym_5421 t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc lo (hi * (1 - de)), de ≤ aux_sym_5421 t lam μ := by
  have hhi : 0 < hi := hlo.trans hlh
  have hq : ∀ μ, 2 * μ / lam = μ / hi := by
    intro μ
    rw [aux_sym_6910]
    field_simp
  refine ⟨fun μ hμ => ?_, fun μ hμ => ?_⟩
  · unfold aux_sym_5421
    have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
    have h2 : 1 ≤ μ / hi := by rw [le_div_iff₀ hhi]; linarith
    rw [hq]
    linarith
  · obtain ⟨hμ1, h_step_55639⟩ := hμ
    have aux_sym_2099 : min 1 (μ / t) = 1 := by
      apply min_eq_left
      rw [le_div_iff₀ ht]
      linarith
    unfold aux_sym_5421
    rw [aux_sym_2099, hq]
    have h2 : μ / hi ≤ 1 - de := by rw [div_le_iff₀ hhi]; linarith
    linarith

theorem aux_le_lem_9283 {lo hi de t lam : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (h_step_35206 : de ≤ 1 / 10)
    (ht : 0 < t) (aux_sym_3877 : t < lam) (heq : 2 * lo * (1 / t - 1 / lam) = 1) (aux_sym_6910 : 8 * hi ≤ lam) :
    (∀ μ, 0 ≤ μ → μ ≤ lo → aux_sym_5421 t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc (lo * (1 + de)) hi, de / 6 ≤ aux_sym_5421 t lam μ := by
  have h_step_41741 : 0 < lam := ht.trans aux_sym_3877
  have hhi : 0 < hi := hlo.trans hlh
  have key : ∀ μ, 2 * (μ / t) - 2 * μ / lam = μ / lo := by
    intro μ
    have e1 : 2 * (μ / t) - 2 * μ / lam = μ / lo * (2 * lo * (1 / t - 1 / lam)) := by
      field_simp
    rw [e1, heq, mul_one]
  refine ⟨fun μ hμ0 hμ => ?_, fun μ hμ => ?_⟩
  · unfold aux_sym_5421
    have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
    have h2 := key μ
    have h3 : μ / lo ≤ 1 := by rw [div_le_iff₀ hlo]; linarith
    linarith
  · obtain ⟨hμ1, h_step_55639⟩ := hμ
    unfold aux_sym_5421
    rcases le_total 1 (μ / t) with h | h
    · rw [min_eq_left h]
      have h2 : 2 * μ / lam ≤ 1 / 4 := by
        rw [div_le_iff₀ h_step_41741]
        linarith
      linarith
    · rw [min_eq_right h]
      have h2 := key μ
      have h3 : 1 + de ≤ μ / lo := by rw [le_div_iff₀ hlo]; linarith
      linarith

theorem aux_le_lem_8527 {t lam e : ℝ} (ht : 0 < t) (aux_sym_3877 : t ≤ lam) (he : 0 ≤ e) (N i : ℕ) (μ : ℝ) :
    AuxNs5789.aux_sym_338 (aux_sym_5421 t lam μ) e N i ≤ AuxNs5789.aux_sym_338 1 0 N i := by
  rcases le_total 0 (aux_sym_5421 t lam μ) with hγ | hγ
  · have h1 := (AuxNs5789.aux_le_lem_3959 hγ he N i).2
    have h2 := aux_le_lem_9164 ht aux_sym_3877 μ
    have h3 := AuxNs5789.aux_le_lem_5804 1 0 N i
    nlinarith
  · rw [AuxNs5789.aux_eq_zero_lem_902 hγ he N]
    exact AuxNs5789.aux_le_lem_5804 1 0 N i

theorem aux_eq_zero_lem_1903 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N i : ℕ) : AuxNs5789.aux_sym_338 γ e N i = 0 := by
  rw [AuxNs5789.aux_eq_zero_lem_902 hγ he N]
  rfl

theorem measurable_lem_171 (j : ℕ) (de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL : ℝ) (i : ℕ) :
    Measurable fun μ => auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ := by
  have hH := AuxNs5789.measurable_lem_155 (measurable_lem_102 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i
  have hU := AuxNs5789.measurable_lem_155 (measurable_lem_102 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i
  have hL := AuxNs5789.measurable_lem_155 (measurable_lem_102 h_step_53533 lL) e ((4 * j + 2) ^ 3) i
  simp only [auxDef_1801]
  refine Measurable.max ?_ measurable_const
  refine Measurable.sub ?_ measurable_const
  refine Measurable.add (Measurable.add ?_ ?_) ?_
  · exact Measurable.min ((hH.sub measurable_const).const_mul 4) measurable_const
  · exact Measurable.min (hU.const_mul _) measurable_const
  · exact Measurable.min (hL.const_mul _) measurable_const

theorem measurable_lem_22 (j : ℕ) (lo hi : ℝ) (i : ℕ) : Measurable fun μ => aux_sym_7739 j lo hi i μ := by
  unfold aux_sym_7739
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases hij : i < j
  · simp only [hij, true_and]
    exact measurableSet_Ioo
  · simp [hij]

theorem aux_le_lem_7637 (j : ℕ) (lo hi : ℝ) (i : ℕ) (μ : ℝ) : 0 ≤ aux_sym_7739 j lo hi i μ ∧ aux_sym_7739 j lo hi i μ ≤ 1 := by
  unfold aux_sym_7739
  split_ifs <;> norm_num

theorem aux_eq_lem_4204 (j : ℕ) (de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL : ℝ) (i : ℕ) (μ : ℝ) :
    auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ = aux_sym_113 (4 * (AuxNs5789.aux_sym_338 (aux_sym_5421 aux_sym_826 aux_sym_9436 μ) e ((4 * j + 2) ^ 3) i - AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j))
      (20 / de * AuxNs5789.aux_sym_338 (aux_sym_5421 h_step_23122 h_step_731 μ) e ((4 * j + 2) ^ 3) i) (20 / de * AuxNs5789.aux_sym_338 (aux_sym_5421 h_step_53533 lL μ) e ((4 * j + 2) ^ 3) i) := rfl

theorem integrable_integral_le_lem_2 {lo hi de e : ℝ} (j : ℕ) (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (h_step_35206 : de ≤ 1 / 10)
    (he : 0 ≤ e) (aux_sym_7719 : e ≤ de / (50 * ((4 * j + 2) ^ 3 : ℕ))) {aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL : ℝ}
    (hH : 0 < aux_sym_826 ∧ aux_sym_826 ≤ lo ∧ 8 * ((4 * j + 2) ^ 3 : ℕ) * hi ≤ aux_sym_9436) (hU : 0 < h_step_23122 ∧ h_step_23122 ≤ lo ∧ h_step_731 = 2 * hi)
    (hL : 0 < h_step_53533 ∧ h_step_53533 < lL ∧ 2 * lo * (1 / h_step_53533 - 1 / lL) = 1 ∧ 8 * hi ≤ lL) :
    (∀ i μ, 0 ≤ auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ ∧ auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ ≤ aux_sym_7739 j lo hi i μ) ∧
      (∀ i < j, ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ = 1) ∧
      (∀ i, IntegrableOn (fun μ => (auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ - aux_sym_7739 j lo hi i μ) ^ 2 / μ) (Set.Ioi 0)) ∧
      ∑ i ∈ Finset.range j, ∫ μ in Set.Ioi (0 : ℝ), (auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ - aux_sym_7739 j lo hi i μ) ^ 2 / μ ≤
        3 * j * de := by
  obtain ⟨h_step_9845, h_step_11626, hlH⟩ := hH
  obtain ⟨htU, h_step_28158, h_step_50655⟩ := hU
  obtain ⟨h_step_14728, h_step_35260, heqL, h_step_40477⟩ := hL
  have hhi : 0 < hi := hlo.trans hlh
  have h_step_7190 : (0 : ℝ) < ((4 * j + 2) ^ 3 : ℕ) := by positivity
  have hN1 : (1 : ℝ) ≤ ((4 * j + 2) ^ 3 : ℕ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have h_step_6626 : aux_sym_826 ≤ aux_sym_9436 := by nlinarith
  have h_step_40779 : h_step_23122 ≤ h_step_731 := by rw [h_step_50655]; linarith
  have hw0 : ∀ k, 0 ≤ AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) k := fun k => AuxNs5789.aux_le_lem_5804 1 0 _ k
  have hwa : Antitone (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3)) := AuxNs5789.aux_lem_11652 le_rfl _
  have hwq : ∀ k, AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) k ≤ ((4 * j + 2) ^ 3 : ℕ) / 4 :=
    fun k => AuxNs5789.aux_le_lem_10187 le_rfl le_rfl _ k
  have h_step_16362 : ∀ i < j, 1 / 2 ≤ AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) i - AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
    fun i hi => AuxNs5789.aux_le_lem_2236 j hi
  have heN : e * ((4 * j + 2) ^ 3 : ℕ) ≤ de / 50 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 50 * ((4 * j + 2) ^ 3 : ℕ))).1 aux_sym_7719
    nlinarith
  have aux_sym_7741 : ∀ i μ, 0 ≤ auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ ∧ auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ ≤ aux_sym_7739 j lo hi i μ := by
    intro i μ
    rw [aux_eq_lem_4204]
    refine ⟨aux_le_lem_10589 _ _ _, ?_⟩
    unfold aux_sym_7739
    split_ifs with hc
    · exact aux_le_lem_10147 _ _ _
    · by_cases hij : i < j
      · have hn : μ ∉ Set.Ioo lo hi := fun h => hc ⟨hij, h⟩
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hn
        rcases hn with h | h
        · rcases le_total 0 μ with h0 | h0
          · have hg := (aux_le_lem_9283 hlo hlh hde h_step_35206 h_step_14728 h_step_35260 heqL h_step_40477).1 μ h0 h
            refine aux_le_lem_10653 _ _ ?_
            rw [aux_eq_zero_lem_1903 hg he, mul_zero]
          · have hg := aux_le_lem_6654 h_step_14728 h_step_35260.le h0
            refine aux_le_lem_10653 _ _ ?_
            rw [aux_eq_zero_lem_1903 (by linarith) he, mul_zero]
        · have hg := (aux_le_lem_2361 (de := de) hlo hlh htU h_step_28158 h_step_50655).1 μ h
          refine aux_le_lem_2383 _ ?_ _
          rw [aux_eq_zero_lem_1903 hg he, mul_zero]
      · have h1 := aux_le_lem_8527 h_step_9845 h_step_6626 he ((4 * j + 2) ^ 3) i μ
        have h2 : AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) i ≤ AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j := hwa (not_lt.1 hij)
        refine aux_le_lem_817 ?_ _ _
        linarith
  have h_step_15388 : ∀ i < j, ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ = 1 := by
    intro i hij μ hμ
    obtain ⟨hμ1, h_step_55639⟩ := hμ
    have h_step_1756 : lo ≤ μ := by nlinarith
    have h_step_23156 : μ ≤ hi := by nlinarith
    have hwi : 1 / 2 ≤ AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) i := by
      have := h_step_16362 i hij
      have := hw0 (i + 1)
      linarith
    rw [aux_eq_lem_4204]
    apply aux_eq_lem_7629
    · have hγ := aux_le_lem_7220 (N := (4 * j + 2) ^ 3) (by positivity) hlo h_step_9845 h_step_11626 hlH ⟨h_step_1756, h_step_23156⟩
      have hq : 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have h_step_29846 : 0 ≤ aux_sym_5421 aux_sym_826 aux_sym_9436 μ := by linarith
      have hr := (AuxNs5789.aux_le_lem_3959 h_step_29846 he ((4 * j + 2) ^ 3) i).1
      have h_step_498 : AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j ≤ AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) (i + 1) := hwa (by omega)
      have hh := h_step_16362 i hij
      have e1 : (1 - 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ))) * AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) i ≤
          aux_sym_5421 aux_sym_826 aux_sym_9436 μ * AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) i := mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : (1 - 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ))) * AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) i =
          AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) i - AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) i / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) := by ring
      have aux_sym_7858 : AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) i / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) ≤ 1 / 16 := by
        rw [div_le_iff₀ (by positivity)]
        have := hwq i
        nlinarith
      linarith
    · have hγ := (aux_le_lem_2361 (de := de) hlo hlh htU h_step_28158 h_step_50655).2 μ ⟨h_step_1756, h_step_55639⟩
      have h_step_29846 : 0 ≤ aux_sym_5421 h_step_23122 h_step_731 μ := by linarith
      have hr := (AuxNs5789.aux_le_lem_3959 h_step_29846 he ((4 * j + 2) ^ 3) i).1
      have e1 : de * AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) i ≤ aux_sym_5421 h_step_23122 h_step_731 μ * AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : de * (1 / 2) ≤ de * AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) i := mul_le_mul_of_nonneg_left hwi hde.le
      rw [show 20 / de * AuxNs5789.aux_sym_338 (aux_sym_5421 h_step_23122 h_step_731 μ) e ((4 * j + 2) ^ 3) i = 20 * AuxNs5789.aux_sym_338 (aux_sym_5421 h_step_23122 h_step_731 μ) e ((4 * j + 2) ^ 3) i / de by ring,
        le_div_iff₀ hde]
      linarith
    · have hγ := (aux_le_lem_9283 hlo hlh hde h_step_35206 h_step_14728 h_step_35260 heqL h_step_40477).2 μ ⟨hμ1, h_step_23156⟩
      have h_step_29846 : 0 ≤ aux_sym_5421 h_step_53533 lL μ := by linarith
      have hr := (AuxNs5789.aux_le_lem_3959 h_step_29846 he ((4 * j + 2) ^ 3) i).1
      have e1 : de / 6 * AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) i ≤ aux_sym_5421 h_step_53533 lL μ * AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : de / 6 * (1 / 2) ≤ de / 6 * AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_left hwi (by linarith)
      rw [show 20 / de * AuxNs5789.aux_sym_338 (aux_sym_5421 h_step_53533 lL μ) e ((4 * j + 2) ^ 3) i = 20 * AuxNs5789.aux_sym_338 (aux_sym_5421 h_step_53533 lL μ) e ((4 * j + 2) ^ 3) i / de by ring,
        le_div_iff₀ hde]
      linarith
  have h_step_9883 : ∀ i, IntegrableOn (fun μ => (auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ - aux_sym_7739 j lo hi i μ) ^ 2 / μ) (Set.Ioi 0) ∧
      ∫ μ in Set.Ioi (0 : ℝ), (auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ - aux_sym_7739 j lo hi i μ) ^ 2 / μ ≤ 3 * de := by
    intro i
    refine integrable_integral_le_of_measurable_lem (f := fun μ => (auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ - aux_sym_7739 j lo hi i μ) ^ 2) hlo hlh hde h_step_35206
      (((measurable_lem_171 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i).sub (measurable_lem_22 j lo hi i)).pow_const 2) ?_ ?_ ?_
    · intro μ _
      obtain ⟨h0, h1⟩ := aux_sym_7741 i μ
      obtain ⟨aux_sym_3389, aux_sym_8407⟩ := aux_le_lem_7637 j lo hi i μ
      have aux_sym_6653 : 0 ≤ aux_sym_7739 j lo hi i μ - auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ := by linarith
      have aux_sym_1538 : aux_sym_7739 j lo hi i μ - auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ ≤ 1 := by linarith
      refine ⟨sq_nonneg _, ?_⟩
      nlinarith
    · intro μ _ hμ
      have aux_sym_989 : aux_sym_7739 j lo hi i μ = 0 := by
        unfold aux_sym_7739
        rw [if_neg fun h => hμ h.2]
      obtain ⟨h0, h1⟩ := aux_sym_7741 i μ
      rw [aux_sym_989] at h1
      show (auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ - aux_sym_7739 j lo hi i μ) ^ 2 = 0
      rw [aux_sym_989, le_antisymm h1 h0]
      norm_num
    · intro μ hμ
      obtain ⟨hμ1, h_step_55639⟩ := hμ
      show (auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ - aux_sym_7739 j lo hi i μ) ^ 2 = 0
      by_cases hij : i < j
      · have hIoo : μ ∈ Set.Ioo lo hi := ⟨by nlinarith, by nlinarith⟩
        have hb1 : aux_sym_7739 j lo hi i μ = 1 := by
          unfold aux_sym_7739
          rw [if_pos ⟨hij, hIoo⟩]
        rw [hb1, h_step_15388 i hij μ ⟨hμ1, h_step_55639⟩]
        norm_num
      · have aux_sym_989 : aux_sym_7739 j lo hi i μ = 0 := by
          unfold aux_sym_7739
          rw [if_neg fun h => hij h.1]
        obtain ⟨h0, h1⟩ := aux_sym_7741 i μ
        rw [aux_sym_989] at h1
        rw [aux_sym_989, le_antisymm h1 h0]
        norm_num
  refine ⟨aux_sym_7741, h_step_15388, fun i => (h_step_9883 i).1, ?_⟩
  calc ∑ i ∈ Finset.range j, ∫ μ in Set.Ioi (0 : ℝ), (auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ - aux_sym_7739 j lo hi i μ) ^ 2 / μ
      ≤ ∑ _i ∈ Finset.range j, 3 * de := Finset.sum_le_sum fun i _ => (h_step_9883 i).2
    _ = 3 * j * de := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end aux_sym_9833.aux_sym_7357
