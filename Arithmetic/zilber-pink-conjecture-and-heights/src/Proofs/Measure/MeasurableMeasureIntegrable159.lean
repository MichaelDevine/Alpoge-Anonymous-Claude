module
public import Proofs.Finset.ExpNnrealFinset8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833

open aux_sym_9833.AuxNs38 MeasureTheory

private def auxDef_7265 (B : ℕ) (c : ℝ) (d : ℕ) (y : ℝ) : ℝ := if d < aux_sym_10931 B c y then 1 else 0

private def indicatorDef (B A : ℕ) (j u w : ℝ) (a d : ℕ) : ℝ → ℝ :=
  (Set.Ioc j u).indicator fun μ =>
    (auxDef_7265 B (auxDef_1323 B A a) d (μ / w) - auxDef_7265 B (auxDef_1323 B A (a + 1)) d (μ / w)) / μ

private def expDef_27 (g : aux_sym_6503) (B A : ℕ) (w : ℝ) (a d i : ℕ) : ℝ :=
  auxDef_7265 B (auxDef_1323 B A (a + 1)) d (g.β * Real.exp (i * g.η) / w) -
    auxDef_7265 B (auxDef_1323 B A (a + 1)) d (g.β * Real.exp ((i + 1) * g.η) / w)

private def finsetIndicatorSumDef_2 (g : aux_sym_6503) (B A : ℕ) (w : ℝ) (L I a d : ℕ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico L I, (g.aux_sym_2084 i).indicator (fun x => expDef_27 g B A w a d i / x) μ

private theorem aux_lem_4426 (B : ℕ) (c : ℝ) : Antitone fun μ : ℝ => aux_sym_10931 B c μ := by
  intro μ μ' h
  unfold aux_sym_10931
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans_le (aux_lem_14786 B i h)⟩

private theorem measurable_lem_17 (B : ℕ) (c : ℝ) (d : ℕ) {w : ℝ} (hw : 0 < w) :
    Measurable fun μ : ℝ => auxDef_7265 B c d (μ / w) := by
  have hmono : Antitone fun μ : ℝ => aux_sym_10931 B c (μ / w) :=
    fun x y hxy => aux_lem_4426 B c (div_le_div_of_nonneg_right hxy hw.le)
  have hm := hmono.measurable
  unfold auxDef_7265
  exact Measurable.ite (hm (MeasurableSet.of_discrete (s := {n : ℕ | d < n}))) measurable_const
    measurable_const

private theorem aux_le_lem_5405 (B : ℕ) (c : ℝ) (d : ℕ) (y : ℝ) : 0 ≤ auxDef_7265 B c d y ∧ auxDef_7265 B c d y ≤ 1 := by
  unfold auxDef_7265
  split_ifs <;> norm_num

private theorem finset_sum_le_lem_67 (B : ℕ) (c : ℝ) (n : ℕ) (y : ℝ) :
    ∑ d ∈ Finset.Ico 1 n, auxDef_7265 B c d y ≤ aux_sym_10931 B c y := by
  unfold auxDef_7265
  rw [Finset.sum_boole]
  have hsub : (Finset.Ico 1 n).filter (fun d => d < aux_sym_10931 B c y) ⊆ Finset.range (aux_sym_10931 B c y) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
    exact hd.2
  have h := Finset.card_le_card hsub
  rw [Finset.card_range] at h
  exact_mod_cast h

private theorem integrable_lem_12 {B A : ℕ} {j u w : ℝ} (hj : 0 < j) (hw : 0 < w) (a d : ℕ) :
    Integrable (indicatorDef B A j u w a d) := by
  unfold indicatorDef
  rw [integrable_indicator_iff measurableSet_Ioc]
  have hmeas : Measurable fun μ : ℝ =>
      (auxDef_7265 B (auxDef_1323 B A a) d (μ / w) - auxDef_7265 B (auxDef_1323 B A (a + 1)) d (μ / w)) / μ :=
    ((measurable_lem_17 B _ d hw).sub (measurable_lem_17 B _ d hw)).div measurable_id
  refine Measure.integrableOn_of_bounded (M := j⁻¹) ?_ hmeas.aestronglyMeasurable ?_
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := lt_trans hj hμ.1
    have h1 := aux_le_lem_5405 B (auxDef_1323 B A a) d (μ / w)
    have h2 := aux_le_lem_5405 B (auxDef_1323 B A (a + 1)) d (μ / w)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hμ0]
    have habs : |auxDef_7265 B (auxDef_1323 B A a) d (μ / w) - auxDef_7265 B (auxDef_1323 B A (a + 1)) d (μ / w)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc _ ≤ 1 / μ := div_le_div_of_nonneg_right habs hμ0.le
      _ ≤ j⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hj hμ.1.le

private theorem exp_lt_lem_6 (g : aux_sym_6503) (i : ℕ) : 0 < g.β * Real.exp (i * g.η) :=
  mul_pos g.fld_2271 (Real.exp_pos _)

private theorem integrable_lem_58 (g : aux_sym_6503) (i : ℕ) (c : ℝ) :
    IntegrableOn (fun x : ℝ => c / x) (g.aux_sym_2084 i) := by
  have hp := exp_lt_lem_6 g i
  have hc : ContinuousOn (fun x : ℝ => c / x)
      (Set.Icc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))) :=
    continuousOn_const.div continuousOn_id fun x hx => (lt_of_lt_of_le hp hx.1).ne'
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private theorem measurable_lem_110 (g : aux_sym_6503) (i : ℕ) : MeasurableSet (g.aux_sym_2084 i) := measurableSet_Ioc

private theorem integrable_indicator_lem_9 (g : aux_sym_6503) (i : ℕ) (c : ℝ) :
    Integrable fun μ => (g.aux_sym_2084 i).indicator (fun x : ℝ => c / x) μ :=
  (integrable_indicator_iff (measurable_lem_110 g i)).2 (integrable_lem_58 g i c)

private theorem integrable_lem_18 (g : aux_sym_6503) (B A : ℕ) (w : ℝ) (L I a d : ℕ) :
    Integrable (finsetIndicatorSumDef_2 g B A w L I a d) := by
  unfold finsetIndicatorSumDef_2
  exact integrable_finsetSum _ fun i _ => integrable_indicator_lem_9 g i _

private theorem aux_lem_27102 (g : aux_sym_6503) (i : ℕ) (c : ℝ) :
    ∫ x in g.aux_sym_2084 i, c / x = c * g.η := by
  have hp := exp_lt_lem_6 g i
  have hq : 0 < g.β * Real.exp ((i + 1) * g.η) := mul_pos g.fld_2271 (Real.exp_pos _)
  have hpq : g.β * Real.exp (i * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [g.fld_2681])) g.fld_2271.le
  unfold aux_sym_6503.aux_sym_2084
  rw [← intervalIntegral.integral_of_le hpq]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hp hq, mul_div_mul_left _ _ g.fld_2271.ne',
    ← Real.exp_sub, Real.log_exp]
  ring

private theorem integral_finset_eq_lem_8 (g : aux_sym_6503) (B A : ℕ) (w : ℝ) (L I a d : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), finsetIndicatorSumDef_2 g B A w L I a d μ = ∑ i ∈ Finset.Ico L I, expDef_27 g B A w a d i * g.η := by
  unfold finsetIndicatorSumDef_2
  rw [integral_finsetSum _ fun i _ => (integrable_indicator_lem_9 g i _).integrableOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : g.aux_sym_2084 i ⊆ Set.Ioi 0 := fun x hx => lt_trans (exp_lt_lem_6 g i) hx.1
  rw [setIntegral_indicator (measurable_lem_110 g i), Set.inter_eq_right.2 hsub, aux_lem_27102]

private theorem exp_finset_mem_lem (g : aux_sym_6503) (B A : ℕ) (w : ℝ) (a d : ℕ) {L I : ℕ} (h_step_14086 : L ≤ I) :
    ∑ i ∈ Finset.Ico L I, expDef_27 g B A w a d i =
      auxDef_7265 B (auxDef_1323 B A (a + 1)) d (g.β * Real.exp (L * g.η) / w) -
        auxDef_7265 B (auxDef_1323 B A (a + 1)) d (g.β * Real.exp (I * g.η) / w) := by
  induction I, h_step_14086 using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    unfold expDef_27
    push_cast
    ring

private theorem finset_sum_le_lem_95 (g : aux_sym_6503) (B A : ℕ) {w : ℝ} (hw : 0 < w) (a n : ℕ) {L I : ℕ}
    (h_step_14086 : L ≤ I) :
    ∑ d ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Ico L I, expDef_27 g B A w a d i ≤ (aux_sym_10891 B : ℝ) / 8 + 3 := by
  simp_rw [exp_finset_mem_lem g B A w a _ h_step_14086]
  set y := g.β * Real.exp (L * g.η) / w
  have hy : 0 < y := div_pos (exp_lt_lem_6 g L) hw
  have hc : 0 ≤ auxDef_1323 B A (a + 1) := by
    unfold auxDef_1323 logDef_8
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
      (Real.log_nonneg (by unfold aux_sym_10891; norm_cast; omega)))) (Nat.cast_nonneg _)
  calc _ ≤ ∑ d ∈ Finset.Ico 1 n, auxDef_7265 B (auxDef_1323 B A (a + 1)) d y :=
        Finset.sum_le_sum fun d _ => by linarith [(aux_le_lem_5405 B (auxDef_1323 B A (a + 1)) d
          (g.β * Real.exp (I * g.η) / w)).1]
    _ ≤ aux_sym_10931 B (auxDef_1323 B A (a + 1)) y := finset_sum_le_lem_67 _ _ _ _
    _ ≤ aux_sym_217 B (auxDef_1323 B A (a + 1)) y := by
        unfold aux_sym_217
        exact_mod_cast le_max_right _ _
    _ ≤ _ := aux_sym_10940 hc hy

private theorem integral_log_le_lem_11 {B A m' : ℕ} {j u w : ℝ} (hj : 0 < j) (h_step_47659 : j ≤ u) (hw : 0 < w)
    (h_step_13229 : aux_sym_10891 B ≤ m') (n : ℕ) :
    ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, ∫ μ in Set.Ioi (0 : ℝ), indicatorDef B A j u w a d μ ≤
      m' * Real.log (u / j) := by
  have hint := fun a d => integrable_lem_12 (B := B) (A := A) (u := u) hj hw a d
  have hswap : ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, ∫ μ in Set.Ioi (0 : ℝ), indicatorDef B A j u w a d μ =
      ∫ μ in Set.Ioi (0 : ℝ), ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, indicatorDef B A j u w a d μ := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => (hint a d).integrableOn]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun d _ => (hint a d).integrableOn]
  have hu : 0 < u := lt_of_lt_of_le hj h_step_47659
  have aux_sym_7917 : IntegrableOn (fun x : ℝ => (m' : ℝ) / x) (Set.Ioc j u) := by
    have hc : ContinuousOn (fun x : ℝ => (m' : ℝ) / x) (Set.Icc j u) :=
      continuousOn_const.div continuousOn_id fun x hx => (lt_of_lt_of_le hj hx.1).ne'
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [hswap]
  calc _ ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc j u).indicator (fun x : ℝ => (m' : ℝ) / x) μ := by
        refine setIntegral_mono
          (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => hint a d).integrableOn
          ((integrable_indicator_iff measurableSet_Ioc).2 aux_sym_7917).integrableOn fun μ => ?_
        by_cases hμ : μ ∈ Set.Ioc j u
        · have hμ0 : 0 < μ := lt_trans hj hμ.1
          simp only [indicatorDef, Set.indicator_of_mem hμ]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_div]
          apply div_le_div_of_nonneg_right _ hμ0.le
          have h_step_24092 : ∀ d, ∑ a ∈ Finset.range A, (auxDef_7265 B (auxDef_1323 B A a) d (μ / w) -
              auxDef_7265 B (auxDef_1323 B A (a + 1)) d (μ / w)) =
              auxDef_7265 B (auxDef_1323 B A 0) d (μ / w) - auxDef_7265 B (auxDef_1323 B A A) d (μ / w) :=
            fun d => Finset.sum_range_sub' (fun a => auxDef_7265 B (auxDef_1323 B A a) d (μ / w)) A
          simp_rw [h_step_24092]
          calc _ ≤ ∑ d ∈ Finset.Ico 1 n, auxDef_7265 B (auxDef_1323 B A 0) d (μ / w) :=
                Finset.sum_le_sum fun d _ => by
                  linarith [(aux_le_lem_5405 B (auxDef_1323 B A A) d (μ / w)).1]
            _ ≤ aux_sym_10931 B (auxDef_1323 B A 0) (μ / w) := finset_sum_le_lem_67 _ _ _ _
            _ ≤ (aux_sym_10891 B : ℝ) := by
                exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range _).le
            _ ≤ m' := by exact_mod_cast h_step_13229
        · simp [indicatorDef, Set.indicator_of_notMem hμ]
    _ = m' * Real.log (u / j) := by
        have hsub : Set.Ioc j u ⊆ Set.Ioi 0 := fun x hx => lt_trans hj hx.1
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 hsub,
          ← intervalIntegral.integral_of_le h_step_47659]
        simp_rw [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hj hu, div_eq_mul_inv]

section
variable {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA aux_sym_6470 : ℕ → ℕ}

def integralDef_7 (hT : ExpStruct4 g L m (2 ^ h) k wd r iA aux_sym_6470) (ℓ : ℝ) (α a : Fin (2 ^ h)) (d : ℕ) : ℝ :=
  ∫ μ in Set.Ioi (0 : ℝ),
    ((nnrealDef_15 m (2 ^ h) k wd (r α) (auxDef_11423 g L m ℓ wd) (auxDef_5223 hT α a α.isLt) α a d μ : ℝ) -
      ((auxDef_5223 hT α a α.isLt).nnrealFinsetIndicatorDef (iA α) d μ : ℝ)) ^ 2 / μ

private theorem integral_exp_le_lem_17 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct4 g L m (2 ^ h) k wd r iA aux_sym_6470) (hE : integralExpFinsetDef g L m h ℓ wd iA aux_sym_6470)
    (α a : Fin (2 ^ h)) {d : ℕ} (hd : 1 ≤ d) :
    integralDef_7 hT ℓ α a d ≤
      (∫ μ in Set.Ioi (0 : ℝ), indicatorDef (aux_sym_6783 m) (2 ^ h) (g.auxDef_4211 L)
          (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ) +
        ∫ μ in Set.Ioi (0 : ℝ), finsetIndicatorSumDef_2 g (aux_sym_6783 m) (2 ^ h) (r α * wd) L (iA α) a d μ := by
  have hj : 0 < g.auxDef_4211 L := mul_pos g.fld_2271 (Real.exp_pos _)
  have h_step_26456 := hT.aux_sym_1025 α α.isLt
  have hw : 0 < r α * wd := mul_pos (by linarith [h_step_26456.1]) hT.aux_sym_6118
  have h1 := integrable_lem_12 (B := aux_sym_6783 m) (A := 2 ^ h) (u := g.β * Real.exp (iA α * g.η)) hj hw a d
  have h2 := integrable_lem_18 g (aux_sym_6783 m) (2 ^ h) (r α * wd) L (iA α) a d
  rw [← integral_add h1.integrableOn h2.integrableOn]
  refine integral_mono_of_nonneg ?_ (h1.add h2).integrableOn ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    exact div_nonneg (sq_nonneg _) (le_of_lt hμ)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := hμ
    beta_reduce
    by_cases h_step_14393 : μ ≤ g.auxDef_4211 L
    · rw [aux_lem_14367 hR hT hE α a d hμ0 h_step_14393]
      have hf : indicatorDef (aux_sym_6783 m) (2 ^ h) (g.auxDef_4211 L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ
          = 0 := Set.indicator_of_notMem (fun h' => not_lt.2 h_step_14393 h'.1) _
      have ht : finsetIndicatorSumDef_2 g (aux_sym_6783 m) (2 ^ h) (r α * wd) L (iA α) a d μ = 0 := by
        unfold finsetIndicatorSumDef_2
        refine Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (fun h' => ?_) _
        have h_step_26368 : L ≤ i := (Finset.mem_Ico.1 hi).1
        have hle : g.auxDef_4211 L ≤ g.β * Real.exp (i * g.η) := by
          unfold aux_sym_6503.auxDef_4211 aux_sym_6503.expDef_36
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (by exact_mod_cast h_step_26368) g.fld_2681.le)) g.fld_2271.le
        exact absurd (lt_of_le_of_lt hle h'.1) (not_lt.2 h_step_14393)
      simp [hf, ht]
    · have h_step_22114 : g.auxDef_4211 L < μ := lt_of_not_ge h_step_14393
      refine (div_le_div_of_nonneg_right (exp_finset_le_lem_13 hR hT hE α a hd h_step_22114) hμ0.le).trans
        (le_of_eq ?_)
      rw [add_div, Finset.sum_div]
      congr 1
      · unfold indicatorDef auxDef_7265
        by_cases h_step_3850 : μ ≤ g.β * Real.exp (iA α * g.η)
        · rw [Set.indicator_of_mem (show μ ∈ Set.Ioc (g.auxDef_4211 L) _ from ⟨h_step_22114, h_step_3850⟩)]
          simp [h_step_3850]
        · rw [Set.indicator_of_notMem (fun h' => h_step_3850 h'.2)]
          simp [h_step_3850]
      · unfold finsetIndicatorSumDef_2
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h_step_27829 : μ ∈ g.aux_sym_2084 i
        · rw [Set.indicator_of_mem h_step_27829, Set.indicator_of_mem h_step_27829, Pi.one_apply, one_mul]
          rfl
        · rw [Set.indicator_of_notMem h_step_27829, Set.indicator_of_notMem h_step_27829, zero_mul, zero_div]

theorem log_finset_le_lem_8 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct4 g L m (2 ^ h) k wd r iA aux_sym_6470) (hE : integralExpFinsetDef g L m h ℓ wd iA aux_sym_6470)
    (α : Fin (2 ^ h)) :
    ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), integralDef_7 hT ℓ α a d ≤
      m * (Real.log ((m : ℝ) * wd / g.auxDef_4211 L) + 1) + (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3) := by
  have hα := α.isLt
  have hj : 0 < g.auxDef_4211 L := mul_pos g.fld_2271 (Real.exp_pos _)
  have h_step_26456 := hT.aux_sym_1025 α hα
  have hw : 0 < r α * wd := mul_pos (by linarith [h_step_26456.1]) hT.aux_sym_6118
  have h_step_40688 := hT.aux_sym_6118
  have h_step_23314 := hE.1 α hα
  have h_step_26068 : 12 ≤ m := hT.m_ge
  have hm : (12 : ℝ) ≤ m := by exact_mod_cast h_step_26068
  have h_step_13229 : aux_sym_10891 (aux_sym_6783 m) ≤ m := by
    unfold aux_sym_10891 aux_sym_6783
    omega
  have h_step_14086 : L ≤ iA α := (hT.tiles α hα).1
  have h_step_3408 : g.auxDef_4211 L ≤ wd := by
    have hp : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ (by linarith)
    exact le_trans (le_mul_of_one_le_right hj.le hp) hR.fld_1878
  have h_step_47659 : g.auxDef_4211 L ≤ g.β * Real.exp (iA α * g.η) := by
    have h_step_46815 := h_step_23314.2.2.1
    nlinarith
  have h_step_38990 : 0 < (m : ℝ) * wd / g.auxDef_4211 L := div_pos (by positivity) hj
  have aux_sym_5417 : Real.log (g.β * Real.exp (iA α * g.η) / g.auxDef_4211 L) ≤
      Real.log ((m : ℝ) * wd / g.auxDef_4211 L) + 1 := by
    have he : 1.3 * Real.exp g.η ≤ Real.exp 1 := by
      have h1 : Real.exp 1 = Real.exp (1 - g.η) * Real.exp g.η := by
        rw [← Real.exp_add]
        ring_nf
      have h2 : (1 - g.η) + 1 ≤ Real.exp (1 - g.η) := Real.add_one_le_exp _
      have h3 := g.fld_1681
      rw [h1]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hu := h_step_23314.2.2.2.1
    have hle : g.β * Real.exp (iA α * g.η) / g.auxDef_4211 L ≤ (m : ℝ) * wd / g.auxDef_4211 L * Real.exp 1 := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hj.le
      calc _ ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η := hu
        _ = ((m : ℝ) * wd) * (1.3 * Real.exp g.η) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
    calc _ ≤ Real.log ((m : ℝ) * wd / g.auxDef_4211 L * Real.exp 1) :=
          Real.log_le_log (div_pos (lt_of_lt_of_le hj h_step_47659) hj) hle
      _ = _ := by rw [Real.log_mul h_step_38990.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h_step_35130 : ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      indicatorDef (aux_sym_6783 m) (2 ^ h) (g.auxDef_4211 L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ ≤
      m * (Real.log ((m : ℝ) * wd / g.auxDef_4211 L) + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun a => ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      indicatorDef (aux_sym_6783 m) (2 ^ h) (g.auxDef_4211 L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ)]
    exact (integral_log_le_lem_11 hj h_step_47659 hw h_step_13229 _).trans
      (mul_le_mul_of_nonneg_left aux_sym_5417 (Nat.cast_nonneg _))
  have h_step_29447 : ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      finsetIndicatorSumDef_2 g (aux_sym_6783 m) (2 ^ h) (r α * wd) L (iA α) a d μ ≤
      (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3) := by
    have aux_sym_3753 : ∀ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
        finsetIndicatorSumDef_2 g (aux_sym_6783 m) (2 ^ h) (r α * wd) L (iA α) a d μ ≤ g.η * ((m : ℝ) / 8 + 3) := by
      intro a
      simp_rw [integral_finset_eq_lem_8, ← Finset.sum_mul]
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ g.fld_2681.le
      refine (finset_sum_le_lem_95 g _ _ hw _ _ h_step_14086).trans ?_
      have : (aux_sym_10891 (aux_sym_6783 m) : ℝ) ≤ m := by exact_mod_cast h_step_13229
      linarith
    calc _ ≤ ∑ _a : Fin (2 ^ h), g.η * ((m : ℝ) / 8 + 3) := Finset.sum_le_sum fun a _ => aux_sym_3753 a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  calc _ ≤ ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m),
        ((∫ μ in Set.Ioi (0 : ℝ), indicatorDef (aux_sym_6783 m) (2 ^ h) (g.auxDef_4211 L)
            (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ) +
          ∫ μ in Set.Ioi (0 : ℝ), finsetIndicatorSumDef_2 g (aux_sym_6783 m) (2 ^ h) (r α * wd) L (iA α) a d μ) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d hd =>
          integral_exp_le_lem_17 hR hT hE α a (Finset.mem_Ico.1 hd).1
    _ = _ := by simp only [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add h_step_35130 h_step_29447

end

end aux_sym_9833
