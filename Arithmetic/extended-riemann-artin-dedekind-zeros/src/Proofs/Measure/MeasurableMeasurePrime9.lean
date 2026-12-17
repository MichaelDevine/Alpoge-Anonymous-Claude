module
public import Proofs.Measure.MeasurableMeasureZmodMem
public import Proofs.Measure.MeasurablePrimeNnreal2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689.AuxNs4331

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs4689

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem measurable_lem_162 (a : ℝ) (e : ℕ) : Measurable (aux_sym_8722 a e) := by
  unfold aux_sym_8722
  exact Continuous.measurable (by fun_prop)

theorem aux_le_lem_1646 (a : ℝ) (e : ℕ) (μ : ℝ) : 0 ≤ aux_sym_8722 a e μ := le_max_left _ _

theorem aux_le_lem_1788 {a μ : ℝ} (ha : 0 ≤ a) (e : ℕ) (hμ : μ < 0.76 * a) : aux_sym_8722 a e μ ≤ a := by
  unfold aux_sym_8722
  have := abs_nonneg (a - e * μ)
  exact max_le ha (by linarith)

theorem aux_le_lem_7808 (i : Fin (r + 1)) : aux_sym_10207.AuxNs829.aux_sym_7793 r i ≤ r / 2 := by
  unfold aux_sym_10207.AuxNs829.aux_sym_7793
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  linarith

theorem measurable_lem_78 (a : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (auxDef_12375 a B e) := by
  unfold auxDef_12375 auxDef_1974
  refine (hB.diff ?_).inter ?_
  · exact measurableSet_Ici
  · exact measurableSet_lt (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))

theorem measurable_lem_48 (a lo : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (iUnionDef_2 a lo B) := by
  unfold iUnionDef_2
  refine (MeasurableSet.union ?_ (Finset.measurableSet_biUnion _ fun e _ => measurable_lem_78 a hB e)).compl
  unfold auxDef_1974
  exact measurableSet_Ici

theorem aux_lem_10648 (L : NnrealStruct2 p n) : auxDef_3059 n (nnrealIndicatorDef_4 r L.a L.b L.c) :=
  aux_sym_10207.AuxNs4689.AuxNs3473.aux_lem_18757 L

theorem of_measurable_lem_25 (L : NnrealStruct2 p n) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    auxDef_3059 n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) := by
  obtain ⟨aux_sym_7610, ⟨aux_sym_7990, hBc⟩, hca, _⟩ := L.fld_1563
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have aux_sym_8976 := measurable_lem_78 (L.a : ℝ) hB e
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (aux_sym_7990 + r / 2) + L.a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine Measurable.indicator ?_ aux_sym_8976
    by_cases hm : m < L.aux_sym_7644
    · simp only [hm, ↓reduceIte]
      have hc := aux_sym_7610 m
      have hg := measurable_lem_162 (L.a : ℝ) e
      fun_prop
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · simp only [nnrealIndicatorDef_2, Set.indicator]
    split_ifs with hμ hm
    · apply Real.toNNReal_le_toNNReal
      have h_step_21050 : μ < 0.76 * (L.a : ℝ) := by
        have h := hμ.1.2
        simp only [auxDef_1974, Set.mem_setOf_eq, not_le] at h
        exact h
      have hc : (L.c m μ : ℝ) ≤ aux_sym_7990 := by exact_mod_cast hBc m μ
      have hg0 := aux_le_lem_1646 (L.a : ℝ) e μ
      have hg := aux_le_lem_1788 ha e h_step_21050
      have h1 : aux_sym_8722 L.a e μ * aux_sym_10207.AuxNs829.aux_sym_7793 r i ≤ aux_sym_8722 L.a e μ * (r / 2) :=
        mul_le_mul_of_nonneg_left (aux_le_lem_7808 i) hg0
      have h2 : aux_sym_8722 L.a e μ * (r / 2) ≤ L.a * (r / 2) := mul_le_mul_of_nonneg_right hg (by positivity)
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * aux_sym_7990 := mul_le_mul_of_nonneg_left hc ha
      have h4 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      linarith
    · exact zero_le'
    · exact zero_le'
  · simp only [nnrealIndicatorDef_2, Set.indicator]
    split_ifs with hμ h1 h2
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c (m + 1) μ : ℝ) ≤ L.c m μ := by exact_mod_cast hca m μ
      have h3 : (L.a : ℝ) * L.c (m + 1) μ ≤ L.a * L.c m μ := mul_le_mul_of_nonneg_left hc ha
      linarith
    all_goals first
      | exact zero_le'
      | exact le_refl _
      | exact absurd (by omega : m < L.aux_sym_7644) h2
  · funext μ
    have hD : ¬ m < L.aux_sym_7644 := by
      have := L.fld_2396
      omega
    simp [nnrealIndicatorDef_2, hD]

theorem of_measurable_lem_18 (L : NnrealStruct2 p n) {B : Set ℝ} (hB : MeasurableSet B) :
    auxDef_3059 n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) := by
  obtain ⟨aux_sym_4348, _, hba, hbz⟩ := L.fld_371
  obtain ⟨aux_sym_7610, ⟨aux_sym_7990, hBc⟩, hca, hcz⟩ := L.fld_1563
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_step_12352 := measurable_lem_48 (L.a : ℝ) L.lo hB
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (aux_sym_7990 + r)).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine Measurable.indicator ?_ h_step_12352
    have hb := aux_sym_4348 m
    have hc := aux_sym_7610 m
    fun_prop
  · simp only [nnrealIndicatorDef_8, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c m μ : ℝ) ≤ aux_sym_7990 := by exact_mod_cast hBc m μ
      have hb1 : (L.b m μ : ℝ) ≤ 1 := by exact_mod_cast L.fld_1478 m μ
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * aux_sym_7990 := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b m μ ≤ L.a * r * 1 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      nlinarith
    · exact zero_le'
  · simp only [nnrealIndicatorDef_8, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c (m + 1) μ : ℝ) ≤ L.c m μ := by exact_mod_cast hca m μ
      have hb : (L.b (m + 1) μ : ℝ) ≤ L.b m μ := by exact_mod_cast hba m μ
      have h3 : (L.a : ℝ) * L.c (m + 1) μ ≤ L.a * L.c m μ := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b (m + 1) μ ≤ L.a * r * L.b m μ :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg ha hr)
      nlinarith
    · exact le_refl _
  · funext μ
    have aux_sym_989 : L.b m = 0 := hbz m (L.fld_2396.trans hm)
    have hc0 : L.c m = 0 := hcz m (L.fld_2396.trans hm)
    simp [nnrealIndicatorDef_8, aux_sym_989, hc0]

end aux_sym_10207.AuxNs4689.AuxNs4331
