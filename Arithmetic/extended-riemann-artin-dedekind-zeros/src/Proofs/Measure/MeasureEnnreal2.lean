module
public import Proofs.Measure.MeasureIntegrableIntegral79

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs38

open MeasureTheory Set
open scoped ENNReal

def depth (m c μ : ℝ) : ℝ := (volume {v : ℝ | 0 < v ∧ ENNReal.ofReal c < aux_decl_740 m v μ}).toReal

def ennrealDef_5 (m c μ : ℝ) : Set ℝ := {v : ℝ | 0 < v ∧ ENNReal.ofReal c < aux_decl_740 m v μ}

theorem aux_eq_zero_lem_1363 (m v : ℝ) {μ : ℝ} (hμ : μ ≤ 0) : aux_decl_740 m v μ = 0 := by
  have h : μ / 2 ≤ 0 := by linarith
  simp [aux_decl_740, Set.Ioo_eq_empty_of_le h]

theorem aux_eq_lem_3506 {m μ : ℝ} (c : ℝ) (hμ : μ ≤ 0) : ennrealDef_5 m c μ = ∅ := by
  ext v
  simp [ennrealDef_5, aux_eq_zero_lem_1363 m v hμ]

theorem aux_subset_lem_25 {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    ennrealDef_5 m c μ ⊆ Ioo 0 (m * min μ 1 / 8) := by
  rintro v ⟨aux_sym_10642, hlt⟩
  refine ⟨aux_sym_10642, ?_⟩
  by_contra aux_sym_1561
  push_neg at aux_sym_1561
  have h_step_21241 : m * min μ 1 ≤ 8 * v := by linarith
  rw [aux_eq_zero_lem_1616 hm hμ h_step_21241] at hlt
  simp at hlt

theorem measure_ennreal_le_lem_3 {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    volume (ennrealDef_5 m c μ) ≤ ENNReal.ofReal (m * min μ 1 / 8) := by
  calc volume (ennrealDef_5 m c μ) ≤ volume (Ioo 0 (m * min μ 1 / 8)) :=
        measure_mono (aux_subset_lem_25 hm hμ)
    _ = ENNReal.ofReal (m * min μ 1 / 8) := by rw [Real.volume_Ioo, sub_zero]

theorem measure_ne_lem_4 {m : ℝ} (hm : 0 < m) (c μ : ℝ) : volume (ennrealDef_5 m c μ) ≠ ⊤ := by
  rcases le_or_gt μ 0 with h | h
  · simp [aux_eq_lem_3506 c h]
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (measure_ennreal_le_lem_3 hm h)

theorem aux_le_lem_64 {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) : depth m c μ ≤ m * min μ 1 / 8 := by
  have hM : 0 ≤ m * min μ 1 / 8 :=
    div_nonneg (mul_nonneg hm.le (le_min hμ.le zero_le_one)) (by norm_num)
  calc depth m c μ = (volume (ennrealDef_5 m c μ)).toReal := rfl
    _ ≤ (ENNReal.ofReal (m * min μ 1 / 8)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (measure_ennreal_le_lem_3 hm hμ)
    _ = m * min μ 1 / 8 := ENNReal.toReal_ofReal hM

theorem aux_mono_lem_92 {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c) : Monotone (depth m c) := by
  intro μ μ' h
  show (volume (ennrealDef_5 m c μ)).toReal ≤ (volume (ennrealDef_5 m c μ')).toReal
  rcases le_or_gt μ 0 with h0 | h0
  · rw [aux_eq_lem_3506 c h0]
    simp
  · refine ENNReal.toReal_mono (measure_ne_lem_4 hm c μ') (measure_mono ?_)
    rintro v ⟨aux_sym_6589, hlt⟩
    exact ⟨aux_sym_6589, lt_of_lt_of_le hlt (aux_le_lem_5852 m v h)⟩

theorem aux_lem_27580 {m : ℝ} (hm : 0 < m) (μ : ℝ) : Antitone fun c : ℝ => depth m c μ := by
  intro c c' h
  show (volume (ennrealDef_5 m c' μ)).toReal ≤ (volume (ennrealDef_5 m c μ)).toReal
  refine ENNReal.toReal_mono (measure_ne_lem_4 hm c μ) (measure_mono ?_)
  rintro v ⟨aux_sym_6589, hlt⟩
  exact ⟨aux_sym_6589, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hlt⟩

theorem ennreal_lt_lem {m c μ v : ℝ} (hm : 0 < m) (aux_sym_6589 : 0 < v) (h : v < depth m c μ) :
    ENNReal.ofReal c < aux_decl_740 m v μ := by
  by_contra hle
  push_neg at hle
  have hsub : ennrealDef_5 m c μ ⊆ Ioo 0 v := by
    rintro w ⟨hw, hlt⟩
    refine ⟨hw, ?_⟩
    by_contra hwv
    push_neg at hwv
    exact lt_irrefl _ (lt_of_lt_of_le hlt ((aux_le_lem_405 hm hwv μ).trans hle))
  have hle' : depth m c μ ≤ v := by
    calc depth m c μ = (volume (ennrealDef_5 m c μ)).toReal := rfl
      _ ≤ (volume (Ioo (0 : ℝ) v)).toReal := ENNReal.toReal_mono (by simp) (measure_mono hsub)
      _ = v := by rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal aux_sym_6589.le]
  linarith

theorem le_of_ennreal_lem {m c μ v : ℝ} (hm : 0 < m) (aux_sym_6589 : 0 < v)
    (h : ENNReal.ofReal c < aux_decl_740 m v μ) : v ≤ depth m c μ := by
  have hsub : Ioc 0 v ⊆ ennrealDef_5 m c μ := by
    rintro w ⟨hw, hwv⟩
    exact ⟨hw, lt_of_lt_of_le h (aux_le_lem_405 hm hwv μ)⟩
  calc v = (volume (Ioc (0 : ℝ) v)).toReal := by
        rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal aux_sym_6589.le]
    _ ≤ (volume (ennrealDef_5 m c μ)).toReal :=
        ENNReal.toReal_mono (measure_ne_lem_4 hm c μ) (measure_mono hsub)
    _ = depth m c μ := rfl

end aux_sym_9833.AuxNs38
