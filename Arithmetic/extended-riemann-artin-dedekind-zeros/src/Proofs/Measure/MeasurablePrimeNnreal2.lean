module
public import Proofs.Measure.MeasurableMeasureZmodMem

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689.AuxNs3473

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs4689

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem of_nnreal_lem_244 {aux_sym_7644 : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : aux_sym_9833.AuxNs5949 aux_sym_7644 b) (h_step_13365 : aux_sym_7644 ≤ n) (t : ℝ≥0) :
    aux_sym_9833.AuxNs5949 n (t • b) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := hb
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) zero_le'
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ha m μ) zero_le'
  · simp only [Pi.smul_apply]
    rw [hz m (h_step_13365.trans hm'), _root_.smul_zero]

theorem le_of_nnreal_lem_89 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ aux_sym_8122 a b j μ := le_max_left _ _

theorem le_of_nnreal_lem_23 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : aux_sym_8122 a b j μ ≤ 3 * a * b j μ := by
  unfold aux_sym_8122
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

theorem aux_le_lem_237 {a : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hxy : x ≤ y) (μ : ℝ) :
    |max 0 (6 * min (a * x) μ - 3 * a * x - 2 * μ) - max 0 (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
  have hax : a * x ≤ a * y := mul_le_mul_of_nonneg_left hxy ha
  have aux_sym_8385 : |(6 * min (a * x) μ - 3 * a * x - 2 * μ) - (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
    rw [abs_le]
    rcases min_cases (a * x) μ with ⟨h1, h_step_48525⟩ | ⟨h1, h_step_48525⟩ <;>
      rcases min_cases (a * y) μ with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1, h2] <;> constructor <;> linarith
  calc _ = |max (6 * min (a * x) μ - 3 * a * x - 2 * μ) 0 - max (6 * min (a * y) μ - 3 * a * y - 2 * μ) 0| := by
        rw [max_comm 0, max_comm 0]
    _ ≤ _ := abs_max_sub_max_le_abs _ _ _
    _ ≤ _ := aux_sym_8385

theorem le_of_nnreal_lem_88 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) {j j' : ℕ} {μ : ℝ} (hb : b j' μ ≤ b j μ) {ρ : ℝ}
    (hρ : |ρ| ≤ r / 2) :
    3 * a * r * (b j' μ : ℝ) / 2 + aux_sym_8122 a b j' μ * ρ ≤ 3 * a * r * (b j μ : ℝ) / 2 + aux_sym_8122 a b j μ * ρ := by
  have hb' : (b j' μ : ℝ) ≤ b j μ := by exact_mod_cast hb
  have h := aux_le_lem_237 ha hb' μ
  have hpos : 0 ≤ 3 * a * ((b j μ : ℝ) - b j' μ) := mul_nonneg (by positivity) (by linarith)
  have hm : (aux_sym_8122 a b j' μ - aux_sym_8122 a b j μ) * ρ ≤ 3 * a * ((b j μ : ℝ) - b j' μ) * (r / 2) := by
    calc _ ≤ |(aux_sym_8122 a b j' μ - aux_sym_8122 a b j μ) * ρ| := le_abs_self _
      _ = |aux_sym_8122 a b j' μ - aux_sym_8122 a b j μ| * |ρ| := abs_mul _ _
      _ ≤ _ := mul_le_mul h hρ (abs_nonneg _) hpos
  nlinarith

theorem aux_le_lem_7380 (i : Fin (r + 1)) : |AuxNs829.aux_sym_7793 r i| ≤ r / 2 := by
  unfold AuxNs829.aux_sym_7793
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

theorem aux_eq_lem_12674 (i : Fin r) : AuxNs829.aux_sym_7793 r i.succ = AuxNs829.aux_sym_7793 r i.castSucc - 1 := by
  unfold AuxNs829.aux_sym_7793
  simp only [Fin.val_succ, Fin.coe_castSucc]
  push_cast
  ring

theorem aux_lem_18757 (L : NnrealStruct2 p n) : auxDef_3059 n (nnrealIndicatorDef_4 r L.a L.b L.c) := by
  obtain ⟨aux_sym_4348, ⟨aux_sym_9057, h_step_16121⟩, hba, hbz⟩ := L.fld_371
  obtain ⟨aux_sym_7610, ⟨aux_sym_7990, hBc⟩, hca, hcz⟩ := L.fld_1563
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (aux_sym_7990 + r / 2) + 6 * L.a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · have hb := aux_sym_4348 m
    have hc := aux_sym_7610 m
    refine Measurable.indicator ?_ (measurableSet_Ici : MeasurableSet (Set.Ici (0.76 * (L.a : ℝ))))
    unfold aux_sym_8122
    fun_prop
  · simp only [nnrealIndicatorDef_4, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c m μ : ℝ) ≤ aux_sym_7990 := by exact_mod_cast hBc m μ
      have hb1 : (L.b m μ : ℝ) ≤ 1 := by exact_mod_cast L.fld_1478 m μ
      have aux_sym_989 : (0 : ℝ) ≤ L.b m μ := NNReal.coe_nonneg _
      have hg0 := le_of_nnreal_lem_89 (L.a : ℝ) L.b m μ
      have hg := le_of_nnreal_lem_23 ha L.b m μ
      have hρ := (abs_le.mp (aux_le_lem_7380 (r := r) i)).2
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have h1 : aux_sym_8122 L.a L.b m μ * AuxNs829.aux_sym_7793 r i ≤ aux_sym_8122 L.a L.b m μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
      have h2 : aux_sym_8122 L.a L.b m μ * (r / 2) ≤ 3 * L.a * (r / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * aux_sym_7990 := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b m μ ≤ L.a * r * 1 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      linarith
    · exact zero_le'
  · simp only [nnrealIndicatorDef_4, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hcf : (L.b m μ : ℝ) + L.c (m + 1) μ ≤ L.c m μ := by exact_mod_cast L.fld_2702 m μ
      have aux_sym_989 : (0 : ℝ) ≤ L.b m μ := NNReal.coe_nonneg _
      have h := le_of_nnreal_lem_88 (r := r) ha L.b (hba m μ) (aux_le_lem_7380 i)
      nlinarith
    · exact le_refl _
  · funext μ
    have aux_sym_989 : L.b m μ = 0 := by simp [hbz m (L.fld_2396.trans hm)]
    have hc0 : L.c m μ = 0 := by simp [hcz m (L.fld_2396.trans hm)]
    have hg : aux_sym_8122 L.a L.b m μ = 0 := by
      unfold aux_sym_8122
      rw [aux_sym_989]
      simp only [NNReal.coe_zero, mul_zero, sub_zero]
      apply max_eq_left
      have := min_le_left (0 : ℝ) μ
      have := min_le_right (0 : ℝ) μ
      linarith
    simp only [nnrealIndicatorDef_4, Set.indicator, Pi.zero_apply]
    rw [hg, aux_sym_989, hc0]
    simp

theorem aux_lem_22884 (L : NnrealStruct2 p n) : auxDef_13596 p (nnrealIndicatorDef_4 r L.a L.b L.c) := by
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [nnrealIndicatorDef_4, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      rw [aux_eq_lem_12674]
      have := le_of_nnreal_lem_89 (L.a : ℝ) L.b j μ
      nlinarith
    · exact le_refl _
  · simp only [nnrealIndicatorDef_4, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      rw [aux_eq_lem_12674]
      have hcf : (L.b j μ : ℝ) + L.c (j + 1) μ ≤ L.c j μ := by exact_mod_cast L.fld_2702 j μ
      have hb := L.fld_371.2.2.1 j μ
      have h := le_of_nnreal_lem_88 (r := r) ha L.b hb (aux_le_lem_7380 i.castSucc)
      have hg := le_of_nnreal_lem_23 ha L.b j μ
      have h3 : 3 * (L.a : ℝ) * ((L.b j μ : ℝ) + L.c (j + 1) μ) ≤ 3 * L.a * L.c j μ :=
        mul_le_mul_of_nonneg_left hcf (by positivity)
      nlinarith
    · exact le_refl _

end aux_sym_10207.AuxNs4689.AuxNs3473
