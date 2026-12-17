module
public import Proofs.Measure.MeasureExpLog14
public import Proofs.Measure.MeasurableMeasureZmodMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs2783

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200 aux_sym_10207.AuxNs4689

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem exp_log_le_lem_130 (hh : 0 < h) (hη : 0 < η) {μ : ℝ} (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  have h_step_27654 : 0 < μ / h := div_pos hμ hh
  set x := Real.log (μ / h) / η with hx
  constructor
  · have h1 : (((⌈x⌉ - 1 : ℤ) : ℝ)) < x := by
      push_cast; linarith [Int.ceil_lt_add_one x]
    have h2 : (((⌈x⌉ - 1 : ℤ) : ℝ)) * η < Real.log (μ / h) := by
      rw [hx] at h1; exact (lt_div_iff₀ hη).mp h1
    have h3 : Real.exp ((((⌈x⌉ - 1 : ℤ) : ℝ)) * η) < μ / h :=
      calc Real.exp ((((⌈x⌉ - 1 : ℤ) : ℝ)) * η) < Real.exp (Real.log (μ / h)) :=
          Real.exp_lt_exp.mpr h2
        _ = μ / h := Real.exp_log h_step_27654
    rw [lt_div_iff₀ hh, mul_comm] at h3
    exact h3
  · have h1 : x ≤ (((⌈x⌉ - 1 : ℤ) : ℝ)) + 1 := by push_cast; linarith [Int.le_ceil x]
    have h2 : Real.log (μ / h) ≤ ((((⌈x⌉ - 1 : ℤ) : ℝ)) + 1) * η := by
      rw [hx] at h1; exact (div_le_iff₀ hη).mp h1
    have h3 : μ / h ≤ Real.exp (((((⌈x⌉ - 1 : ℤ) : ℝ)) + 1) * η) :=
      calc μ / h = Real.exp (Real.log (μ / h)) := (Real.exp_log h_step_27654).symm
        _ ≤ _ := Real.exp_le_exp.mpr h2
    rw [div_le_iff₀ hh, mul_comm] at h3
    exact h3

theorem of_exp_lem_4 (hN : aux_sym_25 h η β r k₀) {k : ℤ} {μ : ℝ}
    (hk : h * Real.exp (k * η) < μ)
    (hμ : μ ∉ auxDef_1974 (aux_sym_9400 h)) : ¬ expDef_20 h η β k := by
  rintro ⟨h1, -⟩
  simp only [auxDef_1974, Set.mem_ofPred_eq, not_le] at hμ
  have hh := hN.h_pos
  have hβ := hN.fld_1526
  unfold aux_sym_9400 at h1 hμ
  norm_num at hμ
  nlinarith

theorem aux_le_lem_9154 (hN : aux_sym_25 h η β r k₀) {l : ℕ} (hl : l ≤ aux_sym_637 β r) {μ b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) :
    auxDef_8924 h β r b₁ (r * b₁) l μ ≤ auxDef_8924 h β r b₂ (r * b₂) l μ := by
  have ha : 0 < aux_sym_9400 h := by unfold aux_sym_9400; linarith [hN.h_pos]
  have hρ : (0 : ℝ) < aux_sym_3513 β r := by
    have := hN.fld_2639; unfold aux_sym_3513; positivity
  unfold auxDef_8924
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hab : aux_sym_9400 h * b₁ ≤ aux_sym_9400 h * b₂ := mul_le_mul_of_nonneg_left hb ha.le
  have hm1 : min (aux_sym_9400 h * b₁) μ ≤ min (aux_sym_9400 h * b₂) μ := min_le_min_right _ hab
  have aux_sym_3668 : min (aux_sym_9400 h * b₂) μ ≤ min (aux_sym_9400 h * b₁) μ + (aux_sym_9400 h * b₂ - aux_sym_9400 h * b₁) := by
    rcases le_total (aux_sym_9400 h * b₁) μ with h' | h'
    · rw [min_eq_left h']; linarith [min_le_left (aux_sym_9400 h * b₂) μ]
    · rw [min_eq_right h']; linarith [min_le_right (aux_sym_9400 h * b₂) μ]
  have hg : |max 0 (6 * min (aux_sym_9400 h * b₂) μ - 3 * aux_sym_9400 h * b₂ - 2 * μ) -
      max 0 (6 * min (aux_sym_9400 h * b₁) μ - 3 * aux_sym_9400 h * b₁ - 2 * μ)| ≤
        3 * (aux_sym_9400 h * b₂ - aux_sym_9400 h * b₁) := by
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
    rw [abs_le]; constructor <;> linarith
  have hl' : (l : ℝ) ≤ aux_sym_637 β r := by exact_mod_cast hl
  have hs : |(aux_sym_637 β r : ℝ) / 2 - l| ≤ aux_sym_637 β r / 2 := by
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hp : -(3 * (aux_sym_9400 h * b₂ - aux_sym_9400 h * b₁) * ((aux_sym_637 β r : ℝ) / 2)) ≤
      (max 0 (6 * min (aux_sym_9400 h * b₂) μ - 3 * aux_sym_9400 h * b₂ - 2 * μ) -
        max 0 (6 * min (aux_sym_9400 h * b₁) μ - 3 * aux_sym_9400 h * b₁ - 2 * μ)) *
        ((aux_sym_637 β r : ℝ) / 2 - l) := by
    refine le_trans ?_ (neg_abs_le _)
    rw [abs_mul, neg_le_neg_iff]
    exact mul_le_mul hg hs (abs_nonneg _) (by linarith)
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hδ : 0 ≤ 3 * aux_sym_9400 h * r * (b₂ - b₁) :=
    mul_nonneg (mul_nonneg (by linarith) hr) (by linarith)
  nlinarith

theorem aux_le_lem_8740 (hN : aux_sym_25 h η β r k₀) {l : ℕ} (hl : l ≤ aux_sym_637 β r) {μ b : ℝ} (hμ : 0 ≤ μ)
    (aux_sym_989 : 0 ≤ b) (hb1 : b ≤ 1) : auxDef_8924 h β r b (r * b) l μ ≤ 1 := by
  have ha : 0 < aux_sym_9400 h := by unfold aux_sym_9400; linarith [hN.h_pos]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have hρ : ((aux_sym_3513 β r : ℕ) : ℝ) = aux_sym_637 β r + 2 * r := by unfold aux_sym_3513; push_cast; ring
  have hw : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have h_step_22640 : (0 : ℝ) < aux_sym_3513 β r := by rw [hρ]; positivity
  unfold auxDef_8924
  rw [div_le_one (by positivity)]
  have hg0 : 0 ≤ max 0 (6 * min (aux_sym_9400 h * b) μ - 3 * aux_sym_9400 h * b - 2 * μ) := le_max_left _ _
  have hg : max 0 (6 * min (aux_sym_9400 h * b) μ - 3 * aux_sym_9400 h * b - 2 * μ) ≤ 3 * aux_sym_9400 h * b := by
    apply max_le (by positivity)
    linarith [min_le_left (aux_sym_9400 h * b) μ]
  have hl' : (l : ℝ) ≤ aux_sym_637 β r := by exact_mod_cast hl
  have hs : (aux_sym_637 β r : ℝ) / 2 - l ≤ aux_sym_637 β r / 2 := by
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hp : max 0 (6 * min (aux_sym_9400 h * b) μ - 3 * aux_sym_9400 h * b - 2 * μ) * ((aux_sym_637 β r : ℝ) / 2 - l) ≤
      3 * aux_sym_9400 h * b * ((aux_sym_637 β r : ℝ) / 2) := by
    calc _ ≤ max 0 (6 * min (aux_sym_9400 h * b) μ - 3 * aux_sym_9400 h * b - 2 * μ) * ((aux_sym_637 β r : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hs hg0
      _ ≤ _ := mul_le_mul_of_nonneg_right hg (by positivity)
  rw [hρ]
  have h1 : aux_sym_9400 h * b * ((r : ℝ) + aux_sym_637 β r) ≤ aux_sym_9400 h * ((r : ℝ) + aux_sym_637 β r) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  nlinarith

theorem aux_le_lem_8143 (i j : ℕ) (k : ℤ) : AuxNs259.auxDef_13334 r η k₀ i j k ≤ 1 := by
  unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  all_goals simp

theorem aux_le_lem_6303 (i j : ℕ) (k : ℤ) :
    AuxNs259.auxDef_13334 r η k₀ i (j + 1) k ≤ AuxNs259.auxDef_13334 r η k₀ i j k := by
  unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
  split_ifs
  · apply Real.toNNReal_le_toNNReal
    have : ((i : ℝ) + j) / r ≤ ((i : ℝ) + (j + 1 : ℕ)) / r :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg _)
    linarith
  all_goals first | exact le_rfl | exact zero_le | (exfalso; omega)

theorem aux_eq_zero_lem_829 {i j : ℕ} (hr : 1 ≤ r) (hj : r ≤ j) (k : ℤ) :
    AuxNs259.auxDef_13334 r η k₀ i j k = 0 := by
  unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
  split_ifs
  · rw [Real.toNNReal_eq_zero]
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have : (1 : ℝ) ≤ ((i : ℝ) + j) / r := by
      rw [le_div_iff₀ hr0]
      have : (r : ℝ) ≤ j := by exact_mod_cast hj
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    linarith
  all_goals first | rfl | (exfalso; omega)

theorem aux_le_lem_3745 (hN : aux_sym_25 h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ aux_sym_637 β r) (j : ℕ)
    (k : ℤ) : aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) l (j + 1) k ≤
      aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) l j k := by
  unfold aux_sym_8204
  split_ifs
  · unfold auxDef_14038
    apply Real.toNNReal_le_toNNReal
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    exact aux_le_lem_9154 hN hl (NNReal.coe_le_coe.mpr (aux_le_lem_6303 i j k))
  all_goals first | exact le_rfl | exact zero_le | (exfalso; omega)

theorem aux_le_lem_10323 (hN : aux_sym_25 h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ aux_sym_637 β r) (j : ℕ)
    (k : ℤ) :
    aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) l j k ≤
      1 + Real.toNNReal ((2 - 4 / 5 * β) * aux_sym_637 β r / (3 * aux_sym_3513 β r)) := by
  unfold aux_sym_8204
  split_ifs
  · unfold auxDef_14038
    refine le_trans ?_ le_self_add
    rw [Real.toNNReal_le_one]
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    exact aux_le_lem_8740 hN hl (by unfold aux_sym_8062; exact (mul_pos hN.h_pos (Real.exp_pos _)).le)
      (NNReal.coe_nonneg _) (by exact_mod_cast aux_le_lem_8143 i j k)
  · exact le_add_self
  all_goals exact zero_le

theorem aux_eq_zero_lem_1695 (hN : aux_sym_25 h η β r k₀) (i l : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) l j k = 0 := by
  unfold aux_sym_8204
  split_ifs
  · unfold auxDef_14038
    simp only [aux_eq_zero_lem_829 hN.fld_2639 hj, mul_zero, NNReal.coe_zero, Real.toNNReal_eq_zero]
    have hμ : 0 < aux_sym_8062 h η k := mul_pos hN.h_pos (Real.exp_pos _)
    unfold auxDef_8924
    simp only [mul_zero, min_eq_left hμ.le]
    rw [max_eq_left (by linarith : 0 - 0 - 2 * aux_sym_8062 h η k ≤ 0)]
    simp
  all_goals first | rfl | (exfalso; omega)

theorem measurable_lem_44 (P : aux_sym_2427) (j : ℕ) : Measurable (P.aux_sym_3831 h η j) := by
  unfold aux_sym_2427.aux_sym_3831
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η).ceil

theorem aux_le_lem_1352 {P : aux_sym_2427} {B : ℝ≥0} (hP : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.aux_sym_3831 h η j μ ≤ B := by
  unfold aux_sym_2427.aux_sym_3831
  split_ifs
  · exact hP _ _
  · exact zero_le

theorem aux_le_lem_9401 {P : aux_sym_2427} (hP : ∀ j k, P (j + 1) k ≤ P j k) (j : ℕ) (μ : ℝ) :
    P.aux_sym_3831 h η (j + 1) μ ≤ P.aux_sym_3831 h η j μ := by
  unfold aux_sym_2427.aux_sym_3831
  split_ifs
  · exact hP _ _
  · exact le_rfl

theorem aux_eq_zero_lem_402 {P : aux_sym_2427} {j : ℕ} (hP : ∀ k, P j k = 0) : P.aux_sym_3831 h η j = 0 := by
  funext μ
  unfold aux_sym_2427.aux_sym_3831
  split_ifs
  · exact hP _
  · rfl

theorem indicator_lt_lem (hN : aux_sym_25 h η β r k₀) {n : ℕ} (hrn : r ≤ n) (i : ℕ) :
    AuxNs829.auxDef_3059 (r := aux_sym_637 β r) n fun l j μ => (Real.toNNReal (3 * aux_sym_9400 h * aux_sym_3513 β r) * (aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) l).aux_sym_3831 h η j μ +
        (if j < r then (expDef_70 h η k₀).indicator (fun _ => Real.toNNReal (30 * aux_sym_9400 h * aux_sym_3513 β r * η)) μ else 0)) := by
  intro l
  have hl : (l : ℕ) ≤ aux_sym_637 β r := Nat.lt_succ_iff.mp l.is_lt
  have h_step_3053 : MeasurableSet (expDef_70 h η k₀) :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  refine ⟨fun j => ?_, ⟨Real.toNNReal (3 * aux_sym_9400 h * aux_sym_3513 β r) *
      (1 + Real.toNNReal ((2 - 4 / 5 * β) * aux_sym_637 β r / (3 * aux_sym_3513 β r))) +
      Real.toNNReal (30 * aux_sym_9400 h * aux_sym_3513 β r * η), fun j μ => ?_⟩, fun j μ => ?_, fun m hm => ?_⟩
  · refine (measurable_const.mul (measurable_lem_44 _ j)).add ?_
    by_cases hj : j < r
    · simp only [hj, ↓reduceIte]
      exact measurable_const.indicator h_step_3053
    · simp only [hj, ↓reduceIte]
      exact measurable_const
  · refine add_le_add (mul_le_mul_of_nonneg_left
      (aux_le_lem_1352 (fun j k => aux_le_lem_10323 hN i hl j k) j μ) zero_le) ?_
    split_ifs
    · exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le)
    · exact zero_le
  · refine add_le_add (mul_le_mul_of_nonneg_left
      (aux_le_lem_9401 (fun j k => aux_le_lem_3745 hN i hl j k) j μ) zero_le) ?_
    split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  · funext μ
    have hm' : r ≤ m := hrn.trans hm
    simp [aux_eq_zero_lem_402 (fun k => aux_eq_zero_lem_1695 hN i l hm' k), Nat.not_lt.mpr hm']

theorem indicator_lt_lem_3 (hN : aux_sym_25 h η β r k₀) (i : ℕ) (l : Fin (aux_sym_637 β r + 1)) (j : ℕ) {μ : ℝ}
    (hμ : μ ∉ auxDef_1974 (aux_sym_9400 h)) : (Real.toNNReal (3 * aux_sym_9400 h * aux_sym_3513 β r) * (aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) l).aux_sym_3831 h η j μ +
        (if j < r then (expDef_70 h η k₀).indicator (fun _ => Real.toNNReal (30 * aux_sym_9400 h * aux_sym_3513 β r * η)) μ else 0)) = (Real.toNNReal (3 * aux_sym_9400 h * aux_sym_3513 β r) * (aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) (0 : Fin (aux_sym_637 β r + 1))).aux_sym_3831 h η j μ +
        (if j < r then (expDef_70 h η k₀).indicator (fun _ => Real.toNNReal (30 * aux_sym_9400 h * aux_sym_3513 β r * η)) μ else 0)) := by
  have hst : (aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) l).aux_sym_3831 h η j μ =
      (aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) ((0 : Fin (aux_sym_637 β r + 1)) : ℕ)).aux_sym_3831 h η j μ := by
    unfold aux_sym_2427.aux_sym_3831
    split_ifs with h0
    · have hni := of_exp_lem_4 hN (exp_log_le_lem_130 hN.h_pos hN.fld_2681 h0).1 hμ
      unfold aux_sym_8204
      simp only [hni, ↓reduceIte]
    · rfl
  rw [hst]

theorem nnreal_indicator_le_lem (hN : aux_sym_25 h η β r k₀) (i j : ℕ) {μ : ℝ} (hμ : μ ∉ auxDef_1974 (aux_sym_9400 h)) (hj : j < r)
    (hc : (aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i)).aux_sym_3831 h η 0 μ ≠ 0) :
    3 * aux_sym_9400 h * ((2 * r : ℝ) + aux_sym_637 β r / 2) + μ * aux_sym_637 β r / 2 ≤
      (((Real.toNNReal (3 * aux_sym_9400 h * aux_sym_3513 β r) * (aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) (0 : Fin (aux_sym_637 β r + 1))).aux_sym_3831 h η j μ +
        (if j < r then (expDef_70 h η k₀).indicator (fun _ => Real.toNNReal (30 * aux_sym_9400 h * aux_sym_3513 β r * η)) μ else 0)) : ℝ≥0) : ℝ) := by
  have hh := hN.h_pos
  have hβ := hN.fld_1526
  have h_step_45916 := hN.fld_2271
  have hμ0 : 0 < μ := by
    by_contra h0
    apply hc
    unfold aux_sym_2427.aux_sym_3831
    simp only [h0, ↓reduceIte]
  obtain ⟨hlo, hhi⟩ := exp_log_le_lem_130 hh hN.fld_2681 hμ0
  have hni := of_exp_lem_4 hN hlo hμ
  have hw : auxDef_7234 η k₀ (⌈Real.log (μ / h) / η⌉ - 1) := by
    by_contra hw
    apply hc
    unfold aux_sym_2427.aux_sym_3831
    simp only [hμ0, ↓reduceIte]
    unfold aux_sym_6792
    simp only [hni, hw, ↓reduceIte]
  have hmem : μ ∈ expDef_70 h η k₀ := by
    obtain ⟨aux_sym_6640, aux_sym_969⟩ := hw
    refine ⟨lt_of_le_of_lt ?_ hlo, hhi.trans ?_⟩
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_6640) hN.fld_2681.le)) hh.le
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right ?_ hN.fld_2681.le)) hh.le
      have := Int.add_one_le_iff.mpr aux_sym_969
      exact_mod_cast this
  have hst :
      (aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) ((0 : Fin (aux_sym_637 β r + 1)) : ℕ)).aux_sym_3831 h η j μ =
      Real.toNNReal ((2 - 4 / 5 * β) * aux_sym_637 β r / (3 * aux_sym_3513 β r)) := by
    unfold aux_sym_2427.aux_sym_3831
    simp only [hμ0, ↓reduceIte]
    unfold aux_sym_8204
    simp only [hni, hw, hj, ↓reduceIte]
  rw [hst, Set.indicator_of_mem hmem]
  simp only [hj, ↓reduceIte]
  have ha : 0 < aux_sym_9400 h := by unfold aux_sym_9400; linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have hw0 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have h_step_22640 : (0 : ℝ) < aux_sym_3513 β r := by unfold aux_sym_3513; push_cast; positivity
  rw [NNReal.coe_add, NNReal.coe_mul,
    Real.coe_toNNReal _ (mul_pos (mul_pos (by norm_num) ha) h_step_22640).le,
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg (by linarith) hw0) (by positivity)),
    Real.coe_toNNReal _ (mul_pos (mul_pos (mul_pos (by norm_num) ha) h_step_22640) hN.fld_2681).le]
  have e1 : 3 * aux_sym_9400 h * (aux_sym_3513 β r : ℝ) * ((2 - 4 / 5 * β) * aux_sym_637 β r / (3 * aux_sym_3513 β r)) =
      aux_sym_9400 h * (2 - 4 / 5 * β) * aux_sym_637 β r := by
    field_simp
  rw [e1]
  have hr' : (1200 : ℝ) * r ≤ aux_sym_637 β r := by
    have h1 : 60 * (r : ℝ) / β ≤ aux_sym_637 β r := Nat.le_ceil _
    have h2 : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ h_step_45916]
      nlinarith
    linarith
  have hμ' : μ < 19 / 25 * aux_sym_9400 h := by
    simp only [auxDef_1974, Set.mem_ofPred_eq, not_le] at hμ
    norm_num at hμ
    linarith
  have H1 : μ * aux_sym_637 β r ≤ 19 / 25 * aux_sym_9400 h * aux_sym_637 β r := mul_le_mul_of_nonneg_right hμ'.le hw0
  have H2 : aux_sym_9400 h * aux_sym_637 β r * β ≤ aux_sym_9400 h * aux_sym_637 β r * (1 / 20) :=
    mul_le_mul_of_nonneg_left hβ (mul_nonneg ha.le hw0)
  have aux_sym_5587 : aux_sym_9400 h * (1200 * r) ≤ aux_sym_9400 h * aux_sym_637 β r := mul_le_mul_of_nonneg_left hr' ha.le
  have aux_sym_9345 : 0 ≤ 30 * aux_sym_9400 h * aux_sym_3513 β r * η :=
    (mul_pos (mul_pos (mul_pos (by norm_num) ha) h_step_22640) hN.fld_2681).le
  have aux_sym_7683 : 0 ≤ aux_sym_9400 h * r := mul_nonneg ha.le (by linarith)
  nlinarith

end aux_sym_10207.AuxNs200.AuxNs2783
