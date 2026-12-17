module
public import Proofs.Measure.MeasureExpLog14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

namespace AuxNs4322

theorem aux_le_lem_639 {A b μ : ℝ} (h_step_51502 : 0 ≤ A * b) :
    max 0 (6 * min (A * b) μ - 3 * A * b - 2 * μ) ≤ A * b := by
  apply max_le h_step_51502
  rcases le_total (A * b) μ with hm | hm
  · rw [min_eq_left hm]; linarith
  · rw [min_eq_right hm]; linarith

theorem aux_le_lem_9649 {A b₁ b₂ μ : ℝ} (hA : 0 ≤ A) (hb : b₁ ≤ b₂) :
    |max 0 (6 * min (A * b₂) μ - 3 * A * b₂ - 2 * μ) - max 0 (6 * min (A * b₁) μ - 3 * A * b₁ - 2 * μ)|
      ≤ 3 * A * (b₂ - b₁) := by
  have h_step_51502 : A * b₁ ≤ A * b₂ := mul_le_mul_of_nonneg_left hb hA
  rw [abs_le]
  constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

theorem aux_lt_lem_1059 (hh : 0 < h) : 0 < aux_sym_9400 h := by unfold aux_sym_9400; positivity

theorem aux_lt_lem_514 (hr : 1 ≤ r) : (0 : ℝ) < aux_sym_3513 β r := by
  have : 0 < aux_sym_3513 β r := by unfold aux_sym_3513; omega
  exact_mod_cast this

theorem aux_lt_lem_1314 (hh : 0 < h) (k : ℤ) : 0 < aux_sym_8062 h η k := mul_pos hh (Real.exp_pos _)

theorem aux_le_lem_10565 (hN : aux_sym_25 h η β r k₀) : 0 ≤ auxDef_7852 β r := by
  have := hN.fld_1526
  unfold auxDef_7852
  exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)

theorem aux_le_lem_9154 (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ aux_sym_637 β r) (μ : ℝ) {b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) : auxDef_8924 h β r b₁ (r * b₁) l μ ≤ auxDef_8924 h β r b₂ (r * b₂) l μ := by
  have ha := aux_lt_lem_1059 hh
  have hD : 0 < 3 * aux_sym_9400 h * (aux_sym_3513 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (aux_lt_lem_514 hr)
  have hl' : (l : ℝ) ≤ aux_sym_637 β r := by exact_mod_cast hl
  have h_step_17229 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hT := aux_le_lem_9649 (μ := μ) ha.le hb
  rw [abs_le] at hT
  unfold auxDef_8924
  refine div_le_div_of_nonneg_right ?_ hD.le
  generalize max 0 (6 * min (aux_sym_9400 h * b₁) μ - 3 * aux_sym_9400 h * b₁ - 2 * μ) = T₁ at hT ⊢
  generalize max 0 (6 * min (aux_sym_9400 h * b₂) μ - 3 * aux_sym_9400 h * b₂ - 2 * μ) = T₂ at hT ⊢
  obtain ⟨aux_sym_9572, aux_sym_10464⟩ := hT
  have h1 : 0 ≤ (T₂ - T₁ + 3 * aux_sym_9400 h * (b₂ - b₁)) * (((aux_sym_637 β r : ℝ) / 2 - l) + (aux_sym_637 β r : ℝ) / 2) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (3 * aux_sym_9400 h * (b₂ - b₁) - (T₂ - T₁)) * ((aux_sym_637 β r : ℝ) / 2 - ((aux_sym_637 β r : ℝ) / 2 - l)) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ aux_sym_9400 h * r * (b₂ - b₁) := mul_nonneg (mul_nonneg ha.le hr0) (by linarith)
  linarith

theorem aux_le_lem_8740 (hh : 0 < h) (hr : 1 ≤ r) (l : ℕ) (μ : ℝ) {b : ℝ} (aux_sym_989 : 0 ≤ b) (hb1 : b ≤ 1) :
    auxDef_8924 h β r b (r * b) l μ ≤ 1 := by
  have ha := aux_lt_lem_1059 hh
  have hD : 0 < 3 * aux_sym_9400 h * (aux_sym_3513 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (aux_lt_lem_514 hr)
  have hT := aux_le_lem_639 (μ := μ) (mul_nonneg ha.le aux_sym_989)
  have aux_sym_4786 := le_max_left (0 : ℝ) (6 * min (aux_sym_9400 h * b) μ - 3 * aux_sym_9400 h * b - 2 * μ)
  have h_step_10896 : (aux_sym_3513 β r : ℝ) = aux_sym_637 β r + 2 * r := by unfold aux_sym_3513; push_cast; ring
  have h_step_12408 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_step_17229 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  unfold auxDef_8924
  rw [div_le_one hD, h_step_10896]
  generalize max 0 (6 * min (aux_sym_9400 h * b) μ - 3 * aux_sym_9400 h * b - 2 * μ) = T at hT aux_sym_4786 ⊢
  have e1 : T * ((aux_sym_637 β r : ℝ) / 2 - l) ≤ T * ((aux_sym_637 β r : ℝ) / 2) := mul_le_mul_of_nonneg_left (by linarith) aux_sym_4786
  have e2 : T * ((aux_sym_637 β r : ℝ) / 2) ≤ aux_sym_9400 h * b * ((aux_sym_637 β r : ℝ) / 2) := mul_le_mul_of_nonneg_right hT (by linarith)
  have aux_sym_7858 : 0 ≤ aux_sym_9400 h * r * (1 - b) := mul_nonneg (mul_nonneg ha.le hr0) (by linarith)
  have aux_sym_755 : 0 ≤ aux_sym_9400 h * aux_sym_637 β r * (1 - b) := mul_nonneg (mul_nonneg ha.le h_step_12408) (by linarith)
  have aux_sym_6595 : 0 ≤ aux_sym_9400 h * r := mul_nonneg ha.le hr0
  have aux_sym_8197 : 0 ≤ aux_sym_9400 h * aux_sym_637 β r := mul_nonneg ha.le h_step_12408
  linarith

theorem aux_le_lem_5046 (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ aux_sym_637 β r) (μ : ℝ) {b : ℝ} (aux_sym_989 : 0 ≤ b) :
    0 ≤ auxDef_8924 h β r b (r * b) l μ := by
  have ha := aux_lt_lem_1059 hh
  have hD : 0 < 3 * aux_sym_9400 h * (aux_sym_3513 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (aux_lt_lem_514 hr)
  have hT := aux_le_lem_639 (μ := μ) (mul_nonneg ha.le aux_sym_989)
  have aux_sym_4786 := le_max_left (0 : ℝ) (6 * min (aux_sym_9400 h * b) μ - 3 * aux_sym_9400 h * b - 2 * μ)
  have hl' : (l : ℝ) ≤ aux_sym_637 β r := by exact_mod_cast hl
  have h_step_12408 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  unfold auxDef_8924
  refine div_nonneg ?_ hD.le
  generalize max 0 (6 * min (aux_sym_9400 h * b) μ - 3 * aux_sym_9400 h * b - 2 * μ) = T at hT aux_sym_4786 ⊢
  have e1 : 0 ≤ T * ((aux_sym_637 β r : ℝ) - l) := mul_nonneg aux_sym_4786 (by linarith)
  have e2 : T * ((aux_sym_637 β r : ℝ) / 2) ≤ aux_sym_9400 h * b * ((aux_sym_637 β r : ℝ) / 2) := mul_le_mul_of_nonneg_right hT (by linarith)
  have aux_sym_7858 : 0 ≤ aux_sym_9400 h * r * b := mul_nonneg (mul_nonneg ha.le hr0) aux_sym_989
  have aux_sym_755 : 0 ≤ aux_sym_9400 h * aux_sym_637 β r * b := mul_nonneg (mul_nonneg ha.le h_step_12408) aux_sym_989
  linarith

theorem aux_eq_zero_lem_2160 (l : ℕ) {μ : ℝ} (hμ : 0 < μ) : auxDef_8924 h β r 0 0 l μ = 0 := by
  have hm : max (0 : ℝ) (6 * min (aux_sym_9400 h * 0) μ - 3 * aux_sym_9400 h * 0 - 2 * μ) = 0 := by
    simp only [mul_zero, min_eq_left hμ.le, sub_zero, zero_sub]
    exact max_eq_left (by linarith)
  unfold auxDef_8924
  rw [hm]
  simp

theorem nnreal_lem_18 (ω : aux_sym_2427) (l j : ℕ) (k : ℤ) :
    auxDef_14038 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k =
      Real.toNNReal (auxDef_8924 h β r (ω j k) (r * ω j k) l (aux_sym_8062 h η k)) := by
  simp only [auxDef_14038, NNReal.coe_mul, NNReal.coe_natCast]

theorem aux_eq_lem_3713 (ω : aux_sym_2427) (l j : ℕ) (k : ℤ) :
    aux_sym_9073 h η β r ω l j k = Real.toNNReal (auxDef_8924 h β r (ω j k) (r * ω j k) l (aux_sym_8062 h η k)) :=
  nnreal_lem_18 ω l j k

theorem le_of_nnreal_lem_115 (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ aux_sym_637 β r) (μ : ℝ) {x y : ℝ≥0} (hxy : x ≤ y) :
    Real.toNNReal (auxDef_8924 h β r x (r * x) l μ) ≤ Real.toNNReal (auxDef_8924 h β r y (r * y) l μ) :=
  Real.toNNReal_le_toNNReal (aux_le_lem_9154 hh hr hl μ (by exact_mod_cast hxy))

theorem le_of_nnreal_lem_190 (hh : 0 < h) (hr : 1 ≤ r) (l : ℕ) (μ : ℝ) {x : ℝ≥0} (hx : x ≤ 1) :
    Real.toNNReal (auxDef_8924 h β r x (r * x) l μ) ≤ 1 :=
  calc _ ≤ Real.toNNReal 1 :=
        Real.toNNReal_le_toNNReal (aux_le_lem_8740 hh hr l μ (NNReal.coe_nonneg x) (by exact_mod_cast hx))
    _ = 1 := Real.toNNReal_one

theorem nnreal_eq_zero_lem_21 (hh : 0 < h) (l : ℕ) (k : ℤ) :
    Real.toNNReal (auxDef_8924 h β r ((0 : ℝ≥0) : ℝ) (r * ((0 : ℝ≥0) : ℝ)) l (aux_sym_8062 h η k)) = 0 := by
  rw [NNReal.coe_zero, mul_zero, aux_eq_zero_lem_2160 l (aux_lt_lem_1314 hh k), Real.toNNReal_zero]

end AuxNs4322

end aux_sym_10207.AuxNs200

