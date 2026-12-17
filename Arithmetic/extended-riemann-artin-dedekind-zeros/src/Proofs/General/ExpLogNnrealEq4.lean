module
public import Proofs.Finset.NnrealFinsetCard17

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531

open aux_sym_9833 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs200

theorem aux_eq_lem_3129 (h η : ℝ) (k : ℤ) : aux_sym_8062 h η k = h * aux_sym_8062 1 η k := by
  simp [aux_sym_8062]

theorem aux_eq_lem_9950 {h : ℝ} (hh : 0 < h) (β : ℝ) (r : ℕ) (b c : ℝ) (l : ℕ) (t : ℝ) :
    auxDef_8924 h β r b c l (h * t) = auxDef_8924 1 β r b c l t := by
  unfold auxDef_8924 aux_sym_9400
  have h1 : min (7 / 5 * h * b) (h * t) = h * min (7 / 5 * 1 * b) t := by
    rw [mul_min_of_nonneg _ _ hh.le]; ring_nf
  have h2 : max 0 (6 * (h * min (7 / 5 * 1 * b) t) - 3 * (7 / 5 * h) * b - 2 * (h * t)) =
      h * max 0 (6 * min (7 / 5 * 1 * b) t - 3 * (7 / 5 * 1) * b - 2 * t) := by
    rw [mul_max_of_nonneg _ _ hh.le]; ring_nf
  rw [h1, h2]
  rcases eq_or_ne ((aux_sym_3513 β r : ℕ) : ℝ) 0 with hρ | hρ
  · simp [hρ]
  · rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero three_ne_zero (mul_ne_zero (by norm_num) hh.ne')) hρ)
      (mul_ne_zero (by norm_num) hρ)]
    ring

theorem aux_iff_lem_406 {h : ℝ} (hh : 0 < h) (η β : ℝ) (k : ℤ) : expDef_20 h η β k ↔ expDef_20 1 η β k := by
  unfold expDef_20 aux_sym_9400 aux_sym_8062
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

theorem aux_eq_lem_4959 {h : ℝ} (hh : 0 < h) (η β : ℝ) (r l : ℕ) : aux_sym_8100 h η β r l = aux_sym_8100 1 η β r l := by
  funext ν k
  unfold aux_sym_8100
  rw [aux_eq_lem_3129 h η k, aux_eq_lem_9950 hh]
  by_cases hk : expDef_20 1 η β k
  · simp only [(aux_iff_lem_406 hh η β k).2 hk, hk, ↓reduceIte]
  · have hk' : ¬expDef_20 h η β k := fun h' => hk ((aux_iff_lem_406 hh η β k).1 h')
    simp only [hk', hk, ↓reduceIte]

theorem aux_le_lem_9154 {h : ℝ} (hh : 0 < h) (β : ℝ) (r : ℕ) {l : ℕ} (hl : l ≤ aux_sym_637 β r) {b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) (μ : ℝ) :
    auxDef_8924 h β r b₁ (r * b₁) l μ ≤ auxDef_8924 h β r b₂ (r * b₂) l μ := by
  unfold auxDef_8924
  have ha : 0 < aux_sym_9400 h := by unfold aux_sym_9400; positivity
  set a := aux_sym_9400 h
  have hl' : (l : ℝ) ≤ aux_sym_637 β r := by exact_mod_cast hl
  have h_step_17229 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hd : |(aux_sym_637 β r : ℝ) / 2 - l| ≤ (aux_sym_637 β r : ℝ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hab : a * b₁ ≤ a * b₂ := mul_le_mul_of_nonneg_left hb ha.le
  have m1 : min (a * b₁) μ ≤ min (a * b₂) μ := min_le_min_right _ hab
  have aux_sym_1112 : min (a * b₂) μ ≤ min (a * b₁) μ + (a * b₂ - a * b₁) := by
    rcases min_cases (a * b₁) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
      linarith [min_le_left (a * b₂) μ, min_le_right (a * b₂) μ]
  have hg : |(6 * min (a * b₂) μ - 3 * a * b₂ - 2 * μ) - (6 * min (a * b₁) μ - 3 * a * b₁ - 2 * μ)| ≤
      3 * (a * b₂ - a * b₁) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hG : |max 0 (6 * min (a * b₂) μ - 3 * a * b₂ - 2 * μ) - max 0 (6 * min (a * b₁) μ - 3 * a * b₁ - 2 * μ)| ≤
      3 * (a * b₂ - a * b₁) := by
    rw [max_comm 0, max_comm 0]; exact (abs_max_sub_max_le_abs _ _ _).trans hg
  have hP := neg_abs_le ((max 0 (6 * min (a * b₂) μ - 3 * a * b₂ - 2 * μ) -
      max 0 (6 * min (a * b₁) μ - 3 * a * b₁ - 2 * μ)) * ((aux_sym_637 β r : ℝ) / 2 - l))
  rw [abs_mul] at hP
  have h3 := mul_le_mul hG hd (abs_nonneg _) (by linarith)
  have h0 : 0 ≤ a * r * (b₂ - b₁) := mul_nonneg (mul_nonneg ha.le (Nat.cast_nonneg r)) (by linarith)
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem aux_le_lem_10565 {β : ℝ} (hβ : β ≤ 4) (r : ℕ) : 0 ≤ auxDef_7852 β r := by
  unfold auxDef_7852
  exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)


theorem aux_le_lem_8740 {h : ℝ} (hh : 0 < h) (β : ℝ) (r : ℕ) {l : ℕ} (hl : l ≤ aux_sym_637 β r) {b : ℝ}
    (hb1 : b ≤ 1) (μ : ℝ) : auxDef_8924 h β r b (r * b) l μ ≤ 1 := by
  unfold auxDef_8924
  have ha : 0 < aux_sym_9400 h := by unfold aux_sym_9400; positivity
  set a := aux_sym_9400 h
  have hl' : (l : ℝ) ≤ aux_sym_637 β r := by exact_mod_cast hl
  have h_step_17229 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h_step_12408 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hg : 6 * min (a * b) μ - 3 * a * b - 2 * μ ≤ a * b := by
    rcases min_cases (a * b) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  have hab : a * b ≤ a := mul_le_of_le_one_right ha.le hb1
  have hG : max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) ≤ a :=
    max_le ha.le (hg.trans hab)
  have h_step_41509 : 0 ≤ max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) := le_max_left _ _
  have hd : max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * ((aux_sym_637 β r : ℝ) / 2 - l) ≤
      a * ((aux_sym_637 β r : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_left (by linarith) h_step_41509).trans (mul_le_mul_of_nonneg_right hG (by positivity))
  have e1 : a * r * b ≤ a * r := mul_le_of_le_one_right (by positivity) hb1
  have e2 : a * (aux_sym_637 β r : ℝ) * b ≤ a * aux_sym_637 β r := mul_le_of_le_one_right (by positivity) hb1
  have hρ : ((aux_sym_3513 β r : ℕ) : ℝ) = aux_sym_637 β r + 2 * r := by simp [aux_sym_3513]
  apply div_le_one_of_le₀ _ (by positivity)
  rw [hρ]
  nlinarith [mul_nonneg ha.le h_step_12408, mul_nonneg ha.le hr0]

theorem aux_le_lem_10090 {h : ℝ} (hh : 0 < h) (η : ℝ) {β : ℝ} (hβ : β ≤ 4) (r : ℕ) {l : ℕ} (hl : l ≤ aux_sym_637 β r)
    (ν : ℕ) (k : ℤ) : aux_sym_8100 h η β r l ν k ≤ 1 := by
  unfold aux_sym_8100
  split_ifs
  · rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_one]
    have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
      max_le (by norm_num) (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have := aux_le_lem_8740 hh β r hl hb1 (aux_sym_8062 h η k)
    linarith [aux_le_lem_10565 hβ r]
  · exact zero_le_one

theorem aux_lem_12385 {h : ℝ} (hh : 0 < h) (η β : ℝ) (r : ℕ) {l : ℕ} (hl : l ≤ aux_sym_637 β r) (k : ℤ) :
    Antitone fun ν => aux_sym_8100 h η β r l ν k := by
  intro ν₁ ν₂ hν
  simp only [aux_sym_8100]
  split_ifs
  · apply Real.toNNReal_le_toNNReal
    apply sub_le_sub_right
    apply aux_le_lem_9154 hh β r hl
    apply max_le_max le_rfl
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by exact_mod_cast hν) (Nat.cast_nonneg _)
  · exact le_rfl

theorem aux_eq_zero_lem_1000 {h : ℝ} (hh : 0 < h) (η : ℝ) {β : ℝ} (hβ : β ≤ 4) (r l : ℕ) {ν : ℕ} (hν : r ≤ ν)
    (k : ℤ) : aux_sym_8100 h η β r l ν k = 0 := by
  unfold aux_sym_8100
  split_ifs
  · rw [Real.toNNReal_eq_zero, sub_nonpos]
    have hθ := aux_le_lem_10565 hβ r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h0 : aux_sym_3513 β 0 = 0 := by simp [aux_sym_3513, aux_sym_637]
      simp [auxDef_8924, h0, hθ]
    · have hb : max 0 (1 - (ν : ℝ) / r) = 0 := by
        apply max_eq_left
        rw [sub_nonpos, le_div_iff₀ (by exact_mod_cast hr), one_mul]
        exact_mod_cast hν
      rw [hb]
      have hμ : 0 < aux_sym_8062 h η k := by unfold aux_sym_8062; exact mul_pos hh (Real.exp_pos _)
      have hz : auxDef_8924 h β r 0 (r * 0) l (aux_sym_8062 h η k) = 0 := by
        unfold auxDef_8924
        rw [mul_zero, mul_zero, mul_zero, min_eq_left hμ.le, max_eq_left (by linarith)]
        simp
      rw [hz]; exact hθ
  · rfl

theorem aux_lem_24925 {h η β : ℝ} {r l ν : ℕ} {k : ℤ} (hP : aux_sym_8100 h η β r l ν k ≠ 0) : expDef_20 h η β k := by
  by_contra hk
  exact hP (by simp only [aux_sym_8100, hk, ↓reduceIte])

theorem exp_le_lem_240 {η β : ℝ} (hβ : β ≤ 1 / 20) {k : ℤ} (hk : expDef_20 1 η β k) :
    1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47 := by
  obtain ⟨h1, h2⟩ := hk
  simp only [aux_sym_9400, aux_sym_8062] at h1 h2
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

theorem le_of_exp_lem_6 {η : ℝ} (hη : 0 < η) {k : ℤ} (h1 : 1 < Real.exp (k * η)) : 0 ≤ k := by
  by_contra hk
  rw [not_le] at hk
  have h2 : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk.le) hη.le
  have h3 := Real.exp_le_one_iff.mpr h2
  linarith

theorem lt_of_exp_lem_2 {η : ℝ} (hη : 0 < η) {k : ℤ} (h2 : Real.exp ((k + 1) * η) < 2) : k < logDef_79 η := by
  unfold logDef_79
  have h3 : ((k : ℝ) + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2
  have h4 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).mpr h3
  exact Int.lt_ceil.mpr (by linarith)

end aux_sym_10207.AuxNs200.AuxNs5531
