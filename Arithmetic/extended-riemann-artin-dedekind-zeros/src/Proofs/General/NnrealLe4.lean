module

public import Proofs.General.ExpLogNnrealLe11

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531

open aux_sym_10207.AuxNs200

theorem aux_le_lem_1301 {h β : ℝ} {r : ℕ} (hh : 0 < h) {b b' : ℝ} (h_step_51704 : b ≤ b') {l : ℕ}
    (hl : l ≤ aux_sym_637 β r) (μ : ℝ) :
    auxDef_8924 h β r b (r * b) l μ ≤ auxDef_8924 h β r b' (r * b') l μ := by
  have ha : 0 < aux_sym_9400 h := by unfold aux_sym_9400; positivity
  have hden : 0 ≤ 3 * aux_sym_9400 h * (aux_sym_3513 β r : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) ha.le) (Nat.cast_nonneg _)
  unfold auxDef_8924
  apply div_le_div_of_nonneg_right _ hden
  have hl' : (l : ℝ) ≤ aux_sym_637 β r := by exact_mod_cast hl
  have h_step_17229 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set a := aux_sym_9400 h
  set r' := (aux_sym_637 β r : ℝ)
  have hd : 0 ≤ a * (b' - b) := mul_nonneg ha.le (by linarith)
  have hm1 : min (a * b) μ ≤ min (a * b') μ := min_le_min_right μ (by nlinarith)
  have aux_sym_3668 : min (a * b') μ ≤ min (a * b) μ + a * (b' - b) := by
    rcases le_total (a * b) μ with h1 | h1
    · rw [min_eq_left h1]
      have := min_le_left (a * b') μ
      linarith
    · rw [min_eq_right h1]
      have := min_le_right (a * b') μ
      linarith
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hT
  set T' := max 0 (6 * min (a * b') μ - 3 * a * b' - 2 * μ) with hT'
  have aux_sym_4786 : 0 ≤ T := le_max_left _ _
  have h_step_21873 : 0 ≤ T' := le_max_left _ _
  have hg : 6 * min (a * b) μ - 3 * a * b - 2 * μ ≤ T := le_max_right _ _
  have hg' : 6 * min (a * b') μ - 3 * a * b' - 2 * μ ≤ T' := le_max_right _ _
  have hD1 : T' ≤ T + 3 * (a * (b' - b)) := by
    apply max_le (by linarith)
    nlinarith
  have aux_sym_8433 : T ≤ T' + 3 * (a * (b' - b)) := by
    apply max_le (by linarith)
    nlinarith
  have key : -(3 * (a * (b' - b))) * r' ≤ 2 * ((T' - T) * (r' / 2 - l)) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) + (T' - T)) (by linarith : 0 ≤ r' - l),
      mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) - (T' - T)) h_step_17229]
  have aux_sym_8385 : 3 * a * ((r : ℝ) * b' + r' * b' / 2) - 3 * a * ((r : ℝ) * b + r' * b / 2) =
      3 * r * (a * (b' - b)) + 3 * (a * (b' - b)) * (r' / 2) := by ring
  nlinarith [mul_nonneg hr0 hd]

theorem aux_le_lem_9637 {h β : ℝ} {r : ℕ} (hh : 0 < h) (hr : 1 ≤ r) {b : ℝ} (hb1 : b ≤ 1)
    {l : ℕ} (hl : l ≤ aux_sym_637 β r) (μ : ℝ) : auxDef_8924 h β r b (r * b) l μ ≤ 1 := by
  have ha : 0 < aux_sym_9400 h := by unfold aux_sym_9400; positivity
  have hρ : (aux_sym_3513 β r : ℝ) = aux_sym_637 β r + 2 * r := by unfold aux_sym_3513; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h_step_23892 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have hden : 0 < 3 * aux_sym_9400 h * (aux_sym_3513 β r : ℝ) := by
    rw [hρ]
    exact mul_pos (mul_pos (by norm_num) ha) (by linarith)
  unfold auxDef_8924
  rw [div_le_one hden, hρ]
  have hl' : (l : ℝ) ≤ aux_sym_637 β r := by exact_mod_cast hl
  have h_step_17229 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set a := aux_sym_9400 h
  set r' := (aux_sym_637 β r : ℝ)
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hT
  have aux_sym_4786 : 0 ≤ T := le_max_left _ _
  have hab : a * b ≤ a := by nlinarith
  have h_step_31216 : T ≤ a := by
    apply max_le ha.le
    have := min_le_left (a * b) μ
    have := min_le_right (a * b) μ
    linarith
  have h1 : T * (r' / 2 - l) ≤ a * (r' / 2) := by nlinarith
  have h2 : 3 * a * ((r : ℝ) * b + r' * b / 2) ≤ 3 * a * (r + r' / 2) := by nlinarith
  nlinarith

theorem aux_eq_zero_lem_2160 {h β : ℝ} {r : ℕ} (l : ℕ) {μ : ℝ} (hμ : 0 < μ) : auxDef_8924 h β r 0 0 l μ = 0 := by
  unfold auxDef_8924
  have hm : max 0 (6 * min (aux_sym_9400 h * 0) μ - 3 * aux_sym_9400 h * 0 - 2 * μ) = 0 := by
    rw [mul_zero, min_eq_left hμ.le]
    exact max_eq_left (by linarith)
  rw [hm]
  simp

theorem nnreal_lem_18 {h η β : ℝ} {r : ℕ} (ω : aux_sym_2427) (l j : ℕ) (k : ℤ) :
    auxDef_14038 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k =
      (auxDef_8924 h β r (ω j k) (r * ω j k) l (aux_sym_8062 h η k)).toNNReal := by
  simp [auxDef_14038]

theorem nnreal_eq_zero_lem_22 {h η β : ℝ} {r : ℕ} (hh : 0 < h) {ω : aux_sym_2427} {l j : ℕ} {k : ℤ} (h0 : ω j k = 0) :
    auxDef_14038 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k = 0 := by
  rw [nnreal_lem_18, h0]
  have hμ : 0 < aux_sym_8062 h η k := by unfold aux_sym_8062; positivity
  simp only [NNReal.coe_zero, mul_zero]
  rw [aux_eq_zero_lem_2160 l hμ]
  simp

theorem nnreal_le_lem_43 {h η β : ℝ} {r : ℕ} (hh : 0 < h) (hr : 1 ≤ r) {ω : aux_sym_2427} {l j : ℕ} {k : ℤ}
    (hl : l ≤ aux_sym_637 β r) (h1 : ω j k ≤ 1) :
    auxDef_14038 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k ≤ 1 := by
  rw [nnreal_lem_18, Real.toNNReal_le_one]
  exact aux_le_lem_9637 hh hr (by exact_mod_cast h1) hl _

theorem nnreal_le_lem_62 {h η β : ℝ} {r : ℕ} (hh : 0 < h) {ω : aux_sym_2427} {l j : ℕ} {k : ℤ}
    (hl : l ≤ aux_sym_637 β r) (hs : ω (j + 1) k ≤ ω j k) :
    auxDef_14038 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l (j + 1) k ≤
      auxDef_14038 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k := by
  rw [nnreal_lem_18, nnreal_lem_18]
  exact Real.toNNReal_le_toNNReal
    (aux_le_lem_1301 hh (by exact_mod_cast hs) hl _)

theorem aux_le_lem_8143 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : AuxNs259.auxDef_13334 r η k₀ i j k ≤ 1 := by
  unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  all_goals simp

theorem aux_le_lem_6303 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) :
    AuxNs259.auxDef_13334 r η k₀ i (j + 1) k ≤ AuxNs259.auxDef_13334 r η k₀ i j k := by
  unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
  split_ifs with h1 h2 h3 h4
  · apply Real.toNNReal_le_toNNReal
    have : ((i : ℝ) + j) / r ≤ ((i : ℝ) + (j + 1 : ℕ)) / r :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg r)
    linarith
  all_goals first | exact le_rfl | exact bot_le | (exfalso; omega)

theorem aux_eq_zero_lem_829 {r : ℕ} (hr : 1 ≤ r) (η : ℝ) (k₀ : ℤ) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    AuxNs259.auxDef_13334 r η k₀ i j k = 0 := by
  unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
  split_ifs with h1 h2 h3
  · apply Real.toNNReal_of_nonpos
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have : (1 : ℝ) ≤ ((i : ℝ) + j) / r := by
      rw [le_div_iff₀ hr0, one_mul]
      have : (r : ℝ) ≤ j := by exact_mod_cast hj
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    linarith
  all_goals first | rfl | (exfalso; omega)

theorem aux_lt_lem_474 {η : ℝ} (hη : 0 < η) : 0 < logDef_79 η := by
  unfold logDef_79
  exact Int.ceil_pos.2 (div_pos (Real.log_pos (by norm_num)) hη)

theorem aux_le_lem_1371 {r : ℕ} {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) {i j : ℕ} {k : ℤ}
    (aux_sym_8036 : AuxNs259.auxDef_13334 r η k₀ i j k ≠ 0) : k₀ ≤ k ∧ k < logDef_79 η := by
  unfold AuxNs259.auxDef_13334 at aux_sym_8036
  split_ifs at aux_sym_8036 with h1 h2 h3
  · exact ⟨hk₀.trans h1.1, h1.2⟩
  · exact ⟨h2.1, h2.2.trans (aux_lt_lem_474 hη)⟩
  · exact absurd rfl aux_sym_8036
  · exact absurd rfl aux_sym_8036

theorem aux_lem_30289 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η)
    (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427}
    (h_step_13808 : ∀ α j k, (h_step_51540 α j k : ℝ) ≤ r * ((h_step_51540 α j k : ℝ) - h_step_51540 α (j + 1) k))
    (hle : ∀ α j k, h_step_51540 α j k ≤ AuxNs259.auxDef_13334 r η k₀ α.2 j k) (x : aux_sym_4585 Φ β r) :
    (auxDef_6766 (β := β) h η h_step_51540 x).AuxNs149 r k₀ (logDef_79 η) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl : (x.2 : ℕ) ≤ aux_sym_637 β r := Nat.lt_succ_iff.1 x.2.isLt
  have hs : ∀ j k, h_step_51540 x.1 (j + 1) k ≤ h_step_51540 x.1 j k := by
    intro j k
    have h1 := h_step_13808 x.1 j k
    have h2 : (0 : ℝ) ≤ h_step_51540 x.1 j k := NNReal.coe_nonneg _
    have h3 : ((h_step_51540 x.1 (j + 1) k : ℝ≥0) : ℝ) ≤ h_step_51540 x.1 j k := by
      by_contra hc
      have hc' := not_le.1 hc
      nlinarith
    exact_mod_cast h3
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_,
    fun j k aux_sym_8036 => ?_⟩
  · exact nnreal_le_lem_62 hh hl (hs j k)
  · exact nnreal_le_lem_43 hh hr hl ((hle _ _ _).trans (aux_le_lem_8143 _ _ _ _ _ _))
  · apply nnreal_eq_zero_lem_22 hh
    exact le_antisymm ((hle _ _ _).trans (aux_eq_zero_lem_829 hr η k₀ _ hj k).le) bot_le
  · have h0 : h_step_51540 x.1 j k ≠ 0 := fun h0 => aux_sym_8036 (nnreal_eq_zero_lem_22 hh h0)
    have h1 : AuxNs259.auxDef_13334 r η k₀ x.1.2 j k ≠ 0 := fun h1 =>
      h0 (le_antisymm (h1 ▸ hle _ _ _) bot_le)
    exact aux_le_lem_1371 hη hk₀ h1

theorem aux_lem_30944 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) (x : aux_sym_4585 Φ β r) :
    (auxDef_1082 (β := β) h η k₀ x).AuxNs149 r k₀ (logDef_79 η) := by
  have hl : (x.2 : ℕ) ≤ aux_sym_637 β r := Nat.lt_succ_iff.1 x.2.isLt
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_,
    fun j k aux_sym_8036 => ?_⟩
  · by_cases hI : expDef_20 h η β k
    · simp only [auxDef_1082, aux_sym_8204, hI, ↓reduceIte]
      exact nnreal_le_lem_62 hh hl (aux_le_lem_6303 _ _ _ _ _ _)
    · simp only [auxDef_1082, aux_sym_8204, hI, ↓reduceIte]
      split_ifs <;> first | exact le_rfl | exact bot_le | (exfalso; omega)
  · simp only [auxDef_1082, aux_sym_8204]
    split_ifs with hI hW hj
    · exact nnreal_le_lem_43 hh hr hl (aux_le_lem_8143 _ _ _ _ _ _)
    · rw [Real.toNNReal_le_one]
      have hρ : (aux_sym_3513 β r : ℝ) = aux_sym_637 β r + 2 * r := by unfold aux_sym_3513; push_cast; ring
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have h_step_23892 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
      rw [div_le_one (by rw [hρ]; linarith), hρ]
      nlinarith [mul_nonneg hβ.le h_step_23892]
    all_goals simp
  · simp only [auxDef_1082, aux_sym_8204]
    split_ifs with hI hW hj'
    · exact nnreal_eq_zero_lem_22 hh (aux_eq_zero_lem_829 hr η k₀ _ hj k)
    all_goals first | rfl | (exfalso; omega)
  · simp only [auxDef_1082, aux_sym_8204] at aux_sym_8036
    split_ifs at aux_sym_8036 with hI hW
    · obtain ⟨-, aux_sym_6142, aux_sym_6640⟩ := aux_le_lem_483 hh hη hβ' hI
      exact ⟨hk₀.trans aux_sym_6142, aux_sym_6640⟩
    all_goals first | exact hW | exact absurd rfl aux_sym_8036

end aux_sym_10207.AuxNs200.AuxNs5531
