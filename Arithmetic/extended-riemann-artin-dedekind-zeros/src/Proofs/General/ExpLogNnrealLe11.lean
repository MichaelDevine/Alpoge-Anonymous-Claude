module

public import Proofs.Measure.MeasureExpLog14

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531

open aux_sym_10207.AuxNs200

theorem aux_le_lem_3059 (β : ℝ) (r : ℕ) : 60 * (r : ℝ) / β ≤ aux_sym_637 β r := by
  unfold aux_sym_637
  exact Nat.le_ceil _

theorem aux_le_lem_4001 {β : ℝ} (hβ : 0 < β) (r : ℕ) : 6 * (r : ℝ) ≤ β * aux_sym_637 β r := by
  have h1 := (div_le_iff₀ hβ).1 (aux_le_lem_3059 β r)
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

theorem aux_le_lem_5632 {h β : ℝ} {r : ℕ} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) {b : ℝ}
    (hb1 : b ≤ 1) (l : ℕ) {μ : ℝ} (hμ : aux_sym_9400 h * (1 + β) ≤ μ ∨ μ ≤ aux_sym_9400 h * (1 - β / 2)) :
    3 * aux_sym_9400 h * ((r : ℝ) * b + aux_sym_637 β r * b / 2) +
        max 0 (6 * min (aux_sym_9400 h * b) μ - 3 * aux_sym_9400 h * b - 2 * μ) * ((aux_sym_637 β r : ℝ) / 2 - l) ≤
      (2 - β / 2) * aux_sym_637 β r * aux_sym_9400 h := by
  have ha : 0 < aux_sym_9400 h := by unfold aux_sym_9400; positivity
  have h_step_12771 := aux_le_lem_4001 hβ r
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_23892 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have h_step_17229 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set a := aux_sym_9400 h
  set r' := (aux_sym_637 β r : ℝ)
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)
  have aux_sym_4786 : 0 ≤ T := le_max_left _ _
  have h_step_16490 : T * (r' / 2 - l) ≤ T * (r' / 2) := by nlinarith
  have h_step_35130 : 3 * a * ((r : ℝ) * b + r' * b / 2) ≤ 3 * a * (r + r' / 2) := by
    have : (r : ℝ) * b + r' * b / 2 ≤ r + r' / 2 := by nlinarith
    nlinarith
  rcases hμ with hμ | hμ
  · have hT : T ≤ a * (1 - 2 * β) := by
      apply max_le
      · nlinarith
      · have := min_le_left (a * b) μ
        nlinarith
    have : T * (r' / 2) ≤ a * (1 - 2 * β) * (r' / 2) := by nlinarith
    nlinarith
  · by_cases hc : 4 * μ - 3 * a * b ≤ 0
    · have hT : T ≤ 0 := by
        apply max_le le_rfl
        have := min_le_right (a * b) μ
        nlinarith
      have hT' : T = 0 := le_antisymm hT aux_sym_4786
      rw [hT', zero_mul, add_zero]
      have aux_sym_5336 : 3 * (r : ℝ) + 3 * r' / 2 ≤ (2 - β / 2) * r' := by
        nlinarith [mul_le_mul_of_nonneg_right hβ' h_step_23892]
      have aux_sym_5555 := mul_le_mul_of_nonneg_left aux_sym_5336 ha.le
      nlinarith
    · replace hc := not_le.mp hc
      have hT : T ≤ 4 * μ - 3 * a * b := by
        apply max_le hc.le
        have := min_le_right (a * b) μ
        nlinarith
      have h2 : T * (r' / 2) ≤ (4 * μ - 3 * a * b) * (r' / 2) := by nlinarith
      have h3 : 3 * a * ((r : ℝ) * b + r' * b / 2) + (4 * μ - 3 * a * b) * (r' / 2) =
          3 * a * b * r + 2 * μ * r' := by ring
      have h4 : 3 * a * b * r ≤ 3 * a * r := by
        have := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ 3 * a * r)
        linarith
      have h5 : 2 * μ * r' ≤ 2 * (a * (1 - β / 2)) * r' := by nlinarith
      nlinarith

theorem aux_le_lem_4166 {h β : ℝ} {r : ℕ} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) {b : ℝ}
    (hb1 : b ≤ 1) (l : ℕ) {μ : ℝ} (hμ : aux_sym_9400 h * (1 + β) ≤ μ ∨ μ ≤ aux_sym_9400 h * (1 - β / 2)) :
    auxDef_8924 h β r b (r * b) l μ ≤ auxDef_7852 β r := by
  have ha : 0 < aux_sym_9400 h := by unfold aux_sym_9400; positivity
  have hρ : (aux_sym_3513 β r : ℝ) = aux_sym_637 β r + 2 * r := by unfold aux_sym_3513; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h_step_4685 : 0 < (aux_sym_3513 β r : ℝ) := by
    rw [hρ]; have : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
    linarith
  have hN := aux_le_lem_5632 (r := r) hh hβ hβ' hb1 l hμ
  unfold auxDef_8924 auxDef_7852
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (3 * aux_sym_9400 h * ((r : ℝ) * b + aux_sym_637 β r * b / 2) +
        max 0 (6 * min (aux_sym_9400 h * b) μ - 3 * aux_sym_9400 h * b - 2 * μ) * ((aux_sym_637 β r : ℝ) / 2 - l)) * (3 * aux_sym_3513 β r) ≤
      (2 - β / 2) * aux_sym_637 β r * aux_sym_9400 h * (3 * aux_sym_3513 β r) := by nlinarith
  linarith

theorem aux_le_lem_483 {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (hβ' : β ≤ 1 / 20) {k : ℤ} (hI : expDef_20 h η β k) :
    AuxNs259.expDef_28 η β k ∧ 0 ≤ k ∧ k < logDef_79 η := by
  obtain ⟨h1, h2⟩ := hI
  unfold aux_sym_9400 at h1 h2
  unfold aux_sym_8062 at h2
  have e1 : 7 / 5 * (1 - β) ≤ Real.exp (k * η) := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hh
    nlinarith
  have e2 : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β) := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hh
    nlinarith
  have aux_sym_7858 : Real.exp (k * η) < Real.exp ((k + 1) * η) := Real.exp_lt_exp.2 (by nlinarith)
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · by_contra hk
    have hk' : (k : ℝ) < 0 := by exact_mod_cast not_le.1 hk
    have : Real.exp (k * η) < 1 := by
      have := Real.exp_lt_exp.2 (show (k : ℝ) * η < 0 by nlinarith)
      rwa [Real.exp_zero] at this
    linarith
  · have h3 : (k + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith)
    have h4 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).2 h3
    have h5 : (k : ℝ) < (logDef_79 η : ℤ) := by
      unfold logDef_79
      linarith [Int.le_ceil (Real.log 2 / η)]
    exact_mod_cast h5

theorem aux_le_lem_8940 {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (h_step_18742 : η ≤ β / 100) (hβ' : β ≤ 1 / 20)
    {k : ℤ} (hI : ¬ expDef_20 h η β k) :
    aux_sym_9400 h * (1 + β) ≤ aux_sym_8062 h η k ∨ aux_sym_8062 h η k ≤ aux_sym_9400 h * (1 - β / 2) := by
  unfold expDef_20 at hI
  rcases not_and_or.1 hI with h1 | h1
  · right
    have ha : 0 < aux_sym_9400 h := by unfold aux_sym_9400; positivity
    have aux_sym_4200 : Real.exp η ≤ 1 + β / 50 := by
      have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
      rw [abs_of_pos hη] at this
      linarith [le_abs_self (Real.exp η - 1)]
    have hsplit : aux_sym_8062 h η k = h * Real.exp (k * η) * Real.exp η := by
      unfold aux_sym_8062
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hsplit]
    have h2 : h * Real.exp (k * η) ≤ aux_sym_9400 h * (1 - β) := (not_le.1 h1).le
    have h3 : h * Real.exp (k * η) * Real.exp η ≤ aux_sym_9400 h * (1 - β) * (1 + β / 50) :=
      mul_le_mul h2 aux_sym_4200 (Real.exp_pos η).le (by nlinarith)
    have h4 : (1 - β) * (1 + β / 50) ≤ 1 - β / 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 ha.le
    nlinarith
  · left
    exact (not_le.1 h1).le

theorem aux_le_lem_5630 (β : ℝ) (hβ' : β ≤ 1 / 20) (r : ℕ) : 0 ≤ auxDef_7852 β r := by
  unfold auxDef_7852
  apply div_nonneg
  · have : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
    nlinarith
  · positivity

theorem aux_eq_lem_13316 {A θ : ℝ} (hθ : 0 ≤ θ) : A.toNNReal - θ.toNNReal = (A - θ).toNNReal := by
  rw [NNReal.sub_def, Real.coe_toNNReal _ hθ, Real.coe_toNNReal']
  rcases le_total A 0 with hA | hA
  · rw [max_eq_right hA, Real.toNNReal_of_nonpos (by linarith : (0 : ℝ) - θ ≤ 0),
      Real.toNNReal_of_nonpos (by linarith : A - θ ≤ 0)]
  · rw [max_eq_left hA]

theorem aux_eq_lem_5445 {h η β : ℝ} {r : ℕ} {Φ : Type} (hh : 0 < h) (hη : 0 < η) (h_step_18742 : η ≤ β / 100)
    (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427}
    (hle : ∀ α j k, h_step_51540 α j k ≤ 1) (heq : ∀ α j k, AuxNs259.expDef_28 η β k → h_step_51540 α j k = AuxNs259.aux_sym_165 r α.2 j k)
    (x : aux_sym_4585 Φ β r) (j : ℕ) (k : ℤ) :
    auxDef_6766 (β := β) h η h_step_51540 x j k - (auxDef_7852 β r).toNNReal = auxDef_13411 (Φ := Φ) (β := β) (r := r) h η x j k := by
  simp only [auxDef_6766, aux_sym_9073, auxDef_14038, auxDef_13411, aux_sym_8100]
  split_ifs with hI
  · rw [heq _ _ _ (aux_le_lem_483 hh hη hβ' hI).1, aux_eq_lem_13316 (aux_le_lem_5630 β hβ' r)]
    simp [AuxNs259.aux_sym_165]
    rw [max_comm _ (0 : ℝ)]
  · apply tsub_eq_zero_of_le
    apply Real.toNNReal_le_toNNReal
    have hb : ((h_step_51540 x.1 j k : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hle _ _ _
    have := aux_le_lem_4166 (r := r) hh hβ hβ' hr hb x.2 (aux_le_lem_8940 hh hη h_step_18742 hβ' hI)
    simpa using this

theorem aux_eq_lem_4909 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 20)
    (x : aux_sym_4585 Φ β r) (j : ℕ) (k : ℤ) :
    auxDef_1082 (β := β) h η k₀ x j k - (auxDef_7852 β r).toNNReal = auxDef_13411 (Φ := Φ) (β := β) (r := r) h η x j k := by
  simp only [auxDef_1082, aux_sym_8204, auxDef_14038, auxDef_13411, aux_sym_8100]
  split_ifs with hI hW hj
  · obtain ⟨-, aux_sym_6142, aux_sym_6640⟩ := aux_le_lem_483 hh hη hβ' hI
    have hom : AuxNs259.auxDef_13334 r η k₀ x.1.2 j k = AuxNs259.aux_sym_165 r x.1.2 j k := by
      have h_step_12079 : k < ⌈Real.log 2 / η⌉ := aux_sym_6640
      unfold AuxNs259.auxDef_13334
      simp [aux_sym_6142, h_step_12079]
    rw [hom, aux_eq_lem_13316 (aux_le_lem_5630 β hβ' r)]
    simp [AuxNs259.aux_sym_165]
    rw [max_comm _ (0 : ℝ)]
  · apply tsub_eq_zero_of_le
    apply Real.toNNReal_le_toNNReal
    unfold auxDef_7852
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
    nlinarith [mul_nonneg hβ.le this]
  · exact zero_tsub _
  · exact zero_tsub _

end aux_sym_10207.AuxNs200.AuxNs5531
