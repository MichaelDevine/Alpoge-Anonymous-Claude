module

public import Proofs.CoreArithmetic.CoreArithmeticNs3244CoreArithmeticLePart2

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

open ArtinDedekindLSeries.CutOutInWeight

theorem core_arithmetic_le_lem_928 {h β : ℝ} {r : ℕ} (hh : 0 < h) {b b' : ℝ} (h_ne_zero_hyp_1932 : b ≤ b') {l : ℕ}
    (hl : l ≤ convexMeasureDef_68 β r) (μ : ℝ) :
    convexMeasureDef_574 h β r b (r * b) l μ ≤ convexMeasureDef_574 h β r b' (r * b') l μ := by
  have ha : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; positivity
  have hden : 0 ≤ 3 * convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) ha.le) (Nat.cast_nonneg _)
  unfold convexMeasureDef_574
  apply div_le_div_of_nonneg_right _ hden
  have hl' : (l : ℝ) ≤ convexMeasureDef_68 β r := by exact_mod_cast hl
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set a := convexMeasureDef_756 h
  set r' := (convexMeasureDef_68 β r : ℝ)
  have hd : 0 ≤ a * (b' - b) := mul_nonneg ha.le (by linarith)
  have hm1 : min (a * b) μ ≤ min (a * b') μ := min_le_min_right μ (by nlinarith)
  have matrix_linear_eq_zero_lem_508 : min (a * b') μ ≤ min (a * b) μ + a * (b' - b) := by
    rcases le_total (a * b) μ with h1 | h1
    · rw [min_eq_left h1]
      have := min_le_left (a * b') μ
      linarith
    · rw [min_eq_right h1]
      have := min_le_right (a * b') μ
      linarith
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hT
  set T' := max 0 (6 * min (a * b') μ - 3 * a * b' - 2 * μ) with hT'
  have val_fld_2864 : 0 ≤ T := le_max_left _ _
  have h_step_hyp_24714 : 0 ≤ T' := le_max_left _ _
  have hg : 6 * min (a * b) μ - 3 * a * b - 2 * μ ≤ T := le_max_right _ _
  have hg' : 6 * min (a * b') μ - 3 * a * b' - 2 * μ ≤ T' := le_max_right _ _
  have hD1 : T' ≤ T + 3 * (a * (b' - b)) := by
    apply max_le (by linarith)
    nlinarith
  have val_fld_5152 : T ≤ T' + 3 * (a * (b' - b)) := by
    apply max_le (by linarith)
    nlinarith
  have key : -(3 * (a * (b' - b))) * r' ≤ 2 * ((T' - T) * (r' / 2 - l)) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) + (T' - T)) (by linarith : 0 ≤ r' - l),
      mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) - (T' - T)) h_ne_zero_hyp_608]
  have matrixLinearDef_1242 : 3 * a * ((r : ℝ) * b' + r' * b' / 2) - 3 * a * ((r : ℝ) * b + r' * b / 2) =
      3 * r * (a * (b' - b)) + 3 * (a * (b' - b)) * (r' / 2) := by ring
  nlinarith [mul_nonneg hr0 hd]

theorem core_arithmetic_le_lem_6120 {h β : ℝ} {r : ℕ} (hh : 0 < h) (hr : 1 ≤ r) {b : ℝ} (hb1 : b ≤ 1)
    {l : ℕ} (hl : l ≤ convexMeasureDef_68 β r) (μ : ℝ) : convexMeasureDef_574 h β r b (r * b) l μ ≤ 1 := by
  have ha : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; positivity
  have hρ : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by unfold convexMeasureDef_276; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h_ne_zero_hyp_844 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have hden : 0 < 3 * convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) := by
    rw [hρ]
    exact mul_pos (mul_pos (by norm_num) ha) (by linarith)
  unfold convexMeasureDef_574
  rw [div_le_one hden, hρ]
  have hl' : (l : ℝ) ≤ convexMeasureDef_68 β r := by exact_mod_cast hl
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set a := convexMeasureDef_756 h
  set r' := (convexMeasureDef_68 β r : ℝ)
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hT
  have val_fld_2864 : 0 ≤ T := le_max_left _ _
  have hab : a * b ≤ a := by nlinarith
  have h_step_hyp_35408 : T ≤ a := by
    apply max_le ha.le
    have := min_le_left (a * b) μ
    have := min_le_right (a * b) μ
    linarith
  have h1 : T * (r' / 2 - l) ≤ a * (r' / 2) := by nlinarith
  have h2 : 3 * a * ((r : ℝ) * b + r' * b / 2) ≤ 3 * a * (r + r' / 2) := by nlinarith
  nlinarith

theorem convex_measure_eq_zero_lem_1128 {h β : ℝ} {r : ℕ} (l : ℕ) {μ : ℝ} (hμ : 0 < μ) : convexMeasureDef_574 h β r 0 0 l μ = 0 := by
  unfold convexMeasureDef_574
  have hm : max 0 (6 * min (convexMeasureDef_756 h * 0) μ - 3 * convexMeasureDef_756 h * 0 - 2 * μ) = 0 := by
    rw [mul_zero, min_eq_left hμ.le]
    exact max_eq_left (by linarith)
  rw [hm]
  simp

theorem convex_measure_eq_lem_2984 {h η β : ℝ} {r : ℕ} (ω : AbelianHeightsNs136) (l j : ℕ) (k : ℤ) :
    convexMeasureDef_896 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k =
      (convexMeasureDef_574 h β r (ω j k) (r * ω j k) l (polynomial_rings_eq_lem_5404 h η k)).toNNReal := by
  simp [convexMeasureDef_896]

theorem core_arithmetic_eq_zero_lem_1034 {h η β : ℝ} {r : ℕ} (hh : 0 < h) {ω : AbelianHeightsNs136} {l j : ℕ} {k : ℤ} (h0 : ω j k = 0) :
    convexMeasureDef_896 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k = 0 := by
  rw [convex_measure_eq_lem_2984, h0]
  have hμ : 0 < polynomial_rings_eq_lem_5404 h η k := by unfold polynomial_rings_eq_lem_5404; positivity
  simp only [NNReal.coe_zero, mul_zero]
  rw [convex_measure_eq_zero_lem_1128 l hμ]
  simp

theorem core_arithmetic_le_lem_3494 {h η β : ℝ} {r : ℕ} (hh : 0 < h) (hr : 1 ≤ r) {ω : AbelianHeightsNs136} {l j : ℕ} {k : ℤ}
    (hl : l ≤ convexMeasureDef_68 β r) (h1 : ω j k ≤ 1) :
    convexMeasureDef_896 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k ≤ 1 := by
  rw [convex_measure_eq_lem_2984, Real.toNNReal_le_one]
  exact core_arithmetic_le_lem_6120 hh hr (by exact_mod_cast h1) hl _

theorem core_arithmetic_le_lem_4754 {h η β : ℝ} {r : ℕ} (hh : 0 < h) {ω : AbelianHeightsNs136} {l j : ℕ} {k : ℤ}
    (hl : l ≤ convexMeasureDef_68 β r) (hs : ω (j + 1) k ≤ ω j k) :
    convexMeasureDef_896 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l (j + 1) k ≤
      convexMeasureDef_896 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k := by
  rw [convex_measure_eq_lem_2984, convex_measure_eq_lem_2984]
  exact Real.toNNReal_le_toNNReal
    (core_arithmetic_le_lem_928 hh (by exact_mod_cast hs) hl _)

theorem convex_measure_le_lem_3310 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k ≤ 1 := by
  unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  all_goals simp

theorem convex_measure_le_lem_2514 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) :
    CoreArithmeticNs130.primePrimeDef_36 r η k₀ i (j + 1) k ≤ CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k := by
  unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
  split_ifs with h1 h2 h3 h4
  · apply Real.toNNReal_le_toNNReal
    have : ((i : ℝ) + j) / r ≤ ((i : ℝ) + (j + 1 : ℕ)) / r :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg r)
    linarith
  all_goals first | exact le_rfl | exact bot_le | (exfalso; omega)

theorem convex_measure_eq_zero_lem_450 {r : ℕ} (hr : 1 ≤ r) (η : ℝ) (k₀ : ℤ) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k = 0 := by
  unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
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

theorem log_ne_zero_lem_12 {η : ℝ} (hη : 0 < η) : 0 < logDef_50 η := by
  unfold logDef_50
  exact Int.ceil_pos.2 (div_pos (Real.log_pos (by norm_num)) hη)

theorem core_arithmetic_le_lem_972 {r : ℕ} {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) {i j : ℕ} {k : ℤ}
    (coeff_ne_zero_of_val_lem : CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k ≠ 0) : k₀ ≤ k ∧ k < logDef_50 η := by
  unfold CoreArithmeticNs130.primePrimeDef_36 at coeff_ne_zero_of_val_lem
  split_ifs at coeff_ne_zero_of_val_lem with h1 h2 h3
  · exact ⟨hk₀.trans h1.1, h1.2⟩
  · exact ⟨h2.1, h2.2.trans (log_ne_zero_lem_12 hη)⟩
  · exact absurd rfl coeff_ne_zero_of_val_lem
  · exact absurd rfl coeff_ne_zero_of_val_lem

theorem core_arithmetic_prop_lem_3568 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η)
    (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136}
    (h_step_hyp_15646 : ∀ α j k, (h_step_hyp_58240 α j k : ℝ) ≤ r * ((h_step_hyp_58240 α j k : ℝ) - h_step_hyp_58240 α (j + 1) k))
    (hle : ∀ α j k, h_step_hyp_58240 α j k ≤ CoreArithmeticNs130.primePrimeDef_36 r η k₀ α.2 j k) (x : ArtinGaloisNs1314 Φ β r) :
    (convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl : (x.2 : ℕ) ≤ convexMeasureDef_68 β r := Nat.lt_succ_iff.1 x.2.isLt
  have hs : ∀ j k, h_step_hyp_58240 x.1 (j + 1) k ≤ h_step_hyp_58240 x.1 j k := by
    intro j k
    have h1 := h_step_hyp_15646 x.1 j k
    have h2 : (0 : ℝ) ≤ h_step_hyp_58240 x.1 j k := NNReal.coe_nonneg _
    have h3 : ((h_step_hyp_58240 x.1 (j + 1) k : ℝ≥0) : ℝ) ≤ h_step_hyp_58240 x.1 j k := by
      by_contra hc
      have hc' := not_le.1 hc
      nlinarith
    exact_mod_cast h3
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_,
    fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · exact core_arithmetic_le_lem_4754 hh hl (hs j k)
  · exact core_arithmetic_le_lem_3494 hh hr hl ((hle _ _ _).trans (convex_measure_le_lem_3310 _ _ _ _ _ _))
  · apply core_arithmetic_eq_zero_lem_1034 hh
    exact le_antisymm ((hle _ _ _).trans (convex_measure_eq_zero_lem_450 hr η k₀ _ hj k).le) bot_le
  · have h0 : h_step_hyp_58240 x.1 j k ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (core_arithmetic_eq_zero_lem_1034 hh h0)
    have h1 : CoreArithmeticNs130.primePrimeDef_36 r η k₀ x.1.2 j k ≠ 0 := fun h1 =>
      h0 (le_antisymm (h1 ▸ hle _ _ _) bot_le)
    exact core_arithmetic_le_lem_972 hη hk₀ h1

theorem core_arithmetic_prop_lem_3640 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) (x : ArtinGaloisNs1314 Φ β r) :
    (convexMeasureDef_86 (β := β) h η k₀ x).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := by
  have hl : (x.2 : ℕ) ≤ convexMeasureDef_68 β r := Nat.lt_succ_iff.1 x.2.isLt
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_,
    fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · by_cases hI : IsExpLePred8 h η β k
    · simp only [convexMeasureDef_86, MatrixLinearNs2128, hI, ↓reduceIte]
      exact core_arithmetic_le_lem_4754 hh hl (convex_measure_le_lem_2514 _ _ _ _ _ _)
    · simp only [convexMeasureDef_86, MatrixLinearNs2128, hI, ↓reduceIte]
      split_ifs <;> first | exact le_rfl | exact bot_le | (exfalso; omega)
  · simp only [convexMeasureDef_86, MatrixLinearNs2128]
    split_ifs with hI hW hj
    · exact core_arithmetic_le_lem_3494 hh hr hl (convex_measure_le_lem_3310 _ _ _ _ _ _)
    · rw [Real.toNNReal_le_one]
      have hρ : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by unfold convexMeasureDef_276; push_cast; ring
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have h_ne_zero_hyp_844 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
      rw [div_le_one (by rw [hρ]; linarith), hρ]
      nlinarith [mul_nonneg hβ.le h_ne_zero_hyp_844]
    all_goals simp
  · simp only [convexMeasureDef_86, MatrixLinearNs2128]
    split_ifs with hI hW hj'
    · exact core_arithmetic_eq_zero_lem_1034 hh (convex_measure_eq_zero_lem_450 hr η k₀ _ hj k)
    all_goals first | rfl | (exfalso; omega)
  · simp only [convexMeasureDef_86, MatrixLinearNs2128] at coeff_ne_zero_of_val_lem
    split_ifs at coeff_ne_zero_of_val_lem with hI hW
    · obtain ⟨-, core_arithmetic_exists_lem_758, schemes_curves_mem_lem_272⟩ := core_arithmetic_le_lem_378 hh hη hβ' hI
      exact ⟨hk₀.trans core_arithmetic_exists_lem_758, schemes_curves_mem_lem_272⟩
    all_goals first | exact hW | exact absurd rfl coeff_ne_zero_of_val_lem

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244
