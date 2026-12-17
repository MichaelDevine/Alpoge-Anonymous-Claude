module

public import Proofs.Measure.MeasureZmodLog8
public import Proofs.Measure.MeasureExpLog20

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1422.ExpLogNs25

open aux_sym_9833 aux_sym_4249 aux_sym_10207.AuxNs200

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem iff_of_exp_lem_3 (hh : 0 < h) (hη : 0 < η) {μ : ℝ} {k : ℤ}
    (h1 : h * Real.exp (k * η) < μ) (h2 : μ ≤ h * Real.exp ((k + 1) * η)) :
    μ ∈ expDef_70 h η k₀ ↔ auxDef_7234 η k₀ k := by
  have aux_sym_4200 : ∀ {x y : ℝ}, x ≤ y → h * Real.exp (x * η) ≤ h * Real.exp (y * η) := fun hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hη.le)) hh.le
  unfold expDef_70 auxDef_7234
  change (_ < μ ∧ μ ≤ _) ↔ _
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · by_contra hk
      have hk' : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast (by omega : k + 1 ≤ k₀)
      linarith [aux_sym_4200 hk']
    · by_contra hk
      have hk' : (logDef_79 η : ℝ) ≤ k := by exact_mod_cast (by omega : logDef_79 η ≤ k)
      linarith [aux_sym_4200 hk']
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · have : (k₀ : ℝ) ≤ k := by exact_mod_cast hA
      linarith [aux_sym_4200 this]
    · have : (k : ℝ) + 1 ≤ logDef_79 η := by exact_mod_cast (by omega : k + 1 ≤ logDef_79 η)
      linarith [aux_sym_4200 this]

theorem aux_le_lem_10591 (i j : ℕ) (k : ℤ) : AuxNs259.auxDef_13334 r η k₀ i j k ≤ 1 := by
  unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact zero_le_one
      | exact Real.toNNReal_le_one.mpr (by linarith)

theorem aux_le_lem_723 (hN : aux_sym_25 h η β r k₀) {b : ℝ} (aux_sym_989 : 0 ≤ b) (hb1 : b ≤ 1) (l : ℕ) (μ : ℝ) :
    auxDef_8924 h β r b (r * b) l μ ≤ 2 / 3 := by
  have ha : 0 < aux_sym_9400 h := by unfold aux_sym_9400; linarith [hN.h_pos]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have h_step_23892 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have hρ : (aux_sym_3513 β r : ℝ) = aux_sym_637 β r + 2 * r := by unfold aux_sym_3513; push_cast; ring
  have hden : 0 < 3 * aux_sym_9400 h * (aux_sym_3513 β r : ℝ) := by rw [hρ]; nlinarith
  have hab : 0 ≤ aux_sym_9400 h * b := mul_nonneg ha.le aux_sym_989
  have h_step_17229 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  unfold auxDef_8924
  set M := max 0 (6 * min (aux_sym_9400 h * b) μ - 3 * aux_sym_9400 h * b - 2 * μ) with hM
  have aux_sym_7333 : 0 ≤ M := le_max_left _ _
  have h_step_6877 : M ≤ aux_sym_9400 h * b :=
    max_le hab (by linarith [min_le_left (aux_sym_9400 h * b) μ, min_le_right (aux_sym_9400 h * b) μ])
  have h1 : M * ((aux_sym_637 β r : ℝ) / 2 - l) ≤ aux_sym_9400 h * b * ((aux_sym_637 β r : ℝ) / 2) :=
    calc M * ((aux_sym_637 β r : ℝ) / 2 - l) ≤ M * ((aux_sym_637 β r : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) aux_sym_7333
      _ ≤ aux_sym_9400 h * b * ((aux_sym_637 β r : ℝ) / 2) := mul_le_mul_of_nonneg_right h_step_6877 (by positivity)
  have h2 : aux_sym_9400 h * b * (3 * r + 2 * aux_sym_637 β r) ≤ aux_sym_9400 h * (3 * r + 2 * aux_sym_637 β r) := by
    have hb' : aux_sym_9400 h * b ≤ aux_sym_9400 h := by nlinarith
    exact mul_le_mul_of_nonneg_right hb' (by positivity)
  have h3 : 0 ≤ aux_sym_9400 h * r := by positivity
  rw [div_le_iff₀ hden, hρ]
  nlinarith [h1, h2, h3]

theorem aux_le_lem_9175 (hN : aux_sym_25 h η β r k₀) (i l j : ℕ) (k : ℤ) :
    ((aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) l j k : ℝ≥0) : ℝ) ≤ 1 - 10 * η := by
  have aux_sym_600 : 10 * η ≤ 1 / 200 := by linarith [hN.fld_1681, hN.fld_1526]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have h_step_23892 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have hρ : (aux_sym_3513 β r : ℝ) = aux_sym_637 β r + 2 * r := by unfold aux_sym_3513; push_cast; ring
  have hb1 : (AuxNs259.auxDef_13334 r η k₀ i j k : ℝ) ≤ 1 := by exact_mod_cast aux_le_lem_10591 i j k
  unfold aux_sym_8204
  split_ifs with hI hW hj
  · unfold auxDef_14038
    rw [Real.coe_toNNReal']
    refine max_le ?_ (by linarith)
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    linarith [aux_le_lem_723 hN (NNReal.coe_nonneg (AuxNs259.auxDef_13334 r η k₀ i j k)) hb1 l (aux_sym_8062 h η k)]
  · rw [Real.coe_toNNReal']
    refine max_le ?_ (by linarith)
    have hden : 0 < 3 * (aux_sym_3513 β r : ℝ) := by rw [hρ]; linarith
    rw [div_le_iff₀ hden, hρ]
    nlinarith [mul_nonneg hN.fld_2271.le h_step_23892]
  all_goals simp only [NNReal.coe_zero]; linarith

theorem nnreal_le_lem_33 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : aux_sym_25 h η β r k₀) (i : ℕ) (l : Fin (aux_sym_637 β r + 1)) (j : ℕ)
    (μ : ℝ) : indicatorDef_6 h η β r k₀ i l j μ ≤ ((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r * nnrealDef_33 h η r k₀ j μ := by
  classical
  have hh := hN.h_pos
  have hη := hN.fld_2681
  have ha : 0 < aux_sym_9400 h := by unfold aux_sym_9400; linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have hρ : (aux_sym_3513 β r : ℝ) = aux_sym_637 β r + 2 * r := by unfold aux_sym_3513; push_cast; ring
  have h_step_4685 : (0 : ℝ) < aux_sym_3513 β r := by rw [hρ]; positivity
  have h_step_46942 : 0 < aux_sym_9400 h * aux_sym_3513 β r := mul_pos ha h_step_4685
  have h_step_30656 : 0 < 3 * aux_sym_9400 h * (aux_sym_3513 β r : ℝ) := by nlinarith
  have h_step_7664 : 0 < 30 * aux_sym_9400 h * (aux_sym_3513 β r : ℝ) * η := by nlinarith
  have hl : (l : ℕ) ≤ aux_sym_637 β r := Nat.lt_succ_iff.mp l.isLt
  have h_step_6258 := aux_lem_14648 hN i hl
  unfold indicatorDef_6 nnrealDef_33 aux_sym_2427.aux_sym_3831
  by_cases hμ : 0 < μ
  · simp only [hμ, if_true]
    set k : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hk
    have hx : Real.log (μ / h) / η * η = Real.log (μ / h) := div_mul_cancel₀ _ hη.ne'
    have aux_sym_6640 : (k : ℝ) < Real.log (μ / h) / η := by
      rw [hk]; push_cast; linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
    have aux_sym_969 : Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
      rw [hk]; push_cast; linarith [Int.le_ceil (Real.log (μ / h) / η)]
    have h_step_27654 : 0 < μ / h := div_pos hμ hh
    have h1 : h * Real.exp (k * η) < μ := by
      have hlt : (k : ℝ) * η < Real.log (μ / h) := by rw [← hx]; exact mul_lt_mul_of_pos_right aux_sym_6640 hη
      have he := Real.exp_lt_exp.mpr hlt
      rw [Real.exp_log h_step_27654, lt_div_iff₀ hh] at he
      linarith
    have h2 : μ ≤ h * Real.exp ((k + 1) * η) := by
      have hle : Real.log (μ / h) ≤ ((k : ℝ) + 1) * η := by
        rw [← hx]; exact mul_le_mul_of_nonneg_right aux_sym_969 hη.le
      have he := Real.exp_le_exp.mpr hle
      rw [Real.exp_log h_step_27654, div_le_iff₀ hh] at he
      linarith
    have h_step_3053 : μ ∈ expDef_70 h η k₀ ↔ auxDef_7234 η k₀ k := iff_of_exp_lem_3 hh hη h1 h2
    by_cases h_step_26083 : j < r ∧ auxDef_7234 η k₀ k
    · rw [if_pos h_step_26083, if_pos h_step_26083.1, Set.indicator_apply, if_pos (h_step_3053.2 h_step_26083.2)]
      have hP := aux_le_lem_9175 hN i l j k
      rw [← NNReal.coe_le_coe]
      have hm := mul_le_mul_of_nonneg_left hP h_step_30656.le
      have h_step_27146 : (((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r : ℝ) = 3 * aux_sym_9400 h * aux_sym_3513 β r := by
        unfold aux_sym_8043
        rw [Real.coe_toNNReal _ h_step_46942.le]
        push_cast
        ring
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, mul_one]
      rw [h_step_27146, Real.coe_toNNReal _ h_step_30656.le, Real.coe_toNNReal _ h_step_7664.le]
      nlinarith [hm]
    · have hP0 : aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) l j k = 0 := by
        by_contra aux_sym_8036
        obtain ⟨hk₁, hk₂⟩ := h_step_6258.2.2.2 j k aux_sym_8036
        by_cases hj : j < r
        · exact h_step_26083 ⟨hj, hk₁, hk₂⟩
        · exact aux_sym_8036 (h_step_6258.2.2.1 j k (not_lt.mp hj))
      have hI0 : (if j < r then (expDef_70 h η k₀).indicator
          (fun _ => Real.toNNReal (30 * aux_sym_9400 h * aux_sym_3513 β r * η)) μ else 0) = 0 := by
        split_ifs with hj
        · rw [Set.indicator_apply, if_neg (fun hm => h_step_26083 ⟨hj, h_step_3053.1 hm⟩)]
        · rfl
      rw [if_neg h_step_26083, hP0, hI0]
      simp
  · have hI0 : (if j < r then (expDef_70 h η k₀).indicator
        (fun _ => Real.toNNReal (30 * aux_sym_9400 h * aux_sym_3513 β r * η)) μ else 0) = 0 := by
      split_ifs with hj
      · refine Set.indicator_apply_eq_zero.mpr fun hm => ?_
        have hA : h * Real.exp (k₀ * η) < μ := hm.1
        have := mul_pos hh (Real.exp_pos (k₀ * η))
        exact absurd (this.trans hA) hμ
      · rfl
    simp only [hμ, if_false, hI0]
    simp

end aux_sym_10207.AuxNs200.AuxNs1422.ExpLogNs25
