module
public import Proofs.Measure.MeasureExpLog14
public import Proofs.Measure.MeasureZmodExp8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs3270

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

variable {Φ : Type}

def nnrealDef_40 (h η β : ℝ) (r : ℕ) (k₀ : ℤ) (x : aux_sym_4585 Φ β r) : aux_sym_2427 := fun j k =>
  (((aux_sym_637 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ x.1.2) j k +
      aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ x.1.2) j k) / (((aux_sym_637 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r)

theorem aux_eq_zero_lem_1315 {η : ℝ} {r : ℕ} {k₀ : ℤ} (hr : 1 ≤ r) (i : ℕ) :
    (∀ j k, AuxNs259.auxDef_13334 r η k₀ i j k ≤ 1) ∧ (∀ k, Antitone fun j => AuxNs259.auxDef_13334 r η k₀ i j k) ∧
      ∀ j k, r ≤ j → AuxNs259.auxDef_13334 r η k₀ i j k = 0 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨fun j k => ?_, fun k j j' h_step_34372 => ?_, fun j k hj => ?_⟩
  · unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  · dsimp only
    unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
    split_ifs <;> first
      | exact Real.toNNReal_le_toNNReal (by gcongr)
      | exact le_refl _
      | exact zero_le
      | omega
  · have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr']
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have h_step_39101 : ¬ j < r := by omega
    unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
    split_ifs <;> simp_all

theorem aux_lem_20306 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : aux_sym_25 h η β r k₀) {k : ℤ}
    (hk : expDef_20 h η β k) : auxDef_7234 η k₀ k := by
  obtain ⟨h1, h2⟩ := hk
  have hh := hN.h_pos
  have hη := hN.fld_2681
  have hβ := hN.fld_1526
  have h_step_45916 := hN.fld_2271
  unfold aux_sym_9400 at h1 h2
  unfold aux_sym_8062 at h2
  have he1 : 1 < Real.exp (k * η) := by
    have e : 7 / 5 * h * (1 - β) = h * (7 / 5 * (1 - β)) := by ring
    rw [e] at h1
    have := le_of_mul_le_mul_left h1 hh
    linarith
  have h_step_17142 : (0 : ℝ) < k := by
    by_contra hc
    push Not at hc
    have : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hη.le
    have := Real.exp_le_one_iff.mpr this
    linarith
  have aux_sym_6142 : (0 : ℤ) < k := by exact_mod_cast h_step_17142
  refine ⟨le_trans hN.fld_2185 aux_sym_6142.le, ?_⟩
  have aux_sym_5187 : Real.exp ((k + 1) * η) < 2 := by
    have e : 7 / 5 * h * (1 + β) = h * (7 / 5 * (1 + β)) := by ring
    rw [e] at h2
    have := le_of_mul_le_mul_left h2 hh
    linarith
  have h3 : ((k : ℝ) + 1) * η < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact aux_sym_5187
  have h4 : (k : ℝ) < Real.log 2 / η := by
    rw [lt_div_iff₀ hη]
    nlinarith
  exact Int.lt_ceil.mpr h4

theorem aux_lem_20273 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : aux_sym_25 h η β r k₀) (x : aux_sym_4585 Φ β r) :
    (nnrealDef_40 h η β r k₀ x).AuxNs149 r k₀ (logDef_79 η) := by
  obtain ⟨hle, hanti, aux_sym_6647⟩ := aux_eq_zero_lem_1315 (η := η) (k₀ := k₀) hN.fld_2639 (x.1.2 : ℕ)
  have hr := hN.fld_2639
  have aux_sym_1515 : ∀ j k, nnrealDef_40 h η β r k₀ x j k =
      (((aux_sym_637 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ x.1.2) j k +
        aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ x.1.2) j k) / (((aux_sym_637 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) :=
    fun j k => rfl
  have h_step_32209 : ∀ k, Antitone fun j => aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ x.1.2) j k := by
    intro k j j' h_step_34372
    dsimp only
    unfold aux_sym_9583
    split_ifs <;> first | exact hanti k h_step_34372 | exact le_refl _ | exact zero_le | omega
  have h_step_51345 : ∀ k, Antitone fun j => aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ x.1.2) j k := by
    intro k j j' h_step_34372
    dsimp only
    unfold aux_sym_6792
    split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (hanti k h_step_34372) zero_le
      | exact Nat.cast_le.mpr (by omega)
      | exact zero_le
      | exact le_refl _
      | omega
  have aux_sym_5014 : ∀ j k, aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ x.1.2) j k ≤ 1 := by
    intro j k
    unfold aux_sym_9583
    split_ifs
    · exact hle j k
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  have hc_le : ∀ j k, aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ x.1.2) j k ≤ 2 * r := by
    intro j k
    unfold aux_sym_6792
    split_ifs
    · calc (r : ℝ≥0) * AuxNs259.auxDef_13334 r η k₀ x.1.2 j k ≤ r * 1 := mul_le_mul_of_nonneg_left (hle j k) zero_le
        _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
    · have : ((2 * r - j : ℕ) : ℝ≥0) ≤ ((2 * r : ℕ) : ℝ≥0) := Nat.cast_le.mpr (by omega)
      exact this.trans_eq (by push_cast; ring)
    · exact zero_le
    · exact zero_le
  have aux_sym_989 : ∀ j k, r ≤ j → aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ x.1.2) j k = 0 := by
    intro j k hj
    have h_step_39101 : ¬ j < r := by omega
    unfold aux_sym_9583
    split_ifs <;> simp_all
  have hc0 : ∀ j k, r ≤ j → aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ x.1.2) j k = 0 := by
    intro j k hj
    have h_step_39101 : ¬ j < r := by omega
    unfold aux_sym_6792
    split_ifs <;> simp_all
  have hoff : ∀ k, ¬ (k₀ ≤ k ∧ k < logDef_79 η) → ¬ expDef_20 h η β k ∧ ¬ auxDef_7234 η k₀ k :=
    fun k hk => ⟨fun hI => hk (aux_lem_20306 hN hI), hk⟩
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · intro j j' h_step_34372
    dsimp only
    rw [aux_sym_1515, aux_sym_1515]
    gcongr
    · exact h_step_32209 k h_step_34372
    · exact h_step_51345 k h_step_34372
  · rw [aux_sym_1515]
    refine div_le_one_of_le₀ (add_le_add ?_ (hc_le j k)) (zero_le)
    exact mul_le_of_le_one_right (zero_le) (aux_sym_5014 j k)
  · rw [aux_sym_1515, aux_sym_989 j k hj, hc0 j k hj]
    simp
  · by_contra hk
    obtain ⟨hI, hW⟩ := hoff k hk
    apply aux_sym_8036
    rw [aux_sym_1515]
    unfold aux_sym_9583 aux_sym_6792
    simp [hI, hW]

theorem nnreal_lem_41 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : aux_sym_25 h η β r k₀) (x : aux_sym_4585 Φ β r) :
    ((((aux_sym_637 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) • nnrealDef_40 h η β r k₀ x) =
      (aux_sym_3513 β r : ℝ≥0) • auxDef_11121 (β := β) h η k₀ x := by
  have hr := hN.fld_2639
  have h_step_27763 : (0 : ℝ≥0) < 2 * r := by
    have : (0 : ℝ≥0) < r := by exact_mod_cast hr
    positivity
  have hc : (((aux_sym_637 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (zero_le) h_step_27763).ne'
  have hρ : (aux_sym_3513 β r : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold aux_sym_3513; omega)
  funext j k
  simp only [Pi.smul_apply, smul_eq_mul, nnrealDef_40, auxDef_11121, AuxNs1422]
  rw [mul_div_cancel₀ _ hc, mul_div_cancel₀ _ hρ]

end aux_sym_10207.AuxNs200.AuxNs3270
