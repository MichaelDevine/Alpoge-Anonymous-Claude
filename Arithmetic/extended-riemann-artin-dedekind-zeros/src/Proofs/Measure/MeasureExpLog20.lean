module
public import Proofs.Finset.ExpLogNnrealLe10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem aux_lem_12938 (hN : aux_sym_25 h η β r k₀) {ω : aux_sym_2427} (hω : ω.AuxNs149 r k₀ (logDef_79 η)) {l : ℕ} (hl : l ≤ aux_sym_637 β r) :
    (aux_sym_9073 h η β r ω l).AuxNs149 r k₀ (logDef_79 η) := by
  have hh := hN.h_pos
  have hr := hN.fld_2639
  have hz : ∀ j k, ω j k = 0 → aux_sym_9073 h η β r ω l j k = 0 := fun j k h0 => by
    rw [AuxNs4322.aux_eq_lem_3713, h0]
    exact AuxNs4322.nnreal_eq_zero_lem_21 hh l k
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => hz j k (hω.2.2.1 j k hj),
    fun j k aux_sym_8036 => hω.2.2.2 j k fun h0 => aux_sym_8036 (hz j k h0)⟩
  · simp only [AuxNs4322.aux_eq_lem_3713]
    exact AuxNs4322.le_of_nnreal_lem_115 hh hr hl _ (hω.1 k hj)
  · rw [AuxNs4322.aux_eq_lem_3713]
    exact AuxNs4322.le_of_nnreal_lem_190 hh hr l _ (hω.2.1 j k)

theorem aux_lem_14648 (hN : aux_sym_25 h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ aux_sym_637 β r) :
    (aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) l).AuxNs149 r k₀ (logDef_79 η) := by
  have hh := hN.h_pos
  have hr := hN.fld_2639
  have hω := AuxNs4322.aux_lem_29277 hN i
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · simp only [aux_sym_8204]
    by_cases h1 : expDef_20 h η β k
    · simp only [ite_eq_left h1, AuxNs4322.nnreal_lem_18]
      exact AuxNs4322.le_of_nnreal_lem_115 hh hr hl _ (hω.1 k hj)
    · by_cases h2 : auxDef_7234 η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j₂ < r
        · simp only [ite_eq_left h3, ite_eq_left (lt_of_le_of_lt hj h3), le_refl]
        · simp only [ite_eq_right h3, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, le_refl]
  · simp only [aux_sym_8204]
    by_cases h1 : expDef_20 h η β k
    · simp only [ite_eq_left h1, AuxNs4322.nnreal_lem_18]
      exact AuxNs4322.le_of_nnreal_lem_190 hh hr l _ (hω.2.1 j k)
    · by_cases h2 : auxDef_7234 η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        split_ifs
        · exact AuxNs4322.aux_le_lem_7440 hN
        · exact zero_le_one
      · simp only [ite_eq_right h1, ite_eq_right h2, zero_le_one]
  · simp only [aux_sym_8204]
    by_cases h1 : expDef_20 h η β k
    · simp only [ite_eq_left h1, AuxNs4322.nnreal_lem_18, hω.2.2.1 j k hj]
      exact AuxNs4322.nnreal_eq_zero_lem_21 hh l k
    · have hj' : ¬j < r := by omega
      simp only [ite_eq_right h1, ite_eq_right hj', ite_self]
  · simp only [aux_sym_8204] at aux_sym_8036
    by_cases h1 : expDef_20 h η β k
    · simp only [ite_eq_left h1, AuxNs4322.nnreal_lem_18] at aux_sym_8036
      refine hω.2.2.2 j k fun h0 => aux_sym_8036 ?_
      rw [h0]
      exact AuxNs4322.nnreal_eq_zero_lem_21 hh l k
    · by_cases h2 : auxDef_7234 η k₀ k
      · exact h2
      · simp only [ite_eq_right h1, ite_eq_right h2] at aux_sym_8036
        exact absurd rfl aux_sym_8036

theorem aux_lem_5028 (hN : aux_sym_25 h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ aux_sym_637 β r) :
    (AuxNs1422 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) l).AuxNs149 r k₀ (logDef_79 η) := by
  have hω := AuxNs4322.aux_lem_29277 hN i
  have hρ : (0 : ℝ≥0) < aux_sym_3513 β r := by
    have := hN.fld_2639
    have h0 : 0 < aux_sym_3513 β r := by unfold aux_sym_3513; omega
    exact_mod_cast h0
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · have hw := hω.1 k hj
    simp only [AuxNs1422, aux_sym_9583, aux_sym_6792]
    by_cases h1 : expDef_20 h η β k
    · simp only [ite_eq_left h1]
      gcongr
    · by_cases h2 : auxDef_7234 η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j₂ < r
        · simp only [ite_eq_left h3, ite_eq_left (lt_of_le_of_lt hj h3), mul_one]
          gcongr
        · simp only [ite_eq_right h3, mul_zero, add_zero, zero_div, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, mul_zero, add_zero, zero_div, le_refl]
  · simp only [AuxNs1422, aux_sym_9583, aux_sym_6792]
    rw [div_le_one hρ]
    by_cases h1 : expDef_20 h η β k
    · simp only [ite_eq_left h1]
      have hw := hω.2.1 j k
      calc _ ≤ ((aux_sym_637 β r - l : ℕ) : ℝ≥0) + r :=
            add_le_add (mul_le_of_le_one_right zero_le hw) (mul_le_of_le_one_right zero_le hw)
        _ ≤ aux_sym_3513 β r := by exact_mod_cast (by unfold aux_sym_3513; omega : aux_sym_637 β r - l + r ≤ aux_sym_3513 β r)
    · by_cases h2 : auxDef_7234 η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j < r
        · simp only [ite_eq_left h3, mul_one]
          exact_mod_cast (by unfold aux_sym_3513; omega : aux_sym_637 β r - l + (2 * r - j) ≤ aux_sym_3513 β r)
        · simp only [ite_eq_right h3, mul_zero, add_zero, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, mul_zero, add_zero, zero_le]
  · simp only [AuxNs1422, aux_sym_9583, aux_sym_6792]
    by_cases h1 : expDef_20 h η β k
    · simp only [ite_eq_left h1, hω.2.2.1 j k hj, mul_zero, add_zero, zero_div]
    · have hj' : ¬j < r := by omega
      simp only [ite_eq_right h1, ite_eq_right hj', ite_self, mul_zero, add_zero, zero_div]
  · by_contra hc
    apply aux_sym_8036
    have hz : AuxNs259.auxDef_13334 r η k₀ i j k = 0 := by
      by_contra h0
      exact hc (hω.2.2.2 j k h0)
    have hW : ¬auxDef_7234 η k₀ k := hc
    simp only [AuxNs1422, aux_sym_9583, aux_sym_6792, hz, ite_eq_right hW, mul_zero, add_zero, zero_div, ite_self]

theorem aux_lem_16824 (hN : aux_sym_25 h η β r k₀) {l : ℕ} (hl : l ≤ aux_sym_637 β r) : (aux_sym_8100 h η β r l).AuxNs149 r k₀ (logDef_79 η) := by
  have hh := hN.h_pos
  have hr := hN.fld_2639
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hθ := AuxNs4322.aux_le_lem_10565 hN
  refine ⟨fun k ν₁ ν₂ hν => ?_, fun ν k => ?_, fun ν k hν => ?_, fun ν k aux_sym_8036 => ?_⟩
  · simp only [aux_sym_8100]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (ν₁ : ℝ) ≤ ν₂ := by exact_mod_cast hν
      have hb : max 0 (1 - (ν₂ : ℝ) / r) ≤ max 0 (1 - (ν₁ : ℝ) / r) := max_le_max le_rfl (by gcongr)
      linarith [AuxNs4322.aux_le_lem_9154 hh hr hl (aux_sym_8062 h η k) hb]
    · exact le_rfl
  · simp only [aux_sym_8100]
    split_ifs
    · have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
        max_le zero_le_one (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) ν) hr0.le])
      calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
            (by linarith [AuxNs4322.aux_le_lem_8740 (β := β) hh hr l (aux_sym_8062 h η k) (le_max_left 0 _) hb1])
        _ = 1 := Real.toNNReal_one
    · exact zero_le_one
  · simp only [aux_sym_8100]
    split_ifs
    · have hb : max 0 (1 - (ν : ℝ) / r) = 0 :=
        max_eq_left (by rw [sub_nonpos, one_le_div hr0]; exact_mod_cast hν)
      rw [hb, mul_zero, AuxNs4322.aux_eq_zero_lem_2160 l (AuxNs4322.aux_lt_lem_1314 hh k), Real.toNNReal_eq_zero]
      linarith
    · rfl
  · simp only [aux_sym_8100] at aux_sym_8036
    split_ifs at aux_sym_8036 with hk
    · obtain ⟨⟨h0, h1⟩, -⟩ := AuxNs4322.aux_le_lem_9191 hN hk
      exact ⟨le_trans hN.fld_2185 h0, h1⟩
    · exact absurd rfl aux_sym_8036

theorem sum_eq_lem_232 (hN : aux_sym_25 h η β r k₀) (ω : aux_sym_2427) (j : ℕ) (k : ℤ) :
    ∑ l : Fin (aux_sym_637 β r + 1), (aux_sym_9073 h η β r ω l j k : ℝ) = ∑ l : Fin (aux_sym_637 β r + 1), (nnrealDef_89 β r l : ℝ) * ω j k := by
  have hh := hN.h_pos
  have hr := hN.fld_2639
  have h_step_46597 : ∀ l : Fin (aux_sym_637 β r + 1), (l : ℕ) ≤ aux_sym_637 β r := fun l => by have := l.2; omega
  have e1 : ∀ l : Fin (aux_sym_637 β r + 1),
      (aux_sym_9073 h η β r ω l j k : ℝ) = auxDef_8924 h β r (ω j k) (r * ω j k) l (aux_sym_8062 h η k) := fun l => by
    rw [AuxNs4322.aux_eq_lem_3713, Real.coe_toNNReal _ (AuxNs4322.aux_le_lem_5046 hh hr (h_step_46597 l) _ (NNReal.coe_nonneg _))]
  have e2 : ∀ l : Fin (aux_sym_637 β r + 1),
      ((nnrealDef_89 β r l : ℝ≥0) : ℝ) * ω j k = ((aux_sym_637 β r : ℝ) - (l : ℕ) + r) / aux_sym_3513 β r * ω j k := fun l => by
    have hc : ((aux_sym_637 β r - (l : ℕ) + r : ℕ) : ℝ) = (aux_sym_637 β r : ℝ) - (l : ℕ) + r := by
      rw [Nat.cast_add, Nat.cast_sub (h_step_46597 l)]
    rw [nnrealDef_89, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, hc]
  rw [Finset.sum_congr rfl fun l _ => e1 l, Finset.sum_congr rfl fun l _ => e2 l]
  exact AuxNs4322.sum_lem_164 hh hr _ _

theorem aux_eq_lem_7022 (hN : aux_sym_25 h η β r k₀) {ω : aux_sym_2427} (hω : ∀ j k, ω j k ≤ 1) {i : ℕ}
    (heq : ∀ j k, AuxNs259.expDef_28 η β k → ω j k = AuxNs259.aux_sym_165 r i j k) {l : ℕ} (hl : l ≤ aux_sym_637 β r) (j : ℕ) (k : ℤ) :
    Real.toNNReal ((aux_sym_9073 h η β r ω l j k : ℝ) - auxDef_7852 β r) = aux_sym_8100 h η β r l (i + j) k ∧
      Real.toNNReal ((aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) l j k : ℝ) - auxDef_7852 β r) = aux_sym_8100 h η β r l (i + j) k := by
  have hh := hN.h_pos
  have hr := hN.fld_2639
  have hθ := AuxNs4322.aux_le_lem_10565 hN
  by_cases hk : expDef_20 h η β k
  · obtain ⟨⟨h0, h1⟩, h_step_3053⟩ := AuxNs4322.aux_le_lem_9191 hN hk
    have hom : ((AuxNs259.aux_sym_165 r i j k : ℝ≥0) : ℝ) = max 0 (1 - ((i + j : ℕ) : ℝ) / r) := by
      simp only [AuxNs259.aux_sym_165, Real.coe_toNNReal']
      push_cast
      exact max_comm _ _
    have h_step_5512 : AuxNs259.auxDef_13334 r η k₀ i j k = AuxNs259.aux_sym_165 r i j k := by
      simp only [AuxNs259.auxDef_13334]
      exact ite_eq_left (show 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ from ⟨h0, h1⟩)
    constructor
    · rw [AuxNs4322.aux_eq_lem_3713, Real.coe_toNNReal _ (AuxNs4322.aux_le_lem_5046 hh hr hl _ (NNReal.coe_nonneg _)),
        heq j k h_step_3053, hom]
      simp only [aux_sym_8100, ite_eq_left hk]
    · simp only [aux_sym_8204, ite_eq_left hk, AuxNs4322.nnreal_lem_18]
      rw [Real.coe_toNNReal _ (AuxNs4322.aux_le_lem_5046 hh hr hl _ (NNReal.coe_nonneg _)), h_step_5512, hom]
      simp only [aux_sym_8100, ite_eq_left hk]
  · have hPc : aux_sym_8100 h η β r l (i + j) k = 0 := by simp only [aux_sym_8100, ite_eq_right hk]
    rw [hPc]
    constructor
    · rw [Real.toNNReal_eq_zero, sub_nonpos, AuxNs4322.aux_eq_lem_3713,
        Real.coe_toNNReal _ (AuxNs4322.aux_le_lem_5046          hh hr hl _ (NNReal.coe_nonneg _))]
      exact AuxNs4322.aux_le_lem_10188 hN hk (NNReal.coe_nonneg  _) (by exact_mod_cast hω j k)
    · rw [Real.toNNReal_eq_zero, sub_nonpos]
      simp only [aux_sym_8204, ite_eq_right hk]
      split_ifs
      · rw [Real.coe_toNNReal']
        exact max_le (AuxNs4322.aux_le_lem_9220                 hN) hθ
      · simpa using hθ
      · simpa using hθ

theorem le_of_exp_lem_28 (hN : aux_sym_25 h η β r k₀) {l ν : ℕ} {k : ℤ} (hν : (ν : ℝ) ≤ β * r / 20)
    (hl : (l : ℝ) ≤ β * aux_sym_637 β r / 20) (hk : aux_sym_9400 h * (1 - β / 20) ≤ h * Real.exp (k * η))
    (hk' : aux_sym_8062 h η k ≤ aux_sym_9400 h * (1 + β / 20)) : β / 70 ≤ (aux_sym_8100 h η β r l ν k : ℝ) := by
  have hh := hN.h_pos; have hr := hN.fld_2639; have hβ := hN.fld_2271; have hβ' := hN.fld_1526
  have hη := hN.fld_2681
  have ha := AuxNs4322.aux_lt_lem_1059 hh
  have hρ := AuxNs4322.aux_lt_lem_514 (β := β) hr
  have hD : 0 < 3 * aux_sym_9400 h * (aux_sym_3513 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) hρ
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have h_step_12408 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have h_step_17229 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have h_step_42568 : expDef_20 h η β k :=
    ⟨le_trans (mul_le_mul_of_nonneg_left (by linarith) ha.le) hk,
      le_trans hk' (mul_le_mul_of_nonneg_left (by linarith) ha.le)⟩
  have h_step_1756 : aux_sym_9400 h * (1 - β / 20) ≤ aux_sym_8062 h η k :=
    le_trans hk (by unfold aux_sym_8062; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hh.le)
  have h_step_52667 : (ν : ℝ) / r ≤ β / 20 := by rw [div_le_iff₀ hr0]; linarith
  have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
    max_le zero_le_one (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) ν) hr0.le])
  have h_step_36504 : 1 - β / 20 ≤ max 0 (1 - (ν : ℝ) / r) := le_max_of_le_right (by linarith)
  have h_step_54098 : auxDef_7852 β r * (3 * aux_sym_9400 h * aux_sym_3513 β r) = (2 - β / 2) * aux_sym_637 β r * aux_sym_9400 h := by
    unfold auxDef_7852
    rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt (by linarith))]
    ring
  simp only [aux_sym_8100, ite_eq_left h_step_42568, Real.coe_toNNReal']
  refine le_trans ?_ (le_max_left _ _)
  rw [le_sub_iff_add_le]
  unfold auxDef_8924
  rw [le_div_iff₀ hD]
  generalize max 0 (1 - (ν : ℝ) / r) = b at hb1 h_step_36504 ⊢
  have h_step_45814 : aux_sym_9400 h * (1 - β / 20) ≤ aux_sym_9400 h * b := mul_le_mul_of_nonneg_left h_step_36504 ha.le
  have h_step_21922 : aux_sym_9400 h * b ≤ aux_sym_9400 h := mul_le_of_le_one_right ha.le hb1
  have h_step_36335 := mul_pos ha hβ
  have h_step_19834 : aux_sym_9400 h * (1 - β / 4) ≤
      max 0 (6 * min (aux_sym_9400 h * b) (aux_sym_8062 h η k) - 3 * aux_sym_9400 h * b - 2 * aux_sym_8062 h η k) := by
    refine le_trans ?_ (le_max_right _ _)
    rcases le_total (aux_sym_9400 h * b) (aux_sym_8062 h η k) with hm | hm
    · rw [min_eq_left hm]; linarith
    · rw [min_eq_right hm]; linarith
  generalize max 0 (6 * min (aux_sym_9400 h * b) (aux_sym_8062 h η k) - 3 * aux_sym_9400 h * b - 2 * aux_sym_8062 h η k) = T at h_step_19834 ⊢
  have hs : 0 ≤ (aux_sym_637 β r : ℝ) / 2 - l := by nlinarith [mul_le_mul_of_nonneg_right hβ' h_step_12408]
  have e1 : aux_sym_9400 h * (1 - β / 4) * ((aux_sym_637 β r : ℝ) / 2 - l) ≤ T * ((aux_sym_637 β r : ℝ) / 2 - l) :=
    mul_le_mul_of_nonneg_right h_step_19834 hs
  have e2 : 0 ≤ aux_sym_9400 h * aux_sym_637 β r * (b - (1 - β / 20)) := mul_nonneg (mul_nonneg ha.le h_step_12408) (by linarith)
  have aux_sym_7858 : 0 ≤ aux_sym_9400 h * r * (b - (1 - β / 20)) := mul_nonneg (mul_nonneg ha.le hr0.le) (by linarith)
  have aux_sym_755 : aux_sym_9400 h * l ≤ aux_sym_9400 h * (β * aux_sym_637 β r / 20) := mul_le_mul_of_nonneg_left hl ha.le
  have aux_sym_6595 : 0 ≤ aux_sym_9400 h * β * l := mul_nonneg (mul_nonneg ha.le hβ.le) h_step_17229
  have aux_sym_8197 : aux_sym_9400 h * r * β ≤ aux_sym_9400 h * r * (1 / 20) := mul_le_mul_of_nonneg_left hβ' (mul_nonneg ha.le hr0.le)
  have h_step_33036 : 0 ≤ aux_sym_9400 h * β * aux_sym_637 β r := mul_nonneg (mul_nonneg ha.le hβ.le) h_step_12408
  have aux_sym_8291 : 0 ≤ aux_sym_9400 h * r := mul_nonneg ha.le hr0.le
  have h_step_10896 : (aux_sym_3513 β r : ℝ) = aux_sym_637 β r + 2 * r := by unfold aux_sym_3513; push_cast; ring
  rw [h_step_10896] at h_step_54098 ⊢
  linarith

theorem aux_le_lem_5794 (hN : aux_sym_25 h η β r k₀) (i : ℕ) (l : Fin (aux_sym_637 β r + 1)) (j : ℕ) (k : ℤ) :
    nnrealDef_89 β r l * AuxNs259.auxDef_13334 r η k₀ i j k ≤ AuxNs1422 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) l j k := by
  have hω := AuxNs4322.aux_lem_29277 hN i
  rw [nnrealDef_89, div_mul_eq_mul_div]
  simp only [AuxNs1422, aux_sym_9583, aux_sym_6792]
  refine div_le_div_of_nonneg_right ?_ zero_le
  by_cases h1 : expDef_20 h η β k
  · simp only [ite_eq_left h1, Nat.cast_add, add_mul, le_refl]
  · by_cases h2 : auxDef_7234 η k₀ k
    · simp only [ite_eq_right h1, ite_eq_left h2]
      by_cases hj : j < r
      · simp only [ite_eq_left hj, mul_one]
        calc ((aux_sym_637 β r - (l : ℕ) + r : ℕ) : ℝ≥0) * AuxNs259.auxDef_13334 r η k₀ i j k ≤ ((aux_sym_637 β r - (l : ℕ) + r : ℕ) : ℝ≥0) :=
              mul_le_of_le_one_right zero_le (hω.2.1 j k)
          _ ≤ _ := by
              rw [← Nat.cast_add]
              exact_mod_cast (by omega : aux_sym_637 β r - (l : ℕ) + r ≤ aux_sym_637 β r - (l : ℕ) + (2 * r - j))
      · simp only [ite_eq_right hj, hω.2.2.1 j k (by omega), mul_zero, add_zero, le_refl]
    · have hz : AuxNs259.auxDef_13334 r η k₀ i j k = 0 := by
        by_contra h0
        exact h2 (hω.2.2.2 j k h0)
      simp only [ite_eq_right h1, ite_eq_right h2, hz, mul_zero, add_zero, le_refl]

end aux_sym_10207.AuxNs200

