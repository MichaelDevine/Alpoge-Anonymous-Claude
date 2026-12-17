module
public import Proofs.Measure.MeasureIntegrableIntegralLe48
public import Proofs.Measure.MeasureEnnreal2

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs38

open aux_sym_9833.AuxNs5789 MeasureTheory Set
open scoped ENNReal

def aux_sym_10931 (B₁ : ℕ) (c μ : ℝ) : ℕ := ((Finset.range (aux_sym_10891 B₁)).filter fun i => c < logFinsetSumDef_7 B₁ μ i).card

def aux_sym_217 (B₁ : ℕ) (c μ : ℝ) : ℕ := max 1 (aux_sym_10931 B₁ c μ)

theorem aux_lt_lem_398 {B₁ : ℕ} {c μ : ℝ} {i : ℕ} (h : i < aux_sym_10931 B₁ c μ) :
    c < logFinsetSumDef_7 B₁ μ i := by
  by_contra hle
  push_neg at hle
  have hsub : (Finset.range (aux_sym_10891 B₁)).filter (fun j => c < logFinsetSumDef_7 B₁ μ j) ⊆
      Finset.range i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_range]
    by_contra hji
    push_neg at hji
    exact absurd (lt_of_lt_of_le hj.2 (aux_lem_4661 B₁ μ hji)) (not_lt.mpr hle)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have h_step_40890 : aux_sym_10931 B₁ c μ ≤ i := hcard
  omega

theorem aux_lt_lem_307 {B₁ : ℕ} {c μ : ℝ} {i : ℕ} (hi : i < aux_sym_10891 B₁)
    (h : c < logFinsetSumDef_7 B₁ μ i) : i < aux_sym_10931 B₁ c μ := by
  have hsub : Finset.range (i + 1) ⊆
      (Finset.range (aux_sym_10891 B₁)).filter (fun j => c < logFinsetSumDef_7 B₁ μ j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, lt_of_lt_of_le h (aux_lem_4661 B₁ μ (by omega))⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have h_step_40890 : i + 1 ≤ aux_sym_10931 B₁ c μ := hcard
  omega

theorem aux_le_lem_8498 {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) {j : ℕ}
    (hj : aux_sym_10931 B₁ c μ ≤ j) : logFinsetSumDef_7 B₁ μ j ≤ c := by
  by_contra hlt
  push_neg at hlt
  rcases lt_or_ge j (aux_sym_10891 B₁) with hjm | hjm
  · have h_step_40890 := aux_lt_lem_307 hjm hlt
    omega
  · have h4 : 4 ≤ aux_sym_10891 B₁ := by unfold aux_sym_10891; omega
    have h_step_39101 : (aux_sym_10891 B₁ : ℝ) / 8 + 2 ≤ j := by
      have a : (4 : ℝ) ≤ aux_sym_10891 B₁ := by exact_mod_cast h4
      have b : (aux_sym_10891 B₁ : ℝ) ≤ j := by exact_mod_cast hjm
      linarith
    rw [aux_eq_zero_lem_151 hμ                  h_step_39101] at hlt
    linarith

theorem aux_lt_lem_359 (B₁ : ℕ) : (0 : ℝ) < aux_sym_10891 B₁ := by
  have h : 0 < aux_sym_10891 B₁ := by unfold aux_sym_10891; omega
  exact_mod_cast h

theorem aux_le_lem_2562 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    μ * aux_sym_10931 B₁ c μ ≤ depth (aux_sym_10891 B₁) c μ + 6 * μ := by
  have hd : 0 ≤ depth (aux_sym_10891 B₁) c μ := ENNReal.toReal_nonneg
  rcases le_or_gt (aux_sym_10931 B₁ c μ) 6 with hk | hk
  · have aux_sym_10106 : (aux_sym_10931 B₁ c μ : ℝ) ≤ 6 := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_left aux_sym_10106 hμ.le
    linarith
  · have h_step_23783 : 6 ≤ aux_sym_10931 B₁ c μ - 1 := by omega
    have hW : c < logFinsetSumDef_7 B₁ μ (aux_sym_10931 B₁ c     μ - 1) := aux_lt_lem_398 (by omega)
    have h_step_30767 : 0 < logFinsetSumDef_7 B₁ μ (aux_sym_10931 B₁  c μ - 1) := lt_of_le_of_lt hc hW
    have h1 : ENNReal.ofReal c < ENNReal.ofReal  (logFinsetSumDef_7 B₁ μ (aux_sym_10931 B₁ c μ - 1)) :=
      (ENNReal.ofReal_lt_ofReal_iff h_step_30767).2 hW
    have h2 := ennreal_le_lem_6 hB₁ hμ h_step_23783
    have hcast : ((aux_sym_10931 B₁ c μ - 1 : ℕ) :     ℝ) = (aux_sym_10931 B₁ c μ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have aux_sym_10106 : (6 : ℝ) ≤ ((aux_sym_10931 B₁ c μ - 1 : ℕ) : ℝ) := by exact_mod_cast h_step_23783
    have aux_sym_6589 : 0 < (((aux_sym_10931 B₁ c μ - 1 : ℕ) : ℝ) - 5) * μ := mul_pos (by linarith) hμ
    have h3 := le_of_ennreal_lem (aux_lt_lem_359                  B₁) aux_sym_6589 (lt_of_lt_of_le h1 h2)
    rw [hcast] at h3
    linarith

theorem aux_le_lem_2570 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    depth (aux_sym_10891 B₁) c μ ≤ μ * aux_sym_217 B₁ c μ := by
  have hL : 1 ≤ aux_sym_217 B₁ c μ := le_max_left _ _
  have hW : logFinsetSumDef_7 B₁ μ (aux_sym_217 B₁ c μ) ≤ c := aux_le_lem_8498 hc hμ (le_max_right _ _)
  by_contra hlt
  push_neg at hlt
  have hL' : (1 : ℝ) ≤ aux_sym_217 B₁ c μ := by exact_mod_cast hL
  have aux_sym_6589 : 0 < (aux_sym_217 B₁ c μ : ℝ) * μ := mul_pos (by linarith) hμ
  have h1 := ennreal_lt_lem (aux_lt_lem_359 B₁) aux_sym_6589 (by linarith)
  have h2 := ennreal_le_lem_23 hB₁ hμ hL
  have h3 : ENNReal.ofReal (logFinsetSumDef_7 B₁ μ (aux_sym_217 B₁ c μ)) ≤ ENNReal.ofReal c :=
    ENNReal.ofReal_le_ofReal hW
  exact lt_irrefl _ (lt_of_lt_of_le h1 (h2.trans h3))

theorem aux_le_lem_824 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    μ * aux_sym_217 B₁ c μ ≤ depth (aux_sym_10891 B₁) c μ + 6 * μ := by
  have hd : 0 ≤ depth (aux_sym_10891 B₁) c μ := ENNReal.toReal_nonneg
  rcases Nat.eq_zero_or_pos (aux_sym_10931 B₁ c μ) with h0 | hpos
  · have hl : aux_sym_217 B₁ c μ = 1 := by simp [aux_sym_217, h0]
    rw [hl]
    push_cast
    linarith
  · have hl : aux_sym_217 B₁ c μ = aux_sym_10931 B₁ c μ := by
      unfold aux_sym_217
      exact max_eq_right hpos
    rw [hl]
    exact aux_le_lem_2562 hB₁ hc hμ

theorem aux_lem_28625 (B₁ : ℕ) (c : ℝ) : Antitone fun μ : ℝ => aux_sym_217 B₁ c μ := by
  intro μ μ' h
  show max 1 (aux_sym_10931 B₁ c μ') ≤ max 1 (aux_sym_10931 B₁ c μ)
  apply max_le_max le_rfl
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_lt_of_le hi.2 (aux_lem_14786 B₁ i h)⟩

theorem aux_eq_lem_11391 {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : (aux_sym_10891 B₁ : ℝ) / 3 ≤ μ) :
    aux_sym_217 B₁ c μ = 1 := by
  have h0 : aux_sym_10931 B₁ c μ = 0 := by
    unfold aux_sym_10931
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    rw [aux_eq_zero_lem_664 hμ i]
    exact not_lt.mpr hc
  simp [aux_sym_217, h0]

theorem aux_sym_10940 {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    (aux_sym_217 B₁ c μ : ℝ) ≤ (aux_sym_10891 B₁ : ℝ) / 8 + 3 := by
  have hsub : (Finset.range (aux_sym_10891 B₁)).filter (fun i => c < logFinsetSumDef_7 B₁ μ i) ⊆
      Finset.range ((B₁ + 6) / 2) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_range]
    have h_step_38824 : (i : ℝ) < (aux_sym_10891 B₁ : ℝ) / 8 + 2 := by
      by_contra aux_sym_1561
      push_neg at aux_sym_1561
      have h0 := aux_eq_zero_lem_151 hμ aux_sym_1561
      rw [h0] at hi
      linarith [hi.2]
    have hw : (aux_sym_10891 B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by unfold aux_sym_10891; push_cast; ring
    rw [hw] at h_step_38824
    have h2 : (2 * (i : ℝ)) < (B₁ : ℝ) + 5 := by linarith
    have h2' : 2 * i < B₁ + 5 := by exact_mod_cast h2
    omega
  have h_step_45713 : aux_sym_10931 B₁ c μ ≤ (B₁ + 6) / 2 := by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    exact hcard
  have h_step_21305 : aux_sym_217 B₁ c μ ≤ (B₁ + 6) / 2 := by
    unfold aux_sym_217
    exact max_le (by omega) h_step_45713
  have h1 : (((B₁ + 6) / 2 : ℕ) : ℝ) ≤ ((B₁ + 6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := Nat.cast_div_le
  have h2 : (aux_sym_217 B₁ c μ : ℝ) ≤ (((B₁ + 6) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr h_step_21305
  have hw : (aux_sym_10891 B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by unfold aux_sym_10891; push_cast; ring
  rw [hw]
  have h_step_48525 : ((B₁ + 6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = ((B₁ : ℝ) + 6) / 2 := by push_cast; ring
  linarith

end aux_sym_9833.AuxNs38
