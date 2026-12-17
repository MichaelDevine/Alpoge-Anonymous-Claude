module
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasurableMeasureIntegrableEq50

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs1981

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

section aux_sym_6440

variable {L : Type*} [aux_sym_7861 L]

theorem i_sup_eq_lem_21 (x y : aux_sym_6440 L) (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ))
    (hy : ∀ a, y.step a = y.step (⌈a⌉ : ℤ)) (c : ℝ) :
    (⨆ a, x.step a ⊓ y.step (c - a)) = ⨆ a, x.step a ⊓ y.step ((⌈c⌉ : ℤ) - a) := by
  apply le_antisymm
  · refine iSup_le fun a => le_iSup_of_le ((⌈a⌉ : ℤ) : ℝ) ?_
    rw [hx a]
    refine inf_le_inf_left _ ?_
    have h1 : y.step (c - a) ≤ y.step (c - (⌈a⌉ : ℤ)) := y.anti (by linarith [Int.le_ceil a])
    have h2 : y.step (c - (⌈a⌉ : ℤ)) = y.step ((⌈c⌉ : ℤ) - (⌈a⌉ : ℤ)) := by
      rw [hy (c - (⌈a⌉ : ℤ)), Int.ceil_sub_intCast]
      push_cast
      rfl
    exact h1.trans h2.le
  · exact iSup_le fun a => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [Int.le_ceil c])))

theorem aux_lem_3057 (x y : aux_sym_6440 L) (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ))
    (hy : ∀ a, y.step a = y.step (⌈a⌉ : ℤ)) (c : ℝ) : (x ⊞₂ y).step c = (x ⊞₂ y).step (⌈c⌉ : ℤ) := by
  apply le_antisymm
  · rw [aux_sym_6440.aux_lem_27740 x y ((⌈c⌉ : ℤ) : ℝ)]
    refine le_iInf₂ fun c'' aux_sym_1661 => ?_
    rcases lt_or_ge c'' c with h | h
    · rw [aux_sym_6440.aux_lem_27740]
      exact iInf₂_le c'' h
    · have hc1 : ((⌈c⌉ : ℤ) : ℝ) < c + 1 := Int.ceil_lt_add_one c
      have aux_sym_1661 : (c'' : ℝ) < (⌈c⌉ : ℤ) := aux_sym_1661
      set c' : ℝ := (c + (((⌈c⌉ : ℤ) : ℝ) - 1)) / 2 with h_step_7631
      have h_step_33861 : c' < c := by rw [h_step_7631]; linarith
      have e1 : ⌈c'⌉ = ⌈c⌉ := by
        rw [Int.ceil_eq_iff]
        constructor
        · rw [h_step_7631]; linarith
        · rw [h_step_7631]; linarith [Int.le_ceil c]
      have e2 : ⌈c''⌉ = ⌈c⌉ := by
        rw [Int.ceil_eq_iff]
        exact ⟨by linarith, aux_sym_1661.le⟩
      have f1 := i_sup_eq_lem_21 x y hx hy c''
      have f2 := i_sup_eq_lem_21 x y hx hy c'
      rw [e2] at f1
      rw [e1] at f2
      rw [f1, ← f2, aux_sym_6440.aux_lem_27740]
      exact iInf₂_le c' h_step_33861
  · exact (x ⊞₂ y).anti (Int.le_ceil c)

end aux_sym_6440

variable {K : Type} [Field K] {M : aux_sym_3844 K}

theorem aux_lem_19965 {x y : M.F} {R R' : ℕ} (hx : aux_sym_10033.AuxNs2652 x R) (hy : aux_sym_10033.AuxNs2652 y R') :
    aux_sym_10033.AuxNs2652 (x ⊞₂ y) (R + R') := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, h_step_40754⟩ := hy
  refine ⟨aux_lem_3057 x y hx1 hy1, ?_, ?_⟩
  · apply le_antisymm le_top
    rw [aux_sym_6440.aux_lem_27740]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-(R : ℝ)) ?_
    have aux_sym_1661 : c' < -((R + R' : ℕ) : ℝ) := hc'
    push_cast at aux_sym_1661
    rw [hx2]
    refine le_inf le_rfl ?_
    rw [← hy2]
    exact y.anti (by linarith)
  · apply le_antisymm _ bot_le
    rw [aux_sym_6440.aux_lem_27740]
    have hlt : ((R + R' : ℕ) : ℝ) + 1 / 2 < ((R + R' : ℕ) : ℝ) + 1 := by linarith
    have hmem : ((R + R' : ℕ) : ℝ) + 1 / 2 ∈ Set.Iio (((R + R' : ℕ) : ℝ) + 1) := hlt
    refine (iInf₂_le _ hmem).trans ?_
    refine iSup_le fun a => ?_
    push_cast
    rcases le_or_gt a R with ha | ha
    · refine inf_le_right.trans ?_
      rw [hy1]
      have h_step_28252 : (R' : ℤ) < ⌈(R : ℝ) + R' + 1 / 2 - a⌉ := by
        rw [Int.lt_ceil]
        push_cast
        linarith
      rw [← h_step_40754]
      refine y.anti ?_
      have : ((R' : ℤ) + 1 : ℤ) ≤ ⌈(R : ℝ) + R' + 1 / 2 - a⌉ := h_step_28252
      exact_mod_cast this
    · refine inf_le_left.trans ?_
      rw [hx1]
      have h_step_28252 : (R : ℤ) < ⌈a⌉ := by
        rw [Int.lt_ceil]
        exact_mod_cast ha
      rw [← hx3]
      refine x.anti ?_
      have : ((R : ℤ) + 1 : ℤ) ≤ ⌈a⌉ := h_step_28252
      exact_mod_cast this

end aux_sym_10207.AuxNs1981
