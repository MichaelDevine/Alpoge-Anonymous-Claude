module
public import Proofs.Measure.MeasureLogNnrealDefs
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.ZMod.ZmodExpLogLe
public import Proofs.ZMod.ZmodLogSqrtLe
public import Proofs.Measure.MeasureZmodDistLe3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {aux_sym_8744 : aux_sym_6503} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem dist_le_of_zmod_lem_9 (H : AuxStruct10 w sc aux_sym_8744 q q' p g g' top lam)
    {h_step_50171 : ZmodDistLogStruct2 w sc q p} {h_step_47783 : ZmodDistLogStruct2 w sc q' ((1 - lam) • g')} {h_step_41490 : ZmodDistLogStruct2 w sc q ((1 - lam) • g)}
    (h_step_35904 : aux_sym_7357.ZmodNnrealStruct h_step_50171) (h_step_8702 : aux_sym_7357.ZmodNnrealStruct h_step_47783) (h_step_1747 : aux_sym_7357.ZmodNnrealStruct h_step_41490)
    {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    dist (h_step_50171.Y Z ⊞₂ lam • aux_sym_9505 w.A.toAuxStruct53 X') (h_step_47783.Y X' ⊞₂ h_step_41490.Y Z) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hT := H.aux_sym_4140
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  set x := sc.T ^ (1 / 2000 : ℝ) with hx
  have hxs : x ≤ s := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hx0 : 0 ≤ x := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_8625 : 1 ≤ Real.log sc.T := by
    have he : Real.exp 1 ≤ sc.T := by linarith [Real.exp_one_lt_d9, sc.aux_sym_5686]
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hx1 : x + 1 ≤ s := by linarith [H.aux_sym_7415]
  set Q : ℕ := ⌈Real.exp x⌉₊ with h_step_49587
  have h_step_18664 : 0 < Q := Nat.ceil_pos.mpr (Real.exp_pos x)
  haveI : NeZero Q := ⟨h_step_18664.ne'⟩
  have h_step_8187 : Real.exp x ≤ (Q : ℝ) := Nat.le_ceil _
  have h_step_21208 : (Q : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  have h_step_18382 : x ≤ Real.log Q :=
    calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ Real.log Q := Real.log_le_log (Real.exp_pos x) h_step_8187
  have h_step_6071 : Real.log Q ≤ s := by
    have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast h_step_18664
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx0
    have h3 : (Q : ℝ) ≤ Real.exp (x + 1) := by
      rw [Real.exp_add]
      nlinarith
    have h4 : Real.log Q ≤ x + 1 := by
      have h5 := Real.log_le_log h_step_17208 h3
      rwa [Real.log_exp] at h5
    linarith
  obtain ⟨J⟩ := (H.aux_sym_8401 top H.aux_sym_3831.2.2.2 H.tiles.2.2.2 fun _ _ => le_rfl).1 Q h_step_18382 h_step_6071
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.aux_sym_7409
    rw [h] at h1
    simp at h1
  have hw := sc.aux_sym_7862 P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
  have h_step_40752 : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
  have h_step_8739 : ∀ b : ℕ → ℝ → ℝ≥0, (∀ m, Measurable (b m)) → (∀ m μ, b m μ ≤ top m μ) →
      integralNnrealFinsetDef sc.n b b ≤ s := by
    intro b aux_sym_4348 hbt
    calc integralNnrealFinsetDef sc.n b b ≤ sc.n * Real.log sc.Y :=
          log_le_of_measurable_nnreal_lem_2 aux_sym_4348 (fun m μ => (hbt m μ).trans (J.le_one m μ)) h_step_40752 fun m μ h => by
            have h' : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hbt m μ).trans h0.le) zero_le)
            obtain ⟨h1, h2⟩ := J.supp m μ h'
            exact ⟨h1, h2.trans_le (hw.1.trans hw.2)⟩
      _ ≤ s := hT.2.1
  have hft : ∀ m μ, (1 - lam) * g' m μ ≤ top m μ := fun m μ => le_trans le_add_self (H.le_top m μ)
  have hgp := h_step_8739 p H.aux_sym_3831.1.1 fun m μ => le_trans le_self_add (H.le_top m μ)
  have hgf := h_step_8739 ((1 - lam) • g') (fun m => (H.aux_sym_3831.2.2.1.1 m).const_smul (1 - lam)) fun m μ => hft m μ
  have hgh := h_step_8739 ((1 - lam) • g) (fun m => (H.aux_sym_3831.2.1.1 m).const_smul (1 - lam)) fun m μ =>
    le_trans (mul_le_mul_of_nonneg_left (H.aux_sym_1786 m μ) zero_le) (hft m μ)
  have hcell : ∀ {b : ℕ → ℝ → ℝ≥0} {q₀ : ℕ} [NeZero q₀] (ζ : ZmodDistLogStruct2 w sc q₀ b), aux_sym_7357.ZmodNnrealStruct ζ →
      integralNnrealFinsetDef sc.n b b ≤ s → ∀ X : aux_sym_1797 → ZMod q₀, AuxNs2909 X → aux_sym_2804 (ζ.Y X) ≤ 2 * s := by
    intro b q₀ _ ζ hζ hg X hX
    have h1 := (abs_le.mp (hζ.aux_sym_9005 X hX)).2
    have h_step_47183 : 1 / sc.T ≤ 1 := (div_le_one aux_sym_4786).2 aux_sym_9572
    have hs1 : 1 ≤ s := Real.one_le_rpow aux_sym_9572 (by norm_num)
    have hn := aux_sym_6881 (ζ.Y X)
    nlinarith
  have aux_sym_5944 : AuxNs2909 Z := AuxNs2909.aux_decl_90 (E := Z) (E' := X') h_step_24688
  have hX' : AuxNs2909 X' := AuxNs2909.snd (E := Z) (E' := X') h_step_24688
  have h_step_30448 : Real.log q' ≤ s := by
    have h_step_27720 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
    have h1 : (q' : ℝ) ≤ q := by nlinarith [H.qq]
    exact (Real.log_le_log h_step_27720 h1).trans (H.aux_sym_1981.trans hxs)
  have hF : aux_sym_2804 (lam • aux_sym_9505 w.A.toAuxStruct53 X') ≤ s := by
    rw [aux_eq_lem_14871]
    have h1 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 X') ≤ √s := aux_sym_9833.le_of_zmod_log_lem_13 w.A.toAuxStruct53 hX' id h_step_30448
    have hs1 : 1 ≤ s := Real.one_le_rpow aux_sym_9572 (by norm_num)
    have h2 : √s ≤ s := by
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ s by linarith)
      have h4 := Real.sqrt_nonneg s
      nlinarith
    have hl : (lam : ℝ) ≤ 1 := by exact_mod_cast H.aux_sym_1290
    have h5 := aux_sym_6881 (aux_sym_9505 w.A.toAuxStruct53 X')
    have aux_sym_10106 := lam.2
    nlinarith
  have hp := hcell h_step_50171 h_step_35904 hgp Z aux_sym_5944
  have hf := hcell h_step_47783 h_step_8702 hgf X' hX'
  have hh := hcell h_step_41490 h_step_1747 hgh Z aux_sym_5944
  have hA := aux_sym_9833.AuxNs1673.aux_le_lem_1798 (h_step_50171.Y Z) (lam • aux_sym_9505 w.A.toAuxStruct53 X')
  have hB := aux_sym_9833.AuxNs1673.aux_le_lem_1798 (h_step_47783.Y X') (h_step_41490.Y Z)
  have hd := aux_sym_9833.dist_le_lem_201 (h_step_50171.Y Z ⊞₂ lam • aux_sym_9505 w.A.toAuxStruct53 X') (h_step_47783.Y X' ⊞₂ h_step_41490.Y Z)
  have hfin : 7 * s ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hsplit : sc.T ^ (1 / 100 : ℝ) = s * sc.T ^ (9 / 1000 : ℝ) := by
      rw [hs, ← Real.rpow_add aux_sym_4786]
      norm_num
    have h_step_42554 : (10 : ℝ) ^ (45 : ℝ) ≤ sc.T ^ (9 / 1000 : ℝ) := by
      have e1 : (10 : ℝ) ^ (45 : ℝ) = ((10 : ℝ) ^ (5000 : ℝ)) ^ (9 / 1000 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      have e2 : (10 : ℝ) ^ (5000 : ℝ) = (10 : ℝ) ^ (5000 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 5000
      rw [e1, e2]
      exact Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    have h_step_13364 : (7 : ℝ) ≤ (10 : ℝ) ^ (45 : ℝ) := by
      have aux_sym_7858 : (10 : ℝ) ^ (45 : ℝ) = (10 : ℝ) ^ (45 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 45
      rw [aux_sym_7858]
      norm_num
    have hs0 : 0 ≤ s := Real.rpow_nonneg aux_sym_4786.le _
    rw [hsplit]
    nlinarith
  linarith

end aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131
