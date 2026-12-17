module

public import Proofs.Measure.MeasureLogNnrealDefs
public import Proofs.Measure.MeasureZmodDistLe20
public import Proofs.Measure.MeasureZmodDistLe56
public import Proofs.Measure.MeasureDistLogLe2
public import Proofs.General.LogNnrealLe6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.MeasureZmodNs32

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {aux_sym_8744 : aux_sym_6503} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace MeasureZmodNs119

theorem zmod_eq_lem_131 {Q : ℕ} (y : ZMod q) :
    ((((-1 - y).val : ℤ)) : ZMod Q) = (q : ZMod Q) - 1 - (((y.val : ℤ)) : ZMod Q) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hm1 : ((-1 : ZMod q)).val = q - 1 := by
    have e : (-1 : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
      rw [Nat.cast_sub hq, ZMod.natCast_self]
      ring
    rw [e, ZMod.val_cast_of_lt (by omega)]
  have h := ZMod.val_add y (-1 - y)
  rw [show y + (-1 - y) = -1 by ring, hm1] at h
  have hy := ZMod.val_lt y
  have hz := ZMod.val_lt (-1 - y)
  have hsum : (-1 - y).val + y.val + 1 = q := by
    by_cases hs : y.val + (-1 - y).val < q
    · rw [Nat.mod_eq_of_lt hs] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
  have hc := congrArg (Nat.cast : ℕ → ZMod Q) hsum
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hc
  rw [Int.cast_natCast, Int.cast_natCast]
  linear_combination hc

end MeasureZmodNs119

theorem dist_le_of_zmod_log_lem_16 (hT : aux_sym_7357.auxDef_12108 sc) {a : ℕ → ℝ → ℝ≥0} {Q : ℕ} [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : w.AuxNs3805 sc Q a) {ζ : ZmodDistLogStruct2 w sc q a} (hζ : aux_sym_7357.ZmodNnrealStruct ζ)
    {Y : aux_sym_1797 → ZMod q} (hY : AuxNs2909 Y) :
    dist (ζ.Y fun o => -1 - Y o) (ζ.Y Y) ≤ 2 / sc.T + 100 * sc.e := by
  classical
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have h_step_21935 : Real.log Q ≤ sc.T / 2 := by
    have h1 := LogNnrealNs4.aux_le_lem_3718 hT
    have h0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786 _
    linarith
  obtain ⟨B, hB, aux_sym_2192⟩ := aux_lem_9289 (ZMod Q) hY.1
  obtain ⟨h_step_29655, h_step_9149⟩ := Indep.aux_sym_4519 hY aux_sym_2192.symm fun _ : ZMod Q => Equiv.subLeft (-1 : ZMod q)
  obtain ⟨Y', h_step_45242⟩ : ∃ Y' : aux_sym_1797 → ZMod q, Y' = fun o => -1 - Y o := ⟨_, rfl⟩
  have h_step_3283 : AuxNs2909 Y' := by rw [h_step_45242]; exact h_step_29655
  have h_step_40180 : Indep Y' B := by rw [h_step_45242]; exact h_step_9149
  obtain ⟨h_step_11954, h_step_29672⟩ := Indep.aux_sym_4519 hB aux_sym_2192 fun _ : ZMod q => Equiv.subLeft (1 - (q : ZMod Q))
  obtain ⟨B', h_step_9051⟩ : ∃ B' : aux_sym_1797 → ZMod Q, B' = fun o => 1 - (q : ZMod Q) - B o := ⟨_, rfl⟩
  have h_step_35497 : AuxNs2909 B' := by rw [h_step_9051]; exact h_step_11954
  have h_step_9638 : Indep B' Y := by rw [h_step_9051]; exact h_step_29672
  obtain ⟨h_step_22935, -⟩ := Indep.aux_sym_4519 h_step_35497 h_step_9638 fun y : ZMod q => Equiv.addRight (((y.val : ℤ)) : ZMod Q)
  have h_step_29767 : AuxNs2909 (aux_sym_76 B' (aux_sym_1850 Y)) := h_step_22935
  have h_step_14995 : AuxNs2909 (aux_sym_352 B' Y) := aux_sym_3104.2 ⟨h_step_35497, hY, h_step_9638⟩
  have h_step_17060 : AuxNs2909 (aux_sym_352 B Y') := aux_sym_3104.2 ⟨hB, h_step_3283, h_step_40180.symm⟩
  have hshift : aux_sym_76 B (aux_sym_1850 Y') = fun o => -(aux_sym_76 B' (aux_sym_1850 Y) o) := by
    rw [h_step_45242, h_step_9051]
    funext o
    simp only [aux_sym_76, aux_sym_1850]
    rw [MeasureZmodNs119.zmod_eq_lem_131]
    ring
  have h_step_39879 : aux_sym_9505 w.A.toAuxStruct53 B' = aux_sym_9505 w.A.toAuxStruct53 B := by
    refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · rw [h_step_9051]
      exact congrArg (fun b => 1 - (q : ZMod Q) - b) h
    · rw [h_step_9051] at h
      simpa only [sub_right_inj] using h
  set aux_sym_10213 := aux_sym_9505 w.A.toAuxStruct53 B with h_step_43326
  have c1 : dist (_J.Y (aux_sym_76 B (aux_sym_1850 Y')) ⊞₂ aux_sym_10213) (ζ.Y Y' ⊞₂ aux_sym_10213) ≤ 1 / sc.T := ζ.cell Q hQ h_step_21935 _J B Y' h_step_17060
  have c2 := ζ.cell Q hQ h_step_21935 _J B' Y h_step_14995
  rw [h_step_39879] at c2
  have aux_sym_10146 := dist_le_of_zmod_log_lem_5 hT h_step_49029 _J h_step_29767
  rw [← hshift] at aux_sym_10146
  have h_step_38829 : dist (_J.Y (aux_sym_76 B (aux_sym_1850 Y')) ⊞₂ aux_sym_10213) (_J.Y (aux_sym_76 B' (aux_sym_1850 Y)) ⊞₂ aux_sym_10213) ≤ 100 * sc.e := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact aux_sym_10146
  have key : dist (ζ.Y Y' ⊞₂ aux_sym_10213) (ζ.Y Y ⊞₂ aux_sym_10213) ≤ 2 / sc.T + 100 * sc.e := by
    have t := dist_triangle4 (ζ.Y Y' ⊞₂ aux_sym_10213) (_J.Y (aux_sym_76 B (aux_sym_1850 Y')) ⊞₂ aux_sym_10213) (_J.Y (aux_sym_76 B' (aux_sym_1850 Y)) ⊞₂ aux_sym_10213)
      (ζ.Y Y ⊞₂ aux_sym_10213)
    rw [dist_comm] at c1
    have h2 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [h2]
    linarith
  have h_step_29542 : auxDef_10189 Y' Y := by
    intro ω ω' h
    rw [h_step_45242]
    exact congrArg (fun y => -1 - y) h
  have fx : aux_sym_34 Y (ζ.Y Y') := AuxNs4868.aux_lem_28815 h_step_29542 (ζ.fix Y' h_step_3283)
  have fx' : aux_sym_34 Y (ζ.Y Y) := ζ.fix Y hY
  have hc := dist_eq_lem_20 (w := w) aux_sym_2192.symm (ζ.mean Y' h_step_3283) (ζ.mean Y hY) fx fx' (aux_sym_9660 hB.1)
  rw [hc, h_step_45242] at key
  exact key

end aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131
