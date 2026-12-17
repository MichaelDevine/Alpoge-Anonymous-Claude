module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistSqrt
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasurableMeasureIntegrableEq41

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem of_log_lem_32 (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : w.AuxNs3805 sc Q a)
    (ζ ζ' : ZmodDistLogStruct2 w sc q a) : aux_sym_7087 ζ.toAuxStruct302 ζ'.toAuxStruct302 (2 / sc.T) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have aux_sym_1417 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have hs := Real.sq_sqrt (le_trans zero_le_one aux_sym_9572)
    have hs0 := Real.sqrt_nonneg sc.T
    nlinarith
  have h_step_50461 : Real.log Q ≤ sc.T / 2 := h_step_49029.trans aux_sym_1417
  intro X hX
  obtain ⟨B, h_step_53770, hBX⟩ := aux_sym_1256.aux_lem_9289 (ZMod Q) hX.1
  have h_step_39383 : AuxNs2909 (aux_sym_352 B X) := aux_sym_3104.2 ⟨h_step_53770, hX, hBX⟩
  have h1 := ζ.cell Q hQ h_step_50461 _J B X h_step_39383
  have h2 := ζ'.cell Q hQ h_step_50461 _J B X h_step_39383
  have hm : (ζ.Y X).aux_sym_181 = 0 := ζ.mean X hX
  have hm' : (ζ'.Y X).aux_sym_181 = 0 := ζ'.mean X hX
  have hmm : (ζ.Y X ⊞₂ ζ'.Y X).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, hm, hm', add_zero]
  have hc := aux_sym_10207.AuxNs204.dist_eq_of_nnreal_lem_9 w.A.toAuxStruct53 hX.1 h_step_53770.1 hBX.symm (aux_lem_17726 (A := w.A) hm)
    (aux_lem_17726 (A := w.A) hm') (aux_lem_17726 (A := w.A) hmm) (ζ.fix X hX) (ζ'.fix X hX) 1
  simp only [one_smul] at hc
  show dist (ζ.Y X) (ζ'.Y X) ≤ 2 / sc.T
  rw [← hc]
  calc dist (ζ.Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) (ζ'.Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B)
      ≤ dist (ζ.Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) (_J.Y (aux_sym_76 B (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) +
        dist (_J.Y (aux_sym_76 B (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) (ζ'.Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) :=
        dist_triangle _ _ _
    _ ≤ 1 / sc.T + 1 / sc.T := add_le_add (by rw [dist_comm]; exact h1) h2
    _ = 2 / sc.T := by ring

end aux_sym_10207.aux_sym_7357
