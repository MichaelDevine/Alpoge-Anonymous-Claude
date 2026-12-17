module

public import Proofs.General.LogNnrealDefs3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259

open aux_sym_9833

theorem log_le_lem_211 {ce c : ℕ} {B x : ℝ} {sc : AuxStruct286} {h : ℝ} (hs : AuxNs4777.LogStruct9 ce c B x sc h) (hx : 0 < x) :
    c * Real.log (h * sc.T) ≤ B * Real.log x := by
  have hT : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.aux_sym_5686
  have hh : 0 < h := lt_of_lt_of_le (pow_pos hT c) hs.fld_2143
  have hpos : 0 < (h * sc.T) ^ c := pow_pos (mul_pos hh hT) c
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.aux_sym_7409
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have h_step_5984 : sc.lo ≤ sc.Y := le_trans (sc.aux_sym_7862 P hP).1 (sc.aux_sym_7862 P hP).2
  rw [← Real.log_pow]
  exact le_trans (Real.log_le_log hpos (le_trans hs.aux_sym_4805 h_step_5984)) hs.log_fld_51

end aux_sym_10207.AuxNs259
