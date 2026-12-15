module

public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130

open AnalyticZeroFree

theorem log_le_lem_418 {ce c : ℕ} {B x : ℝ} {sc : CoreArithmeticNs3364} {h : ℝ} (hs : ConvexMeasureNs1532.LogStruct46 ce c B x sc h) (hx : 0 < x) :
    c * Real.log (h * sc.T) ≤ B * Real.log x := by
  have hT : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.artin_galois_le_lem_1846
  have hh : 0 < h := lt_of_lt_of_le (pow_pos hT c) hs.prop_fld_1688
  have hpos : 0 < (h * sc.T) ^ c := pow_pos (mul_pos hh hT) c
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have h_eq_hyp_1020 : sc.lo ≤ sc.Y := le_trans (sc.computable_exists_lem_38 P hP).1 (sc.computable_exists_lem_38 P hP).2
  rw [← Real.log_pow]
  exact le_trans (Real.log_le_log hpos (le_trans hs.convex_measure_le_lem_1784 h_eq_hyp_1020)) hs.log_le_fld_68

end ArtinDedekindLSeries.CoreArithmeticNs130
