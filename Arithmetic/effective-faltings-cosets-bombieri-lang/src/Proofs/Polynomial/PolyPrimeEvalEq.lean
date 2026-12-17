module
public import Proofs.Polynomial.PolyPrimeComputable

public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019 Polynomial aux_sym_5167.AuxNs3164

namespace AuxNs1461

private theorem aux_eq_lem_11719 {x : ℝ} (hx : 0 < x) (d : ℕ) (ε : ℝ) :
    x ^ d = x ^ ((d : ℝ) - 1 - ε) * x ^ (1 + ε) := by
  rw [← Real.rpow_add hx, ← Real.rpow_natCast]
  congr 1
  ring

end AuxNs1461

open AuxNs1461 in
theorem aux_lem_25728 : AuxNs1461 := by
  intro h_step_27543 h_step_34158 R h_step_7441 f hsep hd H hH S j m hm hfm
  set P : ℝ := ((∏ p ∈ S with p.Prime, p : ℕ) : ℝ) with hP
  set k : ℕ := (f.eval m).natAbs with hk
  set x : ℝ := |(m : ℝ)|
  set δ : ℝ := 1 / ((j : ℝ) + 1)
  have h_step_17142 : 0 < k := Int.natAbs_pos.mpr hfm
  have hx : 0 < x := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
  have h_step_53081 : (k : ℝ) = |((f.eval m : ℤ) : ℝ)| := by
    rw [hk, Nat.cast_natAbs, Int.cast_abs]
  have hmul : (finsetProdDef_24 S k : ℝ) * (aux_sym_9553 k : ℝ) ≤
      P * (((f.natDegree + 1) * H : ℕ) * x ^ f.natDegree) := by
    have h1 : ((aux_sym_9553 k * finsetProdDef_24 S k : ℕ) : ℝ) ≤ ((∏ p ∈ S with p.Prime, p) * k : ℕ) :=
      Nat.cast_le.mpr (h_step_27543 S k h_step_17142)
    rw [mul_comm]
    calc (aux_sym_9553 k : ℝ) * finsetProdDef_24 S k ≤ P * k := by rw [hP]; exact_mod_cast h1
      _ ≤ P * (((f.natDegree + 1) * H : ℕ) * x ^      f.natDegree) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [h_step_53081]; exact h_step_34158 f H hH m hm
  have hb : 0 < x ^ ((f.natDegree : ℝ) - 1 - δ) := Real.rpow_pos_of_pos hx _
  have hRb := h_step_7441 f hsep hd H hH j m hm hfm
  have hs : (0 : ℝ) ≤ finsetProdDef_24 S k := by positivity
  have key : (finsetProdDef_24 S k : ℝ) * x ^ ((f.natDegree : ℝ) - 1 - δ) ≤
      (P * (auxDef_10924 R f.natDegree H j : ℕ) * x ^ (1 + δ)) *
        x ^ ((f.natDegree : ℝ) - 1 - δ) := by
    calc (finsetProdDef_24 S k : ℝ) * x ^ ((f.natDegree : ℝ) - 1 - δ)
        ≤ (finsetProdDef_24 S k : ℝ) * ((R f.natDegree H j : ℝ) * (aux_sym_9553 k : ℝ)) :=
          mul_le_mul_of_nonneg_left hRb hs
      _ = (R f.natDegree H j : ℝ) * ((finsetProdDef_24 S k : ℝ) * (aux_sym_9553 k : ℝ)) := by ring
      _ ≤ (R f.natDegree H j : ℝ) * (P * (((f.natDegree + 1) * H : ℕ) * x ^ f.natDegree)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (P * (auxDef_10924 R f.natDegree H j : ℕ) * x ^ (1 + δ)) *
            x ^ ((f.natDegree : ℝ) - 1 - δ) := by
          rw [aux_eq_lem_11719 hx f.natDegree δ, auxDef_10924]
          push_cast
          ring
  exact le_of_mul_le_mul_right key hb

end aux_sym_5167.AuxNs3164.AuxNs3439
