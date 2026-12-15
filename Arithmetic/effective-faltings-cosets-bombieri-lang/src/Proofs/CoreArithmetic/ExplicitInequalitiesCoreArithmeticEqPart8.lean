module
public import Proofs.LinearRecurrence.ExplicitInequalitiesSeparableCoeffNatPart2

public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries Polynomial Arithmetic2.CoreArithmeticNs1844

namespace CoreArithmeticNs776

private theorem core_arithmetic_eq_lem_18138 {x : ℝ} (hx : 0 < x) (d : ℕ) (ε : ℝ) :
    x ^ d = x ^ ((d : ℝ) - 1 - ε) * x ^ (1 + ε) := by
  rw [← Real.rpow_add hx, ← Real.rpow_natCast]
  congr 1
  ring

end CoreArithmeticNs776

open CoreArithmeticNs776 in
theorem core_arithmetic_eq_lem_19850 : CoreArithmeticNs776 := by
  intro h_step_hyp_31214 h_step_hyp_38680 R h_step_hyp_8452 f hsep hd H hH S j m hm hfm
  set P : ℝ := ((∏ p ∈ S with p.Prime, p : ℕ) : ℝ) with hP
  set k : ℕ := (f.eval m).natAbs with hk
  set x : ℝ := |(m : ℝ)|
  set δ : ℝ := 1 / ((j : ℝ) + 1)
  have h_lt_hyp_660 : 0 < k := Int.natAbs_pos.mpr hfm
  have hx : 0 < x := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
  have h_le_hyp_14672 : (k : ℝ) = |((f.eval m : ℤ) : ℝ)| := by
    rw [hk, Nat.cast_natAbs, Int.cast_abs]
  have hmul : (primeProdDef_10 S k : ℝ) * (naturalRadical k : ℝ) ≤
      P * (((f.natDegree + 1) * H : ℕ) * x ^ f.natDegree) := by
    have h1 : ((naturalRadical k * primeProdDef_10 S k : ℕ) : ℝ) ≤ ((∏ p ∈ S with p.Prime, p) * k : ℕ) :=
      Nat.cast_le.mpr (h_step_hyp_31214 S k h_lt_hyp_660)
    rw [mul_comm]
    calc (naturalRadical k : ℝ) * primeProdDef_10 S k ≤ P * k := by rw [hP]; exact_mod_cast h1
      _ ≤ P * (((f.natDegree + 1) * H : ℕ) * x ^      f.natDegree) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [h_le_hyp_14672]; exact h_step_hyp_38680 f H hH m hm
  have hb : 0 < x ^ ((f.natDegree : ℝ) - 1 - δ) := Real.rpow_pos_of_pos hx _
  have hRb := h_step_hyp_8452 f hsep hd H hH j m hm hfm
  have hs : (0 : ℝ) ≤ primeProdDef_10 S k := by positivity
  have key : (primeProdDef_10 S k : ℝ) * x ^ ((f.natDegree : ℝ) - 1 - δ) ≤
      (P * (coreArithmeticDef_2276 R f.natDegree H j : ℕ) * x ^ (1 + δ)) *
        x ^ ((f.natDegree : ℝ) - 1 - δ) := by
    calc (primeProdDef_10 S k : ℝ) * x ^ ((f.natDegree : ℝ) - 1 - δ)
        ≤ (primeProdDef_10 S k : ℝ) * ((R f.natDegree H j : ℝ) * (naturalRadical k : ℝ)) :=
          mul_le_mul_of_nonneg_left hRb hs
      _ = (R f.natDegree H j : ℝ) * ((primeProdDef_10 S k : ℝ) * (naturalRadical k : ℝ)) := by ring
      _ ≤ (R f.natDegree H j : ℝ) * (P * (((f.natDegree + 1) * H : ℕ) * x ^ f.natDegree)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (P * (coreArithmeticDef_2276 R f.natDegree H j : ℕ) * x ^ (1 + δ)) *
            x ^ ((f.natDegree : ℝ) - 1 - δ) := by
          rw [core_arithmetic_eq_lem_18138 hx f.natDegree δ, coreArithmeticDef_2276]
          push_cast
          ring
  exact le_of_mul_le_mul_right key hb

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
