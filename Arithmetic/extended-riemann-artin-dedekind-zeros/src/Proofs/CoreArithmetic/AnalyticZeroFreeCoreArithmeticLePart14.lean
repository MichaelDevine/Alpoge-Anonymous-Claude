module

public import Proofs.CoreArithmetic.AnalyticZeroFreeLogPrimeLe
public import Proofs.ZetaLSeries.AnalyticZeroFreeZetaLseries18

@[expose] public section

namespace AnalyticZeroFree

open Real Filter Topology NumberField

variable (L : Type*) [Field L] [NumberField L]

open scoped Classical in
noncomputable def IsCoreArithmeticLePred6 (x A B : ℝ) (m : ℕ) : ℝ :=
  if m ∈ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊ then (if m ∈ primeAbsDef_8 L then (1 : ℝ) / m else 0) else 0

theorem log_le_lem_72 (x A B : ℝ) (m : ℕ) : 0 ≤ IsCoreArithmeticLePred6 L x A B m := by
  unfold IsCoreArithmeticLePred6
  split_ifs <;> positivity

theorem log_le_lem_1066 {x A B ε M : ℝ} (hx : 1 < x) (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε)
    (hM : 1 ≤ M) (m : ℕ) :
    zetaLseriesDef_18 L ε m - zetaLseriesDef_18 L (M * ε) m ≤
      M * ε * rexp 1 * IsLogPrimeLePred (1 / (A * Real.log x)) m + IsCoreArithmeticLePred6 L x A B m +
        1 / (B * Real.log x) * IsLogPrimeLePred ε m := by
  classical
  have h_step_hyp_15620 : 0 < Real.log x := Real.log_pos hx
  have h1 := mul_nonneg (by positivity : (0 : ℝ) ≤ M * ε * rexp 1)
    (log_le_lem_1056 (1 / (A * Real.log x)) m)
  have h2 := log_le_lem_72 L x A B m
  have h3 := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (B * Real.log x)) (log_le_lem_1056 ε m)
  by_cases hs : m ∈ primeAbsDef_8 L
  swap
  · simp only [zetaLseriesDef_18, hs, ↓reduceIte, sub_zero]
    linarith
  have hp : m.Prime := hs.1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hp.pos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hp.one_lt.le
  have hlm : 0 < Real.log m := Real.log_pos (by exact_mod_cast hp.one_lt)
  simp only [zetaLseriesDef_18, hs, ↓reduceIte]
  have h_le_hyp_2612 : (0 : ℝ) ≤ (m : ℝ) ^ (-(1 + M * ε)) := by positivity
  have h_val_hyp_138 : (m : ℝ) ^ (-(1 + ε)) ≤ 1 / m := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  rcases lt_or_ge (m : ℝ) (x ^ A) with hlt | IsSumExistsPred28
  · have h_log_le_hyp_546 : Real.log m < A * Real.log x := by
      have := Real.log_lt_log hm0 hlt
      rwa [Real.log_rpow (by linarith)] at this
    have e1 : (m : ℝ) ^ (-(1 + ε)) = (m : ℝ) ^ (-1 : ℝ) * (m : ℝ) ^ (-ε) := by
      rw [← Real.rpow_add hm0]
      ring_nf
    have e2 : (m : ℝ) ^ (-(1 + M * ε)) = (m : ℝ) ^ (-1 : ℝ) * (m : ℝ) ^ (-(M * ε)) := by
      rw [← Real.rpow_add hm0]
      ring_nf
    have hb1 : (m : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith)
    have hb2 : 1 - M * ε * Real.log m ≤ (m : ℝ) ^ (-(M * ε)) := by
      rw [Real.rpow_def_of_pos hm0]
      have := Real.add_one_le_exp (Real.log m * -(M * ε))
      nlinarith
    have hpos : 0 ≤ (m : ℝ) ^ (-1 : ℝ) := by positivity
    have hη : (m : ℝ) ^ (-1 : ℝ) ≤ rexp 1 * (m : ℝ) ^ (-(1 + 1 / (A * Real.log x))) := by
      have matrix_linear_eq_lem_9940 : (m : ℝ) ^ (-(1 + 1 / (A * Real.log x))) =
          (m : ℝ) ^ (-1 : ℝ) * rexp (-(Real.log m / (A * Real.log x))) := by
        rw [neg_add, Real.rpow_add hm0, Real.rpow_def_of_pos hm0 (-(1 / (A * Real.log x)))]
        congr 2
        ring
      have hq : Real.log m / (A * Real.log x) ≤ 1 := (div_le_one (by positivity)).mpr h_log_le_hyp_546.le
      have hex : rexp (-1) ≤ rexp (-(Real.log m / (A * Real.log x))) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [matrix_linear_eq_lem_9940]
      calc (m : ℝ) ^ (-1 : ℝ) = rexp 1 * ((m : ℝ) ^ (-1 : ℝ) * rexp (-1)) := by
            rw [mul_left_comm, ← Real.exp_add]
            simp
        _ ≤ rexp 1 * ((m : ℝ) ^ (-1 : ℝ) * rexp (-(Real.log m / (A * Real.log x)))) := by
            gcongr
    have hc : 0 ≤ M * ε * Real.log m := by positivity
    calc (m : ℝ) ^ (-(1 + ε)) - (m : ℝ) ^ (-(1 + M * ε))
        ≤ (m : ℝ) ^ (-1 : ℝ) * (M * ε * Real.log m) := by
          rw [e1, e2]
          nlinarith
      _ ≤ rexp 1 * (m : ℝ) ^ (-(1 + 1 / (A * Real.log x))) * (M * ε * Real.log m) := by
          gcongr
      _ = M * ε * rexp 1 * IsLogPrimeLePred (1 / (A * Real.log x)) m := by
          simp only [IsLogPrimeLePred, hp, ↓reduceIte]
          ring
      _ ≤ _ := by linarith
  · rcases le_or_gt (m : ℝ) (x ^ B) with hle | hgt
    · have hw : IsCoreArithmeticLePred6 L x A B m = 1 / m := by
        simp only [IsCoreArithmeticLePred6, hs, Finset.mem_Icc, Nat.ceil_le.mpr IsSumExistsPred28, Nat.le_floor hle,
          and_self, ↓reduceIte]
      rw [hw]
      linarith
    · have h_log_le_hyp_546 : B * Real.log x < Real.log m := by
        have := Real.log_lt_log (by positivity) hgt
        rwa [Real.log_rpow (by linarith)] at this
      have ht : (m : ℝ) ^ (-(1 + ε)) ≤ 1 / (B * Real.log x) * IsLogPrimeLePred ε m := by
        simp only [IsLogPrimeLePred, hp, ↓reduceIte]
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        have hpos : 0 ≤ (m : ℝ) ^ (-(1 + ε)) := by positivity
        nlinarith
      linarith

end AnalyticZeroFree
