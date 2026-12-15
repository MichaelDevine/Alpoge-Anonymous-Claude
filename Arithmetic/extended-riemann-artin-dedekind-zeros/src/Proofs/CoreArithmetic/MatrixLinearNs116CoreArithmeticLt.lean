module

public import Proofs.CoreArithmetic.CoreArithmeticNs3248CoreArithmeticNs3722

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ArtinDedekindLSeries.Local2.CoreArithmeticNs3248.MatrixLinearNs116

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.Local2.CoreArithmeticNs3248

variable (S : CoreArithmeticNs3722)

theorem core_arithmetic_lt_lem_72 : 0 < S.P := by
  have := S.prop_fld_1298
  omega

theorem core_arithmetic_lt_lem_248 (j : ℕ) : S.N j = S.P * S.IsSubmoduleIffPred60 j := by
  obtain ⟨r', hr⟩ : ∃ r', S.r = r' + 1 := ⟨S.r - 1, by have := S.prop_fld_2116; omega⟩
  simp only [CoreArithmeticNs3722.N, CoreArithmeticNs3722.IsSubmoduleIffPred60, CoreArithmeticNs3722.Ω, hr, Nat.add_sub_cancel]
  ring

theorem core_arithmetic_eq_lem_19488 (j : ℕ) (hj : j < S.r) : S.N j = S.P * S.P ^ S.υ * S.N (j + 1) := by
  have h : S.r - j = (S.r - (j + 1)) + 1 := by omega
  simp only [CoreArithmeticNs3722.N, h]
  ring

theorem core_arithmetic_eq_lem_10904 : S.N 0 = S.Ω * S.cardSumZmodDef := by
  simp [CoreArithmeticNs3722.N, CoreArithmeticNs3722.cardSumZmodDef]

theorem core_arithmetic_eq_lem_3888 (j : ℕ) (a T : ℤ) : IsCombinatoricsGraphIffPred S.P j a T % S.P = T % S.P := by
  unfold IsCombinatoricsGraphIffPred
  split_ifs
  · have h := (Int.mod_modEq (T + a % S.P) S.P).sub_right (a % S.P)
    simp only [add_sub_cancel_right] at h
    exact h
  · have h := (Int.mod_modEq (a % S.P - T) S.P).sub_left (a % S.P)
    simp only [sub_sub_cancel] at h
    exact h

theorem core_arithmetic_eq_lem_16442 {P q r : ℤ} (hP : 0 < P) (h0 : 0 ≤ r) (h1 : r < P) : (P * q + r) / P = q := by
  rw [add_comm, Int.add_mul_ediv_left _ _ hP.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]

theorem abs_lt_lem_170 (j : ℕ) (a T : ℤ) : (a + TensorLiouvilleStruct26 j * IsCombinatoricsGraphIffPred S.P j a T) / S.P = a / S.P := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast core_arithmetic_lt_lem_72 S
  have ha := Int.emod_def a S.P
  unfold IsCombinatoricsGraphIffPred TensorLiouvilleStruct26
  split_ifs with hj
  · rw [hj.neg_one_pow, one_mul]
    have e : a + ((T + a % S.P) % S.P - a % S.P) = S.P * (a / S.P) + (T + a % S.P) % S.P := by
      linarith
    rw [e, core_arithmetic_eq_lem_16442 hP (Int.emod_nonneg _ hP.ne') (Int.emod_lt_of_pos _ hP)]
  · rw [(Nat.not_even_iff_odd.1 hj).neg_one_pow]
    have e : a + -1 * (a % S.P - (a % S.P - T) % S.P) = S.P * (a / S.P) + (a % S.P - T) % S.P := by
      linarith
    rw [e, core_arithmetic_eq_lem_16442 hP (Int.emod_nonneg _ hP.ne') (Int.emod_lt_of_pos _ hP)]

theorem abs_le_lem_2088 (j : ℕ) (a T : ℤ) : |IsCombinatoricsGraphIffPred S.P j a T| < S.P := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast core_arithmetic_lt_lem_72 S
  unfold IsCombinatoricsGraphIffPred
  rw [abs_lt]
  split_ifs
  · have h1 := Int.emod_nonneg (T + a % S.P) hP.ne'
    have h2 := Int.emod_lt_of_pos (T + a % S.P) hP
    have h3 := Int.emod_nonneg a hP.ne'
    have h4 := Int.emod_lt_of_pos a hP
    constructor <;> linarith
  · have h1 := Int.emod_nonneg (a % S.P - T) hP.ne'
    have h2 := Int.emod_lt_of_pos (a % S.P - T) hP
    have h3 := Int.emod_nonneg a hP.ne'
    have h4 := Int.emod_lt_of_pos a hP
    constructor <;> linarith

variable {S} {D : Type} [Fintype D] [DecidableEq D] (L : CoreArithmeticNs2822 S D)

theorem abs_le_lem_2142 (j : ℕ) (ω : towerBound) (c : D) : |L.T j ω c| ≤ S.Ω := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast core_arithmetic_lt_lem_72 S
  have h_step_hyp_61992 : (1 : ℤ) ≤ S.Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne S.Ω)
  induction j with
  | zero =>
    simp only [CoreArithmeticNs2822.T]
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (ZMod.val_lt (L.IsAbsLePred26 ω c)).le
  | succ j ih =>
    simp only [CoreArithmeticNs2822.T]
    set t := IsCombinatoricsGraphIffPred S.P j (L.IsAbsEqZeroPred22 j ω c) (L.T j ω c)
    have hd : (S.P : ℤ) ∣ L.T j ω c - t := by
      refine Int.dvd_of_emod_eq_zero ?_
      rw [Int.sub_emod, core_arithmetic_eq_lem_3888, sub_self, Int.zero_emod]
    obtain ⟨q, hq⟩ := hd
    rw [hq, Int.mul_ediv_cancel_left _ hP.ne']
    have ht : |t| < S.P := abs_le_lem_2088 S j (L.IsAbsEqZeroPred22 j ω c) (L.T j ω c)
    have h1 : |(S.P : ℤ) * q| ≤ S.Ω + S.P - 1 := by
      rw [← hq]
      have := abs_sub (L.T j ω c) t
      omega
    rw [abs_mul, abs_of_pos hP] at h1
    nlinarith [abs_nonneg q]

theorem card_ne_lem_42 (j : ℕ) (ω : towerBound) : zmodDef_106 S.P (L.X' j ω) = L.δ j ω := by
  have hdvd : S.P ∣ S.N j := ⟨S.IsSubmoduleIffPred60 j, core_arithmetic_lt_lem_248 S j⟩
  funext c
  simp only [zmodDef_106, CoreArithmeticNs2822.X', CoreArithmeticNs2822.δ, CoreArithmeticNs2822.X]
  rw [← ZMod.cast_eq_val, ZMod.cast_add hdvd, ZMod.cast_mul hdvd, ZMod.cast_natCast hdvd,
    ZMod.cast_intCast hdvd, ZMod.natCast_self, zero_mul, add_zero]

theorem core_arithmetic_eq_lem_24506 : IsConvexMeasureEqPred184 (fun ω (j : Fin S.r) => L.H j ω) (fun ω => (L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hV, hA⟩ := h
  funext j c
  simp only [CoreArithmeticNs2822.H, CoreArithmeticNs2822.IsAbsEqZeroPred22, hV, hA]

end ArtinDedekindLSeries.Local2.CoreArithmeticNs3248.MatrixLinearNs116
