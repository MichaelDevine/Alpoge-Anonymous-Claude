import Proofs.PolynomialRings.RelativeFormDefsMvpolyPolyPred234

namespace Arithmetic2.RelativeForm
open Arithmetic2.One Arithmetic2.V.WittSubspaceNs66
open AbcStatement (tower)

theorem core_arithmetic_le_lem_428 {d n L : ℕ} (hL : d + 2 ≤ L) :
    abelianHeightsDef_446 d n L + d + 3 ≤ (d + 3).factorial ^ 76 * (n + 2) * L := by
  have linear_recurrence_iff_lem_14 : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
  have fd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  rw [abelianHeightsDef_446, wittSubspaceDef_372, wittSubspaceDef_38]
  generalize (d + 3).factorial = f at linear_recurrence_iff_lem_14 fd
  have h1 : (f ^ 6) ^ 3 + 1 ≤ f ^ 19 := by
    have : 0 < f ^ 18 := by positivity
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring, pow_succ f 18]
    nlinarith [Nat.mul_le_mul_left (f ^ 18) linear_recurrence_iff_lem_14]
  have h2 : 10 ^ 12 * 2 * 15 ≤ f ^ 18 := le_trans (by norm_num) (Nat.pow_le_pow_left linear_recurrence_iff_lem_14 18)
  have h3 : 1 ≤ (f ^ 19) ^ 3 * (n + 2) * L := Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega)
  have h4 : f ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) := by
    have : f ≤ f ^ 18 := Nat.le_self_pow (by norm_num) f
    nlinarith [Nat.mul_le_mul_left (f ^ 18) h3]
  have hk : 10 ^ 12 * ((f ^ 6) ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) ≤
      10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) := by gcongr; omega
  calc _ ≤ 10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) + f := by omega
    _ ≤ 10 ^ 12 * 2 * 15 * ((f ^ 19) ^ 3 * (n + 2) * L) + f := by nlinarith
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) + f := by gcongr
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) * f := by nlinarith
    _ = _ := by ring

theorem core_arithmetic_le_lem_698 (d n L : ℕ) : L < abelianHeightsDef_446 d n L :=
  le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem abs_le_lem_1516 (d n s : ℕ) : ∀ L, L ≤ (fun L => abelianHeightsDef_446 d n L + d + 3)^[s] L := by
  induction s with
  | zero => exact fun L => le_rfl
  | succ s ih =>
    intro L
    rw [Function.iterate_succ_apply]
    exact le_trans (by have := core_arithmetic_le_lem_698 d n L; omega) (ih _)

theorem core_arithmetic_le_lem_4834 (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    (fun L => abelianHeightsDef_446 d n L + d + 3)^[s] L ≤ ((d + 3).factorial ^ 76 * (n + 2)) ^ s * L := by
  induction s with
  | zero => intro L _; simp
  | succ s ih =>
    intro L hL
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    exact (ih _ (by omega)).trans (Nat.mul_le_mul_left _ (core_arithmetic_le_lem_428 hL))

theorem core_arithmetic_le_lem_1532 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296) {d L : ℕ} (hL : d + 2 ≤ L) :
    artinGaloisDef_40 d 3 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ 2 ^ (L + 13) := by
  have h0 : artinGaloisDef_40 d 3 (2 ^ 2 ^ L) ≤ (d + 2 ^ 2 ^ L + 2) ^ (d + 11) ^ (2 * 9 ^ 3) := (witt_subspace_eq_of_mvpoly_poly_lem_350 d).2.1 (9 ^ 3) _
  have val_fld_5668 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have hb : 2 ^ L ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le
  have hd : d + 11 ≤ 2 ^ (d + 4) := by
    have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have hbase : d + 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
    rw [pow_succ]
    omega
  have matrix_linear_eq_lem_5150 : (2 ^ L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3)) ≤ 2 ^ 2 ^ (L + 13) := by
    have h13 : 2 ^ (L + 13) = 2 ^ L * 8192 := by rw [pow_add]; norm_num
    calc _ ≤ 2 ^ (L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3)) := by
          gcongr
          rw [pow_succ]
          have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          omega
      _ = 2 ^ (L + 1 + (d + 4) * (2 * 9 ^ 3)) := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [h13]; norm_num; omega)
  refine h0.trans ?_
  calc _ ≤ (2 ^ (2 ^ L + 1)) ^ (d + 11) ^ (2 * 9 ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (2 ^ L + 1)) ^ (2 ^ (d + 4)) ^ (2 * 9 ^ 3) :=
        Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left hd _)
    _ = 2 ^ ((2 ^ L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3))) := by rw [← pow_mul, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos matrix_linear_eq_lem_5150

theorem matrix_linear_le_lem_1804 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296) (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    mvpolyPolyDef_6 d n s L ≤ 2 ^ 2 ^ 2 ^ ((fun L => abelianHeightsDef_446 d n L + d + 3)^[s] L + s + 13) := by
  induction s with
  | zero =>
    intro L hL
    rw [mvpolyPolyDef_6, Function.iterate_zero_apply, add_zero]
    exact core_arithmetic_le_lem_1532 witt_subspace_eq_of_mvpoly_poly_lem_350 hL
  | succ s ih =>
    intro L hL
    have h₁ := ih (abelianHeightsDef_446 d n L + d + 3) (by omega)
    have h₂ := abs_le_lem_1516 d n s (abelianHeightsDef_446 d n L + d + 3)
    rw [mvpolyPolyDef_6, Function.iterate_succ_apply, show ∀ X, X + (s + 1) + 13 = X + s + 13 + 1 from fun X => by ring]
    generalize (fun L => abelianHeightsDef_446 d n L + d + 3)^[s] (abelianHeightsDef_446 d n L + d + 3) = X at h₁ h₂ ⊢
    generalize mvpolyPolyDef_6 d n s (abelianHeightsDef_446 d n L + d + 3) = F at h₁
    generalize abelianHeightsDef_446 d n L = S at h₂ ⊢
    have hE : S + d + 16 ≤ X + s + 13 := by omega
    generalize X + s + 13 = E at h₁ hE ⊢
    have hS : 2 ^ S < 2 ^ E := Nat.pow_lt_pow_right one_lt_two (by omega)
    have hd : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    have hS1 : 1 ≤ 2 ^ S := Nat.one_le_two_pow
    have hP : (2 ^ S + 1) * d + 2 ≤ 2 ^ E := by
      have h : 2 ^ (S + 1 + d) ≤ 2 ^ E := Nat.pow_le_pow_right two_pos (by omega)
      rw [pow_add, pow_succ] at h
      nlinarith [Nat.mul_le_mul_left (2 ^ S) hd]
    have h_lt_hyp_2162 : E < 2 ^ E := Nat.lt_two_pow_self
    rw [pow_succ 2 E]
    generalize 2 ^ E = G at h₁ hS hP h_lt_hyp_2162 ⊢
    have hb : (2 ^ 2 ^ S + 1) ^ d ≤ 2 ^ ((2 ^ S + 1) * d) := by
      rw [pow_mul]
      refine Nat.pow_le_pow_left ?_ d
      have : 1 ≤ 2 ^ 2 ^ S := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have h_eq_hyp_2758 : (2 ^ S + 1) * d + 2 ≤ 2 ^ G := hP.trans Nat.lt_two_pow_self.le
    have core_arithmetic_prop_lem_2620 : 2 * (2 ^ 2 ^ S + 1) ^ d * F + 2 ≤ 2 ^ 2 ^ (G + 1) := by
      have hpos : 1 ≤ 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ 2 * 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G + 2 := by gcongr
        _ ≤ 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G * 2 ^ 2 := by nlinarith
        _ = 2 ^ ((2 ^ S + 1) * d + 2 + 2 ^ G) := by rw [pow_add, pow_add]; ring
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [pow_succ]; omega)
    calc _ ≤ (2 ^ 2 ^ (G + 1)) ^ 2 ^ 2 ^ S := Nat.pow_le_pow_left core_arithmetic_prop_lem_2620 _
      _ = 2 ^ 2 ^ (G + 1 + 2 ^ S) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

theorem core_arithmetic_eq_lem_12584 : IsPolynomialRingsLePred50 := fun witt_subspace_eq_of_mvpoly_poly_lem_350 d n => by
  have hF := matrix_linear_le_lem_1804 witt_subspace_eq_of_mvpoly_poly_lem_350 d n d (d + n + 2) (by omega)
  have hI := core_arithmetic_le_lem_4834 d n d (d + n + 2) (by omega)
  have hB : ((d + 3).factorial ^ 76 * (n + 2)) ^ d * (d + n + 2) + d + 13 <
      (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) := by
    have linear_recurrence_iff_lem_14 : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
    have fd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
    generalize (d + 3).factorial = g at linear_recurrence_iff_lem_14 fd
    have matrixLinearDef_936 : 0 < g := by omega
    have PolynomialRingsNs498 : 0 < (g ^ 76 * (n + 2)) ^ d := pow_pos (Nat.mul_pos (pow_pos matrixLinearDef_936 _) (by omega)) _
    have gg : 6 * g ≤ g * g := Nat.mul_le_mul_right g linear_recurrence_iff_lem_14
    have mvpolyPolySuppDef_90 : n ≤ g * g * n := Nat.le_mul_of_pos_left n (Nat.mul_pos matrixLinearDef_936 matrixLinearDef_936)
    calc _ ≤ (g ^ 76 * (n + 2)) ^ d * (d + n + 2 + d + 13) := by nlinarith
      _ < (g ^ 76 * (n + 2)) ^ d * (g * g * (n + 2)) := Nat.mul_lt_mul_of_pos_left (by nlinarith) PolynomialRingsNs498
      _ = g ^ (76 * d + 2) * (n + 2) ^ (d + 1) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right matrixLinearDef_936 (by omega))
  generalize (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) = B at hB
  refine ⟨?_, ?_⟩
  · show 2 * mvpolyPolyDef_6 d n d (d + n + 2) ≤ 2 ^ 2 ^ 2 ^ B
    generalize (fun L => abelianHeightsDef_446 d n L + d + 3)^[d] (d + n + 2) = X at hF hI
    have h : 2 ^ 2 ^ (X + d + 13) < 2 ^ 2 ^ B :=
      Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right one_lt_two (by omega))
    calc _ ≤ 2 * 2 ^ 2 ^ 2 ^ (X + d + 13) := by gcongr
      _ = 2 ^ (2 ^ 2 ^ (X + d + 13) + 1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos h
  · show 2 ^ 2 ^ ((fun L => abelianHeightsDef_446 d n L + d + 3)^[d] (d + n + 2)) ≤ 2 ^ 2 ^ B
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

end Arithmetic2.RelativeForm
