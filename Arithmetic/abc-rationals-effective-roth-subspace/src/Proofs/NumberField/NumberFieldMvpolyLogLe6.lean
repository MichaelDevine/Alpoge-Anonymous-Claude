import Proofs.NumberField.NumberFieldMvpolyPoly106
import Proofs.MvPolynomial.MvpolyPolyMatrix148
import Proofs.MvPolynomial.MvpolyPolyMatrix149
import Proofs.Derivation.DerivationMvpolyPoly58
import Proofs.MvPolynomial.MvpolyPolyAlgHomLe8
import Proofs.NumberField.NumberFieldMvpolyPolyLe57
import Proofs.NumberField.NumberFieldMvpolyPolyLe62
import Proofs.NumberField.NumberFieldPlaceMvpolyLe76

noncomputable section
namespace aux_sym_4781.AuxNs1710
open aux_sym_5167
open D

section AuxNs1028
variable {F : Type} [Field F] [NumberField F]

private theorem aux_sym_6339 (x : F) : 0 ≤ aux_sym_4157.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_sym_7452 : aux_sym_4157.ht (1 : F) = 0 := by
  rw [aux_sym_4157.ht, Height.logHeight₁_one, zero_div]

private theorem aux_sym_2843 (n : ℕ) : aux_sym_4157.ht (n : F) ≤ n := by
  have h := AuxNs6255.log_le_lem_37 (0 : F) n
  have h0 : aux_sym_4157.ht (0 : F) = 0 := by rw [aux_sym_4157.ht, Height.logHeight₁_zero, zero_div]
  rw [zero_add, h0, zero_add] at h
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem mvpoly_le_lem_302 {σ : Type} (c : F) : mvpolyCoeffSumDef (MvPolynomial.C c : MvPolynomial σ F) ≤
    aux_sym_4157.ht c := by
  classical
  unfold mvpolyCoeffSumDef
  by_cases hc : c = 0
  · subst hc
    simp [aux_sym_6339]
  · simp [MvPolynomial.support_C, hc]

private theorem le_of_mvpoly_lem_153 {σ : Type} (P : MvPolynomial σ F) : 0 ≤ mvpolyCoeffSumDef P :=
  Finset.sum_nonneg fun _ _ => aux_sym_6339 _

end AuxNs1028

theorem aux_lem_28138 : numberFieldMvpolyEvalDef_5 (fun N => 100 * (N + 1) ^ 6) := by
  intro N F _ _ hN G hS
  have h_step_41509 : G ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := hS.2 (fun _ => 1) fun h => one_ne_zero (congrFun h 0)
    simp at hi
  obtain ⟨u, v, hu, aux_sym_6589, hc⟩ := aux_sym_7744.eval_ne_zero_lem_2 hS.1 h_step_41509
  obtain ⟨j, hj, hR⟩ := aux_sym_7744.mvpoly_le_of_eval_lem hN hS hc
  have hH := aux_sym_7744.le_of_number_field_mvpoly_lem_7 (F := F) hS.1 hu aux_sym_6589
  have hA := le_of_mvpoly_lem_153 G
  set A := mvpolyCoeffSumDef G with h_step_53407
  set Q : ℝ := ((N : ℝ) + 1) ^ 6 with h_step_49587
  have h_step_8187 : (1 : ℝ) ≤ Q := one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h_step_21208 : ((N : ℝ) + 1) ^ 2 ≤ Q := pow_le_pow_right₀ hN1 (by norm_num)
  have h_step_48140 : ((N : ℝ) + 1) ^ 3 ≤ Q := pow_le_pow_right₀ hN1 (by norm_num)
  have h_step_31429 : 0 ≤ Q * A := mul_nonneg (by linarith) hA
  refine ⟨aux_sym_7744.aux_sym_864 G u v, 1, j, MvPolynomial.C ((j : F) ^ 2),
    ⟨le_rfl, by omega, aux_sym_7744.of_mvpoly_eval_lem_10 hS.1 hc, MvPolynomial.isHomogeneous_C _ _,
      aux_sym_7744.of_mvpoly_eval_lem_11 hS hc, hR⟩, ?_, ?_⟩
  · have hj1 : (j : ℝ) ≤ 2 * Q := by
      have : j ≤ 2 * (N + 1) ^ 6 :=
        hj.trans (Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_left (Nat.le_succ N) 3).trans
          (Nat.pow_le_pow_right (Nat.succ_pos N) (by norm_num))))
      rw [h_step_49587]
      exact_mod_cast this
    have hj2 : ((j ^ 2 : ℕ) : ℝ) ≤ 4 * Q := by
      have : j ^ 2 ≤ 4 * (N + 1) ^ 6 := by
        calc j ^ 2 ≤ (2 * N ^ 3) ^ 2 := Nat.pow_le_pow_left hj 2
          _ = 4 * N ^ 6 := by ring
          _ ≤ 4 * (N + 1) ^ 6 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_succ N) 6)
      rw [h_step_49587]
      exact_mod_cast this
    have h3 := aux_sym_2843 (F := F) j
    have h4 : mvpolyCoeffSumDef (MvPolynomial.C ((j : F) ^ 2) : AuxStruct153 F) ≤ ((j ^ 2 : ℕ) : ℝ) := by
      refine (mvpoly_le_lem_302 _).trans ?_
      have := aux_sym_2843 (F := F) (j ^ 2)
      rwa [Nat.cast_pow] at this
    rw [aux_sym_7452]
    push_cast
    nlinarith
  · intro P _ hPG i k hi
    push_cast
    rcases aux_sym_7744.aux_sym_780 hS.1 hu aux_sym_6589 hc hPG hi with h | ⟨s, t, hst, h⟩
    · left
      nlinarith
    · right
      refine ⟨s, t, hst, ?_⟩
      have hT := aux_sym_6339 t
      have h5 : 3 * ((N : ℝ) + 1) ^ 3 * (1 + aux_sym_4157.ht t) ≤ 3 * Q * (1 + aux_sym_4157.ht t) := by
        gcongr
      have h_step_49029 : 0 ≤ Q * aux_sym_4157.ht t := mul_nonneg (by linarith) hT
      nlinarith

end aux_sym_4781.AuxNs1710
