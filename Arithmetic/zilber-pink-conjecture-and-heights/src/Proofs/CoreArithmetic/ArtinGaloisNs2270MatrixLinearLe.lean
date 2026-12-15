import Proofs.ArtinGalois.PureShimuraBoundsContainsSpecialLinear

set_option autoImplicit false
namespace PureShimuraBounds.ArtinGaloisNs2270
variable {R a b j k : ℕ}
theorem matrix_linear_le_lem_32 (x : ℕ) : x ^ x ≤ ack 6 x := by
  have t : ∀ y, 2 ^ y ≤ ack 3 y := fun y => by have := Nat.two_pow_pos y; rw [ack_three, pow_add]; omega
  have s : x * x ≤ ack 3 x := by
    have : x * x ≤ 2 * 2 ^ x := by
      induction x with
      | zero => simp
      | succ x h => have := @Nat.lt_two_pow_self x; rw [pow_succ]; nlinarith
    have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  exact ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le x).trans_eq (pow_mul ..).symm).trans ((t _).trans ((ack_mono_right 3 s).trans
    ((ack_ack_lt_ack_max_add_two 3 3 x).le.trans (ack_mono_left x (by decide)))))
theorem core_arithmetic_eq_lem_4466 : A (j + 1) R = ack 6 (A j R) := Function.iterate_succ_apply' ..
theorem core_arithmetic_le_lem_2860 : A j (A k R) = A (j + k) R := (Function.iterate_add_apply ..).symm
theorem core_arithmetic_le_lem_5182 (h : j ≤ k) : A j R ≤ A k R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem IsIdealAbsExistsPred (h : a ≤ R) : a ≤ A j R := h.trans (core_arithmetic_le_lem_5182 (j := 0) j.zero_le)
theorem up (h : a ≤ A j R) (e : j ≤ k := by decide) : a ≤ A k R := h.trans (core_arithmetic_le_lem_5182 e)
variable (B : ContainsSpecialLinear R)
include B
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 : ContainsSpecialLinear (A j R) := IsIdealAbsExistsPred B
theorem IsAbelianHeightsLePred24 (h : a ≤ 65536) : a ≤ A j R := IsIdealAbsExistsPred (h.trans B)
theorem tensorPower (p : a ≤ A j R) (q : b ≤ A j R) : a ^ b ≤ A (j + 1) R :=
  ((Nat.pow_le_pow_left p b).trans (Nat.pow_le_pow_right (IsAbelianHeightsLePred24 B (by decide)) q)).trans (core_arithmetic_eq_lem_4466 ▸ matrix_linear_le_lem_32 _)
theorem core_arithmetic_le_lem_90 (p : a ≤ A j R) (q : b ≤ A j R) : a * b ≤ A (j + 1) R :=
  ((Nat.mul_le_mul p q).trans_eq (sq _).symm).trans (tensorPower B le_rfl (IsAbelianHeightsLePred24 B (by decide)))
theorem ad (p : a ≤ A j R) (q : b ≤ A j R) : a + b ≤ A (j + 1) R :=
  ((Nat.add_le_add p q).trans_eq (two_mul _).symm).trans (core_arithmetic_le_lem_90 B (IsAbelianHeightsLePred24 B (by decide)) le_rfl)
theorem linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (p : a ≤ A j R) : a.factorial ≤ A (j + 1) R := (Nat.factorial_le_pow a).trans (tensorPower B p p)
omit B in
theorem core_arithmetic_le_lem_4370 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (h : j ≤ 882) : A j (F R) ≤ IsCombinatoricsGraphLePred60 F R := by
  have : ∀ i x, A (9 * i) x ≤ F^[i] x := fun i => by
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i h => exact fun x => by rw [Function.iterate_succ_apply', mul_add, add_comm, ← core_arithmetic_le_lem_2860]; exact (g.le _).trans (g.mono (h x))
  exact (core_arithmetic_le_lem_5182 h).trans (this 98 _)
end PureShimuraBounds.ArtinGaloisNs2270
