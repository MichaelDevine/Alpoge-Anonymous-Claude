import Proofs.PolynomialRings.MixedShimuraBoundsCoreArithmeticInj

set_option autoImplicit false
namespace MixedShimuraBounds
open PureShimuraBounds (ContainsSpecialLinear A PolynomialRingsNs712 IsCombinatoricsGraphLePred60 artinGaloisDef PolynomialRingsNs410)
open CoreArithmeticNs1418 (E)
variable {F : ℕ → ℕ} {R R' k m n : ℕ}
theorem abs_le_lem_1170 (k x : ℕ) : CoreArithmeticNs1418.absDef_436 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    have e : ack 4 (x + (k + 1)) = ack 3 (ack 4 (x + k)) := ack_succ_succ 3 _
    have := Nat.pow_le_pow_right two_pos ih
    have h : 1 ≤ 2 ^ ack 4 (x + k) := Nat.one_le_two_pow
    rw [e, ack_three, pow_add, CoreArithmeticNs1418.absDef_436]; omega
theorem abs_le_lem_1644 (k R : ℕ) : E k R ≤ ack 5 (R + 2 * k) := by
  induction k with
  | zero => exact (lt_ack_right 5 R).le
  | succ k ih =>
    have e : ∀ y, ack 5 (y + 1) = ack 4 (ack 5 y) := ack_succ_succ 4
    have := ack_mono_left (E k R) (show 2 ≤ 4 by norm_num)
    simp only [ack_two] at this
    rw [show R + 2 * (k + 1) = R + 2 * k + 1 + 1 by ring, e, e]
    exact (abs_le_lem_1170 _ _).trans (ack_mono_right 4 ((show E k R + E k R ≤ _ by omega).trans (this.trans (ack_mono_right 4 ih))))
theorem core_arithmetic_le_lem_6708 (h : 2 * k ≤ R) (h0 : 0 < R) : E k R ≤ ack 6 R := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  have := ack_mono_left R (show 2 ≤ 6 by norm_num)
  simp only [ack_two] at this
  exact ((abs_le_lem_1644 _ _).trans (ack_mono_right 5 (show _ ≤ ack 6 R by omega))).trans (ack_succ_succ 5 R).ge
theorem core_arithmetic_le_lem_4240 (h : m ≤ n) (R : ℕ) : A m R ≤ A n R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem artin_galois_le_lem_3056 {z : ℂ} (h : PolynomialRingsNs410 R z) (l : R ≤ R') : PolynomialRingsNs410 R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
variable (g : PolynomialRingsNs712 F)
include g
theorem core_arithmetic_le_lem_4074 (R : ℕ) : R < F R := (lt_ack_right 6 R).trans_le ((core_arithmetic_le_lem_4240 (m := 1) (n := 9) (by norm_num) R).trans (g.le R))
theorem core_arithmetic_le_lem_5572 (h : m ≤ n) (R : ℕ) : F^[m] R ≤ F^[n] R := Function.monotone_iterate_of_id_le (fun x => (core_arithmetic_le_lem_4074 g x).le) h R
theorem core_arithmetic_le_lem_6324 (h : R' ≤ F^[m] R) : F R' ≤ F^[m + 1] R := (g.mono h).trans (Function.iterate_succ_apply' F m R).ge
theorem core_arithmetic_le_lem_354 (b : ContainsSpecialLinear R') (h : R' ≤ F^[m] R) (l : k ≤ 999 := by norm_num) : E k R' ≤ F^[m + 1] R :=
  have : 65536 ≤ R' := b
  (((core_arithmetic_le_lem_6708 (by omega) (by omega)).trans (core_arithmetic_le_lem_4240 (m := 1) (n := 9) (by norm_num) R')).trans (g.le R')).trans (core_arithmetic_le_lem_6324 g h)
theorem artin_galois_le_lem_1066 (n R : ℕ) : A (9 * n) R ≤ F^[n] R := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [show 9 * (n + 1) = 9 + 9 * n by ring, A, Function.iterate_add_apply]
    exact (g.le _).trans (core_arithmetic_le_lem_6324 g ih)
theorem core_arithmetic_le_lem_2334 (h : m ≤ 99 * (R + 1)) : F^[m] R ≤ PureShimuraBounds.artinGaloisDef (IsCombinatoricsGraphLePred60 F) R := by
  rw [PureShimuraBounds.artinGaloisDef, IsCombinatoricsGraphLePred60, ← Function.iterate_mul]
  exact core_arithmetic_le_lem_5572 g (h.trans (Nat.mul_le_mul_left _ ((core_arithmetic_le_lem_4074 g R).trans_le (core_arithmetic_le_lem_5572 (m := 1) (n := 99) g (by norm_num) R)))) R
theorem core_arithmetic_eq_lem_8354 : PolynomialRingsNs712 (IsCombinatoricsGraphLePred60 F) := ⟨g.mono.iterate 99, fun R => (g.le R).trans (core_arithmetic_le_lem_5572 (m := 1) (n := 99) g (by norm_num) R)⟩
theorem mono_eq_lem_72 : PolynomialRingsNs712 (PureShimuraBounds.artinGaloisDef F) := ⟨fun _ _ h => (g.mono.iterate _ h).trans (core_arithmetic_le_lem_5572 g (g.mono h) _),
  fun R => (g.le R).trans (core_arithmetic_le_lem_5572 (m := 1) g (Nat.zero_lt_of_lt (core_arithmetic_le_lem_4074 g R)) R)⟩
end MixedShimuraBounds
