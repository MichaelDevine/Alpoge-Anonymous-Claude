import Proofs.CoreArithmetic.JMatrixLinearNs1014

set_option autoImplicit false
namespace PureShimuraBounds.J
variable {m i : ℕ} {F : Sc} {X : Sc → Prop}
theorem core_arithmetic_le_lem_738 (h : 6 ≤ m) (b : i ≤ 9000) (R : ℕ) : 9 * 99 ^ i ≤ ack (m + 1) R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  have a : 9 * 99 ^ i ≤ 2 ^ (4 + 7 * i) := by
    rw [pow_add, pow_mul]; exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i)
  have c : 4 + 7 * i ≤ ack 4 1 := by
    rw [ack_succ_succ 3 0, ack_succ_zero 3, ack_three, ack_three]; omega
  refine a.trans ((p _).trans ((polynomial_rings_eq_lem_24 3 c).trans ?_))
  rw [← ack_succ_succ 3 1]
  exact ((ack_succ_right_le_ack_succ_left 4 1).trans (ack_succ_right_le_ack_succ_left 5 0)).trans (ack_le_ack (by omega) R.zero_le)
theorem core_arithmetic_eq_lem_5764 (h : 6 ≤ m) (b : i ≤ 9000) : Le (m + 1) 3 (IsCombinatoricsGraphLePred60^[i] (B m)) := fun R => by
  have u := core_arithmetic_le_lem_738 h b R
  have v := (lt_ack_right (m + 1) R).le
  have w : 3 ≤ ack (m + 1) R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  rw [abs_le_lem_1068, B, ← Function.iterate_mul]
  exact (polynomial_rings_le_lem_856 ..).trans (polynomial_rings_eq_lem_24 _ ((by omega : _ ≤ R + 9 * 99 ^ i * 1).trans (cont_measurable_norm_eq_lem (by omega) w v u (by omega))))
theorem core_arithmetic_eq_lem_25320 (h : 6 ≤ m) (b : i ≤ 9000) : Le (m + 1) 5 (PureShimuraBounds.artinGaloisDef (IsCombinatoricsGraphLePred60^[i] (B m))) := fun R => by
  have t := core_arithmetic_eq_lem_5764 h b R
  have k := fun {a b} => Function.monotone_iterate_of_id_le (fun x => (lt_ack_right (m + 1) x).le) (a := a) (b := b)
  have u := (core_arithmetic_le_lem_738 h b R).trans (k (by decide : 1 ≤ 3) R)
  have w : 3 ≤ (ack (m + 1))^[3] R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  unfold PureShimuraBounds.artinGaloisDef
  generalize IsCombinatoricsGraphLePred60^[i] (B m) R = y at t
  rw [abs_le_lem_1068, B, ← Function.iterate_mul, ← Function.iterate_mul, ← mul_assoc]
  exact (polynomial_rings_le_lem_856 ..).trans (polynomial_rings_eq_lem_24 _ (cont_measurable_norm_eq_lem (by omega) w (k (by decide : 0 ≤ 3) R) u t))
theorem MatrixLinearNs718.core_arithmetic_prop_lem_3210 (M : CoreArithmeticNs206 X) (k : ℕ) (h : PolynomialRingsNs712 (B m) → X (IsCombinatoricsGraphLePred60^[k] (PureShimuraBounds.artinGaloisDef (IsCombinatoricsGraphLePred60^[i] (B m))))) (a : 6 ≤ m := by decide) (b : i ≤ 9000 := by decide) :
    MatrixLinearNs718 (m + 1) k X := fun _ _ l => M _ _ (polynomial_rings_le_lem_1484 (mono_eq_lem_72 (abs_le_lem_2042 (core_arithmetic_le_lem_5724 a) i)) ((core_arithmetic_eq_lem_25320 a b).B.trans l) k) (h (core_arithmetic_le_lem_5724 a))
theorem core_arithmetic_le_lem_5908 (a : 6 ≤ m) (b : i ≤ 9000) (R : ℕ) (h : ContainsSpecialLinear R) : IsCombinatoricsGraphLePred60^[i] (B m) R ≤ ack (m + 2) R := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by decide : 3 ≤ 65536) h)
  refine (core_arithmetic_eq_lem_5764 a b _).trans ?_
  rw [ack_succ_succ (m + 1) (r + 2), ack_succ_succ (m + 1) (r + 1), ack_succ_succ (m + 1) r]
  exact polynomial_rings_eq_lem_24 _ (polynomial_rings_eq_lem_24 _ (polynomial_rings_eq_lem_24 _ (le_trans (by omega) (add_lt_ack (m + 1 + 1) r).le)))
theorem MatrixLinearNs718.core_arithmetic_prop_lem_3842 (M : CoreArithmeticNs206 X) (k j : ℕ) (T : Sc → Sc) (e : ∀ G, T G = IsCombinatoricsGraphLePred60^[k] (PureShimuraBounds.artinGaloisDef (IsCombinatoricsGraphLePred60^[j] G)))
    (h : ∀ F, PolynomialRingsNs712 F → B m ≤ F → X (T (IsCombinatoricsGraphLePred60^[i] F))) (a : 6 ≤ m := by decide) (b : j + i ≤ 9000 := by decide) : MatrixLinearNs718 (m + 1) k X :=
  .core_arithmetic_prop_lem_3210 M k (fun g => by rw [Function.iterate_add_apply, ← e]; exact h _ g le_rfl) a b
theorem MatrixLinearNs718.core_arithmetic_prop_lem_2892 (h : ∀ F G, PolynomialRingsNs712 F → B m ≤ F → (∀ R, PureShimuraBounds.artinGaloisDef (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60^[i] F)) R ≤ G R) → X G) (a : 6 ≤ m := by decide)
    (b : i + 1 ≤ 9000 := by decide) : MatrixLinearNs718 (m + 1) 0 X := fun G _ l =>
  h _ G (core_arithmetic_le_lem_5724 a) le_rfl (by have := (core_arithmetic_eq_lem_25320 a b).B.trans l; rwa [Function.iterate_succ_apply'] at this)
theorem core_arithmetic_le_lem_3952 (h : MatrixLinearNs718 m i IsMatrixLinearExistsPred516) (a : 6 ≤ m ∧ m ≤ 11 := by decide) (b : i ≤ 9000 := by decide) : IsMatrixLinearExistsPred516 artinGaloisDef_144 :=
  (h _ (core_arithmetic_le_lem_5724 a.1) le_rfl).imp fun _ n => core_arithmetic_eq_lem_15700 n fun R r => (core_arithmetic_le_lem_5908 a.1 b R r).trans (ack_mono_left R (by omega))
theorem core_arithmetic_le_lem_1236 (e : F = B m) (i : ℕ) (a : 6 ≤ m ∧ m ≤ 16 := by decide) (b : i ≤ 9000 := by decide) (R : ℕ) (r : ContainsSpecialLinear R) :
    IsCombinatoricsGraphLePred60^[i] F R ≤ ack 18 R := e ▸ (core_arithmetic_le_lem_5908 a.1 b R r).trans (ack_mono_left R (by omega))
theorem core_arithmetic_le_lem_5312 (G : Sc) : IsCombinatoricsGraphLePred60^[5] G = IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 G)))) := by rw [Function.iterate_succ_apply', core_arithmetic_le_lem_3792]
theorem core_arithmetic_le_lem_5848 (G : Sc) : IsCombinatoricsGraphLePred60^[6] G = IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 G))))) := by rw [Function.iterate_succ_apply', core_arithmetic_le_lem_5312]
def IsCoreArithmeticLePred128 (k : ℕ) (F : Sc) : Prop := ∀ R, A k R ≤ F R
theorem abelianHeightsDef_700 {k : ℕ} (g : PolynomialRingsNs712 F) (h : k ≤ 9 := by decide) : IsCoreArithmeticLePred128 k F := fun R => (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 h).trans (g.le R)
theorem core_arithmetic_eq_lem_19886 {k : ℕ} (g : PolynomialRingsNs712 F) (h : k ≤ 882 := by decide) : IsCoreArithmeticLePred128 k (IsCombinatoricsGraphLePred60 F) := fun R =>
  (((polynomial_rings_eq_lem_24 6).iterate k) (core_arithmetic_le_lem_8 g R)).trans (core_arithmetic_le_lem_6118 g h)
end PureShimuraBounds.J
