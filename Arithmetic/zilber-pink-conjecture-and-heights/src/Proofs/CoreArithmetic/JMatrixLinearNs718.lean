import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe

set_option autoImplicit false
namespace PureShimuraBounds.J
abbrev Sc := ℕ → ℕ
def B (m : ℕ) : Sc := (ack m)^[9]
def MatrixLinearNs718 (m i : ℕ) (X : Sc → Prop) : Prop := ∀ F, PolynomialRingsNs712 F → B m ≤ F → X (IsCombinatoricsGraphLePred60^[i] F)
def CoreArithmeticNs206 (X : Sc → Prop) : Prop := ∀ F G, (∀ R, F R ≤ G R) → X F → X G
variable {m m' i i' : ℕ} {F G : Sc} {X : Sc → Prop}

theorem core_arithmetic_le_lem_8 (g : PolynomialRingsNs712 F) (R : ℕ) : R ≤ F R := (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl).trans (g.le R)
theorem abs_le_of_mono_lem_12 (g : PolynomialRingsNs712 F) {a b : ℕ} (h : a ≤ b) (R : ℕ) : F^[a] R ≤ F^[b] R := Function.monotone_iterate_of_id_le (core_arithmetic_le_lem_8 g) h R
theorem combinatorics_graph_le_lem_2134 (g : PolynomialRingsNs712 F) (R : ℕ) : F R ≤ IsCombinatoricsGraphLePred60 F R := abs_le_of_mono_lem_12 g (a := 1) (by decide) R
theorem core_arithmetic_eq_lem_8354 (g : PolynomialRingsNs712 F) : PolynomialRingsNs712 (IsCombinatoricsGraphLePred60 F) := ⟨g.mono.iterate _, fun R => (g.le R).trans (combinatorics_graph_le_lem_2134 g R)⟩
theorem abs_le_lem_2042 (g : PolynomialRingsNs712 F) (i : ℕ) : PolynomialRingsNs712 (IsCombinatoricsGraphLePred60^[i] F) := by
  induction i with
  | zero => exact g
  | succ i h => rw [Function.iterate_succ_apply']; exact core_arithmetic_eq_lem_8354 h
theorem polynomial_rings_le_lem_384 (g : PolynomialRingsNs712 F) (i : ℕ) : F ≤ IsCombinatoricsGraphLePred60^[i] F := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply']; exact fun R => (h R).trans (combinatorics_graph_le_lem_2134 (abs_le_lem_2042 g i) R)
theorem nat_deg_exists_lem_2 (g : PolynomialRingsNs712 F) (R : ℕ) : 1 ≤ F R := ((ack_pos 6 _).trans_eq (ArtinGaloisNs2270.core_arithmetic_eq_lem_4466 (j := 8)).symm).trans_le (g.le R)
theorem core_arithmetic_le_lem_1662 (g : PolynomialRingsNs712 F) (R : ℕ) : F R ≤ artinGaloisDef F R := abs_le_of_mono_lem_12 g (a := 1) (nat_deg_exists_lem_2 g R) R
theorem mono_eq_lem_72 (g : PolynomialRingsNs712 F) : PolynomialRingsNs712 (artinGaloisDef F) :=
  ⟨fun _ _ h => (abs_le_of_mono_lem_12 g (g.mono h) _).trans (g.mono.iterate _ h), fun R => (g.le R).trans (core_arithmetic_le_lem_1662 g R)⟩
theorem polynomial_rings_eq_lem_24 (m : ℕ) : Monotone (ack m) := ack_mono_right m
theorem artin_galois_le_lem_1912 (h : m ≤ m') : B m ≤ B m' := (polynomial_rings_eq_lem_24 m).iterate_le_of_le (fun R => ack_mono_left R h) 9
theorem core_arithmetic_le_lem_5724 (h : 6 ≤ m) : PolynomialRingsNs712 (B m) := ⟨(polynomial_rings_eq_lem_24 m).iterate _, artin_galois_le_lem_1912 h⟩
theorem core_arithmetic_le_lem_6344 (m R : ℕ) : ack m R ≤ B m R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right m x).le) (by decide : 1 ≤ 9) R

theorem MatrixLinearNs718.at (h : MatrixLinearNs718 m i X) (g : PolynomialRingsNs712 F) (l : B m' ≤ F) (i' : ℕ) (a : m ≤ m' := by decide) (b : i ≤ i' := by decide) : X (IsCombinatoricsGraphLePred60^[i'] F) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le b
  rw [Function.iterate_add_apply]
  exact h _ (abs_le_lem_2042 g k) (((artin_galois_le_lem_1912 a).trans l).trans (polynomial_rings_le_lem_384 g k))
theorem MatrixLinearNs718.sum_eq_lem_62 (k : ℕ) (h : ∀ F, PolynomialRingsNs712 F → B m ≤ F → X (IsCombinatoricsGraphLePred60^[k] (IsCombinatoricsGraphLePred60^[i] F))) : MatrixLinearNs718 m (k + i) X := fun F g l => by
  rw [Function.iterate_add_apply]; exact h F g l
theorem MatrixLinearNs718.idealDef_4 (h : ∀ F, PolynomialRingsNs712 F → B m ≤ F → X (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60^[i] F))) : MatrixLinearNs718 m (1 + i) X := .sum_eq_lem_62 1 h
theorem MatrixLinearNs718.polynomial_rings_le_lem_6 (h : ∀ F, PolynomialRingsNs712 F → B m ≤ F → X (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60^[i] F)))) : MatrixLinearNs718 m (2 + i) X := .sum_eq_lem_62 2 h
theorem MatrixLinearNs718.witt_subspace_eq_lem_2272 (h : ∀ F, PolynomialRingsNs712 F → B m ≤ F → X (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60^[i] F))))) : MatrixLinearNs718 m (3 + i) X := .sum_eq_lem_62 3 fun F g l => by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]; exact h F g l

theorem polynomial_rings_le_lem_856 (m c R : ℕ) : (ack m)^[c] R ≤ ack (m + 1) (R + c) := by
  induction c with
  | zero => exact (lt_ack_right _ _).le
  | succ c h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact polynomial_rings_eq_lem_24 m h
theorem abs_le_lem_1068 (F : Sc) (i : ℕ) : IsCombinatoricsGraphLePred60^[i] F = F^[99 ^ i] := by
  induction i with
  | zero => rfl
  | succ i h => rw [Function.iterate_succ_apply', h, IsCombinatoricsGraphLePred60, pow_succ, Function.iterate_mul]
theorem IsPolynomialRingsEqPred900 (h : 6 ≤ m) (b : i ≤ 999) (R : ℕ) : 9 * 99 ^ i ≤ ack (m + 1) R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  have a : 9 * 99 ^ i ≤ 2 ^ (4 + 7 * i) := by
    rw [pow_add, pow_mul]; exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i)
  have c : 4 + 7 * i ≤ ack 4 1 := by
    rw [ack_succ_succ 3 0, ack_succ_zero 3, ack_three, ack_three]; omega
  refine a.trans ((p _).trans ((polynomial_rings_eq_lem_24 3 c).trans ?_))
  rw [← ack_succ_succ 3 1]
  exact ((ack_succ_right_le_ack_succ_left 4 1).trans (ack_succ_right_le_ack_succ_left 5 0)).trans (ack_le_ack (by omega) R.zero_le)
theorem cont_measurable_norm_eq_lem (h : 6 ≤ m) {x a b c : ℕ} (p : 3 ≤ x) (ha : a ≤ x) (hb : b ≤ x) (hc : c ≤ x) : a + b * c ≤ ack m x := by
  have := Nat.mul_le_mul hb hc
  have e : x ^ 3 ≤ ack m x := (Nat.pow_le_pow_right (by omega) p).trans ((ArtinGaloisNs2270.matrix_linear_le_lem_32 x).trans (ack_mono_left x h))
  nlinarith
def Le (m j : ℕ) (F : Sc) : Prop := ∀ R, F R ≤ (ack m)^[j] R
theorem core_arithmetic_eq_lem_11026 (h : 6 ≤ m) (b : i ≤ 999) : Le (m + 1) 3 (IsCombinatoricsGraphLePred60^[i] (B m)) := fun R => by
  have u := IsPolynomialRingsEqPred900 h b R
  have v := (lt_ack_right (m + 1) R).le
  have w : 3 ≤ ack (m + 1) R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  rw [abs_le_lem_1068, B, ← Function.iterate_mul]
  exact (polynomial_rings_le_lem_856 ..).trans (polynomial_rings_eq_lem_24 _ ((by omega : _ ≤ R + 9 * 99 ^ i * 1).trans (cont_measurable_norm_eq_lem (by omega) w v u (by omega))))
theorem core_arithmetic_eq_lem_23410 (h : 6 ≤ m) (b : i ≤ 999) : Le (m + 1) 5 (artinGaloisDef (IsCombinatoricsGraphLePred60^[i] (B m))) := fun R => by
  have t := core_arithmetic_eq_lem_11026 h b R
  have k := fun {a b} => Function.monotone_iterate_of_id_le (fun x => (lt_ack_right (m + 1) x).le) (a := a) (b := b)
  have u := (IsPolynomialRingsEqPred900 h b R).trans (k (by decide : 1 ≤ 3) R)
  have w : 3 ≤ (ack (m + 1))^[3] R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  unfold artinGaloisDef
  generalize IsCombinatoricsGraphLePred60^[i] (B m) R = y at t
  rw [abs_le_lem_1068, B, ← Function.iterate_mul, ← Function.iterate_mul, ← mul_assoc]
  exact (polynomial_rings_le_lem_856 ..).trans (polynomial_rings_eq_lem_24 _ (cont_measurable_norm_eq_lem (by omega) w (k (by decide : 0 ≤ 3) R) u t))
theorem Le.B {j} (h : Le m j F) (a : j ≤ 9 := by decide) : F ≤ B m := fun R =>
  (h R).trans (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right m x).le) a R)
theorem polynomial_rings_le_lem_1484 (g : PolynomialRingsNs712 F) (h : F ≤ G) (k : ℕ) : IsCombinatoricsGraphLePred60^[k] F ≤ IsCombinatoricsGraphLePred60^[k] G := by
  rw [abs_le_lem_1068, abs_le_lem_1068]; exact g.mono.iterate_le_of_le h _
theorem MatrixLinearNs718.artinGaloisDef (M : CoreArithmeticNs206 X) (k : ℕ) (h : PolynomialRingsNs712 (B m) → X (IsCombinatoricsGraphLePred60^[k] (artinGaloisDef (IsCombinatoricsGraphLePred60^[i] (B m))))) (a : 6 ≤ m := by decide) (b : i ≤ 999 := by decide) :
    MatrixLinearNs718 (m + 1) k X := fun _ _ l => M _ _ (polynomial_rings_le_lem_1484 (mono_eq_lem_72 (abs_le_lem_2042 (core_arithmetic_le_lem_5724 a) i)) ((core_arithmetic_eq_lem_23410 a b).B.trans l) k) (h (core_arithmetic_le_lem_5724 a))
theorem fin (a : 6 ≤ m) (b : i ≤ 999) (R : ℕ) (h : ContainsSpecialLinear R) : IsCombinatoricsGraphLePred60^[i] (B m) R ≤ ack (m + 2) R := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by decide : 3 ≤ 65536) h)
  refine (core_arithmetic_eq_lem_11026 a b _).trans ?_
  rw [ack_succ_succ (m + 1) (r + 2), ack_succ_succ (m + 1) (r + 1), ack_succ_succ (m + 1) r]
  exact polynomial_rings_eq_lem_24 _ (polynomial_rings_eq_lem_24 _ (polynomial_rings_eq_lem_24 _ (le_trans (by omega) (add_lt_ack (m + 1 + 1) r).le)))
end PureShimuraBounds.J
