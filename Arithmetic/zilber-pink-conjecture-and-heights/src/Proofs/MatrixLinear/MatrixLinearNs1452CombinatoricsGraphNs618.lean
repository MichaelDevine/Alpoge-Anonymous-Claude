import Proofs.MatrixLinear.MatrixLinearNs1452Std

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1452
open Matrix PureShimura
variable {n N l l₀ R t d e k : ℕ} {x y : ℤ}

def Sc (R : ℕ) (L : MatrixMatrixSumStruct n) : Prop := n ≤ R ∧ ∀ i a b, |L.c i a b| ≤ R
def CombinatoricsGraphNs618 (R k : ℕ) : ℕ := R ^ R ^ k
def MatrixLinearNs1892 (t d : ℕ) (x : ℤ) : Prop := x.natAbs ≤ t ^ d
theorem MatrixLinearNs1892.mul (a : MatrixLinearNs1892 t d x) (b : MatrixLinearNs1892 t e y) : MatrixLinearNs1892 t (d + e) (x * y) := by rw [MatrixLinearNs1892, Int.natAbs_mul, pow_add]; exact Nat.mul_le_mul a b
theorem MatrixLinearNs1892.le (a : MatrixLinearNs1892 t d x) (h : 99 ≤ t) (b : d ≤ e := by omega) : MatrixLinearNs1892 t e x := a.trans (Nat.pow_le_pow_right (by omega) b)
theorem MatrixLinearNs1892.core_arithmetic_prop_lem_12 (a : MatrixLinearNs1892 t d x) (h : 99 ≤ t) (b : MatrixLinearNs1892 t d y) : MatrixLinearNs1892 t (d + 1) (x - y) :=
  (Int.natAbs_sub_le _ _).trans ((add_le_add a b).trans (by rw [pow_succ]; nlinarith [Nat.zero_le (t ^ d)]))
theorem matrix_linear_le_lem_1622 : MatrixLinearNs1892 t d 0 := Nat.zero_le _
theorem card_sum_le_lem_108 (h : 99 ≤ t) : MatrixLinearNs1892 t d 1 := Nat.one_le_pow _ _ (by omega)
theorem mvpoly_poly_card_le_lem_12 {ι : Type} [Fintype ι] {f : ι → ℤ} (c : Fintype.card ι ≤ t) (a : ∀ i, MatrixLinearNs1892 t d (f i)) : MatrixLinearNs1892 t (d + 1) (∑ i, f i) :=
  (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => a i).trans (by
    rw [pow_succ', smul_eq_mul]; exact Nat.mul_le_mul_right _ c))
theorem mvpoly_poly_matrix_le_lem_10 {ι : Type} {s : Finset ι} {f : ι → ℤ} (a : ∀ i, MatrixLinearNs1892 t d (f i)) : MatrixLinearNs1892 t (d * s.card) (∏ i ∈ s, f i) := by
  rw [MatrixLinearNs1892, pow_mul, show (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs from map_prod Int.natAbsHom _ _]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => a i
theorem det_le_lem_22 {A B : CoreArithmeticNs1920 n ℤ} (c : n ≤ t) (a : ∀ i j, MatrixLinearNs1892 t d (A i j)) (b : ∀ i j, MatrixLinearNs1892 t e (B i j)) (i j) : MatrixLinearNs1892 t (d + e + 1) ((A * B) i j) :=
  mvpoly_poly_card_le_lem_12 (by simpa using c) fun k => (a i k).mul (b k j)
theorem matrix_det_prop_of_mvpoly_poly_lem {A : CoreArithmeticNs1920 n ℤ} (h : 99 ≤ t) (c : n ≤ t) (a : ∀ i j, MatrixLinearNs1892 t d (A i j)) : MatrixLinearNs1892 t ((d + 1) * t) A.det := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := A) (x := (t ^ d : ℕ)) fun i j => by
    rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs]; exact_mod_cast a i j
  rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs, Fintype.card_fin, nsmul_eq_mul] at this
  refine (show _ ≤ n.factorial * (t ^ d) ^ n by exact_mod_cast this).trans ?_
  rw [add_mul, one_mul, pow_add, pow_mul, mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) c)
    (n.factorial_le_pow.trans ((Nat.pow_le_pow_left c _).trans (Nat.pow_le_pow_right (by omega) c)))
theorem abs_le_lem_734 (h : 99 ≤ R) (a : d ≤ e) : CombinatoricsGraphNs618 R d ≤ CombinatoricsGraphNs618 R e := Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) a)
theorem core_arithmetic_le_lem_5336 (h : 99 ≤ R) : R ≤ CombinatoricsGraphNs618 R k := by simpa [CombinatoricsGraphNs618] using abs_le_lem_734 h (Nat.zero_le k)
theorem matrix_linear_le_lem_1564 (h : 99 ≤ R) (a : d ≤ R ^ e) : CombinatoricsGraphNs618 R k ^ d ≤ CombinatoricsGraphNs618 R (k + e) := by
  rw [CombinatoricsGraphNs618, CombinatoricsGraphNs618, ← pow_mul, pow_add]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ a)
theorem witt_poly_eq_lem (h : 99 ≤ R) : 99 * CombinatoricsGraphNs618 R k ≤ CombinatoricsGraphNs618 R (k + 1) :=
  (Nat.mul_le_mul_right _ (h.trans (core_arithmetic_le_lem_5336 h))).trans ((sq _).symm.trans_le (matrix_linear_le_lem_1564 h (by rw [pow_one]; omega)))
theorem MatrixLinearNs1892.absDef_436 (a : MatrixLinearNs1892 R d x) (h : 99 ≤ R) (b : d ≤ R ^ k) : x.natAbs ≤ CombinatoricsGraphNs618 R k := a.le h b
theorem Sc.c {L : MatrixMatrixSumStruct n} (s : Sc R L) (i a b) : MatrixLinearNs1892 R 1 (L.c i a b) := by
  have := s.2 i a b; rw [Int.abs_eq_natAbs] at this; rw [MatrixLinearNs1892, pow_one]; exact_mod_cast this
theorem Sc.matrix_linear_mem_lem_2370 {L : MatrixMatrixSumStruct n} (s : Sc R L) (i j) : MatrixLinearNs1892 R 4 (matrix_linear_mem_lem_2370 L ℤ i j) := mvpoly_poly_card_le_lem_12 (by simpa using s.1) fun a => det_le_lem_22 s.1 (s.c i) (s.c j) a a
theorem Sc.matrix_linear_le_of_matrix_lem_2 {L : MatrixMatrixSumStruct n} (s : Sc R L) (h : 99 ≤ R) (i j a b) : MatrixLinearNs1892 R 4 ((L.c i * L.c j - L.c j * L.c i) a b) :=
  (det_le_lem_22 s.1 (s.c i) (s.c j) a b).core_arithmetic_prop_lem_12 h (det_le_lem_22 s.1 (s.c j) (s.c i) a b)

theorem matrix_linear_eq_zero_of_abs_lem_4 (B : ℕ) : ∀ (l : ℕ) (v : Fin l → ℤ), (∀ k, (v k).natAbs < B) → v ⬝ᵥ (fun k => (B : ℤ) ^ k.1) = 0 → v = 0
  | 0, _, _, _ => Subsingleton.elim _ _
  | l + 1, v, a, e => by
    have e' : v 0 + B * Fin.tail v ⬝ᵥ (fun k => (B : ℤ) ^ k.1) = 0 := by
      simpa [dotProduct, Fin.sum_univ_succ, Finset.mul_sum, pow_succ', Fin.tail, mul_left_comm] using e
    have z : v 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, (eq_neg_of_add_eq_zero_left e').trans (mul_neg _ _).symm⟩ (by simpa using a 0)
    rw [z, zero_add] at e'
    have := matrix_linear_eq_zero_of_abs_lem_4 B l _ (fun k => a k.succ) ((mul_eq_zero.1 e').resolve_left (by have := a 0; omega))
    exact funext (Fin.cases z (congrFun this))
theorem matrix_linear_eq_zero_lem_1600 (h : 99 ≤ t) (c : l ≤ t) (d : ℕ) : ∃ μ : Fin l → ℤ, ∀ v, (∀ k, MatrixLinearNs1892 t d (v k)) → (v ⬝ᵥ μ = 0 → v = 0) ∧ MatrixLinearNs1892 t (d + (d + 1) * t + 1) (v ⬝ᵥ μ) :=
  ⟨_, fun v a => ⟨matrix_linear_eq_zero_of_abs_lem_4 (t ^ (d + 1)) l v fun k => (a k).trans_lt (Nat.pow_lt_pow_right (by omega) (by omega)), mvpoly_poly_card_le_lem_12 (by simpa using c) fun k =>
    (a k).mul (by rw [MatrixLinearNs1892, Int.natAbs_pow, Int.natAbs_natCast, pow_mul]; exact Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (by omega))⟩⟩

end PureShimuraBounds.MatrixLinearNs1452
