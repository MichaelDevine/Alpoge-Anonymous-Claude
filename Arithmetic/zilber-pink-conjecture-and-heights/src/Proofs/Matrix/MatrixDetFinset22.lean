import Proofs.MvPolynomial.MvpolyMatrixDet202

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5566
open Matrix aux_sym_6671
variable {n N l l₀ R t d e k : ℕ} {x y : ℤ}

def Sc (R : ℕ) (L : MatrixSumStruct n) : Prop := n ≤ R ∧ ∀ i a b, |L.c i a b| ≤ R
def aux_sym_6157 (R k : ℕ) : ℕ := R ^ R ^ k
def aux_sym_7419 (t d : ℕ) (x : ℤ) : Prop := x.natAbs ≤ t ^ d
theorem aux_sym_7419.mul (a : aux_sym_7419 t d x) (b : aux_sym_7419 t e y) : aux_sym_7419 t (d + e) (x * y) := by rw [aux_sym_7419, Int.natAbs_mul, pow_add]; exact Nat.mul_le_mul a b
theorem aux_sym_7419.le (a : aux_sym_7419 t d x) (h : 99 ≤ t) (b : d ≤ e := by omega) : aux_sym_7419 t e x := a.trans (Nat.pow_le_pow_right (by omega) b)
theorem aux_sym_7419.aux_sym_60 (a : aux_sym_7419 t d x) (h : 99 ≤ t) (b : aux_sym_7419 t d y) : aux_sym_7419 t (d + 1) (x - y) :=
  (Int.natAbs_sub_le _ _).trans ((add_le_add a b).trans (by rw [pow_succ]; nlinarith [Nat.zero_le (t ^ d)]))
theorem aux_lem_21789 : aux_sym_7419 t d 0 := Nat.zero_le _
theorem aux_lem_20130 (h : 99 ≤ t) : aux_sym_7419 t d 1 := Nat.one_le_pow _ _ (by omega)
theorem sum_lem_37 {ι : Type} [Fintype ι] {f : ι → ℤ} (c : Fintype.card ι ≤ t) (a : ∀ i, aux_sym_7419 t d (f i)) : aux_sym_7419 t (d + 1) (∑ i, f i) :=
  (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => a i).trans (by
    rw [pow_succ', smul_eq_mul]; exact Nat.mul_le_mul_right _ c))
theorem prod_lem_79 {ι : Type} {s : Finset ι} {f : ι → ℤ} (a : ∀ i, aux_sym_7419 t d (f i)) : aux_sym_7419 t (d * s.card) (∏ i ∈ s, f i) := by
  rw [aux_sym_7419, pow_mul, show (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs from map_prod Int.natAbsHom _ _]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => a i
theorem aux_lem_16979 {A B : aux_sym_5046 n ℤ} (c : n ≤ t) (a : ∀ i j, aux_sym_7419 t d (A i j)) (b : ∀ i j, aux_sym_7419 t e (B i j)) (i j) : aux_sym_7419 t (d + e + 1) ((A * B) i j) :=
  sum_lem_37 (by simpa using c) fun k => (a i k).mul (b k j)
theorem det_lem_48 {A : aux_sym_5046 n ℤ} (h : 99 ≤ t) (c : n ≤ t) (a : ∀ i j, aux_sym_7419 t d (A i j)) : aux_sym_7419 t ((d + 1) * t) A.det := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := A) (x := (t ^ d : ℕ)) fun i j => by
    rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs]; exact_mod_cast a i j
  rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs, Fintype.card_fin, nsmul_eq_mul] at this
  refine (show _ ≤ n.factorial * (t ^ d) ^ n by exact_mod_cast this).trans ?_
  rw [add_mul, one_mul, pow_add, pow_mul, mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) c)
    (n.factorial_le_pow.trans ((Nat.pow_le_pow_left c _).trans (Nat.pow_le_pow_right (by omega) c)))
theorem aux_le_lem_3308 (h : 99 ≤ R) (a : d ≤ e) : aux_sym_6157 R d ≤ aux_sym_6157 R e := Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) a)
theorem aux_le_lem_8309 (h : 99 ≤ R) : R ≤ aux_sym_6157 R k := by simpa [aux_sym_6157] using aux_le_lem_3308 h (Nat.zero_le k)
theorem aux_le_lem_6745 (h : 99 ≤ R) (a : d ≤ R ^ e) : aux_sym_6157 R k ^ d ≤ aux_sym_6157 R (k + e) := by
  rw [aux_sym_6157, aux_sym_6157, ← pow_mul, pow_add]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ a)
theorem aux_lem_8076 (h : 99 ≤ R) : 99 * aux_sym_6157 R k ≤ aux_sym_6157 R (k + 1) :=
  (Nat.mul_le_mul_right _ (h.trans (aux_le_lem_8309 h))).trans ((sq _).symm.trans_le (aux_le_lem_6745 h (by rw [pow_one]; omega)))
theorem aux_sym_7419.aux_sym_8248 (a : aux_sym_7419 R d x) (h : 99 ≤ R) (b : d ≤ R ^ k) : x.natAbs ≤ aux_sym_6157 R k := a.le h b
theorem Sc.c {L : MatrixSumStruct n} (s : Sc R L) (i a b) : aux_sym_7419 R 1 (L.c i a b) := by
  have := s.2 i a b; rw [Int.abs_eq_natAbs] at this; rw [aux_sym_7419, pow_one]; exact_mod_cast this
theorem Sc.aux_sym_9261 {L : MatrixSumStruct n} (s : Sc R L) (i j) : aux_sym_7419 R 4 (aux_sym_9261 L ℤ i j) := sum_lem_37 (by simpa using s.1) fun a => aux_lem_16979 s.1 (s.c i) (s.c j) a a
theorem Sc.aux_sym_1028 {L : MatrixSumStruct n} (s : Sc R L) (h : 99 ≤ R) (i j a b) : aux_sym_7419 R 4 ((L.c i * L.c j - L.c j * L.c i) a b) :=
  (aux_lem_16979 s.1 (s.c i) (s.c j) a b).aux_sym_60 h (aux_lem_16979 s.1 (s.c j) (s.c i) a b)

theorem aux_eq_zero_lem_775 (B : ℕ) : ∀ (l : ℕ) (v : Fin l → ℤ), (∀ k, (v k).natAbs < B) → v ⬝ᵥ (fun k => (B : ℤ) ^ k.1) = 0 → v = 0
  | 0, _, _, _ => Subsingleton.elim _ _
  | l + 1, v, a, e => by
    have e' : v 0 + B * Fin.tail v ⬝ᵥ (fun k => (B : ℤ) ^ k.1) = 0 := by
      simpa [dotProduct, Fin.sum_univ_succ, Finset.mul_sum, pow_succ', Fin.tail, mul_left_comm] using e
    have z : v 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, (eq_neg_of_add_eq_zero_left e').trans (mul_neg _ _).symm⟩ (by simpa using a 0)
    rw [z, zero_add] at e'
    have := aux_eq_zero_lem_775 B l _ (fun k => a k.succ) ((mul_eq_zero.1 e').resolve_left (by have := a 0; omega))
    exact funext (Fin.cases z (congrFun this))
theorem aux_sym_10436 (h : 99 ≤ t) (c : l ≤ t) (d : ℕ) : ∃ μ : Fin l → ℤ, ∀ v, (∀ k, aux_sym_7419 t d (v k)) → (v ⬝ᵥ μ = 0 → v = 0) ∧ aux_sym_7419 t (d + (d + 1) * t + 1) (v ⬝ᵥ μ) :=
  ⟨_, fun v a => ⟨aux_eq_zero_lem_775 (t ^ (d + 1)) l v fun k => (a k).trans_lt (Nat.pow_lt_pow_right (by omega) (by omega)), sum_lem_37 (by simpa using c) fun k =>
    (a k).mul (by rw [aux_sym_7419, Int.natAbs_pow, Int.natAbs_natCast, pow_mul]; exact Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (by omega))⟩⟩

end aux_sym_4729.aux_sym_5566
