module
public import Proofs.WittVector.WittMvpolyPoly35
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open Polynomial aux_sym_5167.V.aux_sym_7037

variable {τ : Type}

private theorem aux_sym_6714 {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (aux_lem_31905 τ τ g g' P 0).1 h hP

private theorem mvpoly_lem_83 (g : ℕ) : aux_sym_388 g (0 : MvPolynomial τ ℤ) :=
  (aux_lem_31905 τ τ g g 0 0).2.1

private theorem aux_lem_33424 {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g Q) : aux_sym_388 (g + 1) (P + Q) :=
  (aux_lem_31905 τ τ g g P Q).2.2.2.2.2.1 hP hQ

private theorem aux_lem_8754 {g g' : ℕ} {P Q : MvPolynomial τ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 τ τ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem coeff_of_mvpoly_poly_lem_2 {B : ℕ} {p : Polynomial (MvPolynomial τ ℤ)}
    (h : ∀ k, aux_sym_388 B (p.coeff k)) (k : ℕ) : aux_sym_388 B ((X * p).coeff k) := by
  cases k with
  | zero => simpa using mvpoly_lem_83 B
  | succ k => simpa [coeff_X_mul] using h k

private theorem mvpoly_poly_lem_68 {B : ℕ} {t : MvPolynomial τ ℤ} (h : aux_sym_388 B t) (k : ℕ) :
    aux_sym_388 B ((C t : Polynomial (MvPolynomial τ ℤ)).coeff k) := by
  rw [coeff_C]
  split_ifs
  exacts [h, mvpoly_lem_83 B]

private theorem mvpoly_poly_le_lem_46 {g : ℕ} (ν : Polynomial (MvPolynomial τ ℤ))
    (hν : ∀ k, aux_sym_388 g (ν.coeff k)) (hn : 0 < ν.natDegree) (j : ℕ) :
    ∃ q r : Polynomial (MvPolynomial τ ℤ), C ν.leadingCoeff ^ j * X ^ j = q * ν + r ∧
      r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
      ∀ k, aux_sym_388 (j * (g + 1)) (q.coeff k) ∧ aux_sym_388 (j * (g + 1)) (r.coeff k) := by
  induction j with
  | zero =>
    refine ⟨0, 1, by simp, by simpa using hn, by simp, fun k => ⟨by simpa using mvpoly_lem_83 0, ?_⟩⟩
    simpa using mvpoly_poly_lem_68 ((aux_lem_31905 τ τ 0 0 0 0).2.2.2.1 1 (by simp)) k
  | succ j ih =>
    obtain ⟨q, r, hqr, hr, hq, hB⟩ := ih
    set a := ν.leadingCoeff
    set n := ν.natDegree
    set t := r.coeff (n - 1)
    have ha : aux_sym_388 g a := hν n
    refine ⟨C a * (X * q) + C t, C a * (X * r) - C t * ν, ?_, ?_, ?_, fun k => ?_⟩
    · linear_combination C a * X * hqr
    · have top : ∀ k, n ≤ k → (C a * (X * r) - C t * ν).coeff k = 0 := by
        intro k hk
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul]
        rcases hk.eq_or_lt with h | h
        · rw [show k = n - 1 by omega, Nat.sub_add_cancel hn]
          change a * t - t * a = 0
          ring
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k),
            coeff_eq_zero_of_natDegree_lt h]
          ring
      have := natDegree_le_iff_coeff_eq_zero.2 fun k (hk : n - 1 < k) => top k (by omega)
      omega
    · refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine natDegree_C_mul_le _ _ |>.trans ((natDegree_mul_le).trans ?_)
      have := natDegree_X_le (R := MvPolynomial τ ℤ)
      omega
    · have hj : g + j * (g + 1) + 1 = (j + 1) * (g + 1) := by ring
      rw [← hj, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, sub_eq_add_neg]
      refine ⟨aux_lem_33424 (aux_lem_8754 ha (coeff_of_mvpoly_poly_lem_2                     (fun k => (hB k).1) k))
        (aux_sym_6714 (by omega) (mvpoly_poly_lem_68 (hB (n - 1)).2            k)),
        aux_lem_33424 (aux_lem_8754 ha (coeff_of_mvpoly_poly_lem_2 (fun k                    => (hB k).2) k)) ?_⟩
      exact (aux_lem_31905 τ τ _ 0 _ 0).2.2.2.2.1
        (aux_sym_6714 (by omega) (aux_lem_8754 (hB (n - 1)).2 (hν        k)))

theorem aux_lem_32383 : mvpolyPolyCoeffDef_26 := by
  intro τ g e j ν hν hn h_step_48618
  have ha : aux_sym_388 g ν.leadingCoeff := hν.2 _
  have aux_sym_5406 := (aux_lem_31905 τ τ g 0 ν.leadingCoeff 0).2.2.2.2.2.2.2.1 ha
  by_cases hj : j < ν.natDegree
  · refine ⟨0, C ν.leadingCoeff ^ e * X ^ j, by simp, ?_, by simp,
      fun k => ⟨by simpa using mvpoly_lem_83 _, ?_⟩, fun _ => rfl⟩
    · rw [← C_pow]
      exact (natDegree_C_mul_X_pow_le _ _).trans_lt hj
    · rw [← C_pow, coeff_C_mul_X_pow]
      split_ifs
      exacts [aux_sym_6714 (by nlinarith) (aux_sym_5406 e), mvpoly_lem_83 _]
  obtain ⟨q, r, hqr, hr, hq, hB⟩ := mvpoly_poly_le_lem_46 ν hν.2 hn j
  have hs : (e - j) * g + j * (g + 1) ≤ e * (g + 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h_step_48618
    rw [Nat.add_sub_cancel_left]
    nlinarith
  refine ⟨C (ν.leadingCoeff ^ (e - j)) * q, C (ν.leadingCoeff ^ (e - j)) * r, ?_,
    (natDegree_C_mul_le _ _).trans_lt hr, (natDegree_C_mul_le _ _).trans hq, fun k => ?_,
    fun h => absurd h hj⟩
  · rw [← pow_sub_mul_pow _ h_step_48618, mul_assoc, hqr, C_pow]
    ring
  · simp only [coeff_C_mul]
    exact ⟨aux_sym_6714 hs (aux_lem_8754 (aux_sym_5406 _) (hB k).1),
      aux_sym_6714 hs (aux_lem_8754 (aux_sym_5406 _) (hB k).2)⟩

end aux_sym_5167.aux_sym_3096.aux_sym_7037
