module
public import Proofs.WittSubspace.EffectiveFormMvpolyPolyMvpoly
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm
open Polynomial Arithmetic2.V.EffectiveForm

variable {τ : Type}

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 τ τ g g' P 0).1 h hP

private theorem mvpoly_poly_le_lem_90 (g : ℕ) : Bounded2 g (0 : MvPolynomial τ ℤ) :=
  (combinatorics_graph_eq_lem_6106 τ τ g g 0 0).2.1

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1126 {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) :=
  (combinatorics_graph_eq_lem_6106 τ τ g g P Q).2.2.2.2.2.1 hP hQ

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {g g' : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 τ τ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem coeff_prop_of_mvpoly_poly_lem_4 {B : ℕ} {p : Polynomial (MvPolynomial τ ℤ)}
    (h : ∀ k, Bounded2 B (p.coeff k)) (k : ℕ) : Bounded2 B ((X * p).coeff k) := by
  cases k with
  | zero => simpa using mvpoly_poly_le_lem_90 B
  | succ k => simpa [coeff_X_mul] using h k

private theorem mvpoly_poly_coeff_prop_lem_12 {B : ℕ} {t : MvPolynomial τ ℤ} (h : Bounded2 B t) (k : ℕ) :
    Bounded2 B ((C t : Polynomial (MvPolynomial τ ℤ)).coeff k) := by
  rw [coeff_C]
  split_ifs
  exacts [h, mvpoly_poly_le_lem_90 B]

private theorem mvpoly_poly_coeff_le_lem_102 {g : ℕ} (ν : Polynomial (MvPolynomial τ ℤ))
    (hν : ∀ k, Bounded2 g (ν.coeff k)) (hn : 0 < ν.natDegree) (j : ℕ) :
    ∃ q r : Polynomial (MvPolynomial τ ℤ), C ν.leadingCoeff ^ j * X ^ j = q * ν + r ∧
      r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
      ∀ k, Bounded2 (j * (g + 1)) (q.coeff k) ∧ Bounded2 (j * (g + 1)) (r.coeff k) := by
  induction j with
  | zero =>
    refine ⟨0, 1, by simp, by simpa using hn, by simp, fun k => ⟨by simpa using mvpoly_poly_le_lem_90 0, ?_⟩⟩
    simpa using mvpoly_poly_coeff_prop_lem_12 ((combinatorics_graph_eq_lem_6106 τ τ 0 0 0 0).2.2.2.1 1 (by simp)) k
  | succ j ih =>
    obtain ⟨q, r, hqr, hr, hq, hB⟩ := ih
    set a := ν.leadingCoeff
    set n := ν.natDegree
    set t := r.coeff (n - 1)
    have ha : Bounded2 g a := hν n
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
      refine ⟨polynomial_rings_prop_of_mvpoly_poly_lem_1126 (polynomial_rings_prop_of_mvpoly_poly_lem_300 ha (coeff_prop_of_mvpoly_poly_lem_4                     (fun k => (hB k).1) k))
        (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_coeff_prop_lem_12 (hB (n - 1)).2            k)),
        polynomial_rings_prop_of_mvpoly_poly_lem_1126 (polynomial_rings_prop_of_mvpoly_poly_lem_300 ha (coeff_prop_of_mvpoly_poly_lem_4 (fun k                    => (hB k).2) k)) ?_⟩
      exact (combinatorics_graph_eq_lem_6106 τ τ _ 0 _ 0).2.2.2.2.1
        (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hB (n - 1)).2 (hν        k)))

theorem polynomial_rings_eq_lem_7230 : MvpolyPolyCoeffStruct62 := by
  intro τ g e j ν hν hn h_le_hyp_13486
  have ha : Bounded2 g ν.leadingCoeff := hν.2 _
  have deriv_coeff_nat_deg_le_lem_6 := (combinatorics_graph_eq_lem_6106 τ τ g 0 ν.leadingCoeff 0).2.2.2.2.2.2.2.1 ha
  by_cases hj : j < ν.natDegree
  · refine ⟨0, C ν.leadingCoeff ^ e * X ^ j, by simp, ?_, by simp,
      fun k => ⟨by simpa using mvpoly_poly_le_lem_90 _, ?_⟩, fun _ => rfl⟩
    · rw [← C_pow]
      exact (natDegree_C_mul_X_pow_le _ _).trans_lt hj
    · rw [← C_pow, coeff_C_mul_X_pow]
      split_ifs
      exacts [witt_subspace_prop_of_mvpoly_poly_lem_190 (by nlinarith) (deriv_coeff_nat_deg_le_lem_6 e), mvpoly_poly_le_lem_90 _]
  obtain ⟨q, r, hqr, hr, hq, hB⟩ := mvpoly_poly_coeff_le_lem_102 ν hν.2 hn j
  have hs : (e - j) * g + j * (g + 1) ≤ e * (g + 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h_le_hyp_13486
    rw [Nat.add_sub_cancel_left]
    nlinarith
  refine ⟨C (ν.leadingCoeff ^ (e - j)) * q, C (ν.leadingCoeff ^ (e - j)) * r, ?_,
    (natDegree_C_mul_le _ _).trans_lt hr, (natDegree_C_mul_le _ _).trans hq, fun k => ?_,
    fun h => absurd h hj⟩
  · rw [← pow_sub_mul_pow _ h_le_hyp_13486, mul_assoc, hqr, C_pow]
    ring
  · simp only [coeff_C_mul]
    exact ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 hs (polynomial_rings_prop_of_mvpoly_poly_lem_300 (deriv_coeff_nat_deg_le_lem_6 _) (hB k).1),
      witt_subspace_prop_of_mvpoly_poly_lem_190 hs (polynomial_rings_prop_of_mvpoly_poly_lem_300 (deriv_coeff_nat_deg_le_lem_6 _) (hB k).2)⟩

end Arithmetic2.CurveReduction.EffectiveForm
