module
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section

noncomputable section

namespace Polynomial

variable {R : Type*} [CommRing R] {μ ι : Type*}

def mvpolyPolyDef_92 (D : ℕ) (y : ι → R[X]) : ι × Fin D → R := fun p => (y p.1).coeff p.2

def matrixSumDef_20 (D : ℕ) (z : ι × Fin D → R) : ι → R[X] := fun i => ∑ d : Fin D, monomial d (z (i, d))

def IsMatrixCoeffMatrixLePred (D E : ℕ) (c : Matrix μ ι R[X]) : Matrix (μ × Fin (D + E)) (ι × Fin D) R :=
  fun p q => if (q.2 : ℕ) ≤ p.2 then (c p.1 q.1).coeff (p.2 - q.2) else 0

theorem polynomial_rings_lt_of_coeff_lem (D : ℕ) (z : ι × Fin D → R) (i : ι) (s : ℕ) :
    (matrixSumDef_20 D z i).coeff s = if h : s < D then z (i, ⟨s, h⟩) else 0 := by
  simp only [matrixSumDef_20, finsetSum_coeff, coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨s, h⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro hbs
      exact hb (Fin.ext hbs)
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right]
    intro hbs
    exact h (hbs ▸ b.2)

theorem deg_lt_lem (D : ℕ) (z : ι × Fin D → R) : mvpolyPolyDef_92 D (matrixSumDef_20 D z) = z := by
  funext p
  rw [mvpolyPolyDef_92, polynomial_rings_lt_of_coeff_lem, dite_eq_left p.2.2]

theorem coeff_deg_lt_lem_6 (D : ℕ) (z : ι × Fin D → R) (i : ι) : (matrixSumDef_20 D z i).degree < D := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [polynomial_rings_lt_of_coeff_lem, dite_eq_right (by omega)]

theorem polynomial_rings_eq_of_deg_lem_10 {D : ℕ} {y : ι → R[X]} (hy : ∀ i, (y i).degree < D) :
    matrixSumDef_20 D (mvpolyPolyDef_92 D y) = y := by
  funext i
  ext s
  rw [polynomial_rings_lt_of_coeff_lem]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_degree_lt ((hy i).trans_le (by exact_mod_cast not_lt.1 h))).symm

theorem polynomial_rings_eq_lem_6766 (D : ℕ) (z w : ι × Fin D → R) :
    matrixSumDef_20 D (z + w) = matrixSumDef_20 D z + matrixSumDef_20 D w := by
  funext i
  ext s
  simp only [Pi.add_apply, coeff_add, polynomial_rings_lt_of_coeff_lem]
  split_ifs <;> simp

theorem polynomial_rings_eq_lem_4814 (D : ℕ) (r : R) (z : ι × Fin D → R) :
    matrixSumDef_20 D (r • z) = C r • matrixSumDef_20 D z := by
  funext i
  ext s
  simp only [Pi.smul_apply, smul_eq_mul, coeff_C_mul, polynomial_rings_lt_of_coeff_lem]
  split_ifs <;> simp

theorem coeff_eq_zero_lem_306 (D : ℕ) : matrixSumDef_20 D (0 : ι × Fin D → R) = 0 := by
  funext i
  ext s
  simp [polynomial_rings_lt_of_coeff_lem]

private theorem coeff_le_lem_72 (p : R[X]) (d s : ℕ) (a : R) :
    (p * monomial d a).coeff s = if d ≤ s then p.coeff (s - d) * a else 0 := by
  rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mul_C]

variable [Fintype ι]

open Matrix

theorem polynomial_rings_eq_of_matrix_nat_deg_lem {D E : ℕ} {c : Matrix μ ι R[X]} (hc : ∀ m i, (c m i).natDegree ≤ E)
    (z : ι × Fin D → R) : c *ᵥ matrixSumDef_20 D z = matrixSumDef_20 (D + E) (IsMatrixCoeffMatrixLePred D E c *ᵥ z) := by
  funext m
  ext s
  have hL : ((c *ᵥ matrixSumDef_20 D z) m).coeff s =
      ∑ i, ∑ d : Fin D, if (d : ℕ) ≤ s then (c m i).coeff (s - d) * z (i, d) else 0 := by
    simp only [mulVec, dotProduct, finsetSum_coeff, matrixSumDef_20, Finset.mul_sum,
      coeff_le_lem_72]
  rw [hL, polynomial_rings_lt_of_coeff_lem]
  split_ifs with h
  · simp only [mulVec, dotProduct, IsMatrixCoeffMatrixLePred, Fintype.sum_prod_type, ite_mul, zero_mul]
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun d _ => ?_
    split_ifs with hd
    · rw [coeff_eq_zero_of_natDegree_lt, zero_mul]
      have := hc m i
      have := d.2
      omega
    · rfl

theorem polynomial_rings_eq_of_matrix_deg_lem {D E : ℕ} {c : Matrix μ ι R[X]} (hc : ∀ m i, (c m i).natDegree ≤ E)
    {y : ι → R[X]} (hy : ∀ i, (y i).degree < D) :
    IsMatrixCoeffMatrixLePred D E c *ᵥ mvpolyPolyDef_92 D y = mvpolyPolyDef_92 (D + E) (c *ᵥ y) := by
  have h := polynomial_rings_eq_of_matrix_nat_deg_lem hc (mvpolyPolyDef_92 D y)
  rw [polynomial_rings_eq_of_deg_lem_10 hy] at h
  rw [h, deg_lt_lem]

end Polynomial

namespace MvPolynomial

variable {k : Type*} [CommRing k] {n : ℕ}

theorem coeff_tot_deg_le_of_mvpoly_poly_lem_14 (f : MvPolynomial (Fin (n + 1)) k) (i : ℕ) :
    ((finSuccEquiv k n f).coeff i).totalDegree ≤ f.totalDegree := by
  by_cases hi : (finSuccEquiv k n f).coeff i = 0
  · rw [hi, totalDegree_zero]
    exact Nat.zero_le _
  · exact (Nat.le_add_right _ _).trans (totalDegree_coeff_finSuccEquiv_add_le f i hi)

theorem nat_deg_tot_deg_le_of_mvpoly_poly_lem_2 (f : MvPolynomial (Fin (n + 1)) k) :
    (finSuccEquiv k n f).natDegree ≤ f.totalDegree := by
  rw [natDegree_finSuccEquiv]
  exact degreeOf_le_totalDegree f 0

theorem nat_deg_tot_deg_le_of_mvpoly_poly_lem_24 (p : Polynomial (MvPolynomial (Fin n) k)) (B : ℕ)
    (h : ∀ i, (p.coeff i).totalDegree ≤ B) : ((finSuccEquiv k n).symm p).totalDegree ≤ p.natDegree + B := by
  set f := (finSuccEquiv k n).symm p with hf
  have hp : finSuccEquiv k n f = p := by simp [hf]
  refine Finset.sup_le fun m hm => ?_
  have hm' : m.tail ∈ ((finSuccEquiv k n f).coeff (m 0)).support := by
    rw [mem_support_coeff_finSuccEquiv, Finsupp.cons_tail]
    exact hm
  rw [hp] at hm'
  have h0 : m 0 ≤ p.natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero fun h0 => ?_
    rw [h0] at hm'
    simp at hm'
  have h1 : (m.tail.sum fun _ e => e) ≤ B := (le_totalDegree hm').trans (h _)
  have h2 : (m.sum fun _ e => e) = m 0 + m.tail.sum fun _ e => e := by
    conv_lhs => rw [← Finsupp.cons_tail m]
    rw [Finsupp.sum_cons]
  omega

end MvPolynomial
