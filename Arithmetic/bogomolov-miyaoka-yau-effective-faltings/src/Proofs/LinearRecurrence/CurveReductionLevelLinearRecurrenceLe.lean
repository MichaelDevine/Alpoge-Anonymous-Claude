module
public import Proofs.CombinatoricsGraph.CurveReductionDivisionCoeffNatDeg
public import Proofs.ArtinGalois.CurveReductionAlgebraArtinGaloisNs2758

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace IsSubadditiveTensorNorm

section Level
variable {R : Type} [CommRing R] (ν : IsSubadditiveTensorNorm R) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b n m : ℕ} {p q : R[X]}
include hG

private theorem linear_recurrence_le_lem_96 (hp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b) (hq : ν.witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ G^[i] b)
    (k l : Fin (m + n)) : ν.size (sylvester p q m n k l) ≤ G^[i + 1] b := by
  induction l using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    exact ν.combinatorics_graph_le_lem_2024 hG (ν.coeff_abs_le_of_finrank_lem hG hq _) (ν.convex_measure_le_lem_52 hG)
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    exact ν.combinatorics_graph_le_lem_2024 hG (ν.coeff_abs_le_of_finrank_lem hG hp _) (ν.convex_measure_le_lem_52 hG)

private theorem linear_recurrence_le_of_deg_lem {N j : ℕ} (f : R[X]_N) (hN : N ≤ G^[j] b)
    (hf : ∀ k, ν.size ((degreeLT.basis R N).repr f k) ≤ G^[j] b) : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (f : R[X]) ≤ G^[j + 1] b := by
  have IsPolyCoeffNatDegLePred6 : (f : R[X]).degree < N := mem_degreeLT.1 f.2
  refine ν.core_arithmetic_le_of_coeff_nat_deg_lem_4 hG ?_ fun k => ?_
  · exact (natDegree_le_of_degree_le IsPolyCoeffNatDegLePred6.le).trans hN
  · by_cases hk : k < N
    · simpa using hf ⟨k, hk⟩
    · rw [coeff_eq_zero_of_degree_lt (IsPolyCoeffNatDegLePred6.trans_le (by exact_mod_cast not_lt.1 hk))]
      exact ν.convex_measure_le_lem_52 hG

theorem linear_recurrence_le_lem_6 (hp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b) (hq : ν.witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (hn : n ≤ G^[i] b) : ν.size (resultant p q m n) ≤ G^[i + 5] b := by
  have h := ν.det_card_le_of_matrix_lem hG (hG.card_le_lem_784 (hG.log_le_lem_14 hm hn)) (ν.linear_recurrence_le_lem_96 hG hp hq)
  exact hG.up h (by omega)

theorem deg_le_of_nat_deg_lem (hp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b) (hq : ν.witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (hn : n ≤ G^[i] b) (matrix_linear_eq_lem_7668 : p.natDegree ≤ m) (matrix_linear_lt_lem_254 : q.natDegree ≤ n) (h : m ≠ 0 ∨ n ≠ 0) :
    ∃ u v : R[X], u.degree < n ∧ v.degree < m ∧ p * u + q * v = C (resultant p q m n) ∧
      ν.witt_subspace_eq_of_mvpoly_poly_lem.size u ≤ G^[i + 9] b ∧ ν.witt_subspace_eq_of_mvpoly_poly_lem.size v ≤ G^[i + 9] b := by
  have h1 : (1 : R[X]) ∈ degreeLT R (m + n) := by
    rw [mem_degreeLT]
    refine degree_one_le.trans_lt ?_
    exact_mod_cast Nat.pos_of_ne_zero (by omega)
  set w := adjSylvester (m := m) (n := n) p q ⟨1, h1⟩ with hw
  have heq : ((sylvesterMap p q matrix_linear_eq_lem_7668 matrix_linear_lt_lem_254 w)).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester p q matrix_linear_eq_lem_7668 matrix_linear_lt_lem_254) ⟨1, h1⟩).1)
  have hsum : p * (w.2 : R[X]) + q * (w.1 : R[X]) = C (resultant p q m n) := by
    simpa [Algebra.smul_def] using heq
  have hcard : Nat.card (Fin (m + n)) ≤ G^[i + 4] b :=
    hG.card_le_lem_784 (hG.up (hG.log_le_lem_14 hm hn) (by omega))
  have hrep : ∀ j, ν.size ((((degreeLT.basis R m).prod (degreeLT.basis R n)).reindex finSumFinEquiv).repr w j)
      ≤ G^[i + 6] b := by
    intro j
    rw [hw, adjSylvester, Matrix.repr_toLin]
    refine ν.combinatorics_graph_le_of_matrix_card_lem hG hcard (fun k l => ?_) (fun l => ?_) j
    · exact ν.combinatorics_graph_le_of_matrix_card_lem_2 hG (hG.card_le_lem_784 (hG.log_le_lem_14 hm hn)) (ν.linear_recurrence_le_lem_96 hG hp hq) k l
    · rw [degreeLT.basis_repr, coeff_one]
      exact ν.combinatorics_graph_le_lem_2024 hG (ν.matrix_linear_le_lem_14 hG) (ν.convex_measure_le_lem_52 hG)
  refine ⟨w.2, w.1, mem_degreeLT.1 w.2.2, mem_degreeLT.1 w.1.2, hsum, ?_, ?_⟩
  · refine hG.up (ν.linear_recurrence_le_of_deg_lem hG w.2 (hG.up (j := i + 6) hn (by omega)) fun k => ?_) (by omega)
    have := hrep (finSumFinEquiv (Sum.inr k))
    rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inr] at this
  · refine hG.up (ν.linear_recurrence_le_of_deg_lem hG w.1 (hG.up (j := i + 6) hm (by omega)) fun k => ?_) (by omega)
    have := hrep (finSumFinEquiv (Sum.inl k))
    rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inl] at this

theorem linear_recurrence_le_of_matrix_card_lem {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) : ν.witt_subspace_eq_of_mvpoly_poly_lem.size M.charpoly ≤ G^[i + 6] b := by
  have h_step_hyp_1538 : ∀ k l, ν.witt_subspace_eq_of_mvpoly_poly_lem.size (M.charmatrix k l) ≤ G^[i + 2] b := by
    intro k l
    rw [Matrix.charmatrix_apply]
    refine ν.witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_32 hG ?_ (hG.up (ν.core_arithmetic_le_lem_4586 hG (hM k l)) (by omega))
    rw [Matrix.diagonal_apply]
    exact ν.witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_2024 hG (ν.core_arithmetic_le_lem_4300 hG) (ν.witt_subspace_eq_of_mvpoly_poly_lem.convex_measure_le_lem_52 hG)
  exact hG.up (ν.witt_subspace_eq_of_mvpoly_poly_lem.det_card_le_of_matrix_lem hG (hG.up hα (by omega)) h_step_hyp_1538) (by omega)

theorem linear_recurrence_le_lem_50 {E : R[X][Y]} (hn : n ≤ G^[i] b) (hE : ν.CombinatoricsGraphNs350.size E ≤ G^[i] b) :
    ν.witt_subspace_eq_of_mvpoly_poly_lem.size (derivDef_84 n E) ≤ G^[i + 9] b := by
  have hd : ν.witt_subspace_eq_of_mvpoly_poly_lem.witt_subspace_eq_of_mvpoly_poly_lem.size (derivative E) ≤ G^[i + 4] b := ν.witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG hE
  have h := ν.witt_subspace_eq_of_mvpoly_poly_lem.linear_recurrence_le_lem_6 hG (hG.up hE (by omega)) hd (hG.up hn (by omega))
    (hG.combinatorics_graph_le_lem_32 (y := 1) (hG.up hn (by omega)))
  simpa [derivDef_84] using h

theorem linear_recurrence_le_lem_100 [Algebra ℚ R] (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) (hn : n ≤ G^[i] b)
    (hp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b) : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (matrixDerivCoeffDef n p) ≤ G^[i + 22] b := by
  have hc : ν.size (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) ≤ G^[i + 1] b := by
    have := hν (n + 1)
    push_cast at this
    exact this.trans (hG.combinatorics_graph_le_lem_26 hn)
  have log_height_le_lem_26 : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (C (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) * derivative p) ≤ G^[i + 5] b :=
    ν.witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG (hG.up (ν.core_arithmetic_le_lem_4586 hG hc) (by omega)) (ν.deriv_coeff_eq_lem_20 hG hp)
  have h_step_hyp_1538 : ∀ k l : Fin n, ν.size (((p * X ^ (l : ℕ)) %ₘ
      (C (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) * derivative p)).coeff k) ≤ G^[i + 14] b := by
    intro k l
    have hX : ν.witt_subspace_eq_of_mvpoly_poly_lem.size ((X : R[X]) ^ (l : ℕ)) ≤ G^[i + 2] b :=
      ν.witt_subspace_eq_of_mvpoly_poly_lem.artin_galois_le_of_nat_deg_lem hG (ν.core_arithmetic_le_lem_4300 hG) (hG.up (l.2.le.trans hn) (by omega))
    have hmul : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (p * X ^ (l : ℕ)) ≤ G^[i + 3] b :=
      ν.witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG (hG.up hp (by omega)) hX
    exact ν.coeff_abs_le_of_finrank_lem hG (ν.combinatorics_graph_le_lem_2078 hG (hG.up hmul (by omega)) log_height_le_lem_26) k
  have h := ν.linear_recurrence_le_of_matrix_card_lem hG (hG.card_le_lem_784 (hG.up hn (by omega))) h_step_hyp_1538
  exact hG.up h (by omega)

end Level

private theorem linear_recurrence_le_lem_10 {R : Type} [CommRing R] [Algebra ℚ R] (ν : IsSubadditiveTensorNorm R) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G)
    (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) (r : ℕ) :
    ∀ (i b : ℕ) (p : R[X]), r ≤ G^[i] b → ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b →
      ν.witt_subspace_eq_of_mvpoly_poly_lem.size (absDef_494 r p) ≤ G^[26 * r + i + 1] b ∧
        ∀ a, ν.size (absDef_94 r p a) ≤ G^[26 * r + i + 1] b := by
  induction r with
  | zero =>
    intro i b p _ _
    refine ⟨?_, fun a => a.elim0⟩
    simpa [absDef_494] using ν.core_arithmetic_le_lem_4300 hG (i := i) (b := b)
  | succ r ih =>
    intro i b p hr hp
    have hs := ν.linear_recurrence_le_lem_100 hG hν ((Nat.le_succ r).trans hr) hp
    obtain ⟨h₁, h₂⟩ := ih (i + 22) b (matrixDerivCoeffDef r p) (hG.up ((Nat.le_succ r).trans hr) (by omega)) hs
    have h_step_hyp_24042 : 26 * r + (i + 22) + 1 ≤ 26 * (r + 1) + i + 1 - 4 := by omega
    have hp' : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[26 * (r + 1) + i + 1 - 4] b := hG.up hp (by omega)
    have h₁' := hG.up h₁ h_step_hyp_24042
    refine ⟨?_, fun a => ?_⟩
    · have := ν.sum_eq_lem_1878 hG h₁' hp'
      simp only [absDef_494]
      exact hG.up this (by omega)
    · refine Fin.cases ?_ (fun a => ?_) a
      · have := ν.artin_galois_exists_lem_222 hG h₁' (ν.convex_measure_le_lem_52 hG)
        simp only [absDef_94, Fin.cons_zero]
        exact hG.up this (by omega)
      · simp only [absDef_94, Fin.cons_succ]
        exact hG.up (h₂ a) (by omega)

theorem linear_recurrence_le_lem_92 {R : Type} [CommRing R] [Algebra ℚ R] (ν : IsSubadditiveTensorNorm R) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G)
    (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) {b r : ℕ} {p : R[X]} (hr : r ≤ b)
    (hp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ b) :
    ν.witt_subspace_eq_of_mvpoly_poly_lem.size (absDef_494 r p) ≤ jump G b ∧ ∀ a, ν.size (absDef_94 r p a) ≤ jump G b := by
  obtain ⟨h₁, h₂⟩ := linear_recurrence_le_lem_10 ν hG hν r 0 b p hr hp
  have hle : 26 * r + 0 + 1 ≤ G^[99] b :=
    hG.up (hG.combinatorics_graph_le_lem_26 (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := 0) (x := 26) (by norm_num)) (hG.core_arithmetic_le_lem_78 2 hr))) (by norm_num)
  exact ⟨h₁.trans (hG.core_arithmetic_le_lem_3712 hle), fun a => (h₂ a).trans (hG.core_arithmetic_le_lem_3712 hle)⟩

end IsSubadditiveTensorNorm

end Arithmetic2.CurveReduction
