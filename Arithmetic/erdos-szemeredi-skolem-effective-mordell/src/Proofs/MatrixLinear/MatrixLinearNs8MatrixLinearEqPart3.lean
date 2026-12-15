module
public import Proofs.PolynomialRings.MatrixLinearNs8PolynomialRingsStruct128

@[expose] public section

universe u

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι B : Type*} [CommRing B]

private lemma matrix_linear_eq_of_mvpoly_poly_lem_598 {φ ψ : MvPolynomial ι B} {n m : ℕ}
    (hφ : φ.IsHomogeneous n) (h : n ≤ m) :
    homogeneousComponent m (φ * ψ) = φ * homogeneousComponent (m - n) ψ := by
  rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_le (homogeneousSubmodule ι B) hφ h

private lemma matrix_linear_eq_zero_of_mvpoly_poly_lem_60 {φ ψ : MvPolynomial ι B} {n m : ℕ}
    (hφ : φ.IsHomogeneous n) (h : m < n) : homogeneousComponent m (φ * ψ) = 0 := by
  rw [← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le (homogeneousSubmodule ι B) hφ
    (not_le.2 h)

private noncomputable def IsMvpolyPolySubmoduleIffPred (e : ℤ) : Submodule B (MvPolynomial ι B) :=
  if 0 ≤ e then homogeneousSubmodule ι B e.toNat else ⊥

private lemma coeff_deg_iff_of_mvpoly_poly_lem (C : MatrixLinearNs2248 ι B) {j : ℕ} {d : ℤ}
    {v : Fin (C.rank j) → MvPolynomial ι B} :
    v ∈ C.abs_exists_lem_108 j d ↔ ∀ l, v l ∈ IsMvpolyPolySubmoduleIffPred (d - C.twist j l) := by
  simp [MatrixLinearNs2248.abs_exists_lem_108, IsMvpolyPolySubmoduleIffPred, Submodule.mem_pi]

private lemma matrix_linear_prop_of_mvpoly_poly_lem_388 {e : ℤ} {p : MvPolynomial ι B}
    (hp : p ∈ IsMvpolyPolySubmoduleIffPred e) (he : 0 ≤ e) : p.IsHomogeneous e.toNat := by
  simpa [IsMvpolyPolySubmoduleIffPred, he] using hp

private lemma matrix_linear_eq_zero_of_mvpoly_poly_lem_114 {e : ℤ} {p : MvPolynomial ι B}
    (hp : p ∈ IsMvpolyPolySubmoduleIffPred e) (he : e < 0) : p = 0 := by
  simpa [IsMvpolyPolySubmoduleIffPred, not_le.2 he] using hp

private lemma matrix_linear_mem_of_mvpoly_poly_lem_176 {a p : MvPolynomial ι B} {s t d : ℤ}
    (ha : a ≠ 0 → ∃ n : ℕ, (n : ℤ) = s - t ∧ a.IsHomogeneous n)
    (hp : p ∈ IsMvpolyPolySubmoduleIffPred (d - s)) : a * p ∈ IsMvpolyPolySubmoduleIffPred (d - t) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  obtain ⟨n, hn, hna⟩ := ha ha0
  rcases lt_or_ge (d - s) 0 with hs | hs
  · simp [matrix_linear_eq_zero_of_mvpoly_poly_lem_114 hp hs]
  have hpe := matrix_linear_prop_of_mvpoly_poly_lem_388 hp hs
  have ht : 0 ≤ d - t := by omega
  simp only [IsMvpolyPolySubmoduleIffPred, ht, ↓reduceIte, mem_homogeneousSubmodule]
  convert hna.mul hpe using 1
  omega

private lemma matrix_linear_mem_of_mvpoly_poly_lem_8 (C : MatrixLinearNs2248 ι B) (j : ℕ) {d : ℤ}
    {v : Fin (C.rank (j + 1)) → MvPolynomial ι B} (core_arithmetic_eq_lem_15176 : v ∈ C.abs_exists_lem_108 (j + 1) d) :
    (C.diff j).mulVec v ∈ C.abs_exists_lem_108 j d := by
  rw [coeff_deg_iff_of_mvpoly_poly_lem] at core_arithmetic_eq_lem_15176 ⊢
  intro k
  rw [Matrix.mulVec, dotProduct]
  exact Submodule.sum_mem _ fun l _ ↦ matrix_linear_mem_of_mvpoly_poly_lem_176 (C.homogeneous j k l) (core_arithmetic_eq_lem_15176 l)

private lemma matrix_linear_exists_of_mvpoly_poly_lem_68 (C : MatrixLinearNs2248 ι B) (j : ℕ) {d : ℤ}
    {v : Fin (C.rank (j + 1)) → MvPolynomial ι B} (core_arithmetic_eq_lem_15176 : v ∈ C.abs_exists_lem_108 (j + 1) d)
    {u : Fin (C.rank (j + 2)) → MvPolynomial ι B} (hu : (C.diff (j + 1)).mulVec u = v) :
    ∃ u' ∈ C.abs_exists_lem_108 (j + 2) d, (C.diff (j + 1)).mulVec u' = v := by
  classical
  set u' : Fin (C.rank (j + 2)) → MvPolynomial ι B := fun l ↦
    if 0 ≤ d - C.twist (j + 2) l then homogeneousComponent (d - C.twist (j + 2) l).toNat (u l)
    else 0
  have hmem : u' ∈ C.abs_exists_lem_108 (j + 2) d := by
    rw [coeff_deg_iff_of_mvpoly_poly_lem]
    intro l
    by_cases hl : 0 ≤ d - C.twist (j + 2) l
    · simp only [u', hl, ↓reduceIte, IsMvpolyPolySubmoduleIffPred, mem_homogeneousSubmodule]
      exact homogeneousComponent_isHomogeneous _ _
    · simp only [u', hl, ↓reduceIte]
      exact zero_mem _
  refine ⟨u', hmem, funext fun k ↦ ?_⟩
  have h_step_hyp_11634 := (coeff_deg_iff_of_mvpoly_poly_lem C).1 core_arithmetic_eq_lem_15176 k
  have hwk := (coeff_deg_iff_of_mvpoly_poly_lem C).1 (matrix_linear_mem_of_mvpoly_poly_lem_8 C (j + 1) hmem) k
  rcases lt_or_ge (d - C.twist (j + 1) k) 0 with hk | hk
  · rw [matrix_linear_eq_zero_of_mvpoly_poly_lem_114 hwk hk, matrix_linear_eq_zero_of_mvpoly_poly_lem_114 h_step_hyp_11634 hk]
  rw [← homogeneousComponent_eq_self (matrix_linear_prop_of_mvpoly_poly_lem_388 h_step_hyp_11634 hk), ← hu]
  simp only [Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases eq_or_ne (C.diff (j + 1) k l) 0 with h0 | h0
  · simp [h0]
  obtain ⟨n, hn, artin_galois_exists_lem_838⟩ := C.homogeneous (j + 1) k l h0
  replace hn : (n : ℤ) = C.twist (j + 2) l - C.twist (j + 1) k := hn
  rcases lt_or_ge (d - C.twist (j + 1) k).toNat n with hlt | hle
  · have hl : ¬0 ≤ d - C.twist (j + 2) l := by omega
    rw [matrix_linear_eq_zero_of_mvpoly_poly_lem_60 artin_galois_exists_lem_838 hlt]
    simp only [u', hl, ↓reduceIte, mul_zero]
  · have hl : 0 ≤ d - C.twist (j + 2) l := by omega
    rw [matrix_linear_eq_of_mvpoly_poly_lem_598 artin_galois_exists_lem_838 hle]
    simp only [u', hl, ↓reduceIte]
    congr 3
    omega

theorem matrix_linear_eq_lem_10872 : PolynomialRingsStruct216.{u} := by
  intro ι B _ _ C j
  refine ⟨fun d v core_arithmetic_eq_lem_15176 ↦ matrix_linear_mem_of_mvpoly_poly_lem_8 C j core_arithmetic_eq_lem_15176, fun d₀ ↦ ⟨fun h d hd v core_arithmetic_eq_lem_15176 abs_sum_le_lem_246 ↦ ?_, ?_⟩⟩
  · obtain ⟨u, hu⟩ := h d hd v core_arithmetic_eq_lem_15176 abs_sum_le_lem_246
    exact matrix_linear_exists_of_mvpoly_poly_lem_68 C j core_arithmetic_eq_lem_15176 hu
  · intro h d hd v core_arithmetic_eq_lem_15176 abs_sum_le_lem_246
    obtain ⟨u, -, hu⟩ := h d hd v core_arithmetic_eq_lem_15176 abs_sum_le_lem_246
    exact ⟨u, hu⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs8
