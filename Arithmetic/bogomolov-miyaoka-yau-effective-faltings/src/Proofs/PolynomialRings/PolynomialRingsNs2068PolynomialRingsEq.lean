import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs2068

variable {R : Type} [CommRing R]

private lemma polynomial_rings_eq_lem_646 (r : R) (f : R⸨X⸩) : r • f = algebraMap R R⸨X⸩ r * f := by
  rw [show algebraMap R R⸨X⸩ r = HahnSeries.single 0 r by simp [HahnSeries.algebraMap_apply'],
    HahnSeries.single_zero_mul_eq_smul]

private def mvpolyPolyDef_320 (l : Fin 3 → R) : PolynomialRingsNs232 R := ∑ i, C (l i) * MvPolynomial.X i

private lemma sum_eq_lem_2470 (l : Fin 3 → R) : (mvpolyPolyDef_320 l).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (l i) i

private lemma sum_eq_lem_678 (X : Fin 3 → R⸨X⸩) (l : Fin 3 → R) :
    aeval X (mvpolyPolyDef_320 l) = ∑ i, l i • X i := by
  simp only [mvpolyPolyDef_320, map_sum, map_mul, aeval_C, aeval_X, polynomial_rings_eq_lem_646]

private def mvpolyPolyDef_264 (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ where
  carrier := {y | LinearRecurrenceNs X y}
  algebraMap_mem' r := fun l _ => ⟨0, C r, isHomogeneous_C _ _, by simp⟩
  add_mem' := by
    intro a b ha hb l hl
    obtain ⟨n₁, H₁, hH₁, e₁⟩ := ha l hl
    obtain ⟨n₂, H₂, hH₂, e₂⟩ := hb l hl
    refine ⟨n₁ + n₂, H₁ * mvpolyPolyDef_320 l ^ n₂ + H₂ * mvpolyPolyDef_320 l ^ n₁, ?_, ?_⟩
    · refine IsHomogeneous.add ?_ ?_
      · simpa using hH₁.mul ((sum_eq_lem_2470 l).pow n₂)
      · simpa [add_comm] using hH₂.mul ((sum_eq_lem_2470 l).pow n₁)
    · simp only [map_add, map_mul, map_pow, sum_eq_lem_678, ← e₁, ← e₂]
      ring
  mul_mem' := by
    intro a b ha hb l hl
    obtain ⟨n₁, H₁, hH₁, e₁⟩ := ha l hl
    obtain ⟨n₂, H₂, hH₂, e₂⟩ := hb l hl
    refine ⟨n₁ + n₂, H₁ * H₂, hH₁.mul hH₂, ?_⟩
    simp only [map_mul, ← e₁, ← e₂]
    ring

theorem polynomial_rings_iff_lem_80 (X : Fin 3 → R⸨X⸩) (y : R⸨X⸩) : y ∈ lin_indep_eq_lem X ↔ LinearRecurrenceNs X y := by
  have : lin_indep_eq_lem X = mvpolyPolyDef_264 X := Algebra.adjoin_eq (mvpolyPolyDef_264 X)
  rw [this]
  rfl

private lemma polynomial_rings_eq_of_coeff_sum_lem_2 {X : Fin 3 → R⸨X⸩} {z : R⸨X⸩} (ψ : R⸨X⸩ →ₐ[R] R⸨X⸩)
    (hc : ∀ l : Fin 3 → R, ∑ i, l i * (ψ (X i)).coeff 0 = 0 → ∑ i, l i * (X i).coeff 0 = 0)
    (hz : LinearRecurrenceNs X z) : LinearRecurrenceNs (fun i => ψ (X i)) (ψ z) := by
  intro l hl
  obtain ⟨n, H, hH, e⟩ := hz l (hc l hl)
  refine ⟨n, H, hH, ?_⟩
  have h1 := congrArg ψ e
  simp only [polynomial_rings_eq_lem_646, map_mul, map_pow, map_sum, AlgHom.commutes, comp_aeval_apply] at h1 ⊢
  exact h1

theorem polynomial_rings_eq_of_coeff_lem_8 (X : Fin 3 → R⸨X⸩) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩)
    (h : ∀ i, (Φ (X i)).coeff 0 = (X i).coeff 0) :
    (lin_indep_eq_lem X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = lin_indep_eq_lem (Φ ∘ X) := by
  ext y
  rw [Subalgebra.mem_map, polynomial_rings_iff_lem_80]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [polynomial_rings_iff_lem_80] at hz
    exact polynomial_rings_eq_of_coeff_sum_lem_2 (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (fun l hl => by simpa [h] using hl) hz
  · intro hy
    refine ⟨Φ.symm y, ?_, by simp⟩
    rw [polynomial_rings_iff_lem_80]
    have := polynomial_rings_eq_of_coeff_sum_lem_2 (Φ.symm : R⸨X⸩ →ₐ[R] R⸨X⸩) (X := Φ ∘ X)
      (fun l hl => by simpa [h] using hl) hy
    simpa using this

private lemma matrix_linear_eq_of_mvpoly_poly_lem_186 {n : ℕ} {H : PolynomialRingsNs232 R} (hH : H.IsHomogeneous n)
    (X : Fin 3 → R⸨X⸩) (u : R⸨X⸩) : aeval (fun i => u * X i) H = u ^ n * aeval X H := by
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 := hH (mem_support_iff.mp hd)
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← IsPolyCoeffNatDegLePred6, Finsupp.weight_apply]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum]
  ring

theorem polynomial_rings_eq_of_coeff_lem_2 (X : Fin 3 → R⸨X⸩) (u : R⸨X⸩) (hu : IsUnit u)
    (h : ∀ i, (u * X i).coeff 0 = (X i).coeff 0) : lin_indep_eq_lem (fun i => u * X i) = lin_indep_eq_lem X := by
  ext y
  rw [polynomial_rings_iff_lem_80, polynomial_rings_iff_lem_80]
  have hs : ∀ l : Fin 3 → R, ∑ i, l i • (u * X i) = u * ∑ i, l i • X i := fun l => by
    simp only [polynomial_rings_eq_lem_646, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro hy l hl
    obtain ⟨n, H, hH, e⟩ := hy l (by simpa [h] using hl)
    refine ⟨n, H, hH, ?_⟩
    rw [hs, mul_pow, matrix_linear_eq_of_mvpoly_poly_lem_186 hH, mul_left_comm] at e
    exact (hu.pow n).mul_left_cancel e
  · intro hy l hl
    obtain ⟨n, H, hH, e⟩ := hy l (by simpa [h] using hl)
    refine ⟨n, H, hH, ?_⟩
    rw [hs, mul_pow, matrix_linear_eq_of_mvpoly_poly_lem_186 hH, mul_left_comm, e]

private lemma coeff_sum_eq_of_matrix_lem (A : Matrix (Fin 3) (Fin 3) R) (X : Fin 3 → R⸨X⸩) (i : Fin 3) :
    ((A.map (algebraMap R R⸨X⸩) *ᵥ X) i).coeff 0 = ∑ j, A i j * (X j).coeff 0 := by
  simp only [mulVec, dotProduct, Matrix.map_apply, HahnSeries.coeff_sum, ← polynomial_rings_eq_lem_646, HahnSeries.coeff_smul,
    smul_eq_mul]

private lemma polynomial_rings_prop_of_matrix_lem_4 {X : Fin 3 → R⸨X⸩} {y : R⸨X⸩} (A B : Matrix (Fin 3) (Fin 3) R)
    (hBA : B * A = 1) (hy : LinearRecurrenceNs X y) : LinearRecurrenceNs (A.map (algebraMap R R⸨X⸩) *ᵥ X) y := by
  intro l hl
  have hl' : ∑ j, (Aᵀ *ᵥ l) j * (X j).coeff 0 = 0 := by
    rw [← hl]
    simp only [coeff_sum_eq_of_matrix_lem]
    simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨n, H, hH, e⟩ := hy _ hl'
  refine ⟨n, aeval (B.map C *ᵥ MvPolynomial.X) H, ?_, ?_⟩
  · have hg : ∀ i, ((B.map C *ᵥ MvPolynomial.X) i : PolynomialRingsNs232 R).IsHomogeneous 1 := fun i => by
      simp only [mulVec, dotProduct, Matrix.map_apply]
      exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (B i j) j
    have := hH.aeval _ hg
    rwa [one_mul] at this
  · have matrixLinearDef_1242 : ∑ i, l i • (A.map (algebraMap R R⸨X⸩) *ᵥ X) i = ∑ j, (Aᵀ *ᵥ l) j • X j := by
      simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply, polynomial_rings_eq_lem_646, map_sum,
        map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [matrixLinearDef_1242, e, comp_aeval_apply]
    refine congrArg (fun g : Fin 3 → R⸨X⸩ => aeval g H) (funext fun i => ?_)
    have h_eq_hyp_5996 : (B.map (algebraMap R R⸨X⸩) *ᵥ (A.map (algebraMap R R⸨X⸩) *ᵥ X)) = X := by
      rw [mulVec_mulVec, ← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero _) (map_one _),
        one_mulVec]
    have hi : aeval (A.map (algebraMap R R⸨X⸩) *ᵥ X) ((B.map C *ᵥ MvPolynomial.X) i) =
        (B.map (algebraMap R R⸨X⸩) *ᵥ (A.map (algebraMap R R⸨X⸩) *ᵥ X)) i := by
      simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, aeval_C, aeval_X]
    rw [hi, h_eq_hyp_5996]

theorem polynomial_rings_eq_lem_6194 (X : Fin 3 → R⸨X⸩) (M : GL (Fin 3) R) :
    lin_indep_eq_lem (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = lin_indep_eq_lem X := by
  ext y
  rw [polynomial_rings_iff_lem_80, polynomial_rings_iff_lem_80]
  constructor
  · intro hy
    have h := polynomial_rings_prop_of_matrix_lem_4 (M⁻¹).1 M.1 (by simp) hy
    rwa [mulVec_mulVec, ← Matrix.map_mul, show (M⁻¹).1 * M.1 = 1 by simp,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec] at h
  · exact polynomial_rings_prop_of_matrix_lem_4 M.1 (M⁻¹).1 (by simp)

end Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs2068
