import Proofs.General.AuxLemmas912

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.MvpolyLaurentNs15

variable {R : Type} [CommRing R]

private lemma laurent_alg_hom_eq_lem_5 (r : R) (f : R⸨X⸩) : r • f = algebraMap R R⸨X⸩ r * f := by
  rw [show algebraMap R R⸨X⸩ r = HahnSeries.single 0 r by simp [HahnSeries.algebraMap_apply'],
    HahnSeries.single_zero_mul_eq_smul]

private def aux_sym_2463 (l : Fin 3 → R) : AuxNs781 R := ∑ i, C (l i) * MvPolynomial.X i

private lemma aux_lem_31281 (l : Fin 3 → R) : (aux_sym_2463 l).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (l i) i

private lemma aeval_lem_17 (X : Fin 3 → R⸨X⸩) (l : Fin 3 → R) :
    aeval X (aux_sym_2463 l) = ∑ i, l i • X i := by
  simp only [aux_sym_2463, map_sum, map_mul, aeval_C, aeval_X, laurent_alg_hom_eq_lem_5]

private def auxDef_2459 (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ where
  carrier := {y | AuxNs19 X y}
  algebraMap_mem' r := fun l _ => ⟨0, C r, isHomogeneous_C _ _, by simp⟩
  add_mem' := by
    intro a b ha hb l hl
    obtain ⟨n₁, H₁, hH₁, e₁⟩ := ha l hl
    obtain ⟨n₂, H₂, hH₂, e₂⟩ := hb l hl
    refine ⟨n₁ + n₂, H₁ * aux_sym_2463 l ^ n₂ + H₂ * aux_sym_2463 l ^ n₁, ?_, ?_⟩
    · refine IsHomogeneous.add ?_ ?_
      · simpa using hH₁.mul ((aux_lem_31281 l).pow n₂)
      · simpa [add_comm] using hH₂.mul ((aux_lem_31281 l).pow n₁)
    · simp only [map_add, map_mul, map_pow, aeval_lem_17, ← e₁, ← e₂]
      ring
  mul_mem' := by
    intro a b ha hb l hl
    obtain ⟨n₁, H₁, hH₁, e₁⟩ := ha l hl
    obtain ⟨n₂, H₂, hH₂, e₂⟩ := hb l hl
    refine ⟨n₁ + n₂, H₁ * H₂, hH₁.mul hH₂, ?_⟩
    simp only [map_mul, ← e₁, ← e₂]
    ring

theorem iff_of_laurent_lem_2 (X : Fin 3 → R⸨X⸩) (y : R⸨X⸩) : y ∈ aux_decl_46 X ↔ AuxNs19 X y := by
  have : aux_decl_46 X = auxDef_2459 X := Algebra.adjoin_eq (auxDef_2459 X)
  rw [this]
  rfl

private lemma of_laurent_alg_hom_lem_19 {X : Fin 3 → R⸨X⸩} {z : R⸨X⸩} (ψ : R⸨X⸩ →ₐ[R] R⸨X⸩)
    (hc : ∀ l : Fin 3 → R, ∑ i, l i * (ψ (X i)).coeff 0 = 0 → ∑ i, l i * (X i).coeff 0 = 0)
    (hz : AuxNs19 X z) : AuxNs19 (fun i => ψ (X i)) (ψ z) := by
  intro l hl
  obtain ⟨n, H, hH, e⟩ := hz l (hc l hl)
  refine ⟨n, H, hH, ?_⟩
  have h1 := congrArg ψ e
  simp only [laurent_alg_hom_eq_lem_5, map_mul, map_pow, map_sum, AlgHom.commutes, comp_aeval_apply] at h1 ⊢
  exact h1

theorem laurent_alg_hom_eq_of_coeff_lem_2 (X : Fin 3 → R⸨X⸩) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩)
    (h : ∀ i, (Φ (X i)).coeff 0 = (X i).coeff 0) :
    (aux_decl_46 X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = aux_decl_46 (Φ ∘ X) := by
  ext y
  rw [Subalgebra.mem_map, iff_of_laurent_lem_2]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [iff_of_laurent_lem_2] at hz
    exact of_laurent_alg_hom_lem_19 (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (fun l hl => by simpa [h] using hl) hz
  · intro hy
    refine ⟨Φ.symm y, ?_, by simp⟩
    rw [iff_of_laurent_lem_2]
    have := of_laurent_alg_hom_lem_19 (Φ.symm : R⸨X⸩ →ₐ[R] R⸨X⸩) (X := Φ ∘ X)
      (fun l hl => by simpa [h] using hl) hy
    simpa using this

private lemma aeval_lem_22 {n : ℕ} {H : AuxNs781 R} (hH : H.IsHomogeneous n)
    (X : Fin 3 → R⸨X⸩) (u : R⸨X⸩) : aeval (fun i => u * X i) H = u ^ n * aeval X H := by
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 := hH (mem_support_iff.mp hd)
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← aux_sym_8921, Finsupp.weight_apply]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum]
  ring

theorem eq_of_laurent_coeff_lem (X : Fin 3 → R⸨X⸩) (u : R⸨X⸩) (hu : IsUnit u)
    (h : ∀ i, (u * X i).coeff 0 = (X i).coeff 0) : aux_decl_46 (fun i => u * X i) = aux_decl_46 X := by
  ext y
  rw [iff_of_laurent_lem_2, iff_of_laurent_lem_2]
  have hs : ∀ l : Fin 3 → R, ∑ i, l i • (u * X i) = u * ∑ i, l i • X i := fun l => by
    simp only [laurent_alg_hom_eq_lem_5, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro hy l hl
    obtain ⟨n, H, hH, e⟩ := hy l (by simpa [h] using hl)
    refine ⟨n, H, hH, ?_⟩
    rw [hs, mul_pow, aeval_lem_22 hH, mul_left_comm] at e
    exact (hu.pow n).mul_left_cancel e
  · intro hy l hl
    obtain ⟨n, H, hH, e⟩ := hy l (by simpa [h] using hl)
    refine ⟨n, H, hH, ?_⟩
    rw [hs, mul_pow, aeval_lem_22 hH, mul_left_comm, e]

private lemma laurent_alg_hom_eq_of_matrix_lem (A : Matrix (Fin 3) (Fin 3) R) (X : Fin 3 → R⸨X⸩) (i : Fin 3) :
    ((A.map (algebraMap R R⸨X⸩) *ᵥ X) i).coeff 0 = ∑ j, A i j * (X j).coeff 0 := by
  simp only [mulVec, dotProduct, Matrix.map_apply, HahnSeries.coeff_sum, ← laurent_alg_hom_eq_lem_5, HahnSeries.coeff_smul,
    smul_eq_mul]

private lemma laurent_alg_hom_of_matrix_lem {X : Fin 3 → R⸨X⸩} {y : R⸨X⸩} (A B : Matrix (Fin 3) (Fin 3) R)
    (hBA : B * A = 1) (hy : AuxNs19 X y) : AuxNs19 (A.map (algebraMap R R⸨X⸩) *ᵥ X) y := by
  intro l hl
  have hl' : ∑ j, (Aᵀ *ᵥ l) j * (X j).coeff 0 = 0 := by
    rw [← hl]
    simp only [laurent_alg_hom_eq_of_matrix_lem]
    simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨n, H, hH, e⟩ := hy _ hl'
  refine ⟨n, aeval (B.map C *ᵥ MvPolynomial.X) H, ?_, ?_⟩
  · have hg : ∀ i, ((B.map C *ᵥ MvPolynomial.X) i : AuxNs781 R).IsHomogeneous 1 := fun i => by
      simp only [mulVec, dotProduct, Matrix.map_apply]
      exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (B i j) j
    have := hH.aeval _ hg
    rwa [one_mul] at this
  · have aux_sym_8385 : ∑ i, l i • (A.map (algebraMap R R⸨X⸩) *ᵥ X) i = ∑ j, (Aᵀ *ᵥ l) j • X j := by
      simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply, laurent_alg_hom_eq_lem_5, map_sum,
        map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [aux_sym_8385, e, comp_aeval_apply]
    refine congrArg (fun g : Fin 3 → R⸨X⸩ => aeval g H) (funext fun i => ?_)
    have h_step_34461 : (B.map (algebraMap R R⸨X⸩) *ᵥ (A.map (algebraMap R R⸨X⸩) *ᵥ X)) = X := by
      rw [mulVec_mulVec, ← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero _) (map_one _),
        one_mulVec]
    have hi : aeval (A.map (algebraMap R R⸨X⸩) *ᵥ X) ((B.map C *ᵥ MvPolynomial.X) i) =
        (B.map (algebraMap R R⸨X⸩) *ᵥ (A.map (algebraMap R R⸨X⸩) *ᵥ X)) i := by
      simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, aeval_C, aeval_X]
    rw [hi, h_step_34461]

theorem laurent_alg_hom_eq_lem_32 (X : Fin 3 → R⸨X⸩) (M : GL (Fin 3) R) :
    aux_decl_46 (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = aux_decl_46 X := by
  ext y
  rw [iff_of_laurent_lem_2, iff_of_laurent_lem_2]
  constructor
  · intro hy
    have h := laurent_alg_hom_of_matrix_lem (M⁻¹).1 M.1 (by simp) hy
    rwa [mulVec_mulVec, ← Matrix.map_mul, show (M⁻¹).1 * M.1 = 1 by simp,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec] at h
  · exact laurent_alg_hom_of_matrix_lem M.1 (M⁻¹).1 (by simp)

end aux_sym_5167.aux_sym_7962.AuxNs1513.MvpolyLaurentNs15
