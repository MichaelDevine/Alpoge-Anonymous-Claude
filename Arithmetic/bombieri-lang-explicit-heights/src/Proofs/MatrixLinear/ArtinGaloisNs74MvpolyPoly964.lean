import Proofs.SchemesCurves.HyperbolicHyperbolicFinite

noncomputable section

open MvPolynomial

namespace Arithmetic2.Hyperbolic.ArtinGaloisNs74

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def mvpolyPolyDef_964 (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →ₗ[k] K where
  toFun := mvpolyPolyDef_778 ξ t
  map_add' S S' := by simp [mvpolyPolyDef_778, Polynomial.eval₂_add]
  map_smul' a S := by
    rw [← algebraMap_smul (MvPolynomial (Fin n) k) a S]
    simp [mvpolyPolyDef_778, Algebra.smul_def]

theorem matrix_linear_eq_of_mvpoly_poly_lem_306 (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyDef_964 ξ t S = mvpolyPolyDef_778 ξ t S := rfl

variable [Algebra k ℂ]

omit [Field K] [Algebra k K] in
theorem matrix_linear_eq_of_mvpoly_poly_lem_380 (S S' : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyMvpolyDef_172 (S + S') = mvpolyPolyMvpolyDef_172 S + mvpolyPolyMvpolyDef_172 S' := by
  simp [mvpolyPolyMvpolyDef_172]

omit [Field K] [Algebra k K] in
theorem matrix_linear_eq_of_mvpoly_poly_lem_262 (a : k) (S : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyMvpolyDef_172 (a • S) = algebraMap k ℂ a • mvpolyPolyMvpolyDef_172 S := by
  ext q α
  simp [mvpolyPolyMvpolyDef_172, Polynomial.coeff_map, coeff_map, Algebra.smul_def]

omit [Field K] [Algebra k K] in
theorem mvpoly_poly_eq_lem_278 (c : ℂ) (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Polynomial.C (MvPolynomial.C c) * Q = c • Q := by
  ext q α
  simp

theorem IsCoreArithmeticExistsPred22 {r : ℕ} (ξ : Fin n → K) (t : K) (A : Set (Polynomial (MvPolynomial (Fin n) k)))
    (hA : A.Finite) (hinj : ∀ Q ∈ Submodule.span k A, mvpolyPolyDef_778 ξ t Q = 0 → Q = 0)
    (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ))
    (hS : LinearIndependent ℂ S) (h_mem_hyp_2074 : ∀ i, S i ∈ Submodule.span ℂ (mvpolyPolyMvpolyDef_172 '' A)) :
    ∃ s : Fin r → K, LinearIndependent k s ∧ ∀ a, ∃ F ∈ A, s a = mvpolyPolyDef_778 ξ t F := by
  classical
  obtain ⟨T, h_mem_hyp_672, h_ideal_hyp_54, h_lin_indep_hyp_102⟩ := exists_linearIndependent k A
  have : Fintype T := (hA.subset h_mem_hyp_672).fintype
  have hcx : ∀ F ∈ Submodule.span k T,
      mvpolyPolyMvpolyDef_172 F ∈ Submodule.span ℂ
        (Set.range fun x : T => mvpolyPolyMvpolyDef_172 (x : Polynomial (MvPolynomial (Fin n) k))) := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
    | zero => simp [mvpolyPolyMvpolyDef_172]
    | add x y _ _ hx hy => rw [matrix_linear_eq_of_mvpoly_poly_lem_380]; exact add_mem hx hy
    | smul a x _ hx => rw [matrix_linear_eq_of_mvpoly_poly_lem_262]; exact Submodule.smul_mem _ _ hx
  have hle : Submodule.span ℂ (Set.range S) ≤
      Submodule.span ℂ
        (Set.range fun x : T => mvpolyPolyMvpolyDef_172 (x : Polynomial (MvPolynomial (Fin n) k))) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_le.2 ?_ (h_mem_hyp_2074 i)
    rintro _ ⟨F, hF, rfl⟩
    exact hcx F (h_ideal_hyp_54 ▸ Submodule.subset_span hF)
  have hr : r ≤ Fintype.card T := by
    have h1 := finrank_span_eq_card hS
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x : T =>
        mvpolyPolyMvpolyDef_172 (x : Polynomial (MvPolynomial (Fin n) k)))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have h2 := Submodule.finrank_mono hle
    have h3 := finrank_range_le_card (R := ℂ)
      fun x : T => mvpolyPolyMvpolyDef_172 (x : Polynomial (MvPolynomial (Fin n) k))
    simp only [Fintype.card_fin] at h1
    rw [Set.finrank] at h3
    omega
  have hli : LinearIndependent k
      (mvpolyPolyDef_964 ξ t ∘ (Subtype.val : T → Polynomial (MvPolynomial (Fin n) k))) := by
    refine h_lin_indep_hyp_102.map ?_
    rw [Submodule.disjoint_def]
    intro Q hQ det_exists_lem_30
    rw [Subtype.range_coe, h_ideal_hyp_54] at hQ
    exact hinj Q hQ det_exists_lem_30
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := T) (by simpa using hr)
  exact ⟨fun a => mvpolyPolyDef_778 ξ t (e a : Polynomial (MvPolynomial (Fin n) k)), hli.comp e e.injective,
    fun a => ⟨e a, h_mem_hyp_672 (e a).2, rfl⟩⟩

end Arithmetic2.Hyperbolic.ArtinGaloisNs74
