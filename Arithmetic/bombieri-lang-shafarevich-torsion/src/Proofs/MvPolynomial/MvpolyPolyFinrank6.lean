import Proofs.Scheme.SchemeSheafIntermediateField2

noncomputable section

open MvPolynomial

namespace aux_sym_5167.AuxNs5459.AuxNs365

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def mvpolyPolyLinearMapDef_4 (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →ₗ[k] K where
  toFun := auxDef_7241 ξ t
  map_add' S S' := by simp [auxDef_7241, Polynomial.eval₂_add]
  map_smul' a S := by
    rw [← algebraMap_smul (MvPolynomial (Fin n) k) a S]
    simp [auxDef_7241, Algebra.smul_def]

theorem eq_of_mvpoly_poly_lem_30 (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyLinearMapDef_4 ξ t S = auxDef_7241 ξ t S := rfl

variable [Algebra k ℂ]

omit [Field K] [Algebra k K] in
theorem eq_of_mvpoly_poly_lem_38 (S S' : Polynomial (MvPolynomial (Fin n) k)) :
    aux_sym_4501 (S + S') = aux_sym_4501 S + aux_sym_4501 S' := by
  simp [aux_sym_4501]

omit [Field K] [Algebra k K] in
theorem alg_hom_complex_eq_of_mvpoly_lem_3 (a : k) (S : Polynomial (MvPolynomial (Fin n) k)) :
    aux_sym_4501 (a • S) = algebraMap k ℂ a • aux_sym_4501 S := by
  ext q α
  simp [aux_sym_4501, Polynomial.coeff_map, coeff_map, Algebra.smul_def]

omit [Field K] [Algebra k K] in
theorem mvpoly_poly_eq_of_complex_lem_2 (c : ℂ) (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Polynomial.C (MvPolynomial.C c) * Q = c • Q := by
  ext q α
  simp

theorem aux_sym_357 {r : ℕ} (ξ : Fin n → K) (t : K) (A : Set (Polynomial (MvPolynomial (Fin n) k)))
    (hA : A.Finite) (hinj : ∀ Q ∈ Submodule.span k A, auxDef_7241 ξ t Q = 0 → Q = 0)
    (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ))
    (hS : LinearIndependent ℂ S) (h_step_26873 : ∀ i, S i ∈ Submodule.span ℂ (aux_sym_4501 '' A)) :
    ∃ s : Fin r → K, LinearIndependent k s ∧ ∀ a, ∃ F ∈ A, s a = auxDef_7241 ξ t F := by
  classical
  obtain ⟨T, h_step_8167, h_step_16097, h_step_35716⟩ := exists_linearIndependent k A
  have : Fintype T := (hA.subset h_step_8167).fintype
  have hcx : ∀ F ∈ Submodule.span k T,
      aux_sym_4501 F ∈ Submodule.span ℂ
        (Set.range fun x : T => aux_sym_4501 (x : Polynomial (MvPolynomial (Fin n) k))) := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
    | zero => simp [aux_sym_4501]
    | add x y _ _ hx hy => rw [eq_of_mvpoly_poly_lem_38]; exact add_mem hx hy
    | smul a x _ hx => rw [alg_hom_complex_eq_of_mvpoly_lem_3]; exact Submodule.smul_mem _ _ hx
  have hle : Submodule.span ℂ (Set.range S) ≤
      Submodule.span ℂ
        (Set.range fun x : T => aux_sym_4501 (x : Polynomial (MvPolynomial (Fin n) k))) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_le.2 ?_ (h_step_26873 i)
    rintro _ ⟨F, hF, rfl⟩
    exact hcx F (h_step_16097 ▸ Submodule.subset_span hF)
  have hr : r ≤ Fintype.card T := by
    have h1 := finrank_span_eq_card hS
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x : T =>
        aux_sym_4501 (x : Polynomial (MvPolynomial (Fin n) k)))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have h2 := Submodule.finrank_mono hle
    have h3 := finrank_range_le_card (R := ℂ)
      fun x : T => aux_sym_4501 (x : Polynomial (MvPolynomial (Fin n) k))
    simp only [Fintype.card_fin] at h1
    rw [Set.finrank] at h3
    omega
  have hli : LinearIndependent k
      (mvpolyPolyLinearMapDef_4 ξ t ∘ (Subtype.val : T → Polynomial (MvPolynomial (Fin n) k))) := by
    refine h_step_35716.map ?_
    rw [Submodule.disjoint_def]
    intro Q hQ aux_sym_5181
    rw [Subtype.range_coe, h_step_16097] at hQ
    exact hinj Q hQ aux_sym_5181
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := T) (by simpa using hr)
  exact ⟨fun a => auxDef_7241 ξ t (e a : Polynomial (MvPolynomial (Fin n) k)), hli.comp e e.injective,
    fun a => ⟨e a, h_step_8167 (e a).2, rfl⟩⟩

end aux_sym_5167.AuxNs5459.AuxNs365
