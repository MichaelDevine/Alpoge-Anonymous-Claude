module
public import Proofs.MvPolynomial.MvpolyMatrixIdealLe4
public import Proofs.Ideal.IdealAlgHomComplexMem
public import Proofs.Complex.AlgHomComplexExpEqZero

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

variable {A : Type*} [CommRing A] [Algebra A ℂ]

theorem mvpoly_finset_le_of_ideal_lem (I : Ideal A) {ι : Type*} [Fintype ι]
    {F : ι → ℍ → ℍ → ℂ} {N a b : ℕ} {c : ι → ℕ → ℕ → A} (hN : 0 < N)
    (hF : ∀ γ δ : SL(2, ℤ), ∃ π : Equiv.Perm ι, ∀ i τ σ, F i (γ • τ) (δ • σ) = F (π i) τ σ)
    (hc : ∀ i m n, c i m n ∈ I) (he : ∀ i, AuxNs750 N a b (c i) (F i)) (k : ℕ) :
    ∃ P : MvPolynomial (Fin 2) A, P.degreeOf 0 ≤ k * a / N ∧ P.degreeOf 1 ≤ k * b / N ∧
      (∀ s, P.coeff s ∈ I ^ k) ∧ ∀ τ σ, (Finset.univ.val.map fun i ↦ F i τ σ).esymm k =
        MvPolynomial.aeval ![aux_sym_7873 τ, aux_sym_7873 σ] P := by
  classical
  obtain ⟨e, h_step_28032, aux_sym_4200⟩ := AuxNs750.finset_mem_of_ideal_complex_lem I hc he k
  have key : ∀ (γ δ : SL(2, ℤ)) τ σ, (Finset.univ.val.map fun i ↦ F i (γ • τ) (δ • σ)).esymm k =
      (Finset.univ.val.map fun i ↦ F i τ σ).esymm k := by
    intro γ δ τ σ
    obtain ⟨π, hπ⟩ := hF γ δ
    have h_step_3546 : Multiset.map π Finset.univ.val = Finset.univ.val := by
      simp
    simp only [hπ]
    rw [show (fun i ↦ F (π i) τ σ) = (fun i ↦ F i τ σ) ∘ π from rfl, ← Multiset.map_map, h_step_3546]
  refine mvpoly_coeff_le_of_ideal_lem (I ^ k) hN (fun γ τ σ ↦ ?_) (fun γ τ σ ↦ ?_) h_step_28032 aux_sym_4200
  · simpa using key γ 1 τ σ
  · simpa using key 1 γ τ σ

end ModularForm
