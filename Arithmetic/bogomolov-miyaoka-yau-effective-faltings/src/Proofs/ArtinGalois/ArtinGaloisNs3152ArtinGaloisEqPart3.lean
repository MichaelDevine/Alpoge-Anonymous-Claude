import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_7488 : IsMatrixLinearEqPred1326 := by
  intro L Ω F _ _ _ _ _ _ t _ C b B S M hB hw γ hγ i
  obtain ⟨π, hπ, hg⟩ := (hw _).1 ⟨i, rfl⟩
  obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hπ
  have e : ∀ f, (M.v i).comap (C.ρ γ).symm.toRingHom (C.ρ γ f) = M.v i f := fun f => by simp
  obtain ⟨j, hj⟩ := (hw ((M.v i).comap (C.ρ γ).symm.toRingHom)).2 ⟨(γ π.1, γ π.2),
    Finset.mem_offDiag.2 ⟨hB γ _ h1, hB γ _ h2, γ.injective.ne h3⟩, fun c => by
      obtain ⟨c, rfl⟩ := γ.surjective c
      have : matrix_linear_eq_lem_10600 C.X.x (γ π.1) (γ π.2) = C.ρ γ (matrix_linear_eq_lem_10600 C.X.x π.1 π.2) := by
        simp only [matrix_linear_eq_lem_10600, map_div₀, map_sub, C.mvpoly_poly_eq_lem_416, C.fix]
      rw [this, ← C.mvpoly_poly_eq_lem_416, ← map_sub, e, e, ← hγ c]
      exact hg c⟩
  exact ⟨j, fun f => by rw [hj, e]⟩

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
