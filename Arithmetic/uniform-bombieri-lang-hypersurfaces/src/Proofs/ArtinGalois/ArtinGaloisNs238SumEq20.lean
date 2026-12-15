import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.MatrixLinear.ArtinGaloisNs2656MatrixLinearMem
import Proofs.ArtinGalois.ArtinGaloisNs238ArtinGaloisLe
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs238
open IntermediateField GT Set MvPolynomial
theorem sum_eq_lem_20 (le : UniformPoints2.CoreArithmeticNs2850) : ∃ c : ℕ → ℕ, Computable c ∧ (∀ σ, σ ≤ c σ) ∧ ∀ (σ N : ℕ), N ≤ σ → ∀ {k L W : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Field W] [Algebra k L] [Algebra k W]
    (ξ : Fin N → L) (j : W →ₐ[k] L), (∀ w, j w ∈ adjoin k (range ξ)) → GeneralType k W → CoreArithmeticNs172 (c σ) k W := by
  obtain ⟨m, cm, hm⟩ := le
  refine ⟨fun n => n + m n, coreArithmeticDef_42 cm, fun _ => Nat.le_add_right _ _, ?_⟩
  intro σ N l k L W _ _ _ _ _ _ _ ξ j h gt
  obtain ⟨n, z, D, a, g, h1, h2, h3, h4, h5⟩ := UniformPoints2.ArtinGaloisNs2656.core_arithmetic_eq_of_matrix_lem_476 (hm σ).1 ((hm σ).2 k W UniformBounds.ArtinGaloisNs2656.polynomial_rings_eq_lem_2166 ((artin_galois_le_lem_650 j h).trans (Nat.cast_le.2 l)) gt)
  exact ⟨n, z, D, a, g, h1, h2, h3, h4.trans (Nat.le_add_left _ _), h5⟩
theorem core_arithmetic_prop_lem_2 {k : Type} [Field k] {N δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : UniformBounds.GeneralPosition.CutOutInWeight δ X) : UniformBounds.GeneralPosition.CutOutInWeight δ' X := c.imp fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩
end UniformPoints2.ArtinGaloisNs238
