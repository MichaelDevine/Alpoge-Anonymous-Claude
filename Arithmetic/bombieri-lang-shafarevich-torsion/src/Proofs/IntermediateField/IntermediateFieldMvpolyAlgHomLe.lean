import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixMem2
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomLe2
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs776
open IntermediateField GT Set MvPolynomial
theorem aux_sym_110 (le : AuxNs2186.AuxNs4880) : ∃ c : ℕ → ℕ, Computable c ∧ (∀ σ, σ ≤ c σ) ∧ ∀ (σ N : ℕ), N ≤ σ → ∀ {k L W : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Field W] [Algebra k L] [Algebra k W]
    (ξ : Fin N → L) (j : W →ₐ[k] L), (∀ w, j w ∈ adjoin k (range ξ)) → auxDef_13048 k W → AuxNs345 (c σ) k W := by
  obtain ⟨m, cm, hm⟩ := le
  refine ⟨fun n => n + m n, aux_sym_173 cm, fun _ => Nat.le_add_right _ _, ?_⟩
  intro σ N l k L W _ _ _ _ _ _ _ ξ j h gt
  obtain ⟨n, z, D, a, g, h1, h2, h3, h4, h5⟩ := AuxNs2186.AuxNs5783.aux_sym_5807 (hm σ).1 ((hm σ).2 k W aux_sym_9017.AuxNs5783.aux_sym_3431 ((le_of_alg_hom_lem_22 j h).trans (Nat.cast_le.2 l)) gt)
  exact ⟨n, z, D, a, g, h1, h2, h3, h4.trans (Nat.le_add_left _ _), h5⟩
theorem aux_sym_23 {k : Type} [Field k] {N δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : aux_sym_9017.AuxStruct27.AuxNs200 δ X) : aux_sym_9017.AuxStruct27.AuxNs200 δ' X := c.imp fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩
end AuxNs2186.AuxNs776
