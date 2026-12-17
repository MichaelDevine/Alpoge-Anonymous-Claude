module
public import Proofs.General.AuxLemmas259

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs2385
open MeasureTheory
open scoped ENNReal

def algHomSubalgebraIUnionDef : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra aux_sym_7787 (E j)]
  (F : Type) [Field F] [Algebra aux_sym_7787 F] (i : ∀ j, E j →ₐ[aux_sym_7787] F) (R : ∀ j, Subalgebra aux_sym_7787 (E j)) (C : Type)
  [CommRing C] [Algebra aux_sym_7787 C], AuxNs348 i → ∀ ρ : ∀ j, R j →ₐ[aux_sym_7787] C,
    ∃ ρ' : Algebra.adjoin aux_sym_7787 (⋃ j, i j '' (R j : Set (E j))) →ₐ[aux_sym_7787] C,
      ∀ j (r : R j) (h : i j r ∈ Algebra.adjoin aux_sym_7787 (⋃ j, i j '' (R j : Set (E j)))), ρ' ⟨i j r, h⟩ = ρ j r

def integralComplexEnnrealDef : Prop := ∀ (J : Type) [Fintype J] (g G : ℕ) (e : Fin G ≃ J × Fin g)
  (f : J → (Fin g → ℂ) → ℝ≥0∞), (∀ j, ∫⁻ w, f j w < ∞) →
    ∫⁻ z : Fin G → ℂ, ∏ j, f j (fun k => z (e.symm (j, k))) = ∏ j, ∫⁻ w, f j w

end AuxNs2385
end aux_sym_5167.aux_sym_6953.Dual
