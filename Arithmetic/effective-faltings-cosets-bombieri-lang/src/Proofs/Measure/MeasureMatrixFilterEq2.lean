module

public import Proofs.Measure.MeasureMatrixTraceIff
public import Proofs.Measure.MeasureMatrixSubmodule
import Proofs.Matrix.MatrixSubmoduleCard

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem AuxNs457.aux_lem_415 {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {A : M.Sub ι} (h : AuxNs457 𝒰 ι A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.aux_decl_151 U ⊓ Sub.aux_sym_254 k ⊥).map p := (AuxNs6161.aux_lem_29830 h).fin
end AuxStruct26
theorem AuxStruct26.Hom.aux_sym_188 {R : Type} [CommRing R] {M N P : AuxStruct26.{u} R} (φ : M.Hom N) (ψ : M.Hom P)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hk : ∀ ι [Fintype ι] A B, φ.app ι A = φ.app ι B → ψ.app ι A = ψ.app ι B) :
    ∃ χ : N.Hom P, ∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A := by
  have descend : ∀ ι [Fintype ι], ∃ χ : N.Sub ι → P.Sub ι, ∀ A, χ (φ.app ι A) = ψ.app ι A := fun ι _ =>
    ⟨fun B => ψ.app ι (Function.surjInv (hs ι) B), fun A => hk ι _ _ (Function.surjInv_eq _ _)⟩
  choose χ hχ using descend
  refine ⟨⟨fun ι _ => ⟨⟨⟨χ ι, (hs ι).forall₂.2 fun A B => ?_⟩, (hs ι).forall₂.2 fun A B => ?_⟩, ?_, ?_⟩,
    fun t => (hs _).forall.2 fun A => ?_, fun t => (hs _).forall.2 fun A => ?_⟩, hχ⟩
  · rw [← φ.aux_sym_1511, hχ, hχ, hχ, ψ.aux_sym_1511]
  · change χ ι _ = χ ι _ ⊓ χ ι _
    rw [← φ.aux_eq_lem_2067, hχ, hχ, hχ, ψ.aux_eq_lem_2067]
  · change χ ι _ = _
    rw [← φ.aux_eq_lem_15408, hχ, ψ.aux_eq_lem_15408]
  · change χ ι _ = _
    rw [← φ.aux_sym_7875, hχ, ψ.aux_sym_7875]
  · change χ _ _ = (χ _ _).map t
    rw [← φ.aux_sym_2216, hχ, hχ, ψ.aux_sym_2216]
  · change χ _ _ = (χ _ _).aux_sym_254 t
    rw [← φ.matrix_fld_24, hχ, hχ, ψ.matrix_fld_24]

end aux_sym_4249
