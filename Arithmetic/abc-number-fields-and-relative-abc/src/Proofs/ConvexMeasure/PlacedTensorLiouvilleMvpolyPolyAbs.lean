module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleAbsIff50
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearNs2004
import Proofs.MatrixLinear.MatrixLinearNs2622PolynomialRingsNs74

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem ConvexMeasureNs104.mvpoly_poly_abs_eq_lem {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {A : M.Sub ι} (h : ConvexMeasureNs104 𝒰 ι A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.coreArithmeticDef_34 U ⊓ Sub.tensorLiouvilleDef_10 k ⊥).map p := (MatrixLinearNs2622.matrix_abs_exists_lem_24 h).fin
end CoreArithmeticNs170
theorem CoreArithmeticNs170.Hom.core_arithmetic_prop_lem_28 {R : Type} [CommRing R] {M N P : CoreArithmeticNs170.{u} R} (φ : M.Hom N) (ψ : M.Hom P)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hk : ∀ ι [Fintype ι] A B, φ.app ι A = φ.app ι B → ψ.app ι A = ψ.app ι B) :
    ∃ χ : N.Hom P, ∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A := by
  have descend : ∀ ι [Fintype ι], ∃ χ : N.Sub ι → P.Sub ι, ∀ A, χ (φ.app ι A) = ψ.app ι A := fun ι _ =>
    ⟨fun B => ψ.app ι (Function.surjInv (hs ι) B), fun A => hk ι _ _ (Function.surjInv_eq _ _)⟩
  choose χ hχ using descend
  refine ⟨⟨fun ι _ => ⟨⟨⟨χ ι, (hs ι).forall₂.2 fun A B => ?_⟩, (hs ι).forall₂.2 fun A B => ?_⟩, ?_, ?_⟩,
    fun t => (hs _).forall.2 fun A => ?_, fun t => (hs _).forall.2 fun A => ?_⟩, hχ⟩
  · rw [← φ.matrix_linear_eq_lem_1716, hχ, hχ, hχ, ψ.matrix_linear_eq_lem_1716]
  · change χ ι _ = χ ι _ ⊓ χ ι _
    rw [← φ.matrix_linear_eq_lem_1646, hχ, hχ, hχ, ψ.matrix_linear_eq_lem_1646]
  · change χ ι _ = _
    rw [← φ.matrix_linear_eq_lem_13016, hχ, ψ.matrix_linear_eq_lem_13016]
  · change χ ι _ = _
    rw [← φ.matrix_linear_eq_lem_9968, hχ, ψ.matrix_linear_eq_lem_9968]
  · change χ _ _ = (χ _ _).map t
    rw [← φ.core_arithmetic_eq_lem_4674, hχ, hχ, ψ.core_arithmetic_eq_lem_4674]
  · change χ _ _ = (χ _ _).tensorLiouvilleDef_10 t
    rw [← φ.matrix_fld_26, hχ, hχ, ψ.matrix_fld_26]

end PlacedTensorLiouville
