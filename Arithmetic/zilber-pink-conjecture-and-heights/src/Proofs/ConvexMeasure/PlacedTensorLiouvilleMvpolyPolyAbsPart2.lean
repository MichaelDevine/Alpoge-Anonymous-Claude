module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleDetNeZero
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearNs2004Part2
import Proofs.MatrixLinear.MatrixLinearNs2622PolynomialRingsNs74Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem ConvexMeasureNs104.mvpoly_poly_abs_eq_lem {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {A : M.Sub ι}
    (h : ConvexMeasureNs104 𝒰 ι A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R)
      (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.coreArithmeticDef_34 U ⊓ Sub.tensorLiouvilleDef_10 k ⊥).map p :=
  MatrixLinearNs2622.PolynomialRingsNs74.fin (MatrixLinearNs2622.matrix_abs_exists_lem_24 h)
end CoreArithmeticNs170
theorem CoreArithmeticNs170.Hom.core_arithmetic_prop_lem_28 {R : Type} [CommRing R] {M N P : CoreArithmeticNs170.{u} R} (φ : M.Hom N) (ψ : M.Hom P)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hk : ∀ ι [Fintype ι] A B, φ.app ι A = φ.app ι B → ψ.app ι A = ψ.app ι B) :
    ∃ χ : N.Hom P, ∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A := by
  choose g hg using hs
  have hf : ∀ ι [Fintype ι] (A : M.Sub ι), ψ.app ι (g ι (φ.app ι A)) = ψ.app ι A :=
    fun ι _ A => hk ι _ _ (hg ι _)
  have H : ∀ ι [Fintype ι], ∃ h : BoundedLatticeHom (N.Sub ι) (P.Sub ι),
      ∀ A, h (φ.app ι A) = ψ.app ι A := by
    intro ι _
    refine ⟨{ toFun := fun B => ψ.app ι (g ι B)
              map_sup' := ?_
              map_inf' := ?_
              map_top' := ?_
              map_bot' := ?_ }, fun A => hf ι A⟩
    · intro a b
      obtain ⟨A, rfl⟩ : ∃ A, φ.app ι A = a := ⟨_, hg ι a⟩
      obtain ⟨B, rfl⟩ : ∃ B, φ.app ι B = b := ⟨_, hg ι b⟩
      rw [← SupHomClass.map_sup (φ.app ι), hf, hf, hf, SupHomClass.map_sup]
    · intro a b
      obtain ⟨A, rfl⟩ : ∃ A, φ.app ι A = a := ⟨_, hg ι a⟩
      obtain ⟨B, rfl⟩ : ∃ B, φ.app ι B = b := ⟨_, hg ι b⟩
      rw [← InfHomClass.map_inf (φ.app ι), hf, hf, hf, InfHomClass.map_inf]
    · rw [← TopHomClass.map_top (φ.app ι), hf, TopHomClass.map_top]
    · rw [← BotHomClass.map_bot (φ.app ι), hf, BotHomClass.map_bot]
  choose h hh using H
  refine ⟨{ app := h, core_arithmetic_eq_lem_4674 := ?_, matrix_fld_26 := ?_ }, fun ι _ A => hh ι A⟩
  · intro ι κ _ _ t B
    obtain ⟨A, rfl⟩ : ∃ A, φ.app ι A = B := ⟨_, hg ι B⟩
    rw [← φ.core_arithmetic_eq_lem_4674, hh, hh, ψ.core_arithmetic_eq_lem_4674]
  · intro ι κ _ _ t B
    obtain ⟨A, rfl⟩ : ∃ A, φ.app κ A = B := ⟨_, hg κ B⟩
    rw [← φ.matrix_fld_26, hh, hh, ψ.matrix_fld_26]

end PlacedTensorLiouville
