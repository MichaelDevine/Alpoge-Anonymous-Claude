module

public import Proofs.Measure.MeasureMatrixSubmodule8
public import Proofs.Measure.MeasureMatrixSubmodule7
import Proofs.Matrix.MatrixSubmoduleCard2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem AuxNs457.aux_lem_415 {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {A : M.Sub ι}
    (h : AuxNs457 𝒰 ι A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R)
      (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.aux_decl_151 U ⊓ Sub.aux_sym_254 k ⊥).map p :=
  AuxNs6161.AuxNs285.fin (AuxNs6161.aux_lem_29830 h)
end AuxStruct26
theorem AuxStruct26.Hom.aux_sym_188 {R : Type} [CommRing R] {M N P : AuxStruct26.{u} R} (φ : M.Hom N) (ψ : M.Hom P)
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
  refine ⟨{ app := h, aux_sym_2216 := ?_, matrix_fld_24 := ?_ }, fun ι _ A => hh ι A⟩
  · intro ι κ _ _ t B
    obtain ⟨A, rfl⟩ : ∃ A, φ.app ι A = B := ⟨_, hg ι B⟩
    rw [← φ.aux_sym_2216, hh, hh, ψ.aux_sym_2216]
  · intro ι κ _ _ t B
    obtain ⟨A, rfl⟩ : ∃ A, φ.app κ A = B := ⟨_, hg κ B⟩
    rw [← φ.matrix_fld_24, hh, hh, ψ.matrix_fld_24]

end aux_sym_4249
