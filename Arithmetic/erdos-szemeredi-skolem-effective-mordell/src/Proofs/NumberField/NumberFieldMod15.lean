import Proofs.General.AuxModule6
import Proofs.General.RingHomAlgHomIff
import Proofs.Scheme.SchemeNumberFieldRingHomEq
import Proofs.Scheme.SchemeRingHomEq

namespace AuxNs372

open NumberField AuxNs1944 CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : AuxStruct297}

theorem aux_lem_32448 (A : AuxNs4256 K) : AuxNs6412 (AddMonoidHom.id (AuxStruct92 A)) :=
  ⟨pullback.fst _ _, pullback.condition, fun _ _ h _ => h.symm⟩

theorem AuxNs6412.comp {A : AuxNs4256 K} {B : AuxNs4256 F} {C : AuxNs4256 M} {ψ : AuxStruct92 B →+ AuxStruct92 C}
    {φ : AuxStruct92 A →+ AuxStruct92 B} (hψ : AuxNs6412 ψ) (hφ : AuxNs6412 φ) : AuxNs6412 (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

theorem AuxNs6412.add {A : AuxNs4256 K} {B : AuxNs4256 F} {φ ψ : AuxStruct92 A →+ AuxStruct92 B} (hφ : AuxNs6412 φ)
    (hψ : AuxNs6412 ψ) : AuxNs6412 (φ + ψ) := by
  rw [AuxNs335.alg_hom_iff_lem_33] at hφ hψ ⊢
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨f', hf'⟩ := hψ
  refine ⟨f * f', fun P s h₁ h₂ => ?_⟩
  rw [MonObj.comp_mul, ← hf P s h₁ h₂, ← hf' P s h₁ h₂]
  rfl

theorem AuxNs6412.aux_sym_191 {A : AuxNs4256 K} {B : AuxNs4256 F} {φ : AuxStruct92 A →+ AuxStruct92 B} (hφ : AuxNs6412 φ) :
    AuxNs6412 (-φ) := by
  rw [AuxNs335.alg_hom_iff_lem_33] at hφ ⊢
  obtain ⟨f, hf⟩ := hφ
  refine ⟨f⁻¹, fun P s h₁ h₂ => ?_⟩
  rw [GrpObj.comp_inv, ← hf P s h₁ h₂]
  rfl

end AuxNs372
