import Proofs.CoreArithmetic.CoreArithmeticUnitPart5
import Proofs.SchemesCurves.SchemesCurvesNs34SchemesCurvesEqPart2
import Proofs.SchemesCurves.SchemesCurvesNs36AbsExistsMatrix
import Proofs.SchemesCurves.SchemesCurvesNs34SchemesCurvesEq

namespace SchemesCurvesNs36

open NumberField ArtinGaloisNs790 CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : AlgClosureLoc10}

theorem schemes_curves_eq_lem_3966 (A : SchemesCurvesNs602 K) : SchemesCurvesNs918 (AddMonoidHom.id (CoreArithmeticNs1034 A)) :=
  ⟨pullback.fst _ _, pullback.condition, fun _ _ h _ => h.symm⟩

theorem SchemesCurvesNs918.comp {A : SchemesCurvesNs602 K} {B : SchemesCurvesNs602 F} {C : SchemesCurvesNs602 M} {ψ : CoreArithmeticNs1034 B →+ CoreArithmeticNs1034 C}
    {φ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B} (hψ : SchemesCurvesNs918 ψ) (hφ : SchemesCurvesNs918 φ) : SchemesCurvesNs918 (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

theorem SchemesCurvesNs918.add {A : SchemesCurvesNs602 K} {B : SchemesCurvesNs602 F} {φ ψ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B} (hφ : SchemesCurvesNs918 φ)
    (hψ : SchemesCurvesNs918 ψ) : SchemesCurvesNs918 (φ + ψ) := by
  rw [SchemesCurvesNs34.schemes_curves_eq_lem_2218] at hφ hψ ⊢
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨f', hf'⟩ := hψ
  refine ⟨f * f', fun P s h₁ h₂ => ?_⟩
  rw [MonObj.comp_mul, ← hf P s h₁ h₂, ← hf' P s h₁ h₂]
  rfl

theorem SchemesCurvesNs918.mvpoly_poly_eq_lem_14 {A : SchemesCurvesNs602 K} {B : SchemesCurvesNs602 F} {φ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B} (hφ : SchemesCurvesNs918 φ) :
    SchemesCurvesNs918 (-φ) := by
  rw [SchemesCurvesNs34.schemes_curves_eq_lem_2218] at hφ ⊢
  obtain ⟨f, hf⟩ := hφ
  refine ⟨f⁻¹, fun P s h₁ h₂ => ?_⟩
  rw [GrpObj.comp_inv, ← hf P s h₁ h₂]
  rfl

end SchemesCurvesNs36
