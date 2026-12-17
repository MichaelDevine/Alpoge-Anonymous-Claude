import Proofs.General.AuxModule6
import Proofs.Scheme.SchemeRingHomEq
import Proofs.Scheme.SchemeNumberFieldRingHom2

namespace AuxNs372.AuxNs335

open AuxNs1944 CategoryTheory AlgebraicGeometry Limits MonObj

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

variable {i : K →+* F} {a : K →+* R} {b : F →+* R}
end

variable {K F : AuxStruct297}

theorem alg_hom_iff_lem_33 {A : AuxNs4256 K} {B : AuxNs4256 F} {φ : AuxStruct92 A →+ AuxStruct92 B} : AuxNs6412 φ ↔
    ∃ f : Over.mk (pullback.snd A.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_4014)) ≫ schemeRingHomDef_27 (algebraMap F aux_sym_4014))
      ⟶ B.X, ∀ (P : AuxStruct92 A) (s : spec (algebraMap F aux_sym_4014) ⟶ _),
      s.left ≫ pullback.fst _ _ = P.aux_decl_92 → s.left ≫ pullback.snd _ _ = 𝟙 _ → (φ P).hom = s ≫ f :=
  ⟨fun ⟨f, hf, h⟩ => ⟨Over.homMk f hf, fun P s h₁ h₂ => Over.OverMorphism.ext (h P s.left h₁ h₂)⟩,
    fun ⟨f, h⟩ => ⟨f.left, Over.w f, fun P s h₁ h₂ => congrArg CommaMorphism.left
      (h P (Over.homMk s ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))) h₁ h₂)⟩⟩

end AuxNs372.AuxNs335
