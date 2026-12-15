import Proofs.SchemesCurves.AbelianVarietySchemesCurvesLe
import Proofs.LinearRecurrence.LinearRecurrenceNatNs4NatComputableEq784

section

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
variable {K F : artinGaloisDef_1604}

def SchemesCurvesNs526 {A : SchemesCurvesPointsNs K} {B : SchemesCurvesPointsNs F} (φ : SchemesCurvesStruct92 A →+ SchemesCurvesStruct92 B) :
    Prop :=
  ∃ f : pullback A.X.hom (schemesCurvesDef_794 (algebraMap K artinGaloisDef_782)) ⟶ B.X.left,
    f ≫ B.X.hom = pullback.snd _ _ ≫ schemesCurvesDef_794 (algebraMap F artinGaloisDef_782) ∧
    ∀ (P : SchemesCurvesStruct92 A) (s : Spec (.of artinGaloisDef_782) ⟶ pullback A.X.hom
      (schemesCurvesDef_794 (algebraMap K artinGaloisDef_782))),
      s ≫ pullback.fst _ _ = P.schemesCurvesDef → s ≫ pullback.snd _ _ = 𝟙 _ → (φ P).schemesCurvesDef = s ≫ f

structure SchemesCurvesStruct170 {A B : SchemesCurvesPointsNs K} (φ : SchemesCurvesStruct92 A →+ SchemesCurvesStruct92 B) : Prop where
  alg : SchemesCurvesNs526 φ
  smul : ∀ (g : primeDef_158 K) P, φ (g • P) = g • φ P

attribute [instance] SchemesCurvesPointsNs4.prime

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
variable {K F : artinGaloisDef_1604}

def IsSchemesCurvesExistsPred82 : Prop :=
  ∀ (K : artinGaloisDef_1604) (X : SchemesCurvesPointsNs K) (U : X.X.left.Opens) (t : Fin (schemesCurvesDef_874 X) →
    Γ(X.X.left, U))
    (σ τ : K →+* ℂ) (u : (Fin (schemesCurvesDef_874 X) → ℂ) →+ SchemesCurvesPointsNs2 X σ), SchemesCurvesStruct122 t u →
    ∃ v : (Fin (schemesCurvesDef_874 X) → ℂ) →+ SchemesCurvesPointsNs2 X τ, SchemesCurvesStruct122 t v

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits MonObj

variable {K F : artinGaloisDef_1604}

theorem schemes_curves_eq_lem_2648 {A : SchemesCurvesPointsNs K} {B : SchemesCurvesPointsNs F}
    {φ : SchemesCurvesStruct92 A →+ SchemesCurvesStruct92 B} : SchemesCurvesNs526 φ ↔
    ∃ f : Over.mk (pullback.snd A.X.hom (schemesCurvesDef_794 (algebraMap K artinGaloisDef_782)) ≫ schemesCurvesDef_794
      (algebraMap F artinGaloisDef_782))
      ⟶ B.X, ∀ (P : SchemesCurvesStruct92 A) (s : schemesCurvesDef_462 (algebraMap F artinGaloisDef_782) ⟶ _),
      s.left ≫ pullback.fst _ _ = P.schemesCurvesDef → s.left ≫ pullback.snd _ _ = 𝟙 _ →
        (φ P).schemesCurvesDef_356 = s ≫ f :=
  ⟨fun ⟨f, hf, h⟩ => ⟨Over.homMk f hf, fun P s h₁ h₂ => Over.OverMorphism.ext (h P s.left h₁ h₂)⟩,
    fun ⟨f, h⟩ => ⟨f.left, Over.w f, fun P s h₁ h₂ => congrArg CommaMorphism.left
      (h P (Over.homMk s ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))) h₁ h₂)⟩⟩

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open NumberField CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : artinGaloisDef_1604}

theorem schemes_curves_eq_lem_446 (A : SchemesCurvesPointsNs K) : SchemesCurvesNs526 (AddMonoidHom.id (SchemesCurvesStruct92 A)) :=
  ⟨pullback.fst _ _, pullback.condition, fun _ _ h _ => h.symm⟩

theorem SchemesCurvesNs526.comp {A : SchemesCurvesPointsNs K} {B : SchemesCurvesPointsNs F} {C : SchemesCurvesPointsNs M}
    {ψ : SchemesCurvesStruct92 B →+ SchemesCurvesStruct92 C}
    {φ : SchemesCurvesStruct92 A →+ SchemesCurvesStruct92 B} (hψ : SchemesCurvesNs526 ψ) (hφ : SchemesCurvesNs526 φ) :
      SchemesCurvesNs526 (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

theorem SchemesCurvesNs526.add {A : SchemesCurvesPointsNs K} {B : SchemesCurvesPointsNs F}
    {φ ψ : SchemesCurvesStruct92 A →+ SchemesCurvesStruct92 B} (hφ : SchemesCurvesNs526 φ)
    (hψ : SchemesCurvesNs526 ψ) : SchemesCurvesNs526 (φ + ψ) := by
  rw [schemes_curves_eq_lem_2648] at hφ hψ ⊢
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨f', hf'⟩ := hψ
  refine ⟨f * f', fun P s h₁ h₂ => ?_⟩
  rw [MonObj.comp_mul, ← hf P s h₁ h₂, ← hf' P s h₁ h₂]
  rfl

theorem SchemesCurvesNs526.mvpoly_poly_eq_lem_14 {A : SchemesCurvesPointsNs K} {B : SchemesCurvesPointsNs F}
    {φ : SchemesCurvesStruct92 A →+ SchemesCurvesStruct92 B} (hφ : SchemesCurvesNs526 φ) :
    SchemesCurvesNs526 (-φ) := by
  rw [schemes_curves_eq_lem_2648] at hφ ⊢
  obtain ⟨f, hf⟩ := hφ
  refine ⟨f⁻¹, fun P s h₁ h₂ => ?_⟩
  rw [GrpObj.comp_inv, ← hf P s h₁ h₂]
  rfl

end ExplicitBounds.AbelianVariety

end

end

namespace ExplicitBounds.AbelianVariety

open Filter Topology
section
variable {F S : Type} [Field F] [CommRing S] {n : ℕ}

variable {o : S →+* F} {i : F →+* S} {t : Fin n → S} {a b x : S} {d d' : F}

open TensorProduct Algebra.TensorProduct in
theorem schemes_curves_prop_lem_1290 [Algebra F S] {Ω : Type} [Field Ω] [Algebra F Ω]
    (o : S →ₐ[F] F)
    (h : ∀ a, SchemesCurvesNs74 o.toRingHom (algebraMap F S) t a 0 0) (a : S ⊗[F] Ω) :
    SchemesCurvesNs74 (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom
      (includeRight (R := F) (A := S)).toRingHom (fun l => t l ⊗ₜ 1) a 0 0 := by
  induction a using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ _ _ _ _ _ => by simp⟩
  | add a b ha hb => simpa using ha.add hb
  | tmul r q =>
    obtain ⟨c, hc⟩ := h r
    have := SchemesCurvesNs74.mul (a := r ⊗ₜ[F] (1 : Ω)) (x := 0) (d := 0) (t := fun l =>
      t l ⊗ₜ 1)
      (o := (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom)
      ⟨fun l => algebraMap F Ω (c l), fun e M _ _ D hD => by
        simpa using hc (e.comp (algebraMap F Ω)) M
          (D.comp (includeLeft (R := F) (S := F) (B := Ω)).toAddMonoidHom)
          ⟨fun a b => by simpa using hD.mul (a ⊗ₜ 1) (b ⊗ₜ 1), fun r => by
            simpa [Algebra.algebraMap_eq_smul_one, smul_tmul] using hD.const (algebraMap F Ω r)⟩⟩
      (SchemesCurvesNs74.const (i := (includeRight (R := F) (A := S)).toRingHom) q)
    simpa using this

end

end ExplicitBounds.AbelianVariety
