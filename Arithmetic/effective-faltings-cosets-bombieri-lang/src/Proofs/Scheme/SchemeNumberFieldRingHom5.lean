import Proofs.Scheme.SchemeMvpolyPolyLe2
import Proofs.Computability.ComputableListOption5

section

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
variable {K F : intermediateFieldDef_80}

def AuxNs3622 {A : AuxNs4790 K} {B : AuxNs4790 F} (φ : auxDef_4766 A →+ auxDef_4766 B) :
    Prop :=
  ∃ f : pullback A.X.hom (schemeRingHomDef_28 (algebraMap K auxDef_6726)) ⟶ B.X.left,
    f ≫ B.X.hom = pullback.snd _ _ ≫ schemeRingHomDef_28 (algebraMap F auxDef_6726) ∧
    ∀ (P : auxDef_4766 A) (s : Spec (.of auxDef_6726) ⟶ pullback A.X.hom
      (schemeRingHomDef_28 (algebraMap K auxDef_6726))),
      s ≫ pullback.fst _ _ = P.schemeRingHomDef → s ≫ pullback.snd _ _ = 𝟙 _ → (φ P).schemeRingHomDef = s ≫ f

structure AuxStruct210 {A B : AuxNs4790 K} (φ : auxDef_4766 A →+ auxDef_4766 B) : Prop where
  alg : AuxNs3622 φ
  smul : ∀ (g : auxDef_8156 K) P, φ (g • P) = g • φ P

attribute [instance] AuxNs6421.prime

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
variable {K F : intermediateFieldDef_80}

def ringHomComplexDef_30 : Prop :=
  ∀ (K : intermediateFieldDef_80) (X : AuxNs4790 K) (U : X.X.left.Opens) (t : Fin (auxDef_14242 X) →
    Γ(X.X.left, U))
    (σ τ : K →+* ℂ) (u : (Fin (auxDef_14242 X) → ℂ) →+ AuxNs5425 X σ), complex_deriv_aux t u →
    ∃ v : (Fin (auxDef_14242 X) → ℂ) →+ AuxNs5425 X τ, complex_deriv_aux t v

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry Limits MonObj

variable {K F : intermediateFieldDef_80}

theorem alg_hom_iff_lem_45 {A : AuxNs4790 K} {B : AuxNs4790 F}
    {φ : auxDef_4766 A →+ auxDef_4766 B} : AuxNs3622 φ ↔
    ∃ f : Over.mk (pullback.snd A.X.hom (schemeRingHomDef_28 (algebraMap K auxDef_6726)) ≫ schemeRingHomDef_28
      (algebraMap F auxDef_6726))
      ⟶ B.X, ∀ (P : auxDef_4766 A) (s : schemeRingHomDef_17 (algebraMap F auxDef_6726) ⟶ _),
      s.left ≫ pullback.fst _ _ = P.schemeRingHomDef → s.left ≫ pullback.snd _ _ = 𝟙 _ →
        (φ P).aux_sym_4280 = s ≫ f :=
  ⟨fun ⟨f, hf, h⟩ => ⟨Over.homMk f hf, fun P s h₁ h₂ => Over.OverMorphism.ext (h P s.left h₁ h₂)⟩,
    fun ⟨f, h⟩ => ⟨f.left, Over.w f, fun P s h₁ h₂ => congrArg CommaMorphism.left
      (h P (Over.homMk s ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))) h₁ h₂)⟩⟩

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open NumberField CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : intermediateFieldDef_80}

theorem aux_lem_3801 (A : AuxNs4790 K) : AuxNs3622 (AddMonoidHom.id (auxDef_4766 A)) :=
  ⟨pullback.fst _ _, pullback.condition, fun _ _ h _ => h.symm⟩

theorem AuxNs3622.comp {A : AuxNs4790 K} {B : AuxNs4790 F} {C : AuxNs4790 M}
    {ψ : auxDef_4766 B →+ auxDef_4766 C}
    {φ : auxDef_4766 A →+ auxDef_4766 B} (hψ : AuxNs3622 ψ) (hφ : AuxNs3622 φ) :
      AuxNs3622 (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

theorem AuxNs3622.add {A : AuxNs4790 K} {B : AuxNs4790 F}
    {φ ψ : auxDef_4766 A →+ auxDef_4766 B} (hφ : AuxNs3622 φ)
    (hψ : AuxNs3622 ψ) : AuxNs3622 (φ + ψ) := by
  rw [alg_hom_iff_lem_45] at hφ hψ ⊢
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨f', hf'⟩ := hψ
  refine ⟨f * f', fun P s h₁ h₂ => ?_⟩
  rw [MonObj.comp_mul, ← hf P s h₁ h₂, ← hf' P s h₁ h₂]
  rfl

theorem AuxNs3622.aux_sym_191 {A : AuxNs4790 K} {B : AuxNs4790 F}
    {φ : auxDef_4766 A →+ auxDef_4766 B} (hφ : AuxNs3622 φ) :
    AuxNs3622 (-φ) := by
  rw [alg_hom_iff_lem_45] at hφ ⊢
  obtain ⟨f, hf⟩ := hφ
  refine ⟨f⁻¹, fun P s h₁ h₂ => ?_⟩
  rw [GrpObj.comp_inv, ← hf P s h₁ h₂]
  rfl

end aux_sym_4781.AuxNs6036

end

end

namespace aux_sym_4781.AuxNs6036

open Filter Topology
section
variable {F S : Type} [Field F] [CommRing S] {n : ℕ}

variable {o : S →+* F} {i : F →+* S} {t : Fin n → S} {a b x : S} {d d' : F}

open TensorProduct Algebra.TensorProduct in
theorem alg_hom_lem_165 [Algebra F S] {Ω : Type} [Field Ω] [Algebra F Ω]
    (o : S →ₐ[F] F)
    (h : ∀ a, AuxNs687 o.toRingHom (algebraMap F S) t a 0 0) (a : S ⊗[F] Ω) :
    AuxNs687 (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom
      (includeRight (R := F) (A := S)).toRingHom (fun l => t l ⊗ₜ 1) a 0 0 := by
  induction a using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ _ _ _ _ _ => by simp⟩
  | add a b ha hb => simpa using ha.add hb
  | tmul r q =>
    obtain ⟨c, hc⟩ := h r
    have := AuxNs687.mul (a := r ⊗ₜ[F] (1 : Ω)) (x := 0) (d := 0) (t := fun l =>
      t l ⊗ₜ 1)
      (o := (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom)
      ⟨fun l => algebraMap F Ω (c l), fun e M _ _ D hD => by
        simpa using hc (e.comp (algebraMap F Ω)) M
          (D.comp (includeLeft (R := F) (S := F) (B := Ω)).toAddMonoidHom)
          ⟨fun a b => by simpa using hD.mul (a ⊗ₜ 1) (b ⊗ₜ 1), fun r => by
            simpa [Algebra.algebraMap_eq_smul_one, smul_tmul] using hD.const (algebraMap F Ω r)⟩⟩
      (AuxNs687.const (i := (includeRight (R := F) (A := S)).toRingHom) q)
    simpa using this

end

end aux_sym_4781.AuxNs6036
