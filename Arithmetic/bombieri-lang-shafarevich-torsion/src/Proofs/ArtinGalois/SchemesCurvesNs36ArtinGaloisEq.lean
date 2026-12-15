import Proofs.ArtinGalois.ArtinGaloisNs674GaloisFinrankExists
import Proofs.SchemesCurves.SchemesCurvesNs36ComplexAnalyticNs64

namespace SchemesCurvesNs36

open CategoryTheory AlgebraicGeometry NumberField ArtinGaloisNs790
variable {K F M : AlgClosureLoc10}

theorem artin_galois_eq_lem_4408 {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : SchemesCurvesNs602 K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') (P : ArtinGaloisNs1088 A i) :
    (ArtinGaloisNs1088.map A ψ h P).artinGaloisDef_16 = specMap ψ ≫ P.artinGaloisDef_16 := rfl

theorem inj_prop_lem_106 {K R R' : Type} [Field K] [Field R] [Field R'] (A : SchemesCurvesNs602 K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    Function.Injective (ArtinGaloisNs1088.map A ψ h) := by
  intro P Q e
  have : Flat (specMap ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (specMap ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (specMap ψ)
  exact ArtinGaloisNs1088.ext ((cancel_epi (specMap ψ)).mp (congrArg ArtinGaloisNs1088.artinGaloisDef_16 e))

theorem artin_galois_eq_lem_10586 (h : IsCardNeZeroPred) {A : SchemesCurvesNs602 K} {σ : K →+* ℂ} {e : AlgebraicNumbers →+* ℂ}
    (he : e.comp (algebraMap K AlgebraicNumbers) = σ) {n : ℕ} (hn : n ≠ 0) {P : ArtinGaloisNs1088 A σ} (hP : n • P = 0) :
    ∃ Q : CoreArithmeticNs1034 A, ArtinGaloisNs1088.map A e he Q = P := by
  let f : (nsmulAddMonoidHom (α := CoreArithmeticNs1034 A) n).ker → (nsmulAddMonoidHom (α := ArtinGaloisNs1088 A σ) n).ker :=
    fun Q => ⟨ArtinGaloisNs1088.map A e he Q.1, by
      show n • ArtinGaloisNs1088.map A e he Q.1 = 0
      rw [← map_nsmul, show n • Q.1 = 0 from Q.2, map_zero]⟩
  have h1 := h K A ℂ σ n hn
  have h2 := h K A AlgebraicNumbers (algebraMap K AlgebraicNumbers) n hn
  have : Finite (nsmulAddMonoidHom (α := ArtinGaloisNs1088 A σ) n).ker :=
    Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun a b hab => Subtype.ext (inj_prop_lem_106 A e he (congrArg Subtype.val hab)),
      h2.trans h1.symm⟩
  obtain ⟨Q, hQ⟩ := hf.2 ⟨P, hP⟩
  exact ⟨Q.1, congrArg Subtype.val hQ⟩

theorem core_arithmetic_exists_lem_738 : Nonempty (AlgebraicNumbers →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  exact ⟨(IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ)⟩

theorem artin_galois_mem_lem_1382 [NumberField K] {z : AlgebraicNumbers} (h : ∀ g : CoreArithmeticNs92 K, g.1 z = z) : z ∈ K := by
  have := ArtinGaloisNs674.galois_finrank_exists_lem_2 K
  have h1 : z ∈ (⊥ : IntermediateField K AlgebraicNumbers) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.fixingSubgroup_bot]
    intro g
    exact h ⟨g.1.toRingEquiv, fun z hz => g.1.commutes ⟨z, hz⟩⟩
  obtain ⟨y, rfl⟩ := h1
  exact y.2

variable {A : SchemesCurvesNs602 K} {B : SchemesCurvesNs602 F} {C : SchemesCurvesNs602 M} {a : ComplexAnalyticNs64 A} {b : ComplexAnalyticNs64 B} {c : ComplexAnalyticNs64 C}
end SchemesCurvesNs36
