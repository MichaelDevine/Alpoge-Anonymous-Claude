module
public import Proofs.AbelianHeights.NeronSchemesCurvesNs466

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs466
open CategoryTheory AlgebraicGeometry NumberField

def SchemesCurvesStruct186 : Prop := ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AbelianVariety L)
  (𝒩 : SchemesCurvesNs618 A R) (O : Type) [CommRing O] [IsLocalRing O] (ι : O →+* A.SchemesCurvesStruct8)
  (h : Spec (.of O) ⟶ 𝒩.left), Spec.map (CommRingCat.ofHom ι) ≫ h =
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.generic → ∃ z, 𝒩.localRing z ⊆ Set.range ι

def SchemesCurvesStruct106 : Prop := ∀ (L : Type) [Field L] (A : AbelianVariety L) (O : ValuationSubring A.SchemesCurvesStruct8),
  (∀ c : L, algebraMap L A.SchemesCurvesStruct8 c ∈ O) → ∃ h : Spec (.of O) ⟶ A.toOver.left,
    Spec.map (CommRingCat.ofHom O.subtype) ≫ h = A.toOver.left.fromSpecStalk (genericPoint _)

def InjStruct6 : Prop := ∀ (L R K : Type) [Field L] [NumberField L] [CommRing R] [Algebra (𝓞 L) R]
  [Algebra R L] [IsScalarTower (𝓞 L) R L] (S : Submonoid (𝓞 L)) [IsLocalization S R] [Field K] [Algebra L K]
  (O : Subalgebra (𝓞 L) K), IsSmoothPlace L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
  (∃ c : L, algebraMap L K c ∉ O) → ∀ F : Finset K,
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (ι : B →+* K), Algebra.Smooth R B ∧ Function.Injective ι ∧
    (∀ r : R, ι (algebraMap R B r) = algebraMap L K (algebraMap R L r)) ∧ (∀ b, ι b ∈ O) ∧
    ∀ x ∈ F, ∃ c : L, c ≠ 0 ∧ ∃ b, algebraMap L K c * x = ι b

def SchemesCurvesStruct154 : Prop := ∀ (L R : Type) [Field L] [NumberField L] [CommRing R] [Algebra (𝓞 L) R] [Algebra R L]
  [IsScalarTower (𝓞 L) R L] (S : Submonoid (𝓞 L)) [IsLocalization S R] (A : AbelianVariety L)
  (𝒩 : SchemesCurvesNs618 A R), 𝒩.IsSchemeExistsPred2 → ∀ O : Subalgebra (𝓞 L) A.SchemesCurvesStruct8, IsSmoothPlace L O →
    (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → (∃ c : L, algebraMap L A.SchemesCurvesStruct8 c ∉ O) →
    ∃ h : Spec (.of O) ⟶ 𝒩.left,
      Spec.map (CommRingCat.ofHom O.val.toRingHom) ≫ h = A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.generic

def IsSchemesCurvesEqPred140 : Prop := InjStruct6 → SchemesCurvesStruct154

theorem schemes_curves_prop_lem_1232 {L K : Type} [Field L] [Field K] [Algebra L K] {O : Subalgebra (𝓞 L) K}
    (hO : IsSmoothPlace L O) : IsLocalRing O :=
  inferInstanceAs (IsLocalRing ({ O.toSubring with mem_or_inv_mem' := hO.1 } : ValuationSubring K))

theorem schemes_curves_mem_lem_314 (hc : SchemesCurvesStruct186) (hk : SchemesCurvesStruct106) (core_arithmetic_eq_lem_15176 : SchemesCurvesStruct154) : Neron.SchemesCurvesNs466 := by
  intro L R _ _ _ _ _ _ S _ A 𝒩 hN O hO hR
  by_cases hL : ∀ c : L, algebraMap L A.SchemesCurvesStruct8 c ∈ O
  · let O' : ValuationSubring A.SchemesCurvesStruct8 := { O.toSubring with mem_or_inv_mem' := hO.1 }
    obtain ⟨h, hh⟩ := hk L A O' hL
    obtain ⟨z, hz⟩ := hc L R A 𝒩 O' O'.subtype (h ≫ 𝒩.generic) (by rw [← Category.assoc, hh])
    exact ⟨z, hz.trans (by rintro _ ⟨y, rfl⟩; exact y.2)⟩
  · push_neg at hL
    obtain ⟨h, hh⟩ := core_arithmetic_eq_lem_15176 L R S A 𝒩 hN O hO hR hL
    haveI := schemes_curves_prop_lem_1232 hO
    obtain ⟨z, hz⟩ := hc L R A 𝒩 O O.val.toRingHom h hh
    exact ⟨z, hz.trans (by rintro _ ⟨y, rfl⟩; exact y.2)⟩

end Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs466
