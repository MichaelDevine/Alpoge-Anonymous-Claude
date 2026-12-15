import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

namespace ArtinGaloisNs1560

variable {F K : Type} [Field F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] {n : ℕ}
  (C : Plane F K n)

def artinGaloisDef_30 : IntermediateField ArtinGaloisStruct462 K where
  carrier := {x | ∃ Z : Finset ArtinGaloisStruct462, ∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, (∀ a ∈ Z, γ a = a) → C.ρ γ x = x}
  mul_mem' := by
    rintro x y ⟨Z, IsConvexMeasureExistsPred82⟩ ⟨Z', hZ'⟩
    refine ⟨Z ∪ Z', fun γ hγ => ?_⟩
    rw [map_mul, IsConvexMeasureExistsPred82 γ fun a ha => hγ a (Finset.mem_union_left _ ha),
      hZ' γ fun a ha => hγ a (Finset.mem_union_right _ ha)]
  add_mem' := by
    rintro x y ⟨Z, IsConvexMeasureExistsPred82⟩ ⟨Z', hZ'⟩
    refine ⟨Z ∪ Z', fun γ hγ => ?_⟩
    rw [map_add, IsConvexMeasureExistsPred82 γ fun a ha => hγ a (Finset.mem_union_left _ ha),
      hZ' γ fun a ha => hγ a (Finset.mem_union_right _ ha)]
  algebraMap_mem' := by
    intro c
    refine ⟨{c}, fun γ hγ => ?_⟩
    rw [C.mvpoly_poly_eq_lem_416, hγ c (Finset.mem_singleton_self c)]
  inv_mem' := by
    rintro x ⟨Z, IsConvexMeasureExistsPred82⟩
    exact ⟨Z, fun γ hγ => by rw [map_inv₀, IsConvexMeasureExistsPred82 γ hγ]⟩

theorem artin_galois_eq_lem_4084 : artinGaloisDef_30 C = ⊤ := by
  apply eq_top_iff.2
  rw [← C.CombinatoricsGraphNs350.1]
  exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨∅, fun γ _ => C.fix γ i⟩)

end ArtinGaloisNs1560

theorem ArtinGaloisNs1560 : IsWittSubspaceEqPred40 := by
  intro F K _ _ _ _ _ _ n C S
  have h : ∀ φ ∈ S, ∃ Z : Finset ArtinGaloisStruct462, ∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, (∀ a ∈ Z, γ a = a) →
      C.ρ γ φ = φ := by
    intro φ _
    have hφ : φ ∈ ArtinGaloisNs1560.artinGaloisDef_30 C := by
      rw [ArtinGaloisNs1560.artin_galois_eq_lem_4084]; exact IntermediateField.mem_top
    exact hφ
  choose Z IsConvexMeasureExistsPred82 using h
  refine ⟨S.attach.biUnion fun φ => Z φ.1 φ.2, ?_⟩
  intro E _ _ _ hE φ hφ γ hγ
  apply IsConvexMeasureExistsPred82 φ hφ γ
  intro a ha
  obtain ⟨c, rfl⟩ := hE a (Finset.mem_biUnion.2 ⟨⟨φ, hφ⟩, Finset.mem_attach _ _, ha⟩)
  exact hγ c

end Arithmetic2.Parshin.WittSubspaceLawsNs2
