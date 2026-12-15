module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open Arithmetic2.AbelianHeights.RelativeForm Arithmetic2.AbelianHeights.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace Arithmetic2.AbelianHeights.RelativeForm.ArtinGaloisNs74

variable [Algebra ArtinGaloisStruct462 ℂ]

theorem artin_galois_eq_lem_60 (σ : ℂ ≃+* ℂ) (q : ArtinGaloisStruct462) :
    ∃ q' : ArtinGaloisStruct462, σ (algebraMap ArtinGaloisStruct462 ℂ q) = algebraMap ArtinGaloisStruct462 ℂ q' := by
  set f := algebraMap ArtinGaloisStruct462 ℂ
  have hq : IsIntegral ℚ q := (Algebra.IsAlgebraic.isAlgebraic q).isIntegral
  have hp0 : (minpoly ℚ q).map (algebraMap ℚ ArtinGaloisStruct462) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hq)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (((minpoly ℚ q).map (algebraMap ℚ ArtinGaloisStruct462)).map f).IsRoot (σ (f q)) := by
    rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map]
    have h1 : f.comp (algebraMap ℚ ArtinGaloisStruct462) = (σ : ℂ →+* ℂ).comp (f.comp (algebraMap ℚ ArtinGaloisStruct462)) :=
      RingHom.ext_rat _ _
    have h2 := minpoly.aeval ℚ q
    rw [Polynomial.aeval_def] at h2
    rw [h1, show σ (f q) = (σ : ℂ →+* ℂ) (f q) from rfl, ← Polynomial.hom_eval₂,
      ← Polynomial.hom_eval₂, h2, map_zero, map_zero]
  obtain ⟨q', hq'⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot hp0 witt_subspace_prop_of_mvpoly_poly_lem_138
  exact ⟨q', hq'.symm⟩

theorem artin_galois_eq_lem_904 {J : Type} (σ : ℂ ≃+* ℂ) {t : J → ℂ} {y : ℂ} (hy : IsMvpolyPolyExistsPred264 t y) :
    IsMvpolyPolyExistsPred264 (fun j => σ (t j)) (σ y) := by
  set K := IntermediateField.adjoin ArtinGaloisStruct462 (Set.range t)
  set K' := IntermediateField.adjoin ArtinGaloisStruct462 (Set.range fun j => σ (t j))
  have hmem : ∀ x : K, σ (x : ℂ) ∈ K' := by
    have hle : K.toSubfield ≤ K'.toSubfield.comap (σ : ℂ →+* ℂ) := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro s (⟨q, rfl⟩ | ⟨j, rfl⟩)
      · obtain ⟨q', hq'⟩ := artin_galois_eq_lem_60 σ q
        change σ (algebraMap ArtinGaloisStruct462 ℂ q) ∈ K'
        rw [hq']
        exact K'.algebraMap_mem q'
      · exact IntermediateField.subset_adjoin ArtinGaloisStruct462 _ ⟨j, rfl⟩
    intro x
    exact hle x.2
  let φ : K →+* K' := RingHom.codRestrict ((σ : ℂ →+* ℂ).comp (algebraMap K ℂ)) K' hmem
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp, ?_⟩
  have hcomp : (algebraMap K' ℂ).comp φ = (σ : ℂ →+* ℂ).comp (algebraMap K ℂ) := rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, show σ y = (σ : ℂ →+* ℂ) y from rfl,
    ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpy, map_zero]

end Arithmetic2.AbelianHeights.RelativeForm.ArtinGaloisNs74
