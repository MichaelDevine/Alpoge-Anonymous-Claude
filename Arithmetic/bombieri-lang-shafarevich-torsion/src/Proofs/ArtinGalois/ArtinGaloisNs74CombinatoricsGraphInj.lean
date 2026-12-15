module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open Arithmetic2.AbelianHeights.RelativeForm Arithmetic2.AbelianHeights.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace Arithmetic2.AbelianHeights.RelativeForm.ArtinGaloisNs74

private theorem combinatorics_graph_prop_of_inj_lem_10 {R S : Type*} [CommRing R] [CommRing S] [Algebra R ℂ]
    [Algebra S ℂ] (f : R →+* S) (hf : Function.Injective f)
    (hc : (algebraMap S ℂ).comp f = algebraMap R ℂ) {y : ℂ}
    (hy : IsAlgebraic R y) : IsAlgebraic S y := by
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).mpr hp, ?_⟩
  rw [aeval_def, eval₂_map, hc]
  exact hpy

variable [Algebra ArtinGaloisStruct462 ℂ]

theorem artin_galois_mem_lem_1210 {J : Type} {t : J → ℂ} {y : ℂ} (h : y ∈ adjoin ArtinGaloisStruct462 (Set.range t)) :
    IsMvpolyPolyExistsPred264 t y :=
  isAlgebraic_algebraMap (R := adjoin ArtinGaloisStruct462 (Set.range t)) (⟨y, h⟩ : adjoin ArtinGaloisStruct462 (Set.range t))

theorem artin_galois_prop_lem_2326 {I J : Type} {v : I → ℂ} {t : J → ℂ} {y : ℂ}
    (h : ∀ i, v i ∈ adjoin ArtinGaloisStruct462 (Set.range t)) (hy : IsMvpolyPolyExistsPred264 v y) : IsMvpolyPolyExistsPred264 t y := by
  have hle : adjoin ArtinGaloisStruct462 (Set.range v) ≤ adjoin ArtinGaloisStruct462 (Set.range t) :=
    adjoin_le_iff.mpr (Set.range_subset_iff.mpr h)
  exact combinatorics_graph_prop_of_inj_lem_10 (IntermediateField.inclusion hle).toRingHom
    (IntermediateField.inclusion hle).toRingHom.injective (RingHom.ext fun _ => rfl) hy

theorem artin_galois_mem_lem_594 {J : Type} {t : J → ℂ} {S : Set ℂ} (hS : ∀ y ∈ S, IsMvpolyPolyExistsPred264 t y) :
    ∀ y ∈ Subfield.closure S, IsMvpolyPolyExistsPred264 t y := by
  intro y hy
  have hle : Subfield.closure S ≤ (algebraicClosure (adjoin ArtinGaloisStruct462 (Set.range t)) ℂ).toSubfield :=
    Subfield.closure_le.mpr fun z hz => mem_algebraicClosure_iff.mpr (hS z hz)
  exact mem_algebraicClosure_iff.mp (hle hy)

theorem artin_galois_prop_of_mvpoly_poly_lem_12 {G : ℕ} {u : Fin G → ℂ} {Φ : (MvPolynomial (Fin G) ArtinGaloisStruct462)[X]}
    (hΦ : Φ.Monic) {y : ℂ}
    (hy : Φ.eval₂ (MvPolynomial.aeval u).toRingHom y = 0) : IsMvpolyPolyExistsPred264 u y := by
  set A := adjoin ArtinGaloisStruct462 (Set.range u)
  let φ : MvPolynomial (Fin G) ArtinGaloisStruct462 →+* A :=
    (MvPolynomial.aeval fun i => (⟨u i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : A)).toRingHom
  have hc : (algebraMap A ℂ).comp φ = (MvPolynomial.aeval u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ]
    · intro i
      simp [φ]
  refine ⟨Φ.map φ, (hΦ.map φ).ne_zero, ?_⟩
  rw [aeval_def, eval₂_map, hc]
  exact hy

private theorem artin_galois_le_lem_1046 {J : Type} {T : J → ℂ} {E : Subfield ℂ}
    (hT : ∀ j, T j ∈ E) :
    (adjoin ArtinGaloisStruct462 (Set.range T)).toSubfield ≤ (algebraicClosure E ℂ).toSubfield := by
  rw [adjoin_toSubfield, Subfield.closure_le]
  rintro z (⟨a, rfl⟩ | ⟨j, rfl⟩)
  · rw [SetLike.mem_coe, IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
    obtain ⟨p, hp, hpa⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a
    have hq : IsAlgebraic ℚ (algebraMap ArtinGaloisStruct462 ℂ a) := by
      refine ⟨p, hp, ?_⟩
      rw [aeval_def,
        ← RingHom.ext_rat ((algebraMap ArtinGaloisStruct462 ℂ).comp (algebraMap ℚ ArtinGaloisStruct462)) (algebraMap ℚ ℂ),
        ← hom_eval₂, ← aeval_def, hpa, map_zero]
    exact combinatorics_graph_prop_of_inj_lem_10 (algebraMap ℚ E) (algebraMap ℚ E).injective
      (RingHom.ext_rat _ _) hq
  · rw [SetLike.mem_coe, IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (R := E) (⟨T j, hT j⟩ : E)

theorem artin_galois_prop_lem_2130 {J : Type} {T : J → ℂ} {E : Subfield ℂ} (hT : ∀ j, T j ∈ E) {y : ℂ}
    (hy : IsMvpolyPolyExistsPred264 T y) : IsAlgebraic E y := by
  have hle := artin_galois_le_lem_1046 hT
  let f : adjoin ArtinGaloisStruct462 (Set.range T) →+* algebraicClosure E ℂ :=
    { toFun := fun x => ⟨x.1, hle x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hC : IsAlgebraic (algebraicClosure E ℂ) y :=
    combinatorics_graph_prop_of_inj_lem_10 f f.injective (RingHom.ext fun _ => rfl) hy
  exact hC.restrictScalars E

end Arithmetic2.AbelianHeights.RelativeForm.ArtinGaloisNs74
