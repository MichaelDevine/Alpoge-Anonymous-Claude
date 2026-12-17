module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open aux_sym_5167.aux_sym_6953.AuxNs108 aux_sym_5167.aux_sym_6953.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs365

private theorem of_ring_hom_alg_hom_lem_24 {R S : Type*} [CommRing R] [CommRing S] [Algebra R ℂ]
    [Algebra S ℂ] (f : R →+* S) (hf : Function.Injective f)
    (hc : (algebraMap S ℂ).comp f = algebraMap R ℂ) {y : ℂ}
    (hy : IsAlgebraic R y) : IsAlgebraic S y := by
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).mpr hp, ?_⟩
  rw [aeval_def, eval₂_map, hc]
  exact hpy

variable [Algebra aux_sym_7787 ℂ]

theorem aux_lem_28704 {J : Type} {t : J → ℂ} {y : ℂ} (h : y ∈ adjoin aux_sym_7787 (Set.range t)) :
    auxDef_11208 t y :=
  isAlgebraic_algebraMap (R := adjoin aux_sym_7787 (Set.range t)) (⟨y, h⟩ : adjoin aux_sym_7787 (Set.range t))

theorem of_complex_lem_700 {I J : Type} {v : I → ℂ} {t : J → ℂ} {y : ℂ}
    (h : ∀ i, v i ∈ adjoin aux_sym_7787 (Set.range t)) (hy : auxDef_11208 v y) : auxDef_11208 t y := by
  have hle : adjoin aux_sym_7787 (Set.range v) ≤ adjoin aux_sym_7787 (Set.range t) :=
    adjoin_le_iff.mpr (Set.range_subset_iff.mpr h)
  exact of_ring_hom_alg_hom_lem_24 (IntermediateField.inclusion hle).toRingHom
    (IntermediateField.inclusion hle).toRingHom.injective (RingHom.ext fun _ => rfl) hy

theorem subfield_mem_of_complex_lem {J : Type} {t : J → ℂ} {S : Set ℂ} (hS : ∀ y ∈ S, auxDef_11208 t y) :
    ∀ y ∈ Subfield.closure S, auxDef_11208 t y := by
  intro y hy
  have hle : Subfield.closure S ≤ (algebraicClosure (adjoin aux_sym_7787 (Set.range t)) ℂ).toSubfield :=
    Subfield.closure_le.mpr fun z hz => mem_algebraicClosure_iff.mpr (hS z hz)
  exact mem_algebraicClosure_iff.mp (hle hy)

theorem of_mvpoly_poly_lem_3 {G : ℕ} {u : Fin G → ℂ} {Φ : (MvPolynomial (Fin G) aux_sym_7787)[X]}
    (hΦ : Φ.Monic) {y : ℂ}
    (hy : Φ.eval₂ (MvPolynomial.aeval u).toRingHom y = 0) : auxDef_11208 u y := by
  set A := adjoin aux_sym_7787 (Set.range u)
  let φ : MvPolynomial (Fin G) aux_sym_7787 →+* A :=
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

private theorem complex_le_of_subfield_lem {J : Type} {T : J → ℂ} {E : Subfield ℂ}
    (hT : ∀ j, T j ∈ E) :
    (adjoin aux_sym_7787 (Set.range T)).toSubfield ≤ (algebraicClosure E ℂ).toSubfield := by
  rw [adjoin_toSubfield, Subfield.closure_le]
  rintro z (⟨a, rfl⟩ | ⟨j, rfl⟩)
  · rw [SetLike.mem_coe, IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
    obtain ⟨p, hp, hpa⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a
    have hq : IsAlgebraic ℚ (algebraMap aux_sym_7787 ℂ a) := by
      refine ⟨p, hp, ?_⟩
      rw [aeval_def,
        ← RingHom.ext_rat ((algebraMap aux_sym_7787 ℂ).comp (algebraMap ℚ aux_sym_7787)) (algebraMap ℚ ℂ),
        ← hom_eval₂, ← aeval_def, hpa, map_zero]
    exact of_ring_hom_alg_hom_lem_24 (algebraMap ℚ E) (algebraMap ℚ E).injective
      (RingHom.ext_rat _ _) hq
  · rw [SetLike.mem_coe, IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (R := E) (⟨T j, hT j⟩ : E)

theorem of_subfield_complex_lem_15 {J : Type} {T : J → ℂ} {E : Subfield ℂ} (hT : ∀ j, T j ∈ E) {y : ℂ}
    (hy : auxDef_11208 T y) : IsAlgebraic E y := by
  have hle := complex_le_of_subfield_lem hT
  let f : adjoin aux_sym_7787 (Set.range T) →+* algebraicClosure E ℂ :=
    { toFun := fun x => ⟨x.1, hle x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hC : IsAlgebraic (algebraicClosure E ℂ) y :=
    of_ring_hom_alg_hom_lem_24 f f.injective (RingHom.ext fun _ => rfl) hy
  exact hC.restrictScalars E

end aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs365
