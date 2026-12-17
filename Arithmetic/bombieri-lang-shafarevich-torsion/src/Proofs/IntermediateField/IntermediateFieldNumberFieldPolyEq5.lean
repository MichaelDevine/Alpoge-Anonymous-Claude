module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open aux_sym_5167.aux_sym_6953.AuxNs108 aux_sym_5167.aux_sym_6953.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs365

variable [Algebra aux_sym_7787 ℂ]

theorem alg_hom_eq_lem_7 (σ : ℂ ≃+* ℂ) (q : aux_sym_7787) :
    ∃ q' : aux_sym_7787, σ (algebraMap aux_sym_7787 ℂ q) = algebraMap aux_sym_7787 ℂ q' := by
  set f := algebraMap aux_sym_7787 ℂ
  have hq : IsIntegral ℚ q := (Algebra.IsAlgebraic.isAlgebraic q).isIntegral
  have hp0 : (minpoly ℚ q).map (algebraMap ℚ aux_sym_7787) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hq)
  have aux_sym_5102 : (((minpoly ℚ q).map (algebraMap ℚ aux_sym_7787)).map f).IsRoot (σ (f q)) := by
    rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map]
    have h1 : f.comp (algebraMap ℚ aux_sym_7787) = (σ : ℂ →+* ℂ).comp (f.comp (algebraMap ℚ aux_sym_7787)) :=
      RingHom.ext_rat _ _
    have h2 := minpoly.aeval ℚ q
    rw [Polynomial.aeval_def] at h2
    rw [h1, show σ (f q) = (σ : ℂ →+* ℂ) (f q) from rfl, ← Polynomial.hom_eval₂,
      ← Polynomial.hom_eval₂, h2, map_zero, map_zero]
  obtain ⟨q', hq'⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot hp0 aux_sym_5102
  exact ⟨q', hq'.symm⟩

theorem aux_lem_3055 {J : Type} (σ : ℂ ≃+* ℂ) {t : J → ℂ} {y : ℂ} (hy : auxDef_11208 t y) :
    auxDef_11208 (fun j => σ (t j)) (σ y) := by
  set K := IntermediateField.adjoin aux_sym_7787 (Set.range t)
  set K' := IntermediateField.adjoin aux_sym_7787 (Set.range fun j => σ (t j))
  have hmem : ∀ x : K, σ (x : ℂ) ∈ K' := by
    have hle : K.toSubfield ≤ K'.toSubfield.comap (σ : ℂ →+* ℂ) := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro s (⟨q, rfl⟩ | ⟨j, rfl⟩)
      · obtain ⟨q', hq'⟩ := alg_hom_eq_lem_7 σ q
        change σ (algebraMap aux_sym_7787 ℂ q) ∈ K'
        rw [hq']
        exact K'.algebraMap_mem q'
      · exact IntermediateField.subset_adjoin aux_sym_7787 _ ⟨j, rfl⟩
    intro x
    exact hle x.2
  let φ : K →+* K' := RingHom.codRestrict ((σ : ℂ →+* ℂ).comp (algebraMap K ℂ)) K' hmem
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp, ?_⟩
  have hcomp : (algebraMap K' ℂ).comp φ = (σ : ℂ →+* ℂ).comp (algebraMap K ℂ) := rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, show σ y = (σ : ℂ →+* ℂ) y from rfl,
    ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpy, map_zero]

end aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs365
