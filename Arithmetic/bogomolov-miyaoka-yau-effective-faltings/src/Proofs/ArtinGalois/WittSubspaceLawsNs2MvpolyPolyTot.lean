import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

namespace ArtinGaloisNs1980

open scoped IntermediateField.algebraAdjoinAdjoin

theorem mvpoly_poly_tot_deg_ne_zero_lem_24 {F K : Type} [Field F] [Field K] [Algebra F K] (t a : K)
    (ha : IsAlgebraic F⟮t⟯ a) :
    ∃ G : MvPolynomial (Fin 2) F, G ≠ 0 ∧ MvPolynomial.aeval ![t, a] G = 0 := by
  by_contra h
  push Not at h
  have hind : AlgebraicIndependent F ![t, a] :=
    algebraicIndependent_iff.2 fun p hp => by
      by_contra hp0
      exact h p hp0 hp
  have matrix_linear_mem_lem_1702 := hind.transcendental_adjoin (s := {0}) (i := 1) (by simp)
  have h0 : (![t, a] '' {(0 : Fin 2)}) = {t} := by simp
  rw [h0] at matrix_linear_mem_lem_1702
  exact matrix_linear_mem_lem_1702 (by simpa using ha.restrictScalars (Algebra.adjoin F {t}))

end ArtinGaloisNs1980

theorem ArtinGaloisNs1980 : IsSchemeEqPred16 := by
  intro hS F _ _ C
  obtain ⟨t, ht, hfin⟩ := (hS.val_fld_2422 F C).1
  have : Algebra.IsAlgebraic F⟮t⟯ C.field := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨a, hTop⟩ := Field.exists_primitive_element F⟮t⟯ C.field
  obtain ⟨G, h_ne_zero_hyp_1506, h_le_hyp_4510⟩ := ArtinGaloisNs1980.mvpoly_poly_tot_deg_ne_zero_lem_24 (F := F) t a
    (Algebra.IsAlgebraic.isAlgebraic a)
  refine ⟨G.totalDegree, ![t, a], G, ?_, h_ne_zero_hyp_1506, h_le_hyp_4510, le_rfl⟩
  have hadj := adjoin_adjoin_left F {t} {a}
  rw [hTop, restrictScalars_top] at hadj
  have hr : Set.range ![t, a] = {t} ∪ {a} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_union, Set.mem_singleton_iff]
    constructor <;> rintro (h | h) <;> simp [h]
  rw [hr, ← hadj]

end Arithmetic2.Parshin.WittSubspaceLawsNs2
