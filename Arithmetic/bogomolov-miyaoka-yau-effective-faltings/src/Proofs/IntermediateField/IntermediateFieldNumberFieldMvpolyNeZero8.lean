import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

namespace AuxNs4290

open scoped IntermediateField.algebraAdjoinAdjoin

theorem aux_ne_zero_lem_520 {F K : Type} [Field F] [Field K] [Algebra F K] (t a : K)
    (ha : IsAlgebraic F⟮t⟯ a) :
    ∃ G : MvPolynomial (Fin 2) F, G ≠ 0 ∧ MvPolynomial.aeval ![t, a] G = 0 := by
  by_contra h
  push Not at h
  have hind : AlgebraicIndependent F ![t, a] :=
    algebraicIndependent_iff.2 fun p hp => by
      by_contra hp0
      exact h p hp0 hp
  have aux_sym_6778 := hind.transcendental_adjoin (s := {0}) (i := 1) (by simp)
  have h0 : (![t, a] '' {(0 : Fin 2)}) = {t} := by simp
  rw [h0] at aux_sym_6778
  exact aux_sym_6778 (by simpa using ha.restrictScalars (Algebra.adjoin F {t}))

end AuxNs4290

theorem AuxNs4290 : auxDef_10603 := by
  intro hS F _ _ C
  obtain ⟨t, ht, hfin⟩ := (hS.fld_1081 F C).1
  have : Algebra.IsAlgebraic F⟮t⟯ C.field := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨a, hTop⟩ := Field.exists_primitive_element F⟮t⟯ C.field
  obtain ⟨G, h_step_41509, h_step_16401⟩ := AuxNs4290.aux_ne_zero_lem_520 (F := F) t a
    (Algebra.IsAlgebraic.isAlgebraic a)
  refine ⟨G.totalDegree, ![t, a], G, ?_, h_step_41509, h_step_16401, le_rfl⟩
  have hadj := adjoin_adjoin_left F {t} {a}
  rw [hTop, restrictScalars_top] at hadj
  have hr : Set.range ![t, a] = {t} ∪ {a} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_union, Set.mem_singleton_iff]
    constructor <;> rintro (h | h) <;> simp [h]
  rw [hr, ← hadj]

end aux_sym_5167.AuxNs6225.aux_sym_3661
