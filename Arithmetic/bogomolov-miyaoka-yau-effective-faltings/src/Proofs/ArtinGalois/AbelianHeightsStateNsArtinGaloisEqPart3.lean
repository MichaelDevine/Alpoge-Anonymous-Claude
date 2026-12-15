import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace ArtinGaloisNs660

open IntermediateField in
theorem artin_galois_eq_lem_5068 {F E K L : Type} [Field F] [Field E] [Field K] [Field L] [Algebra F E]
    [Algebra F K] [Algebra E L] (i : K →+* L)
    (hi : ∀ a, i (algebraMap F K a) = algebraMap E L (algebraMap F E a))
    (htop : adjoin E (Set.range i) = ⊤) (z : Fin 2 → K) (hz : adjoin F (Set.range z) = ⊤) :
    adjoin E (Set.range (i ∘ z)) = ⊤ := by
  set T := adjoin E (Set.range (i ∘ z))
  let S : IntermediateField F K := (T.toSubfield.comap i).toIntermediateField fun a => by
    change i (algebraMap F K a) ∈ T
    rw [hi]
    exact T.algebraMap_mem _
  have hS : adjoin F (Set.range z) ≤ S := by
    rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact subset_adjoin E _ ⟨j, rfl⟩
  rw [hz] at hS
  refine eq_top_iff.2 ?_
  rw [← htop, adjoin_le_iff]
  rintro _ ⟨f, rfl⟩
  exact hS (Set.mem_univ f)

theorem log_height_finrank_eq_lem_12 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (hE : MilnorWood.MatrixLinearNs110.LogHeightFinrankStruct28) (c : F) :
    Height.logHeight₁ (algebraMap F E c) = Module.finrank F E * Height.logHeight₁ c := by
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight₁_eq_logHeight,
    ← hE F E (Fin 2) ![c, 1]]
  congr 1
  ext j
  fin_cases j <;> simp

end ArtinGaloisNs660

theorem ArtinGaloisNs660 : IsCoreArithmeticEqPred2926 := by
  intro g F E _ _ _ _ _ C C' p n z G hp hG
  obtain ⟨i, hi, htop, -⟩ := g.val_fld_248 F E C C' p hp
  have hinj : Function.Injective (algebraMap F E) := (algebraMap F E).injective
  obtain ⟨hz, h_ne_zero_hyp_1506, matrix_linear_eq_of_mvpoly_poly_lem_12, IsPolyCoeffNatDegLePred6⟩ := hG
  refine ⟨i ∘ z, MvPolynomial.map (algebraMap F E) G, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ArtinGaloisNs660.artin_galois_eq_lem_5068 i hi htop z hz
  · exact fun h => h_ne_zero_hyp_1506 (MvPolynomial.map_injective _ hinj (by simpa using h))
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    have : (algebraMap E C'.field).comp (algebraMap F E) = i.comp (algebraMap F C.field) := by
      ext a; exact (hi a).symm
    rw [this, ← MvPolynomial.eval₂_comp_left, ← MvPolynomial.aeval_def, matrix_linear_eq_of_mvpoly_poly_lem_12, map_zero]
  · rw [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _ hinj]
    exact IsPolyCoeffNatDegLePred6
  · simp only [logHeightSuppCoeffDef, MvPolynomial.support_map_of_injective _ hinj, MvPolynomial.coeff_map,
      ArtinGaloisNs660.log_height_finrank_eq_lem_12 g.val_fld_3110, Finset.mul_sum]

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
