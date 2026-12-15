module
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRings1114

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Fintype
open scoped Nat

variable {g M : ℕ}
theorem submodule_mem_lem_298 {G : ℕ → ℕ} (hC : ArtinGaloisNs8 G) (E : ArtinGaloisNs758) (ψ : WittSubspaceStruct322 g →+* E.K) {s : ℕ}
    (hw : E.ConvexMeasureNs1988 s fun o => ψ (polynomialRingsDef_1114 g M o)) :
    ∃ z : Fin (G s) → WittSubspaceStruct322 g, E.ConvexMeasureNs1988 (G s) (fun i => ψ (z i)) ∧
      (∀ i, z i ∈ polynomialRingsDef_1098 g M ∧ IsIntegral (polynomialRingsDef_278 g M) (z i)) ∧
      ∀ x ∈ polynomialRingsDef_1098 g M, IsIntegral (polynomialRingsDef_278 g M) x →
        x ∈ Submodule.span (polynomialRingsDef_278 g M) (Set.range z) := by
  classical
  set w := fun o => ψ (polynomialRingsDef_1114 g M o)
  obtain ⟨z', matrix_linear_le_lem_2438, hz', h_mem_hyp_2074⟩ := hC E s _ w hw
  set matrix_linear_eq_lem_546 : WittSubspaceStruct322 g →ₐ[ℚ] E.K := ψ.toRatAlgHom
  have hinj : Function.Injective ψ := ψ.injective
  have hgen : ∀ y ∈ gen w, ∃ x ∈ polynomialRingsDef_1098 g M, ψ x = y := by
    intro y hy
    have hle : (gen w).toSubfield ≤ (polynomialRingsDef_1098 g M).map ψ := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨q, rfl⟩
        rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem _ q
      · rintro _ ⟨o, rfl⟩
        exact Subfield.mem_map.2 ⟨polynomialRingsDef_1114 g M o, Subfield.subset_closure ⟨o, rfl⟩, rfl⟩
    exact Subfield.mem_map.1 (hle hy)
  have h_step_hyp_24874 : ∀ r ∈ polynomialRingsDef_278 g M, ψ r ∈ matrixLinearDef_1596 w := by
    have hle : polynomialRingsDef_278 g M ≤ (matrixLinearDef_1596 w).comap matrix_linear_eq_lem_546 := Algebra.adjoin_le (by
      rintro _ ⟨o, rfl⟩
      exact Algebra.subset_adjoin ⟨o, rfl⟩)
    exact fun r hr => hle hr
  have h_exists_hyp_394 : ∀ t ∈ matrixLinearDef_1596 w, ∃ r ∈ polynomialRingsDef_278 g M, ψ r = t := by
    have hle : matrixLinearDef_1596 w ≤ (polynomialRingsDef_278 g M).map matrix_linear_eq_lem_546 := Algebra.adjoin_le (by
      rintro _ ⟨o, rfl⟩
      exact Subalgebra.mem_map.2 ⟨polynomialRingsDef_1114 g M o, Algebra.subset_adjoin ⟨o, rfl⟩, rfl⟩)
    exact fun t ht => Subalgebra.mem_map.1 (hle ht)
  let f : polynomialRingsDef_278 g M →ₐ[ℚ] matrixLinearDef_1596 w :=
    (matrix_linear_eq_lem_546.comp (polynomialRingsDef_278 g M).val).codRestrict _ fun r => h_step_hyp_24874 r r.2
  have hf : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨r, hr, rfl⟩ := h_exists_hyp_394 t ht
    exact ⟨⟨r, hr⟩, rfl⟩
  have hcomm : (algebraMap (matrixLinearDef_1596 w) E.K).comp f.toRingHom =
      ψ.comp (algebraMap (polynomialRingsDef_278 g M) (WittSubspaceStruct322 g)) := RingHom.ext fun _ => rfl
  have h_step_hyp_16948 : ∀ x, IsIntegral (matrixLinearDef_1596 w) (ψ x) → IsIntegral (polynomialRingsDef_278 g M) x := by
    rintro x ⟨p, matrix_linear_eq_lem_7668, hp⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
      ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective f.toRingHom hf p)) matrix_linear_eq_lem_7668
    refine ⟨q, hqm, hinj ?_⟩
    rw [Polynomial.hom_eval₂, ← hcomm, ← Polynomial.eval₂_map, hq, hp, map_zero]
  choose z h_step_hyp_12176 h_lt_hyp_204 using fun i => hgen (z' i) (hz' i).1
  obtain rfl : z' = fun i => ψ (z i) := funext fun i => (h_lt_hyp_204 i).symm
  refine ⟨z, matrix_linear_le_lem_2438, fun i => ⟨h_step_hyp_12176 i, h_step_hyp_16948 _ (hz' i).2⟩, fun x hx hxi => ?_⟩
  have hmem : ψ x ∈ gen w := by
    have hle : polynomialRingsDef_1098 g M ≤ (gen w).toSubfield.comap ψ := Subfield.closure_le.2 (by
      rintro _ ⟨o, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ ⟨o, rfl⟩)
    exact hle hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (h_mem_hyp_2074 _ hmem (IsIntegral.map_of_comp_eq f.toRingHom ψ hcomm hxi))
  choose r hr using fun i => hf (c i)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨r, hinj ?_⟩
  rw [← hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← hr i]
  rfl

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
