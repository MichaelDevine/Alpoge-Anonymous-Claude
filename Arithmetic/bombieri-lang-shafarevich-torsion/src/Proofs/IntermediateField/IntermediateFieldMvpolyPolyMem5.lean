module
public import Proofs.MvPolynomial.MvpolyAlgHomSubalgebra

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 Fintype
open scoped Nat

variable {g M : ℕ}
theorem submodule_mem_of_ring_hom_lem_3 {G : ℕ → ℕ} (hC : AuxNs101 G) (E : AuxNs1828) (ψ : aux_sym_10545 g →+* E.K) {s : ℕ}
    (hw : E.AuxStruct302 s fun o => ψ (algHomComplexOptionDef g M o)) :
    ∃ z : Fin (G s) → aux_sym_10545 g, E.AuxStruct302 (G s) (fun i => ψ (z i)) ∧
      (∀ i, z i ∈ subfieldDef_14 g M ∧ IsIntegral (subalgebraDef_3 g M) (z i)) ∧
      ∀ x ∈ subfieldDef_14 g M, IsIntegral (subalgebraDef_3 g M) x →
        x ∈ Submodule.span (subalgebraDef_3 g M) (Set.range z) := by
  classical
  set w := fun o => ψ (algHomComplexOptionDef g M o)
  obtain ⟨z', aux_sym_10797, hz', h_step_26873⟩ := hC E s _ w hw
  set aux_sym_656 : aux_sym_10545 g →ₐ[ℚ] E.K := ψ.toRatAlgHom
  have hinj : Function.Injective ψ := ψ.injective
  have hgen : ∀ y ∈ gen w, ∃ x ∈ subfieldDef_14 g M, ψ x = y := by
    intro y hy
    have hle : (gen w).toSubfield ≤ (subfieldDef_14 g M).map ψ := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨q, rfl⟩
        rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem _ q
      · rintro _ ⟨o, rfl⟩
        exact Subfield.mem_map.2 ⟨algHomComplexOptionDef g M o, Subfield.subset_closure ⟨o, rfl⟩, rfl⟩
    exact Subfield.mem_map.1 (hle hy)
  have h_step_22021 : ∀ r ∈ subalgebraDef_3 g M, ψ r ∈ subalgebraDef_35 w := by
    have hle : subalgebraDef_3 g M ≤ (subalgebraDef_35 w).comap aux_sym_656 := Algebra.adjoin_le (by
      rintro _ ⟨o, rfl⟩
      exact Algebra.subset_adjoin ⟨o, rfl⟩)
    exact fun r hr => hle hr
  have h_step_51041 : ∀ t ∈ subalgebraDef_35 w, ∃ r ∈ subalgebraDef_3 g M, ψ r = t := by
    have hle : subalgebraDef_35 w ≤ (subalgebraDef_3 g M).map aux_sym_656 := Algebra.adjoin_le (by
      rintro _ ⟨o, rfl⟩
      exact Subalgebra.mem_map.2 ⟨algHomComplexOptionDef g M o, Algebra.subset_adjoin ⟨o, rfl⟩, rfl⟩)
    exact fun t ht => Subalgebra.mem_map.1 (hle ht)
  let f : subalgebraDef_3 g M →ₐ[ℚ] subalgebraDef_35 w :=
    (aux_sym_656.comp (subalgebraDef_3 g M).val).codRestrict _ fun r => h_step_22021 r r.2
  have hf : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨r, hr, rfl⟩ := h_step_51041 t ht
    exact ⟨⟨r, hr⟩, rfl⟩
  have hcomm : (algebraMap (subalgebraDef_35 w) E.K).comp f.toRingHom =
      ψ.comp (algebraMap (subalgebraDef_3 g M) (aux_sym_10545 g)) := RingHom.ext fun _ => rfl
  have h_step_14939 : ∀ x, IsIntegral (subalgebraDef_35 w) (ψ x) → IsIntegral (subalgebraDef_3 g M) x := by
    rintro x ⟨p, aux_sym_6094, hp⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
      ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective f.toRingHom hf p)) aux_sym_6094
    refine ⟨q, hqm, hinj ?_⟩
    rw [Polynomial.hom_eval₂, ← hcomm, ← Polynomial.eval₂_map, hq, hp, map_zero]
  choose z h_step_10735 h_step_5275 using fun i => hgen (z' i) (hz' i).1
  obtain rfl : z' = fun i => ψ (z i) := funext fun i => (h_step_5275 i).symm
  refine ⟨z, aux_sym_10797, fun i => ⟨h_step_10735 i, h_step_14939 _ (hz' i).2⟩, fun x hx hxi => ?_⟩
  have hmem : ψ x ∈ gen w := by
    have hle : subfieldDef_14 g M ≤ (gen w).toSubfield.comap ψ := Subfield.closure_le.2 (by
      rintro _ ⟨o, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ ⟨o, rfl⟩)
    exact hle hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (h_step_26873 _ hmem (IsIntegral.map_of_comp_eq f.toRingHom ψ hcomm hxi))
  choose r hr using fun i => hf (c i)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨r, hinj ?_⟩
  rw [← hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← hr i]
  rfl

end aux_sym_5167.aux_sym_6953.AuxNs5683
