module
public import Proofs.SchemesCurves.CoreArithmeticNs2468CoeffExistsPred22
public import Proofs.ArtinGalois.DualMatrixLinearMem
public import Mathlib.FieldTheory.AlgebraicClosure

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.CoreArithmeticNs2468
open NumberField Neron Dual ArtinGaloisNs2388

public theorem core_arithmetic_eq_lem_7838 : IsCoeffExistsPred22 := by
  intro hF L K F _ _ _ _ _ _ a ψ polynomial_rings_eq_lem_148 g m O hcov h_step_hyp_52242
  classical
  obtain ⟨c, 𝒮, hc0, hcover, hreg⟩ := hcov
  obtain ⟨hfin, mvpoly_poly_ideal_exists_lem_42⟩ := hF.polynomial_rings_le_of_finrank_log_lem L K F a ψ polynomial_rings_eq_lem_148
  obtain ⟨L₁, hL₁, prop_fld_2202, hra, hS⟩ := hfin (𝒮.biUnion id) {c}
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let a₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  have hxb : LinearRecurrenceNs4 L (fun j => (m.coord j : K)) := ((hF.core_arithmetic_eq_lem_14966 L K g).1 m).1
  have hab : (algebraMap L₁ ArtinGaloisStruct462).comp a₁ = a := RingHom.ext fun _ => rfl
  obtain ⟨K', _, _, _, hK'⟩ := (mvpoly_poly_ideal_exists_lem_42 L₁ a₁ (algebraMap L₁ ArtinGaloisStruct462) hab).1
  obtain ⟨ψ', h_step_hyp_48136, h_step_hyp_60018, hrange⟩ := (mvpoly_poly_ideal_exists_lem_42 L₁ a₁ (algebraMap L₁ ArtinGaloisStruct462) hab).2 K' hK'
  have h_mem_hyp_1790 : c ∈ L₁ := prop_fld_2202 (Finset.mem_coe.2 (Finset.mem_singleton_self c))
  have h_step_hyp_23174 : ψ' (algebraMap L₁ K' ⟨c, h_mem_hyp_1790⟩) = algebraMap ArtinGaloisStruct462 F c := by
    rw [← RingHom.comp_apply, h_step_hyp_48136.1]; rfl
  have h_step_hyp_25816 : ∀ y : K, ψ' (algebraMap K K' y) = ψ y := fun y => by rw [← RingHom.comp_apply, h_step_hyp_60018]
  have h_mem_hyp_2278 : ∀ S ∈ 𝒮, ∀ z ∈ S, z ∈ ψ'.fieldRange := by
    intro S h_step_hyp_51780 z hz
    have hz' : z ∈ Subfield.closure (Set.range ψ ∪ algebraMap ArtinGaloisStruct462 F '' L₁) :=
      hS (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨S, h_step_hyp_51780, hz⟩))
    rw [hrange]
    refine Subfield.closure_mono (Set.union_subset_union_right _ ?_) hz'
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨⟨q, hq⟩, rfl⟩, rfl⟩
  obtain ⟨B, hB⟩ := (O.toLocalSubring.map ψ).exists_le_valuationSubring
  have h_mem_hyp_3058 : ∀ y ∈ O, ψ y ∈ B := fun y hy => by
    have := hB.1 (show ψ y ∈ (O.toLocalSubring.map ψ).toSubring by
      rw [LocalSubring.map_toSubring]; exact ⟨y, hy, rfl⟩)
    exact this
  have h_step_hyp_18422 : ∀ q : ArtinGaloisStruct462, algebraMap ArtinGaloisStruct462 F q ∈ B := by
    intro q
    letI := a.toAlgebra
    have hq : IsIntegral L q := ((abelian_heights_prop_lem_182 a).isAlgebraic q).isIntegral
    let φ : L →+* B := (ψ.comp (algebraMap L K)).codRestrict B fun l => h_mem_hyp_3058 _ (h_step_hyp_52242 l)
    have hφ : (algebraMap B F).comp φ = (algebraMap ArtinGaloisStruct462 F).comp (algebraMap L ArtinGaloisStruct462) := by
      ext l; exact RingHom.congr_fun polynomial_rings_eq_lem_148.1 l
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq φ (algebraMap ArtinGaloisStruct462 F) hφ hq)
    rw [← hy]; exact y.2
  let O' : ValuationSubring K' := B.comap ψ'
  have h_step_hyp_30214 : O'.comap (algebraMap K K') = O := by
    ext y
    show ψ' (algebraMap K K' y) ∈ B ↔ y ∈ O
    rw [h_step_hyp_25816]
    exact ⟨fun h => artin_galois_mem_lem_868 ψ O B hB h, h_mem_hyp_3058 y⟩
  have h_step_hyp_53116 : ∀ l : L₁, algebraMap L₁ K' l ∈ O' := fun l => by
    show ψ' (algebraMap L₁ K' l) ∈ B
    rw [← RingHom.comp_apply, h_step_hyp_48136.1]; exact h_step_hyp_18422 _
  have halg : Algebra.IsAlgebraic K K' := by
    refine ⟨fun z => ?_⟩
    have hz : z ∈ Subfield.closure (Set.range (algebraMap L₁ K') ∪ Set.range (algebraMap K K')) :=
      hK'.2.2 ▸ Subfield.mem_top z
    rw [← mem_algebraicClosure_iff]
    refine (Subfield.closure_le (t := (algebraicClosure K K').toSubfield)).2 ?_ hz
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · show algebraMap L₁ K' l ∈ algebraicClosure K K'
      rw [mem_algebraicClosure_iff]
      have h_step_hyp_45838 : (letI := a.toAlgebra; IsAlgebraic L (l : ArtinGaloisStruct462)) := (abelian_heights_prop_lem_182 a).isAlgebraic _
      obtain ⟨p, hp0, hp⟩ := h_step_hyp_45838
      have h1 : p.eval₂ a₁ l = 0 := (algebraMap L₁ ArtinGaloisStruct462).injective (by
        rw [Polynomial.hom_eval₂, hab, map_zero]; exact hp)
      refine ⟨p.map (algebraMap L K), (Polynomial.map_ne_zero_iff (algebraMap L K).injective).2 hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hK'.1, ← Polynomial.hom_eval₂, h1, map_zero]
    · exact (algebraicClosure K K').algebraMap_mem k
  obtain ⟨S, h_step_hyp_51780, hSB⟩ := hcover B
  have hpre : ∀ z ∈ S, ∃ y ∈ O', ψ' y = z := fun z hz => by
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 (h_mem_hyp_2278 S h_step_hyp_51780 z hz)
    exact ⟨y, hSB _ hz, rfl⟩
  obtain ⟨n, A, f, hmem, heq⟩ := hreg S h_step_hyp_51780
  choose A' hA' h_step_hyp_32320 using fun j => hpre _ (hmem j).1
  choose f' hf' h_deriv_eq_hyp_8 using fun j i => hpre _ ((hmem j).2 i)
  refine ⟨L₁, K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, a₁, O', ⟨c, h_mem_hyp_1790⟩,
    n, A', f', hK', halg, h_step_hyp_30214, h_step_hyp_53116, fun h => hc0 (congrArg Subtype.val h), fun j => ⟨hA' j, fun i => hf' j i⟩, ?_⟩
  have hsum := ((hF.core_arithmetic_eq_lem_5192 L₁ K' ArtinGaloisStruct462 F (algebraMap L₁ ArtinGaloisStruct462) ψ' g (n + 1)
    (Fin.cons (algebraMap L₁ K' ⟨c, h_mem_hyp_1790⟩ * algebraMap K K' (m.coeff : K)) fun j => -A' j)
    (Fin.cons (algebraMap K K' ∘ fun j => (m.coord j : K)) f') h_step_hyp_48136.1).2 (abelian_heights_prop_lem_182 _)
    ⟨_, artin_galois_prop_lem_1848 hK' hxb⟩ ?_)
  · rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.cons_zero, Fin.cons_succ] at hsum
    rw [add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at hsum
    simp only [sum_eq_lem_32, neg_smul, neg_neg] at hsum
    rw [AbelianHeightsNs168.primeSpectrumCoeffDef, smul_smul]
    exact hsum
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, map_mul, map_neg, h_step_hyp_23174, h_step_hyp_25816, h_step_hyp_32320]
    have hx' : ψ' ∘ (algebraMap K K' ∘ fun j => (m.coord j : K)) = fun j => ψ (m.coord j) :=
      funext fun j => h_step_hyp_25816 _
    have hf'' : ∀ j, ψ' ∘ f' j = f j := fun j => funext (h_deriv_eq_hyp_8 j)
    rw [hx']
    simp only [hf'']
    rw [heq]
    simp only [sum_eq_lem_32, neg_smul, Finset.sum_neg_distrib, add_neg_cancel]

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.CoreArithmeticNs2468
