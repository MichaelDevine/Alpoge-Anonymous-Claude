module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs1212MatrixLinearEqPart2
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Dual

open NumberField IsDedekindDomain Neron IntermediateField

namespace ArtinGaloisNs2388

section CoreArithmeticNs1800

variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
  {b : L →+* L'} {g : ℕ} {x : Fin g → K}

theorem matrix_linear_mem_lem_1868 (hK : IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) {c : K}
    (hc : c ∈ adjoin L (Set.range x)) : algebraMap K K' c ∈ adjoin L' (Set.range (algebraMap K K' ∘ x)) := by
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap L' K').comp b).toAlgebra
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let h_step_hyp_22850 : K →ₐ[L] K' := { algebraMap K K' with commutes' := fun l => RingHom.congr_fun hK.1 l }
  have h1 : h_step_hyp_22850 c ∈ (adjoin L (Set.range x)).map h_step_hyp_22850 := ⟨c, hc, rfl⟩
  rw [IntermediateField.adjoin_map] at h1
  have h2 : adjoin L (h_step_hyp_22850 '' Set.range x) ≤ (adjoin L' (Set.range (algebraMap K K' ∘ x))).restrictScalars L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact IntermediateField.subset_adjoin L' _ ⟨j, rfl⟩
  exact h2 h1

theorem artin_galois_finite_lem_90 (hK : IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (hfin : FiniteDimensional (adjoin L (Set.range x)) K) :
    FiniteDimensional (adjoin L' (Set.range (algebraMap K K' ∘ x))) K' := by
  set K₀ := adjoin L (Set.range x)
  set M := adjoin L' (Set.range (algebraMap K K' ∘ x))
  let e := Module.finBasis K₀ K
  let f : K₀ →+* M := ((algebraMap K K').comp (algebraMap K₀ K)).codRestrict M fun c => matrix_linear_mem_lem_1868 hK c.2
  have hint : ∀ i, IsIntegral M (algebraMap K K' (e i)) := fun i =>
    IsIntegral.map_of_comp_eq f (algebraMap K K') (RingHom.ext fun _ => rfl) (IsIntegral.of_finite K₀ (e i))
  let N := adjoin M (Set.range (algebraMap K K' ∘ e))
  haveI : FiniteDimensional M N := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact hint i)
  have hN : N = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) :=
      hK.2.2 ▸ Subfield.mem_top z
    refine (Subfield.closure_le (t := N.toSubfield)).2 ?_ hz
    rintro _ (⟨q, rfl⟩ | ⟨k, rfl⟩)
    · exact N.algebraMap_mem ⟨algebraMap L' K' q, M.algebraMap_mem q⟩
    · rw [← e.sum_repr k, map_sum]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def, map_mul]
      exact mul_mem (N.algebraMap_mem (f (e.repr k i))) (IntermediateField.subset_adjoin M _ ⟨i, rfl⟩)
  exact LinearEquiv.finiteDimensional ((IntermediateField.equivOfEq hN).trans IntermediateField.topEquiv).toLinearEquiv

theorem artin_galois_prop_lem_1848 (hK : IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) (hx : LinearRecurrenceNs4 L x) :
    LinearRecurrenceNs4 L' (algebraMap K K' ∘ x) := by
  letI : Algebra L L' := b.toAlgebra
  exact ⟨MatrixLinearNs1212.matrix_linear_eq_lem_5790 L K L' K' x hK hx.1, artin_galois_finite_lem_90 hK hx.2⟩

end CoreArithmeticNs1800

theorem abelian_heights_prop_lem_182 {L : Type} [Field L] [NumberField L] (a : L →+* ArtinGaloisStruct462) :
    (letI := a.toAlgebra; Algebra.IsAlgebraic L ArtinGaloisStruct462) := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L ArtinGaloisStruct462 := IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ ArtinGaloisStruct462) (a.comp (algebraMap ℚ L))) q
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

theorem artin_galois_mem_lem_868 {K' F : Type} [Field K'] [Field F] (ψ : K' →+* F) (O : ValuationSubring K')
    (B : ValuationSubring F) (hB : O.toLocalSubring.map ψ ≤ B.toLocalSubring) {y : K'} (hy : ψ y ∈ B) : y ∈ O := by
  by_contra h_mem_hyp_2612
  have hy0 : y ≠ 0 := fun h => h_mem_hyp_2612 (h ▸ O.zero_mem)
  have hinv : y⁻¹ ∈ O := (O.mem_or_inv_mem y).resolve_left h_mem_hyp_2612
  obtain ⟨hle, hloc⟩ := hB
  have h_mem_hyp_1534 : ψ y⁻¹ ∈ (O.toLocalSubring.map ψ).toSubring := by
    rw [LocalSubring.map_toSubring]
    exact ⟨y⁻¹, hinv, rfl⟩
  let z : (O.toLocalSubring.map ψ).toSubring := ⟨ψ y⁻¹, h_mem_hyp_1534⟩
  have hunit : IsUnit (Subring.inclusion hle z) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨ψ y, hy⟩, Subtype.ext ?_⟩
    change ψ y⁻¹ * ψ y = 1
    rw [← map_mul, inv_mul_cancel₀ hy0, map_one]
  haveI := hloc
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 (isUnit_of_map_unit (Subring.inclusion hle) z hunit)
  obtain ⟨o, ho, h_step_hyp_36450⟩ := Subring.mem_map.1 (show (w : F) ∈ O.toLocalSubring.toSubring.map ψ from w.2)
  have h1 : ψ (y⁻¹ * o) = ψ 1 := by
    rw [map_mul, h_step_hyp_36450, map_one]
    exact congrArg Subtype.val hw
  have h2 := ψ.injective h1
  rw [inv_mul_eq_one₀ hy0] at h2
  exact h_mem_hyp_2612 (h2 ▸ ho)

end ArtinGaloisNs2388

open ArtinGaloisNs2388 in
public theorem artin_galois_eq_lem_3090 : IsCoreArithmeticEqPred932 := by
  intro _ h_le_hyp_9956 h_le_hyp_11758 val_fld_5846 primeDef_116 L K F _ _ _ _ _ _ a ψ polynomial_rings_eq_lem_148 g m hcov
  classical
  obtain ⟨c, 𝒮, hc0, hcover, hreg⟩ := hcov
  obtain ⟨hfin, mvpoly_poly_ideal_exists_lem_42⟩ := primeDef_116 L K F a ψ polynomial_rings_eq_lem_148
  obtain ⟨L₁, hL₁, prop_fld_2202, hra, hS⟩ := hfin (𝒮.biUnion id) {c}
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let a₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  have hxb : LinearRecurrenceNs4 L (fun j => (m.coord j : K)) := ((h_le_hyp_11758 L K g).1 m).1
  refine ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hK' => ?_⟩
  obtain ⟨a', ha'⟩ := (val_fld_5846 L₁ (algebraMap L₁ ArtinGaloisStruct462)).2.2.2 L' b
  have hab : a'.comp (b.comp a₁) = a := by rw [← RingHom.comp_assoc, ha']; rfl
  obtain ⟨ψ', h_step_hyp_48136, h_step_hyp_60018, hrange⟩ := (mvpoly_poly_ideal_exists_lem_42 L' (b.comp a₁) a' hab).2 K' hK'
  have h_mem_hyp_1790 : c ∈ L₁ := prop_fld_2202 (Finset.mem_coe.2 (Finset.mem_singleton_self c))
  have hc' : a' (b ⟨c, h_mem_hyp_1790⟩) = c := RingHom.congr_fun ha' ⟨c, h_mem_hyp_1790⟩
  have h_step_hyp_23174 : ψ' (algebraMap L' K' (b ⟨c, h_mem_hyp_1790⟩)) = algebraMap ArtinGaloisStruct462 F c := by
    rw [← RingHom.comp_apply, h_step_hyp_48136.1, RingHom.comp_apply, hc']
  have h_step_hyp_25816 : ∀ y : K, ψ' (algebraMap K K' y) = ψ y := fun y => by rw [← RingHom.comp_apply, h_step_hyp_60018]
  have h_mem_hyp_2278 : ∀ S ∈ 𝒮, ∀ z ∈ S, z ∈ ψ'.fieldRange := by
    intro S h_step_hyp_51780 z hz
    have hz' : z ∈ Subfield.closure (Set.range ψ ∪ algebraMap ArtinGaloisStruct462 F '' L₁) :=
      hS (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨S, h_step_hyp_51780, hz⟩))
    rw [hrange]
    refine Subfield.closure_mono (Set.union_subset_union_right _ ?_) hz'
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨b ⟨q, hq⟩, RingHom.congr_fun ha' ⟨q, hq⟩⟩, rfl⟩
  refine ⟨b ⟨c, h_mem_hyp_1790⟩, fun O' h_eq_hyp_4800 _ => ?_, (map_ne_zero b).2 fun h => hc0 (congrArg Subtype.val h)⟩
  let ArtinGaloisNs2824 : ValuationSubring K' := { O'.toSubring with mem_or_inv_mem' := h_eq_hyp_4800.1 }
  obtain ⟨B, hB⟩ := (ArtinGaloisNs2824.toLocalSubring.map ψ').exists_le_valuationSubring
  obtain ⟨S, h_step_hyp_51780, hSB⟩ := hcover B
  have hpre : ∀ z ∈ S, ∃ y ∈ O', ψ' y = z := fun z hz => by
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 (h_mem_hyp_2278 S h_step_hyp_51780 z hz)
    exact ⟨y, artin_galois_mem_lem_868 ψ' ArtinGaloisNs2824 B hB (hSB _ hz), rfl⟩
  obtain ⟨n, A, f, hmem, heq⟩ := hreg S h_step_hyp_51780
  choose A' hA' h_step_hyp_32320 using fun j => hpre _ (hmem j).1
  choose f' hf' h_deriv_eq_hyp_8 using fun j i => hpre _ ((hmem j).2 i)
  refine ⟨n, A', f', fun j => ⟨hA' j, fun i => hf' j i⟩, ?_⟩
  have hsum := ((h_le_hyp_9956 L' K' ArtinGaloisStruct462 F a' ψ' g (n + 1)
    (Fin.cons (algebraMap L' K' (b ⟨c, h_mem_hyp_1790⟩) * algebraMap K K' (m.coeff : K)) fun j => -A' j)
    (Fin.cons (algebraMap K K' ∘ fun j => (m.coord j : K)) f') h_step_hyp_48136.1).2 (abelian_heights_prop_lem_182 a')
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

end Arithmetic2.AbelianHeights.Dual
