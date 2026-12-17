module
public import Proofs.General.AuxLemmas259
public import Proofs.MvPolynomial.MvpolyLinIndepLinearMapIff
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.Dual

open NumberField IsDedekindDomain AuxNs4886 IntermediateField

namespace AuxNs5233

section AuxNs3093

variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
  {b : L →+* L'} {g : ℕ} {x : Fin g → K}

theorem aux_mem_lem_1837 (hK : IsCompositumInternal b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) {c : K}
    (hc : c ∈ adjoin L (Set.range x)) : algebraMap K K' c ∈ adjoin L' (Set.range (algebraMap K K' ∘ x)) := by
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap L' K').comp b).toAlgebra
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let h_step_20216 : K →ₐ[L] K' := { algebraMap K K' with commutes' := fun l => RingHom.congr_fun hK.1 l }
  have h1 : h_step_20216 c ∈ (adjoin L (Set.range x)).map h_step_20216 := ⟨c, hc, rfl⟩
  rw [IntermediateField.adjoin_map] at h1
  have h2 : adjoin L (h_step_20216 '' Set.range x) ≤ (adjoin L' (Set.range (algebraMap K K' ∘ x))).restrictScalars L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact IntermediateField.subset_adjoin L' _ ⟨j, rfl⟩
  exact h2 h1

theorem aux_lem_33299 (hK : IsCompositumInternal b (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (hfin : FiniteDimensional (adjoin L (Set.range x)) K) :
    FiniteDimensional (adjoin L' (Set.range (algebraMap K K' ∘ x))) K' := by
  set K₀ := adjoin L (Set.range x)
  set M := adjoin L' (Set.range (algebraMap K K' ∘ x))
  let e := Module.finBasis K₀ K
  let f : K₀ →+* M := ((algebraMap K K').comp (algebraMap K₀ K)).codRestrict M fun c => aux_mem_lem_1837 hK c.2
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

theorem alg_hom_lem_125 (hK : IsCompositumInternal b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) (hx : AuxNs146 L x) :
    AuxNs146 L' (algebraMap K K' ∘ x) := by
  letI : Algebra L L' := b.toAlgebra
  exact ⟨AuxNs3081.aux_lem_13746 L K L' K' x hK hx.1, aux_lem_33299 hK hx.2⟩

end AuxNs3093

theorem of_number_field_ring_hom_lem_7 {L : Type} [Field L] [NumberField L] (a : L →+* aux_sym_7787) :
    (letI := a.toAlgebra; Algebra.IsAlgebraic L aux_sym_7787) := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L aux_sym_7787 := IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ aux_sym_7787) (a.comp (algebraMap ℚ L))) q
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

theorem mem_of_ring_hom_lem_26 {K' F : Type} [Field K'] [Field F] (ψ : K' →+* F) (O : ValuationSubring K')
    (B : ValuationSubring F) (hB : O.toLocalSubring.map ψ ≤ B.toLocalSubring) {y : K'} (hy : ψ y ∈ B) : y ∈ O := by
  by_contra h_step_33697
  have hy0 : y ≠ 0 := fun h => h_step_33697 (h ▸ O.zero_mem)
  have hinv : y⁻¹ ∈ O := (O.mem_or_inv_mem y).resolve_left h_step_33697
  obtain ⟨hle, hloc⟩ := hB
  have h_step_19002 : ψ y⁻¹ ∈ (O.toLocalSubring.map ψ).toSubring := by
    rw [LocalSubring.map_toSubring]
    exact ⟨y⁻¹, hinv, rfl⟩
  let z : (O.toLocalSubring.map ψ).toSubring := ⟨ψ y⁻¹, h_step_19002⟩
  have hunit : IsUnit (Subring.inclusion hle z) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨ψ y, hy⟩, Subtype.ext ?_⟩
    change ψ y⁻¹ * ψ y = 1
    rw [← map_mul, inv_mul_cancel₀ hy0, map_one]
  haveI := hloc
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 (isUnit_of_map_unit (Subring.inclusion hle) z hunit)
  obtain ⟨o, ho, h_step_32165⟩ := Subring.mem_map.1 (show (w : F) ∈ O.toLocalSubring.toSubring.map ψ from w.2)
  have h1 : ψ (y⁻¹ * o) = ψ 1 := by
    rw [map_mul, h_step_32165, map_one]
    exact congrArg Subtype.val hw
  have h2 := ψ.injective h1
  rw [inv_mul_eq_one₀ hy0] at h2
  exact h_step_33697 (h2 ▸ ho)

end AuxNs5233

open AuxNs5233 in
public theorem aux_lem_10072 : auxDef_4388 := by
  intro _ h_step_35481 h_step_42221 aux_sym_9614 aux_sym_4697 L K F _ _ _ _ _ _ a ψ aux_sym_446 g m hcov
  classical
  obtain ⟨c, 𝒮, hc0, hcover, hreg⟩ := hcov
  obtain ⟨hfin, aux_sym_10764⟩ := aux_sym_4697 L K F a ψ aux_sym_446
  obtain ⟨L₁, hL₁, aux_sym_10160, hra, hS⟩ := hfin (𝒮.biUnion id) {c}
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let a₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  have hxb : AuxNs146 L (fun j => (m.coord j : K)) := ((h_step_42221 L K g).1 m).1
  refine ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hK' => ?_⟩
  obtain ⟨a', ha'⟩ := (aux_sym_9614 L₁ (algebraMap L₁ aux_sym_7787)).2.2.2 L' b
  have hab : a'.comp (b.comp a₁) = a := by rw [← RingHom.comp_assoc, ha']; rfl
  obtain ⟨ψ', h_step_42591, h_step_53126, hrange⟩ := (aux_sym_10764 L' (b.comp a₁) a' hab).2 K' hK'
  have h_step_22292 : c ∈ L₁ := aux_sym_10160 (Finset.mem_coe.2 (Finset.mem_singleton_self c))
  have hc' : a' (b ⟨c, h_step_22292⟩) = c := RingHom.congr_fun ha' ⟨c, h_step_22292⟩
  have h_step_20513 : ψ' (algebraMap L' K' (b ⟨c, h_step_22292⟩)) = algebraMap aux_sym_7787 F c := by
    rw [← RingHom.comp_apply, h_step_42591.1, RingHom.comp_apply, hc']
  have h_step_22824 : ∀ y : K, ψ' (algebraMap K K' y) = ψ y := fun y => by rw [← RingHom.comp_apply, h_step_53126]
  have h_step_29691 : ∀ S ∈ 𝒮, ∀ z ∈ S, z ∈ ψ'.fieldRange := by
    intro S h_step_45844 z hz
    have hz' : z ∈ Subfield.closure (Set.range ψ ∪ algebraMap aux_sym_7787 F '' L₁) :=
      hS (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨S, h_step_45844, hz⟩))
    rw [hrange]
    refine Subfield.closure_mono (Set.union_subset_union_right _ ?_) hz'
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨b ⟨q, hq⟩, RingHom.congr_fun ha' ⟨q, hq⟩⟩, rfl⟩
  refine ⟨b ⟨c, h_step_22292⟩, fun O' h_step_27837 _ => ?_, (map_ne_zero b).2 fun h => hc0 (congrArg Subtype.val h)⟩
  let aux_sym_9773 : ValuationSubring K' := { O'.toSubring with mem_or_inv_mem' := h_step_27837.1 }
  obtain ⟨B, hB⟩ := (aux_sym_9773.toLocalSubring.map ψ').exists_le_valuationSubring
  obtain ⟨S, h_step_45844, hSB⟩ := hcover B
  have hpre : ∀ z ∈ S, ∃ y ∈ O', ψ' y = z := fun z hz => by
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 (h_step_29691 S h_step_45844 z hz)
    exact ⟨y, mem_of_ring_hom_lem_26 ψ' aux_sym_9773 B hB (hSB _ hz), rfl⟩
  obtain ⟨n, A, f, hmem, heq⟩ := hreg S h_step_45844
  choose A' hA' h_step_28492 using fun j => hpre _ (hmem j).1
  choose f' hf' h_step_11906 using fun j i => hpre _ ((hmem j).2 i)
  refine ⟨n, A', f', fun j => ⟨hA' j, fun i => hf' j i⟩, ?_⟩
  have hsum := ((h_step_35481 L' K' aux_sym_7787 F a' ψ' g (n + 1)
    (Fin.cons (algebraMap L' K' (b ⟨c, h_step_22292⟩) * algebraMap K K' (m.coeff : K)) fun j => -A' j)
    (Fin.cons (algebraMap K K' ∘ fun j => (m.coord j : K)) f') h_step_42591.1).2 (of_number_field_ring_hom_lem_7 a')
    ⟨_, alg_hom_lem_125 hK' hxb⟩ ?_)
  · rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.cons_zero, Fin.cons_succ] at hsum
    rw [add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at hsum
    simp only [aux_sym_198, neg_smul, neg_neg] at hsum
    rw [AuxNs1953.kaehlerAlgHomCoeffDef, smul_smul]
    exact hsum
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, map_mul, map_neg, h_step_20513, h_step_22824, h_step_28492]
    have hx' : ψ' ∘ (algebraMap K K' ∘ fun j => (m.coord j : K)) = fun j => ψ (m.coord j) :=
      funext fun j => h_step_22824 _
    have hf'' : ∀ j, ψ' ∘ f' j = f j := fun j => funext (h_step_11906 j)
    rw [hx']
    simp only [hf'']
    rw [heq]
    simp only [aux_sym_198, neg_smul, Finset.sum_neg_distrib, add_neg_cancel]

end aux_sym_5167.aux_sym_6953.Dual
