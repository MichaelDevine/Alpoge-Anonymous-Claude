module
public import Proofs.NumberField.NumberFieldKaehlerRingHom
public import Proofs.IntermediateField.IntermediateFieldNumberFieldLinearMapMem
public import Mathlib.FieldTheory.AlgebraicClosure

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs4218
open NumberField AuxNs4886 Dual AuxNs5233

public theorem aux_lem_10090 : auxDef_8339 := by
  intro hF L K F _ _ _ _ _ _ a ψ aux_sym_446 g m O hcov h_step_46242
  classical
  obtain ⟨c, 𝒮, hc0, hcover, hreg⟩ := hcov
  obtain ⟨hfin, aux_sym_10764⟩ := hF.aux_sym_6226 L K F a ψ aux_sym_446
  obtain ⟨L₁, hL₁, aux_sym_10160, hra, hS⟩ := hfin (𝒮.biUnion id) {c}
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let a₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  have hxb : AuxNs146 L (fun j => (m.coord j : K)) := ((hF.aux_sym_6498 L K g).1 m).1
  have hab : (algebraMap L₁ aux_sym_7787).comp a₁ = a := RingHom.ext fun _ => rfl
  obtain ⟨K', _, _, _, hK'⟩ := (aux_sym_10764 L₁ a₁ (algebraMap L₁ aux_sym_7787) hab).1
  obtain ⟨ψ', h_step_42591, h_step_53126, hrange⟩ := (aux_sym_10764 L₁ a₁ (algebraMap L₁ aux_sym_7787) hab).2 K' hK'
  have h_step_22292 : c ∈ L₁ := aux_sym_10160 (Finset.mem_coe.2 (Finset.mem_singleton_self c))
  have h_step_20513 : ψ' (algebraMap L₁ K' ⟨c, h_step_22292⟩) = algebraMap aux_sym_7787 F c := by
    rw [← RingHom.comp_apply, h_step_42591.1]; rfl
  have h_step_22824 : ∀ y : K, ψ' (algebraMap K K' y) = ψ y := fun y => by rw [← RingHom.comp_apply, h_step_53126]
  have h_step_29691 : ∀ S ∈ 𝒮, ∀ z ∈ S, z ∈ ψ'.fieldRange := by
    intro S h_step_45844 z hz
    have hz' : z ∈ Subfield.closure (Set.range ψ ∪ algebraMap aux_sym_7787 F '' L₁) :=
      hS (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨S, h_step_45844, hz⟩))
    rw [hrange]
    refine Subfield.closure_mono (Set.union_subset_union_right _ ?_) hz'
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨⟨q, hq⟩, rfl⟩, rfl⟩
  obtain ⟨B, hB⟩ := (O.toLocalSubring.map ψ).exists_le_valuationSubring
  have h_step_39395 : ∀ y ∈ O, ψ y ∈ B := fun y hy => by
    have := hB.1 (show ψ y ∈ (O.toLocalSubring.map ψ).toSubring by
      rw [LocalSubring.map_toSubring]; exact ⟨y, hy, rfl⟩)
    exact this
  have h_step_16276 : ∀ q : aux_sym_7787, algebraMap aux_sym_7787 F q ∈ B := by
    intro q
    letI := a.toAlgebra
    have hq : IsIntegral L q := ((of_number_field_ring_hom_lem_7 a).isAlgebraic q).isIntegral
    let φ : L →+* B := (ψ.comp (algebraMap L K)).codRestrict B fun l => h_step_39395 _ (h_step_46242 l)
    have hφ : (algebraMap B F).comp φ = (algebraMap aux_sym_7787 F).comp (algebraMap L aux_sym_7787) := by
      ext l; exact RingHom.congr_fun aux_sym_446.1 l
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq φ (algebraMap aux_sym_7787 F) hφ hq)
    rw [← hy]; exact y.2
  let O' : ValuationSubring K' := B.comap ψ'
  have h_step_26667 : O'.comap (algebraMap K K') = O := by
    ext y
    show ψ' (algebraMap K K' y) ∈ B ↔ y ∈ O
    rw [h_step_22824]
    exact ⟨fun h => mem_of_ring_hom_lem_26 ψ O B hB h, h_step_39395 y⟩
  have h_step_47026 : ∀ l : L₁, algebraMap L₁ K' l ∈ O' := fun l => by
    show ψ' (algebraMap L₁ K' l) ∈ B
    rw [← RingHom.comp_apply, h_step_42591.1]; exact h_step_16276 _
  have halg : Algebra.IsAlgebraic K K' := by
    refine ⟨fun z => ?_⟩
    have hz : z ∈ Subfield.closure (Set.range (algebraMap L₁ K') ∪ Set.range (algebraMap K K')) :=
      hK'.2.2 ▸ Subfield.mem_top z
    rw [← mem_algebraicClosure_iff]
    refine (Subfield.closure_le (t := (algebraicClosure K K').toSubfield)).2 ?_ hz
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · show algebraMap L₁ K' l ∈ algebraicClosure K K'
      rw [mem_algebraicClosure_iff]
      have h_step_40477 : (letI := a.toAlgebra; IsAlgebraic L (l : aux_sym_7787)) := (of_number_field_ring_hom_lem_7 a).isAlgebraic _
      obtain ⟨p, hp0, hp⟩ := h_step_40477
      have h1 : p.eval₂ a₁ l = 0 := (algebraMap L₁ aux_sym_7787).injective (by
        rw [Polynomial.hom_eval₂, hab, map_zero]; exact hp)
      refine ⟨p.map (algebraMap L K), (Polynomial.map_ne_zero_iff (algebraMap L K).injective).2 hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hK'.1, ← Polynomial.hom_eval₂, h1, map_zero]
    · exact (algebraicClosure K K').algebraMap_mem k
  obtain ⟨S, h_step_45844, hSB⟩ := hcover B
  have hpre : ∀ z ∈ S, ∃ y ∈ O', ψ' y = z := fun z hz => by
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 (h_step_29691 S h_step_45844 z hz)
    exact ⟨y, hSB _ hz, rfl⟩
  obtain ⟨n, A, f, hmem, heq⟩ := hreg S h_step_45844
  choose A' hA' h_step_28492 using fun j => hpre _ (hmem j).1
  choose f' hf' h_step_11906 using fun j i => hpre _ ((hmem j).2 i)
  refine ⟨L₁, K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, a₁, O', ⟨c, h_step_22292⟩,
    n, A', f', hK', halg, h_step_26667, h_step_47026, fun h => hc0 (congrArg Subtype.val h), fun j => ⟨hA' j, fun i => hf' j i⟩, ?_⟩
  have hsum := ((hF.aux_sym_2426 L₁ K' aux_sym_7787 F (algebraMap L₁ aux_sym_7787) ψ' g (n + 1)
    (Fin.cons (algebraMap L₁ K' ⟨c, h_step_22292⟩ * algebraMap K K' (m.coeff : K)) fun j => -A' j)
    (Fin.cons (algebraMap K K' ∘ fun j => (m.coord j : K)) f') h_step_42591.1).2 (of_number_field_ring_hom_lem_7 _)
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

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs4218
