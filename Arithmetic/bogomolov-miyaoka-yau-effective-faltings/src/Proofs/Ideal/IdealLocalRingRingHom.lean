import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

theorem aux_lem_6136 {L K : Type} [Field L] [Field K] [Algebra L K] (X : AuxNs400 L K)
    (b : Fin (X.M + 1)) : IsNoetherianRing (X.aux_sym_7565 b) := by
  classical
  apply isNoetherianRing_of_fg
  have h : Set.range (fun i => X.x i / X.x b) =
      ((Finset.univ.image fun i => X.x i / X.x b : Finset K) : Set K) := by
    simp
  unfold AuxNs400.aux_sym_7565
  rw [h]
  exact Subalgebra.fg_adjoin_finset _

theorem aux_lem_9770 {L K : Type} [Field L] [Field K] [Algebra L K] (X : AuxNs400 L K)
    (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.aux_sym_7565 b)) (O : ValuationSubring K)
    (hO : (O : Set K) = X.aux_sym_5398 b q) : IsNoetherianRing O := by
  have := aux_lem_6136 X b
  have hmem : ∀ y ∈ X.aux_sym_5398 b q, y ∈ O := fun y hy => by
    rw [← hO] at hy; exact hy
  have h_step_206 : ∀ a ∈ X.aux_sym_7565 b, a ∈ O := fun a ha => hmem a (aux_mem_lem_2205 q ha)
  let f : X.aux_sym_7565 b →+* O :=
    { toFun := fun a => ⟨a, h_step_206 a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine isNoetherianRing_iff.2 ⟨fun I => ?_⟩
  have hI : I = Ideal.map f (Ideal.comap f I) := by
    refine le_antisymm (fun a ha => ?_) Ideal.map_comap_le
    have aux_sym_2090 : (a : K) ∈ X.aux_sym_5398 b q := by rw [← hO]; exact a.2
    obtain ⟨s, hs, hsa⟩ := aux_sym_2090
    let c : X.aux_sym_7565 b := ⟨(s : K) * a, hsa⟩
    have hfc : f c = f s * a := rfl
    have hc : c ∈ Ideal.comap f I := by
      rw [Ideal.mem_comap, hfc]; exact Ideal.mul_mem_left I _ ha
    have hinv : (s : K)⁻¹ ∈ O := hmem _ (aux_mem_lem_290 hs)
    have hs0 : (s : K) ≠ 0 := aux_ne_zero_lem_578 hs
    have ha' : a = (⟨(s : K)⁻¹, hinv⟩ : O) * f c := by
      apply Subtype.ext
      change (a : K) = (s : K)⁻¹ * ((s : K) * a)
      rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
    rw [ha']
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem f hc)
  rw [hI]
  exact Ideal.FG.map (IsNoetherian.noetherian (Ideal.comap f I)) f

theorem aux_lem_8665 : AuxNs137 := by
  intro L K _ _ _ X O ⟨aux_sym_8036, b, q, hO⟩
  have hmem : ∀ y ∈ X.aux_sym_5398 b q, y ∈ O := fun y hy => by
    rw [← hO] at hy; exact hy
  refine ⟨fun a => hmem _ (aux_mem_lem_2205 q ((X.aux_sym_7565 b).algebraMap_mem a)), ?_⟩
  have := aux_lem_9770 X b q O hO
  have h_step_16375 : IsLocalRing.maximalIdeal O ≠ ⊥ := by
    intro h
    apply aux_sym_8036
    rw [eq_top_iff]
    intro x _
    by_contra hx
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
    have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have h_step_13830 : (⟨x⁻¹, hinv⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      apply hx
      have : x = (w : K) := by
        have hw' : x⁻¹ * (w : K) = 1 := congrArg Subtype.val hw
        field_simp at hw'
        exact hw'.symm
      rw [this]; exact w.2
    rw [h, Ideal.mem_bot] at h_step_13830
    exact inv_ne_zero hx0 (congrArg Subtype.val h_step_13830)
  have : IsDiscreteValuationRing O :=
    { (inferInstance : IsPrincipalIdealRing O), (inferInstance : IsLocalRing O) with
      not_a_field' := h_step_16375 }
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have h_step_26873 := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have h_step_47700 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have h_step_40442 : O.valuation (ϖ : K) < 1 := by
    rw [← ValuationSubring.valuation_lt_one_iff, h_step_26873]
    exact Ideal.mem_span_singleton_self ϖ
  refine ⟨ϖ, ⟨h_step_47700, fun a => ⟨fun ha => ?_, fun ha => lt_of_le_of_lt ha h_step_40442⟩⟩,
    fun a ha0 => ?_⟩
  · have h_step_15612 : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have hm : (⟨a, h_step_15612⟩ : O) ∈ IsLocalRing.maximalIdeal O :=
      (ValuationSubring.valuation_lt_one_iff O ⟨a, h_step_15612⟩).2 ha
    rw [h_step_26873, Ideal.mem_span_singleton'] at hm
    obtain ⟨c, hc⟩ := hm
    have hc' : a = (c : K) * ϖ := (congrArg Subtype.val hc).symm
    rw [hc', map_mul]
    exact mul_le_of_le_one_left' (O.valuation_le_one c)
  · rcases O.mem_or_inv_mem a with h_step_15612 | h_step_15612
    · have h_step_10306 : (⟨a, h_step_15612⟩ : O) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h_step_10306 hϖ
      refine ⟨n, ?_⟩
      have hu' : a = ((u : O) : K) * (ϖ : K) ^ n := by
        have := congrArg Subtype.val hu
        simpa using this
      rw [hu', map_mul, map_pow, O.valuation_unit u, one_mul, zpow_natCast]
    · have h_step_10306 : (⟨a⁻¹, h_step_15612⟩ : O) ≠ 0 := fun h =>
        inv_ne_zero ha0 (congrArg Subtype.val h)
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h_step_10306 hϖ
      refine ⟨-(n : ℤ), ?_⟩
      have hu' : a⁻¹ = ((u : O) : K) * (ϖ : K) ^ n := by
        have := congrArg Subtype.val hu
        simpa using this
      have aux_sym_6589 : O.valuation a⁻¹ = O.valuation (ϖ : K) ^ n := by
        rw [hu', map_mul, map_pow, O.valuation_unit u, one_mul]
      rw [map_inv₀] at aux_sym_6589
      rw [zpow_neg, zpow_natCast, ← aux_sym_6589, inv_inv]

end aux_sym_5167.AuxNs4562
