module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108

public theorem aux_lem_17147 : AuxStruct341 → algHomComplexDef_22 → algHomComapDef_8 → algHomComapDef_12 → subalgebraDef_27 := by
  intro k aux_sym_3533 basis sep
  unfold subalgebraDef_27 numberFieldValuationRingHomDef_3 numberFieldValuationSubfieldDef
  intro _ K _ J _ s w T E M hT hE h_step_45233 hM F _ _ g x ζ hx hζ h_step_49347
  obtain ⟨w₀, hw₀⟩ := (k.aux_sym_9273 K (algebraMap K _)).2.1 s
  have hvc : ∀ c : K, w.comap ζ (algebraMap K F c) = s.v (algebraMap K _ c) := by
    intro c
    rw [Valuation.comap_apply, ← RingHom.comp_apply, hζ]
    exact ((aux_sym_3533 s J).2 w T hT).2.1 _
  obtain ⟨T', h_step_5854, h_step_12672, h_step_17161⟩ := sep K J s w T E M hT hE h_step_45233 hM F g x ζ hx hζ h_step_49347
  obtain ⟨aux_sym_1515, -⟩ := basis K J s w T E M hT hE h_step_45233 hM F g x ζ hx hζ h_step_49347
  have heq := (w.comap ζ).isEquiv_valuation_valuationSubring
  have h_step_38659 : numberFieldMvpolyCoeffDef_3 w₀ T' (w.comap ζ).valuationSubring := by
    intro P
    rw [Valuation.mem_valuationSubring_iff, h_step_12672 P, Finset.sup_le_iff]
    constructor
    · intro h d
      by_cases hd : d ∈ P.support
      · have hd' := h d hd
        rw [Valuation.comap_apply, hvc] at hd'
        exact (hw₀ _).1 hd'
      · rw [MvPolynomial.notMem_support_iff.1 hd]
        simp
    · intro h d _
      rw [Valuation.comap_apply, hvc]
      exact (hw₀ _).2 (h d)
  obtain ⟨O', h_step_27837, h_step_206⟩ := k.aux_sym_683 K F g w₀ (w.comap ζ).valuationSubring T' h_step_5854.1
    h_step_5854.2 h_step_38659 (fun y => (aux_sym_1515 y).imp fun _ hc => heq.eq_iff.1 hc) fun y hy => by
      obtain ⟨q, hq, hlt, aux_sym_3753⟩ := (h_step_17161 y).2 hy
      exact ⟨q, fun i => ⟨(hq i).2, (hq i).1⟩, heq.lt_one_iff_lt_one.1 hlt, heq.eq_one_iff_eq_one.1 aux_sym_3753⟩
  refine ⟨O', h_step_206.smooth, fun y hy => ?_⟩
  have hy' : y ∈ ((w.comap ζ).valuationSubring : Set F) := h_step_27837 ▸ hy
  exact hy'

end aux_sym_5167.aux_sym_6953.AuxNs108
