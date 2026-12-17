import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_5577 : auxDef_311 := by
  intro cl hm hR L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ h1 hd n μ hn hμ
  obtain ⟨hl, hch⟩ := hm.chains L Ω F t ht hg X b S M hM hB β hβ
  obtain ⟨aux_sym_1515, hcusp, hgen, -⟩ := hm.skel L S
  have aux_sym_10268 : β ∈ S.aux_decl_114 := (Finset.mem_filter.1 hβ).1
  have aux_sym_3753 : ∀ P : aux_sym_9762 L (S.K β.1), ⟨β.1, P⟩ ∈ S.aux_decl_114 → P = β.2 := by
    intro P hP
    have aux_sym_6589 : S.val β.1 = 1 := by
      have := aux_sym_1515 β.1
      rw [hd, h1] at this
      omega
    have := Finset.card_le_one.1 aux_sym_6589.le ⟨β.1, P⟩ (Finset.mem_filter.2 ⟨hP, rfl⟩) β (Finset.mem_filter.2 ⟨aux_sym_10268, rfl⟩)
    exact eq_of_heq (Sigma.mk.inj (this.trans (Sigma.eta β).symm)).2
  refine ⟨n • (S.X β.1).K + Finsupp.single β.2 (n + ⌊aux_sym_6360 μ / M.aux_decl_49 β⌋), ?_, fun q hq aux_sym_6589 hle => ?_⟩
  · rw [aux_lem_25787, aux_eq_lem_11932, finsupp_eq_lem_38, cl.fld_1093, h1]
    push_cast
    have := (le_div_iff₀ hl).1 (Int.floor_le (aux_sym_6360 μ / M.aux_decl_49 β))
    linarith
  · obtain ⟨hreg, -, hc⟩ := hch n hn q hq aux_sym_6589
    have red := (hR L Ω F t ht hg X b S M hM).2 n β.1
    have aux_sym_8036 : M.aux_sym_8801 X n q β.1 ≠ 0 := (red.2.2.1 q aux_sym_6589.le).2 aux_sym_6589
    have hpos : aux_sym_5384 X n b.1 q ≠ 0 := fun h0 => by
      have := (red.2.2.2.1 hn).2 q hq
      rw [aux_sym_6589, h0] at this
      simp at this
    have h2 := aux_le_lem_9167 hle
    rw [aux_lem_10854 hμ hpos] at h2
    rw [cl.aux_sym_3971]
    intro P
    by_cases hP : P = β.2
    · subst hP
      right
      have h3 : -β.2.aux_sym_61 (M.aux_sym_8801 X n q β.1 * S.gen β ^ n) ≤ ⌊aux_sym_6360 μ / M.aux_decl_49 β⌋ := by
        rw [Int.le_floor, le_div_iff₀ hl]
        push_cast
        linarith
      rw [cl.aux_sym_7194 _ _ _ _ _ aux_sym_8036 (zpow_ne_zero _ (hgen β).1), aux_sym_9762.aux_eq_lem_11419 _ cl.aux_sym_7194 (hgen β).1, (hgen β).2,
        hcusp, if_pos aux_sym_10268] at h3
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same]
      linarith
    · have := hreg P fun h => hP (aux_sym_3753 P h)
      simpa [Finsupp.single_apply, Ne.symm hP] using this

end aux_sym_5167.AuxNs6291.AuxNs417
