import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.IntermediateField.IntermediateFieldValuationPoly14

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aux_lem_4440 : auxDef_4231 := by
  intro hC hK h_step_24630 L Ω F _ _ _ _ _ _ b S V hb hV X B f hT π hπ β
  have ch := h_step_24630 L Ω F b S V hb hV f hT.full
  obtain ⟨p, hp, hA⟩ := hT.pole
  have hx : ∀ c, X.x - algebraMap Ω F c ≠ 0 := fun c h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  have hc : π.2 - π.1 ≠ 0 := sub_ne_zero.2 (Finset.mem_offDiag.1 hπ).2.2.symm
  have hbc : 0 < b (π.2 - π.1) := by simpa [pos_iff_ne_zero] using hc
  have hc' : algebraMap Ω F (π.2 - π.1) ≠ 0 := (_root_.map_ne_zero _).2 hc
  set c := π.2 - π.1 with h_step_47321
  set h := algHomDef_5 X.x p π with hh
  have aux_sym_1977 : h ∈ V.A Ω f := hA π hπ
  have aux_sym_8602 : h ≠ 0 := div_ne_zero hc' (hx _)
  have hr : ∀ γ, V.aux_sym_8954 f γ → V.v γ.1 h ≤ 1 ∧ V.aux_sym_8954 h γ := fun γ hγ => ⟨aux_sym_1977.2 _, ch.reg h aux_sym_1977 γ hγ⟩
  have key : ∀ e, aux_sym_8326 X.x e (e + π.2 - π.1) * h = 1 - algebraMap Ω F ((e - p π) / c) * h := fun e => by
    have : e + π.2 - π.1 - e = c := by rw [h_step_47321]; ring
    simp only [aux_sym_8326, this, hh, algHomDef_5, ← h_step_47321, map_div₀, map_sub (algebraMap Ω F) e]
    field_simp [hx (p π)]
    ring
  have hκ : ∀ e, b (e - π.1) ≤ b c → b ((e - p π) / c) ≤ 1 := fun e he => by
    rw [map_div₀, div_le_one₀ hbc]
    simpa using b.map_sub_le he (hp.aux_sym_8492 π hπ).le
  have aux_sym_9570 : ∀ γ, V.aux_sym_8954 f γ → ∀ e, b (e - π.1) ≤ b c → (V.AuxNs6466 γ (aux_sym_8326 X.x e (e + π.2 - π.1)) ↔
      b (1 - (e - p π) / c * algebraMap L Ω (V.ev γ h)) < 1) := fun γ hγ e he => by
    have h1 := aux_lem_16572 hC hV (aux_lem_30433 hC hb hV (hr γ hγ)) (alg_hom_le_lem_30 hC hb hV (hκ e he)).1
      (alg_hom_le_lem_30 hC hb hV (hκ e he)).2
    rw [← alg_hom_iff_lem_44 (β := γ) hC hb hV]
    have e1 : algebraMap Ω F (1 - (e - p π) / c * algebraMap L Ω (V.ev γ h)) = aux_sym_8326 X.x e (e + π.2 - π.1) * h +
        (h - aux_sym_2745 Ω (V.ev γ h)) * algebraMap Ω F ((e - p π) / c) := by
      rw [key, map_sub, map_mul, map_one]; ring
    rw [e1]
    refine ⟨fun h2 => aux_lem_21568 hC hV (aux_lem_16572 hC hV h2 (hr γ hγ).1 (hr γ hγ).2) h1, fun h2 => ?_⟩
    have h3 : V.AuxNs6466 γ (aux_sym_8326 X.x e (e + π.2 - π.1) * h) := by simpa using aux_lem_6051 hC hV h2 h1
    have h4 : ¬V.AuxNs6466 γ h := fun h4 => aux_lem_10898 (β := γ) hC hb hV (by
      have := aux_lem_21568 hC hV h3 (aux_lem_16572 hC hV h4 (alg_hom_le_lem_30 hC hb hV (hκ e he)).1 (alg_hom_le_lem_30 hC hb hV (hκ e he)).2)
      rw [key] at this
      simpa [mul_comm] using this)
    have h5 := aux_lem_26386 hC hV (hr γ hγ) h4
    simpa [aux_sym_8602] using aux_lem_16572 hC hV h3 h5.2.2.1 h5.2.2.2
  have out : ∀ γ, V.aux_sym_8954 f γ → (V.AuxNs6466 γ (aux_sym_8326 X.x π.1 π.2)⁻¹ ↔ V.ev γ h = 0) := fun γ hγ => by
    have aux_sym_5270 := key π.1
    rw [add_sub_cancel_left] at aux_sym_5270
    have hd : aux_sym_8326 X.x π.1 π.2 ≠ 0 := div_ne_zero (hx _) hc'
    have hk := hκ π.1 (by simp)
    have r1 : V.v γ.1 (aux_sym_8326 X.x π.1 π.2 * h) ≤ 1 ∧ V.aux_sym_8954 (aux_sym_8326 X.x π.1 π.2 * h) γ := by
      have := aux_lem_9901 hC hV (alg_hom_le_lem_30 (β := γ) (c := 1) hC hb hV (by simp))
        (aux_lem_30819 hC hV (alg_hom_le_lem_30 (c := -((π.1 - p π) / c)) hC hb hV (by rwa [Valuation.map_neg])) (hr γ hγ))
      rw [aux_sym_5270]
      simpa only [map_one, map_neg, neg_mul, ← sub_eq_add_neg] using this
    refine ⟨fun h2 => ((aux_iff_lem_1017 hC).1 ?_).2.2, fun h2 => ?_⟩
    · simpa [hd] using aux_lem_16572 hC hV h2 r1.1 r1.2
    · have h3 : V.AuxNs6466 γ h := (aux_iff_lem_1017 hC).2 ⟨(hr γ hγ).1, (hr γ hγ).2, h2⟩
      have h4 : ¬V.AuxNs6466 γ (aux_sym_8326 X.x π.1 π.2 * h) := fun h4 => aux_lem_10898 (β := γ) hC hb hV (by
        have := aux_lem_21568 hC hV h4 (aux_lem_16572 hC hV h3 (alg_hom_le_lem_30 hC hb hV hk).1 (alg_hom_le_lem_30 hC hb hV hk).2)
        rw [aux_sym_5270] at this
        simpa [mul_comm] using this)
      have h5 := aux_lem_26386 hC hV r1 h4
      have := aux_lem_16572 hC hV h3 h5.2.2.1 h5.2.2.2
      rwa [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ aux_sym_8602, mul_one] at this
  refine ⟨fun β' hg => ⟨?_, fun e he => ?_⟩, fun y e hy hyx h_step_25185 heB he => ?_⟩
  · rw [out β hg.1, out β' hg.2.1, hg.2.2 h aux_sym_1977]; exact id
  · rw [aux_sym_9570 β hg.1 e he, aux_sym_9570 β' hg.2.1 e he, hg.2.2 h aux_sym_1977]; exact id
  · rw [aux_sym_9570 β hy.1 e he]
    have hyh : y.aux_decl_218 0 h := aux_sym_1977.1 y hy.2.1
    have e2 : h * (X.x - algebraMap Ω F (p π)) = algebraMap Ω F c := div_mul_cancel₀ _ (hx _)
    have aux_sym_7858 : y.val h * (e - p π) = c := by
      have := congrArg y.val e2
      rwa [y.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 hyh
        (y.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 hyx (y.aux_sym_1816 hC.fld_124 _)), y.aux_lem_432 hC hyx (y.aux_sym_1816 hC.fld_124 _),
        y.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926, y.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926,
        h_step_25185] at this
    have aux_sym_755 : 1 - (e - p π) / c * algebraMap L Ω (V.ev β h) =
        (y.val h - algebraMap L Ω (V.ev β h)) * ((e - p π) / c) := by
      rw [sub_mul, ← mul_div_assoc, aux_sym_7858, div_self hc, mul_comm]
    rw [aux_sym_755, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hy.2.2 h aux_sym_1977) (hκ e he)

end aux_sym_5167.AuxNs6291.AuxNs6813
