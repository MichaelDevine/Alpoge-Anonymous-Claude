import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisEqPart11

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_1324 : IsCoreArithmeticEqPred906 := by
  intro hC hK h_card_hyp_78 L Ω F _ _ _ _ _ _ b S V hb hV X B f hT π hπ β
  have ch := h_card_hyp_78 L Ω F b S V hb hV f hT.full
  obtain ⟨p, hp, hA⟩ := hT.pole
  have hx : ∀ c, X.x - algebraMap Ω F c ≠ 0 := fun c h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  have hc : π.2 - π.1 ≠ 0 := sub_ne_zero.2 (Finset.mem_offDiag.1 hπ).2.2.symm
  have hbc : 0 < b (π.2 - π.1) := by simpa [pos_iff_ne_zero] using hc
  have hc' : algebraMap Ω F (π.2 - π.1) ≠ 0 := (_root_.map_ne_zero _).2 hc
  set c := π.2 - π.1 with h_step_hyp_53444
  set h := coreArithmeticDef_40 X.x p π with hh
  have abelianHeightsDef_168 : h ∈ V.A Ω f := hA π hπ
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := div_ne_zero hc' (hx _)
  have hr : ∀ γ, V.MatrixLinearNs2330 f γ → V.v γ.1 h ≤ 1 ∧ V.MatrixLinearNs2330 h γ := fun γ hγ => ⟨abelianHeightsDef_168.2 _, ch.reg h abelianHeightsDef_168 γ hγ⟩
  have key : ∀ e, matrix_linear_eq_lem_10600 X.x e (e + π.2 - π.1) * h = 1 - algebraMap Ω F ((e - p π) / c) * h := fun e => by
    have : e + π.2 - π.1 - e = c := by rw [h_step_hyp_53444]; ring
    simp only [matrix_linear_eq_lem_10600, this, hh, coreArithmeticDef_40, ← h_step_hyp_53444, map_div₀, map_sub (algebraMap Ω F) e]
    field_simp [hx (p π)]
    ring
  have hκ : ∀ e, b (e - π.1) ≤ b c → b ((e - p π) / c) ≤ 1 := fun e he => by
    rw [map_div₀, div_le_one₀ hbc]
    simpa using b.map_sub_le he (hp.ArtinGaloisNs2444 π hπ).le
  have sum_eq_lem_2258 : ∀ γ, V.MatrixLinearNs2330 f γ → ∀ e, b (e - π.1) ≤ b c → (V.PolynomialRingsNs2168 γ (matrix_linear_eq_lem_10600 X.x e (e + π.2 - π.1)) ↔
      b (1 - (e - p π) / c * algebraMap L Ω (V.ev γ h)) < 1) := fun γ hγ e he => by
    have h1 := artin_galois_prop_lem_1614 hC hV (artin_galois_prop_lem_2846 hC hb hV (hr γ hγ)) (artin_galois_le_lem_2196 hC hb hV (hκ e he)).1
      (artin_galois_le_lem_2196 hC hb hV (hκ e he)).2
    rw [← artin_galois_iff_lem_546 (β := γ) hC hb hV]
    have e1 : algebraMap Ω F (1 - (e - p π) / c * algebraMap L Ω (V.ev γ h)) = matrix_linear_eq_lem_10600 X.x e (e + π.2 - π.1) * h +
        (h - IsAbelianHeightsLePred24 Ω (V.ev γ h)) * algebraMap Ω F ((e - p π) / c) := by
      rw [key, map_sub, map_mul, map_one]; ring
    rw [e1]
    refine ⟨fun h2 => artin_galois_prop_lem_2024 hC hV (artin_galois_prop_lem_1614 hC hV h2 (hr γ hγ).1 (hr γ hγ).2) h1, fun h2 => ?_⟩
    have h3 : V.PolynomialRingsNs2168 γ (matrix_linear_eq_lem_10600 X.x e (e + π.2 - π.1) * h) := by simpa using artin_galois_prop_lem_588 hC hV h2 h1
    have h4 : ¬V.PolynomialRingsNs2168 γ h := fun h4 => artin_galois_eq_lem_3334 (β := γ) hC hb hV (by
      have := artin_galois_prop_lem_2024 hC hV h3 (artin_galois_prop_lem_1614 hC hV h4 (artin_galois_le_lem_2196 hC hb hV (hκ e he)).1 (artin_galois_le_lem_2196 hC hb hV (hκ e he)).2)
      rw [key] at this
      simpa [mul_comm] using this)
    have h5 := matrix_linear_ne_zero_lem_680 hC hV (hr γ hγ) h4
    simpa [infPlaceFinPlaceDiscrDef] using artin_galois_prop_lem_1614 hC hV h3 h5.2.2.1 h5.2.2.2
  have out : ∀ γ, V.MatrixLinearNs2330 f γ → (V.PolynomialRingsNs2168 γ (matrix_linear_eq_lem_10600 X.x π.1 π.2)⁻¹ ↔ V.ev γ h = 0) := fun γ hγ => by
    have linear_recurrence_eq_lem_476 := key π.1
    rw [add_sub_cancel_left] at linear_recurrence_eq_lem_476
    have hd : matrix_linear_eq_lem_10600 X.x π.1 π.2 ≠ 0 := div_ne_zero (hx _) hc'
    have hk := hκ π.1 (by simp)
    have r1 : V.v γ.1 (matrix_linear_eq_lem_10600 X.x π.1 π.2 * h) ≤ 1 ∧ V.MatrixLinearNs2330 (matrix_linear_eq_lem_10600 X.x π.1 π.2 * h) γ := by
      have := matrix_linear_prop_lem_726 hC hV (artin_galois_le_lem_2196 (β := γ) (c := 1) hC hb hV (by simp))
        (matrix_linear_prop_lem_2382 hC hV (artin_galois_le_lem_2196 (c := -((π.1 - p π) / c)) hC hb hV (by rwa [Valuation.map_neg])) (hr γ hγ))
      rw [linear_recurrence_eq_lem_476]
      simpa only [map_one, map_neg, neg_mul, ← sub_eq_add_neg] using this
    refine ⟨fun h2 => ((polynomial_rings_iff_lem_258 hC).1 ?_).2.2, fun h2 => ?_⟩
    · simpa [hd] using artin_galois_prop_lem_1614 hC hV h2 r1.1 r1.2
    · have h3 : V.PolynomialRingsNs2168 γ h := (polynomial_rings_iff_lem_258 hC).2 ⟨(hr γ hγ).1, (hr γ hγ).2, h2⟩
      have h4 : ¬V.PolynomialRingsNs2168 γ (matrix_linear_eq_lem_10600 X.x π.1 π.2 * h) := fun h4 => artin_galois_eq_lem_3334 (β := γ) hC hb hV (by
        have := artin_galois_prop_lem_2024 hC hV h4 (artin_galois_prop_lem_1614 hC hV h3 (artin_galois_le_lem_2196 hC hb hV hk).1 (artin_galois_le_lem_2196 hC hb hV hk).2)
        rw [linear_recurrence_eq_lem_476] at this
        simpa [mul_comm] using this)
      have h5 := matrix_linear_ne_zero_lem_680 hC hV r1 h4
      have := artin_galois_prop_lem_1614 hC hV h3 h5.2.2.1 h5.2.2.2
      rwa [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ infPlaceFinPlaceDiscrDef, mul_one] at this
  refine ⟨fun β' hg => ⟨?_, fun e he => ?_⟩, fun y e hy hyx h_step_hyp_28484 heB he => ?_⟩
  · rw [out β hg.1, out β' hg.2.1, hg.2.2 h abelianHeightsDef_168]; exact id
  · rw [sum_eq_lem_2258 β hg.1 e he, sum_eq_lem_2258 β' hg.2.1 e he, hg.2.2 h abelianHeightsDef_168]; exact id
  · rw [sum_eq_lem_2258 β hy.1 e he]
    have hyh : y.suppSumProdDef 0 h := abelianHeightsDef_168.1 y hy.2.1
    have e2 : h * (X.x - algebraMap Ω F (p π)) = algebraMap Ω F c := div_mul_cancel₀ _ (hx _)
    have matrix_linear_eq_lem_9940 : y.val h * (e - p π) = c := by
      have := congrArg y.val e2
      rwa [y.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 hyh
        (y.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 hyx (y.artin_galois_eq_lem_1500 hC.val_fld_270 _)), y.artin_galois_mem_lem_14 hC hyx (y.artin_galois_eq_lem_1500 hC.val_fld_270 _),
        y.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816, y.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816,
        h_step_hyp_28484] at this
    have matrix_linear_eq_lem_662 : 1 - (e - p π) / c * algebraMap L Ω (V.ev β h) =
        (y.val h - algebraMap L Ω (V.ev β h)) * ((e - p π) / c) := by
      rw [sub_mul, ← mul_div_assoc, matrix_linear_eq_lem_9940, div_self hc, mul_comm]
    rw [matrix_linear_eq_lem_662, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hy.2.2 h abelianHeightsDef_168) (hκ e he)

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
