import Proofs.IntermediateField.IntermediateFieldValuationPoly14

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}
  {S : AuxNs5357 L} {V : AuxStruct285 F S} {β : S.aux_sym_10325}

theorem aux_ne_zero_lem_477 {d e t : Ω} (hd : d ≠ 0) (ht : b t ≤ b e) :
    ∃ s : Ω, s ≠ 0 ∧ max (b (s * d)) (b (s * e)) = 1 ∧ b (s * t) ≤ 1 := by
  have aux_sym_7917 : b d ≠ 0 := (Valuation.ne_zero_iff b).2 hd
  by_cases h : b d ≤ b e
  · have hbe : b e ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 aux_sym_7917) h)
    have he : e ≠ 0 := (Valuation.ne_zero_iff b).1 hbe
    refine ⟨e⁻¹, inv_ne_zero he, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv₀, inv_mul_cancel₀ hbe]
      exact max_eq_right (by rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbe), mul_one]; exact h)
    · rw [map_mul, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbe), mul_one]; exact ht
  · rw [not_le] at h
    refine ⟨d⁻¹, inv_ne_zero hd, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv₀, inv_mul_cancel₀ aux_sym_7917]
      exact max_eq_left (by rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 aux_sym_7917), mul_one]; exact h.le)
    · rw [map_mul, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 aux_sym_7917), mul_one]; exact ht.trans h.le

theorem alg_hom_eq_of_valuation_nnreal_lem_4 {w : Valuation F ℝ≥0} {z : F} (hz : ∀ c, w (algebraMap Ω F c) = b c ∧
    w (z - algebraMap Ω F c) = max 1 (b c)) {u e : Ω} (hu : u ≠ 0) :
    w (algebraMap Ω F u * z + algebraMap Ω F e) = max (b u) (b e) := by
  have hbu : b u ≠ 0 := (Valuation.ne_zero_iff b).2 hu
  have h1 : algebraMap Ω F u * z + algebraMap Ω F e = algebraMap Ω F u * (z - algebraMap Ω F (-(e / u))) := by
    rw [map_neg, sub_neg_eq_add, mul_add, ← map_mul, mul_div_cancel₀ _ hu]
  rw [h1, map_mul, (hz u).1, (hz _).2, mul_max_of_nonneg _ _ zero_le, mul_one, Valuation.map_neg,
    map_div₀, mul_div_cancel₀ _ hbu]

theorem alg_hom_le_lem_12 (hC : AuxNs2638) (hb : AuxNs2722 L b) (hV : AuxStruct159 b V) {z : F}
    (hz : ∀ c, V.v β.1 (algebraMap Ω F c) = b c ∧ V.v β.1 (z - algebraMap Ω F c) = max 1 (b c))
    (hX : ¬V.aux_sym_8954 z β) {u e : Ω} (hu : u ≠ 0) (h_step_12282 : max (b u) (b e) = 1) :
    V.v β.1 (algebraMap Ω F u * z + algebraMap Ω F e)⁻¹ ≤ 1 ∧
      V.aux_sym_8954 (algebraMap Ω F u * z + algebraMap Ω F e)⁻¹ β := by
  set w := algebraMap Ω F u * z + algebraMap Ω F e with hw
  have hw1 : V.v β.1 w = 1 := by rw [hw, alg_hom_eq_of_valuation_nnreal_lem_4 hz hu, h_step_12282]
  have aux_sym_10234 : V.v β.1 z = 1 := by simpa using (hz 0).2
  by_cases hu1 : b u < 1
  · have he : b e = 1 := by
      rcases max_choice (b u) (b e) with h | h <;> rw [h] at h_step_12282
      · exact absurd h_step_12282 (ne_of_lt hu1)
      · exact h_step_12282
    have ht : V.AuxNs6466 β (algebraMap Ω F u * z) :=
      aux_lem_3412 hV (by rw [map_mul, hV.ext, aux_sym_10234, mul_one]; exact hu1)
    have hreg : V.v β.1 w ≤ 1 ∧ V.aux_sym_8954 w β :=
      aux_lem_9901 hC hV ⟨ht.1, aux_lem_9417 ht⟩ (alg_hom_le_lem_30 hC hb hV he.le)
    refine (aux_lem_26386 hC hV hreg fun hvw => ?_).2.2
    have h2 := aux_lem_6051 hC hV hvw ht
    rw [hw, add_sub_cancel_left, alg_hom_iff_lem_44 hC hb hV] at h2
    exact absurd he (ne_of_lt h2)
  · have hu' : b u = 1 := le_antisymm (h_step_12282 ▸ le_max_left _ _) (not_lt.1 hu1)
    have hnr : ¬V.aux_sym_8954 w β := by
      intro hr
      apply hX
      have hz' : z = algebraMap Ω F u⁻¹ * (w + algebraMap Ω F (-e)) := by
        rw [hw, map_neg, add_neg_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
      have hbe : b (-e) ≤ 1 := by rw [Valuation.map_neg]; exact h_step_12282 ▸ le_max_right _ _
      rw [hz']
      exact (aux_lem_30819 hC hV (alg_hom_le_lem_30 hC hb hV (by rw [map_inv₀, hu', inv_one]))
        (aux_lem_9901 hC hV ⟨hw1.le, hr⟩ (alg_hom_le_lem_30 hC hb hV hbe))).2
    have h := aux_lem_27851 hC hV hw1 hnr
    exact ⟨h.1, aux_lem_9417 h⟩

theorem aux_lem_14247 : auxDef_5927 := by
  intro hC hK L Ω F _ _ _ _ _ _ b S V hb hV x B p β hp π₀ hπ₀ hzx hX π hπ
  have hK' := hK L Ω F b S V hb hV
  obtain ⟨ha, ha', aux_sym_8036⟩ := Finset.mem_offDiag.1 hπ₀
  have hd : π₀.2 - π₀.1 ≠ 0 := sub_ne_zero.2 (Ne.symm aux_sym_8036)
  have hz := hK'.fld_2311 β.1
  have h_step_48588 : ¬V.aux_sym_8954 (V.z β.1) β := by
    unfold AuxStruct285.aux_sym_8954; rw [(hV.frame β.1).2]; exact hX
  have ht : b (π.2 - π.1) ≤ b (π₀.1 - p π) := by
    rw [Valuation.map_sub_swap b π₀.1]; exact hp.off π hπ π₀.1 ha
  obtain ⟨s, hs, hmax, hst⟩ := aux_ne_zero_lem_477 (b := b) hd ht
  have aux_sym_4289 : s * (π₀.2 - π₀.1) ≠ 0 := mul_ne_zero hs hd
  have hx : x = algebraMap Ω F (π₀.2 - π₀.1) * V.z β.1 + algebraMap Ω F π₀.1 := by
    rw [hzx, aux_sym_8326, mul_div_cancel₀ _ ((_root_.map_ne_zero _).2 hd), sub_add_cancel]
  have hpr : algHomDef_5 x p π = algebraMap Ω F (s * (π.2 - π.1)) *
      (algebraMap Ω F (s * (π₀.2 - π₀.1)) * V.z β.1 + algebraMap Ω F (s * (π₀.1 - p π)))⁻¹ := by
    have hs' : algebraMap Ω F s ≠ 0 := (_root_.map_ne_zero _).2 hs
    have h1 : algebraMap Ω F (s * (π₀.2 - π₀.1)) * V.z β.1 + algebraMap Ω F (s * (π₀.1 - p π)) =
        algebraMap Ω F s * (x - algebraMap Ω F (p π)) := by
      rw [hx]; simp only [map_mul, map_sub]; ring
    rw [h1, algHomDef_5, map_mul, mul_inv, div_eq_mul_inv, ← mul_assoc, mul_assoc (algebraMap Ω F s),
      mul_comm _ (algebraMap Ω F s)⁻¹, ← mul_assoc, mul_inv_cancel₀ hs', one_mul]
  rw [AuxStruct285.aux_sym_8954, hpr]
  exact (aux_lem_30819 hC hV (alg_hom_le_lem_30 hC hb hV hst) (alg_hom_le_lem_12 hC hb hV hz h_step_48588 aux_sym_4289 hmax)).2

end aux_sym_5167.AuxNs6291.AuxNs6813
