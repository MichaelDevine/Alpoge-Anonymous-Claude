import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisEqPart11

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}
  {S : MatrixLinearNs2202 L} {V : CoreArithmeticNs3360 F S} {β : S.CoreArithmeticNs3758}

theorem artin_galois_ne_zero_lem_330 {d e t : Ω} (hd : d ≠ 0) (ht : b t ≤ b e) :
    ∃ s : Ω, s ≠ 0 ∧ max (b (s * d)) (b (s * e)) = 1 ∧ b (s * t) ≤ 1 := by
  have supp_coeff_le_of_mvpoly_poly_lem_80 : b d ≠ 0 := (Valuation.ne_zero_iff b).2 hd
  by_cases h : b d ≤ b e
  · have hbe : b e ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 supp_coeff_le_of_mvpoly_poly_lem_80) h)
    have he : e ≠ 0 := (Valuation.ne_zero_iff b).1 hbe
    refine ⟨e⁻¹, inv_ne_zero he, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv₀, inv_mul_cancel₀ hbe]
      exact max_eq_right (by rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbe), mul_one]; exact h)
    · rw [map_mul, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbe), mul_one]; exact ht
  · rw [not_le] at h
    refine ⟨d⁻¹, inv_ne_zero hd, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv₀, inv_mul_cancel₀ supp_coeff_le_of_mvpoly_poly_lem_80]
      exact max_eq_left (by rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 supp_coeff_le_of_mvpoly_poly_lem_80), mul_one]; exact h.le)
    · rw [map_mul, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 supp_coeff_le_of_mvpoly_poly_lem_80), mul_one]; exact ht.trans h.le

theorem artin_galois_eq_lem_7454 {w : Valuation F ℝ≥0} {z : F} (hz : ∀ c, w (algebraMap Ω F c) = b c ∧
    w (z - algebraMap Ω F c) = max 1 (b c)) {u e : Ω} (hu : u ≠ 0) :
    w (algebraMap Ω F u * z + algebraMap Ω F e) = max (b u) (b e) := by
  have hbu : b u ≠ 0 := (Valuation.ne_zero_iff b).2 hu
  have h1 : algebraMap Ω F u * z + algebraMap Ω F e = algebraMap Ω F u * (z - algebraMap Ω F (-(e / u))) := by
    rw [map_neg, sub_neg_eq_add, mul_add, ← map_mul, mul_div_cancel₀ _ hu]
  rw [h1, map_mul, (hz u).1, (hz _).2, mul_max_of_nonneg _ _ zero_le, mul_one, Valuation.map_neg,
    map_div₀, mul_div_cancel₀ _ hbu]

theorem artin_galois_le_lem_904 (hC : LinearRecurrenceNs64) (hb : CoreArithmeticCountNs L b) (hV : CoreArithmeticNs1792 b V) {z : F}
    (hz : ∀ c, V.v β.1 (algebraMap Ω F c) = b c ∧ V.v β.1 (z - algebraMap Ω F c) = max 1 (b c))
    (hX : ¬V.MatrixLinearNs2330 z β) {u e : Ω} (hu : u ≠ 0) (h_step_hyp_13926 : max (b u) (b e) = 1) :
    V.v β.1 (algebraMap Ω F u * z + algebraMap Ω F e)⁻¹ ≤ 1 ∧
      V.MatrixLinearNs2330 (algebraMap Ω F u * z + algebraMap Ω F e)⁻¹ β := by
  set w := algebraMap Ω F u * z + algebraMap Ω F e with hw
  have hw1 : V.v β.1 w = 1 := by rw [hw, artin_galois_eq_lem_7454 hz hu, h_step_hyp_13926]
  have matrix_linear_eq_lem_13028 : V.v β.1 z = 1 := by simpa using (hz 0).2
  by_cases hu1 : b u < 1
  · have he : b e = 1 := by
      rcases max_choice (b u) (b e) with h | h <;> rw [h] at h_step_hyp_13926
      · exact absurd h_step_hyp_13926 (ne_of_lt hu1)
      · exact h_step_hyp_13926
    have ht : V.PolynomialRingsNs2168 β (algebraMap Ω F u * z) :=
      artin_galois_eq_lem_1008 hV (by rw [map_mul, hV.ext, matrix_linear_eq_lem_13028, mul_one]; exact hu1)
    have hreg : V.v β.1 w ≤ 1 ∧ V.MatrixLinearNs2330 w β :=
      matrix_linear_prop_lem_726 hC hV ⟨ht.1, artin_galois_iff_lem_214 ht⟩ (artin_galois_le_lem_2196 hC hb hV he.le)
    refine (matrix_linear_ne_zero_lem_680 hC hV hreg fun hvw => ?_).2.2
    have h2 := artin_galois_prop_lem_588 hC hV hvw ht
    rw [hw, add_sub_cancel_left, artin_galois_iff_lem_546 hC hb hV] at h2
    exact absurd he (ne_of_lt h2)
  · have hu' : b u = 1 := le_antisymm (h_step_hyp_13926 ▸ le_max_left _ _) (not_lt.1 hu1)
    have hnr : ¬V.MatrixLinearNs2330 w β := by
      intro hr
      apply hX
      have hz' : z = algebraMap Ω F u⁻¹ * (w + algebraMap Ω F (-e)) := by
        rw [hw, map_neg, add_neg_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
      have hbe : b (-e) ≤ 1 := by rw [Valuation.map_neg]; exact h_step_hyp_13926 ▸ le_max_right _ _
      rw [hz']
      exact (matrix_linear_prop_lem_2382 hC hV (artin_galois_le_lem_2196 hC hb hV (by rw [map_inv₀, hu', inv_one]))
        (matrix_linear_prop_lem_726 hC hV ⟨hw1.le, hr⟩ (artin_galois_le_lem_2196 hC hb hV hbe))).2
    have h := artin_galois_ne_zero_lem_738 hC hV hw1 hnr
    exact ⟨h.1, artin_galois_iff_lem_214 h⟩

theorem artin_galois_eq_lem_4396 : IsArtinGaloisEqPred958 := by
  intro hC hK L Ω F _ _ _ _ _ _ b S V hb hV x B p β hp π₀ hπ₀ hzx hX π hπ
  have hK' := hK L Ω F b S V hb hV
  obtain ⟨ha, ha', coeff_ne_zero_of_val_lem⟩ := Finset.mem_offDiag.1 hπ₀
  have hd : π₀.2 - π₀.1 ≠ 0 := sub_ne_zero.2 (Ne.symm coeff_ne_zero_of_val_lem)
  have hz := hK'.prop_fld_1822 β.1
  have h_eq_hyp_8498 : ¬V.MatrixLinearNs2330 (V.z β.1) β := by
    unfold CoreArithmeticNs3360.MatrixLinearNs2330; rw [(hV.frame β.1).2]; exact hX
  have ht : b (π.2 - π.1) ≤ b (π₀.1 - p π) := by
    rw [Valuation.map_sub_swap b π₀.1]; exact hp.off π hπ π₀.1 ha
  obtain ⟨s, hs, hmax, hst⟩ := artin_galois_ne_zero_lem_330 (b := b) hd ht
  have artin_galois_eq_lem_3870 : s * (π₀.2 - π₀.1) ≠ 0 := mul_ne_zero hs hd
  have hx : x = algebraMap Ω F (π₀.2 - π₀.1) * V.z β.1 + algebraMap Ω F π₀.1 := by
    rw [hzx, matrix_linear_eq_lem_10600, mul_div_cancel₀ _ ((_root_.map_ne_zero _).2 hd), sub_add_cancel]
  have hpr : coreArithmeticDef_40 x p π = algebraMap Ω F (s * (π.2 - π.1)) *
      (algebraMap Ω F (s * (π₀.2 - π₀.1)) * V.z β.1 + algebraMap Ω F (s * (π₀.1 - p π)))⁻¹ := by
    have hs' : algebraMap Ω F s ≠ 0 := (_root_.map_ne_zero _).2 hs
    have h1 : algebraMap Ω F (s * (π₀.2 - π₀.1)) * V.z β.1 + algebraMap Ω F (s * (π₀.1 - p π)) =
        algebraMap Ω F s * (x - algebraMap Ω F (p π)) := by
      rw [hx]; simp only [map_mul, map_sub]; ring
    rw [h1, coreArithmeticDef_40, map_mul, mul_inv, div_eq_mul_inv, ← mul_assoc, mul_assoc (algebraMap Ω F s),
      mul_comm _ (algebraMap Ω F s)⁻¹, ← mul_assoc, mul_inv_cancel₀ hs', one_mul]
  rw [CoreArithmeticNs3360.MatrixLinearNs2330, hpr]
  exact (matrix_linear_prop_lem_2382 hC hV (artin_galois_le_lem_2196 hC hb hV hst) (artin_galois_le_lem_904 hC hb hV hz h_eq_hyp_8498 artin_galois_eq_lem_3870 hmax)).2

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
