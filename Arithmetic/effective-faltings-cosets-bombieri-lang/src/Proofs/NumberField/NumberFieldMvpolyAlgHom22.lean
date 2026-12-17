import Proofs.NumberField.NumberFieldPlaceMvpoly19

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.F

namespace AuxNs5835

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem alg_hom_of_mvpoly_lem_8 (hA : AuxNs4181) (hS : mvpolyDef_58) (j : 𝓞 F)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (hG : Squarefree (map (algebraMap (𝓞 F) F) G)) :
    Squarefree (map (algebraMap (𝓞 F) F) (aux_sym_4519 j G)) := by
  rw [(hA (𝓞 F) j G).2.2.2.1 F (algebraMap (𝓞 F) F)]
  exact hS F _ _ hG

theorem eq_of_mvpoly_lem_89 (hSc : AuxNs4851) (h_step_54327 : numberFieldMvpolyDef_2) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (hG : G.IsHomogeneous q) (a b num den : 𝓞 F) (j : ℕ) (hb : b ≠ 0)
    (hden : den ≠ 0) (aux_sym_2202 : (num - j * den) * b = den * a) :
    mvpolyFinrankIdealDef_2 q (aux_sym_4519 (j : 𝓞 F) G) num den = mvpolyFinrankIdealDef_2 q G a b := by
  have h := h_step_54327 F q G j (num - j * den) den
  rw [sub_add_cancel] at h
  rw [h]
  exact hSc F q G a b (num - j * den) den hG hb hden aux_sym_2202

theorem log_le_lem_632 (d q : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    0 ≤ B + q * Real.log (2 * (d + q + 1)) + Real.log (q + 1) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h₁ : 0 ≤ Real.log (2 * ((d : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have h₂ : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  positivity

end AuxNs5835

open AuxNs5835 in
theorem aux_lem_32953 : AuxNs5835 := by
  intro h_step_26073 h_step_47409 hA hS hSc h_step_54327 h_step_38269 h_step_27543 h_step_1523 h_step_27139 F _ _ q r G B a b hq hr hG hsq hB hcoeff hb aux_sym_1515
  have h_step_41509 : G ≠ 0 := by
    rintro rfl
    exact aux_sym_1515 (by simp [auxDef_426])
  obtain ⟨num, den, j, aux_sym_2202, hden, hy, hlead, h_step_12391, h_step_12597, hnum, h_step_39143, hgcd⟩ :=
    h_step_26073 F q G B a b h_step_41509 hG hB hcoeff hb aux_sym_1515
  have hG' : (aux_sym_4519 (j : 𝓞 F) G).IsHomogeneous q := (hA (𝓞 F) (j : 𝓞 F) G).1 q hG
  have h_step_12763 := alg_hom_of_mvpoly_lem_8 hA hS (j : 𝓞 F) G hsq
  obtain ⟨h_step_54303, du, aux_sym_1254, hΔ, hdisc, h_step_5549⟩ :=
    h_step_47409 F q (aux_sym_4519 (j : 𝓞 F) G) _ (by omega) hG' h_step_12763 hlead (log_le_lem_632 _ q B hB) h_step_12391
  obtain ⟨ζ, α, s, hs, h_step_48642, h_step_42053, h_step_20283, hα⟩ := h_step_38269 F r (by omega) _ hy
  obtain ⟨u, n, y₂, hn, h_step_5126, hsplit, aux_sym_11019, h_step_9445⟩ := h_step_1523 F r hr _ hy
  obtain ⟨aux_sym_6198, tb, M₀, hM, h_step_20222, h_step_27566, h_step_3786⟩ := h_step_27139 F num den hden
  have h_step_3470 := h_step_27543 F q (aux_sym_4519 (j : 𝓞 F) G) num den hden hy
  rw [eq_of_mvpoly_lem_89 hSc h_step_54327 q G hG a b num den j hb hden aux_sym_2202] at h_step_3470
  refine ⟨⟨num, den, j, ζ, α, s, u, n, y₂, aux_sym_6198, tb, M₀, h_step_54303, du, aux_sym_1254⟩, ?_⟩
  exact
    { aux_sym_402 := aux_sym_2202
      aux_sym_3679 := h_step_48642
      split := hsplit
      aux_sym_1393 := h_step_20222
      aux_sym_8326 := hdisc
      aux_sym_3930 := hden
      aux_sym_6685 := hy
      fld_798 := ⟨hs, hn, hM, hΔ⟩
      aux_sym_794 := hlead
      aux_sym_5556 := hG'
      coeff := h_step_12391
      fld_703 := h_step_5549
      place_finrank_fld := h_step_12597
      finrank_log_fld := hnum
      fld_848 := h_step_39143
      finrank_ideal_fld := hgcd
      aux_sym_9106 := h_step_42053
      finrank_fld := h_step_20283
      finrank_fld_3 := hα
      finrank_log_fld_2 := h_step_5126
      fld_2691 := aux_sym_11019
      ideal_fld_3 := h_step_9445
      radical := h_step_3470
      log_fld_6 := h_step_27566
      finrank_fld_2 := h_step_3786 }

end aux_sym_5167.AuxNs477
