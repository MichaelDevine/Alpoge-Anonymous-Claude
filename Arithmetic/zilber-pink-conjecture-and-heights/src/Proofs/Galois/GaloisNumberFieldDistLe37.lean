module
public import Proofs.Galois.GaloisNumberFieldDistLe47
public import Proofs.Galois.GaloisNumberFieldDistEq16
public import Proofs.Measure.MeasureGaloisNumberFieldEq146

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs3481
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem aux_decl_418 {aux_sym_10926 aux_sym_2552 aux_sym_2443 pB Φ₁ Φ₂ : w.W.M.F} {R B B₁ δ E aux_sym_3568 aux_sym_9017 : ℝ} (ν : w.AuxNs3)
    (hA : w.IsRat aux_sym_10926 R B) (hB : w.IsRat aux_sym_2552 R B) (h_step_43301 : w.aux_sym_7532 ν aux_sym_10926 ≤ aux_sym_3568) (h_step_6070 : w.aux_sym_7532 ν aux_sym_2552 ≤ aux_sym_9017)
    (h_step_8017 : dist aux_sym_10926 aux_sym_2443 ≤ E) (h_step_33835 : dist aux_sym_2552 pB ≤ E) (h_step_24599 : Φ₁.aux_sym_181 = 0) (h_step_29269 : Φ₂.aux_sym_181 = 0)
    (hΦ₁ : w.aux_sym_49 Φ₁ R B₁ δ) (hΦ₂ : w.aux_sym_49 Φ₂ R B₁ δ) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ y : w.W.M.F, w.IsRat y (22 * R + 56) (2 * B + 2 * B₁ + 100 * w.aux_sym_9065 * R * Real.log (100 * R / δ)) ∧
      dist y ((aux_sym_2443 ⊞₂ (pB ⊞₂ Φ₁)) ⊞₂ Φ₂) ≤ 2 * E + 30 * δ ∧
      w.aux_sym_7532 ν y ≤ aux_sym_3568 + aux_sym_9017 + 2 * B₁ - aux_sym_2836 ν Φ₁ - aux_sym_2836 ν Φ₂ + 100 * w.aux_sym_9065 * R * Real.log (100 * R / δ) +
        30 * δ * w.distSumDef ν := by
  obtain ⟨v₁, hv₁, h_step_26599, h_step_39337⟩ :=
    dist_log_le_lem_46 w (S := R + R + 4) (E := δ + 8 * δ) hB h_step_24599 hΦ₁ hδ hδ1 hR hR rfl rfl
  have h_step_29580 : w.aux_sym_49 v₁ (2 * (R + R + 4)) (w.aux_decl_136 v₁) 0 :=
    ⟨v₁, ⟨hv₁.fin, hv₁.mean, hv₁.range, le_rfl⟩, by simp⟩
  obtain ⟨v₂, hv₂, h_step_19801, h_step_700⟩ :=
    dist_log_le_lem_46 w (S := R + 2 * (R + R + 4) + 4) (E := 0 + 8 * δ) hA hv₁.mean h_step_29580 hδ hδ1 hR
      (by linarith) rfl rfl
  obtain ⟨y, hy, hdy, h_step_12033⟩ :=
    dist_log_le_lem_46 w (S := 2 * (R + 2 * (R + R + 4) + 4) + R + 4) (E := δ + 8 * δ) hv₂ h_step_29269 hΦ₂ hδ hδ1
      (by linarith) hR rfl rfl
  have hc : 0 < w.aux_sym_9065 := lt_of_lt_of_le (by exact_mod_cast w.card_lem_2) w.card_le_lem_138
  set Λ := Real.log (100 * R / δ) with hΛ
  have h_step_24673 : 0 ≤ Λ := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have aux_sym_5417 : ∀ T : ℝ, 0 < T → T ≤ 100 * R → Real.log (T / δ) ≤ Λ := fun T hT hT' =>
    Real.log_le_log (div_pos hT hδ) (by gcongr)
  have h₁ : w.aux_sym_9065 * (R + R + 4) * Real.log (2 * (R + R + 4) / δ) ≤ w.aux_sym_9065 * (R + R + 4) * Λ :=
    mul_le_mul_of_nonneg_left (aux_sym_5417 _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have h₂ : w.aux_sym_9065 * (R + 2 * (R + R + 4) + 4) * Real.log (2 * (R + 2 * (R + R + 4) + 4) / δ) ≤
      w.aux_sym_9065 * (R + 2 * (R + R + 4) + 4) * Λ :=
    mul_le_mul_of_nonneg_left (aux_sym_5417 _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have h₃ : w.aux_sym_9065 * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) *
        Real.log (2 * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) / δ) ≤
      w.aux_sym_9065 * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) * Λ :=
    mul_le_mul_of_nonneg_left (aux_sym_5417 _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have hK : 0 ≤ w.aux_sym_9065 * Λ * (82 * R - 44) := mul_nonneg (mul_nonneg hc.le h_step_24673) (by linarith)
  refine ⟨y, ⟨hy.fin, hy.mean, ?_, ?_⟩, ?_, ?_⟩
  · convert hy.range using 1
    ring
  · linarith [hy.ht, hv₂.ht, hv₁.ht]
  · have e₁ := aux_sym_10020.dist_lem_19 v₂ Φ₂ (aux_sym_2443 ⊞₂ (pB ⊞₂ Φ₁)) Φ₂
    have e₂ := dist_triangle v₂ (aux_sym_10926 ⊞₂ v₁) (aux_sym_2443 ⊞₂ (pB ⊞₂ Φ₁))
    have e₃ := aux_sym_10020.dist_lem_19 aux_sym_10926 v₁ aux_sym_2443 (pB ⊞₂ Φ₁)
    have e₄ := dist_triangle v₁ (aux_sym_2552 ⊞₂ Φ₁) (pB ⊞₂ Φ₁)
    have e₅ := aux_sym_10020.dist_lem_19 aux_sym_2552 Φ₁ pB Φ₁
    have e₆ := dist_triangle y (v₂ ⊞₂ Φ₂) ((aux_sym_2443 ⊞₂ (pB ⊞₂ Φ₁)) ⊞₂ Φ₂)
    simp only [dist_self, add_zero] at e₁ e₅
    linarith
  · have hT : 0 ≤ δ * w.distSumDef ν := mul_nonneg hδ.le (aux_sym_9833.Field.AuxNs305.aux_le_lem_9430 ν)
    have hd₁ : w.aux_sym_7532 ν v₁ = w.aux_decl_136 v₁ - aux_sym_2836 ν v₁ := rfl
    have k₁ := h_step_39337 ν
    have k₂ := h_step_700 ν
    have k₃ := h_step_12033 ν
    linarith

end aux_sym_9833.Field.AuxNs305.AuxNs3481
