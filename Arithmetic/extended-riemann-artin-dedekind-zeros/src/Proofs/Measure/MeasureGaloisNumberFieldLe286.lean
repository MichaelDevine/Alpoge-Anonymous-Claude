module
public import Proofs.Measure.MeasureGaloisNumberField101
public import Proofs.Measure.MeasureGaloisNumberFieldEq19
public import Proofs.Measure.MeasureGaloisNumberFieldLe245
public import Proofs.Measure.MeasureGaloisNumberFieldLe108
public import Proofs.Measure.MeasureGaloisNumberField136

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs6758.aux_sym_6813 (E : AuxNs3964 L) (k κ' : ℕ) :
    (E.Z ^ (k + 1))⁻¹ + E.Z ^ κ' * (E.Z ^ (k + κ' + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have h1 : E.Z ^ κ' * (E.Z ^ (k + κ' + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ' + 1 = κ' + (k + 1) by omega, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_pos h_step_1054 κ').ne', one_mul]
  have h2 : (E.Z ^ (k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by rw [pow_succ, mul_inv]
  have h3 : E.Z⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) aux_sym_5944
  have he : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos h_step_1054 k)
  rw [h1, h2]
  nlinarith

theorem nnreal_finset_le_lem_7 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (a₀ a₁ : aux_sym_4209 L) (w : Fin F.M → ℝ≥0), aux_sym_4209.aux_sym_7508 E.g F.m a₀ → aux_sym_4209.aux_sym_7508 E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) → w ≤ 1 →
      aux_sym_6129 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a₀ F.q F.X ⊞₂ aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 a₁ F.q₁ (F.aux_sym_2741 k)))
        (E.S.aux_sym_27 (F.aux_sym_4159 w)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨aux_sym_10075, hT⟩ := AuxNs6758.top (L := L)
  obtain ⟨cN, hN⟩ := AuxNs6758.norm (L := L) κ
  obtain ⟨h_step_42461, hO⟩ := AuxNs6758.aux_sym_8686 hH κ (k + 1)
  obtain ⟨aux_sym_10316, hD⟩ := AuxNs6758.aux_sym_3679 hH κ (k + (κ + 3) + 1)
  refine ⟨aux_sym_10075 + cN + h_step_42461 + aux_sym_10316, fun E hE F hM a₀ a₁ w ha₀ ha₁ hs₀ hs₁ hw => ?_⟩
  have h_step_1921 : ∀ c', c' ≤ aux_sym_10075 + cN + h_step_42461 + aux_sym_10316 → E.AuxNs149 c' := fun _ h => hE.mono h
  obtain ⟨W, h_step_29740, h_step_34655, h_step_30252⟩ := hT E (h_step_1921 aux_sym_10075 (by omega)) F
  have h1 := hO E (h_step_1921 h_step_42461 (by omega)) F hM W h_step_29740 h_step_34655 a₀ a₁ w ha₀ ha₁ hs₀ hs₁ hw
  have h2 := hD E (h_step_1921 aux_sym_10316 (by omega)) F hM W h_step_29740 h_step_30252 w hw
  have h3 := hN E (h_step_1921 cN (by omega)) F hM a₀ a₁ ha₀ ha₁ hs₀ hs₁
  have h4 := (abs_le.1 (aux_sym_10020.aux_le_lem_3977
    (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a₀ F.q F.X ⊞₂ aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 a₁ F.q₁ (F.aux_sym_2741 k)))
    (E.S.aux_sym_27 (F.aux_sym_4159 w))
    (E.S.aux_sym_27 (E.finsetDef_88 (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)))).2
  have h5 := mul_le_mul h3 h2 dist_nonneg (pow_nonneg (le_trans (by norm_num) E.aux_sym_5516) _)
  have aux_sym_10106 := AuxNs6758.aux_sym_6813 E k (κ + 3)
  linarith

end aux_sym_10207.AuxNs3964

end
