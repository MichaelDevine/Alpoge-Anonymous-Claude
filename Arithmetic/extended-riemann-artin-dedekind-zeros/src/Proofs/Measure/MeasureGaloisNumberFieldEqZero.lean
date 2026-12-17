module

public import Proofs.Measure.MeasurableMeasureIntegrableEq32
public import Proofs.Measure.MeasureGaloisNumberFieldLe125

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs5495
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open MeasurableMeasureNs74

theorem finset_card_eq_zero_lem_7 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : aux_sym_1797 → aux_sym_8728 E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) → aux_sym_7570 E.w E.sc m q → AuxNs2909 X →
      aux_sym_2804 (E.A • E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_114 (fun _ => σ) r)) q X) ^ 2 ≤
        E.auxDef_5233 * (E.auxDef_252.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 5, ?_⟩
  intro E hE m r q _ σ X hm hrm h_step_38147 hmn hσ h_step_27709 hr hq hX
  have h_step_41279 : ∀ j, 0 ≤ σ j := fun j => by
    linarith [hσ (le_max_left j r), hr (max j r) (le_max_right j r)]
  have hon : aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 (E.algHomDef_114 (fun _ => σ) r)) :=
    aux_lem_32151 E (fun τ j k => le_of_alg_hom_lem_36 E r (fun _ _ k => h_step_27709 k) τ j k)
      (fun τ j k => le_of_alg_hom_lem_27 E r (fun _ _ => hσ) τ j k)
      (fun τ j k hk => eq_zero_of_alg_hom_lem_14 E _ (le_trans hrm hk) τ j)
  have aux_sym_7163 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (E.aux_sym_8338 (E.algHomDef_114 (fun _ => σ) r)) :=
    ⟨hm, hmn, E.g, E.aux_sym_7415, E.fld_2971, hon⟩
  have hcR : k + 5 ≤ E.aux_sym_2847 := hE.1
  have h1 := aux_sym_10207.AuxNs205.aux_le_lem_1925 E.ℛ (by omega) (by omega) aux_sym_7163 aux_sym_7163 hq hX
  rw [aux_sym_10020.aux_sym_2604] at h1
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_41466 : 0 < E.sc.T := by linarith
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_13827 : 0 < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ aux_sym_1266 (by omega : k + 5 ≠ 0)) hE.2.1
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
    have hp : E.sc.T ^ (k + 4) ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 (by omega)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 4))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos h_step_41466 _) hp)) (sq_nonneg _)
      _ = (E.sc.T ^ (k + 2))⁻¹ := by
          rw [show k + 4 = (k + 2) + 2 by ring, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_pos h_step_41466 2).ne', mul_one]
      _ ≤ (E.Z ^ (k + 2))⁻¹ := inv_anti₀ (pow_pos h_step_13827 _) (pow_le_pow_left₀ h_step_13827.le hZT _)
  have hy2 : aux_sym_2804 (E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_114 (fun _ => σ) r)) q X) ^ 2 ≤
      aux_sym_10827 m (E.aux_sym_8338 (E.algHomDef_114 (fun _ => σ) r)) (E.aux_sym_8338 (E.algHomDef_114 (fun _ => σ) r)) + (E.Z ^ (k + 2))⁻¹ := by
    have := (abs_le.mp h1).2
    linarith
  have h_step_8739 := finset_sum_mem_of_alg_hom_lem E (fun _ => σ) hrm (fun _ j => h_step_41279 j) (fun _ j => h_step_27709 j)
  rw [Finset.sum_const, nsmul_eq_mul] at h_step_8739
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    unfold AuxNs3964.A
    exact Real.coe_toNNReal _ (mul_nonneg E.g.fld_2271.le h_step_13827.le)
  have h_step_45489 : E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ := by
    rw [pow_add, mul_inv, mul_comm ((E.Z ^ k)⁻¹), ← mul_assoc, mul_inv_cancel₀ (pow_pos h_step_13827 2).ne', one_mul]
  rw [aux_sym_10020.aux_eq_lem_14871, mul_pow]
  calc (E.A : ℝ) ^ 2 * aux_sym_2804 (E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_114 (fun _ => σ) r)) q X) ^ 2 ≤
        (E.A : ℝ) ^ 2 * (aux_sym_10827 m (E.aux_sym_8338 (E.algHomDef_114 (fun _ => σ) r)) (E.aux_sym_8338 (E.algHomDef_114 (fun _ => σ) r)) +
          (E.Z ^ (k + 2))⁻¹) := mul_le_mul_of_nonneg_left hy2 (sq_nonneg _)
    _ = E.auxDef_5233 * (E.auxDef_252.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
        rw [mul_add, h_step_8739, ← h_step_45489, hA]
        ring

end aux_sym_10207.AuxNs3964.AuxNs5495

end
