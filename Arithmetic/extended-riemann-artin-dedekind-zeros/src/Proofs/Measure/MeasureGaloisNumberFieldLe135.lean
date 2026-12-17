module

public import Proofs.Measure.MeasureGaloisNumberField69
public import Proofs.Measure.MeasureGaloisNumberFieldLe267
public import Proofs.Measure.MeasureGaloisNumberFieldMem8

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs161
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964.MeasureGaloisNs80

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_card_le_lem_11 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r e : ℕ) (s : aux_sym_4209 L) (q : Option μ → ℕ) [∀ i, NeZero (q i)]
      (V : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)), q none = E.P ^ e → (∀ k, q (some k) = E.P ^ e * E.Υ ^ 2) →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.AuxNs2627 m s (q i)) →
      E.AuxNs2658 m r (E.Z ^ k')⁻¹ s → (∀ i, E.AuxNs421 m r (q i)) → E.auxDef_4480 V →
      dist (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q (optionDef_86 E V))) (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q V)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨0, κ + k + 3, ?_⟩
  intro E hE μ _ _ m r e s q _ V hnone hsome hcard _ h_step_34073 _ h_step_51285 hV
  obtain ⟨hcR, hZc, _⟩ := hE
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_13827 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_1266
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_41466 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have hc1 : 1 ≤ E.aux_sym_2847 := by omega
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ aux_sym_1266 (by omega)) hZc
  have h_step_10123 : E.Z ^ (κ + 1) ≤ E.sc.T := le_trans (pow_le_pow_right₀ aux_sym_1266 (by omega)) hZc
  have h_step_55692 : 2 * (Fintype.card (Option μ) : ℝ) ≤ E.sc.T := by
    have h2 : 2 * E.Z ^ κ ≤ E.Z ^ (κ + 1) := by
      rw [pow_succ]
      have := pow_pos h_step_13827 κ
      nlinarith [E.aux_sym_5516]
    linarith
  set δ := E.sc.e * E.sc.T ^ 2 with hδ
  have aux_sym_6035 : 0 ≤ δ := mul_nonneg E.sc.aux_sym_1729.le (by positivity)
  have aux_sym_5024 : ∀ S : Finset μ, dist (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q (AuxNs3638.finsetOptionDef_5 E S V)))
      (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q V)) ≤ S.card * δ := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · have h0 : AuxNs3638.finsetOptionDef_5 E ∅ V = V := by
        funext i
        cases i with
        | none => rfl
        | some j => simp [AuxNs3638.finsetOptionDef_5]
      rw [h0, dist_self]
      simp
    · intro j S hj ih
      have h1 := AuxNs3638.dist_le_of_finset_card_lem E V hc1 hnone hsome h_step_55692 h_step_34073 h_step_51285 hV S j hj
        (AuxNs3638.le_of_option_lem_5 E e V hnone hsome hV hc1 hZT j)
      rw [Finset.card_insert_eq_ite, if_neg hj]
      push_cast
      linarith [dist_triangle (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q (AuxNs3638.finsetOptionDef_5 E (insert j S) V)))
        (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q (AuxNs3638.finsetOptionDef_5 E S V))) (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q V))]
  have hss : AuxNs3638.finsetOptionDef_5 E Finset.univ V = optionDef_86 E V := by
    funext i
    cases i with
    | none => rfl
    | some j => simp [AuxNs3638.finsetOptionDef_5, optionDef_86]
  have hfin := aux_sym_5024 Finset.univ
  rw [hss] at hfin
  refine hfin.trans ?_
  have h_step_12072 : (Finset.univ : Finset μ).card ≤ Fintype.card (Option μ) := by
    rw [Finset.card_univ, Fintype.card_option]
    omega
  have h_step_42509 : ((Finset.univ : Finset μ).card : ℝ) ≤ E.Z ^ κ := le_trans (by exact_mod_cast h_step_12072) hcard
  have he : E.sc.e ≤ (E.sc.T ^ (κ + k + 3))⁻¹ :=
    E.aux_sym_7415.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hcR))
  have h_step_36643 : E.Z ^ (κ + k) * E.sc.T ^ 2 ≤ E.sc.T ^ (κ + k + 3) := by
    calc E.Z ^ (κ + k) * E.sc.T ^ 2 ≤ E.sc.T ^ (κ + k) * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_step_13827.le hZT _) (by positivity)
      _ = E.sc.T ^ (κ + k + 2) := by ring
      _ ≤ E.sc.T ^ (κ + k + 3) := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_1794 : (0 : ℝ) < E.Z ^ (κ + k) := pow_pos h_step_13827 _
  have hx : (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k) ≤ 1 := by
    calc (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k)
        = (E.sc.T ^ (κ + k + 3))⁻¹ * (E.Z ^ (κ + k) * E.sc.T ^ 2) := by ring
      _ ≤ (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ (κ + k + 3) := mul_le_mul_of_nonneg_left h_step_36643 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hδ1 : δ ≤ (E.Z ^ (κ + k))⁻¹ := by
    calc δ ≤ (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he (by positivity)
      _ = (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k) * (E.Z ^ (κ + k))⁻¹ := by
          rw [mul_assoc _ (E.Z ^ (κ + k)), mul_inv_cancel₀ h_step_1794.ne', mul_one]
      _ ≤ 1 * (E.Z ^ (κ + k))⁻¹ := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (E.Z ^ (κ + k))⁻¹ := one_mul _
  calc ((Finset.univ : Finset μ).card : ℝ) * δ ≤ E.Z ^ κ * (E.Z ^ (κ + k))⁻¹ :=
        mul_le_mul h_step_42509 hδ1 aux_sym_6035 (by positivity)
    _ = (E.Z ^ k)⁻¹ := by
        rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h_step_13827.ne'), one_mul]

end aux_sym_10207.AuxNs3964.MeasureGaloisNs161

end
