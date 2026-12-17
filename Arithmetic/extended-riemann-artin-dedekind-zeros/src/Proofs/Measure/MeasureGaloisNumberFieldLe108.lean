module
public import Proofs.Measure.MeasureGaloisNumberField101
public import Proofs.Measure.MeasureGaloisNumberFieldLe172
public import Proofs.Measure.MeasureGaloisNumberField7

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6758
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_8686 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ W : Option (Fin F.M) → aux_sym_1797 → aux_sym_8728 E.w.D E.top, E.auxDef_4480 W →
    (∀ i, aux_sym_297 (fun ω => E.aux_sym_81 (2 * F.r) (W i) ω ≠ E.matrixSumDef_18 (matrixOptionDef_8 (Fin F.M)) (2 * F.r) F.aux_sym_1535 i ω) ≤
      E.sc.τ / 16) →
    ∀ (a₀ a₁ : aux_sym_4209 L) (w : Fin F.M → ℝ≥0), aux_sym_4209.aux_sym_7508 E.g F.m a₀ → aux_sym_4209.aux_sym_7508 E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) → w ≤ 1 →
      aux_sym_6129 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a₀ F.q F.X ⊞₂ aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 a₁ F.q₁ (F.aux_sym_2741 k)))
        (E.S.aux_sym_27 (E.finsetDef_88 (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := matrix_card_le_lem_15 hH (κ + 1) k
  obtain ⟨c₂, h₂⟩ := aux_le_lem_6974 (L := L)
  obtain ⟨c₃, h₃⟩ := aux_le_lem_2954 (L := L)
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM W hW hres a₀ a₁ w ha₀ ha₁ h_step_407 hle₁ hw => ?_⟩
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (le_max_of_le_right (le_max_left _ _))
  have h_step_29921 : E.AuxNs149 c₃ := hE.mono (le_max_of_le_right (le_max_right _ _))
  obtain ⟨h_step_34073, h_step_51285, -, -⟩ := h₂ E h_step_26162 F
  obtain ⟨aux_sym_4071, h_step_24763, aux_sym_1270, hts', h_step_25190, hfm, hgm⟩ := h₃ E h_step_29921 F
  have h_step_46066 : E.AuxNs2627 F.m F.y F.q := h_step_34073 F.y (by simp) F.q (by simp)
  have h_step_6554 : E.AuxNs2627 F.m F.y F.q₁ := h_step_34073 F.y (by simp) F.q₁ (by simp)
  have h_step_9798 : E.AuxNs2627 F.m F.c E.top := h_step_34073 F.c (by simp) E.top (by simp)
  let a : Option (Fin F.M) → aux_sym_4209 L := fun i => i.elim a₀ fun _ => a₁
  let cc : Option (Fin F.M) → aux_sym_4209 L := fun i => i.elim 0 fun j => w j • F.c
  have aux_sym_8343 : ∀ i, E.AuxNs2627 F.m (a i) (F.aux_sym_4692 i) := by
    intro i
    cases i with
    | none =>
      unfold AuxNs3964.AuxNs2627
      exact ⟨h_step_46066.1, h_step_46066.2.1, h_step_46066.2.2.1, ha₀, h_step_46066.2.2.2.2⟩
    | some _ =>
      unfold AuxNs3964.AuxNs2627
      exact ⟨h_step_6554.1, h_step_6554.2.1, h_step_6554.2.2.1, ha₁, h_step_6554.2.2.2.2⟩
  have hfc : ∀ i, E.AuxNs2627 F.m (cc i) E.top := by
    intro i
    cases i with
    | none =>
      have h0 : ((0 : ℝ≥0) • F.c) = 0 := zero_smul _ _
      have hon : aux_sym_4209.aux_sym_7508 E.g F.m (0 : aux_sym_4209 L) := h0 ▸ aux_lem_4613 h_step_9798.2.2.2.1 zero_le_one
      unfold AuxNs3964.AuxNs2627
      exact ⟨h_step_9798.1, h_step_9798.2.1, h_step_9798.2.2.1, hon, h_step_9798.2.2.2.2⟩
    | some j =>
      unfold AuxNs3964.AuxNs2627
      exact ⟨h_step_9798.1, h_step_9798.2.1, h_step_9798.2.2.1, aux_lem_4613 h_step_9798.2.2.2.1 (hw j), h_step_9798.2.2.2.2⟩
  have hac : ∀ i τ j μ', a i τ j μ' ≤ E.aux_sym_205 F.auxDef_11894 τ j μ' := by
    intro i τ j μ'
    cases i with
    | none => exact h_step_407 τ j μ'
    | some _ => exact hle₁ τ j μ'
  have hcc : ∀ i τ j μ', cc i τ j μ' ≤ E.aux_sym_205 F.auxDef_11789 τ j μ' := by
    intro i τ j' μ'
    cases i with
    | none =>
      show (0 : ℝ≥0) ≤ _
      exact zero_le
    | some j =>
      show w j • F.c τ j' μ' ≤ _
      rw [smul_eq_mul]
      exact (mul_le_of_le_one_left zero_le (hw j)).trans (aux_sym_4071 τ j' μ')
  have h_step_41189 : ∀ i, E.AuxNs421 F.m (2 * F.r) (F.aux_sym_4692 i) := by
    intro i
    cases i with
    | none => exact h_step_51285 F.q (by simp)
    | some _ => exact h_step_51285 F.q₁ (by simp)
  have h_step_20684 : ∀ _ : Option (Fin F.M), E.AuxNs421 F.m (2 * F.r) E.top := fun _ => h_step_51285 E.top (by simp)
  have aux_sym_5952 : E.auxDef_4480 F.aux_sym_1535 := (aux_lem_6457 F).2.2.2
  have hcard : (Fintype.card (Option (Fin F.M)) : ℝ) ≤ E.Z ^ (κ + 1) := by
    rw [Fintype.card_option, Fintype.card_fin, pow_succ]
    have aux_sym_5944 := E.aux_sym_5516
    have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.aux_sym_4649
    have h_step_10123 : (0 : ℝ) ≤ E.Z ^ κ := le_trans (by positivity) hM
    have := mul_le_mul_of_nonneg_left aux_sym_5944 h_step_10123
    push_cast
    linarith
  have hX' := aux_iff_lem_1763.1 aux_sym_5952
  have hxo : ∀ i, AuxNs3846 (E.ℛ.aux_sym_3555 (a i) (F.aux_sym_4692 i) (F.aux_sym_1535 i)) ∧ aux_sym_34 (F.aux_sym_1535 i) (E.ℛ.aux_sym_3555 (a i) (F.aux_sym_4692 i) (F.aux_sym_1535 i)) := by
    intro i
    have hT : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m (a i) :=
      ⟨(aux_sym_8343 i).1, (aux_sym_8343 i).2.1, E.g, E.aux_sym_7415, E.fld_2971, (aux_sym_8343 i).2.2.2.1⟩
    exact ⟨E.ℛ.aux_sym_3123 (F.aux_sym_1535 i) hT (aux_sym_8343 i).2.2.2.2 (hX'.1 i), E.ℛ.fix (F.aux_sym_1535 i) hT (aux_sym_8343 i).2.2.2.2 (hX'.1 i)⟩
  have hsum : E.finsetDef_88 a F.aux_sym_4692 F.aux_sym_1535 =
      E.ℛ.aux_sym_3555 a₀ F.q F.X ⊞₂ aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 a₁ F.q₁ (F.aux_sym_2741 k) :=
    MeasureGaloisNs205.finset_eq_of_option_lem aux_sym_5952 (fun i => E.ℛ.aux_sym_3555 (a i) (F.aux_sym_4692 i) (F.aux_sym_1535 i)) (fun i => (hxo i).1)
      (fun i => (hxo i).2)
  have key := h₁ E h_step_20940 F.m (2 * F.r) F.auxDef_11894 F.auxDef_11789 a cc (matrixOptionDef_8 (Fin F.M)) F.aux_sym_4692 (fun _ => E.top) F.aux_sym_1535 W
    (Or.inr rfl) hcard F.fld_1701 F.fld_90 F.m_le_n hfm hgm h_step_24763 h_step_25190 aux_sym_1270 hts' aux_sym_8343 hfc hac hcc h_step_41189 h_step_20684
    aux_sym_5952 hW hres
  rw [hsum] at key
  exact key

end aux_sym_10207.AuxNs3964.AuxNs6758

end
