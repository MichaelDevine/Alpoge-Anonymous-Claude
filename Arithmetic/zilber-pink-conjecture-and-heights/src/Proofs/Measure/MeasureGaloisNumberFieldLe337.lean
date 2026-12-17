module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs18

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs1370
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_decl_459 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172)
      (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → aux_sym_1797 → aux_sym_8728 w.D ω),
      AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W →
    w.AuxStruct101 sc.ω ∧ w.aux_sym_9065 ≤ sc.T ∧ (1 : ℝ) < sc.lo ∧ Loc (fun o α => W α o) ∧ AuxNs2909 (fun o α => W α o) ∧
      Real.log (Fintype.card (κ → aux_sym_8728 w.D ω)) ≤ sc.G := by
  refine ⟨1, fun c hc cF _ w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ X pos ω _ W hG => ?_⟩
  obtain ⟨⟨_, h_step_36235⟩, h_step_8035⟩ := K.aux_sym_7415
  obtain ⟨_, h_step_49311, h_step_49661⟩ := h_step_8035
  obtain ⟨_, _, h_step_49283, h_step_38957, -⟩ := h_step_36235
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_30095 : (100 : ℝ) ≤ aux_sym_5427 := K.fld_1559
  refine ⟨h_step_49311.aux_sym_1790, ?_, ?_, ?_, ?_, ?_⟩
  · rcases le_total w.aux_sym_9065 1 with h1 | h1
    · linarith
    · exact (le_self_pow₀ h1 (by norm_num)).trans h_step_49661
  · have hβ : (100 : ℝ) ≤ g.β :=
      hT.trans ((le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.T) (by omega)).trans h_step_49283)
    have h1 : (1 : ℝ) < g.β * sc.T := by nlinarith
    exact h1.trans_le ((le_self_pow₀ h1.le (by omega)).trans h_step_38957)
  · exact Loc.comp hG.fld_1969.1 Prod.snd
  · exact AuxNs2909.snd (E := fun o γ => X γ o) (E' := fun o α => W α o) hG.fld_1969
  · have h_step_41943 : aux_sym_5427 ^ 2 ≤ sc.G := by
      have h2 : aux_sym_5427 ^ 2 ≤ aux_sym_5427 ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 := sc.aux_sym_10381
      rw [K.T_eq] at h3
      linarith
    have h_step_41509 : (0 : ℝ) ≤ sc.G := (sq_nonneg aux_sym_5427).trans h_step_41943
    have hcard : (Fintype.card (κ → aux_sym_8728 w.D ω) : ℝ) =
        ((ω : ℝ) ^ Fintype.card w.D) ^ Fintype.card κ := by
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow]
    rw [hcard, Real.log_pow, Real.log_pow]
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨α⟩⟩
    · rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
      exact h_step_41509
    · have h_step_39489 : (1 : ℝ) ≤ ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ω)
      have h_step_1716 : 0 ≤ Real.log ω :=  Real.log_nonneg h_step_39489
      obtain ⟨h_step_17208, -, h_step_42729⟩ := hG.fld_97.2 (pos α)
      have h_step_51285 := hG.side α
      have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
      have hτ1 : sc.τ ≤ 1 := by
        have he1 : sc.e / sc.T ≤ 1 :=   by
          have h4 : 1 / sc.T ≤ 1 :=     by rw [div_le_one aux_sym_4786]; linarith
          rw [div_le_one aux_sym_4786]
          have := sc.aux_sym_2272
          have h5 : 1 / sc.T ≤ sc.T     := h4.trans (by linarith)
          linarith
        calc sc.τ ≤ (sc.e / sc.T) ^     4 := sc.fld_2523
          _ ≤ 1 := pow_le_one₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) he1
      have h_step_18664 : (0 : ℝ) < aux_sym_4014 (pos α) := by exact_mod_cast Nat.pos_of_ne_zero h_step_17208
      have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      have hdl : (Fintype.card w.D :    ℝ) * Real.log ω ≤ aux_sym_5427 := by
        rcases Nat.eq_zero_or_pos (Fintype.card w.D) with hd | hd
        · rw [hd, Nat.cast_zero, zero_mul]
          linarith
        · have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hd
          have h_step_48426 : (ω : ℝ) ≤ aux_sym_4014 (pos α) := by
            nlinarith [mul_nonneg (sub_nonneg.2 hτ1) h_step_18664.le,
              mul_nonneg (sub_nonneg.2  aux_sym_1538) (by linarith : (0 : ℝ) ≤ ω)]
          calc (Fintype.card w.D : ℝ)   * Real.log ω
              ≤ Fintype.card w.D * Real.log (aux_sym_4014 (pos α)) :=
                mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h_step_48426) aux_sym_6653
            _ ≤ aux_sym_5427 := h_step_42729
      calc (Fintype.card κ : ℝ) * ((Fintype.card w.D : ℝ) * Real.log ω) ≤ aux_sym_5427 * aux_sym_5427 :=
            mul_le_mul K.card hdl (mul_nonneg aux_sym_6653 h_step_1716) (by linarith)
        _ = aux_sym_5427 ^ 2 := by ring
        _ ≤ sc.G := h_step_41943

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs1370
