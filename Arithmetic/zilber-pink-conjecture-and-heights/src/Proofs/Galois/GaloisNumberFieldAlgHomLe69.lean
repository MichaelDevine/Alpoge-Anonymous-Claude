module
public import Proofs.Galois.GaloisNumberFieldIdeal15
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Measure.MeasurableMeasureIntegrableLe84
public import Proofs.Measure.MeasureZmodPrimeLe82

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5829 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → AuxNs38 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AuxNs3805 sc aux_sym_5829 (q α) (S α).aux_sym_3831}
  {p : aux_sym_360 L} {s : σ → ℝ} {cS : ℕ}

theorem card_le_of_log_nnreal_lem (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS)
    (h_step_26655 : ∀ α, (S α).AuxNs1162 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_step_55897 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (U : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (ST.aux_sym_2186 α)) (hU : AuxNs2909 fun ω α => U α ω)
    (Y : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (ST.D α * ST.h ^ 2)) (hY : AuxNs2909 fun ω α => Y α ω)
    (Z : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (q α)) (aux_sym_5944 : AuxNs2909 Z) :
    aux_sym_2804 ((w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) U ⊞₂ w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) Y) ⊞₂
            aux_sym_4646 w.W (fun α ω => Z ω α) (fun α => (s α).toNNReal)) ≤
      10 * s₀ * √(Fintype.card σ * z) := by
  obtain ⟨h1, h2⟩ := card_le_of_log_nnreal_lem_2 ST h_step_26655 hf hP hσ hs hs₀ h_step_55897 hq hz U hU Y hY
  set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with h_step_48038
  have hs' : ∀ α, (s' α : ℝ) ≤ s₀ := fun α => by
    exact_mod_cast Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hZ' : AuxNs2909 fun ω α => (fun α ω => Z ω α) α ω := aux_sym_5944
  obtain ⟨h_step_4069, hI⟩ := aux_iff_lem_1763.mp hZ'
  have hL : ∀ α, Loc (fun ω => Z ω α) := fun α => (h_step_4069 α).1
  have hK : ∃ a : L, a ≠ 0 ∧ a ≠ 1 := ⟨2, two_ne_zero, by
    intro h
    have h2 : ((2 : ℕ) : L) = ((1 : ℕ) : L) := by exact_mod_cast h
    exact absurd (Nat.cast_injective h2) (by norm_num)⟩
  have aux_sym_3668 : aux_sym_2804 (aux_sym_4646 w.W (fun α ω => Z ω α) s') ^ 2 ≤ (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
    rw [← aux_sym_2604, eq_of_nnreal_lem_197 w.W hK hI hL s' s']
    calc ∑ α, (s' α : ℝ) * s' α * H (fun ω => Z ω α) ≤ ∑ _α : σ, (s₀ : ℝ) * s₀ * z := by
          refine Finset.sum_le_sum fun α _ => ?_
          have hH : H (fun ω => Z ω α) = (Fintype.card w.D : ℝ) * Real.log (q α) := by
            rw [(h_step_4069 α).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
          have h_step_8519 : 0 ≤ H (fun ω => Z ω α) := by
            rw [hH]; exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
          have hss : (s' α : ℝ) * s' α ≤ s₀ * s₀ :=
            mul_le_mul (hs' α) (hs' α) (s' α).2 s₀.2
          exact mul_le_mul hss (hH ▸ hq α) h_step_8519 (mul_nonneg s₀.2 s₀.2)
      _ = (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hm : aux_sym_2804 (aux_sym_4646 w.W (fun α ω => Z ω α) s') ≤ s₀ * √(Fintype.card σ * z) := by
    calc aux_sym_2804 (aux_sym_4646 w.W (fun α ω => Z ω α) s')
        = √(aux_sym_2804 (aux_sym_4646 w.W (fun α ω => Z ω α) s') ^ 2) := (Real.sqrt_sq (aux_sym_6881 _)).symm
      _ ≤ √((s₀ : ℝ) ^ 2 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt aux_sym_3668
      _ = s₀ * √(Fintype.card σ * z) := by
          rw [Real.sqrt_mul (sq_nonneg _)]
          congr 1
          exact Real.sqrt_sq s₀.2
  have h_step_49918 : √(2 * Fintype.card σ * z) ≤ 2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have hR : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg s₀.2 (Real.sqrt_nonneg _)
  have h_step_40715 : (s₀ : ℝ) * √(2 * Fintype.card σ * z) ≤ 2 * (s₀ * √(Fintype.card σ * z)) := by
    calc (s₀ : ℝ) * √(2 * Fintype.card σ * z) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
          mul_le_mul_of_nonneg_left h_step_49918 s₀.2
      _ = 2 * (s₀ * √(Fintype.card σ * z)) := by ring
  calc _ ≤ aux_sym_2804 (w.nnrealFinsetDef_6 ST.aux_sym_2264 s' U ⊞₂ w.nnrealFinsetDef_6 ST.aux_sym_1681 s' Y) + aux_sym_2804 (aux_sym_4646 w.W (fun α ω => Z ω α) s') :=
        aux_sym_4249.aux_sym_1256.AuxNs284.aux_le_lem_3726 _ _
    _ ≤ (aux_sym_2804 (w.nnrealFinsetDef_6 ST.aux_sym_2264 s' U) + aux_sym_2804 (w.nnrealFinsetDef_6 ST.aux_sym_1681 s' Y)) + aux_sym_2804 (aux_sym_4646 w.W (fun α ω => Z ω α) s') := by
        gcongr; exact aux_sym_4249.aux_sym_1256.AuxNs284.aux_le_lem_3726 _ _
    _ ≤ 10 * s₀ * √(Fintype.card σ * z) := by linarith

end aux_sym_9833.Field.AuxNs305
