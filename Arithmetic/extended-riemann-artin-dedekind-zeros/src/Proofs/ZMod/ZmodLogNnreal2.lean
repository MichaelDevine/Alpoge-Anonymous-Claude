module

public import Proofs.ZMod.ZmodLogNnreal3
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
public import Proofs.Measure.MeasureZmodPrimeLe66

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 ZmodNnrealNs6

variable {w : AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → AuxNs38 g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AuxNs3805 sc (q α) (S α).aux_sym_3831} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem of_zmod_lem_106 {X : ∀ α, aux_sym_1797 → ZMod (q α)} (hU : AuxNs2909 fun ω α => X α ω) : AuxNs2970 X := by
  refine ⟨fun α => (of_zmod_lem_169 hU α).1, fun c => ?_⟩
  have h1 : aux_sym_297 (fun ω => ∀ α, X α ω = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hU.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, aux_sym_297 (fun ω => X α ω = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(of_zmod_lem_169 hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

theorem card_le_of_log_nnreal_lem (ST : AuxNs4477 w sc g S hi q J P s cS)
    (h_step_26655 : ∀ α, (S α).AuxNs1162 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_step_55897 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (U : ∀ α, aux_sym_1797 → ZMod (ST.aux_sym_2186 α)) (hU : AuxNs2909 fun ω α => U α ω)
    (Y : ∀ α, aux_sym_1797 → ZMod (ST.D α * ST.h ^ 2)) (hY : AuxNs2909 fun ω α => Y α ω)
    (Z : aux_sym_1797 → ∀ α, ZMod (q α)) (aux_sym_5944 : AuxNs2909 Z) :
    aux_sym_2804 ((w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) U ⊞₂ w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) Y) ⊞₂
            aux_sym_4646 w.A.toAuxStruct53 (fun α ω => Z ω α) (fun α => (s α).toNNReal)) ≤
      10 * s₀ * √(Fintype.card σ * z) := by
  obtain ⟨h1, h2⟩ := card_le_of_log_nnreal_lem_2 ST h_step_26655 hf hP hσ hs hs₀ h_step_55897 hq hz U hU Y hY
  set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with h_step_48038
  have hs' : ∀ α, (s' α : ℝ) ≤ s₀ := fun α => by
    exact_mod_cast Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hZ' : AuxNs2909 fun ω α => (fun α ω => Z ω α) α ω := aux_sym_5944
  have hI : AuxNs2970 (fun α ω => Z ω α) := of_zmod_lem_106 hZ'
  have hL : ∀ α, Loc (fun ω => Z ω α) := fun α => (of_zmod_lem_169 hZ' α).1
  have aux_sym_3668 : aux_sym_2804 (aux_sym_4646 w.A.toAuxStruct53 (fun α ω => Z ω α) s') ^ 2 ≤ (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
    rw [← aux_sym_2604, eq_of_nnreal_lem_197 w.A.toAuxStruct53 ⟨(2 : ℚ), by norm_num, by norm_num⟩ hI hL s' s']
    calc ∑ α, (s' α : ℝ) * s' α * H (fun ω => Z ω α) ≤ ∑ _α : σ, (s₀ : ℝ) * s₀ * z := by
          refine Finset.sum_le_sum fun α _ => ?_
          have hH : H (fun ω => Z ω α) = Real.log (q α) := by
            rw [(of_zmod_lem_169 hZ' α).H, ZMod.card]
          have h_step_8519 : 0 ≤ H (fun ω => Z ω α) := by
            rw [hH]; exact Real.log_natCast_nonneg _
          have hss : (s' α : ℝ) * s' α ≤ s₀ * s₀ :=
            mul_le_mul (hs' α) (hs' α) (s' α).2 s₀.2
          exact mul_le_mul hss (hH ▸ hq α) h_step_8519 (mul_nonneg s₀.2 s₀.2)
      _ = (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hm : aux_sym_2804 (aux_sym_4646 w.A.toAuxStruct53 (fun α ω => Z ω α) s') ≤ s₀ * √(Fintype.card σ * z) := by
    calc aux_sym_2804 (aux_sym_4646 w.A.toAuxStruct53 (fun α ω => Z ω α) s')
        = √(aux_sym_2804 (aux_sym_4646 w.A.toAuxStruct53 (fun α ω => Z ω α) s') ^ 2) := (Real.sqrt_sq (aux_sym_6881 _)).symm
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
  calc _ ≤ aux_sym_2804 (w.nnrealFinsetDef_6 ST.aux_sym_2264 s' U ⊞₂ w.nnrealFinsetDef_6 ST.aux_sym_1681 s' Y) + aux_sym_2804 (aux_sym_4646 w.A.toAuxStruct53 (fun α ω => Z ω α) s') :=
        aux_sym_4249.aux_sym_1256.AuxNs284.aux_le_lem_3726 _ _
    _ ≤ (aux_sym_2804 (w.nnrealFinsetDef_6 ST.aux_sym_2264 s' U) + aux_sym_2804 (w.nnrealFinsetDef_6 ST.aux_sym_1681 s' Y)) + aux_sym_2804 (aux_sym_4646 w.A.toAuxStruct53 (fun α ω => Z ω α) s') := by
        gcongr; exact aux_sym_4249.aux_sym_1256.AuxNs284.aux_le_lem_3726 _ _
    _ ≤ 10 * s₀ * √(Fintype.card σ * z) := by linarith

end aux_sym_9833
