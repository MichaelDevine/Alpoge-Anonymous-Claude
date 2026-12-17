module

public import Proofs.Measure.MeasureGaloisNumberField210
public import Proofs.Galois.GaloisNumberFieldDistLe21
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero42
public import Proofs.Measure.MeasureGaloisNumberFieldEq71

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs4305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_4868 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      E.S.b F.B (E.S.aux_sym_344 F.auxDef_5833) + E.S.b (aux_sym_9505 E.w.W F.X.V) (E.S.aux_sym_344 F.auxDef_5833) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (F.B ⊞₂ aux_sym_9505 E.w.W F.X.V) (E.S.aux_sym_344 F.auxDef_5833) := by
  intro k
  obtain ⟨aux_sym_1211, cs, hs⟩ := aux_sym_10207.AuxNs3964.dist_eq_zero_lem_9 (L := L) 6 k
  obtain ⟨aux_sym_3011, co, ho⟩ := AuxNs6825.aux_le_lem_4518 (L := L) (aux_sym_1211 + 1)
  obtain ⟨cn, hn⟩ := AuxNs6825.dist_eq_zero_lem_8 (L := L)
  refine ⟨aux_sym_3011, max (max cs co) (max cn (aux_sym_1211 + 4)), fun E hE F hR => ?_⟩
  have h_step_47734 : E.AuxNs149 cs := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_50586 : E.AuxNs149 co := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_step_2949 : E.AuxNs149 cn := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc : aux_sym_1211 + 4 ≤ max (max cs co) (max cn (aux_sym_1211 + 4)) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨aux_sym_6184, h_step_6099, h_step_6005, hVn, hd, hip⟩ := hn E h_step_2949 F
  have aux_sym_6598 := ho E h_step_50586 F hR
  have aux_sym_5944 := E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  have aux_sym_1266 : 1 ≤ E.Z := by linarith
  have hcR : aux_sym_1211 + 4 ≤ E.aux_sym_2847 := hc.trans hE.1
  have hZT : E.Z ^ (aux_sym_1211 + 4) ≤ E.sc.T := (pow_le_pow_right₀ aux_sym_1266 hc).trans hE.2.1
  have aux_sym_9572 : 1 ≤ E.sc.T := (one_le_pow₀ aux_sym_1266).trans hZT
  have aux_sym_4786 : 0 < E.sc.T := by linarith
  have h_step_49283 : E.sc.T ^ E.aux_sym_2847 ≤ E.g.β := E.aux_sym_7415.1.2.2.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
  have h_step_45916 : 0 < E.g.β := lt_of_lt_of_le (pow_pos aux_sym_4786 _) h_step_49283
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (aux_sym_1211 + 1))⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (pow_nonneg aux_sym_4786.le 2)
      _ ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos aux_sym_4786 3) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
            (pow_nonneg aux_sym_4786.le 2)
      _ = E.sc.T⁻¹ := by field_simp; try ring
      _ ≤ (E.Z ^ (aux_sym_1211 + 4))⁻¹ := inv_anti₀ (pow_pos h_step_1054 _) hZT
      _ ≤ (E.Z ^ (aux_sym_1211 + 1))⁻¹ := inv_anti₀ (pow_pos h_step_1054 _) (pow_le_pow_right₀ aux_sym_1266 (by omega))
  have hε : aux_sym_6129 (E.S.aux_sym_27 F.B) (E.S.aux_sym_27 (aux_sym_9505 E.w.W F.X.V)) - aux_sym_6129 F.B (aux_sym_9505 E.w.W F.X.V) ≤ (E.Z ^ aux_sym_1211)⁻¹ := by
    have h2 : 2 * (E.Z ^ (aux_sym_1211 + 1))⁻¹ ≤ (E.Z ^ aux_sym_1211)⁻¹ := by
      rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
      have : 2 * E.Z⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one h_step_1054]; linarith
      calc (E.Z ^ aux_sym_1211)⁻¹ * (2 * E.Z⁻¹) ≤ (E.Z ^ aux_sym_1211)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.2 (pow_nonneg h_step_1054.le _))
        _ = (E.Z ^ aux_sym_1211)⁻¹ := mul_one _
    linarith
  have hvol : E.S.aux_sym_10069 (E.S.aux_sym_344 F.auxDef_5833) = 0 := (E.S.aux_sym_195.dist_nnreal_eq_zero_lem F.auxDef_5833 F.auxDef_5833).2.1
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg h_step_45916.le h_step_1054.le)
  have hdist : dist (E.S.aux_sym_344 F.auxDef_5833) AuxNs423.o ≤ E.A * E.Z ^ 6 := by
    rw [hA]
    calc dist (E.S.aux_sym_344 F.auxDef_5833) AuxNs423.o ≤ E.g.β * E.Z ^ 6 := hd
      _ ≤ E.g.β * E.Z * E.Z ^ 6 := by
          have : E.g.β * E.Z ^ 6 ≤ E.g.β * E.Z ^ 6 * E.Z :=
            le_mul_of_one_le_right (mul_nonneg h_step_45916.le (pow_nonneg h_step_1054.le _)) aux_sym_1266
          linarith [show E.g.β * E.Z ^ 6 * E.Z = E.g.β * E.Z * E.Z ^ 6 by ring]
  have h_step_29065 : aux_sym_2804 F.B ≤ E.Z ^ 6 := h_step_6099.trans (le_self_pow₀ aux_sym_1266 (by norm_num))
  have h_step_37827 : aux_sym_2804 (aux_sym_9505 E.w.W F.X.V) ≤ E.Z ^ 6 :=
    hVn.trans (pow_le_pow_right₀ aux_sym_1266 (by norm_num))
  exact hs E h_step_47734 F.B (aux_sym_9505 E.w.W F.X.V) (E.S.aux_sym_344 F.auxDef_5833) aux_sym_6184 h_step_6005 h_step_29065 h_step_37827 hε hvol hdist

end aux_sym_10207.AuxNs3964.AuxNs4305

end
