module

public import Proofs.Measure.MeasureGaloisNumberField154
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberField185
public import Proofs.Measure.MeasureGaloisNumberFieldNeZero2
public import Proofs.Measure.MeasureGaloisNumberFieldLe154
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasureGaloisNumberField169

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs5578
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_exp_ne_zero_lem_4 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → AuxNs2220 L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.AlgHomStruct2 f n m F Λ → f a τ i ≠ 0 →
      aux_sym_7570 E.w E.sc m q → E.auxDef_6628 m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → AuxNs2909 X →
      E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ i (f a τ i))) q X)
          (E.S.aux_sym_344 (E.A • E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_224 (E.algHomDef_215 (sumDef_185 f) (E.auxDef_12773 (τ, i))) F
            (E.auxDef_12773 (τ, i)))) q X)) ≤
        E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ i (f a τ i))) q X)
          (E.S.aux_sym_344 (E.A • E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_114 (E.algHomDef_215 (sumDef_185 f)) F)) q X)) +
          E.g.β * (E.Z ^ k)⁻¹ := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := AuxNs4432.alg_hom_ne_zero_lem_13 hH (2 * k + 6)
  obtain ⟨c₂, h₂⟩ := aux_sym_10207.AuxNs3964.aux_le_lem_8427 (L := L)
  refine ⟨max (max c₁ c₂) (2 * k + 9), fun E hE ι _ _ f n m F Λ q _ X a τ i hI aux_sym_8343 h_step_12497 h_step_52402 h_step_4337 hX => ?_⟩
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_step_29921 : E.AuxNs149 (2 * k + 9) := hE.mono (le_max_right _ _)
  obtain ⟨hsplit, h_step_41594, h_step_41516, h_step_44322, h_step_9403, -⟩ := AuxNs4432.le_of_alg_hom_lem_58 E hI aux_sym_8343 h_step_12497
  have h_step_32598 : ∀ {b : aux_sym_4209 L}, E.AuxNs2627 m b q → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m b :=
    fun h => ⟨h.1, h.2.1, E.g, E.aux_sym_7415, E.fld_2971, h.2.2.2.1⟩
  have hcR : 2 * k + 9 ≤ E.aux_sym_2847 := h_step_29921.1
  have h_step_46835 : 1 ≤ E.aux_sym_2847 := by omega
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ aux_sym_1266 (by omega : 2 * k + 9 ≠ 0)).trans h_step_29921.2.1
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := aux_sym_1266.trans hZT
  have aux_sym_4786 : 0 < E.sc.T := by linarith
  have h_step_55761 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (2 * k + 6))⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
    have h1 : (E.sc.T ^ E.aux_sym_2847)⁻¹ ≤ (E.sc.T ^ (2 * k + 8))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega))
    have h2 : (E.sc.T ^ (2 * k + 8))⁻¹ * E.sc.T ^ 2 = (E.sc.T ^ (2 * k + 6))⁻¹ := by
      rw [show 2 * k + 8 = (2 * k + 6) + 2 by ring, pow_add]
      field_simp
    have h3 : (E.sc.T ^ (2 * k + 6))⁻¹ ≤ (E.Z ^ (2 * k + 6))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ h_step_1054.le hZT _)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (2 * k + 8))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans h1) (by positivity)
      _ = (E.sc.T ^ (2 * k + 6))⁻¹ := h2
      _ ≤ (E.Z ^ (2 * k + 6))⁻¹ := h3
  have hβ : E.Z ^ (2 * k + 6) ≤ E.g.β := by
    have h_step_49283 : E.sc.T ^ E.aux_sym_2847 ≤ E.g.β := E.aux_sym_7415.1.2.2.2.1
    calc E.Z ^ (2 * k + 6) ≤ E.sc.T ^ (2 * k + 6) := pow_le_pow_left₀ h_step_1054.le hZT _
      _ ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 (by omega)
      _ ≤ E.g.β := h_step_49283
  have hw := (E.ℛ.aux_sym_3123 X (h_step_32598 h_step_9403) h_step_12497 hX).aux_sym_181
  have hu := (E.ℛ.aux_sym_3123 X (h_step_32598 h_step_41594) h_step_12497 hX).aux_sym_181
  have aux_sym_6589 := (E.ℛ.aux_sym_3123 X (h_step_32598 h_step_41516) h_step_12497 hX).aux_sym_181
  have hu' := (E.ℛ.aux_sym_3123 X (h_step_32598 h_step_44322) h_step_12497 hX).aux_sym_181
  have h_step_14260 : ∀ {b : aux_sym_4209 L}, E.AuxNs2627 m b q → aux_sym_2804 (E.ℛ.aux_sym_3555 b q X) ≤ E.Z := by
    intro b hb
    have h := h₂ E h_step_26162 m q b X hb hX
    have h0 := aux_sym_10020.aux_sym_6881 (E.ℛ.aux_sym_3555 b q X)
    nlinarith
  have h_step_23599 := h₁ E h_step_20940 f n m F Λ q X a τ i hI aux_sym_8343 h_step_12497 h_step_52402 hX
  have huv := aux_sym_10207.AuxNs205.aux_le_lem_4226 E.ℛ h_step_46835 (h_step_32598 h_step_41594) (h_step_32598 h_step_41516) h_step_12497 h_step_12497 hX hX
  have hwv := aux_sym_10207.AuxNs205.aux_le_lem_4226 E.ℛ h_step_46835 (h_step_32598 h_step_9403) (h_step_32598 h_step_41516) h_step_12497 h_step_12497 hX hX
  have hdist : dist (E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_224 (E.algHomDef_215 (sumDef_185 f) (E.auxDef_12773 (τ, i))) F
      (E.auxDef_12773 (τ, i)))) q X ⊞₂ E.ℛ.aux_sym_3555 (E.aux_sym_8338 (AuxNs4432.algHomDef_159 E (E.algHomDef_215 (sumDef_185 f)) F
        (E.auxDef_12773 (τ, i)))) q X) (E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_114 (E.algHomDef_215 (sumDef_185 f)) F)) q X) ≤
        E.sc.e * E.sc.T ^ 2 := by
    have hA' := h_step_32598 h_step_44322
    rw [hsplit] at hA' ⊢
    rw [dist_comm]
    exact aux_sym_10207.AuxNs205.dist_le_lem_327 E.ℛ h_step_46835 (h_step_32598 h_step_41594) (h_step_32598 h_step_41516) hA' h_step_12497 hX
  exact AuxNs4432.le_of_dist_lem_17 E k hw hu aux_sym_6589 hu' (h_step_14260 h_step_9403) (h_step_14260 h_step_41516) h_step_23599 huv hwv hdist h_step_55761 hβ

end aux_sym_10207.AuxNs3964.AuxNs5578

end
