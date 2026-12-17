module
public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Metric.ZmodDistLog8
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.General.Nnreal32
public import Proofs.General.LogSqrtLe2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs4700

open aux_sym_10207.Base aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs259

open Classical

theorem log_sqrt_le_lem_11 : ∀ C₀ C aux_sym_10149 : ℝ, 0 < C₀ → 0 < C → ∃ C' : ℝ, 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∀ K : ℕ,
    ∃ c₀ : ℕ, ∀ (ce : ℕ) (B : ℝ), ∃ x₁ : ℝ,
    ∀ (x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ U β : ℝ) (n κ aux_sym_7106 N q q₁ : ℕ) [NeZero q] [NeZero q₁],
      x₁ ≤ x → AuxNs4777.LogStruct9 ce c₀ B x sc h → ε = (n : ℝ) ^ (-(2 * C₀ + 8)) → κ = ⌈ε⁻¹ ^ 2⌉₊ →
      x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → n ≤ sc.n → sc.n ≤ 2000 * n →
      x ≤ Θ → Θ ^ c₀ ≤ sc.T → Real.log aux_sym_7106 ≤ aux_sym_10149 * n * Real.log n →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
      1 ≤ N → Θ ^ (2 * K) ≤ N → (N : ℝ) ≤ Θ ^ (2 * K + 1) →
      AuxNs5245 w sc h η β n (Fin κ) q q₁ (fun α => auxDef_12788 η n α.2) ⌊Real.log ε / η⌋
        (C * h * Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log aux_sym_7106 + n + Real.log (κ * n)))
        (Θ ^ K) (C * sc.T ^ (-(49 / 50 : ℝ)))
        (Real.sqrt (Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log ε⁻¹ + 2)) + (C * n ^ 3 * Real.sqrt (ε * κ) + C * aux_sym_7357.aux_decl_302 sc 9))
        (3 * sc.n * Real.log sc.Y) U (Θ ^ (-(max A 0)))
        ((C * n ^ 3 * Real.sqrt (ε * κ) + C * aux_sym_7357.aux_decl_302 sc 9) / Real.sqrt (Fintype.card (Fin κ × Fin (n + 1))))
        (sc.T ^ (1 / 1000 : ℝ)) 2 0 →
    Nonempty (AuxNs5245 w sc h η β n (Fin κ × Fin N) q q₁
        (auxDef_1765 η n) ⌊Real.log ε / η⌋
        (C' * h * Fintype.card (auxDef_2033 κ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (auxDef_2033 κ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (auxDef_2033 κ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  intro C₀ C aux_sym_10149 hC₀ hC
  refine ⟨aux_sym_10207.Base.AuxNs569.auxDef_13041 C₀ C aux_sym_10149, aux_sym_10207.Base.AuxNs569.aux_lt_lem_869 hC₀ hC, ?_⟩
  intro ϑ A aux_sym_4395 K
  refine ⟨aux_sym_10207.Base.AuxNs569.auxDef_12214 C₀ K, ?_⟩
  intro ce B
  refine ⟨aux_sym_10207.Base.AuxNs569.auxDef_6103 C₀ C aux_sym_10149 ϑ B, ?_⟩
  intro x w sc h η ε Θ U β n κ aux_sym_7106 N q q₁ _ _ hx hS hε hκ hxn hnx _ _ aux_sym_8098 aux_sym_7601 aux_sym_3331 _ _ hN1 hN2 aux_sym_4271 I
  have H : aux_sym_10207.Base.AuxNs569.AuxNs2514 C₀ C aux_sym_10149 ϑ B K ce x sc h ε Θ n κ aux_sym_7106 N :=
    aux_sym_10207.Base.AuxNs569.aux_lem_21166 hC₀ hC aux_sym_4395 hx hS hε hκ hxn hnx aux_sym_8098 aux_sym_7601 aux_sym_3331 hN1 hN2 aux_sym_4271
  have h_step_7816 : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = (κ : ℝ) * (n + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hM : ((Fintype.card (auxDef_2033 κ N n) : ℕ) : ℝ) = (κ : ℝ) * N * (n + 1) := by
    simp [auxDef_2033, Fintype.card_prod, Fintype.card_fin]
  rw [h_step_7816] at I
  rw [hM]
  have hδ : 0 ≤ Θ ^ (-(max A 0)) := Real.rpow_nonneg (by linarith [H.aux_le_lem_3351]) _
  have hδ₁ : 0 ≤ (C * n ^ 3 * Real.sqrt (ε * κ) + C * aux_sym_7357.aux_decl_302 sc 9) / Real.sqrt ((κ : ℝ) * (n + 1)) :=
    div_nonneg (add_nonneg (mul_nonneg (mul_nonneg hC.le (by positivity)) (Real.sqrt_nonneg _))
      (mul_nonneg hC.le H.aux_sym_4207)) (Real.sqrt_nonneg _)
  have h_step_2433 : (Θ ^ K) ^ 2 ≤ (N : ℝ) := by rw [← pow_mul, mul_comm]; exact hN2
  obtain ⟨I₁, -⟩ := aux_sym_10207.AuxNs259.AuxNs5245.aux_sym_5050 H.aux_lem_11044 N hN1 H.aux_sym_11018 H.aux_le_lem_4029 H.aux_sym_10373 h_step_2433 H.log_sqrt_le_lem_61 hδ hδ₁ I
  obtain ⟨I₂, -⟩ := aux_sym_10207.Base.AuxNs5245.mono I₁ H.aux_sym_33 H.aux_le_lem_46 H.aux_sym_6813 H.aux_lem_491 le_rfl le_rfl
    (H.aux_le_lem_6124 A) H.aux_sym_4953 H.aux_le_lem_6555 H.aux_le_lem_7497
  exact ⟨I₂⟩

end aux_sym_10207.Base.AuxNs4700
