module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Metric.ZmodDistLog10
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs819

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259

open Classical

theorem exp_log_le_lem_26 (hH : expNnrealDef_4) : ∃ (h_step_15061 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (n m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (N' eq eq₂ : ℕ) (q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ₀ × Fin (r + 1) → aux_sym_2427)
      (D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → sc.n = n → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    Θ ^ 25 ≤ N' → (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → N' * D ≤ h * sc.T / 2 → (m : ℝ) ≤ n → 0 < η → η ≤ 1 / 10000 →
    (∀ α, (a α).AuxNs149 m 0 (logDef_54 η)) → (∀ α, (b α).AuxNs149 r k₀ ⌈Real.log 2 / η⌉) → k₀ ≤ 0 →
    c * Real.log (h * sc.T) ≤ n → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq₂ → η ≤ (eq * Real.log 2) ^ (-3 : ℝ) →
    Real.exp (-(k₀ * η)) ≤ Θ → ((2 : ℝ) ^ eq₂) * sc.T ^ 10 ≤ 2 ^ eq → (q₃ : ℝ) * sc.T ^ 10 ≤ 2 ^ eq₂ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q₃ → eq * Real.log 2 ≤ Θ → 1 ≤ R → R ≤ Θ → Nonempty σ₀ → (r : ℝ) ≤ sc.n → aux_sym_10453 = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ D → D ≤ h * sc.T →
    0 ≤ e → e ≤ 1 / 2 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_step_45206 → h_step_45206 ≤ sc.T ^ (1 / 100 : ℝ) →
    ZmodSqrtNnrealStruct w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ aux_sym_10453 h_step_45206
      em →
    Nonempty (SqrtNnrealCardStruct w sc h η ((σ₀ × Fin (r + 1)) × Fin N') (2 ^ eq₂) q₃ (fun α => nnrealDef_143 (a α.1) (1 / 2))
      (fun α => b α.1) 0 (1 / 2)
      (N' * (D - h * (∑ α, aux_sym_2427.wt (nnrealDef_27 (a α) (1 / 2)) η m 0 (logDef_54 η)) * (eq * Real.log 2)) +
        C * h * Fintype.card (σ₀ × Fin (r + 1)) * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N') (Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card ((σ₀ × Fin N') × Fin (r + 1))))
      (C * e + aux_sym_7357.aux_decl_302 sc 9) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T) (C * δ + aux_sym_7357.aux_decl_302 sc 9)
      (δ₁ + aux_sym_7357.aux_decl_302 sc 9) aux_sym_10453 (C * N' * (h_step_45206 + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨h_step_15061, C, hC, hc⟩ := log_sqrt_le_lem_49 hH
  refine ⟨h_step_15061, C, hC, fun ce hce => ?_⟩
  obtain ⟨c, hc'⟩ := hc ce hce
  refine ⟨c, ?_⟩
  intro Θ B x w sc h η n m r σ₀ _ _ N' eq eq₂ q₃ _ k₀ a b D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em
    aux_sym_3145 h_step_32407 h_step_12017 h_step_42536 h_step_2582 h_step_40458 h_step_25494 h_step_46815 h_step_46093 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262 h_step_17156 h_step_16774 h_step_36220 h_step_9170 h_step_41701
    h21 h_step_11716 h23 h_step_43846 h_step_24191 h_step_27729 h_step_19903 h_step_45654 h_step_47760 h_step_38790 h31 h32 h_step_32283 aux_sym_4030 h_step_18467 h_step_48463 h_step_7205 h_step_53984 s
  have hcard : (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) =
      Fintype.card ((σ₀ × Fin (r + 1)) × Fin N') := by
    simp only [Fintype.card_prod]
    push_cast
    ring
  rw [hcard]
  exact hc' Θ B x w sc h η n m r (σ₀ × Fin (r + 1)) N' eq eq₂ q₃ k₀ a b D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em
    ⟨aux_sym_3145, h_step_32407, h_step_12017, h_step_42536, h_step_2582, h_step_40458, h_step_25494, h_step_46815, h_step_46093, h_step_42554, h_step_11541, h12, h13, h_step_24143, h_step_8262, h_step_17156, h_step_16774, h_step_36220, h_step_9170, h_step_41701, h21, h_step_11716,
      ⟨(h23.some, 0)⟩, h_step_43846, h_step_24191, h_step_27729, h_step_19903, h_step_45654, h_step_47760, h_step_38790, h31, h32, h_step_32283, aux_sym_4030, h_step_18467, h_step_48463, h_step_7205, h_step_53984⟩ s

end aux_sym_10207.AuxNs259.AuxNs819
