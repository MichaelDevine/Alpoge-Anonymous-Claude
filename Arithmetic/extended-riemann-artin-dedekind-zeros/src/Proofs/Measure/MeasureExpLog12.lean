module
public import Proofs.Measure.MeasureLogSqrt5
public import Proofs.Measure.MeasurableMeasureExp14
public import Proofs.Measure.MeasureExpLog13
public import Proofs.Measure.MeasureZmodDist33

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs4777.AuxNs6307
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs4777

def expLogSqrtDef : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS aux_sym_5078 : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ aux_sym_5078 → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : AuxNs1686) (sc sc' : AuxStruct286) (h : ℝ) (k₀ : ℤ), AuxStruct10 aux_sym_5078 B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → aux_sym_7357.auxDef_12108 sc' →
      LogStruct9 ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → logDef_103 w sc' (h * Real.exp (-(k₀ * η))) η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ aux_sym_991 cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → AuxNs6111 η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ aux_sym_991 → (2 : ℝ) ^ aux_sym_991 ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      logCardSumDef_2 (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (auxDef_4550 e₀ aux_sym_991) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      sqrtCardDef_2 w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (auxDef_4550 e₀ aux_sym_991) E ρ o ε →
        (Real.log q ≤ sc'.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α : Fin N × Fin n × Fin M', AuxNs5949 n ((aux_sym_2427.aux_decl_583 fun k => g α.1 (k + k₀) - α.2.1).aux_sym_3831 h η)) ∧
      (∀ α : Fin N × Fin n × Fin M', ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc'.T ^ 10 ≤ Q ∧
        Real.log Q ≤ sc'.T ^ (1 / 1000 : ℝ) ∧
        Nonempty (w.AuxNs3805 sc' Q ((aux_sym_2427.aux_decl_583 fun k => g α.1 k - α.2.1).aux_sym_3831 (h * Real.exp (-(k₀ * η))) η))) ∧
      ∃ D₁ R₁ o₁ ε₁ : ℝ, D₁ ≤ D ∧ R₁ ≤ R ∧
        o₁ + ε₁ * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) + 2 * (Fintype.card (Fin N × Fin n × Fin M') : ℝ) / sc'.T ≤ x ^ (-A) * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ∧
        Nonempty (AuxStruct23 w sc' (h * Real.exp (-(k₀ * η))) η
          (fun α : Fin N × Fin n × Fin M' => aux_sym_2427.aux_decl_583 fun k => g α.1 k - α.2.1) (fun _ => q) D₁ R₁ o₁ ε₁)

def auxDef_3122 (N r n M' : ℕ) (hr : r ≤ n) :
    (Fin N × Fin r × Fin M') ⊕ (Fin N × Fin (n - r) × Fin M') ≃ Fin N × Fin n × Fin M' where
  toFun := Sum.elim (fun a => (a.1, ⟨a.2.1, by have := a.2.1.2; omega⟩, a.2.2))
    (fun b => (b.1, ⟨r + b.2.1, by have := b.2.1.2; omega⟩, b.2.2))
  invFun := fun c => if hc : (c.2.1 : ℕ) < r then Sum.inl (c.1, ⟨c.2.1, hc⟩, c.2.2)
    else Sum.inr (c.1, ⟨c.2.1 - r, by have := c.2.1.2; omega⟩, c.2.2)
  left_inv := by
    rintro (⟨t, k, u⟩ | ⟨t, j, u⟩)
    · simp [k.2]
    · have hj : ¬ (r + (j : ℕ) < r) := by omega
      simp [hj]
  right_inv := by
    rintro ⟨t, k, u⟩
    by_cases hc : (k : ℕ) < r
    · simp [hc]
    · simp only [hc, dite_false, Sum.elim_inr]
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
      simp only
      omega

theorem aux_lem_15544 : expLogSqrtDef := by
  obtain ⟨c₁, hF⟩ := aux_lem_3545
  obtain ⟨c₂, hM⟩ := aux_lem_17629
  refine ⟨max c₁ c₂, fun c₄ hc₄ A a₄ ce cS aux_sym_5078 hce h_step_36346 B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hF c₄ (le_of_max_le_left hc₄) A a₄ ce cS aux_sym_5078 hce h_step_36346 B
  obtain ⟨x₂, hx₂⟩ := hM c₄ (le_of_max_le_right hc₄) A a₄ ce cS aux_sym_5078 hce h_step_36346 B
  refine ⟨max x₁ x₂, fun x hx η hη aux_sym_600 n hn hnx w sc sc' h k₀ h_step_55044 hk₀ h_step_18159 hn' hT' hY' aux_sym_7719 h_step_50137 hSE hSup q _ aux_sym_1386
    aux_sym_5010 r N M' g e₀ aux_sym_991 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_step_38639 hg aux_sym_5417 h_step_12349 h_step_34357 h_step_4308 aux_sym_4735 h_step_22640 h_step_36804 h_step_6475 h_step_6791 hε0 aux_sym_3785 hD
    hR st => ?_⟩
  obtain ⟨hlq, h_step_30031, h_step_20624, hcell⟩ := hx₁ x (le_of_max_le_left hx) η hη aux_sym_600 n hn hnx w sc sc' h k₀ h_step_55044 hk₀ h_step_18159
    hn' hT' hY' aux_sym_7719 h_step_50137 hSE hSup q aux_sym_1386 aux_sym_5010 r N M' g e₀ aux_sym_991 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_step_38639 hg aux_sym_5417 h_step_12349
    h_step_34357 h_step_4308 aux_sym_4735 h_step_22640 h_step_36804 h_step_6475 h_step_6791 hε0 aux_sym_3785 hD hR st
  obtain ⟨D₁, R₁, o₁, ε₁, h_step_41229, hR₁, hε₁, h_step_1806, ⟨s⟩⟩ := hx₂ x (le_of_max_le_right hx) η hη aux_sym_600 n hn hnx w sc sc' h k₀
    h_step_55044 hk₀ h_step_18159 hn' hT' hY' aux_sym_7719 h_step_50137 hSE hSup q aux_sym_1386 aux_sym_5010 r N M' g e₀ aux_sym_991 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_step_38639 hg
    aux_sym_5417 h_step_12349 h_step_34357 h_step_4308 aux_sym_4735 h_step_22640 h_step_36804 h_step_6475 h_step_6791 hε0 aux_sym_3785 hD hR st
  have aux_sym_6647 : ∀ (b : Fin N × Fin (n - r) × Fin M') (j : ℕ) (k : ℤ),
      (aux_sym_2427.aux_decl_583 fun k => g (auxDef_3122 N r n M' hr (Sum.inr b)).1 k -
        ((auxDef_3122 N r n M' hr (Sum.inr b)).2.1 : ℕ)) j k = 0 := by
    intro b j k
    have := hg b.1 k
    show (if j < g b.1 k - (r + (b.2.1 : ℕ)) then (1 : ℝ≥0) else 0) = 0
    rw [if_neg (by omega)]
  refine ⟨hlq, h_step_30031, h_step_20624, D₁, R₁, o₁,
    ε₁ + (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) / Real.sqrt sc'.T, h_step_41229, hR₁, h_step_1806, ?_⟩
  exact aux_lem_1261 (auxDef_3122 N r n M' hr)
    (P := fun α : Fin N × Fin n × Fin M' => aux_sym_2427.aux_decl_583 fun k => g α.1 k - α.2.1) h_step_50137 hlq hε₁ aux_sym_6647
    (fun b => hcell _ (Nat.le_add_right r _)) s

end aux_sym_10207.AuxNs4777.AuxNs6307
