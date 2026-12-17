module
public import Proofs.Measure.MeasureLogSqrt5
public import Proofs.Measure.MeasureExpLog12
public import Proofs.Measure.MeasureZmodDist7
public import Proofs.Measure.MeasurableMeasureIntegralIff4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs4777
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

theorem eq_of_nnreal_lem_140 {w : AuxNs1686} {sc : AuxStruct286} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (J : w.AuxNs3805 sc q a) : (e ▸ J).Y = J.Y := by
  subst e
  rfl

theorem exp_lem_9 (f : ℤ → ℕ) (k' : ℕ) {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (k₀ : ℤ) :
    aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => f (k + k₀) - k') h η =
      aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => f k - k') (h * Real.exp (-(k₀ * η))) η := by
  have e1 : (aux_sym_2427.aux_decl_583 fun k => f (k + k₀) - k') = aux_sym_2427.shift (aux_sym_2427.aux_decl_583 fun k => f k - k') (-k₀) := by
    funext j k
    simp [aux_sym_2427.shift, aux_sym_2427.aux_decl_583, sub_neg_eq_add]
  have e2 : h * Real.exp (-(k₀ * η)) = h * Real.exp (((-k₀ : ℤ) : ℝ) * η) := by
    push_cast; ring_nf
  rw [e1, e2, aux_sym_2427.exp_eq_lem_45 _ hh hη]

theorem exp_log_le_lem_10 : ∃ c₄ : ℕ, ∀ (A a₄ : ℝ) (ce cS aux_sym_5078 : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ aux_sym_5078 → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : AuxNs1686) (sc sc' : AuxStruct286) (h : ℝ) (k₀ : ℤ), AuxStruct10 aux_sym_5078 B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → aux_sym_7357.auxDef_12108 sc' →
      LogStruct9 ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → logDef_103 w sc' (h * Real.exp (-(k₀ * η))) η cS →
      (∀ (q : ℕ) [NeZero q] (p : ℕ → ℝ → ℝ≥0), AuxNs5949 n p → ∀ J : w.AuxNs3805 sc q p,
        ∃ J' : w.AuxNs3805 sc' q p, J'.Y = J.Y) →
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
      ∀ J : ∀ α : Fin N × Fin n × Fin M',
          w.AuxNs3805 sc q (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => g α.1 (k + k₀) - α.2.1) h η),
        w.AuxNs5885 J R D (x ^ (-A)) := by
  obtain ⟨c₀, hS⟩ := AuxNs6307.aux_lem_15544
  refine ⟨c₀, fun A a₄ ce cS aux_sym_5078 hce h_step_36346 B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hS c₀ le_rfl A a₄ ce cS aux_sym_5078 hce h_step_36346 B
  refine ⟨x₀, fun x hx η hη aux_sym_600 n hn hnx w sc sc' h k₀ h_step_55044 hk₀ h_step_18159 hn' hT' hY' aux_sym_7719 h_step_50137 hSE hSup aux_sym_5952 q _ aux_sym_1386 aux_sym_5010
    r N M' g e₀ aux_sym_991 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_step_38639 hg aux_sym_5417 h_step_12349 h_step_34357 h_step_4308 aux_sym_4735 h_step_22640 h_step_36804 h_step_6475 h_step_6791 hε0 aux_sym_3785 hD hR st J
    X hX => ?_⟩
  obtain ⟨hlq, h_step_30031, hsup, D₁, R₁, o₁, ε₁, h_step_41229, hR₁, h_step_1806, ⟨s⟩⟩ :=
    hx₀ x hx η hη aux_sym_600 n hn hnx w sc sc' h k₀ h_step_55044 hk₀ h_step_18159 hn' hT' hY' aux_sym_7719 h_step_50137 hSE hSup q aux_sym_1386 aux_sym_5010
      r N M' g e₀ aux_sym_991 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_step_38639 hg aux_sym_5417 h_step_12349 h_step_34357 h_step_4308 aux_sym_4735 h_step_22640 h_step_36804 h_step_6475 h_step_6791 hε0 aux_sym_3785 hD hR st
  have hh : 0 < h := lt_of_lt_of_le (pow_pos (by linarith [sc.aux_sym_5686]) _) h_step_55044.fld_2143
  have hT := fun α : Fin N × Fin n × Fin M' => aux_sym_5952 q _ (h_step_30031 α) (J α)
  choose J' hJ' using hT
  let aux_sym_2506 : ∀ α : Fin N × Fin n × Fin M',
      w.AuxNs3805 sc' q ((aux_sym_2427.aux_decl_583 fun k => g α.1 k - α.2.1).aux_sym_3831 (h * Real.exp (-(k₀ * η))) η) :=
    fun α => exp_lem_9 (g α.1) α.2.1 hh hη k₀ ▸ J' α
  have h_step_23276 : ∀ α, (aux_sym_2506 α).Y = (J α).Y := fun α => (eq_of_nnreal_lem_140 _ _).trans (hJ' α)
  have key := AuxNs6307.aux_lem_16771 s h_step_50137 hlq hsup h_step_41229 hR₁ aux_sym_2506 X hX
  have h_step_20499 : w.nnrealFinsetDef J X = w.nnrealFinsetDef aux_sym_2506 X := by
    unfold AuxNs1686.nnrealFinsetDef
    congr 1
    funext α
    rw [h_step_23276 α]
  rw [h_step_20499]
  exact AuxNs1686.aux_sym_49.mono _ key le_rfl le_rfl h_step_1806

end aux_sym_10207.AuxNs4777
