module
public import Proofs.General.Nnreal33
public import Proofs.Topology.ZmodFilterExp2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1388.NnrealCardNs

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259 aux_sym_10207.AuxNs259.AuxNs1388

open Classical

def auxDef_9915 {m r : ℕ} {Λ : Type} (hr : r < m) : (AuxNs5398 m r Λ ⊕ auxDef_13032 m r Λ) ⊕ Λ ≃ Λ × Fin (m + 1) where
  toFun := Sum.elim (Sum.elim (fun a => a.1) fun b => b.1) fun ℓ => (ℓ, 0)
  invFun α :=
    if h0 : (α.2 : ℕ) = 0 then Sum.inr α.1
    else if hk : m ≤ (α.2 : ℕ) + r then Sum.inl (Sum.inl ⟨α, hk⟩)
    else Sum.inl (Sum.inr ⟨α, Nat.one_le_iff_ne_zero.2 h0, by omega⟩)
  left_inv := by
    rintro ((⟨α, hk⟩ | ⟨α, h1, h2⟩) | ℓ)
    · have h0 : (α.2 : ℕ) ≠ 0 := by omega
      simp [h0, hk]
    · have h0 : (α.2 : ℕ) ≠ 0 := by omega
      have hk : ¬ m ≤ (α.2 : ℕ) + r := by omega
      simp [h0, hk]
    · simp
  right_inv := by
    rintro ⟨ℓ, s⟩
    by_cases h0 : (s : ℕ) = 0
    · have hs : s = 0 := Fin.ext h0
      subst hs
      simp
    · by_cases hk : m ≤ (s : ℕ) + r
      · simp [h0, hk]
      · simp [h0, hk]

theorem card_eq_lem_29 {m r : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (hr : r < m) :
    Fintype.card (AuxNs5398 m r Λ ⊕ auxDef_13032 m r Λ) = Fintype.card Λ * m := by
  have h := Fintype.card_congr (auxDef_9915 (Λ := Λ) hr)
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.mul_succ] at h
  exact Nat.add_right_cancel h

theorem aux_exists_lem_17 {w : AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {P P' : σ → aux_sym_2427} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {D R o ε lo U δ : ℝ}
    (hP : P = P') (hq : q = q') (s : AuxStruct23 w sc h η P q D R o ε)
    (hA : aux_sym_7357.AuxNs6750 sc (fun α => (P α).aux_sym_3831 h η) s.y lo U δ) :
    ∃ s' : AuxStruct23 w sc h η P' q' D R o ε, aux_sym_7357.AuxNs6750 sc (fun α => (P' α).aux_sym_3831 h η) s'.y lo U δ := by
  subst hP hq
  exact ⟨s, hA⟩

theorem aux_le_lem_3839 {T : ℝ} (hT : (2 : ℝ) ^ 20 ≤ T) : 2 / T ≤ T ^ (-(19 / 20 : ℝ)) := by
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have h1 : T ^ (-(19 / 20 : ℝ)) = T ^ (1 / 20 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add aux_sym_4786]
    norm_num
  have h2 : (2 : ℝ) ≤ T ^ (1 / 20 : ℝ) := by
    have e : ((2 : ℝ) ^ 20) ^ (1 / 20 : ℝ) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (2 : ℝ) = ((2 : ℝ) ^ 20) ^ (1 / 20 : ℝ) := e.symm
      _ ≤ T ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (by norm_num) hT (by norm_num)
  rw [h1, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 aux_sym_4786.le)

theorem aux_le_lem_924 {T Θ : ℝ} {c K : ℕ} (hΘ : 100 ≤ Θ) (h_step_41210 : Θ ^ c ≤ T) (h_step_55273 : 2000 * K ≤ c) (hK : 1 ≤ K) :
    (K : ℝ) ≤ T ^ (1 / 2000 : ℝ) ∧ Θ ≤ T ^ (1 / 2000 : ℝ) := by
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have e1 : (Θ ^ (2000 * K)) ^ (1 / 2000 : ℝ) = Θ ^ K := by
    rw [← Real.rpow_natCast Θ (2000 * K), ← Real.rpow_mul h_step_23845, ← Real.rpow_natCast Θ K]
    congr 1
    push_cast
    ring
  have h1 : Θ ^ K ≤ T ^ (1 / 2000 : ℝ) := by
    rw [← e1]
    exact Real.rpow_le_rpow (pow_nonneg h_step_23845 _) ((pow_le_pow_right₀ h_step_36657 h_step_55273).trans h_step_41210) (by norm_num)
  have h2 : (K : ℝ) ≤ 100 ^ K := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) K
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    norm_num at this
    linarith
  exact ⟨h2.trans ((pow_le_pow_left₀ (by norm_num) hΘ K).trans h1),
    (le_self_pow₀ h_step_36657 (by omega)).trans h1⟩

end aux_sym_10207.AuxNs259.AuxNs1388.NnrealCardNs
