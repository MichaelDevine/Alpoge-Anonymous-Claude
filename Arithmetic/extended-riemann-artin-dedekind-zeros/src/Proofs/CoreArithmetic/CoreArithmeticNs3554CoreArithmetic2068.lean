module
public import Proofs.CoreArithmetic.CoreArithmeticNs716CoreArithmeticStruct472
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716.CoreArithmeticNs3554

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716

open Classical

def coreArithmeticDef_2068 {m r : ℕ} {Λ : Type} (hr : r < m) : (ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticStruct472 m r Λ) ⊕ Λ ≃ Λ × Fin (m + 1) where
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

theorem card_eq_lem_90 {m r : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (hr : r < m) :
    Fintype.card (ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticStruct472 m r Λ) = Fintype.card Λ * m := by
  have h := Fintype.card_congr (coreArithmeticDef_2068 (Λ := Λ) hr)
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.mul_succ] at h
  exact Nat.add_right_cancel h

theorem core_arithmetic_eq_lem_864 {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {P P' : σ → AbelianHeightsNs136} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {D R o ε lo U δ : ℝ}
    (hP : P = P') (hq : q = q') (s : AbelianHeightsNs16 w sc h η P q D R o ε)
    (hA : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun α => (P α).convex_measure_eq_lem_2594 h η) s.y lo U δ) :
    ∃ s' : AbelianHeightsNs16 w sc h η P' q' D R o ε, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun α => (P' α).convex_measure_eq_lem_2594 h η) s'.y lo U δ := by
  subst hP hq
  exact ⟨s, hA⟩

theorem core_arithmetic_le_lem_2550 {T : ℝ} (hT : (2 : ℝ) ^ 20 ≤ T) : 2 / T ≤ T ^ (-(19 / 20 : ℝ)) := by
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have h1 : T ^ (-(19 / 20 : ℝ)) = T ^ (1 / 20 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add val_fld_2864]
    norm_num
  have h2 : (2 : ℝ) ≤ T ^ (1 / 20 : ℝ) := by
    have e : ((2 : ℝ) ^ 20) ^ (1 / 20 : ℝ) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (2 : ℝ) = ((2 : ℝ) ^ 20) ^ (1 / 20 : ℝ) := e.symm
      _ ≤ T ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (by norm_num) hT (by norm_num)
  rw [h1, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 val_fld_2864.le)

theorem core_arithmetic_le_lem_662 {T Θ : ℝ} {c K : ℕ} (hΘ : 100 ≤ Θ) (h_eq_hyp_7168 : Θ ^ c ≤ T) (h_le_hyp_15204 : 2000 * K ≤ c) (hK : 1 ≤ K) :
    (K : ℝ) ≤ T ^ (1 / 2000 : ℝ) ∧ Θ ≤ T ^ (1 / 2000 : ℝ) := by
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have e1 : (Θ ^ (2000 * K)) ^ (1 / 2000 : ℝ) = Θ ^ K := by
    rw [← Real.rpow_natCast Θ (2000 * K), ← Real.rpow_mul h_le_hyp_6660, ← Real.rpow_natCast Θ K]
    congr 1
    push_cast
    ring
  have h1 : Θ ^ K ≤ T ^ (1 / 2000 : ℝ) := by
    rw [← e1]
    exact Real.rpow_le_rpow (pow_nonneg h_le_hyp_6660 _) ((pow_le_pow_right₀ h_le_hyp_10286 h_le_hyp_15204).trans h_eq_hyp_7168) (by norm_num)
  have h2 : (K : ℝ) ≤ 100 ^ K := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) K
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    norm_num at this
    linarith
  exact ⟨h2.trans ((pow_le_pow_left₀ (by norm_num) hΘ K).trans h1),
    (le_self_pow₀ h_le_hyp_10286 (by omega)).trans h1⟩

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716.CoreArithmeticNs3554
