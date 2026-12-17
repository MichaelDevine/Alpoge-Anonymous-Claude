module

public import Proofs.Metric.DistLogSqrtEqZero
public import Proofs.Metric.ZmodDistLogLe11
public import Proofs.Finset.LogNnrealFinsetLe3
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem log_sqrt_eq_zero_lem_2 (hH : expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ cp : ℝ, 0 < cp → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N : ℕ) (E ρ o ε U δ : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → sc.n = n → LogStruct c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → cp * m ≤ 3 * r → r < m → m ≤ n → AuxNs6111 η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ E → N * logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    auxDef_14228 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (AuxStruct309 w sc h η (AuxNs5398 m r Λ × Fin N) (fun α => auxDef_4350 f α.1) (2 ^ side)
      (h * (∑ α : AuxNs5398 m r Λ × Fin N, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (auxDef_4350 f α.1)) η m 0 (logDef_54 η)) *
          (side * Real.log 2) +
        C * h * Fintype.card (Λ × Fin (m + 1)) * N * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (C * ε + aux_sym_7357.aux_decl_302 sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c * Real.log sc.T) (C * δ + aux_sym_7357.aux_decl_302 sc 9)) := by
  obtain ⟨h_step_6882, hA⟩ := AuxNs1388.aux_eq_zero_lem_553 hH
  obtain ⟨h_step_40905, hB⟩ := AuxNs1388.log_sqrt_le_lem_60 hH
  refine ⟨max h_step_6882 h_step_40905, fun cp hcp => ?_⟩
  obtain ⟨aux_sym_5273, hCB, hB1⟩ := hB (3 / cp) (by positivity)
  refine ⟨aux_sym_5273 + 2, by linarith, fun ce hce => ?_⟩
  obtain ⟨aux_sym_10311, hA1⟩ := hA ce (le_trans (le_max_left _ _) hce)
  obtain ⟨aux_sym_519, aux_sym_4104⟩ := hB1 ce (le_trans (le_max_right _ _) hce)
  refine ⟨max (max aux_sym_10311 aux_sym_519) 1, ?_⟩
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N E ρ o ε U δ h_step_55044 hn aux_sym_10652 aux_sym_7077 h_step_17566 hrm hmn h_step_38639 hfm hN1 hN2
    he0 h_step_51285 hY hη hE h_step_22190 hρ hε0 aux_sym_3785 h_step_6475 h_step_6791 hδ aux_sym_8118 aux_sym_3777 h_step_37007
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith [aux_sym_10652.ge]
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_step_36657) aux_sym_10652.pow_le
  have hh : 0 ≤ h := le_trans (pow_nonneg (by linarith) _) h_step_55044.fld_2143
  have h_step_3412 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ h_step_36657) hN1
  have h_step_45803 : (0 : ℝ) ≤ N := by linarith
  have aux_sym_6804 : (N : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < N).ne'
  have hM1 : (1 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := by exact_mod_cast Fintype.card_pos
  haveI : Nonempty (AuxNs5398 m r Λ) :=
    ⟨⟨(Classical.arbitrary Λ, Fin.last m), by simp only [Fin.val_last]; omega⟩⟩
  have h_step_28015 : LogStruct (max (max aux_sym_10311 aux_sym_519) 1) Θ sc h η (Fintype.card (AuxNs5398 m r Λ ⊕ AuxNs1388.auxDef_13032 m r Λ)) :=
    { aux_sym_10652 with names := le_trans (by exact_mod_cast AuxNs1388.card_le_lem_230 m r Λ) aux_sym_10652.names }
  have h_step_33238 : AuxNs6111 η (AuxNs1388.aux_sym_2046 (m := m) (r := r) f) := by
    intro α k hk
    rcases α with a | i
    · refine h_step_38639 a.1.1 k (fun h0 => hk ?_)
      show f a.1.1 k + (a.1.2 : ℕ) - m = 0
      have := a.1.2.is_le
      omega
    · refine h_step_38639 i.1.1 k (fun h0 => hk ?_)
      show f i.1.1 k + (i.1.2 : ℕ) - m = 0
      have := i.1.2.is_le
      omega
  have h_step_32633 : ∀ α k, AuxNs1388.aux_sym_2046 (m := m) (r := r) f α k ≤ m := by
    intro α k
    rcases α with a | i
    · show f a.1.1 k + (a.1.2 : ℕ) - m ≤ m
      have := hfm a.1.1 k
      have := a.1.2.is_le
      omega
    · show f i.1.1 k + (i.1.2 : ℕ) - m ≤ m
      have := hfm i.1.1 k
      have := i.1.2.is_le
      omega
  obtain ⟨s, hs⟩ := hA1 (max (max aux_sym_10311 aux_sym_519) 1) (le_trans (le_max_left _ _) (le_max_left _ _)) Θ B x w sc h η n m r Λ f e₀ side N E ρ o ε U δ
    h_step_55044 hn aux_sym_10652 aux_sym_7077 hrm hmn h_step_38639 hfm hN1 hN2 he0 h_step_51285 hY hη hE h_step_22190 hρ hε0 aux_sym_3785 h_step_6475 h_step_6791 hδ aux_sym_8118 aux_sym_3777 h_step_37007
  have h_step_45501 : (N : ℝ) * (h / N) = h := by field_simp
  have hD0 : 0 ≤ logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E + h / N :=
    add_nonneg (AuxNs1388.aux_le_lem_5171 f _ hh aux_sym_10652.aux_sym_10092 hE) (div_nonneg hh h_step_45803)
  have h_step_7419 : (N : ℝ) * (logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) ≤ h * sc.T / 2 := by
    have aux_sym_7601 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_step_36657 (by omega)) aux_sym_10652.pow_le
    have : h * 4 ≤ h * sc.T := mul_le_mul_of_nonneg_left (by linarith [aux_sym_10652.ge]) hh
    rw [mul_add, h_step_45501]
    linarith
  obtain ⟨K⟩ := aux_sym_4104 (max (max aux_sym_10311 aux_sym_519) 1) (le_trans (le_max_right _ _) (le_max_left _ _)) Θ B x w sc h η n m (AuxNs5398 m r Λ) (AuxNs1388.auxDef_13032 m r Λ)
    (AuxNs1388.aux_sym_2046 (m := m) (r := r) f) side N (logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) o ε U δ
    h_step_55044 hn h_step_28015 aux_sym_7077 hmn h_step_33238 h_step_32633 (AuxNs1388.card_le_lem_131 hcp Λ h_step_17566 hrm) hN1 hN2 h_step_51285 hY hη hD0 h_step_7419
    hε0 aux_sym_3785 h_step_6475 h_step_6791 hδ aux_sym_8118 aux_sym_3777 s hs
  have h_step_22641 : (∑ α : AuxNs5398 m r Λ × Fin N, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (auxDef_4350 f α.1)) η m 0 (logDef_54 η)) =
      N * ∑ α : AuxNs5398 m r Λ, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (auxDef_4350 f α)) η m 0 (logDef_54 η) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have hsplit := AuxNs1388.log_card_eq_zero_lem_2 (h := h) (η := η) (r := r) f e₀ side E hfm hrm
  have h_step_12348 : (Fintype.card (AuxNs5398 m r Λ ⊕ AuxNs1388.auxDef_13032 m r Λ) : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := by
    exact_mod_cast AuxNs1388.card_le_lem_230 m r Λ
  have h_step_54353 : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
    mul_nonneg (mul_nonneg hε0 (Nat.cast_nonneg n)) (sq_nonneg _)
  have hX1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
    nlinarith [sq_nonneg (n : ℝ)]
  have h_step_29562 : (1 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 h_step_3412) hX1
  have f1 : h ≤ h * (Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := le_mul_of_one_le_right hh h_step_29562
  have f2 : (aux_sym_5273 * h) * (Fintype.card (AuxNs5398 m r Λ ⊕ AuxNs1388.auxDef_13032 m r Λ) : ℝ) *
        (N * ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) ≤
      (aux_sym_5273 * h) * (Fintype.card (Λ × Fin (m + 1)) : ℝ) *
        (N * ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg h_step_45803 (by linarith))
    exact mul_le_mul_of_nonneg_left h_step_12348 (mul_nonneg (by linarith) hh)
  have aux_sym_2616 : 0 ≤ h * Fintype.card (Λ × Fin (m + 1)) * N * E :=
    mul_nonneg (mul_nonneg (mul_nonneg hh (by linarith)) h_step_45803) hE
  have aux_sym_9157 : 0 ≤ aux_sym_5273 * (h * Fintype.card (Λ × Fin (m + 1)) * N * E) := mul_nonneg (by linarith) aux_sym_2616
  have aux_sym_3991 : 0 ≤ h * (Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := by linarith
  have hD : (N : ℝ) * (logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) -
        N * h * (∑ i : AuxNs1388.auxDef_13032 m r Λ, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (AuxNs1388.aux_sym_2046 (m := m) (r := r) f (Sum.inr i))) η m 0 (logDef_54 η)) *
          (side * Real.log 2) +
        aux_sym_5273 * h * Fintype.card (AuxNs5398 m r Λ ⊕ AuxNs1388.auxDef_13032 m r Λ) * N *
          (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
      h * (∑ α : AuxNs5398 m r Λ × Fin N, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (auxDef_4350 f α.1)) η m 0 (logDef_54 η)) *
          (side * Real.log 2) +
        (aux_sym_5273 + 2) * h * Fintype.card (Λ × Fin (m + 1)) * N * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) := by
    rw [h_step_22641, hsplit]
    linarith [f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, h_step_45501]
  have hR : Θ ^ aux_sym_5273 * N ≤ Θ ^ (aux_sym_5273 + 2) * N :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h_step_36657 (by linarith)) h_step_45803
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_30259 : (aux_sym_519 : ℝ) ≤ ((max (max aux_sym_10311 aux_sym_519) 1 : ℕ) : ℝ) := by exact_mod_cast le_trans (le_max_right aux_sym_10311 aux_sym_519) (le_max_left _ 1)
  have hU' : U - side * Real.log 2 - ((max (max aux_sym_10311 aux_sym_519) 1 : ℕ) : ℝ) * Real.log sc.T ≤
      U - side * Real.log 2 - aux_sym_519 * Real.log sc.T := by
    have := mul_le_mul_of_nonneg_right h_step_30259 h_step_8625
    linarith
  obtain ⟨st', hy⟩ := AuxStruct23.mono hD hR le_rfl (by linarith : aux_sym_5273 * ε + aux_sym_7357.aux_decl_302 sc 9 ≤ (aux_sym_5273 + 2) * ε + aux_sym_7357.aux_decl_302 sc 9) K.st
  refine ⟨⟨st', ?_⟩⟩
  rw [hy]
  exact aux_sym_10207.aux_sym_5838.of_nnreal_lem_6 hU' (by linarith : aux_sym_5273 * δ + aux_sym_7357.aux_decl_302 sc 9 ≤ (aux_sym_5273 + 2) * δ + aux_sym_7357.aux_decl_302 sc 9) K.abv

end aux_sym_10207.AuxNs259
