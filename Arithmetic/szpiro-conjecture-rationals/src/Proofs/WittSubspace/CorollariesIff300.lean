module
public import Proofs.WittSubspace.CorollariesWittSubspaceEqPart5
public import Proofs.AbelianHeights.CorollariesNormIff

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

private theorem val_iff_lem_300 {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0)
    (n : ℕ) : (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← PadicInt.mem_span_pow_iff_le_valuation x hx, Ideal.mem_span_singleton]

private theorem padic_val_eq_lem_16 : padicValNat 2 1728 = 6 := by
  rw [show 1728 = 2 ^ 6 * 27 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

private theorem padic_val_ne_lem : padicValNat 3 1728 = 3 := by
  rw [show 1728 = 3 ^ 3 * 64 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

theorem witt_subspace_prop_lem_566 (h₁ : IsWittSubspaceEqPred1210) (h₂ : IsWittSubspaceEqPred688) (h₃ : IsWittSubspaceEqPred848)
    (h₄ : IsWittSubspaceEqPred228) (h₅ : IsWittSubspaceLePred84) {κ : AbelianHeightsNs354}
    (hκ : ∀ n, κ ≠ .val_fld_2236 n) : IsPrimeDvdPred20 2 κ (κ.IsPrimeAbsPropPred4 + 8) := by
  cases κ with
  | val_fld_2236 n => exact absurd rfl (hκ n)
  | val_fld_5436 => exact h₁.1
  | val_fld_5670 => exact h₂.1
  | val_fld_2224 => exact h₁.2.1
  | val_fld_2836 n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h₃.1
    · exact (Nat.even_or_odd n).elim (fun h => h₅ n h hn) (h₄ n)
  | val_fld_1134 => exact h₁.2.2
  | val_fld_1782 => exact h₂.2
  | val_fld_6626 => exact h₃.2

theorem witt_subspace_prop_lem_968 (h₁ : IsWittSubspaceEqPred956) (h₂ : IsWittSubspaceEqPred866) (h₃ : IsWittSubspaceEqPred1010)
    {κ : AbelianHeightsNs354} (hκ : ∀ n, κ ≠ .val_fld_2236 n) :
    IsPrimeDvdPred20 3 κ (κ.IsPrimeAbsPropPred4 + 5) := by
  cases κ with
  | val_fld_2236 n => exact absurd rfl (hκ n)
  | val_fld_5436 => exact h₁.1
  | val_fld_5670 => exact h₁.2.1
  | val_fld_2224 => exact h₁.2.2
  | val_fld_2836 n => exact h₃ n
  | val_fld_1134 => exact h₂.1
  | val_fld_1782 => exact h₂.2.1
  | val_fld_6626 => exact h₂.2.2

theorem witt_subspace_prop_lem_880 (h_step_hyp_23044 : IsPrimeNePred) (h_step_hyp_36928 : IsPrimeValNeZeroPred4)
    (polynomialRingsDef_310 : ∀ κ : AbelianHeightsNs354, (∀ n, κ ≠ .val_fld_2236 n) → IsPrimeDvdPred20 2 κ (κ.IsPrimeAbsPropPred4 + 8))
    (h_not_hyp_100 : ∀ κ : AbelianHeightsNs354, (∀ n, κ ≠ .val_fld_2236 n) →
      IsPrimeDvdPred20 3 κ (κ.IsPrimeAbsPropPred4 + 5)) : IsPadicValPrimeValNeZeroPred := by
  intro p hp W κ hΔ hW hκ
  obtain ⟨hc, hd⟩ := h_step_hyp_23044 p W κ hW hκ
  refine ⟨hc, (val_iff_lem_300 hΔ _).1 hd, ?_⟩
  by_cases h2 : p = 2
  · subst h2
    have h := mt (val_iff_lem_300 hΔ _).2 (polynomialRingsDef_310 κ hκ W hW)
    rw [padic_val_eq_lem_16]
    omega
  by_cases h3 : p = 3
  · subst h3
    have h := mt (val_iff_lem_300 hΔ _).2 (h_not_hyp_100 κ hκ W hW)
    rw [padic_val_ne_lem]
    omega
  have h5 : 5 ≤ p := hp.out.five_le_of_ne_two_of_ne_three h2 h3
  have h := (h_step_hyp_36928 p h5 W κ hΔ hW).2.2.2 ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans hd) hc
  omega

theorem witt_subspace_exists_of_prime_lem_6 (h₁ : IsPrimeEqPred48) (h₂ : IsPrimeEqPred24) (h₃ : IsPrimeEqPred116)
    (h₄ : IsPrimeEqPred14) (h₅ : IsPrimeLePred54) {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve ℤ_[p]} {κ : AbelianHeightsNs354} (ho : HasCoefficientOrders W 1 1 1 1 1)
    (hW : IsAbsEqZeroPred26 W κ) (hκ : ∀ n, κ ≠ .val_fld_2236 n) :
    ∃ m, IsAbelianHeightsExistsPred246 W m ∧ m + 1 ≤ min 4 κ.IsPrimeAbsPropPred4 := by
  cases κ with
  | val_fld_2236 n => exact absurd rfl (hκ n)
  | val_fld_5436 => exact ⟨0, (h₁ p W ho).1 hW, by decide⟩
  | val_fld_5670 => exact ⟨1, (h₁ p W ho).2.1 hW, by decide⟩
  | val_fld_2224 => exact ⟨2, (h₁ p W ho).2.2 hW, by decide⟩
  | val_fld_2836 n =>
    refine ⟨3, ?_, le_min le_rfl (by simp [AbelianHeightsNs354.IsPrimeAbsPropPred4])⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h₃ p W hW
    · exact (Nat.even_or_odd n).elim (fun h => h₅ p W n h hn hW) fun h => h₄ p W n h hW
  | val_fld_1134 => exact ⟨2, (h₂ p W).1 hW, by decide⟩
  | val_fld_1782 => exact ⟨1, (h₂ p W).2.1 hW, by decide⟩
  | val_fld_6626 => exact ⟨0, (h₂ p W).2.2 hW, by decide⟩

theorem witt_subspace_prop_lem_274 (h_step_hyp_16870 : IsPrimeExistsPred138) (h_card_hyp_106 : IsPrimeNormLePred → IsPrimeLePred36)
    (h₁ : IsPrimeEqPred48) (h₂ : IsPrimeEqPred24) (h₃ : IsPrimeEqPred116) (h₄ : IsPrimeEqPred14)
    (h₅ : IsPrimeLePred54) : IsWittSubspaceEqPred668 := by
  intro h_step_hyp_14140 h_step_hyp_21262 p _ W κ _ hW hκ
  obtain ⟨C, ho, hC⟩ := h_step_hyp_16870 p W κ hW hκ
  obtain ⟨m, hm, hle⟩ := witt_subspace_exists_of_prime_lem_6 h₁ h₂ h₃ h₄ h₅ ho hC hκ
  have h := h_card_hyp_106 h_step_hyp_21262 p (C • W) m ho hm
  rw [h_step_hyp_14140 p W C] at h
  exact ⟨h.1, h.2.trans hle⟩

theorem witt_subspace_prop_lem_770 (h_step_hyp_55074 : IsPrimeDvdPred30) (h_step_hyp_24776 : IsPrimeExistsPred36)
    (h_eq_hyp_3940 : AbelianHeightsStruct120 → IsPrimeValLePred) : IsWittSubspaceEqPred1456 := by
  intro h_step_hyp_14140 h_step_hyp_36462 p _ W n ⟨hn, hn', hc⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [h_step_hyp_55074 p W (by simpa using hn')]
    simp
  have hΔ : W.Δ ≠ 0 := fun h => hn' (h ▸ dvd_zero _)
  obtain ⟨C, hC, hA⟩ := h_step_hyp_24776 p W hΔ ((dvd_pow_self _ hpos.ne').trans hn)
    (hc.resolve_left hpos.ne')
  have h := h_eq_hyp_3940 h_step_hyp_36462 p (C • W) hC
  rw [h_step_hyp_14140 p W C] at h
  have core_arithmetic_eq_lem_15176 : ¬ n + 1 ≤ (C • W).b₈.valuation := fun core_arithmetic_eq_lem_15176 =>
    hn' (((val_iff_lem_300 hC.2.2.2.2 _).2 core_arithmetic_eq_lem_15176).trans hA.dvd)
  exact ⟨h.1, h.2.trans (le_max_of_le_left (by omega))⟩

end Corollaries
