module
public import Proofs.Weierstrass.WeierstrassPrime4
public import Proofs.Weierstrass.WeierstrassPrimeNorm

@[expose] public section

namespace AuxNs3019

open AuxNs3019.AuxNs531 WeierstrassCurve

private theorem aux_iff_lem_1241 {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0)
    (n : ℕ) : (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← PadicInt.mem_span_pow_iff_le_valuation x hx, Ideal.mem_span_singleton]

private theorem aux_eq_lem_7478 : padicValNat 2 1728 = 6 := by
  rw [show 1728 = 2 ^ 6 * 27 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

private theorem aux_eq_lem_1940 : padicValNat 3 1728 = 3 := by
  rw [show 1728 = 3 ^ 3 * 64 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

theorem aux_lem_18830 (h₁ : auxDef_10733) (h₂ : auxDef_5938) (h₃ : auxDef_7414)
    (h₄ : auxDef_2131) (h₅ : auxDef_5029) {κ : KodairaSymbolInternal}
    (hκ : ∀ n, κ ≠ .ctor_4 n) : weierstrassPrimeDef_38 2 κ (κ.auxDef_7558 + 8) := by
  cases κ with
  | ctor_4 n => exact absurd rfl (hκ n)
  | ctor_8 => exact h₁.1
  | ctor_9 => exact h₂.1
  | ctor_3 => exact h₁.2.1
  | ctor_5 n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h₃.1
    · exact (Nat.even_or_odd n).elim (fun h => h₅ n h hn) (h₄ n)
  | ctor => exact h₁.2.2
  | ctor_2 => exact h₂.2
  | ctor_10 => exact h₃.2

theorem aux_lem_31651 (h₁ : auxDef_8539) (h₂ : auxDef_7530) (h₃ : auxDef_8909)
    {κ : KodairaSymbolInternal} (hκ : ∀ n, κ ≠ .ctor_4 n) :
    weierstrassPrimeDef_38 3 κ (κ.auxDef_7558 + 5) := by
  cases κ with
  | ctor_4 n => exact absurd rfl (hκ n)
  | ctor_8 => exact h₁.1
  | ctor_9 => exact h₁.2.1
  | ctor_3 => exact h₁.2.2
  | ctor_5 n => exact h₃ n
  | ctor => exact h₂.1
  | ctor_2 => exact h₂.2.1
  | ctor_10 => exact h₂.2.2

theorem aux_lem_28843 (h_step_20409 : weierstrassPrimeDef_19) (h_step_32598 : weierstrassPrimeDef_29)
    (aux_sym_2643 : ∀ κ : KodairaSymbolInternal, (∀ n, κ ≠ .ctor_4 n) → weierstrassPrimeDef_38 2 κ (κ.auxDef_7558 + 8))
    (h_step_22452 : ∀ κ : KodairaSymbolInternal, (∀ n, κ ≠ .ctor_4 n) →
      weierstrassPrimeDef_38 3 κ (κ.auxDef_7558 + 5)) : weierstrassPrimeDef_43 := by
  intro p hp W κ hΔ hW hκ
  obtain ⟨hc, hd⟩ := h_step_20409 p W κ hW hκ
  refine ⟨hc, (aux_iff_lem_1241 hΔ _).1 hd, ?_⟩
  by_cases h2 : p = 2
  · subst h2
    have h := mt (aux_iff_lem_1241 hΔ _).2 (aux_sym_2643 κ hκ W hW)
    rw [aux_eq_lem_7478]
    omega
  by_cases h3 : p = 3
  · subst h3
    have h := mt (aux_iff_lem_1241 hΔ _).2 (h_step_22452 κ hκ W hW)
    rw [aux_eq_lem_1940]
    omega
  have h5 : 5 ≤ p := hp.out.five_le_of_ne_two_of_ne_three h2 h3
  have h := (h_step_32598 p h5 W κ hΔ hW).2.2.2 ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans hd) hc
  omega

theorem le_of_weierstrass_prime_lem (h₁ : weierstrassPrimeDef_22) (h₂ : weierstrassPrimeDef_16) (h₃ : weierstrassPrimeDef_49)
    (h₄ : weierstrassPrimeDef_9) (h₅ : weierstrassPrimeDef_25) {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve ℤ_[p]} {κ : KodairaSymbolInternal} (ho : AuxNs631 W 1 1 1 1 1)
    (hW : weierstrassDef_58 W κ) (hκ : ∀ n, κ ≠ .ctor_4 n) :
    ∃ m, weierstrassListDef W m ∧ m + 1 ≤ min 4 κ.auxDef_7558 := by
  cases κ with
  | ctor_4 n => exact absurd rfl (hκ n)
  | ctor_8 => exact ⟨0, (h₁ p W ho).1 hW, by decide⟩
  | ctor_9 => exact ⟨1, (h₁ p W ho).2.1 hW, by decide⟩
  | ctor_3 => exact ⟨2, (h₁ p W ho).2.2 hW, by decide⟩
  | ctor_5 n =>
    refine ⟨3, ?_, le_min le_rfl (by simp [KodairaSymbolInternal.auxDef_7558])⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h₃ p W hW
    · exact (Nat.even_or_odd n).elim (fun h => h₅ p W n h hn hW) fun h => h₄ p W n h hW
  | ctor => exact ⟨2, (h₂ p W).1 hW, by decide⟩
  | ctor_2 => exact ⟨1, (h₂ p W).2.1 hW, by decide⟩
  | ctor_10 => exact ⟨0, (h₂ p W).2.2 hW, by decide⟩

theorem aux_lem_9589 (h_step_14868 : weierstrassPrimeDef_33) (h_step_32847 : weierstrassPrimeNormDef_2 → weierstrassPrimeDef_17)
    (h₁ : weierstrassPrimeDef_22) (h₂ : weierstrassPrimeDef_16) (h₃ : weierstrassPrimeDef_49) (h₄ : weierstrassPrimeDef_9)
    (h₅ : weierstrassPrimeDef_25) : auxDef_5786 := by
  intro h_step_12460 h_step_18801 p _ W κ _ hW hκ
  obtain ⟨C, ho, hC⟩ := h_step_14868 p W κ hW hκ
  obtain ⟨m, hm, hle⟩ := le_of_weierstrass_prime_lem h₁ h₂ h₃ h₄ h₅ ho hC hκ
  have h := h_step_32847 h_step_18801 p (C • W) m ho hm
  rw [h_step_12460 p W C] at h
  exact ⟨h.1, h.2.trans hle⟩

theorem aux_lem_25767 (h_step_48755 : weierstrassPrimeDef_58) (h_step_21929 : weierstrassPrimeDef_12)
    (h_step_22293 : weierstrassMultisetDef_2 → weierstrassPrimeDef_31) : auxDef_12968 := by
  intro h_step_12460 h_step_32179 p _ W n ⟨hn, hn', hc⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [h_step_48755 p W (by simpa using hn')]
    simp
  have hΔ : W.Δ ≠ 0 := fun h => hn' (h ▸ dvd_zero _)
  obtain ⟨C, hC, hA⟩ := h_step_21929 p W hΔ ((dvd_pow_self _ hpos.ne').trans hn)
    (hc.resolve_left hpos.ne')
  have h := h_step_22293 h_step_32179 p (C • W) hC
  rw [h_step_12460 p W C] at h
  have aux_sym_6589 : ¬ n + 1 ≤ (C • W).b₈.valuation := fun aux_sym_6589 =>
    hn' (((aux_iff_lem_1241 hC.2.2.2.2 _).2 aux_sym_6589).trans hA.dvd)
  exact ⟨h.1, h.2.trans (le_max_of_le_left (by omega))⟩

end AuxNs3019
