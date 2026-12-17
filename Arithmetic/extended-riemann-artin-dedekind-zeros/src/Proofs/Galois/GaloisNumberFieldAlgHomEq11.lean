module

public import Proofs.Measure.MeasureGaloisNumberField204

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs4411
open aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_lem_7121 (E : AuxNs3964 L) (k : ℕ) (a : 𝓞 L) :
    E.p.1.ι ((E.aux_sym_2504 ^ k) • a) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, ih, E.frob, ← pow_mul, ← pow_succ']

theorem aux_eq_lem_6775 (E : AuxNs3964 L) {f : ℕ} (hf : E.aux_sym_2504 ^ f = 1) (hf1 : 1 ≤ f) (a : 𝓞 L)
    {e₁ e₂ : ℕ} (h : (f : ℤ) ∣ (e₂ : ℤ) - e₁) :
    E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ e₁) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ e₂) := by
  have key : ∀ n e : ℕ, E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ (e + f * n)) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ e) := by
    intro n e
    have h1 : (E.p.1.P : ℕ) ^ (e + f * n) = (E.p.1.P : ℕ) ^ (f * n) * (E.p.1.P : ℕ) ^ e := by
      rw [pow_add, mul_comm]
    rw [h1, pow_mul (E.p.1.ι a), ← aux_eq_lem_7121, pow_mul E.aux_sym_2504, hf, one_pow, one_smul]
  obtain ⟨t, ht⟩ := h
  have h_step_34814 : (0 : ℤ) < f := by exact_mod_cast hf1
  rcases le_total e₁ e₂ with hle | hle
  · have aux_sym_1982 : 0 ≤ t := by nlinarith
    have he : e₂ = e₁ + f *     t.toNat := by
      zify; rw [Int.toNat_of_nonneg aux_sym_1982]; linarith
    rw [he, key]
  · have aux_sym_1982 : 0 ≤ -t := by nlinarith
    have he : e₁ = e₂ + f * (-t).toNat := by
      zify; rw [Int.toNat_of_nonneg aux_sym_1982]; linarith
    rw [he, key]

theorem aux_eq_lem_11264 (E : AuxNs3964 L) {f : ℕ} (hf : E.aux_sym_2504 ^ f = 1) (τ : L ≃ₐ[ℚ] L) (c j j' : ℕ)
    (hj : j < E.aux_sym_7328) (hj' : j' < E.aux_sym_7328) (h : ((f * E.m₁ : ℕ) : ℤ) ∣ (j : ℤ) - j' - c * E.m₁) :
    E.auxDef_12773 (τ, j) = E.auxDef_12773 (E.aux_sym_2504 ^ c * τ, j') := by
  obtain ⟨t, ht⟩ := h
  push_cast at ht
  have hm := E.fld_423
  have h1 := Nat.div_add_mod (E.aux_sym_7328 - 1 - j) E.m₁
  have h2 := Nat.div_add_mod (E.aux_sym_7328 - 1 - j') E.m₁
  have r1 := Nat.mod_lt (E.aux_sym_7328 - 1 - j) (by omega : 0 < E.m₁)
  have r2 := Nat.mod_lt (E.aux_sym_7328 - 1 - j') (by omega : 0 < E.m₁)
  have e1 : ((E.aux_sym_7328 - 1 - j : ℕ) : ℤ) = (E.aux_sym_7328 : ℤ) - 1 - j := by omega
  have e2 : ((E.aux_sym_7328 - 1 - j' : ℕ) : ℤ) = (E.aux_sym_7328 : ℤ) - 1 - j' := by omega
  unfold AuxNs3964.auxDef_12773
  simp only [Prod.mk.injEq]
  generalize (E.aux_sym_7328 - 1 - j) / E.m₁ = k₁ at h1 ⊢
  generalize (E.aux_sym_7328 - 1 - j') / E.m₁ = k₂ at h2 ⊢
  generalize (E.aux_sym_7328 - 1 - j) % E.m₁ = s₁ at h1 r1
  generalize (E.aux_sym_7328 - 1 - j') % E.m₁ = s₂ at h2 r2
  have hA1 : (E.m₁ : ℤ) * k₁ + s₁ = (E.aux_sym_7328 : ℤ) - 1 - j := by rw [← e1, ← h1]; push_cast; ring
  have hA2 : (E.m₁ : ℤ) * k₂ + s₂ = (E.aux_sym_7328 : ℤ) - 1 - j' := by rw [← e2, ← h2]; push_cast; ring
  have hs : (s₁ : ℤ) = s₂ := by
    have hd : (E.m₁ : ℤ) ∣ (s₁ : ℤ) - s₂ :=
      ⟨(k₂ : ℤ) - k₁ - c - f * t, by linear_combination hA1 - hA2 - ht⟩
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  have hk : (k₂ : ℤ) - k₁ = c + f * t := by
    have h0 : (E.m₁ : ℤ) * ((k₂ : ℤ) - k₁ - c - f * t) = 0 := by
      linear_combination hA2 - hA1 + ht + hs
    rcases mul_eq_zero.1 h0 with h0 | h0
    · omega
    · linarith
  constructor
  · rw [← mul_assoc]
    congr 1
    have e : ∀ k : ℕ, E.aux_sym_2504⁻¹ ^ k = E.aux_sym_2504 ^ (-(k : ℤ)) := fun k => by rw [zpow_neg, zpow_natCast, inv_pow]
    rw [e, e, ← zpow_natCast E.aux_sym_2504 c, ← zpow_add, zpow_eq_zpow_iff_modEq]
    refine Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 (orderOf_dvd_of_pow_eq_one hf)) ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨-t, by linear_combination (-1 : ℤ) * hk⟩
  · zify
    linear_combination hA1 - hA2 - hs

theorem aux_le_lem_7169 (E : AuxNs3964 L) {m r : ℕ} {F : ℕ → AuxNs2220 L} (hC : E.AuxNs232 m r F) (σ : L ≃ₐ[ℚ] L)
    (j a b : ℕ) (hab : a ≤ b) (hb : b ≤ r) : F a σ j ≤ F b σ j := by
  classical
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    obtain ⟨τ, i, -, aux_sym_5024⟩ := hC.2.1 n (by omega)
    refine le_trans (ih (by omega)) ?_
    rw [aux_sym_5024]
    by_cases hσ : σ = τ
    · subst hσ
      rw [Function.update_self]
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hji]
    · rw [Function.update_of_ne hσ]

end aux_sym_10207.AuxNs3964.AuxNs4411

end
