module
public import Proofs.IntermediateField.IntermediateFieldValuationMvpolyLe8

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1476
open MvPolynomial AuxNs6531

theorem card_le_lem_308 {Γ : Type} {s : Set Γ} (hs : s.Finite) {N : ℕ} (h : s.encard ≤ N) :
    hs.toFinset.card ≤ N := by
  rw [hs.encard_eq_coe_toFinset_card] at h
  exact_mod_cast h

theorem card_mem_of_alg_hom_prime_lem {S : AuxNs1802} {O : ValuationSubring S.E} (R : AuxNs361 S O)
    (hunit : O.valuation (R.n : S.E) = 1) (p : ℕ) (hp : p.Prime) (h_step_40064 : O.valuation (p : S.E) < 1)
    (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (h_step_44751 : algHomDef_112 O p I) (w : S.G.AuxStruct13 S.E) (a : ℕ) (hG : w ∈ R.G₀) (hw : R.aux_sym_270 w)
        (hpa : p ^ a • w = 0)
    (hτ : ∀ τ ∈ I, S.aux_sym_47 τ w - w ∈ R.S₀) : (R.n * p ^ h_step_44751.toFinset.card) • w ∈ R.S₀ := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hpn : ¬ p ∣ R.n := by
    rintro ⟨t, ht⟩
    have h : O.valuation (R.n : S.E) < 1 := by
      rw [ht, Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (aux_le_lem_10389 O t)) h_step_40064
    rw [hunit] at h
    exact lt_irrefl _ h
  set X : ℕ → S.G.AuxStruct13 S.E := fun i => p ^ i • w with h_step_47152
  have h_step_9071 : ∀ i, X i ∈ R.G₀ := fun i => R.G₀.nsmul_mem hG _
  have hXs : ∀ i, R.aux_sym_270 (X i) := fun i => (AuxStruct121.aux_sym_270.aux_lem_143 _ hw _).1
  have h_step_30327 : ∀ i, X (i + 1) = p • X i := fun i => by
    simp only [h_step_47152, pow_succ, smul_smul, mul_comm]
  have h_step_2296 : ∀ i, ∀ τ ∈ I, S.aux_sym_47 τ (X i) - X i ∈ R.S₀ := fun i τ h_step_29174 => by
    simp only [h_step_47152, map_nsmul, ← nsmul_sub]
    exact R.S₀.nsmul_mem (hτ τ h_step_29174) _
  obtain ⟨t, ht⟩ : p ^ a ∣ R.n ^ (p ^ a).totient - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ R.n_ne_zero))).1
      (Nat.ModEq.pow_totient (Nat.Coprime.pow_right a
        (Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hpn)))).symm
  have hj : (p ^ a).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.pos a)).ne'
  have hper : ∀ i, (R.n ^ (p ^ a).totient) • X i = X i := fun i => by
    have h1 : R.n ^ (p ^ a).totient = p ^ a * t + 1 := by
      have := Nat.one_le_iff_ne_zero.2 (pow_ne_zero (p ^ a).totient R.n_ne_zero)
      omega
    rw [h1, add_nsmul, one_nsmul, mul_comm, ← smul_smul, h_step_47152]
    simp only [smul_comm (p ^ a) (p ^ i) w, hpa, smul_zero, zero_add]
  set V : ℕ → O.ValueGroup := fun i => R.aux_sym_10411 (X i) with h_step_49860
  have hn : ∀ i, R.aux_sym_10411 (R.n • X i) = R.aux_sym_10411 (X i) := fun i => R.aux_eq_lem_14561 (hXs i) (h_step_9071 i) hj
      (hper i)
  have aux_sym_5024 : ∀ i, V (i + 1) ≤ max (O.valuation (p : S.E)) (V i) * V i := fun i => by
    have h := R.aux_le_lem_6948 (hXs i) (h_step_9071 i) p
    rw [← h_step_30327, hn (i + 1)] at h
    exact h
  have h_step_13577 : ∀ i, V i < 1 := fun i => lt_of_le_of_lt (R.aux_le_lem_2767 (hXs i) (h_step_9071 i)) (hXs i).aux_lt_lem_939
  have h_step_31253 : ∀ i, V i ≠ 0 → V (i + 1) < V i := fun i h0 =>
    lt_of_le_of_lt (aux_sym_5024 i) (by
      simpa using mul_lt_mul_of_pos_right (max_lt h_step_40064 (h_step_13577 i)) (zero_lt_iff.2 h0))
  have hz : ∀ i, V i = 0 → V (i + 1) = 0 := fun i h0 =>
    le_antisymm (by simpa [h0] using aux_sym_5024 i) zero_le
  have aux_sym_9899 : ∀ i, a ≤ i → V i = 0 := fun i hi => by
    have h_step_54353 : X i = 0 := by
      simp only [h_step_47152]
      rw [show p ^ i = p ^ (i - a) * p ^ a by rw [← pow_add, Nat.sub_add_cancel hi], ← smul_smul,
          hpa,
        smul_zero]
    simp only [h_step_49860, h_step_54353, R.aux_eq_zero_lem_925]
  have h_step_8715 : O.valuation (p : S.E) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact_mod_cast hp.ne_zero
  have aux_sym_8976 : ∀ i, V i ≠ 0 → O.valuation (p : S.E) ≤ V i := by
    intro i h0
    by_contra hcon
    push Not at hcon
    have key : ∀ k, V (i + k) ≠ 0 ∧ V (i + k) < O.valuation (p : S.E) := by
      intro k
      induction k with
      | zero => exact ⟨h0, hcon⟩
      | succ k ih =>
        have hl := R.aux_le_lem_4675 (hXs (i + k)) (h_step_9071 (i + k)) p (hn (i + k)) ih.2
        rw [← h_step_30327, hn (i + k + 1)] at hl
        refine ⟨fun h_step_18726 => ?_, lt_trans (h_step_31253 _ ih.1) ih.2⟩
        have : O.valuation (p : S.E) * V (i + k) = 0 := le_antisymm (h_step_18726 ▸ hl) zero_le
        rcases mul_eq_zero.1 this with h | h
        · exact h_step_8715 h
        · exact ih.1 h
    exact (key a).1 (aux_sym_9899 (i + a) (by omega))
  have hmem : ∀ i, V i ≠ 0 → V i ∈ {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧
      ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ} := fun i h0 =>
    ⟨aux_sym_8976 i h0, (h_step_13577 i).le, R.aux_lem_31132 I hI (hXs i) (h_step_9071 i) (h_step_2296 i)⟩
  have hK := aux_eq_zero_lem_19 V _ h_step_44751 hmem h_step_31253 hz
  set K := h_step_44751.toFinset.card
  have hps := R.aux_le_lem_4323 (hXs K) (h_step_9071 K)
  have h0 : R.aux_sym_18 (X K) = 0 := AuxStruct121.aux_sym_270.aux_eq_zero_lem_856 _ hps.1 hK
  have h := (R.eval_mem_lem_4 (hXs K) (h_step_9071 K)).2
  rw [h0, zero_sub, neg_mem_iff] at h
  rw [← smul_smul]
  exact h

end AuxNs3019.AuxNs3294.AuxNs1476
