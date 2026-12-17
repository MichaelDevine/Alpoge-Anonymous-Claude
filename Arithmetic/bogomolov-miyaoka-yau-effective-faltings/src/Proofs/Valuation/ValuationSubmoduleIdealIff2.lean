import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

namespace AuxNs4849

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : AuxNs400 L K} {b : Fin (X.M + 1)}

theorem aux_iff_lem_47 {O : ValuationSubring K} {q : PrimeSpectrum (X.aux_sym_7565 b)}
    (hO : (O : Set K) = X.aux_sym_5398 b q) (y : K) : y ∈ O ↔ y ∈ X.aux_sym_5398 b q := by
  rw [← SetLike.mem_coe, hO]

theorem aux_lt_lem_128 {O : ValuationSubring K} {q : PrimeSpectrum (X.aux_sym_7565 b)}
    (hO : (O : Set K) = X.aux_sym_5398 b q) {s : X.aux_sym_7565 b} (hs : s ∈ q.asIdeal)
    (h0 : (s : K) ≠ 0) : O.valuation (s : K) < 1 := by
  have h1 : O.valuation (s : K) ≤ 1 :=
    (O.valuation_le_one_iff _).2 ((aux_iff_lem_47 hO _).2 (aux_mem_lem_2205 q s.2))
  refine lt_of_le_of_ne h1 fun heq => ?_
  have hinv : (s : K)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, heq, inv_one]
  obtain ⟨t, ht, aux_sym_7163⟩ := (aux_iff_lem_47 hO _).1 hinv
  have aux_sym_1270 : t = ⟨_, aux_sym_7163⟩ * s := Subtype.ext (by
    change (t : K) = (t : K) * (s : K)⁻¹ * (s : K)
    field_simp)
  exact ht (aux_sym_1270 ▸ q.asIdeal.mul_mem_left _ hs)

theorem aux_lem_5412 {O : ValuationSubring K} {π : K} (hπ : auxDef_131 O π) {g : K} (hg : g ≠ 0)
    (h_step_54261 : g ∈ O) : ∃ n : ℕ, O.valuation g = O.valuation π ^ n := by
  obtain ⟨j, hj⟩ := hπ.2 g hg
  have h_step_13317 : O.valuation π < 1 := hπ.1.aux_lem_166
  have aux_sym_5293 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ.1.1
  have hg1 : O.valuation g ≤ 1 := (O.valuation_le_one_iff _).2 h_step_54261
  have hj0 : 0 ≤ j := by
    by_contra hneg
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j = -((m : ℤ) + 1) := ⟨(-j - 1).toNat, by omega⟩
    have : O.valuation g = (O.valuation π ^ (m + 1))⁻¹ := by
      rw [hj, hm, zpow_neg, ← Nat.cast_succ, zpow_natCast]
    have hlt : O.valuation π ^ (m + 1) < 1 := pow_lt_one' h_step_13317 (Nat.succ_ne_zero m)
    rw [this] at hg1
    have hmul := mul_le_mul' hg1 (le_refl (O.valuation π ^ (m + 1)))
    rw [inv_mul_cancel₀ (pow_ne_zero _ aux_sym_5293), one_mul] at hmul
    exact absurd hmul (not_le.2 hlt)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  exact ⟨n, by rw [hj, zpow_natCast]⟩

theorem aux_eq_lem_15851 {O : ValuationSubring K} {π : K} {q : PrimeSpectrum (X.aux_sym_7565 b)}
    (hπ : auxDef_131 O π) (hO : (O : Set K) = X.aux_sym_5398 b q) (htop : O ≠ ⊤) :
    q.asIdeal.height = 1 := by
  have hbot : q.asIdeal ≠ ⊥ := by
    intro hq
    refine htop (top_unique fun y _ => ?_)
    obtain ⟨a, s, ha, hs, hs0, rfl⟩ := aux_lem_33464 X b y
    refine (aux_iff_lem_47 hO _).2 ⟨⟨s, hs⟩, fun h => hs0 ?_, ?_⟩
    · rw [hq, Ideal.mem_bot] at h
      exact congrArg Subtype.val h
    · change s * (a / s) ∈ X.aux_sym_7565 b
      rwa [mul_div_cancel₀ _ hs0]
  have aux_sym_8976 : ∀ p : Ideal (X.aux_sym_7565 b), p.IsPrime → p < q.asIdeal → p = ⊥ := by
    intro p hp hpq
    by_contra hp0
    obtain ⟨g, hgp, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
    obtain ⟨s, hsq, aux_sym_2720⟩ := SetLike.exists_of_lt hpq
    have h_step_12876 : (g : K) ≠ 0 := fun h => hg0 (Subtype.ext h)
    have hs0 : (s : K) ≠ 0 := fun h => aux_sym_2720 ((Subtype.ext h : s = 0) ▸ p.zero_mem)
    have h_step_39416 : O.valuation (s : K) ≤ O.valuation π := (hπ.1.2 _).1 (aux_lt_lem_128 hO hsq hs0)
    obtain ⟨n, hn⟩ := aux_lem_5412 hπ h_step_12876 ((aux_iff_lem_47 hO _).2 (aux_mem_lem_2205 q g.2))
    have hmem : (s : K) ^ n / g ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, hn,
        div_le_one₀ (zero_lt_iff.2 (by rw [← hn]; exact (Valuation.ne_zero_iff _).2 h_step_12876))]
      exact pow_le_pow_left' h_step_39416 n
    obtain ⟨t, ht, aux_sym_7163⟩ := (aux_iff_lem_47 hO _).1 hmem
    have aux_sym_1270 : t * s ^ n = ⟨_, aux_sym_7163⟩ * g := Subtype.ext (by
      change (t : K) * (s : K) ^ n = (t : K) * ((s : K) ^ n / g) * g
      field_simp)
    have aux_sym_7472 : t * s ^ n ∈ p := aux_sym_1270 ▸ p.mul_mem_left _ hgp
    rcases hp.mem_or_mem aux_sym_7472 with h | h
    · exact ht (hpq.le h)
    · exact aux_sym_2720 (hp.mem_of_pow_mem n h)
  refine le_antisymm ?_ ?_
  · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Ideal.height_le_iff]
    intro p hp hpq
    rw [aux_sym_8976 p hp hpq, Ideal.height_bot]
    exact zero_lt_one
  · exact Order.one_le_iff_ne_zero.2 fun h => hbot (Ideal.height_eq_zero_iff_eq_bot.1 h)

end AuxNs4849

theorem AuxNs4849 : auxDef_3449 := by
  intro hSC h_step_44809 hD L K _ _ _ _ X n O hn hX hP
  obtain ⟨htop, b, q, hO⟩ := hP
  obtain ⟨-, π, hπ⟩ := hD L K X O ⟨htop, b, q, hO⟩
  obtain ⟨O', aux_sym_2075, h_step_27837⟩ := h_step_44809 L K n (X.aux_sym_7565 b) (hSC L K X n hn hX b) hn q
    (AuxNs4849.aux_eq_lem_15851 hπ hO htop)
  have h_step_12015 : O' = O := SetLike.coe_injective (h_step_27837.trans hO.symm)
  exact h_step_12015 ▸ aux_sym_2075

end aux_sym_5167.AuxNs4562
