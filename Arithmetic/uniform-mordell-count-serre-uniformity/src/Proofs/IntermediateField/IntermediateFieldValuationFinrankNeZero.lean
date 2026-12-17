import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs1080

theorem aux_lem_542 {K : Type} [Field K] (Q : ValuationSubring K) [IsDiscreteValuationRing Q] :
    ∃ γ, ∀ x : K, x ∈ Q → x ≠ 0 → ∃ n : ℕ, Q.valuation x = γ ^ n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Q
  refine ⟨Q.valuation (ϖ : K), fun x hx hx0 => ?_⟩
  have aux_sym_8036 : (⟨x, hx⟩ : Q) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible aux_sym_8036 hϖ
  refine ⟨n, ?_⟩
  have hx' : x = ((u : Q) : K) * (ϖ : K) ^ n := by
    have := congrArg Subtype.val hu
    simpa using this
  rw [hx', map_mul, map_pow, Q.valuation_unit, one_mul]

theorem aux_decl_527 {K : Type} [Field K] (Q : ValuationSubring K) [IsDiscreteValuationRing Q]
    (τ z : K) (hτ : τ ∈ Q) (h_step_31128 : τ ≠ 0) (hz : z ∉ Q) :
    ∃ p t : ℕ, 0 < p ∧ Q.valuation z ^ t = (Q.valuation τ ^ p)⁻¹ := by
  obtain ⟨γ, hγ⟩ := aux_lem_542 Q
  have h_step_18726 : z ≠ 0 := by
    rintro rfl
    exact hz Q.zero_mem
  have hzi : z⁻¹ ∈ Q := (Q.mem_or_inv_mem z).resolve_left hz
  obtain ⟨a, ha⟩ := hγ z⁻¹ hzi (inv_ne_zero h_step_18726)
  obtain ⟨b, hb⟩ := hγ τ hτ h_step_31128
  rw [map_inv₀] at ha
  have hva : Q.valuation z = (γ ^ a)⁻¹ := by rw [← ha, inv_inv]
  refine ⟨a, b, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos a with h | h
    · exfalso
      apply hz
      rw [← Q.valuation_le_one_iff, hva, h, pow_zero, inv_one]
    · exact h
  · rw [hva, hb, inv_pow, ← pow_mul, ← pow_mul, mul_comm]

end AuxNs1080

theorem AuxNs1080 : auxDef_8467 := by
  intro hE h_step_7988 h_step_2609 hPl h_step_17529 h_step_44704 k K _ _ _ _ h_step_28077 h_step_36822 τ S hD hS
  have h_step_312 := hPl k K h_step_28077
  have h_step_39514 := h_step_17529 k K h_step_28077 h_step_36822
  have h_step_51978 : ∀ Q ∈ S, Q.valuation (τ Q) < 1 := fun Q hQ => ((hD.2 Q (hD.1 Q hQ)).2.2).2 hQ
  have aux_sym_10642 : ∀ Q : ValuationSubring K, Over k Q → Q.valuation (τ Q) ≠ 0 :=
    fun Q hQ => (Valuation.ne_zero_iff _).2 (hD.2 Q hQ).1
  have hgt : ∀ Q ∈ S, ∀ e : ℕ, 0 < e → 1 < (Q.valuation (τ Q) ^ e)⁻¹ := by
    intro Q hQ e he
    have h0 : Q.valuation (τ Q) ^ e ≠ 0 := pow_ne_zero _ (aux_sym_10642 Q (hD.1 Q hQ))
    rw [one_lt_inv₀ (zero_lt_iff.2 h0)]
    exact pow_lt_one₀ zero_le (h_step_51978 Q hQ) he.ne'
  have h_step_47879 : ∀ Q ∈ S, Q ≠ ⊤ := by
    rintro Q hQ rfl
    have h1 : (⊤ : ValuationSubring K).valuation (τ ⊤ ^ 1)⁻¹ ≤ 1 :=
      ((⊤ : ValuationSubring K).valuation_le_one_iff _).2 (ValuationSubring.mem_top _)
    rw [map_inv₀] at h1
    exact absurd h1 (not_le.2 (hgt ⊤ hQ 1 Nat.one_pos |>.trans_eq (by rw [map_pow])))
  have key : ∀ Q, ∃ (z : K) (p t : ℕ), Q ∈ S → 0 < p ∧ z ∉ Q ∧
      (∀ Q', Over k Q' → Q' ≠ Q → z ∈ Q') ∧
      Q.valuation z ^ t = (Q.valuation (τ Q) ^ p)⁻¹ := by
    intro Q
    by_cases hQ : Q ∈ S
    · have h_step_29458 := hD.1 Q hQ
      obtain ⟨h_step_31128, h_step_55097, -⟩ := hD.2 Q h_step_29458
      have := ((h_step_312.2.2.2 Q h_step_29458).1 (h_step_47879 Q hQ)).1
      obtain ⟨z, hz, hz'⟩ := h_step_39514 Q h_step_29458 (h_step_47879 Q hQ)
      obtain ⟨p, t, hp, h⟩ := AuxNs1080.aux_decl_527 Q (τ Q) z h_step_55097 h_step_31128 hz
      exact ⟨z, p, t, fun _ => ⟨hp, hz, fun Q' hO aux_sym_8036 => hz' Q' aux_sym_8036 hO, h⟩⟩
    · exact ⟨0, 0, 0, fun h => (hQ h).elim⟩
  choose z p t h_step_27468 using key
  classical
  set e := ∏ Q ∈ S, p Q with he
  have h_step_1284 : 0 < e := Finset.prod_pos fun Q hQ => (h_step_27468 Q hQ).1
  set n : ValuationSubring K → ℕ := fun Q => e / p Q * t Q with hn
  set y := ∑ Q ∈ S, z Q ^ n Q with hy
  have hyS : ∀ Q ∈ S, Q.valuation y = (Q.valuation (τ Q) ^ e)⁻¹ := by
    intro Q hQ
    obtain ⟨-, -, -, aux_sym_6589⟩ := h_step_27468 Q hQ
    have h_step_45960 : Q.valuation (z Q ^ n Q) = (Q.valuation (τ Q) ^ e)⁻¹ := by
      rw [map_pow]
      show Q.valuation (z Q) ^ (e / p Q * t Q) = _
      rw [mul_comm, pow_mul, aux_sym_6589, inv_pow, ← pow_mul,
        Nat.mul_div_cancel' (Finset.dvd_prod_of_mem p hQ)]
    have h_step_12352 : Q.valuation (∑ Q' ∈ S.erase Q, z Q' ^ n Q') ≤ 1 := by
      rw [Q.valuation_le_one_iff]
      exact sum_mem fun Q' hQ' => pow_mem ((h_step_27468 Q' (Finset.mem_of_mem_erase hQ')).2.2.1 Q
        (hD.1 Q hQ) (Finset.ne_of_mem_erase hQ').symm) _
    rw [hy, ← Finset.add_sum_erase S _ hQ,
      Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt h_step_12352 (h_step_45960 ▸ hgt Q hQ e h_step_1284)), h_step_45960]
  have h_step_33697 : ∀ W : ValuationSubring K, Over k W → W ∉ S → y ∈ W := fun W hW h_step_18403 =>
    sum_mem fun Q hQ => pow_mem ((h_step_27468 Q hQ).2.2.1 W hW fun h => h_step_18403 (h ▸ hQ)) _
  obtain ⟨Q₀, h_step_38679⟩ := hS
  have hyT : Transcendental k y := by
    intro halg
    have hy0 : y ∈ Q₀ := (h_step_312.2.1 y).2 halg Q₀ (hD.1 Q₀ h_step_38679)
    rw [← Q₀.valuation_le_one_iff, hyS Q₀ h_step_38679] at hy0
    exact absurd hy0 (not_le.2 (hgt Q₀ h_step_38679 e h_step_1284))
  have h_step_7422 := (h_step_2609 k K h_step_28077 y hyT).2.2.2.1
  have h_step_52092 : ∀ m, aux_sym_1962 k y m = submodule_aux k τ (e * m) := by
    intro m
    have hiff : ∀ f, f ∈ aux_sym_1962 k y m ↔ ∀ Q, Over k Q → τ Q ^ (e * m) * f ∈ Q := by
      intro f
      rw [h_step_7422]
      refine forall_congr' fun W => imp_congr_right fun hW => ?_
      rw [← W.valuation_le_one_iff, map_mul, map_pow]
      by_cases h_step_18403 : W ∈ S
      · rw [hyS W h_step_18403, max_eq_right (hgt W h_step_18403 e h_step_1284).le, inv_pow, ← pow_mul]
        have hpos : 0 < W.valuation (τ W) ^ (e * m) := zero_lt_iff.2 (pow_ne_zero _ (aux_sym_10642 W hW))
        rw [show (W.valuation (τ W) ^ (e * m))⁻¹ = (W.valuation (τ W) ^ (e * m))⁻¹ * 1 from
          (mul_one _).symm, le_inv_mul_iff₀ hpos]
      · have hle : W.valuation y ≤ 1 := (W.valuation_le_one_iff _).2 (h_step_33697 W hW h_step_18403)
        have hτ1 : W.valuation (τ W) = 1 := by
          obtain ⟨-, aux_sym_8195, h_step_55543⟩ := hD.2 W hW
          exact le_antisymm ((W.valuation_le_one_iff _).2 aux_sym_8195)
            (not_lt.1 fun h => h_step_18403 (h_step_55543.1 h))
        rw [max_eq_left hle, hτ1, one_pow, one_pow, one_mul]
    apply le_antisymm
    · intro f hf
      exact Submodule.subset_span ((hiff f).1 hf)
    · rw [submodule_aux, Submodule.span_le]
      intro f hf
      exact (hiff f).2 hf
  obtain ⟨c₁, hc₁⟩ := h_step_44704 k K h_step_28077
  have hfin := (h_step_7988 k K h_step_28077).1 y hyT
  obtain ⟨c₂, hc₂⟩ := hE.slope k K y hyT hfin
  refine ⟨e, y, h_step_1284, hyT, ?_, h_step_52092⟩
  by_contra hlt
  rw [not_le] at hlt
  set N := Module.finrank (IntermediateField.adjoin k {y}) K
  set D := ∑ Q ∈ S, aux_sym_5593 k Q (τ Q)
  set m := c₁ + c₂.toNat + 1 with hm
  have hA := (abs_le.1 (hc₂ m)).1
  have hB := (hc₁ τ S (e * m) hD).2
  rw [← h_step_52092 m] at hB
  have hC : (e * D + 1 : ℤ) ≤ N := by exact_mod_cast hlt
  have hB' : (Module.finrank k (aux_sym_1962 k y m) : ℤ) ≤ c₁ + (e * m : ℕ) * D := by
    exact_mod_cast hB
  have hc : c₂ ≤ (c₂.toNat : ℤ) := Int.self_le_toNat c₂
  have hm' : (m : ℤ) = c₁ + c₂.toNat + 1 := by rw [hm]; push_cast; ring
  have hmN : (m : ℤ) * (e * D + 1) ≤ m * N := mul_le_mul_of_nonneg_left hC (by positivity)
  push_cast at hB' hA
  nlinarith

end aux_sym_5167.AuxNs2369
