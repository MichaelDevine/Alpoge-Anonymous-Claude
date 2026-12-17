module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank17
public import Proofs.NumberField.NumberFieldPlacePolyEq2

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open aux_sym_4157 AuxNs3019 IsDedekindDomain NumberField Real Module
open scoped Classical

namespace AuxNs4640

private lemma aux_sym_5099 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (n : 𝓞 F)

private lemma eq_of_number_field_lem_18 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (p : F) = 1 := by
  have aux_sym_10106 := aux_sym_5099 v 6
  have hp := aux_sym_5099 v p
  rw [Nat.cast_mul, map_mul] at h
  refine le_antisymm hp ?_
  calc (1 : _) = v.valuation F ((6 : ℕ) : F) * v.valuation F (p : F) := h.symm
    _ ≤ 1 * v.valuation F (p : F) := mul_le_mul' aux_sym_10106 le_rfl
    _ = v.valuation F (p : F) := one_mul _

private lemma eq_of_number_field_lem_26 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (6 : F) = 1 := by
  have aux_sym_10106 := aux_sym_5099 v 6
  have hp := aux_sym_5099 v p
  rw [Nat.cast_mul, map_mul] at h
  refine le_antisymm (by simpa using aux_sym_10106) ?_
  calc (1 : _) = v.valuation F ((6 : ℕ) : F) * v.valuation F (p : F) := h.symm
    _ ≤ v.valuation F ((6 : ℕ) : F) * 1 := mul_le_mul' le_rfl hp
    _ = v.valuation F (6 : F) := by simp

private lemma eq_of_number_field_lem_33 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (aux_sym_6589 : w.asIdeal.under (𝓞 F) = v.asIdeal) (n : ℕ) (hw : w.valuation L (n : L) = 1) :
    v.valuation F (n : F) = 1 := by
  by_contra h
  have hlt : v.valuation F ((n : 𝓞 F) : F) < 1 :=
    lt_of_le_of_ne (v.valuation_le_one _) (by simpa using h)
  rw [v.valuation_lt_one_iff_mem, ← aux_sym_6589, Ideal.under_def, Ideal.mem_comap, map_natCast] at hlt
  have hw' := (w.valuation_lt_one_iff_mem (K := L) _).2 hlt
  simp [hw] at hw'

private def auxDef_396 (m : ℕ) : ℕ := 2 ^ m

private lemma aux_le_lem_9770 (m : ℕ) (h : 5 ≤ m) : 20 ≤ auxDef_396 m :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private lemma aux_le_lem_10213 {p : ℕ} (hp : auxDef_5059 ≤ p) : 20 ≤ p :=
  (aux_le_lem_9770 (2 ^ 160) (by norm_num)).trans hp

private lemma aux_eq_zero_lem_1512 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F)
    (h : v.valuation F x = 1) : aux_sym_7900 v x = 0 := by
  simp [aux_sym_7900, h]

end AuxNs4640

open AuxNs4640 in
theorem aux_lem_3400 : AuxNs4640 := by
  intro h_step_55392 h_step_12883 h_step_26262 hAlg h_step_8254 h_step_27543 h_step_24441 hNO F _ _ W p hΔ hp h_step_16030 aux_sym_8921 hN
  have := Fact.mk hp
  have h_step_41701 : 20 ≤ p := aux_le_lem_10213 h_step_16030
  obtain ⟨h_step_52772, aux_sym_2075⟩ := hNO F W p hΔ hp h_step_41701 hN
  rcases h_step_24441 F W p hΔ hp h_step_16030 aux_sym_8921 hN with h_step_41736 | aux_sym_1515
  · exact Or.inl h_step_41736
  right
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by norm_num)
    omega
  set k := if p % 3 = 2 then 2 else 10 with hk
  have h_step_23066 : p % 3 ≠ 2 → k = 10 := fun h => by simp [hk, h]
  have h_step_10240 : k = 2 ∨ k = 10 ∧ ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 →
      0 ≤ aux_sym_7900 v (aux_sym_4971 W) → (3 : ℤ) ∣ aux_sym_7900 v W.Δ := by
    by_cases h2 : p % 3 = 2
    · exact Or.inl (by simp [hk, h2])
    · refine Or.inr ⟨h_step_23066 h2, fun v aux_sym_6589 hj => aux_sym_2075 (by omega) v (by simpa using aux_sym_6589) hj⟩
  refine h_step_27543 F W p k hΔ (by omega) h_step_10240 h_step_52772 ?_
  obtain ⟨L, _, _, _, y, hcyc, hy, aux_sym_8976, aux_sym_10764⟩ := aux_sym_1515
  set j := algebraMap F L (aux_sym_4971 W) with h_step_49728
  set φ := y ^ 24 / algebraMap F L W.Δ ^ (2 * k) with h_step_6776
  have h_step_39509 : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).2 hΔ
  have hφ : φ ≠ 0 := div_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ h_step_39509)
  have hunr : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F ((6 * p : ℕ) : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1 :=
    fun v w aux_sym_6589 aux_sym_10106 => h_step_26262 F L p hcyc v w aux_sym_6589 (eq_of_number_field_lem_18 v p aux_sym_10106)
  have h_step_316 : j = algebraMap F L W.c₄ ^ 3 / algebraMap F L W.Δ := by
    simp [h_step_49728, aux_sym_4971, map_div₀, map_pow]
  have hrel : 1728 * algebraMap F L W.Δ = algebraMap F L W.c₄ ^ 3 - algebraMap F L W.c₆ ^ 2 := by
    have := congrArg (algebraMap F L) W.c_relation
    simpa [map_sub, map_mul, map_pow, map_ofNat] using this
  have h_step_26621 : ∀ w, 3 * min 0 (aux_sym_7900 w j) - 144 * aux_sym_7900 w (p : L) +
      (numberFieldDef_29 (6 * p) k j w : ℤ) ≤ aux_sym_7900 w φ := by
    intro w
    by_cases hg : numberFieldDef_29 (6 * p) k j w = 0
    · simpa [hg] using aux_sym_8976 w
    unfold numberFieldDef_29 at hg ⊢
    split_ifs at hg ⊢ with hc
    · obtain ⟨h_step_14477, hj0⟩ := hc
      have h_step_38512 : aux_sym_7900 w (p : L) = 0 := aux_eq_zero_lem_1512 w _ (eq_of_number_field_lem_18 w p h_step_14477)
      have aux_sym_2099 : min 0 (aux_sym_7900 w j) = 0 := min_eq_left hj0
      have h_step_1004 : 0 ≤ aux_sym_7900 w φ := by simpa [aux_sym_2099, h_step_38512] using aux_sym_8976 w
      have h_step_20801 : k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ aux_sym_7900 w (algebraMap F L W.Δ) := by
        by_cases h2 : p % 3 = 2
        · exact Or.inl (by simp [hk, h2])
        refine Or.inr ⟨h_step_23066 h2, ?_⟩
        obtain ⟨v, aux_sym_6589⟩ := (hAlg F L).1 w
        have h_step_30948 : v.valuation F ((6 * p : ℕ) : F) = 1 := eq_of_number_field_lem_33 v w aux_sym_6589 _ h_step_14477
        have he := hunr v w aux_sym_6589 h_step_30948
        have h_step_9721 : 0 ≤ aux_sym_7900 v (aux_sym_4971 W) := by
          have := (hAlg F L).2 v w (aux_sym_4971 W) aux_sym_6589
          rw [he, Nat.cast_one, one_mul] at this
          rw [← this]; exact hj0
        have h_step_39194 := (hAlg F L).2 v w W.Δ aux_sym_6589
        rw [he, Nat.cast_one, one_mul] at h_step_39194
        rw [h_step_39194]
        exact aux_sym_2075 (by omega) v (by simpa using h_step_30948) h_step_9721
      have := h_step_12883 L w (algebraMap F L W.c₄) (algebraMap F L W.c₆) (algebraMap F L W.Δ) y k hrel h_step_39509 hy
        (eq_of_number_field_lem_26 w p h_step_14477) (h_step_316 ▸ hj0) h_step_20801 h_step_1004
      rw [aux_sym_2099, h_step_38512, h_step_316]
      simpa using this
    · simp at hg
  have h_step_27145 := h_step_55392 L φ j p (numberFieldDef_29 (6 * p) k j) hφ (by omega) h_step_26621 aux_sym_10764
  have hdesc := h_step_8254 F L (aux_sym_4971 W) (6 * p) k hunr
  rw [h_step_49728, alg_hom_eq_of_number_field_lem_2] at h_step_27145
  exact le_trans hdesc h_step_27145

end aux_sym_5167.AuxNs105.aux_sym_66
