module
public import Proofs.Prime.PrimeFinsetCard4

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509

private lemma aux_iff_lem_1799 {p m n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ) ^ m])
    (hn : n ≤ m) : (p : ℤ) ^ n ∣ a ↔ (p : ℤ) ^ n ∣ b := by
  have hd : (p : ℤ) ^ n ∣ b - a := (pow_dvd_pow _ hn).trans h.dvd
  exact ⟨fun ha => by simpa using dvd_add ha hd, fun hb => by simpa using dvd_sub hb hd⟩

private lemma aux_iff_lem_1386 {p m : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ) ^ m]) (hm : 1 ≤ m) :
    (p : ℤ) ∣ a ↔ (p : ℤ) ∣ b := by
  simpa using aux_iff_lem_1799 h hm

private lemma aux_lem_26661 {m A B A' B' : ℤ} (hA : A ≡ A' [ZMOD m]) (hB : B ≡ B' [ZMOD m]) :
    aux_sym_2112 A B ≡ aux_sym_2112 A' B' [ZMOD m] := by
  unfold aux_sym_2112
  exact ((hA.pow 3).mul_left 4).add ((hB.pow 2).mul_left 27)

private lemma ne_zero_of_prime_lem_15 {p m : ℕ} [Fact p.Prime] {D D' : ℤ}
    (h : D ≡ D' [ZMOD (p : ℤ) ^ m]) (hD : D ≠ 0) (hm : padicValInt p D < m) :
    D' ≠ 0 ∧ padicValInt p D' = padicValInt p D := by
  have hk := (aux_iff_lem_1799 h hm.le).1 ((padicValInt_dvd_iff _ _).2 (Or.inr le_rfl))
  have aux_sym_6640 : ¬ (p : ℤ) ^ (padicValInt p D + 1) ∣ D' := by
    rw [← aux_iff_lem_1799 h hm, padicValInt_dvd_iff]
    omega
  have hD' : D' ≠ 0 := by
    rintro rfl
    exact aux_sym_6640 (dvd_zero _)
  rw [padicValInt_dvd_iff] at hk aux_sym_6640
  exact ⟨hD', le_antisymm (by omega) (hk.resolve_left hD')⟩

variable {p m : ℕ} {A B A' B' : ℤ}

private lemma aux_iff_lem_1926 (hm : 2 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : auxDef_9249 p A B ↔ auxDef_9249 p A' B' := by
  unfold auxDef_9249
  rw [aux_iff_lem_1799 (aux_lem_26661 hA hB) hm, aux_iff_lem_1386 hA (by omega),
    aux_iff_lem_1799 hB hm]

private lemma aux_iff_lem_410 (hm : 6 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : aux_sym_5260 p A B ↔ aux_sym_5260 p A' B' := by
  unfold aux_sym_5260
  rw [aux_iff_lem_1799 hA (by omega), aux_iff_lem_1799 hB hm]

private lemma aux_eq_lem_6984 (hm : 1 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : auxDef_1166 p A B = auxDef_1166 p A' B' := by
  unfold auxDef_1166
  simp only [aux_iff_lem_1386 (aux_lem_26661 hA hB) hm, aux_iff_lem_1386 hA hm]

private lemma aux_le_lem_5908 : auxDef_1166 p A B ≤ 2 := by
  unfold auxDef_1166
  split_ifs <;> omega

private lemma ne_zero_of_prime_lem_19 {e : ℕ} [Fact p.Prime] (he : 2 ≤ e)
    (hA : A ≡ A' [ZMOD (p : ℤ) ^ (6 * e)]) (hB : B ≡ B' [ZMOD (p : ℤ) ^ (6 * e)])
    (h : aux_sym_2112 A B ≠ 0 ∧ auxDef_9249 p A B ∧ aux_sym_5260 p A B ∧ auxDef_9711 p A B + 2 = e) :
    aux_sym_2112 A' B' ≠ 0 ∧ auxDef_9249 p A' B' ∧ aux_sym_5260 p A' B' ∧
      auxDef_9711 p A' B' + 2 = e := by
  obtain ⟨hD, hs, hr, hi⟩ := h
  have hT := aux_eq_lem_6984 (by omega) hA hB
  have hle : auxDef_1166 p A B ≤ 2 := aux_le_lem_5908
  unfold auxDef_9711 at hi ⊢
  have aux_sym_6589 : auxDef_13015 p A B < 6 * e := by omega
  obtain ⟨hD', hv'⟩ := ne_zero_of_prime_lem_15 (aux_lem_26661 hA hB) hD aux_sym_6589
  have hv'' : auxDef_13015 p A' B' = auxDef_13015 p A B := hv'
  refine ⟨hD', (aux_iff_lem_1926 (by omega) hA hB).1 hs,
    (aux_iff_lem_410 (by omega) hA hB).1 hr, ?_⟩
  rw [hv'', ← hT]
  exact hi

theorem aux_lem_7555 : primeDef_65 := by
  intro f hf p hp e A B A' B' hA hB
  have := Fact.mk hp
  obtain he | he := Nat.lt_or_ge e 2
  · refine ⟨?_, fun _ => by simp [aux_sym_1667, he]⟩
    interval_cases e
    · simp [aux_sym_10987]
    · have hs := aux_iff_lem_1926 (by norm_num) hA hB
      by_cases h : auxDef_9249 p A B
      · simp [aux_sym_10987, h, hs.1 h]
      · simp [aux_sym_10987, h, mt hs.2 h]
  have h0 : e ≠ 0 := by omega
  have h1 : e ≠ 1 := by omega
  have hiff : (aux_sym_2112 A B ≠ 0 ∧ auxDef_9249 p A B ∧ aux_sym_5260 p A B ∧
      auxDef_9711 p A B + 2 = e) ↔ (aux_sym_2112 A' B' ≠ 0 ∧ auxDef_9249 p A' B' ∧
      aux_sym_5260 p A' B' ∧ auxDef_9711 p A' B' + 2 = e) :=
    ⟨ne_zero_of_prime_lem_19 he hA hB, ne_zero_of_prime_lem_19 he hA.symm hB.symm⟩
  have h_step_56076 : aux_sym_10987 p e A B = aux_sym_10987 p e A' B' := by
    simp only [aux_sym_10987, h0, h1, ↓reduceIte]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hiff.1 h₁) h₂
    · exact absurd (hiff.2 h₂) h₁
    · rfl
  refine ⟨h_step_56076, fun aux_sym_8036 => ?_⟩
  have hc : aux_sym_2112 A B ≠ 0 ∧ auxDef_9249 p A B ∧ aux_sym_5260 p A B ∧
      auxDef_9711 p A B + 2 = e := by
    by_contra hc
    exact aux_sym_8036 (by simp only [aux_sym_10987, h0, h1, ↓reduceIte, hc])
  by_cases aux_sym_8215 : p < 5
  · have h_step_13305 : p = 2 ∨ p = 3 := by
      interval_cases p <;> simp_all (config := {decide := true})
    have hT : auxDef_1166 p A B = 0 := by simp [auxDef_1166, aux_sym_8215]
    have aux_sym_3024 : 6 * (auxDef_13015 p A B + 2) = 6 * e := by
      have := hc.2.2.2
      unfold auxDef_9711 at this
      omega
    have hfeq := hf p h_step_13305 A B A' B' hc.1 (aux_sym_3024 ▸ hA) (aux_sym_3024 ▸ hB)
    simp only [aux_sym_1667, hfeq]
  · simp [aux_sym_1667, aux_sym_8215]

end AuxNs3019.AuxNs531
