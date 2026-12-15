module
public import Proofs.CoreArithmetic.ConductorCountPrimeIffPred20

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782

private lemma witt_subspace_iff_lem_116 {p m n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ) ^ m])
    (hn : n ≤ m) : (p : ℤ) ^ n ∣ a ↔ (p : ℤ) ^ n ∣ b := by
  have hd : (p : ℤ) ^ n ∣ b - a := (pow_dvd_pow _ hn).trans h.dvd
  exact ⟨fun ha => by simpa using dvd_add ha hd, fun hb => by simpa using dvd_sub hb hd⟩

private lemma witt_subspace_iff_lem_92 {p m : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ) ^ m]) (hm : 1 ≤ m) :
    (p : ℤ) ∣ a ↔ (p : ℤ) ∣ b := by
  simpa using witt_subspace_iff_lem_116 h hm

private lemma witt_subspace_prop_lem_804 {m A B A' B' : ℤ} (hA : A ≡ A' [ZMOD m]) (hB : B ≡ B' [ZMOD m]) :
    wittSubspaceDef_222 A B ≡ wittSubspaceDef_222 A' B' [ZMOD m] := by
  unfold wittSubspaceDef_222
  exact ((hA.pow 3).mul_left 4).add ((hB.pow 2).mul_left 27)

private lemma padic_val_ne_zero_of_prime_lem {p m : ℕ} [Fact p.Prime] {D D' : ℤ}
    (h : D ≡ D' [ZMOD (p : ℤ) ^ m]) (hD : D ≠ 0) (hm : padicValInt p D < m) :
    D' ≠ 0 ∧ padicValInt p D' = padicValInt p D := by
  have hk := (witt_subspace_iff_lem_116 h hm.le).1 ((padicValInt_dvd_iff _ _).2 (Or.inr le_rfl))
  have schemes_curves_mem_lem_272 : ¬ (p : ℤ) ^ (padicValInt p D + 1) ∣ D' := by
    rw [← witt_subspace_iff_lem_116 h hm, padicValInt_dvd_iff]
    omega
  have hD' : D' ≠ 0 := by
    rintro rfl
    exact schemes_curves_mem_lem_272 (dvd_zero _)
  rw [padicValInt_dvd_iff] at hk schemes_curves_mem_lem_272
  exact ⟨hD', le_antisymm (by omega) (hk.resolve_left hD')⟩

variable {p m : ℕ} {A B A' B' : ℤ}

private lemma witt_subspace_iff_lem_122 (hm : 2 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : IsWittSubspaceLtPred32 p A B ↔ IsWittSubspaceLtPred32 p A' B' := by
  unfold IsWittSubspaceLtPred32
  rw [witt_subspace_iff_lem_116 (witt_subspace_prop_lem_804 hA hB) hm, witt_subspace_iff_lem_92 hA (by omega),
    witt_subspace_iff_lem_116 hB hm]

private lemma witt_subspace_iff_lem_26 (hm : 6 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : IsWittSubspaceDvdPred2 p A B ↔ IsWittSubspaceDvdPred2 p A' B' := by
  unfold IsWittSubspaceDvdPred2
  rw [witt_subspace_iff_lem_116 hA (by omega), witt_subspace_iff_lem_116 hB hm]

private lemma witt_subspace_eq_lem_1484 (hm : 1 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : IsWittSubspaceLtPred6 p A B = IsWittSubspaceLtPred6 p A' B' := by
  unfold IsWittSubspaceLtPred6
  simp only [witt_subspace_iff_lem_92 (witt_subspace_prop_lem_804 hA hB) hm, witt_subspace_iff_lem_92 hA hm]

private lemma prime_ne_zero_lem_32 : IsWittSubspaceLtPred6 p A B ≤ 2 := by
  unfold IsWittSubspaceLtPred6
  split_ifs <;> omega

private lemma witt_subspace_ne_zero_of_prime_lem {e : ℕ} [Fact p.Prime] (he : 2 ≤ e)
    (hA : A ≡ A' [ZMOD (p : ℤ) ^ (6 * e)]) (hB : B ≡ B' [ZMOD (p : ℤ) ^ (6 * e)])
    (h : wittSubspaceDef_222 A B ≠ 0 ∧ IsWittSubspaceLtPred32 p A B ∧ IsWittSubspaceDvdPred2 p A B ∧ wittSubspaceDef_744 p A B + 2 = e) :
    wittSubspaceDef_222 A' B' ≠ 0 ∧ IsWittSubspaceLtPred32 p A' B' ∧ IsWittSubspaceDvdPred2 p A' B' ∧
      wittSubspaceDef_744 p A' B' + 2 = e := by
  obtain ⟨hD, hs, hr, hi⟩ := h
  have hT := witt_subspace_eq_lem_1484 (by omega) hA hB
  have hle : IsWittSubspaceLtPred6 p A B ≤ 2 := prime_ne_zero_lem_32
  unfold wittSubspaceDef_744 at hi ⊢
  have core_arithmetic_eq_lem_15176 : padicValDef p A B < 6 * e := by omega
  obtain ⟨hD', hv'⟩ := padic_val_ne_zero_of_prime_lem (witt_subspace_prop_lem_804 hA hB) hD core_arithmetic_eq_lem_15176
  have hv'' : padicValDef p A' B' = padicValDef p A B := hv'
  refine ⟨hD', (witt_subspace_iff_lem_122 (by omega) hA hB).1 hs,
    (witt_subspace_iff_lem_26 (by omega) hA hB).1 hr, ?_⟩
  rw [hv'', ← hT]
  exact hi

theorem witt_subspace_eq_lem_796 : IsPrimeNeZeroPred10 := by
  intro f hf p hp e A B A' B' hA hB
  have := Fact.mk hp
  obtain he | he := Nat.lt_or_ge e 2
  · refine ⟨?_, fun _ => by simp [IsWittSubspaceLtPred12, he]⟩
    interval_cases e
    · simp [wittSubspaceDef_1056]
    · have hs := witt_subspace_iff_lem_122 (by norm_num) hA hB
      by_cases h : IsWittSubspaceLtPred32 p A B
      · simp [wittSubspaceDef_1056, h, hs.1 h]
      · simp [wittSubspaceDef_1056, h, mt hs.2 h]
  have h0 : e ≠ 0 := by omega
  have h1 : e ≠ 1 := by omega
  have hiff : (wittSubspaceDef_222 A B ≠ 0 ∧ IsWittSubspaceLtPred32 p A B ∧ IsWittSubspaceDvdPred2 p A B ∧
      wittSubspaceDef_744 p A B + 2 = e) ↔ (wittSubspaceDef_222 A' B' ≠ 0 ∧ IsWittSubspaceLtPred32 p A' B' ∧
      IsWittSubspaceDvdPred2 p A' B' ∧ wittSubspaceDef_744 p A' B' + 2 = e) :=
    ⟨witt_subspace_ne_zero_of_prime_lem he hA hB, witt_subspace_ne_zero_of_prime_lem he hA.symm hB.symm⟩
  have h_step_hyp_63322 : wittSubspaceDef_1056 p e A B = wittSubspaceDef_1056 p e A' B' := by
    simp only [wittSubspaceDef_1056, h0, h1, ↓reduceIte]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hiff.1 h₁) h₂
    · exact absurd (hiff.2 h₂) h₁
    · rfl
  refine ⟨h_step_hyp_63322, fun coeff_ne_zero_of_val_lem => ?_⟩
  have hc : wittSubspaceDef_222 A B ≠ 0 ∧ IsWittSubspaceLtPred32 p A B ∧ IsWittSubspaceDvdPred2 p A B ∧
      wittSubspaceDef_744 p A B + 2 = e := by
    by_contra hc
    exact coeff_ne_zero_of_val_lem (by simp only [wittSubspaceDef_1056, h0, h1, ↓reduceIte, hc])
  by_cases prop_fld_1748 : p < 5
  · have h_step_hyp_15068 : p = 2 ∨ p = 3 := by
      interval_cases p <;> simp_all (config := {decide := true})
    have hT : IsWittSubspaceLtPred6 p A B = 0 := by simp [IsWittSubspaceLtPred6, prop_fld_1748]
    have absDef_164 : 6 * (padicValDef p A B + 2) = 6 * e := by
      have := hc.2.2.2
      unfold wittSubspaceDef_744 at this
      omega
    have hfeq := hf p h_step_hyp_15068 A B A' B' hc.1 (absDef_164 ▸ hA) (absDef_164 ▸ hB)
    simp only [IsWittSubspaceLtPred12, hfeq]
  · simp [IsWittSubspaceLtPred12, prop_fld_1748]

end Corollaries.ConductorCount
