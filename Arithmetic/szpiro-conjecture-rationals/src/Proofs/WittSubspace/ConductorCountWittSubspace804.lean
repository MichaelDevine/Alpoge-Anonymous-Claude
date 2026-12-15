module

public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782 WeierstrassCurve

private theorem witt_subspace_prop_lem_804 {n A B A' B' : ℤ} (hA : A ≡ A' [ZMOD n])
    (hB : B ≡ B' [ZMOD n]) : wittSubspaceDef_222 A B ≡ wittSubspaceDef_222 A' B' [ZMOD n] :=
  ((hA.pow 3).mul_left 4).add ((hB.pow 2).mul_left 27)

private theorem padic_val_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] {a b : ℤ} {M : ℕ} (ha : a ≠ 0)
    (h : a ≡ b [ZMOD (p : ℤ) ^ M]) (hM : padicValInt p a < M) :
    b ≠ 0 ∧ padicValInt p b = padicValInt p a := by
  set k := padicValInt p a
  have hdiff : (p : ℤ) ^ (k + 1) ∣ b - a := (pow_dvd_pow _ hM).trans h.dvd
  have ha' : ¬ (p : ℤ) ^ (k + 1) ∣ a := fun hka => by
    rcases (padicValInt_dvd_iff _ _).1 hka with h0 | hle
    exacts [ha h0, by omega]
  have hb : (p : ℤ) ^ k ∣ b := by
    rw [show b = a + (b - a) by ring]
    exact (padicValInt_dvd a).add ((pow_dvd_pow _ k.le_succ).trans hdiff)
  have hb' : ¬ (p : ℤ) ^ (k + 1) ∣ b := fun abs_eq_lem_1206 => ha' <| by
    rw [show a = b - (b - a) by ring]
    exact abs_eq_lem_1206.sub hdiff
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    rintro rfl
    exact hb' (dvd_zero _)
  rw [padicValInt_dvd_iff] at hb hb'
  exact ⟨polynomial_rings_eq_lem_496, by omega⟩

private theorem artin_galois_ne_zero_lem_8 {p : ℕ} [Fact p.Prime] (a : ℤ) :
    (a : ℤ_[p]).valuation = padicValInt p a := by
  have h := Padic.valuation_intCast (p := p) a
  rw [← PadicInt.coe_intCast, PadicInt.valuation_coe] at h
  exact_mod_cast h

private theorem val_le_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0) {n : ℕ}
    (h : (p : ℤ_[p]) ^ n ∣ x) : n ≤ x.valuation :=
  (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)

private theorem padic_val_le_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) {D : ℤ}
    (hD : D ≠ 0) : padicValInt p (16 * D) ≤ padicValInt p D + 4 := by
  rw [padicValInt.mul (by norm_num) hD]
  have h : ¬ (p : ℤ) ^ 5 ∣ 16 := by
    rcases hp with rfl | rfl <;> norm_num
  rw [padicValInt_dvd_iff] at h
  omega

private theorem witt_subspace_ne_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3)
    {c : ℤ_[p]} (h : 48 * (p : ℤ_[p]) ^ 4 ∣ c) :
    (p : ℤ_[p]) ^ 7 ∣ c ∨ (p ≠ 2 ∧ (p : ℤ_[p]) ^ 3 ∣ c) := by
  rcases hp with rfl | rfl
  · exact Or.inl ((Dvd.intro 6 (by push_cast; ring)).trans h)
  · exact Or.inr ⟨by norm_num, (Dvd.intro 144 (by push_cast; ring)).trans h⟩

private theorem witt_subspace_subset_of_prime_lem (h_le_hyp_6798 : IsPadicValPrimeValNeZeroPred2) (h_step_hyp_15638 : IsPrimeValNeZeroPred6)
    (hSB : IsPrimeNePred10) {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) {A B A' B' : ℤ}
    (hD : wittSubspaceDef_222 A B ≠ 0) (hD' : wittSubspaceDef_222 A' B' ≠ 0)
    (hk : padicValDef p A' B' = padicValDef p A B)
    (hA : A ≡ A' [ZMOD (p : ℤ) ^ (6 * (padicValDef p A B + 2))])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ (6 * (padicValDef p A B + 2))]) :
    oggValues ((abelianHeightsDef_798 A B).baseChange ℚ_[p]) ⊆
      oggValues ((abelianHeightsDef_798 A' B').baseChange ℚ_[p]) := by
  rintro f ⟨W, κ, hW, hκ, hf⟩
  obtain ⟨hΔ, hc₄, h_step_hyp_61920⟩ := h_le_hyp_6798 p A B W hD hW
  have h_norm_lt_hyp_22 : padicValInt p (16 * wittSubspaceDef_222 A B) ≤ padicValDef p A B + 4 :=
    padic_val_le_of_prime_lem_2 hp hD
  obtain ⟨T, h_abs_le_hyp_42, h_eq_hyp_5220, h_mem_hyp_2734⟩ : ∃ T, 7 ≤ T ∧ (∀ n, κ = .val_fld_2836 n → n + 5 ≤ T) ∧
      (T = 7 ∨ T ≤ padicValDef p A B + 3) := by
    cases κ with
    | val_fld_2836 n =>
      by_cases hn : n ≤ 2
      · exact ⟨7, le_rfl, fun m hm => (by cases hm; omega), Or.inl rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨hdvd, h7, h3⟩ := hSB p W (m + 1) (by omega) hκ.1
      have hle : m + 1 + 6 ≤ W.Δ.valuation := val_le_of_prime_lem_8 hΔ hdvd
      have core_arithmetic_eq_lem_15176 : W.Δ.valuation ≤ padicValInt p (16 * wittSubspaceDef_222 A B) := by
        by_contra hlt
        rcases witt_subspace_ne_of_prime_lem_6 hp (hc₄ (by omega)) with h | ⟨h2, h⟩
        exacts [h7 h, h3 h2 h]
      exact ⟨m + 1 + 5, by omega, fun j hj => (by cases hj; omega), Or.inr (by omega)⟩
    | _ => exact ⟨7, le_rfl, fun _ h => (by cases h), Or.inl rfl⟩
  obtain ⟨W', hW', h₁, h₂, h₃, h₄, h₆, h_step_hyp_42252⟩ :=
    h_step_hyp_61920 A' B' _ T hA hB (by omega) (by omega)
  have hd : (wittSubspaceDef_222 A B : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.2 hD
  have hd' : (wittSubspaceDef_222 A' B' : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.2 hD'
  have h_step_hyp_55418 : W'.Δ ≠ 0 := fun h0 => mul_ne_zero hΔ hd' (by rw [← h_step_hyp_42252, h0, zero_mul])
  have zmodDef_48 : W'.Δ.valuation = W.Δ.valuation := by
    have h := congrArg PadicInt.valuation h_step_hyp_42252
    rw [PadicInt.valuation_mul h_step_hyp_55418 hd, PadicInt.valuation_mul hΔ hd', artin_galois_ne_zero_lem_8,
      artin_galois_ne_zero_lem_8] at h
    have hk' : padicValInt p (wittSubspaceDef_222 A' B') = padicValInt p (wittSubspaceDef_222 A B) := hk
    omega
  exact ⟨W', κ, hW', h_step_hyp_15638 p W W' κ T h_abs_le_hyp_42 h_eq_hyp_5220 h₁ h₂ h₃ h₄ h₆ h_step_hyp_55418 zmodDef_48 hΔ hκ, zmodDef_48 ▸ hf⟩

theorem prime_eq_lem_192 : IsWittSubspaceEqPred816 := by
  intro h_le_hyp_6798 h_step_hyp_15638 hSB p hp A B A' B' hD hA hB
  have hprime : p.Prime := by
    rcases hp with rfl | rfl <;> norm_num
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hD', hk⟩ := padic_val_ne_zero_of_prime_lem hD (witt_subspace_prop_lem_804 hA hB)
    (show padicValDef p A B < _ by omega)
  simp only [primeDef_272, hprime, ↓reduceDIte, conductorExponent]
  congr 1
  refine (witt_subspace_subset_of_prime_lem h_le_hyp_6798 h_step_hyp_15638 hSB hp hD hD' hk hA hB).antisymm
    (witt_subspace_subset_of_prime_lem h_le_hyp_6798 h_step_hyp_15638 hSB hp hD' hD hk.symm ?_ ?_)
  · rw [show padicValDef p A' B' = padicValDef p A B from hk]
    exact hA.symm
  · rw [show padicValDef p A' B' = padicValDef p A B from hk]
    exact hB.symm

end Corollaries.ConductorCount
