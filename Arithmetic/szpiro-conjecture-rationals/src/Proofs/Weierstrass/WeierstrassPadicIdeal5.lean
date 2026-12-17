module

public import Proofs.Weierstrass.WeierstrassPrime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509 WeierstrassCurve

private theorem aux_lem_26661 {n A B A' B' : ℤ} (hA : A ≡ A' [ZMOD n])
    (hB : B ≡ B' [ZMOD n]) : aux_sym_2112 A B ≡ aux_sym_2112 A' B' [ZMOD n] :=
  ((hA.pow 3).mul_left 4).add ((hB.pow 2).mul_left 27)

private theorem ne_zero_of_prime_lem_15 {p : ℕ} [Fact p.Prime] {a b : ℤ} {M : ℕ} (ha : a ≠ 0)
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
  have hb' : ¬ (p : ℤ) ^ (k + 1) ∣ b := fun aux_sym_8713 => ha' <| by
    rw [show a = b - (b - a) by ring]
    exact aux_sym_8713.sub hdiff
  have aux_sym_989 : b ≠ 0 := by
    rintro rfl
    exact hb' (dvd_zero _)
  rw [padicValInt_dvd_iff] at hb hb'
  exact ⟨aux_sym_989, by omega⟩

private theorem aux_eq_lem_151 {p : ℕ} [Fact p.Prime] (a : ℤ) :
    (a : ℤ_[p]).valuation = padicValInt p a := by
  have h := Padic.valuation_intCast (p := p) a
  rw [← PadicInt.coe_intCast, PadicInt.valuation_coe] at h
  exact_mod_cast h

private theorem le_of_prime_lem_55 {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0) {n : ℕ}
    (h : (p : ℤ_[p]) ^ n ∣ x) : n ≤ x.valuation :=
  (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)

private theorem le_of_prime_lem_9 {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) {D : ℤ}
    (hD : D ≠ 0) : padicValInt p (16 * D) ≤ padicValInt p D + 4 := by
  rw [padicValInt.mul (by norm_num) hD]
  have h : ¬ (p : ℤ) ^ 5 ∣ 16 := by
    rcases hp with rfl | rfl <;> norm_num
  rw [padicValInt_dvd_iff] at h
  omega

private theorem aux_sym_9679 {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3)
    {c : ℤ_[p]} (h : 48 * (p : ℤ_[p]) ^ 4 ∣ c) :
    (p : ℤ_[p]) ^ 7 ∣ c ∨ (p ≠ 2 ∧ (p : ℤ_[p]) ^ 3 ∣ c) := by
  rcases hp with rfl | rfl
  · exact Or.inl ((Dvd.intro 6 (by push_cast; ring)).trans h)
  · exact Or.inr ⟨by norm_num, (Dvd.intro 144 (by push_cast; ring)).trans h⟩

private theorem subset_of_prime_lem (h_step_24403 : weierstrassPrimeDef_44) (h_step_13802 : weierstrassPrimeDef_34)
    (hSB : weierstrassPrimeDef_48) {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) {A B A' B' : ℤ}
    (hD : aux_sym_2112 A B ≠ 0) (hD' : aux_sym_2112 A' B' ≠ 0)
    (hk : auxDef_13015 p A' B' = auxDef_13015 p A B)
    (hA : A ≡ A' [ZMOD (p : ℤ) ^ (6 * (auxDef_13015 p A B + 2))])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ (6 * (auxDef_13015 p A B + 2))]) :
    oggValues_2 ((weierstrassDef_71 A B).baseChange ℚ_[p]) ⊆
      oggValues_2 ((weierstrassDef_71 A' B').baseChange ℚ_[p]) := by
  rintro f ⟨W, κ, hW, hκ, hf⟩
  obtain ⟨hΔ, hc₄, h_step_54823⟩ := h_step_24403 p A B W hD hW
  have h_step_17156 : padicValInt p (16 * aux_sym_2112 A B) ≤ auxDef_13015 p A B + 4 :=
    le_of_prime_lem_9 hp hD
  obtain ⟨T, h_step_6786, h_step_30236, h_step_35489⟩ : ∃ T, 7 ≤ T ∧ (∀ n, κ = .ctor_5 n → n + 5 ≤ T) ∧
      (T = 7 ∨ T ≤ auxDef_13015 p A B + 3) := by
    cases κ with
    | ctor_5 n =>
      by_cases hn : n ≤ 2
      · exact ⟨7, le_rfl, fun m hm => (by cases hm; omega), Or.inl rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨hdvd, h7, h3⟩ := hSB p W (m + 1) (by omega) hκ.1
      have hle : m + 1 + 6 ≤ W.Δ.valuation := le_of_prime_lem_55 hΔ hdvd
      have aux_sym_6589 : W.Δ.valuation ≤ padicValInt p (16 * aux_sym_2112 A B) := by
        by_contra hlt
        rcases aux_sym_9679 hp (hc₄ (by omega)) with h | ⟨h2, h⟩
        exacts [h7 h, h3 h2 h]
      exact ⟨m + 1 + 5, by omega, fun j hj => (by cases hj; omega), Or.inr (by omega)⟩
    | _ => exact ⟨7, le_rfl, fun _ h => (by cases h), Or.inl rfl⟩
  obtain ⟨W', hW', h₁, h₂, h₃, h₄, h₆, h_step_37266⟩ :=
    h_step_54823 A' B' _ T hA hB (by omega) (by omega)
  have hd : (aux_sym_2112 A B : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.2 hD
  have hd' : (aux_sym_2112 A' B' : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.2 hD'
  have h_step_49070 : W'.Δ ≠ 0 := fun h0 => mul_ne_zero hΔ hd' (by rw [← h_step_37266, h0, zero_mul])
  have aux_sym_1515 : W'.Δ.valuation = W.Δ.valuation := by
    have h := congrArg PadicInt.valuation h_step_37266
    rw [PadicInt.valuation_mul h_step_49070 hd, PadicInt.valuation_mul hΔ hd', aux_eq_lem_151,
      aux_eq_lem_151] at h
    have hk' : padicValInt p (aux_sym_2112 A' B') = padicValInt p (aux_sym_2112 A B) := hk
    omega
  exact ⟨W', κ, hW', h_step_13802 p W W' κ T h_step_6786 h_step_30236 h₁ h₂ h₃ h₄ h₆ h_step_49070 aux_sym_1515 hΔ hκ, aux_sym_1515 ▸ hf⟩

theorem aux_lem_23619 : auxDef_7143 := by
  intro h_step_24403 h_step_13802 hSB p hp A B A' B' hD hA hB
  have hprime : p.Prime := by
    rcases hp with rfl | rfl <;> norm_num
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hD', hk⟩ := ne_zero_of_prime_lem_15 hD (aux_lem_26661 hA hB)
    (show auxDef_13015 p A B < _ by omega)
  simp only [aux_sym_10456, hprime, ↓reduceDIte, conductorExponentInternal]
  congr 1
  refine (subset_of_prime_lem h_step_24403 h_step_13802 hSB hp hD hD' hk hA hB).antisymm
    (subset_of_prime_lem h_step_24403 h_step_13802 hSB hp hD' hD hk.symm ?_ ?_)
  · rw [show auxDef_13015 p A' B' = auxDef_13015 p A B from hk]
    exact hA.symm
  · rw [show auxDef_13015 p A' B' = auxDef_13015 p A B from hk]
    exact hB.symm

end AuxNs3019.AuxNs531
