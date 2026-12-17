module
public import Proofs.NumberField.NumberFieldPolyCoeff2
public import Proofs.Polynomial.PolyFinsetCardLe7

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Polynomial

theorem card_prod_le_of_coprime_lem {K : ℕ → ℕ → ℕ → ℕ} (hK : polyCoeffDef_20 K) (W n : ℕ)
    {s : Finset ℕ} (hs : s ⊆ Finset.range W) {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) :
    max (a : ℝ) (b : ℝ) ^ ((s.card : ℝ) - 2 - 1 / ((n : ℝ) + 1)) ≤
      (K s.card (W ^ s.card) n : ℝ) * (aux_sym_9553 (∏ t ∈ s, (a + t * b)) : ℝ) := by
  have hcop : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hcast : (∏ t ∈ s, ((a : ℤ) + (t : ℤ) * (b : ℤ))) = ((∏ t ∈ s, (a + t * b) : ℕ) : ℤ) := by
    push_cast; rfl
  have hpos : 0 < ∏ t ∈ s, (a + t * b) :=
    Finset.prod_pos fun t _ => lt_of_lt_of_le ha (Nat.le_add_right _ _)
  have aux_sym_8036 : aux_decl_911 (∏ t ∈ s, (X + C (t : ℤ))) a b ≠ 0 := by
    rw [prod_eq_of_finset_lem_19, hcast]
    exact_mod_cast hpos.ne'
  have h := hK _ (prod_mem_of_finset_lem_15 s) (W ^ s.card) n (card_coeff_le_of_finset_lem_5 hs) a b hcop aux_sym_8036
  rw [poly_card_eq_of_finset_lem_2, prod_eq_of_finset_lem_19, hcast, Int.natAbs_natCast] at h
  simpa using h

end AuxNs3019
