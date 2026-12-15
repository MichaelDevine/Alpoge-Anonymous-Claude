module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

@[expose] public section

namespace Corollaries

open AbcStatement

private theorem core_arithmetic_not_lem_30 {K : ℝ} (hK : IsPolynomialRingsLePred112 K) {x y : ℕ}
    (hx : 0 < x) (hxy : x < y) (h : ∀ i ≤ ⌈K ^ 2⌉₊ + 2, naturalRadical (x + i) = naturalRadical (y + i)) :
    False := by
  have hy := hK (x + ⌈K ^ 2⌉₊) (y + ⌈K ^ 2⌉₊) (by omega) (by omega) fun i hi => by
    rw [add_assoc, add_assoc]
    exact h _ (by omega)
  have hceil := Nat.le_ceil (K ^ 2)
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hx.trans hxy
  push_cast at hy
  linarith

theorem abs_eq_lem_78 : IsPolynomialRingsExistsPred104 := by
  rintro ⟨K, hK⟩
  refine ⟨⌈K ^ 2⌉₊ + 2, fun x y hx hy h => ?_⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact (core_arithmetic_not_lem_30 hK hx hlt h).elim
  · rfl
  · exact (core_arithmetic_not_lem_30 hK hy hgt fun i hi => (h i hi).symm).elim

end Corollaries
