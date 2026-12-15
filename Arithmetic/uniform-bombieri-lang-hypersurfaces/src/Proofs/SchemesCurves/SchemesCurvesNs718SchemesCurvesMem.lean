import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308

open KaehlerDifferential

namespace Arithmetic2.WittSubspaceNs904.SchemesCurvesNs718

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem schemes_curves_mem_lem_38 {O : ValuationSubring E} {S : Set E} {x : E} (hx : x ∈ O) {ω : Ω[E⁄k]}
    (h : ω ∈ submodule_eq_lem_8 k O S) : x • ω ∈ submodule_eq_lem_8 k O S :=
  (submodule_eq_lem_8 k O S).smul_mem ⟨x, hx⟩ h

theorem artin_galois_mem_of_galois_finrank_lem {O : ValuationSubring E} {S : Set E} {y : E} (hy : y ∈ S) : primeDef_174 k y ∈ submodule_eq_lem_8 k O S :=
  Submodule.subset_span ⟨y, hy, rfl⟩

theorem polynomial_rings_eq_lem_116 {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) : primeDef_174 k (x * y) = primeDef_174 k x + primeDef_174 k y := by
  have h1 : (x * y)⁻¹ * x = y⁻¹ := by field_simp
  have h2 : (x * y)⁻¹ * y = x⁻¹ := by field_simp
  simp only [primeDef_174, Derivation.leibniz, smul_add, smul_smul, h1, h2, add_comm]

theorem schemes_curves_ne_zero_lem_32 : primeDef_174 k (1 : E) = 0 := by simp [primeDef_174]

theorem abs_sum_prod_ne_zero_lem_2 {x : E} (hx : x ≠ 0) (n : ℕ) : primeDef_174 k (x ^ n) = n • primeDef_174 k x := by
  induction n with
  | zero => simp [schemes_curves_ne_zero_lem_32]
  | succ n ih => rw [pow_succ, polynomial_rings_eq_lem_116 (pow_ne_zero n hx) hx, ih, succ_nsmul]

theorem val_eq_lem_416 {O : ValuationSubring E} {x : E} (hx0 : x ≠ 0) (hx : x ∈ O) (hx' : x⁻¹ ∈ O) :
    O.valuation x = 1 := by
  have h1 := (O.valuation_le_one_iff x).2 hx
  have h2 := (O.valuation_le_one_iff x⁻¹).2 hx'
  rw [map_inv₀] at h2
  have h0 : 0 < O.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
  exact le_antisymm h1 ((inv_le_one₀ h0).1 h2)

theorem val_eq_lem_12 [CharZero k] {O : ValuationSubring E} (hk : ∀ a : k, algebraMap k E a ∈ O) {n : ℕ}
    (hn : n ≠ 0) : O.valuation (n : E) = 1 := by
  have e1 : (n : E) = algebraMap k E n := (map_natCast _ n).symm
  have e2 : (n : E)⁻¹ = algebraMap k E (n : k)⁻¹ := by rw [map_inv₀, map_natCast]
  have h0 : (n : E) ≠ 0 := e1 ▸ (map_ne_zero (algebraMap k E)).2 (Nat.cast_ne_zero.2 hn)
  exact val_eq_lem_416 h0 (e1 ▸ hk _) (e2 ▸ hk _)

theorem schemes_curves_mem_lem_294 {K : Type} [Field K] [Algebra K E] {O : ValuationSubring E} {a : K}
    (ha : algebraMap K E a ∈ O) : D k E (algebraMap K E a) ∈ submodule_eq_lem_8 k O (Set.range (algebraMap K E)) := by
  have key : ∀ b : K, O.valuation (algebraMap K E b) = 1 →
      D k E (algebraMap K E b) ∈ submodule_eq_lem_8 k O (Set.range (algebraMap K E)) := by
    intro b hb
    have polynomial_rings_eq_lem_496 : algebraMap K E b ≠ 0 := by
      intro h
      rw [h, map_zero] at hb
      exact zero_ne_one hb
    have e : D k E (algebraMap K E b) = algebraMap K E b • primeDef_174 k (algebraMap K E b) := by
      simp [primeDef_174, smul_smul, mul_inv_cancel₀ polynomial_rings_eq_lem_496]
    rw [e]
    exact schemes_curves_mem_lem_38 ((O.valuation_le_one_iff _).1 hb.le) (artin_galois_mem_of_galois_finrank_lem ⟨b, rfl⟩)
  rcases ((O.valuation_le_one_iff _).2 ha).lt_or_eq with h | h
  · have h1 : O.valuation (algebraMap K E (1 + a)) = 1 := by
      rw [map_add, map_one]
      rw [← map_one O.valuation] at h
      rw [Valuation.map_add_eq_of_lt_left _ h, map_one]
    have h2 := key _ h1
    simpa [map_add] using h2
  · exact key a h

end Arithmetic2.WittSubspaceNs904.SchemesCurvesNs718
