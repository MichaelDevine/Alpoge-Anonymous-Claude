import Proofs.General.AuxLemmas639

open KaehlerDifferential

namespace aux_sym_5167.AuxNs5216.AuxNs5016

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem aux_mem_lem_152 {O : ValuationSubring E} {S : Set E} {x : E} (hx : x ∈ O) {ω : Ω[E⁄k]}
    (h : ω ∈ aux_decl_422 k O S) : x • ω ∈ aux_decl_422 k O S :=
  (aux_decl_422 k O S).smul_mem ⟨x, hx⟩ h

theorem aux_lem_17188 {O : ValuationSubring E} {S : Set E} {y : E} (hy : y ∈ S) : aux_sym_7139 k y ∈ aux_decl_422 k O S :=
  Submodule.subset_span ⟨y, hy, rfl⟩

theorem aux_eq_lem_310 {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_7139 k (x * y) = aux_sym_7139 k x + aux_sym_7139 k y := by
  have h1 : (x * y)⁻¹ * x = y⁻¹ := by field_simp
  have h2 : (x * y)⁻¹ * y = x⁻¹ := by field_simp
  simp only [aux_sym_7139, Derivation.leibniz, smul_add, smul_smul, h1, h2, add_comm]

theorem aux_eq_zero_lem_291 : aux_sym_7139 k (1 : E) = 0 := by simp [aux_sym_7139]

theorem aux_eq_lem_6416 {x : E} (hx : x ≠ 0) (n : ℕ) : aux_sym_7139 k (x ^ n) = n • aux_sym_7139 k x := by
  induction n with
  | zero => simp [aux_eq_zero_lem_291]
  | succ n ih => rw [pow_succ, aux_eq_lem_310 (pow_ne_zero n hx) hx, ih, succ_nsmul]

theorem aux_eq_lem_15137 {O : ValuationSubring E} {x : E} (hx0 : x ≠ 0) (hx : x ∈ O) (hx' : x⁻¹ ∈ O) :
    O.valuation x = 1 := by
  have h1 := (O.valuation_le_one_iff x).2 hx
  have h2 := (O.valuation_le_one_iff x⁻¹).2 hx'
  rw [map_inv₀] at h2
  have h0 : 0 < O.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
  exact le_antisymm h1 ((inv_le_one₀ h0).1 h2)

theorem aux_eq_lem_235 [CharZero k] {O : ValuationSubring E} (hk : ∀ a : k, algebraMap k E a ∈ O) {n : ℕ}
    (hn : n ≠ 0) : O.valuation (n : E) = 1 := by
  have e1 : (n : E) = algebraMap k E n := (map_natCast _ n).symm
  have e2 : (n : E)⁻¹ = algebraMap k E (n : k)⁻¹ := by rw [map_inv₀, map_natCast]
  have h0 : (n : E) ≠ 0 := e1 ▸ (map_ne_zero (algebraMap k E)).2 (Nat.cast_ne_zero.2 hn)
  exact aux_eq_lem_15137 h0 (e1 ▸ hk _) (e2 ▸ hk _)

theorem alg_hom_mem_lem_41 {K : Type} [Field K] [Algebra K E] {O : ValuationSubring E} {a : K}
    (ha : algebraMap K E a ∈ O) : D k E (algebraMap K E a) ∈ aux_decl_422 k O (Set.range (algebraMap K E)) := by
  have key : ∀ b : K, O.valuation (algebraMap K E b) = 1 →
      D k E (algebraMap K E b) ∈ aux_decl_422 k O (Set.range (algebraMap K E)) := by
    intro b hb
    have aux_sym_989 : algebraMap K E b ≠ 0 := by
      intro h
      rw [h, map_zero] at hb
      exact zero_ne_one hb
    have e : D k E (algebraMap K E b) = algebraMap K E b • aux_sym_7139 k (algebraMap K E b) := by
      simp [aux_sym_7139, smul_smul, mul_inv_cancel₀ aux_sym_989]
    rw [e]
    exact aux_mem_lem_152 ((O.valuation_le_one_iff _).1 hb.le) (aux_lem_17188 ⟨b, rfl⟩)
  rcases ((O.valuation_le_one_iff _).2 ha).lt_or_eq with h | h
  · have h1 : O.valuation (algebraMap K E (1 + a)) = 1 := by
      rw [map_add, map_one]
      rw [← map_one O.valuation] at h
      rw [Valuation.map_add_eq_of_lt_left _ h, map_one]
    have h2 := key _ h1
    simpa [map_add] using h2
  · exact key a h

end aux_sym_5167.AuxNs5216.AuxNs5016
