import Proofs.MvPolynomial.MvpolyMatrixCard

namespace aux_sym_1701.MvpolyMatrixNs52

open Matrix MvPolynomial AuxNs2092.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r m : ℕ} {e : ℚ → k} {θ : aux_sym_9092 n → k}
  {a b c l : aux_sym_9092 n}

omit [Fintype n] [DecidableEq n] in
theorem aux_sym_208 : a ∈ AuxStruct291 n ↔ (∀ i, ∃ z : ℤ, a.1 i = z) ∧ ∀ i, ∃ z : ℤ, a.2 i = z := by
  simp [AuxStruct291, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, eq_comm]

omit [DecidableEq n] in
theorem aux_lem_12502 {u v : n → ℚ} (hu : ∀ i, ∃ z : ℤ, u i = z) (aux_sym_6589 : ∀ i, ∃ z : ℤ, v i = z) :
    ∃ z : ℤ, u ⬝ᵥ v = z := by
  choose s hs using hu
  choose t ht using aux_sym_6589
  exact ⟨∑ i, s i * t i, by simp [dotProduct, hs, ht]⟩

omit [DecidableEq n] in
theorem aux_lem_21247 (ha : a ∈ AuxStruct291 n) (hb : b ∈ AuxStruct291 n) : ∃ z : ℤ, aux_sym_4960 a b = z := by
  obtain ⟨s, hs⟩ := aux_lem_12502 (aux_sym_208.1 ha).1 (aux_sym_208.1 hb).2
  obtain ⟨t, ht⟩ := aux_lem_12502 (aux_sym_208.1 ha).2 (aux_sym_208.1 hb).1
  exact ⟨s - t, by rw [aux_sym_4960, hs, ht, Int.cast_sub]⟩

omit [Fintype n] [DecidableEq n] in
theorem up {M N : ℕ} (h : M ∣ N) (ha : M • a ∈ AuxStruct291 n) : N • a ∈ AuxStruct291 n := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem aux_mem_lem_1292 (hm : m ≠ 0) (b : aux_sym_6119 n m) : m • aux_sym_9366 b ∈ AuxStruct291 n := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  exact aux_sym_208.2 ⟨fun i => ⟨b.1 i, by simp [aux_sym_9366]; field_simp⟩, fun i => ⟨b.2 i, by simp [aux_sym_9366]; field_simp⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem aux_mem_lem_2344 (hm : m ≠ 0) (h : m • c ∈ AuxStruct291 n) : ∃ b : aux_sym_6119 n m, c - aux_sym_9366 b ∈ AuxStruct291 n := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have : ∀ x : ℚ, (∃ z : ℤ, m • x = z) → ∃ y : Fin m, ∃ z : ℤ, x - y / m = z := by
    rintro x ⟨z, hz⟩
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z (Int.natCast_ne_zero.2 hm))
    have := Int.emod_lt_of_pos z (Int.natCast_pos.2 (Nat.pos_of_ne_zero hm))
    refine ⟨⟨y, by omega⟩, z / m, ?_⟩
    have e := Int.emod_add_mul_ediv z m
    rw [hy] at e
    have e' : (y : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast e
    rw [nsmul_eq_mul] at hz
    field_simp
    linear_combination hz - e'
  choose s hs using fun i => this _ ((aux_sym_208.1 h).1 i)
  choose t ht using fun i => this _ ((aux_sym_208.1 h).2 i)
  exact ⟨(s, t), aux_sym_208.2 ⟨hs, ht⟩⟩

theorem aux_ne_zero_lem_812 (h : AuxNs5024 r e θ) (z : ℤ) (s : ℚ) : e (z * s) = e s ^ z ∧ e s ≠ 0 := by
  have e0 : e 0 = 1 := by
    have := h.add 1 0
    rw [add_zero, h.one] at this
    linear_combination this
  let ε : Multiplicative ℚ →* k := ⟨⟨fun x => e x.toAdd, e0⟩, fun x y => h.add _ _⟩
  exact ⟨by simpa [ε] using map_zpow ε (.ofAdd s) z,
    left_ne_zero_of_mul_eq_one ((h.add s (-s)).symm.trans (by rw [add_neg_cancel, e0]))⟩

end aux_sym_1701.MvpolyMatrixNs52
