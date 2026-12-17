import Proofs.NumberField.NumberFieldMatrixLinearMapIff
import Proofs.Scheme.SchemeMvpolyPolyLe

namespace aux_sym_9917

open AuxNs1944 aux_sym_1701 AuxNs2092.K Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : AuxStruct297} [NumberField M]
  {E : ℚ → aux_sym_4014} {θ : aux_sym_9092 n → aux_sym_4014} {Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n ⧸ aux_sym_1701.AuxStruct291 n)} {θ' : aux_sym_9092 n' → aux_sym_4014}
  {Φ' : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n' ⧸ aux_sym_1701.AuxStruct291 n')} {e : aux_sym_4014 →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

omit [DecidableEq n] in
theorem aux_eq_lem_10258 (a b : aux_sym_9092 n) : aux_sym_4960 a b = -aux_sym_4960 b a := by simp [aux_sym_4960, dotProduct_comm]

theorem aux_mem_lem_839 {l : ℕ} (aux_sym_7933 : l ≠ 0) {Q : AddSubgroup (aux_sym_9092 n)} (h : aux_sym_1701.AuxStruct291 n ≤ Q) {x : aux_sym_9092 n}
    (hx : l • x ∈ aux_sym_1701.AuxStruct291 n) (k : ∀ b ∈ aux_sym_1701.AuxStruct291 n, (∀ y ∈ Q, l • y ∈ aux_sym_1701.AuxStruct291 n → ∃ z : ℤ, aux_sym_4960 b y = z) →
      ∃ z : ℤ, aux_sym_4960 x b = z) : x ∈ Q := by
  by_contra c
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (mt (QuotientAddGroup.eq_zero_iff x).1 c)
  let f : aux_sym_9092 n →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' Q)
  choose s hs using fun i => QuotientAddGroup.mk_surjective (f (Pi.single i (l : ℚ)⁻¹, 0))
  choose t ht using fun i => QuotientAddGroup.mk_surjective (f (0, Pi.single i (l : ℚ)⁻¹))
  have l1 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_7933
  have key : ∀ y : aux_sym_9092 n, l • y ∈ aux_sym_1701.AuxStruct291 n → (f y = 0 ↔ ∃ z : ℤ, aux_sym_4960 y (-(l • t), l • s) = z) := fun y hy => by
    obtain ⟨h1, h2⟩ := MvpolyMatrixNs52.aux_sym_208.1 hy
    choose u hu using h1
    choose v aux_sym_6589 using h2
    replace hu : ∀ i, l * y.1 i = u i := fun i => (nsmul_eq_mul _ _).symm.trans (hu i)
    replace aux_sym_6589 : ∀ i, l * y.2 i = v i := fun i => (nsmul_eq_mul _ _).symm.trans (aux_sym_6589 i)
    have e : y = ∑ i, u i • ((Pi.single i (l : ℚ)⁻¹, 0) : aux_sym_9092 n) +
        ∑ i, v i • ((0, Pi.single i (l : ℚ)⁻¹) : aux_sym_9092 n) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ← hu, ← aux_sym_6589] <;>
        field_simp
    have e' : aux_sym_4960 y (-(l • t), l • s) = ∑ i, u i • s i + ∑ i, v i • t i := by
      simp [aux_sym_4960, dotProduct, ← hu, ← aux_sym_6589, mul_assoc, mul_left_comm]
    have : f y = (aux_sym_4960 y (-(l • t), l • s) : ℚ) := by
      rw [e']
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, ← hs, ← ht]
      simp only [← QuotientAddGroup.mk'_apply, map_add, map_sum, map_zsmul]
    rw [this, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  have q : ∀ y ∈ Q, l • y ∈ aux_sym_1701.AuxStruct291 n → ∃ z : ℤ, aux_sym_4960 (-(l • t), l • s) y = z := fun y a b =>
    ((key y b).1 ((congrArg χ ((QuotientAddGroup.eq_zero_iff y).2 a)).trans (map_zero χ))).elim
      fun z e => ⟨-z, by rw [aux_eq_lem_10258, e, Int.cast_neg]⟩
  exact hχ ((key x hx).2 (k _ (aux_mem_lem_743 fun y a => q y (h a) (nsmul_mem a l)) q))

end aux_sym_9917
