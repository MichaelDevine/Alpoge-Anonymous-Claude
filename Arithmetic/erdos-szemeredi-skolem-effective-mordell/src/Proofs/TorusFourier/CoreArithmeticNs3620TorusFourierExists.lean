import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticNePart2
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182

namespace CoreArithmeticNs3620

open ArtinGaloisNs790 PolynomialRingsNs410 CoreArithmeticNs1168.K Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : AlgClosureLoc10} [NumberField M]
  {E : ℚ → AlgebraicNumbers} {θ : PolynomialRingsStruct384 n → AlgebraicNumbers} {Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ PolynomialRingsNs410.MatrixLinearNs2444 n)} {θ' : PolynomialRingsStruct384 n' → AlgebraicNumbers}
  {Φ' : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n' ⧸ PolynomialRingsNs410.MatrixLinearNs2444 n')} {e : AlgebraicNumbers →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

omit [DecidableEq n] in
theorem torus_fourier_exists_lem_4 (a b : PolynomialRingsStruct384 n) : IsMatrixSumEqPred2 a b = -IsMatrixSumEqPred2 b a := by simp [IsMatrixSumEqPred2, dotProduct_comm]

theorem torus_fourier_mem_lem_2 {l : ℕ} (convexMeasureDef_642 : l ≠ 0) {Q : AddSubgroup (PolynomialRingsStruct384 n)} (h : PolynomialRingsNs410.MatrixLinearNs2444 n ≤ Q) {x : PolynomialRingsStruct384 n}
    (hx : l • x ∈ PolynomialRingsNs410.MatrixLinearNs2444 n) (k : ∀ b ∈ PolynomialRingsNs410.MatrixLinearNs2444 n, (∀ y ∈ Q, l • y ∈ PolynomialRingsNs410.MatrixLinearNs2444 n → ∃ z : ℤ, IsMatrixSumEqPred2 b y = z) →
      ∃ z : ℤ, IsMatrixSumEqPred2 x b = z) : x ∈ Q := by
  by_contra c
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (mt (QuotientAddGroup.eq_zero_iff x).1 c)
  let f : PolynomialRingsStruct384 n →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' Q)
  choose s hs using fun i => QuotientAddGroup.mk_surjective (f (Pi.single i (l : ℚ)⁻¹, 0))
  choose t ht using fun i => QuotientAddGroup.mk_surjective (f (0, Pi.single i (l : ℚ)⁻¹))
  have l1 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 convexMeasureDef_642
  have key : ∀ y : PolynomialRingsStruct384 n, l • y ∈ PolynomialRingsNs410.MatrixLinearNs2444 n → (f y = 0 ↔ ∃ z : ℤ, IsMatrixSumEqPred2 y (-(l • t), l • s) = z) := fun y hy => by
    obtain ⟨h1, h2⟩ := PolynomialRingsNs2200.convex_measure_mem_lem_12.1 hy
    choose u hu using h1
    choose v core_arithmetic_eq_lem_15176 using h2
    replace hu : ∀ i, l * y.1 i = u i := fun i => (nsmul_eq_mul _ _).symm.trans (hu i)
    replace core_arithmetic_eq_lem_15176 : ∀ i, l * y.2 i = v i := fun i => (nsmul_eq_mul _ _).symm.trans (core_arithmetic_eq_lem_15176 i)
    have e : y = ∑ i, u i • ((Pi.single i (l : ℚ)⁻¹, 0) : PolynomialRingsStruct384 n) +
        ∑ i, v i • ((0, Pi.single i (l : ℚ)⁻¹) : PolynomialRingsStruct384 n) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ← hu, ← core_arithmetic_eq_lem_15176] <;>
        field_simp
    have e' : IsMatrixSumEqPred2 y (-(l • t), l • s) = ∑ i, u i • s i + ∑ i, v i • t i := by
      simp [IsMatrixSumEqPred2, dotProduct, ← hu, ← core_arithmetic_eq_lem_15176, mul_assoc, mul_left_comm]
    have : f y = (IsMatrixSumEqPred2 y (-(l • t), l • s) : ℚ) := by
      rw [e']
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, ← hs, ← ht]
      simp only [← QuotientAddGroup.mk'_apply, map_add, map_sum, map_zsmul]
    rw [this, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  have q : ∀ y ∈ Q, l • y ∈ PolynomialRingsNs410.MatrixLinearNs2444 n → ∃ z : ℤ, IsMatrixSumEqPred2 (-(l • t), l • s) y = z := fun y a b =>
    ((key y b).1 ((congrArg χ ((QuotientAddGroup.eq_zero_iff y).2 a)).trans (map_zero χ))).elim
      fun z e => ⟨-z, by rw [torus_fourier_exists_lem_4, e, Int.cast_neg]⟩
  exact hχ ((key x hx).2 (k _ (core_arithmetic_exists_lem_376 fun y a => q y (h a) (nsmul_mem a l)) q))

end CoreArithmeticNs3620
