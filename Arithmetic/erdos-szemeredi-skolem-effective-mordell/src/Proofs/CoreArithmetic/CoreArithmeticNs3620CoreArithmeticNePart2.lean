import Proofs.PolynomialRings.PolynomialRingsNs2200ConvexMeasureMem
import Proofs.SchemesCurves.ArtinGaloisNs790SchemesCurvesNs602
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId

namespace CoreArithmeticNs3620

open ArtinGaloisNs790 PolynomialRingsNs410 CoreArithmeticNs1168.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : AlgClosureLoc10} [NumberField M] {E : ℚ → AlgebraicNumbers} {θ : PolynomialRingsStruct384 n → AlgebraicNumbers}
  {Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ MatrixLinearNs2444 n)} {e : AlgebraicNumbers →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (PolynomialRingsStruct384 n)} {R : Finset (PolynomialRingsStruct384 n)} {F : V n → ℂ}

theorem core_arithmetic_ne_zero_lem_296 (t : ℚ) : ex (2 * t : ℚ) = 1 ↔ ∃ z : ℤ, t = z := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun z => ?_
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Rat.cast_inj (α := ℂ)]
  push_cast
  exact ⟨fun h => mul_right_cancel₀ this (by linear_combination h),
    fun h => by linear_combination (2 * Real.pi * Complex.I : ℂ) * h⟩

noncomputable def coreArithmeticDef_1346 (n : Type) [Fintype n] : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ IsMatrixSumEqPred2 (fun _ _ _ => by simp [IsMatrixSumEqPred2]; ring) (fun _ _ _ => by simp [IsMatrixSumEqPred2]; ring)
    (fun _ _ _ => by simp [IsMatrixSumEqPred2]; ring) (fun _ _ _ => by simp [IsMatrixSumEqPred2]; ring)

omit [DecidableEq n] in
theorem core_arithmetic_exists_lem_688 (a b : PolynomialRingsStruct384 n) : IsMatrixSumEqPred2 a b = coreArithmeticDef_1346 n a b := rfl

theorem core_arithmetic_exists_lem_376 {a : PolynomialRingsStruct384 n} (h : ∀ b ∈ MatrixLinearNs2444 n, ∃ z : ℤ, IsMatrixSumEqPred2 a b = z) : a ∈ MatrixLinearNs2444 n := by
  have o : ∀ i j : n, ∃ z : ℤ, (Pi.single i 1 : n → ℚ) j = z := fun i j =>
    ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩
  refine PolynomialRingsNs2200.convex_measure_mem_lem_12.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [IsMatrixSumEqPred2] using h (0, Pi.single i 1) (PolynomialRingsNs2200.convex_measure_mem_lem_12.2 ⟨fun _ => ⟨0, by simp⟩, o i⟩)
  · obtain ⟨z, hz⟩ := h (Pi.single i 1, 0) (PolynomialRingsNs2200.convex_measure_mem_lem_12.2 ⟨o i, fun _ => ⟨0, by simp⟩⟩)
    exact ⟨-z, by simpa [IsMatrixSumEqPred2, neg_eq_iff_eq_neg] using hz⟩

end CoreArithmeticNs3620
