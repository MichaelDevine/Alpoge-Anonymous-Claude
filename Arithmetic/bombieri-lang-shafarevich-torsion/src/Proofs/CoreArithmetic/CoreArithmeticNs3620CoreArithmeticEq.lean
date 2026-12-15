import Proofs.CoreArithmetic.CoreArithmeticNs2794MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRings94
import Proofs.PolynomialRings.PolynomialRingsNs410SumProdEq
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182

namespace CoreArithmeticNs3620

open ArtinGaloisNs790 PolynomialRingsNs410 CoreArithmeticNs1168.K Matrix PolynomialRingsNs458
set_option linter.unusedSectionVars false
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r l : ℕ} {E : ℚ → k} {θ : PolynomialRingsStruct384 n → k}
  {L : AddSubgroup (PolynomialRingsStruct384 n)} {R : Finset (PolynomialRingsStruct384 n)}

theorem core_arithmetic_eq_lem_8882 (h : PolynomialRingsNs1700 r E θ) : E 0 = 1 := by simpa [h.add, h.one] using (h.add 1 0).symm

theorem abs_eq_lem_512 (h : PolynomialRingsNs1700 r E θ) (m : ℕ) (t : ℚ) : E (m * t) = E t ^ m := by
  induction m with
  | zero => simpa using core_arithmetic_eq_lem_8882 h
  | succ m ih => rw [Nat.cast_succ, add_one_mul, h.add, ih, pow_succ]

theorem core_arithmetic_eq_lem_23210 (h : PolynomialRingsNs1700 r E θ) (z : ℤ) : E (2 * z) = 1 := by
  have e : ∀ m : ℕ, E (2 * m) = 1 := fun m => by
    have := abs_eq_lem_512 h (2 * m) 1
    rw [h.one, pow_mul] at this
    simpa using this
  obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg
  · exact e m
  · have := h.add (2 * (-m : ℤ)) (2 * m)
    rw [e, mul_one] at this
    rw [← this, ← core_arithmetic_eq_lem_8882 h]
    congr 1
    push_cast
    ring

theorem core_arithmetic_eq_lem_25184 (h : PolynomialRingsNs1700 r E θ) {k' : Type} [Field k'] (g : k →+* k') :
    PolynomialRingsNs1700 r (fun t => g (E t)) fun a => g (θ a) :=
  PolynomialRingsNs1700.matrix_linear_prop_of_mvpoly_poly_lem (f := RingHom.id k) (fun _ _ e => e) g one_ne_zero (by simpa using h)

theorem core_arithmetic_exists_lem_224 (m : ℕ) (x : PolynomialRingsStruct384 n) : (m • x).1 ⬝ᵥ (m • x).2 = m ^ 2 * (x.1 ⬝ᵥ x.2) := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem core_arithmetic_exists_lem_780 {m : ℕ} (hm : m ≠ 0) (a : PolynomialRingsStruct384 n) : ∃ b, a = m • b := ⟨(m : ℚ)⁻¹ • a, by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hm)]⟩

theorem core_arithmetic_exists_lem_420 (h : PolynomialRingsNs1700 r E θ) {U : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n} {m : ℕ} (hm : m ≠ 0)
    (hU : ∀ a, (2 * m ^ 2) • a ∈ MatrixLinearNs2444 n → U a - a ∈ MatrixLinearNs2444 n) {a : PolynomialRingsStruct384 n} (ha : m • a ∈ MatrixLinearNs2444 n) :
    ∃ y ∈ MatrixLinearNs2444 n, U a = a + y ∧ E (y.1 ⬝ᵥ y.2 + IsMatrixSumEqPred2 a y) = 1 := by
  obtain ⟨b, rfl⟩ := core_arithmetic_exists_lem_780 (m := 2 * m) (by positivity) a
  have hμ := hU b (by rwa [smul_smul, show m * (2 * m) = 2 * m ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := CoreArithmeticNs2794.core_arithmetic_eq_lem_23332 ha hμ
  refine ⟨_, nsmul_mem hμ (2 * m), by rw [smul_sub, add_sub_cancel, map_nsmul], ?_⟩
  generalize (2 * m) • b = a at e1
  rw [← core_arithmetic_eq_lem_23210 h (2 * m ^ 2 * t + s), core_arithmetic_exists_lem_224, e2]
  congr 1
  simp only [polynomial_rings_eq_lem_4414, map_nsmul, LinearMap.smul_apply] at e1 ⊢
  simp only [nsmul_eq_mul] at e1 ⊢
  push_cast
  linear_combination 2 * e1

end

theorem norm_eq_of_prime_lem_36 {p D : ℕ} [Fact p.Prime] (h : ¬ p ∣ D) : ‖(D : PadicAlgCl p)‖ = 1 :=
  le_antisymm (IsUltrametricDist.norm_natCast_le_one _ D) (not_lt.1 fun l => h (ArtinGaloisNs2322.norm_iff_lem_72.1 l))

end CoreArithmeticNs3620
