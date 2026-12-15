import Proofs.CoreArithmetic.CoreArithmeticNs1526DetCardExists
import Proofs.AbelianHeights.CoreArithmeticNs2522LogHeightEq

namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open Finset Matrix CoreArithmeticNs1168.K

variable {R S : Type} [CommRing R] [CommRing S] {g M : ℕ} (l u : (Fin g → ℤ) × (Fin g → ℤ))

theorem core_arithmetic_eq_lem_8834 (φ : R →+* S) (ζ : R) (y : MatrixLinearNs1568 (Fin g) M → R) : φ (wittSubspaceDef_20 ζ y l u) = wittSubspaceDef_20 (φ ζ) (φ ∘ y) l u := by
  simp only [wittSubspaceDef_20, map_sum, map_mul, map_pow, Function.comp_apply]

theorem matrix_ne_zero_lem_66 (ζ c : R) (y : MatrixLinearNs1568 (Fin g) M → R) : wittSubspaceDef_20 ζ (c • y) l u = c * wittSubspaceDef_20 ζ y l u := by
  simp only [wittSubspaceDef_20, mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem core_arithmetic_eq_of_matrix_lem_140 (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) :
    wittSubspaceDef_20 (ex (1 / M ^ 2)) (matrixMatrixDef_44 M Ω) l u = mvpoly_poly_eq_lem_4 1 (core_arithmetic_eq_lem_118 M u) (CoreArithmeticNs1748 Ω) (core_arithmetic_eq_lem_118 M l) := by
  have := NeZero.mk hM
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℤ) ≠ 0 := NeZero.ne _
  obtain ⟨r, hr⟩ := PolynomialRingsNs1402.zmodZmodDef (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show PolynomialRingsNs1402.up (0 : MatrixLinearNs1568 (Fin g) M) = 0 from rfl, zero_add, zero_add] at hq
  have e : core_arithmetic_eq_lem_118 M l + core_arithmetic_eq_lem_118 M u = IsConvexMeasureExistsPred2 r + polynomial_rings_ne_zero_of_matrix_abs_lem q := by
    rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, ← smul_add, ← PolynomialRingsNs1402.matrix_linear_lt_lem_124, hq, PolynomialRingsNs1402.matrix_linear_lt_lem_124, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← PolynomialRingsNs1402.witt_eq_of_prime_lem_20]
  have one {a b : Fin M} {x : ℤ} (d : (M : ℤ) ∣ (a : ℕ) + M * x - (b : ℕ)) : b = a := by
    have := (Int.modEq_iff_dvd.2 d).trans (Int.modEq_add_fac_self (a := (a : ℕ)) (t := x))
    exact Fin.ext ((Int.natCast_modEq_iff.1 this).eq_of_lt_of_lt b.2 a.2)
  have quotient (a : Fin M) (x : ℤ) : ((a : ℕ) + M * x) / M = x := by
    rw [Int.add_mul_ediv_left _ _ M₂, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 a.2), zero_add]
  have f : (univ.filter fun r' : MatrixLinearNs1568 (Fin g) M => IsAbsEqPred2 M (l + u) (PolynomialRingsNs1402.up r')) = {r} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, fun r' b => ?_⟩
    · simp [hq]
    · have c := (mem_filter.1 b).2
      rw [hq] at c
      exact Prod.ext (funext fun i => one (c i).1) (funext fun i => one (c i).2)
  have q₁ : (fun i => (l + u).1 i / M) = q.1 := hq ▸ funext fun i => quotient (r.1 i) (q.1 i)
  have q₂ : (fun i => (l + u).2 i / M) = q.2 := hq ▸ funext fun i => quotient (r.2 i) (q.2 i)
  have power (n : ℤ) : ex (1 / M ^ 2) ^ (n % (2 * M ^ 2)).toNat = ex (n * (1 / M ^ 2)) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), ← matrix_exists_lem_124, Int.emod_def]
    refine PolynomialRingsNs1402.complex_analytic_exists_lem_2 (-(n / (2 * M ^ 2))) ?_
    generalize n / (2 * M ^ 2) = k
    push_cast
    field_simp
    ring
  rw [wittSubspaceDef_20, f, sum_singleton]
  simp only [q₁, q₂, power]
  rw [mvpoly_poly_eq_lem_4, e, complex_analytic_eq_lem_492 h, ← PolynomialRingsNs1402.artin_galois_ne_zero_lem_124, ← PolynomialRingsNs1402.artin_galois_eq_lem_10166, ← mul_assoc, ← PolynomialRingsNs1402.artin_galois_eq_lem_10166, matrixMatrixDef_44]
  congr 2
  rw [PolynomialRingsNs1402.witt_eq_of_prime_lem_20 r, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_7888, PolynomialRingsNs1402.matrix_linear_eq_lem_7888, PolynomialRingsNs1402.matrix_linear_eq_lem_4696, PolynomialRingsNs1402.matrix_linear_eq_lem_4696,
    dotProduct_comm q.1 (PolynomialRingsNs1402.up r).2, dotProduct_comm q.2 (PolynomialRingsNs1402.up r).1]
  push_cast
  field_simp
  ring

end CoreArithmeticNs2522.CoreArithmeticNs1526
