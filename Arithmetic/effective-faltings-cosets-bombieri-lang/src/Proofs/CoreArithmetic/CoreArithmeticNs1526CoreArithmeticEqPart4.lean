import Proofs.CoreArithmetic.CoreArithmeticNs2522ArtinGalois112
import Proofs.AbelianHeights.CoreArithmeticNs2522DerivEqMvpoly

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open Finset Matrix

variable {R S : Type} [CommRing R] [CommRing S] {g M : ℕ} (l u : (Fin g → ℤ) × (Fin g → ℤ))

theorem core_arithmetic_eq_lem_8834 (φ : R →+* S) (ζ : R) (y : CoreArithmeticStruct10 (Fin g) M → R) :
    φ (wittSubspaceDef_20 ζ y l u) = wittSubspaceDef_20 (φ ζ) (φ ∘ y) l u := by
  simp only [wittSubspaceDef_20, map_sum, map_mul, map_pow, Function.comp_apply]

theorem matrix_ne_zero_lem_66 (ζ c : R) (y : CoreArithmeticStruct10 (Fin g) M → R) :
    wittSubspaceDef_20 ζ (c • y) l u = c * wittSubspaceDef_20 ζ y l u := by
  simp only [wittSubspaceDef_20, mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem core_arithmetic_eq_of_matrix_lem_140 (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : ComplexAnalyticNs12 Ω) :
    wittSubspaceDef_20 (wittSubspaceDef_304 (1 / M ^ 2)) (matrixMatrixDef_44 M Ω) l u = complex_analytic_prop_lem_48 1 (core_arithmetic_eq_lem_118 M u) (matrixDef_518 Ω)
      (core_arithmetic_eq_lem_118 M l) := by
  have := NeZero.mk hM
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℤ) ≠ 0 := NeZero.ne _
  obtain ⟨r, hr⟩ := core_arithmetic_exists_lem_252 (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show coreArithmeticDef_2590 (0 : CoreArithmeticStruct10 (Fin g) M) = 0 from rfl, zero_add, zero_add] at hq
  have e : core_arithmetic_eq_lem_118 M l + core_arithmetic_eq_lem_118 M u = matrixDef_680 r + wittSubspaceDef_170 q := by
    rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, ← smul_add, ← core_arithmetic_lt_lem_298, hq, core_arithmetic_lt_lem_298,
      core_arithmetic_eq_zero_lem_986, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← core_arithmetic_eq_lem_22874]
  have one {a b : Fin M} {x : ℤ} (d : (M : ℤ) ∣ (a : ℕ) + M * x - (b : ℕ)) : b = a := by
    have := (Int.modEq_iff_dvd.2 d).trans (Int.modEq_add_fac_self (a := (a : ℕ)) (t := x))
    exact Fin.ext ((Int.natCast_modEq_iff.1 this).eq_of_lt_of_lt b.2 a.2)
  have quotient (a : Fin M) (x : ℤ) : ((a : ℕ) + M * x) / M = x := by
    rw [Int.add_mul_ediv_left _ _ M₂, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _)
      (Int.ofNat_lt.2 a.2), zero_add]
  have f : (univ.filter fun r' : CoreArithmeticStruct10 (Fin g) M => IsAbsEqPred2 M (l + u) (coreArithmeticDef_2590 r')) =
    {r} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, fun r' b => ?_⟩
    · simp [hq]
    · have c := (mem_filter.1 b).2
      rw [hq] at c
      exact Prod.ext (funext fun i => one (c i).1) (funext fun i => one (c i).2)
  have q₁ : (fun i => (l + u).1 i / M) = q.1 := hq ▸ funext fun i => quotient (r.1 i) (q.1 i)
  have q₂ : (fun i => (l + u).2 i / M) = q.2 := hq ▸ funext fun i => quotient (r.2 i) (q.2 i)
  have power (n : ℤ) : wittSubspaceDef_304 (1 / M ^ 2) ^ (n % (2 * M ^ 2)).toNat = wittSubspaceDef_304 (n * (1 / M ^ 2)) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), ← matrix_exists_lem_98,
      Int.emod_def]
    refine core_arithmetic_eq_lem_5658 (-(n / (2 * M ^ 2))) ?_
    generalize n / (2 * M ^ 2) = k
    push_cast
    field_simp
    ring
  rw [wittSubspaceDef_20, f, sum_singleton]
  simp only [q₁, q₂, power]
  rw [complex_analytic_prop_lem_48, e, complex_analytic_eq_lem_534 h, ← core_arithmetic_eq_lem_17550, ← matrix_linear_eq_lem_13108,
    ← mul_assoc, ← matrix_linear_eq_lem_13108, matrixMatrixDef_44]
  congr 2
  rw [core_arithmetic_eq_lem_22874 r, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_12668,
    core_arithmetic_eq_lem_21946, core_arithmetic_eq_lem_21946, core_arithmetic_eq_lem_18276,
    core_arithmetic_eq_lem_18276,
    dotProduct_comm q.1 (coreArithmeticDef_2590 r).2, dotProduct_comm q.2 (coreArithmeticDef_2590 r).1]
  push_cast
  field_simp
  ring

end CoreArithmeticNs2522.CoreArithmeticNs1526
