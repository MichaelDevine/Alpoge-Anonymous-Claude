import Proofs.CoreArithmetic.LinearRecurrenceNs130EchelonDerivEq10

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem core_arithmetic_exists_lem_418 (hL : CombinatoricsGraphNs40) {g k : ℕ} {R : Type} [CommRing R] {C : CoreArithmeticNs2430 R g} {φ : R⸨X⸩} (hC : C.CoreArithmeticModelNs)
    (hk : 0 < k) (hφ : φ ∈ C.ring) (hm : CoreArithmeticEchelonNs2 k φ) : ∃ (χ : R[X]) (I : (Fin k → R⸨X⸩) → R[X]), χ.Monic ∧
    ∀ (ρ : R →+* ℂ) (φ' : (C.map ρ).ring) (b e : Fin k → (C.map ρ).ring) (M : Matrix (Fin k) (Fin k) ℂ[X]),
      φ'.1 = φ.map ρ → LinearRecurrenceNs4 φ' b → (∀ a, (e a).1 = (C.map ρ).f (2 * g + a)) →
      (∀ a, e a = ∑ a', aeval φ' (M a a') * b a') → ∃ c ≠ (0 : ℂ), M.det = Polynomial.C c * χ.map ρ ∧
        ∀ (h : Fin k → R⸨X⸩) (h' : Fin k → (C.map ρ).ring) (N : Matrix (Fin k) (Fin k) ℂ[X]), (∀ a, h a ∈ C.ring) →
          (∀ a, (h' a).1 = (h a).map ρ) → (∀ a, h' a = ∑ a', aeval φ' (N a a') * b a') →
            N.det = Polynomial.C c * (I h).map ρ := by
  obtain ⟨χ, hχ, hq, hM⟩ := hL g k R C φ hC hk hφ hm
  choose! q hq using hq
  refine ⟨χ, fun h => (Matrix.of fun a => q (h a)).det /ₘ χ ^ (k - 1), hχ, fun ρ φ' b e M hφ' hb he h_mem_hyp_2276 => ?_⟩
  obtain ⟨-, c, hc, diff_det_eq_of_matrix_lem_6⟩ := hM ρ φ' b M hφ' hb fun a => by
    rw [← he a, h_mem_hyp_2276 a, AddSubmonoidClass.coe_finsetSum]
    simp only [Subalgebra.coe_mul, mvpoly_poly_exists_lem_72]
  refine ⟨c, hc, diff_det_eq_of_matrix_lem_6, fun h h' N hh hh' hN => ?_⟩
  set Q : Matrix (Fin k) (Fin k) ℂ[X] := (Matrix.of fun a => q (h a)).map (mapRingHom ρ) with hQ
  have h1 : ∀ a, aeval φ' (χ.map ρ) * h' a = ∑ a', aeval φ' (Q a a') * e a' := fun a => Subtype.ext <| by
    have := congrArg (IsTensorLiouvilleEqPred8 ρ) (hq (h a) (hh a))
    simp only [map_mul, map_sum, mvpoly_poly_eq_lem_1858] at this
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [Subalgebra.coe_mul, mvpoly_poly_exists_lem_72, hφ', hh', he]
    exact this
  have h2 : χ.map ρ • N = Q * M := by
    ext1 a a'
    refine congrFun ((hb (aeval φ' (χ.map ρ) * h' a)).unique (y₁ := (χ.map ρ • N) a) (y₂ := (Q * M) a) ?_ ?_) a'
    · simp only [hN a, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, map_mul, mul_assoc]
    · simp only [h1 a, h_mem_hyp_2276, Finset.mul_sum, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
  have h3 : Q.det = (χ.map ρ) ^ (k - 1) * (Polynomial.C c⁻¹ * N.det) := by
    have h4 := congrArg Matrix.det h2
    rw [Matrix.det_smul, Matrix.det_mul, diff_det_eq_of_matrix_lem_6, Fintype.card_fin, ← pow_sub_one_mul hk.ne'] at h4
    refine mul_left_cancel₀ (mul_ne_zero (C_ne_zero.2 hc) (hχ.map ρ).ne_zero) ?_
    have h5 : Polynomial.C c * Polynomial.C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
    linear_combination -h4 - χ.map ρ * χ.map ρ ^ (k - 1) * N.det * h5
  rw [map_divByMonic ρ (hχ.pow _), Polynomial.map_pow, ← coe_mapRingHom, RingHom.map_det, RingHom.mapMatrix_apply, ← hQ,
    h3, coe_mapRingHom, mul_divByMonic_cancel_left _ ((hχ.map ρ).pow _), ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1,
    one_mul]

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
