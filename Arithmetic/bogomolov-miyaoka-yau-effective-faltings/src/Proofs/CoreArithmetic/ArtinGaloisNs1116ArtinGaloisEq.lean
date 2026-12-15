import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1116
open ArtinGaloisNs1868.V

variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

omit [IsAlgClosed k] [CharZero k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_eq_zero_lem_10 (P : CoreArithmeticNs226 k F) : P.nat_deg_exists_lem (1 : F) = 0 := by simpa using P.artin_galois_ne_zero_lem_566 1

omit [IsAlgClosed k] [CharZero k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_eq_lem_102 (P : CoreArithmeticNs226 k F) (z : F) : P.nat_deg_exists_lem (-z) = P.nat_deg_exists_lem z := by simp [CoreArithmeticNs226.nat_deg_exists_lem, Valuation.map_neg]

omit [IsAlgClosed k] [CharZero k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_eq_lem_18 (P : CoreArithmeticNs226 k F) (z : F) (n : ℕ) : P.nat_deg_exists_lem (z ^ n) = n * P.nat_deg_exists_lem z := by
  rw [← zpow_natCast, P.artin_galois_eq_zero_lem_668]

theorem core_arithmetic_eq_lem_21944 {d : Derivation k F F} (hd : d ≠ 0) (P : CoreArithmeticNs226 k F) {y : F} (sumDef_200 : y ≠ 0) (hy : P.1 y < 1) :
    P.nat_deg_exists_lem (d y) = P.nat_deg_exists_lem y - 1 + P.nat_deg_exists_lem (d P.u) := by
  obtain ⟨-, core_arithmetic_eq_lem_20322, u0⟩ := P.artin_galois_ne_zero_lem_570
  have e1 : 0 < P.nat_deg_exists_lem y := (P.val_lt_lem_2 sumDef_200).2 hy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P.nat_deg_exists_lem y = n + 1 := ⟨(P.nat_deg_exists_lem y - 1).toNat, by omega⟩
  have un : P.u ^ (n + 1) ≠ 0 := pow_ne_zero _ u0
  have ou : P.nat_deg_exists_lem (P.u ^ (n + 1)) = n + 1 := by rw [artin_galois_eq_lem_18, core_arithmetic_eq_lem_20322]; push_cast; ring
  have polynomial_rings_lt_lem_158 : y / P.u ^ (n + 1) ≠ 0 := div_ne_zero sumDef_200 un
  have combinatoricsGraphDef_452 : P.nat_deg_exists_lem (y / P.u ^ (n + 1)) = 0 := by
    have := P.artin_galois_ne_zero_lem_4 polynomial_rings_lt_lem_158 un
    rw [div_mul_cancel₀ y un, ou, hn] at this
    linarith
  have abelianHeightsDef_260 : P.1 (y / P.u ^ (n + 1)) = 1 := by rw [P.sum_eq_zero_lem_206 polynomial_rings_lt_lem_158, combinatoricsGraphDef_452]; simp
  have h := schemes_curves_eq_lem_3734 hd P abelianHeightsDef_260 (n := n)
  rw [div_mul_cancel₀ y un] at h
  have core_arithmetic_exists_lem_414 : d P.u ≠ 0 := (schemes_curves_ne_zero_lem_194 hd P core_arithmetic_eq_lem_20322).1
  have e : P.nat_deg_exists_lem (d y) = P.nat_deg_exists_lem (P.u ^ n * d P.u) := by
    simp only [CoreArithmeticNs226.nat_deg_exists_lem, map_mul, map_pow] at h ⊢
    rw [h]
  rw [e, P.artin_galois_ne_zero_lem_4 (pow_ne_zero _ u0) core_arithmetic_exists_lem_414, artin_galois_eq_lem_18, core_arithmetic_eq_lem_20322, hn]
  ring

def polynomial_rings_exists_lem_684 (x : F) (P : CoreArithmeticNs226 k F) : ℤ := P.nat_deg_exists_lem (x - algebraMap k F (P.ev x))

theorem core_arithmetic_eq_lem_20298 {d : Derivation k F F} (hd : d ≠ 0) {x : F} (hx : d x = 1) (tr : Transcendental k x)
    {C : CoreArithmeticNs1746 k F} (hC : SchemesCurvesNs732 d C) (P : CoreArithmeticNs226 k F) : C P = polynomial_rings_exists_lem_684 x P - 1 := by
  rw [hC P, polynomial_rings_exists_lem_684]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have sumDef_200 : x - algebraMap k F (P.ev x) ≠ 0 := fun e =>
      tr (by rw [sub_eq_zero] at e; rw [e]; exact isAlgebraic_algebraMap _)
    have matrix_exists_lem_224 : d (x - algebraMap k F (P.ev x)) = 1 := by simp [hx]
    have := core_arithmetic_eq_lem_21944 hd P sumDef_200 (P.schemes_curves_le_lem_178 h)
    rw [matrix_exists_lem_224, artin_galois_eq_zero_lem_10] at this
    linarith
  · rw [P.artin_galois_iff_lem_592 h, map_zero, sub_zero]
    have x0 : x ≠ 0 := by rintro rfl; simp at h
    have sumDef_200 : x⁻¹ ≠ 0 := inv_ne_zero x0
    have h_step_hyp_62362 : P.nat_deg_exists_lem x⁻¹ = - P.nat_deg_exists_lem x := by rw [← zpow_neg_one, P.artin_galois_eq_zero_lem_668]; ring
    have hy : P.1 x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    have matrix_exists_lem_224 : d x⁻¹ = -(x⁻¹ ^ 2) := by rw [Derivation.leibniz_inv, hx, smul_eq_mul, mul_one]
    have := core_arithmetic_eq_lem_21944 hd P sumDef_200 hy
    rw [matrix_exists_lem_224, artin_galois_eq_lem_102, artin_galois_eq_lem_18, h_step_hyp_62362] at this
    push_cast at this
    linarith

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1116
