import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

private theorem abs_le_lem_1638 (w : Valuation F ℝ≥0) (x : F) (n : ℕ) : w (n • x) ≤ w x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    exact (w.map_add _ _).trans (max_le ih le_rfl)

private theorem artin_galois_le_lem_428 (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F)
    (matrix_linear_eq_lem_13028 : w z = 1) (hc : ∀ c, w (a (algebraMap Ω F c)) ≤ b c) (h_step_hyp_22396 : ∀ c, w (algebraMap Ω F c) = b c)
    (hz : w (a z) ≤ 1) (c : Ω) (k : ℕ) :
    w (a (algebraMap Ω F c * z ^ k)) ≤ b c := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  refine (w.map_add _ _).trans (max_le ?_ ?_)
  · rw [w.map_mul, h_step_hyp_22396]
    calc b c * w (k • (z ^ (k - 1) * a z)) ≤ b c * w (z ^ (k - 1) * a z) :=
          by gcongr; exact abs_le_lem_1638 w _ k
      _ ≤ b c * 1 := by
          gcongr
          rw [w.map_mul, w.map_pow, matrix_linear_eq_lem_13028, one_pow, one_mul]
          exact hz
      _ = b c := mul_one _
  · rw [w.map_mul, w.map_pow, matrix_linear_eq_lem_13028, one_pow, one_mul]
    exact hc c

private theorem artin_galois_le_of_poly_lem_2 (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F)
    (matrix_linear_eq_lem_13028 : w z = 1) (hc : ∀ c, w (a (algebraMap Ω F c)) ≤ b c) (h_step_hyp_22396 : ∀ c, w (algebraMap Ω F c) = b c)
    (hz : w (a z) ≤ 1) (p : Polynomial Ω) :
    w (a (aeval z p)) ≤ mvpolyPolySuppDef_90 b p := by
  rw [aeval_eq_sum_range, map_sum]
  refine w.map_sum_le fun k _ => ?_
  rw [Algebra.smul_def]
  refine (artin_galois_le_lem_428 b w z a matrix_linear_eq_lem_13028 hc h_step_hyp_22396 hz _ k).trans ?_
  by_cases hk : k ∈ p.support
  · exact Finset.le_sup (f := fun k => b (p.coeff k)) hk
  · rw [Polynomial.notMem_support_iff.mp hk, map_zero]
    exact zero_le

theorem artin_galois_eq_lem_9288 : IsArtinGaloisEqPred218 := by
  intro _ h_eq_hyp_2758 L Ω F _ _ _ _ _ b hb w z a hG hc hz r
  have h_step_hyp_22396 : ∀ c, w (algebraMap Ω F c) = b c := fun c => (hG c).1
  have matrix_linear_eq_lem_13028 : w z = 1 := by simpa using (hG 0).2
  obtain ⟨matrix_linear_eq_of_mvpoly_poly_lem_12, -, hfr⟩ := h_eq_hyp_2758 L Ω F b hb w z hG
  obtain ⟨p, q, hq, hpq⟩ := hfr Unit fun _ => r
  obtain ⟨hwr, hrq⟩ := hpq ()
  have hwq : w (aeval z q) = 1 := (matrix_linear_eq_of_mvpoly_poly_lem_12 q).trans hq
  have hD := congrArg a hrq
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
  have hsplit : aeval z q * a (r : F) = a (aeval z (p ())) - (r : F) * a (aeval z q) := by
    rw [← hD]; ring
  have hle : w (aeval z q * a (r : F)) ≤ w (r : F) := by
    rw [hsplit]
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · rw [hwr]
      exact artin_galois_le_of_poly_lem_2 b w z a matrix_linear_eq_lem_13028 hc h_step_hyp_22396 hz (p ())
    · rw [w.map_mul]
      calc w (r : F) * w (a (aeval z q)) ≤ w (r : F) * mvpolyPolySuppDef_90 b q :=
            by gcongr; exact artin_galois_le_of_poly_lem_2 b w z a matrix_linear_eq_lem_13028 hc h_step_hyp_22396 hz q
        _ = w (r : F) := by rw [hq, mul_one]
  rwa [w.map_mul, hwq, one_mul] at hle

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
