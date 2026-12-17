import Proofs.Valuation.ValuationAlgHomSubringEq2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

private theorem le_of_valuation_nnreal_lem_15 (w : Valuation F ℝ≥0) (x : F) (n : ℕ) : w (n • x) ≤ w x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    exact (w.map_add _ _).trans (max_le ih le_rfl)

private theorem alg_hom_le_of_valuation_derivation_lem_4 (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F)
    (aux_sym_10234 : w z = 1) (hc : ∀ c, w (a (algebraMap Ω F c)) ≤ b c) (h_step_19795 : ∀ c, w (algebraMap Ω F c) = b c)
    (hz : w (a z) ≤ 1) (c : Ω) (k : ℕ) :
    w (a (algebraMap Ω F c * z ^ k)) ≤ b c := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  refine (w.map_add _ _).trans (max_le ?_ ?_)
  · rw [w.map_mul, h_step_19795]
    calc b c * w (k • (z ^ (k - 1) * a z)) ≤ b c * w (z ^ (k - 1) * a z) :=
          by gcongr; exact le_of_valuation_nnreal_lem_15 w _ k
      _ ≤ b c * 1 := by
          gcongr
          rw [w.map_mul, w.map_pow, aux_sym_10234, one_pow, one_mul]
          exact hz
      _ = b c := mul_one _
  · rw [w.map_mul, w.map_pow, aux_sym_10234, one_pow, one_mul]
    exact hc c

private theorem aeval_le_of_valuation_derivation_lem (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F)
    (aux_sym_10234 : w z = 1) (hc : ∀ c, w (a (algebraMap Ω F c)) ≤ b c) (h_step_19795 : ∀ c, w (algebraMap Ω F c) = b c)
    (hz : w (a z) ≤ 1) (p : Polynomial Ω) :
    w (a (aeval z p)) ≤ aux_sym_10007 b p := by
  rw [aeval_eq_sum_range, map_sum]
  refine w.map_sum_le fun k _ => ?_
  rw [Algebra.smul_def]
  refine (alg_hom_le_of_valuation_derivation_lem_4 b w z a aux_sym_10234 hc h_step_19795 hz _ k).trans ?_
  by_cases hk : k ∈ p.support
  · exact Finset.le_sup (f := fun k => b (p.coeff k)) hk
  · rw [Polynomial.notMem_support_iff.mp hk, map_zero]
    exact zero_le

theorem aux_lem_29406 : auxDef_1615 := by
  intro _ h_step_15831 L Ω F _ _ _ _ _ b hb w z a hG hc hz r
  have h_step_19795 : ∀ c, w (algebraMap Ω F c) = b c := fun c => (hG c).1
  have aux_sym_10234 : w z = 1 := by simpa using (hG 0).2
  obtain ⟨aux_sym_398, -, hfr⟩ := h_step_15831 L Ω F b hb w z hG
  obtain ⟨p, q, hq, hpq⟩ := hfr Unit fun _ => r
  obtain ⟨hwr, hrq⟩ := hpq ()
  have hwq : w (aeval z q) = 1 := (aux_sym_398 q).trans hq
  have hD := congrArg a hrq
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
  have hsplit : aeval z q * a (r : F) = a (aeval z (p ())) - (r : F) * a (aeval z q) := by
    rw [← hD]; ring
  have hle : w (aeval z q * a (r : F)) ≤ w (r : F) := by
    rw [hsplit]
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · rw [hwr]
      exact aeval_le_of_valuation_derivation_lem b w z a aux_sym_10234 hc h_step_19795 hz (p ())
    · rw [w.map_mul]
      calc w (r : F) * w (a (aeval z q)) ≤ w (r : F) * aux_sym_10007 b q :=
            by gcongr; exact aeval_le_of_valuation_derivation_lem b w z a aux_sym_10234 hc h_step_19795 hz q
        _ = w (r : F) := by rw [hq, mul_one]
  rwa [w.map_mul, hwq, one_mul] at hle

end aux_sym_5167.AuxNs6291.AuxNs6813
