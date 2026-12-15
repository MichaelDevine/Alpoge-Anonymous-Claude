module
public import Proofs.PolynomialRings.PolynomialRingsSizedNsSizedPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm.AbelianHeightsNs288
open Matrix Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

private theorem padic_norm_prime_abs_eq_lem (w : Option Nat.Primes) (x y : ℚ) : padicNormAbsPrimeDef w (x * y) = padicNormAbsPrimeDef w x * padicNormAbsPrimeDef w y := by
  cases w with
  | none => simp [padicNormAbsPrimeDef, abs_mul]
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    simp [padicNormAbsPrimeDef, padicNorm.mul]

private theorem padic_norm_prime_abs_lt_lem (w : Option Nat.Primes) : padicNormAbsPrimeDef w 1 = 1 := by
  cases w with
  | none => simp [padicNormAbsPrimeDef]
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    simp [padicNormAbsPrimeDef]

private theorem prime_abs_ne_zero_lem_2 (w : Option Nat.Primes) (x : ℚ) (n : ℕ) : padicNormAbsPrimeDef w (x ^ n) = padicNormAbsPrimeDef w x ^ n := by
  induction n with
  | zero => simp [padic_norm_prime_abs_lt_lem]
  | succ n ih => rw [pow_succ, padic_norm_prime_abs_eq_lem, ih, pow_succ]

private theorem prime_abs_lt_lem_8 (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < padicNormAbsPrimeDef w x := by
  cases w with
  | none => simpa [padicNormAbsPrimeDef] using hx
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h := lt_of_le_of_ne (padicNorm.nonneg (p := (q : ℕ)) x) (fun h => hx (padicNorm.zero_of_padicNorm_eq_zero h.symm))
    simpa [padicNormAbsPrimeDef] using h

theorem matrix_linear_prop_of_matrix_lem_232 {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (hG : G' ≤ G) (h : MatrixLinearAlgebraNs2 x V U G) : MatrixLinearAlgebraNs2 x V U G' := by
  obtain ⟨o, ho, hs, hb⟩ := h
  exact ⟨o, ho, hG.trans hs, hb⟩

theorem log_sum_prop_of_matrix_prime_lem {ι ι' κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] (x : ι → ℚ)
    (x' : ι' → ℚ) (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (U' : Matrix β ι' ℚ) (G : ℝ) (c : Option Nat.Primes → ℚ)
    (hc : ∀ w, c w ≠ 0) (hfin : (Function.support fun w => c w - 1).Finite)
    (hlift : ∀ w (y : β → ℚ), WittSubspaceNs514 w 1 x' (y ᵥ* U') → ∃ y' : κ → ℚ, WittSubspaceNs514 w 1 x (y' ᵥ* V + (c w • y) ᵥ* U))
    (h : MatrixLinearAlgebraNs2 x V U G) : MatrixLinearAlgebraNs2 x' (matrixDef_270 ι') U' (G + card β * ∑ᶠ w, Real.log (padicNormAbsPrimeDef w (c w))) := by
  obtain ⟨o, ho, hs, hb⟩ := h
  set l : Option Nat.Primes → ℝ := fun w => Real.log (padicNormAbsPrimeDef w (c w)) with hl
  have h_supp_eq_hyp_64 : (Function.support l).Finite := by
    refine hfin.subset fun w hw => ?_
    intro h1
    apply hw
    simp only [hl]
    rw [sub_eq_zero.1 h1, padic_norm_prime_abs_lt_lem, Real.log_one]
  have h_supp_eq_hyp_4 : (Function.support fun w => (card β : ℝ) * l w).Finite :=
    h_supp_eq_hyp_64.subset (Function.support_mul_subset_right _ _)
  refine ⟨fun w => o w + card β * l w, (ho.union h_supp_eq_hyp_4).subset (Function.support_add _ _), ?_, ?_⟩
  · rw [finsum_add_distrib ho h_supp_eq_hyp_4, ← mul_finsum]
    linarith
  · intro w C' C hC
    have artin_galois_le_lem_3434 : ∀ a, WittSubspaceNs514 w 1 x' (C a ᵥ* U') := by
      intro a
      have := hC a
      have e : (C' * matrixDef_270 ι' + C * U') a = C a ᵥ* U' := by
        simp [matrixDef_270]
        rfl
      rwa [e] at this
    choose y' hy' using fun a => hlift w (C a) (artin_galois_le_lem_3434 a)
    have key := hb w (Matrix.of y') (c w • C) (by
      intro a
      have e : (Matrix.of y' * V + (c w • C) * U) a = y' a ᵥ* V + (c w • C a) ᵥ* U := by
        rfl
      rw [e]
      exact hy' a)
    rw [Matrix.det_smul, padic_norm_prime_abs_eq_lem, prime_abs_ne_zero_lem_2] at key
    have hpos : 0 < padicNormAbsPrimeDef w (c w) ^ card β := pow_pos (prime_abs_lt_lem_8 w (hc w)) _
    have matrix_linear_eq_lem_5150 : padicNormAbsPrimeDef w (c w) ^ card β = Real.exp (card β * l w) := by
      simp only [hl]
      rw [← Real.log_pow, Real.exp_log hpos]
    rw [matrix_linear_eq_lem_5150] at key
    show padicNormAbsPrimeDef w C.det ≤ Real.exp (-(o w + card β * l w))
    rw [show -(o w + card β * l w) = -o w - card β * l w by ring, Real.exp_sub]
    rw [le_div_iff₀ (Real.exp_pos _)]
    linarith [mul_comm (Real.exp (card β * l w)) (padicNormAbsPrimeDef w C.det)]

end Arithmetic2.V.SharpForm.AbelianHeightsNs288
