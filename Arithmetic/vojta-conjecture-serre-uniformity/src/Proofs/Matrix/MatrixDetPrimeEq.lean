module
public import Proofs.Derivation.DerivationMvpolyFinsetEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs3379
open Matrix aux_sym_5167.V.aux_sym_6479
open Fintype (card)

private theorem eq_of_option_lem_23 (w : Option Nat.Primes) (x y : ℚ) : aux_sym_5179 w (x * y) = aux_sym_5179 w x * aux_sym_5179 w y := by
  cases w with
  | none => simp [aux_sym_5179, abs_mul]
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    simp [aux_sym_5179, padicNorm.mul]

private theorem eq_of_option_lem_5 (w : Option Nat.Primes) : aux_sym_5179 w 1 = 1 := by
  cases w with
  | none => simp [aux_sym_5179]
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    simp [aux_sym_5179]

private theorem eq_of_option_lem_12 (w : Option Nat.Primes) (x : ℚ) (n : ℕ) : aux_sym_5179 w (x ^ n) = aux_sym_5179 w x ^ n := by
  induction n with
  | zero => simp [eq_of_option_lem_5]
  | succ n ih => rw [pow_succ, eq_of_option_lem_23, ih, pow_succ]

private theorem lt_of_option_lem_10 (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < aux_sym_5179 w x := by
  cases w with
  | none => simpa [aux_sym_5179] using hx
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h := lt_of_le_of_ne (padicNorm.nonneg (p := (q : ℕ)) x) (fun h => hx (padicNorm.zero_of_padicNorm_eq_zero h.symm))
    simpa [aux_sym_5179] using h

theorem aux_lem_25807 {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (hG : G' ≤ G) (h : AuxNs6593 x V U G) : AuxNs6593 x V U G' := by
  obtain ⟨o, ho, hs, hb⟩ := h
  exact ⟨o, ho, hG.trans hs, hb⟩

theorem log_card_of_matrix_lem {ι ι' κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] (x : ι → ℚ)
    (x' : ι' → ℚ) (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (U' : Matrix β ι' ℚ) (G : ℝ) (c : Option Nat.Primes → ℚ)
    (hc : ∀ w, c w ≠ 0) (hfin : (Function.support fun w => c w - 1).Finite)
    (hlift : ∀ w (y : β → ℚ), AuxNs3116 w 1 x' (y ᵥ* U') → ∃ y' : κ → ℚ, AuxNs3116 w 1 x (y' ᵥ* V + (c w • y) ᵥ* U))
    (h : AuxNs6593 x V U G) : AuxNs6593 x' (matrixDef_95 ι') U' (G + card β * ∑ᶠ w, Real.log (aux_sym_5179 w (c w))) := by
  obtain ⟨o, ho, hs, hb⟩ := h
  set l : Option Nat.Primes → ℝ := fun w => Real.log (aux_sym_5179 w (c w)) with hl
  have h_step_52075 : (Function.support l).Finite := by
    refine hfin.subset fun w hw => ?_
    intro h1
    apply hw
    simp only [hl]
    rw [sub_eq_zero.1 h1, eq_of_option_lem_5, Real.log_one]
  have h_step_3520 : (Function.support fun w => (card β : ℝ) * l w).Finite :=
    h_step_52075.subset (Function.support_mul_subset_right _ _)
  refine ⟨fun w => o w + card β * l w, (ho.union h_step_3520).subset (Function.support_add _ _), ?_, ?_⟩
  · rw [finsum_add_distrib ho h_step_3520, ← mul_finsum]
    linarith
  · intro w C' C hC
    have aux_sym_10077 : ∀ a, AuxNs3116 w 1 x' (C a ᵥ* U') := by
      intro a
      have := hC a
      have e : (C' * matrixDef_95 ι' + C * U') a = C a ᵥ* U' := by
        simp [matrixDef_95]
        rfl
      rwa [e] at this
    choose y' hy' using fun a => hlift w (C a) (aux_sym_10077 a)
    have key := hb w (Matrix.of y') (c w • C) (by
      intro a
      have e : (Matrix.of y' * V + (c w • C) * U) a = y' a ᵥ* V + (c w • C a) ᵥ* U := by
        rfl
      rw [e]
      exact hy' a)
    rw [Matrix.det_smul, eq_of_option_lem_23, eq_of_option_lem_12] at key
    have hpos : 0 < aux_sym_5179 w (c w) ^ card β := pow_pos (lt_of_option_lem_10 w (hc w)) _
    have aux_sym_4200 : aux_sym_5179 w (c w) ^ card β = Real.exp (card β * l w) := by
      simp only [hl]
      rw [← Real.log_pow, Real.exp_log hpos]
    rw [aux_sym_4200] at key
    show aux_sym_5179 w C.det ≤ Real.exp (-(o w + card β * l w))
    rw [show -(o w + card β * l w) = -o w - card β * l w by ring, Real.exp_sub]
    rw [le_div_iff₀ (Real.exp_pos _)]
    linarith [mul_comm (Real.exp (card β * l w)) (aux_sym_5179 w C.det)]

end aux_sym_5167.V.AuxNs1303.AuxNs3379
