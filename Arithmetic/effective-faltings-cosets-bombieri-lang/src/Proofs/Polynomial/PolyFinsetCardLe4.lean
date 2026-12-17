module

public import Proofs.MvPolynomial.MvpolyPolyAlgHom43

@[expose] public section

noncomputable section

namespace AuxNs3019

open Polynomial Finset

open scoped Classical in
private lemma card_le_of_poly_eval_lem {f : ℤ[X]} {k : ℕ}
    (hfin : {m : ℤ | primeDef_10 k (f.eval m)}.Finite) (N H : ℕ) :
    polyEvalDef_12 f k N H ≤ hfin.toFinset.card := by
  unfold polyEvalDef_12
  apply Finset.card_le_card
  intro m hm
  rw [Finset.mem_filter] at hm
  simpa using hm.2

theorem aux_lem_12093 : auxDef_11725 := by
  intro h_step_54498 hpos f hf k hk hloc
  have hc : 0 < polyPrimeIInfDef f k := (hpos f hf k hk).2 hloc
  by_contra hinf
  have hfin : {m : ℤ | primeDef_10 k (f.eval m)}.Finite := Set.not_infinite.mp hinf
  obtain ⟨N₀, hN₀⟩ := h_step_54498 f hf k hk 1 one_pos (polyPrimeIInfDef f k / 2) (half_pos hc)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (hfin.toFinset.card : ℝ) / polyPrimeIInfDef f k)
  set N := max N₀ M with hN
  have hbound := hN₀ N N (le_max_left _ _) (by rw [Real.rpow_one]) le_rfl
  have h_step_40890 : (polyEvalDef_12 f k N N : ℝ) ≤ hfin.toFinset.card := by
    exact_mod_cast card_le_of_poly_eval_lem hfin N N
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast le_max_right N₀ M
  have aux_sym_8976 := (abs_le.mp hbound).1
  rw [div_lt_iff₀ hc] at hM
  nlinarith

end AuxNs3019
